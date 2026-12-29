"""Check the source manifest and rebuild the listed Lean modules in dependency order."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parent
PIN = "leanprover/lean4:v4.37.1"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"

def require(ok, detail):
    if not ok:
        raise SystemExit(detail)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def check_inputs():
    doc = json.loads((ROOT / "verification-4.37.1.json").read_text("utf-8"))
    require(doc["lean"] == LEAN and doc["mathlib"] == MATHLIB, "Unexpected revision")
    require((ROOT / "lean-toolchain").read_text("utf-8").strip() == PIN, "Unexpected Lean pin")
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text("utf-8"))
    require([p["rev"] for p in cfg["require"] if p["name"] == "mathlib"] == [MATHLIB],
            "Unexpected mathlib pin")
    modules = doc["modules"]
    require(modules and len(modules) == doc["sourceFiles"], "Incomplete module list")
    seen = set()
    for row in modules:
        path = row["path"]
        require(re.fullmatch(r"(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+[.]lean", path) and
                path not in seen and row["exit"] == 0, "Invalid module record")
        src = ROOT / PurePosixPath(path)
        require(src.resolve() == src and digest(src.read_bytes()) == row["sha256"],
                "Source hash mismatch in " + path + ". Preserve the repository line endings.")
        require(set(row["localImports"]) <= seen, "Wrong dependency order for " + path)
        seen.add(path)
    require(doc["compilerOptions"] in (["-j", "1"], ["-j", "1", "-DwarningAsError=true"]),
            "Unexpected compiler options")
    require(doc["axioms"] and all(re.fullmatch(r"[\w.']+", name) and
            set(deps) <= {"Classical.choice", "propext", "Quot.sound"}
            for name, deps in doc["axioms"].items()), "Invalid axiom table")
    require(all(p in seen for p in doc["auditImports"]), "Unknown audit import")
    return doc

def check_dependencies(doc):
    libraries = []
    for package, revision in sorted(doc["packages"].items()):
        require(re.fullmatch("[A-Za-z0-9_-]+", package) and re.fullmatch("[0-9a-f]{40}", revision),
                "Invalid dependency")
        repo = ROOT / ".lake" / "packages" / package
        head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        require(revision == head, "Wrong package revision for " + package)
        result = subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "--no-ext-diff", "HEAD", "--"])
        require(result.returncode == 0, "Modified dependency " + package)
        lib = repo / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libraries.append(str(lib))
    require(doc["packages"]["mathlib"] == MATHLIB and
            any((Path(p) / "Mathlib").is_dir() for p in libraries), "Missing mathlib objects")
    return libraries

def check_reports(text, expected, observed):
    def add(name, values):
        if name in expected:
            require(sorted(values) == sorted(expected[name]), "Axiom mismatch in " + name)
            observed.add(name)
    for name, deps in re.findall(r"'([^\r\n]+?)' depends on axioms:\s*\[([^\]]*)\]", text):
        add(name, [s.strip() for s in deps.split(",") if s.strip()])
    for name in re.findall(r"'([^\r\n]+?)' does not depend on any axioms", text):
        add(name, [])
    for name, deps in re.findall(r"(?m)^([\w.']+):\s*\[([^\]]*)\]\s*$", text):
        add(name, [s.strip() for s in deps.split(",") if s.strip()])

def rebuild(doc):
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT).strip()
    require("version 4.37.1," in version and LEAN[:12] in version, "Wrong Lean binary")
    libraries = check_dependencies(doc)
    # Resolve the toolchain from this directory before switching to a fresh source tree.
    here = Path(subprocess.check_output(["lean", "--print-prefix"], text=True, cwd=ROOT).strip())
    exe = here / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require(exe.is_file(), "Missing Lean compiler")
    with tempfile.TemporaryDirectory(prefix="lean-check-") as directory:
        source = Path(directory) / "src"
        objects = Path(directory) / "obj"
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(objects), *libraries]),
                   LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1")
        observed = set()
        def invoke(args):
            result = subprocess.run([str(exe), *doc["compilerOptions"], *args],
                                    env=env, cwd=source, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if result.returncode or re.search(r"(?m)\b(?:warning|error)(?:\([^)]*\))?:", result.stdout):
                raise SystemExit(result.stdout or "Compilation failed")
            check_reports(result.stdout, doc["axioms"], observed)
        for row in doc["modules"]:
            rel = PurePosixPath(row["path"])
            src = source / rel
            obj = (objects / rel).with_suffix(".olean")
            src.parent.mkdir(parents=True, exist_ok=True)
            obj.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, src)
            require(digest(src.read_bytes()) == row["sha256"], "Input changed during copy")
            invoke(["-o", str(obj), rel.as_posix()])
            require(obj.is_file(), "Missing output for " + rel.as_posix())
        missing = sorted(set(doc["axioms"]) - observed)
        if missing:
            lines = ["import " + p[:-5].replace("/", ".") for p in doc["auditImports"]]
            lines += ["#print axioms " + name for name in missing]
            audit = source / "RecheckAxioms437.lean"
            require(not audit.exists(), "Conflicting audit module")
            audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
            invoke([audit.name])
        require(observed == set(doc["axioms"]), "Incomplete axiom reports")
    print("Rebuilt", doc["sourceFiles"], "files and checked", len(observed), "axiom sets.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-only", action="store_true", help="Check hashes and pins without compiling")
    options = parser.parse_args()
    checked = check_inputs()
    if options.inputs_only:
        print("Verified", checked["sourceFiles"], "source hashes and the two version pins.")
    else:
        rebuild(checked)
