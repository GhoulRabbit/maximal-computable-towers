# Computable towers and bounded row access

All declarations below are in the namespace `LabelTower`. The input is a joined array. Each row comes with a proposition of computability. The reductions use the entries of the array, with no uniform sequence of row indices.

| Mathematical statement | Lean declaration | Source |
| --- | --- | --- |
| Almost order, centered families, and finite fibres | Chain.centered, escape | [TowerCore](TowerCore.lean) |
| One-value conversion and the stable search | Heights.strict, extract_lower | [TowerLabels](TowerLabels.lean) |
| Witness conversion in both directions | witness_equivalence | [TowerRecords](TowerRecords.lean) |
| Strictification with exact nesting | strictify_nested, strictify_equivalence | [TowerSets](TowerSets.lean) |
| Four parts of McDonald 5.1, Theorem 1 | McDonald | [TowerUniform](TowerUniform.lean) |
| Any nondecreasing computable unbounded schedule | arbitrary_slow | [TowerCost](TowerCost.lean) |
| Existence of towers and diagonal pseudointersections | strict_exists, uniform_pseudo | [TowerExist](TowerExist.lean) |
| Sparse gaps, masks, and a direct uniform lower bound | gaps, constant_near_zero, width_diverges | [TowerGap](TowerGap.lean), [TowerMask](TowerMask.lean), [TowerBarrier](TowerBarrier.lean) |
| Local constancy and avoidance of countably many boundaries | stable_limit, regular_mask | [TowerGeneric](TowerGeneric.lean) |
| Disjoint blocks in a putative cylinder of success | Attempt.force_many, Attempt.good_thin | [TowerCylinder](TowerCylinder.lean) |
| Countable boundary cover and simultaneous avoidance | Attempt.boundary_cover, separation | [TowerSeparation](TowerSeparation.lean) |
| Partial decision trees, both targets, Theorem 2 | no_bounded_recovery | [TowerDecision](TowerDecision.lean) |

## Representation and scope

The Boolean input mask controls whether row i is the original row of a fixed strict tower or the full set. A partial binary tree has a failure leaf and a depth bound per procedure. The depth bound is shared by its output positions. For a mask with finitely many ones, a procedure whose values all exist must give a jointly computable output. The proof uses this condition only once it has shown that every computation succeeds throughout a cylinder. The translation of an ordinary oracle program with a row cap into these partial trees is given in Section 4 of the paper. It uses classical decisions about divergence, so no effective compilation of a program to finite trees is claimed.

Proposition 6 is formalized as a certificate theorem for total operators computable at the full input. The paper explains the passage from a program total on legal inputs. Section 2 also notes the relativization of the positive results. The Lean files use unrelativized Mathlib computability.

## Lean 4.37.1

14 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 2 declarations now depend on `Classical.choice`.

* `LabelTower.Probe.certificate`
* `LabelTower.strictify_nested`

42 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/maximal-computable-towers/tree/4390c4129b34529151c18728738bddb86ce3938e).
