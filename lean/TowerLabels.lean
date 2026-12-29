import TowerCore

/-!
# The one-value transform

Each output test reads only the height in its own row and column.
The exceptional columns at a descent affect just finitely many labels.
-/

namespace LabelTower

def label (g : Rows ℕ) (e n : ℕ) : Bool :=
  decide (e < Tag n) && decide (Tag n ≤ g e (Col n))

@[simp] theorem label_iff {g : Rows ℕ} {e n : ℕ} :
    label g e n = true ↔ e < Tag n ∧ Tag n ≤ g e (Col n) := by
  simp [label]

theorem col_pr : Primrec Col := Primrec.fst.comp Primrec.unpair
theorem tag_pr : Primrec Tag := Primrec.snd.comp Primrec.unpair

theorem label_row {g : Rows ℕ} (i : ℕ) (h : Computable (g i)) :
    Computable (label g i) :=
  Primrec.and.to_comp.comp (Primrec.nat_lt.comp (Primrec.const i) tag_pr).decide.to_comp
    (Primrec.nat_le.decide.to_comp.comp tag_pr.to_comp (h.comp col_pr.to_comp))

theorem label_down {g : Rows ℕ} (e : ℕ) (h : Below (g (e+1)) (g e)) :
    Sub (label g (e+1)) (label g e) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨m,hm⟩ := escape (g (e+1)) b
  refine ⟨m,fun n hn ht => ?_⟩
  obtain ⟨a,c⟩ := label_iff.mp ht
  exact label_iff.mpr ⟨by omega, le_trans c (hb _ (hm n hn c))⟩

theorem label_drops {g : Rows ℕ} (e : ℕ) (h : High (g e)) :
    Often fun n => label g e n = true ∧ label g (e+1) n = false := by
  intro b
  obtain ⟨x,hx,hg⟩ := h.often (e+1) b
  refine ⟨Nat.pair x (e+1), le_trans hx (Nat.left_le_pair ..), ?_, ?_⟩
  · simpa [Col, Tag] using hg
  · simp [label, Tag]

def Hits (p : Bits) : Prop := ∀ x, ∃ n, p n = true ∧ x ≤ Col n

theorem Pseudo.hits {g : Rows ℕ} {p : Bits} (a : Pseudo (label g) p) : Hits p := by
  intro x
  obtain ⟨b,hb⟩ := a.2 0
  obtain ⟨m,hm⟩ := escape (g 0) x
  obtain ⟨n,hn,hp⟩ := a.1 (max b m)
  exact ⟨n,hp,hm n (by omega) (label_iff.mp (hb n (by omega) hp)).2⟩

/-- The least code in p whose column is at least x. -/
def pick {p : Bits} (a : Hits p) (x : ℕ) : ℕ := Nat.find (a x)

theorem pick_ok {p : Bits} (a : Hits p) (x : ℕ) :
    p (pick a x) = true ∧ x ≤ Col (pick a x) := Nat.find_spec (a x)

theorem pick_ge {p : Bits} (a : Hits p) (x : ℕ) : x ≤ pick a x :=
  le_trans (pick_ok a x).2 (Nat.unpair_left_le _)

theorem pick_stable {p : Bits} (a : Hits p) (x : ℕ) :
    pick a (Col (pick a x)) = pick a x := by
  apply le_antisymm
  · exact Nat.find_min' (a _) ⟨(pick_ok a x).1,le_refl _⟩
  · obtain ⟨m,n⟩ := pick_ok a (Col (pick a x))
    exact Nat.find_min' (a x) ⟨m,le_trans (pick_ok a x).2 n⟩

theorem computable_pick {p : Bits} (a : Hits p) (hp : Computable p) :
    Computable (pick a) := by
  let q : ℕ × ℕ → Bool := fun u => p u.2 && decide (u.1 ≤ Col u.2)
  have hq : Computable q := Primrec.and.to_comp.comp (hp.comp Computable.snd)
    (Primrec.nat_le.comp Primrec.fst (col_pr.comp Primrec.snd)).decide.to_comp
  apply (Partrec.rfind hq.partrec.to₂).of_eq_tot
  intro x
  have test : q (x,pick a x) = true := by simpa [q] using pick_ok a x
  obtain ⟨n,hn,le⟩ := Nat.rfind_min' (p := fun j => q (x,j)) test
  have hqn : q (x,n) = true := (Nat.rfind_spec hn).choose_spec
  have H : pick a x ≤ n := Nat.find_min' (a x) (by simpa [q] using hqn)
  exact le_antisymm le H ▸ hn

def extract {p : Bits} (a : Hits p) (x : ℕ) : ℕ :=
  bif decide (Col (pick a x) = x) then Tag (pick a x) else 0

theorem computable_extract {p : Bits} (a : Hits p) (hp : Computable p) :
    Computable (extract a) := by
  have hc := computable_pick a hp
  exact (Primrec.eq.decide.to_comp.comp (col_pr.to_comp.comp hc) Computable.id).cond
    (tag_pr.to_comp.comp hc) (Computable.const 0)

theorem extract_lower {p : Bits} {g : Rows ℕ} (a : Pseudo (label g) p) :
    Lower g (extract a.hits) := by
  constructor
  · intro k
    obtain ⟨b,hb⟩ := a.2 k
    have h := (label_iff.mp (hb _ (pick_ge a.hits b) (pick_ok a.hits b).1)).1
    refine ⟨Col (pick a.hits b), ?_⟩
    simpa [extract, pick_stable] using h.le
  · intro i
    obtain ⟨b,hb⟩ := a.2 i
    refine ⟨b,fun x hx => ?_⟩
    have h := (label_iff.mp (hb _ (le_trans hx (pick_ge a.hits x)) (pick_ok a.hits x).1)).2
    by_cases s : Col (pick a.hits x) = x
    · rw [s] at h
      simpa [extract, s] using h
    · simp [extract, s]

theorem label_maximal {g : Rows ℕ} (h : NoLower g) : NoPseudo (label g) :=
  fun _ hp a => h _ (computable_extract a.hits hp) (extract_lower a)

theorem Heights.strict {g : Rows ℕ} (a : Heights g) : Strict (label g) := by
  refine ⟨fun i => label_row i (a.rows i), ?_, fun i => label_down i (a.down i),
    fun i => label_drops i (a.high i), label_maximal a.maximal⟩
  intro i b
  obtain ⟨n,hn,h,_⟩ := label_drops (g := g) i (a.high i) b
  exact ⟨n,hn,h⟩

end LabelTower

#print axioms LabelTower.label_down
#print axioms LabelTower.label_drops
#print axioms LabelTower.computable_extract
#print axioms LabelTower.extract_lower
#print axioms LabelTower.Heights.strict
