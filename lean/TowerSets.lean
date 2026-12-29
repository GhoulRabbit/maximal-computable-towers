import TowerRecords

/-!
# Set arrays: strict, linearly ordered, or centered

Finite intersections can be computed one row at a time. No almost-inclusion
comparison, and no index for a lowest input row, is needed by the operator.
-/

namespace LabelTower

def weigh (A : Rows Bool) (i x : ℕ) : ℕ := bif A i x then x else 0
def support (f : ℕ → ℕ) (x : ℕ) : Bool := decide (0 < f x)

theorem support_pseudo {A : Rows Bool} {f : ℕ → ℕ} (a : Lower (weigh A) f) :
    Pseudo A (support f) := by
  constructor
  · intro b
    obtain ⟨x,hx,h⟩ := a.1.often 1 b
    exact ⟨x,hx,decide_eq_true (show 0 < f x from h)⟩
  · intro e
    apply Tail.weaken (a.2 e)
    intro x h t
    have gt : 0 < f x := of_decide_eq_true t
    cases hA : A e x with
    | false => simp [weigh,hA] at h; omega
    | true => rfl

theorem weigh_lower {A : Rows Bool} {p : Bits} (a : Pseudo A p) :
    Lower (weigh A) (fun x => bif p x then x else 0) := by
  constructor
  · intro n
    obtain ⟨x,hx,h⟩ := a.1 n
    exact ⟨x,by simpa [h] using hx⟩
  · intro e
    apply Tail.weaken (a.2 e)
    intro x H
    cases h : p x with
    | false => simp [h]
    | true => simp [weigh,h,H h]

theorem weigh_equivalence (A : Rows Bool) : NoLower (weigh A) ↔ NoPseudo A := by
  constructor
  · intro a p hp b
    exact a _ (hp.cond Computable.id (Computable.const 0)) (weigh_lower b)
  · intro a f hf b
    exact a _ (Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) hf) (support_pseudo b)

theorem weigh_row {A : Rows Bool} {i : ℕ} (h : Computable (A i)) :
    Computable (weigh A i) := h.cond Computable.id (Computable.const 0)

theorem weigh_high {A : Rows Bool} {i : ℕ} (h : InfSet (A i)) : High (weigh A i) := by
  intro b
  obtain ⟨x,hx,H⟩ := h b
  exact ⟨x, by simpa [weigh,H] using hx⟩

theorem weigh_down {A : Rows Bool} {e : ℕ} (a : Sub (A (e+1)) (A e)) :
    Below (weigh A (e+1)) (weigh A e) := by
  apply Tail.weaken a
  intro x H
  cases h : A (e+1) x with
  | false => simp [weigh,h]
  | true => simp [weigh,h,H h]

theorem Strict.functions {A : Rows Bool} (a : Strict A) : Functions (weigh A) := by
  refine ⟨⟨fun i => weigh_row (a.rows i), fun i => weigh_high (a.infinite i),
    fun i => weigh_down (a.down i), (weigh_equivalence A).mpr a.maximal⟩,?_⟩
  intro i b
  obtain ⟨x,hx,h,t⟩ := a.drops i (b+1)
  exact ⟨x,by omega, by simpa [weigh,h,t] using (show 0 < x by omega)⟩

def meet (A : Rows Bool) (e x : ℕ) : Bool :=
  scan (fun y i => A i y) x (e+1)

@[simp] theorem meet_iff {A : Rows Bool} {e x : ℕ} :
    meet A e x = true ↔ ∀ i ≤ e, A i x = true := by
  simp [meet,scan_iff,Nat.lt_succ_iff]

theorem meet_row {A : Rows Bool} (h : ∀ i, Computable (A i)) (e : ℕ) :
    Computable (meet A e) := by
  induction e with
  | zero => exact Primrec.and.to_comp.comp (Computable.const true) (h 0)
  | succ e ih => exact Primrec.and.to_comp.comp ih (h (e+1))

theorem meet_pseudo {A : Rows Bool} {p : Bits} : Pseudo (meet A) p ↔ Pseudo A p := by
  constructor
  · rintro ⟨h,H⟩
    exact ⟨h,fun i => Tail.weaken (H i) fun _ k e => meet_iff.mp (k e) i le_rfl⟩
  · rintro ⟨h,H⟩
    refine ⟨h, fun i => ?_⟩
    apply Tail.weaken (Tail.initial (P := fun j x => p x = true → A j x = true)
      i (fun j _ => H j))
    exact fun _ k e => meet_iff.mpr fun j hj => k j hj e

def strictify (A : Rows Bool) := label (weigh (meet A))

theorem strictify_equivalence (A : Rows Bool) : NoPseudo (strictify A) ↔ NoPseudo A := by
  unfold strictify
  rw [witness_equivalence,weigh_equivalence]
  simp only [NoPseudo, meet_pseudo]

theorem Centered.heights {A : Rows Bool} (a : Centered A) : Heights (weigh (meet A)) := by
  refine ⟨fun i => weigh_row (meet_row a.rows i), ?_, ?_, ?_⟩
  · intro i
    apply weigh_high
    intro b
    obtain ⟨x,hx,h⟩ := a.finite_meets i b
    exact ⟨x,hx,meet_iff.mpr h⟩
  · intro e
    apply weigh_down
    exact ⟨0, fun _ _ t => meet_iff.mpr fun j hj => meet_iff.mp t j (by omega)⟩
  · exact (weigh_equivalence _).mpr fun _ h k => a.maximal _ h (meet_pseudo.mp k)

theorem Centered.strict {A : Rows Bool} (a : Centered A) : Strict (strictify A) :=
  a.heights.strict

theorem strictify_nested (A : Rows Bool) (e n : ℕ) (a : strictify A (e+1) n = true) :
    strictify A e n = true := by
  obtain ⟨k,h⟩ := label_iff.mp a
  apply label_iff.mpr
  refine ⟨by omega,?_⟩
  cases t : meet A (e+1) (Col n) with
  | false => simp [weigh,t] at h; omega
  | true =>
    have h' : meet A e (Col n) = true :=
      meet_iff.mpr fun j hj => meet_iff.mp t j (by omega)
    simpa [weigh,t,h'] using h

end LabelTower

#print axioms LabelTower.weigh_equivalence
#print axioms LabelTower.strictify_equivalence
#print axioms LabelTower.strictify_nested
#print axioms LabelTower.Centered.strict
