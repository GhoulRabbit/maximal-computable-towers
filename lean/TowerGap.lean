import TowerCore

/-!
# Sparse windows for bounded certificates

A bounded sequence of finite sets admits arbitrarily large finite gaps
above a fixed root. The gluing lemma then writes incompatible decisions in
disjoint windows and inserts an extra marker in each window.
-/

namespace LabelTower

theorem gaps (D : ℕ → Finset ℕ) (k : ℕ) (bound : ∀ i, (D i).card ≤ k) :
    ∃ r, ∀ b, ∃ i ≥ b, ∀ j ∈ D i, j < r ∨ b ≤ j := by
  classical
  let P (m : ℕ) := ∃ R : Finset ℕ, R.card = m ∧ Often fun i => R ⊆ D i
  have base : P 0 := ⟨∅,rfl,fun i => ⟨i,le_rfl,Finset.empty_subset _⟩⟩
  obtain ⟨R,hR,inf⟩ := Nat.findGreatest_spec (Nat.zero_le k) base
  refine ⟨R.sup id + 1,fun b => ?_⟩
  have drop (j : ℕ) : Tail fun i => R ⊆ D i → j ∈ D i → j ∈ R := by
    by_cases a : j ∈ R
    · exact ⟨0,fun _ _ _ _ => a⟩
    have h : ¬Often fun i => insert j R ⊆ D i := by
      intro large
      obtain ⟨i,_,hi⟩ := large 0
      have lt : Nat.findGreatest P k < (insert j R).card := by
        rw [Finset.card_insert_of_not_mem a,hR]
        exact Nat.lt_succ_self _
      have le := le_trans (Finset.card_le_card hi) (bound i)
      exact Nat.findGreatest_is_greatest lt le ⟨insert j R,rfl,large⟩
    simp only [Often,not_forall,not_exists,not_and] at h
    obtain ⟨n,hn⟩ := h
    refine ⟨n,fun i hi t hj => ?_⟩
    exact False.elim (hn i hi (Finset.insert_subset_iff.mpr ⟨hj,t⟩))
  obtain ⟨n,hn⟩ := Tail.initial (P := fun j i => R ⊆ D i → j ∈ D i → j ∈ R)
    b (fun j _ => drop j)
  obtain ⟨i,hi,t⟩ := inf (max n b)
  refine ⟨i,by omega,fun j hj => ?_⟩
  rcases le_total b j with a|a
  · exact Or.inr a
  have hm : j ∈ R := hn i (by omega) j a t hj
  exact Or.inl (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))

def Blank (z : Bits) (b : ℕ) : Prop := ∀ i < b, z i = false
def Match (z y : Bits) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → z i = y i

/-- In every sufficiently remote window one can force the next demand.
The resulting mask is infinite even if every demand asks for zeros. -/
theorem glue (goal : ℕ → Bits → Prop) (r : ℕ)
    (force : ∀ e b, ∃ t, b < t ∧ ∃ y : Bits, y b = true ∧
      ∀ z, Blank z r → Match z y b t → goal e z) :
    ∃ z, InfSet z ∧ ∀ e, goal e z := by
  classical
  choose t ht y marker ok using force
  let u (e : ℕ) : ℕ := Nat.rec r (fun i b => t i b) e
  have step (e : ℕ) : u e < u (e+1) := ht e (u e)
  have mono : StrictMono u := strictMono_nat_of_lt_succ step
  have ge (e : ℕ) : r ≤ u e := mono.monotone (Nat.zero_le e)
  let z (n : ℕ) : Bool := @decide (∃ e : ℕ, u e ≤ n ∧ n < u (e+1) ∧ y e (u e) n = true) (Classical.propDecidable _)
  have exactOn (e : ℕ) : Match z (y e (u e)) (u e) (u (e+1)) := by
    intro i lo hi
    apply Bool.eq_iff_iff.mpr
    simp only [z, decide_eq_true_eq]
    constructor
    · rintro ⟨f,a,b,c⟩
      have p : e < f+1 := mono.lt_iff_lt.mp (lt_of_le_of_lt lo b)
      have q : f < e+1 := mono.lt_iff_lt.mp (lt_of_le_of_lt a hi)
      have h : f = e := by omega
      exact h ▸ c
    · exact fun a => ⟨e,lo,hi,a⟩
  have zero : Blank z r := by
    intro n hn
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [z, decide_eq_true_eq] at h
    obtain ⟨i,hi,_⟩ := h
    exact (not_le.mpr hn) (le_trans (ge i) hi)
  refine ⟨z,?_,fun e => ok e (u e) z zero (exactOn e)⟩
  intro n
  exact ⟨u n,mono.id_le n,(exactOn n _ le_rfl (step n)).trans (marker n _)⟩

end LabelTower

#print axioms LabelTower.gaps
#print axioms LabelTower.glue
