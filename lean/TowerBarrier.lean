import TowerMask

/-!
# A row-query lower bound for converting an unordered tower

A certificate is any finite set of whole input rows that forces a decision.
It need not be computed from the input. In particular it may consist of the
rows touched on the actual branch of an adaptive oracle computation.
-/

namespace LabelTower

def RowsForce {β : Type} (T : Rows Bool → Rows β) (A : Rows Bool)
    (e n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ B : Rows Bool, (∀ i ∈ S, B i = A i) → T B e n = T A e n

def BoundedRow {β : Type} (T : Rows Bool → Rows β) (e k : ℕ) : Prop :=
  ∀ A n, ∃ S : Finset ℕ, S.card ≤ k ∧ RowsForce T A e n S

theorem ghost_row (T : Rows Bool → Rows Bool) (a : ∀ A, Chain A → Strict (T A))
    {A : Rows Bool} (h : Strict A) (e : ℕ) (bound : ∃ k, BoundedRow T e k) :
    ∃ b, ∀ z, Blank z b → T (hide A z) e = T full e := by
  obtain ⟨k,hk⟩ := bound
  apply constant_near_zero (fun z => T (hide A z) e) k
  · intro n z
    obtain ⟨S,s,t⟩ := hk (hide A z) n
    refine ⟨S,s,fun y c => t _ (fun i hi => ?_)⟩
    funext x
    simp [hide,c i hi]
  · exact fun z hz => (a _ (hide_chain h hz)).rows e

theorem ghost_pseudo (T : Rows Bool → Rows Bool) (a : ∀ A, Chain A → Strict (T A))
    (ct : Computable₂ (T full)) (finite : ∀ e, ∃ k, BoundedRow T e k) :
    ∃ p, Computable p ∧ Pseudo (T full) p := by
  obtain ⟨A,h⟩ := strict_exists
  choose b ok using fun i => ghost_row T a h i (finite i)
  apply uniform_pseudo ct
  intro e u
  obtain ⟨m,hm⟩ := cap b e
  let z : Bits := fun n => decide (m ≤ n)
  have inf : InfSet z := fun n => ⟨max m n,le_max_right ..,decide_eq_true (le_max_left ..)⟩
  have good := (a _ (hide_chain h inf)).chain.centered
  obtain ⟨x,hx,H⟩ := good.finite_meets e u
  refine ⟨x,hx,fun i hi => ?_⟩
  have blank : Blank z (b i) := by
    intro n hn
    exact decide_eq_false (not_le.mpr (lt_of_lt_of_le hn (hm _ hi)))
  rw [← ok i z blank]
  exact H i hi

/-- Thin the current computable set to avoid an entire tail of one tower. -/
theorem miss {B : Rows Bool} (a : Strict B) {p : Bits} (hp : Computable p)
    (inf : InfSet p) :
    ∃ q : Bits, Computable q ∧ InfSet q ∧ Sub q p ∧ Tail fun e =>
      Tail fun x => q x = true → B e x = false := by
  classical
  have wrong : ¬∀ e, Sub p (B e) := fun h => a.maximal _ hp ⟨inf,h⟩
  obtain ⟨i,hi⟩ := not_forall.mp wrong
  let q : Bits := fun x => p x && !(B i x)
  have eq (x : ℕ) : q x = true ↔ p x = true ∧ B i x = false := by simp [q]
  refine ⟨q,Primrec.and.to_comp.comp hp (Primrec.not.to_comp.comp (a.rows i)),?_,
    ⟨0,fun x _ h => ((eq x).mp h).1⟩,i,fun e he => ?_⟩
  · intro n
    by_contra! c
    apply hi
    refine ⟨n,fun x hx h => ?_⟩
    cases k : B i x with
    | true => rfl
    | false => exact False.elim (c x hx ((eq x).mpr ⟨h,k⟩))
  · apply Tail.weaken (a.sub he)
    intro x h t
    exact Bool.eq_false_iff.mpr fun k =>
      Bool.false_ne_true (((eq x).mp t).2.symm.trans (h k))

theorem miss_many (B : ℕ → Rows Bool) (a : ∀ j, Strict (B j)) {p : Bits}
    (hp : Computable p) (inf : InfSet p) (m : ℕ) :
    ∃ q : Bits, Computable q ∧ InfSet q ∧ Sub q p ∧ Tail fun e =>
      Tail fun x => q x = true → ∀ j < m, B j e x = false := by
  induction m with
  | zero =>
    exact ⟨p,hp,inf,Sub.refl _,0,fun _ _ => ⟨0,fun _ _ _ j h => False.elim (Nat.not_lt_zero j h)⟩⟩
  | succ m ih =>
    obtain ⟨q,hq,hq',s,t⟩ := ih
    obtain ⟨v,hv,hv',l,r⟩ := miss (a m) hq hq'
    refine ⟨v,hv,hv',l.trans s,?_⟩
    apply (t.both r).weaken
    rintro e ⟨u,w⟩
    apply ((u.both w).both l).weaken
    rintro x ⟨⟨h,k⟩,f⟩ z j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|eq
    · exact h (f z) j lt
    · subst j; exact k z

def column (j : ℕ) (n : ℕ) : Bool := decide (Col n = j)

theorem column_inf (j : ℕ) : InfSet (column j) := by
  intro b
  exact ⟨Nat.pair j b,Nat.right_le_pair ..,by simp [Col,column]⟩

/-- On late rows, even the all-ones input needs arbitrarily large
certificates at infinitely many output positions. -/
theorem width_diverges (T : Rows Bool → Rows Bool)
    (a : ∀ A, Chain A → Strict (T A)) (ct : Computable₂ (T full))
    (finite : ∀ e, ∃ k, BoundedRow T e k) (m : ℕ) :
    Tail fun e => Often fun n => T full e n = true ∧ ∀ S, RowsForce T full e n S → m ≤ S.card := by
  obtain ⟨p,hp,inf,t⟩ := ghost_pseudo T a ct finite
  obtain ⟨A,h⟩ := strict_exists
  let B (j : ℕ) := T (hide A (column j))
  have ok (j : ℕ) : Strict (B j) := a _ (hide_chain h (column_inf j))
  obtain ⟨q,_,hq,s,u⟩ := miss_many B ok hp inf m
  apply u.weaken
  intro e he b
  obtain ⟨v,hv⟩ := he.both (s.trans (t e))
  obtain ⟨x,hx,H⟩ := hq (max v b)
  obtain ⟨no,yes⟩ := hv x (by omega)
  refine ⟨x,by omega, yes H, fun S hS => ?_⟩
  have sub : Finset.range m ⊆ S.image Col := by
    intro j hj
    by_contra absent
    have same : T (hide A (column j)) e x = T full e x := by
      apply hS
      intro i hi
      have ne : Col i ≠ j := fun t' => absent (Finset.mem_image.mpr ⟨i,hi,t'⟩)
      funext n
      simp [hide,column,ne,full]
    exact Bool.false_ne_true ((no H j (Finset.mem_range.mp hj)).symm.trans (same.trans (yes H)))
  simpa using le_trans (Finset.card_le_card sub) Finset.card_image_le

theorem no_fixed_bound (T : Rows Bool → Rows Bool) (a : ∀ A, Chain A → Strict (T A))
    (ct : Computable₂ (T full)) (k : ℕ) (width : ∀ e, BoundedRow T e k) : False := by
  obtain ⟨e,he⟩ := width_diverges T a ct (fun e => ⟨k,width e⟩) (k+1)
  obtain ⟨n,_,_,hx⟩ := he e le_rfl 0
  obtain ⟨S,le,hS⟩ := width e full n
  exact (Nat.not_succ_le_self _) (le_trans (hx S hS) le)

end LabelTower

#print axioms LabelTower.ghost_pseudo
#print axioms LabelTower.miss_many
#print axioms LabelTower.width_diverges
#print axioms LabelTower.no_fixed_bound
