import TowerSeparation

/-!
# Partial adaptive decision trees

A branch can stop without returning a value. A query here asks whether
a row is present in the mask. With the original tower fixed, each newly
consulted row of the masked tower supplies at most this one bit.
-/

namespace LabelTower

inductive Probe (β : Type) where
  | halt (value : Option β)
  | ask (index : ℕ) (branch : Bool → Probe β)

namespace Probe

variable {β : Type}

def run : Probe β → Bits → Option β
  | .halt v,_ => v
  | .ask i f,z => run (f (z i)) z

def depth : Probe β → ℕ
  | .halt _ => 0
  | .ask _ f => max (depth (f true)) (depth (f false)) + 1

theorem certificate (t : Probe β) (z : Bits) :
    ∃ S : Finset ℕ, S.card ≤ t.depth ∧
      ∀ y : Bits, (∀ i ∈ S, y i = z i) → t.run y = t.run z := by
  induction t with
  | halt v => exact ⟨∅,le_rfl,fun _ _ => rfl⟩
  | ask i f ih =>
    obtain ⟨S,h,c⟩ := ih (z i)
    refine ⟨insert i S,?_,fun y r => ?_⟩
    · apply le_trans (Finset.card_insert_le ..)
      apply Nat.succ_le_succ
      apply le_trans h
      cases z i
      · exact le_max_right ..
      · exact le_max_left ..
    · simp only [run,r i (Finset.mem_insert_self _ _)]
      exact c y (fun j hj => r j (Finset.mem_insert_of_mem hj))

end Probe

/-- Effectivity on a finite mask is required only if every output exists.
There is no promise of joint computability for infinite masks. -/
structure Procedure (β : Type) [Primcodable β] [Inhabited β] where
  k : ℕ
  tree : Rows (Probe β)
  bounded : ∀ i n, (tree i n).depth ≤ k
  effective : ∀ z, Tail (fun j => z j = false) →
    (∀ i n, ((tree i n).run z).isSome = true) →
    Computable₂ (fun i n => ((tree i n).run z).getD default)

namespace Procedure
variable {β : Type} [Primcodable β] [Inhabited β]

def output (p : Procedure β) (z : Bits) (e n : ℕ) :=
  ((p.tree e n).run z).getD default

def complete (p : Procedure β) (z : Bits) : Prop :=
  ∀ e n, ((p.tree e n).run z).isSome = true

theorem small (p : Procedure β) (e n : ℕ) (z : Bits) :
    ∃ S : Finset ℕ, S.card ≤ p.k ∧ ∀ y : Bits, (∀ i ∈ S, y i = z i) →
      p.output y e n = p.output z e n := by
  obtain ⟨S,h,a⟩ := (p.tree e n).certificate z
  exact ⟨S,le_trans h (p.bounded e n),fun y r => by simp only [output,a y r]⟩

theorem computed_limit (p : Procedure β) (P : Rows β → Prop) {z : Bits}
    (f : Tail (fun j => z j = false))
    (d : Near (fun y => p.complete y ∧ P (p.output y)) z) : Computable₂ (p.output z) := by
  apply p.effective z f
  intro i n
  obtain ⟨S,_,a⟩ := (p.tree i n).certificate z
  obtain ⟨y,⟨h,_⟩,eq⟩ := d (S.sup id + 1)
  rw [← a y (fun j hj => eq j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))]
  exact h i n

def toSets (p : Procedure Bool) : Attempt where
  T := p.output
  success z := p.complete z ∧ Strict (p.output z)
  width := p.k
  certificates := p.small
  correct := fun _ h => h.2
  effective := fun _ f d => p.computed_limit Strict f d

def toFunctions (p : Procedure ℕ) : Attempt :=
  Attempt.ofFunctions p.output (fun z => p.complete z ∧ Functions (p.output z)) p.k
    p.small (fun _ h => h.2) (fun _ f d => p.computed_limit Functions f d)

end Procedure

/-- Countably many machines with their own bounds, partial outside their
success sets, are defeated on a common input of every prescribed prefix. -/
theorem no_bounded_recovery {A : Rows Bool} (h : Strict A)
    (p : ℕ → Procedure Bool) (q : ℕ → Procedure ℕ) (x : Bits) (b : ℕ) :
    ∃ z, Agree z x b ∧ InfSet z ∧ Chain (hide A z) ∧
      (∀ i, (p i).complete z → ¬Strict ((p i).output z)) ∧
      (∀ i, (q i).complete z → ¬Functions ((q i).output z)) := by
  let a (n : ℕ) := if Col n = 0 then (p (Tag n)).toSets else (q (Tag n)).toFunctions
  obtain ⟨z,pre,inf,good,t⟩ := separation h a x b
  refine ⟨z,pre,inf,good,?_,?_⟩
  · intro i c s
    have e : a (Nat.pair 0 i) = (p i).toSets := by simp [a,Col,Tag]
    have L := t (Nat.pair 0 i)
    rw [e] at L
    exact L ⟨c,s⟩
  · intro i c s
    have e : a (Nat.pair 1 i) = (q i).toFunctions := by simp [a,Col,Tag]
    have L := t (Nat.pair 1 i)
    rw [e] at L
    exact L ⟨c,s⟩

end LabelTower

#print axioms LabelTower.Probe.certificate
#print axioms LabelTower.Procedure.computed_limit
#print axioms LabelTower.no_bounded_recovery
