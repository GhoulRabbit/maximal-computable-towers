import TowerCylinder
import TowerCost

/-!
# A single mask avoids countably many bounded procedures

The mask and the resulting weak tower defeat the entire list simultaneously.
No uniform choice of algorithms or bounds from the inputs is assumed.
-/

namespace LabelTower

namespace Attempt

/-- Each computable output row is one of the listed functions. -/
def stratum (a : Attempt) (e j : ℕ) (z : Bits) : Prop :=
  a.success z ∧ a.T z e = listing j

theorem regular_success (a : Attempt) (z : Bits) (h : a.success z)
    (reg : ∀ e j, a.stratum e j z → Local (Near (a.stratum e j)) z) :
    a.Good z := by
  refine ⟨h,fun e => ?_⟩
  obtain ⟨j,hj⟩ := listed ((a.correct z h).rows e)
  obtain ⟨b,hb⟩ := reg e j ⟨h,hj⟩
  refine ⟨b,fun w hw => ?_⟩
  change a.T w e = a.T z e
  funext n
  obtain ⟨_,_,c⟩ := a.certificates e n w
  obtain ⟨l,hl⟩ := c.local_rule
  obtain ⟨v,⟨_,t⟩,hv⟩ := hb w hw l
  exact (hl v hv).symm.trans (congrFun (t.trans hj.symm) _)

def tests (a : Attempt) (k : ℕ) : Bits → Prop :=
  if k = 0 then a.Good else a.stratum (Col (k-1)) (Tag (k-1))

/-- The success set is covered by the boundaries of a countable list
of sets. The list includes the locally stable successes themselves. -/
theorem boundary_cover (a : Attempt) {z : Bits} (h : a.success z) :
    ∃ k, a.tests k z ∧ ¬Local (Near (a.tests k)) z := by
  classical
  by_contra! reg
  have g : a.Good z := by
    apply a.regular_success z h
    intro e j
    have t := reg (Nat.pair e j + 1)
    simpa [tests,Col,Tag] using t
  exact a.good_thin z (reg 0 g)

/-- A bounded test with natural-valued output yields a bounded Boolean
test with the same success predicate, via a single value query. -/
def ofFunctions (F : Bits → Rows ℕ) (P : Bits → Prop) (k : ℕ)
    (size : ∀ e n z, ∃ S : Finset ℕ, S.card ≤ k ∧
      ∀ y : Bits, (∀ i ∈ S, y i = z i) → F y e n = F z e n)
    (correct : ∀ z, P z → Functions (F z))
    (effective : ∀ z, Tail (fun j => z j = false) → Near P z → Computable₂ (F z)) :
    Attempt where
  T z := label (F z)
  success := P
  width := k
  certificates := by
    intro e n z
    obtain ⟨S,le,c⟩ := size e (Col n) z
    exact ⟨S,le,fun y h => by simp only [label,c y h]⟩
  correct := fun z h => (correct z h).toHeights.strict
  effective := fun z f d => label_computable (effective z f d)

end Attempt

theorem simultaneous_avoidance (a : ℕ → Attempt) (x : Bits) (b : ℕ) :
    ∃ z, Agree z x b ∧ InfSet z ∧ ∀ i, ¬(a i).success z := by
  let family (n : ℕ) := (a (Col n)).tests (Tag n)
  obtain ⟨z,h,inf,r⟩ := regular_mask family x b
  refine ⟨z,h,inf,fun i hi => ?_⟩
  obtain ⟨j,t,fail⟩ := (a i).boundary_cover hi
  have s := r (Nat.pair i j)
  simp only [family,Col,Tag,Nat.unpair_pair] at s
  exact fail (s t)

/-- For each fixed strict tower, within every cylinder there is a mask
whose weak tower avoids the whole countable family. -/
theorem separation {A : Rows Bool} (h : Strict A) (a : ℕ → Attempt) (x : Bits) (b : ℕ) :
    ∃ z, Agree z x b ∧ InfSet z ∧ Chain (hide A z) ∧ ∀ i, ¬(a i).success z := by
  obtain ⟨z,u,inf,avoid⟩ := simultaneous_avoidance a x b
  exact ⟨z,u,inf,hide_chain h inf,avoid⟩

end LabelTower

#print axioms LabelTower.Attempt.boundary_cover
#print axioms LabelTower.simultaneous_avoidance
#print axioms LabelTower.separation
