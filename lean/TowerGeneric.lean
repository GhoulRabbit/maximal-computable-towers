import TowerBarrier

/-!
# An elementary category argument for countably many candidate procedures

A cylinder is specified by a mask and a length. We work with cylinders
directly, so the exceptional sets need no measurability assumptions.
-/

namespace LabelTower

def Agree (x y : Bits) (b : ℕ) : Prop := ∀ j < b, x j = y j
def Near (P : Bits → Prop) (x : Bits) : Prop := ∀ b, ∃ y, P y ∧ Agree y x b
def Local (P : Bits → Prop) (x : Bits) : Prop := ∃ b, ∀ y, Agree y x b → P y

theorem Agree.self (x : Bits) (b : ℕ) : Agree x x b := fun _ _ => rfl
theorem Agree.symm {x y : Bits} {b : ℕ} (a : Agree x y b) : Agree y x b :=
  fun _ h => (a _ h).symm
theorem Agree.trans {x y z : Bits} {b : ℕ} (a : Agree x y b) (c : Agree y z b) :
    Agree x z b := fun _ h => (a _ h).trans (c _ h)
theorem Agree.shorten {x y : Bits} {b n : ℕ} (a : Agree x y b) (le : n ≤ b) :
    Agree x y n := fun _ h => a _ (lt_of_lt_of_le h le)

theorem regular_step (P : Bits → Prop) (x : Bits) (n : ℕ) :
    ∃ y : Bits, ∃ m > n, Agree y x n ∧ y n = true ∧
      ∀ z, Agree z y m → P z → Local (Near P) z := by
  classical
  let w (j : ℕ) := if j = n then true else x j
  have initial : Agree w x n := fun i hi => ite_eq_right (ne_of_lt hi)
  by_cases d : ∀ z, Agree z w (n+1) → Near P z
  · refine ⟨w,n+1,by omega,initial,by simp [w],?_⟩
    exact fun _ h _ => ⟨n+1,fun _ k => d _ (k.trans h)⟩
  push Not at d
  obtain ⟨v,hv,t⟩ := d
  unfold Near at t
  push Not at t
  obtain ⟨l,absent⟩ := t
  refine ⟨v,max (n+1) l,by omega,(hv.shorten (by omega)).trans initial,?_,?_⟩
  · exact (hv n (by omega)).trans (by simp [w])
  · exact fun z h p => False.elim (absent z p (h.shorten (by omega)))

/-- The infinite masks avoiding all specified boundaries meet every cylinder. -/
theorem regular_mask (P : ℕ → Bits → Prop) (x : Bits) (b : ℕ) :
    ∃ z, Agree z x b ∧ InfSet z ∧ ∀ e, P e z → Local (Near (P e)) z := by
  classical
  choose w k bigger same marker ok using fun e y n => regular_step (P e) y n
  let chain (e : ℕ) : Bits × ℕ :=
    Nat.rec (x,b) (fun i a => (w i a.1 a.2, k i a.1 a.2)) e
  let u (e : ℕ) := (chain e).1
  let cutAt (e : ℕ) := (chain e).2
  have step (e : ℕ) : cutAt e < cutAt (e+1) := bigger e (u e) (cutAt e)
  have inc : StrictMono cutAt := strictMono_nat_of_lt_succ step
  have keep (e : ℕ) : Agree (u (e+1)) (u e) (cutAt e) := same e (u e) (cutAt e)
  have tower (i j : ℕ) (le : i ≤ j) : Agree (u j) (u i) (cutAt i) := by
    induction j,le using Nat.le_induction with
    | base => exact Agree.self _ _
    | succ j h ih => exact ((keep j).shorten (inc.monotone h)).trans ih
  let z (n : ℕ) := u (n+1) n
  have limit (i : ℕ) : Agree z (u i) (cutAt i) := by
    intro n hn
    rcases le_total i (n+1) with a|a
    · exact tower i (n+1) a n hn
    · exact (tower (n+1) i a n (lt_of_lt_of_le (Nat.lt_succ_self n) (inc.id_le _))).symm
  refine ⟨z,limit 0,?_,fun e => ok e (u e) (cutAt e) z (limit (e+1))⟩
  intro n
  exact ⟨cutAt n,inc.id_le _, (limit (n+1) _ (step n)).trans (marker n _ _)⟩

/-- Each bounded certificate is contained in an initial interval. -/
theorem Cert.local_rule {F : Bits → Bits} {n : ℕ} {z : Bits} {S : Finset ℕ}
    (c : Cert F n z S) : Local (fun y => F y n = F z n) z := by
  refine ⟨S.sup id+1,fun y h => c y (fun i hi => ?_)⟩
  exact h i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

def StableAt (F : Bits → Bits) (z : Bits) := Local (fun y => F y = F z) z

/-- Individual continuity at every bit, plus a width bound and a dense
set of stable points, forces local constancy of the entire output row. -/
theorem stable_limit (F : Bits → Bits) (k : ℕ)
    (c : ∀ n z, ∃ S : Finset ℕ, S.card ≤ k ∧ Cert F n z S)
    (z : Bits) (dense : Near (StableAt F) z) : StableAt F z := by
  classical
  by_contra h
  have varying : ∀ b, ∃ y, Agree y z b ∧ ∃ n, F y n ≠ F z n := by
    intro b
    by_contra! t
    exact h ⟨b,fun y a => funext (t y a)⟩
  choose y init x ne using varying
  choose Q bound forced using c
  let D (i : ℕ) := Q (x i) z ∪ Q (x i) (y i)
  have small (i : ℕ) : (D i).card ≤ k+k :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add (bound _ _) (bound _ _))
  obtain ⟨r,hole⟩ := gaps D (k+k) small
  obtain ⟨w,⟨b,constant⟩,hw⟩ := dense r
  obtain ⟨i,hi,hole'⟩ := hole (max b r)
  have merge (v : Bits) (hv : Agree v z r) (sub : Q (x i) v ⊆ D i) :
      F v (x i) = F w (x i) := by
    let t (j : ℕ) := if j < b then w j else v j
    have base : Agree t w b := fun _ hj => ite_eq_left hj
    have a : F t (x i) = F v (x i) := by
      apply forced
      intro j hj
      by_cases lt : j < b
      · have l : j < r := (hole' _ (sub hj)).resolve_right (by omega)
        exact (ite_eq_left lt).trans ((hw _ l).trans (hv _ l).symm)
      · exact ite_eq_right lt
    exact a.symm.trans (congrFun (constant _ base) _)
  exact ne i ((merge _ ((init i).shorten (by omega)) Finset.subset_union_right).trans
    (merge z (Agree.self _ _) Finset.subset_union_left).symm)

end LabelTower

#print axioms LabelTower.regular_mask
#print axioms LabelTower.stable_limit
