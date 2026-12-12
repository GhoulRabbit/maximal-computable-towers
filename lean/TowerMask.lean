import TowerGap
import TowerExist

/-!
# Row computability forces a constant neighbourhood of the empty mask

The query sets may depend on all previous replies. We require only
certificates. Even their existence is enough: no indices for them are used.
-/

namespace LabelTower

abbrev off : Bits := fun _ => false
def Cert (F : Bits → Bits) (n : ℕ) (z : Bits) (S : Finset ℕ) : Prop :=
  ∀ y : Bits, (∀ i ∈ S, y i = z i) → F y n = F z n

theorem constant_near_zero (F : Bits → Bits) (k : ℕ)
    (size : ∀ n z, ∃ S : Finset ℕ, S.card ≤ k ∧ Cert F n z S)
    (total : ∀ z, InfSet z → Computable (F z)) :
    ∃ b, ∀ z, Blank z b → F z = F off := by
  classical
  by_contra bad
  have dif : ∀ b, ∃ z, Blank z b ∧ ∃ n, F z n ≠ F off n := by
    intro b
    by_contra! h
    exact bad ⟨b,fun z a => funext (h z a)⟩
  choose z blank x diff using dif
  choose Q bound cert using size
  let D (i : ℕ) := Q (x i) off ∪ Q (x i) (z i)
  have small (i : ℕ) : (D i).card ≤ k+k :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add (bound _ _) (bound _ _))
  obtain ⟨r,window⟩ := gaps D (k+k) small
  have force : ∀ e b, ∃ t, b < t ∧ ∃ y : Bits, y b = true ∧
      ∀ w, Blank w r → Match w y b t → F w ≠ listing e := by
    intro e b
    obtain ⟨i,hi,h⟩ := window (max r (b+1))
    have choice : ∃ a : Bits, Blank a r ∧ Q (x i) a ⊆ D i ∧ F a (x i) ≠ listing e (x i) := by
      by_cases a : F off (x i) = listing e (x i)
      · exact ⟨z i,fun j hj => blank i j (by omega),Finset.subset_union_right,
          fun t => diff i (t.trans a.symm)⟩
      · exact ⟨off,fun _ _ => rfl,Finset.subset_union_left,a⟩
    obtain ⟨a,ha,sub,ne⟩ := choice
    let t := max b ((D i).sup id) + 1
    let y (j : ℕ) := if j = b then true else a j
    refine ⟨t,by unfold t; omega,y,by simp [y],?_⟩
    intro w hw hard same
    have c : F w (x i) = F a (x i) := by
      apply cert
      intro j hj
      rcases h j (sub hj) with l|l
      · exact (hw j l).trans (ha j l).symm
      have up : j ≤ (D i).sup id := Finset.le_sup (f := id) (sub hj)
      have step := hard j (by omega) (by unfold t; omega)
      have neq : j ≠ b := by omega
      simpa [y,neq] using step
    exact ne (c.symm.trans (congrFun same _))
  obtain ⟨w,hw,h⟩ := glue (fun e v => F v ≠ listing e) r force
  obtain ⟨e,t⟩ := listed (total w hw)
  exact h e t

/-- Each mask leaves either an old row or the full set at each index. -/
def hide (A : Rows Bool) (z : Bits) (i x : ℕ) : Bool :=
  bif z i then A i x else true

abbrev full : Rows Bool := fun _ _ => true

theorem hide_off (A : Rows Bool) : hide A off = full := rfl

theorem hide_chain {A : Rows Bool} (a : Strict A) {z : Bits} (hz : InfSet z) :
    Chain (hide A z) := by
  have yes {i : ℕ} (e : z i = true) : hide A z i = A i := by
    funext x; simp [hide,e]
  have no {i : ℕ} (e : z i = false) : hide A z i = fun _ => true := by
    funext x; simp [hide,e]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    cases h : z i with
    | false => rw [no h]; exact Computable.const _
    | true => rw [yes h]; exact a.rows i
  · intro i
    cases h : z i with
    | false => rw [no h]; exact fun n => ⟨n,le_rfl,rfl⟩
    | true => rw [yes h]; exact a.infinite i
  · intro i j
    cases h : z i with
    | false => rw [no h]; exact Or.inr ⟨0,fun _ _ _ => rfl⟩
    | true =>
      cases k : z j with
      | false => rw [no k]; exact Or.inl ⟨0,fun _ _ _ => rfl⟩
      | true => rw [yes h,yes k]; exact a.chain.comparable _ _
  · intro p hp t
    apply a.maximal _ hp
    refine ⟨t.1,fun i => ?_⟩
    obtain ⟨j,hj,H⟩ := hz i
    have r := t.2 j
    rw [yes H] at r
    exact r.trans (a.sub hj)

end LabelTower

#print axioms LabelTower.constant_near_zero
#print axioms LabelTower.hide_chain
