import TowerGeneric

/-!
# A bounded procedure cannot succeed densely with locally fixed rows

Only inputs with finitely many nonzero mask bits need the effectiveness
hypothesis. For an oracle program they are computable joins of finitely
many fixed computable rows and copies of the full set.
-/

namespace LabelTower

structure Attempt where
  T : Bits → Rows Bool
  success : Bits → Prop
  width : ℕ
  certificates : ∀ e n z, ∃ S : Finset ℕ, S.card ≤ width ∧ Cert (fun u => T u e) n z S
  correct : ∀ z, success z → Strict (T z)
  effective : ∀ z, Tail (fun j => z j = false) → Near success z → Computable₂ (T z)

namespace Attempt

def Good (a : Attempt) (z : Bits) : Prop :=
  a.success z ∧ ∀ e, StableAt (fun w => a.T w e) z

theorem stable (a : Attempt) {z : Bits} (d : Near a.Good z) (e : ℕ) :
    StableAt (fun w => a.T w e) z := by
  apply stable_limit _ a.width (a.certificates e)
  intro n
  obtain ⟨w,h,t⟩ := d n
  exact ⟨w,h.2 e,t⟩

theorem inherits (a : Attempt) {z : Bits} (d : Near a.Good z) (e : ℕ) :
    ∃ w, a.success w ∧ ∀ i ≤ e, a.T z i = a.T w i := by
  choose m H using fun i => a.stable d i
  obtain ⟨b,hb⟩ := cap m e
  obtain ⟨w,h,t⟩ := d b
  exact ⟨w,h.1,fun i hi => (H i w (t.shorten (hb i hi))).symm⟩

theorem downhill (a : Attempt) {z : Bits} (d : Near a.Good z) {i e : ℕ} (h : i ≤ e) :
    Sub (a.T z e) (a.T z i) := by
  obtain ⟨w,p,t⟩ := a.inherits d e
  rw [t e le_rfl,t i h]
  exact (a.correct w p).sub h

theorem dummy (a : Attempt) {z : Bits} (d : Near a.Good z)
    (f : Tail (fun i => z i = false)) : ∃ p, Computable p ∧ Pseudo (a.T z) p := by
  have near : Near a.success z := by
    intro n
    obtain ⟨w,h,t⟩ := d n
    exact ⟨w,h.1,t⟩
  apply uniform_pseudo (a.effective z f near)
  intro e b
  obtain ⟨w,h,t⟩ := a.inherits d e
  obtain ⟨x,hx,H⟩ := (a.correct w h).chain.centered.finite_meets e b
  exact ⟨x,hx,fun i hi => by rw [t _ hi]; exact H i hi⟩

/-- Count the indices that a certificate must use below a common cutoff. -/
def Need (a : Attempt) (z : Bits) (s m : ℕ) (p : Bits) : Prop :=
  Tail fun e => Tail fun n => p n = true → a.T z e n = true ∧
    ∀ S, Cert (fun w => a.T w e) n z S → m ≤ (S.filter (· < s)).card

/-- Truncate an input to a finite block above the old cutoff. Agreement
on that block suffices to force the whole selected row. -/
theorem block (a : Attempt) {z w : Bits} {s : ℕ} (eq : Agree w z s)
    (g : a.Good w) (i : ℕ) :
    ∃ v t, Agree v z s ∧ (∀ j, t ≤ j → v j = z j) ∧ s ≤ t ∧ a.T v i = a.T w i := by
  obtain ⟨b,h⟩ := g.2 i
  let t := max b s
  let v (j : ℕ) := if j < t then w j else z j
  have sv : Agree v w t := fun _ h' => ite_eq_left h'
  exact ⟨v,t,(sv.shorten (le_max_right ..)).trans eq,fun _ h' => ite_eq_right (not_lt.mpr h'),
    le_max_right ..,h _ (sv.shorten (le_max_left ..))⟩

theorem extra_index {F : Bits → Bits} {z v : Bits} {n s t : ℕ}
    (pre : Agree v z s) (post : ∀ j, t ≤ j → v j = z j)
    (yes : F z n = true) (no : F v n = false)
    {S : Finset ℕ} (h : Cert F n z S) :
    (S.filter (· < s)).card < (S.filter (· < t)).card := by
  classical
  have different : ∃ i ∈ S, v i ≠ z i := by
    by_contra! e
    exact Bool.false_ne_true (no.symm.trans ((h v e).trans yes))
  obtain ⟨j,hj,ne⟩ := different
  have lo : s ≤ j := le_of_not_gt (fun l => ne (pre j l))
  have hi : j < t := lt_of_not_ge (fun l => ne (post j l))
  apply Finset.card_lt_card
  constructor
  · intro i h'
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h'
    exact Finset.mem_filter.mpr ⟨a,by omega⟩
  · intro inc
    have h' := inc (Finset.mem_filter.mpr ⟨hj,hi⟩)
    exact not_lt_of_ge lo (Finset.mem_filter.mp h').2

theorem force_many (a : Attempt) {z : Bits} (f : Tail (fun j => z j = false))
    {r : ℕ} (dense : ∀ y, Agree y z r → Near a.Good y) (m : ℕ) :
    ∃ s ≥ r, ∃ p, Computable p ∧ InfSet p ∧ a.Need z s m p := by
  have dz := dense z (Agree.self _ _)
  induction m with
  | zero =>
    obtain ⟨p,hp,inf,t⟩ := a.dummy dz f
    exact ⟨r,le_rfl,p,hp,inf,0,fun e _ =>
      Tail.weaken (t e) fun _ h x => ⟨h x,fun _ _ => Nat.zero_le _⟩⟩
  | succ m ih =>
    obtain ⟨s,sr,p,hp,inf,need⟩ := ih
    obtain ⟨w,g,eq⟩ := dz s
    obtain ⟨q,hq,iq,sub,i,drop⟩ := miss (a.correct w g.1) hp inf
    obtain ⟨v,t,pre,post,le,base⟩ := a.block eq g i
    have dv := dense v (pre.shorten sr)
    have avoid : Tail fun n => q n = true → a.T v i n = false := by
      rw [base]
      exact drop i le_rfl
    refine ⟨t,le_trans sr le,q,hq,iq,?_⟩
    apply (Tail.both need (show Tail (fun e => i ≤ e) from ⟨i,fun _ h => h⟩)).weaken
    rintro e ⟨old,ge⟩
    apply ((old.both sub).both (avoid.both (a.downhill dv ge))).weaken
    rintro n ⟨⟨prev,mem⟩,lose,inc⟩ h
    obtain ⟨hit,high⟩ := prev (mem h)
    have no : a.T v e n = false :=
      Bool.eq_false_iff.mpr fun y => Bool.false_ne_true ((lose h).symm.trans (inc y))
    refine ⟨hit,fun S hs => ?_⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (high S hs) (extra_index pre post hit no hs))

theorem good_thin (a : Attempt) (x : Bits) : ¬ Local (Near a.Good) x := by
  rintro ⟨r,dense⟩
  let z (j : ℕ) := if j < r then x j else false
  have init : Agree z x r := fun _ h => ite_eq_left h
  have fin : Tail fun j => z j = false := ⟨r,fun _ h => ite_eq_right (not_lt.mpr h)⟩
  obtain ⟨s,_,p,_,inf,e,he⟩ := a.force_many fin (r := r)
    (fun y h => dense y (h.trans init)) (a.width+1)
  obtain ⟨b,hb⟩ := he e le_rfl
  obtain ⟨n,hn,hp⟩ := inf b
  obtain ⟨S,small,c⟩ := a.certificates e n z
  have big := (hb n hn hp).2 S c
  have le := Finset.card_le_card (Finset.filter_subset (fun j => j < s) S)
  exact (Nat.not_succ_le_self _) (le_trans big (le_trans le small))

end Attempt

end LabelTower

#print axioms LabelTower.Attempt.inherits
#print axioms LabelTower.Attempt.force_many
#print axioms LabelTower.Attempt.good_thin
