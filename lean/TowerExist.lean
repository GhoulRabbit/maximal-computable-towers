import TowerUniform

/-!
# The empty-input obstruction and a supply of test towers
-/

namespace LabelTower

noncomputable section
open Classical

/-- A countable list covering all computable characteristic functions.
No uniform enumeration by total computable functions is asserted. -/
def listing (e x : ℕ) : Bool :=
  decide (1 ∈ (Denumerable.ofNat Nat.Partrec.Code e).eval x)

theorem listed {p : Bits} (hp : Computable p) : ∃ e, p = listing e := by
  have hf : Computable (fun x => bif p x then (1:ℕ) else 0) :=
    hp.cond (Computable.const _) (Computable.const _)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  refine ⟨Encodable.encode c, ?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [listing,decide_eq_true_eq,Denumerable.ofNat_encode,hc]
  change p x = true ↔ 1 ∈ Part.some (bif p x then (1:ℕ) else 0)
  cases p x <;> simp

structure Patch where
  row : Bits
  free : ℕ → ℕ
  test : Computable row
  access : Computable free
  rich : ∀ y, Often fun x => row x = true ∧ free x = y

def start : Patch where
  row := fun _ => true
  free := Col
  test := Computable.const _
  access := col_pr.to_comp
  rich := by
    intro y b
    exact ⟨Nat.pair y b,Nat.right_le_pair ..,rfl,by simp [Col]⟩

def side (P : Patch) (b : ℕ) : Patch where
  row := fun x => P.row x && decide (Col (P.free x) = b)
  free := fun x => Tag (P.free x)
  test := Primrec.and.to_comp.comp P.test
    (Primrec.eq.decide.to_comp.comp (col_pr.to_comp.comp P.access) (Computable.const b))
  access := tag_pr.to_comp.comp P.access
  rich := by
    intro y n
    obtain ⟨x,hx,h,H⟩ := P.rich (Nat.pair b y) n
    exact ⟨x,hx,by simp [h,H,Col,Tag]⟩

theorem side_inf (P : Patch) (b : ℕ) : InfSet (side P b).row := by
  intro k
  obtain ⟨x,hx,h,_⟩ := (side P b).rich 0 k
  exact ⟨x,hx,h⟩

theorem side_sub (P : Patch) (b : ℕ) : Sub (side P b).row P.row :=
  ⟨0,fun _ _ h => (Bool.and_eq_true_iff.mp h).1⟩

theorem split_apart (P : Patch) (x : ℕ) (a : (side P 0).row x = true)
    (b : (side P 1).row x = true) : False := by
  simp [side] at a b
  omega

def cut (P : Patch) (e : ℕ) : Patch :=
  if Sub (listing e) (side P 0).row then side P 1 else side P 0

theorem cut_avoids (P : Patch) (e : ℕ) (inf : InfSet (listing e)) :
    ¬Sub (listing e) (cut P e).row := by
  unfold cut
  split
  · rename_i h
    intro k
    obtain ⟨b,hb⟩ := Tail.both h k
    obtain ⟨x,hx,t⟩ := inf b
    exact split_apart P x ((hb x hx).1 t) ((hb x hx).2 t)
  · assumption

theorem cut_step (P : Patch) (e : ℕ) :
    Sub (cut P e).row P.row ∧ Often fun x => P.row x = true ∧ (cut P e).row x = false := by
  unfold cut
  split
  · refine ⟨side_sub _ _, fun b => ?_⟩
    obtain ⟨x,hx,h⟩ := side_inf P 0 b
    exact ⟨x,hx,(Bool.and_eq_true_iff.mp h).1, Bool.eq_false_iff.mpr (split_apart P x h)⟩
  · refine ⟨side_sub _ _, fun b => ?_⟩
    obtain ⟨x,hx,h⟩ := side_inf P 1 b
    exact ⟨x,hx,(Bool.and_eq_true_iff.mp h).1,Bool.eq_false_iff.mpr fun a => split_apart P x a h⟩

def build (e : ℕ) : Patch := Nat.rec start (fun i P => cut P i) e

theorem strict_exists : ∃ A, Strict A := by
  refine ⟨fun i => (build i).row,fun i => (build i).test,?_,
    fun i => (cut_step (build i) i).1,fun i => (cut_step (build i) i).2,?_⟩
  · intro i b
    obtain ⟨x,hx,h,_⟩ := (build i).rich 0 b
    exact ⟨x,hx,h⟩
  · intro p hp h
    obtain ⟨e,rfl⟩ := listed hp
    exact cut_avoids (build e) e h.1 (h.2 (e+1))

end

/-- A uniformly computable array with infinite finite intersections
admits a computable pseudointersection. -/
theorem uniform_pseudo {A : Rows Bool} (ha : Computable₂ A)
    (H : ∀ i, Often fun x => ∀ j ≤ i, A j x = true) :
    ∃ p, Computable p ∧ Pseudo A p := by
  let q : ℕ × ℕ → Bool := fun u => decide (u.1 ≤ u.2) && meet A u.1 u.2
  have hm : Computable₂ (fun z : ℕ × ℕ => fun i => A i z.2) :=
    Computable₂.mk (ha.comp Computable.snd (Computable.snd.comp Computable.fst))
  have hq : Computable q :=
    Primrec.and.to_comp.comp (Primrec.nat_le.decide.comp Primrec.fst Primrec.snd).to_comp
      (computable_scan hm (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  have ex : ∀ k, ∃ x, q (k,x) = true := by
    intro k
    obtain ⟨x,hx,t⟩ := H k k
    exact ⟨x, by simpa [q,hx] using t⟩
  let w (k : ℕ) := Nat.find (ex k)
  have hw : ∀ k, k ≤ w k ∧ ∀ j ≤ k, A j (w k) = true := by
    intro k
    have h : q (k,w k) = true := Nat.find_spec (ex k)
    simpa [q] using h
  have cw : Computable w := by
    apply (Partrec.rfind hq.partrec.to₂).of_eq_tot
    intro k
    obtain ⟨n,hn,le⟩ := Nat.rfind_min' (p := fun j => q (k,j)) (m := w k) (Nat.find_spec (ex k))
    have hn' : q (k,n) = true := (Nat.rfind_spec hn).choose_spec
    have l : w k ≤ n := Nat.find_min' (ex k) hn'
    exact le_antisymm le l ▸ hn
  let p : Bits := fun x => !(scan (fun u i => !(decide (w i = u))) x (x+1))
  have rule (x : ℕ) : p x = true ↔ ∃ i, i ≤ x ∧ w i = x := by
    simp [p,← Bool.not_eq_true,scan_iff,Nat.lt_succ_iff]
  refine ⟨p,?_,?_,?_⟩
  · apply Primrec.not.to_comp.comp
    apply computable_scan _ (Primrec.nat_add.comp Primrec.id (Primrec.const 1)).to_comp
    exact Computable₂.mk (Primrec.not.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (cw.comp Computable.snd) Computable.fst))
  · exact fun b => ⟨w b,(hw b).1,(rule _).mpr ⟨b,(hw b).1,rfl⟩⟩
  · intro j
    obtain ⟨b,hb⟩ := cap w j
    refine ⟨b+1,fun x hx h => ?_⟩
    obtain ⟨i,_,rfl⟩ := (rule x).mp h
    have : j ≤ i := by
      by_contra q'
      have hb' := hb i (le_of_lt (lt_of_not_ge q'))
      omega
    exact (hw i).2 j this

end LabelTower

#print axioms LabelTower.listed
#print axioms LabelTower.strict_exists
#print axioms LabelTower.uniform_pseudo
