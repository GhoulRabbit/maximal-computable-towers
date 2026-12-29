import TowerLabels

/-!
# The converse on witnesses

Record points are selected by bounded tests. This makes the conversion
independent both of the rows and of any rate at which heights are reached.
-/

namespace LabelTower

section Bounded

variable {α : Type}

def scan (f : α → ℕ → Bool) (x : α) (n : ℕ) : Bool :=
  Nat.rec true (fun j s => s && f x j) n

theorem scan_iff {f : α → ℕ → Bool} {x : α} {n : ℕ} :
    scan f x n = true ↔ ∀ i < n, f x i = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    change (scan f x n && f x n) = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
      · exact a i h
      · exact h.symm ▸ b
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem computable_scan [Primcodable α] {f : α → ℕ → Bool} (hf : Computable₂ f)
    {n : α → ℕ} (hn : Computable n) : Computable (fun x => scan f x (n x)) :=
  Computable.nat_rec (h := fun x p => p.2 && f x p.1) hn (Computable.const true)
    (Computable₂.mk (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))))

end Bounded

def record (h : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (Tag n = h (Col n)) && scan (fun x y => decide (h y < h x)) (Col n) (Col n)

@[simp] theorem record_iff {h : ℕ → ℕ} {n : ℕ} :
    record h n = true ↔ Tag n = h (Col n) ∧ ∀ y < Col n, h y < h (Col n) := by
  simp [record,scan_iff]

theorem computable_record {h : ℕ → ℕ} (a : Computable h) : Computable (record h) := by
  have c : Computable₂ (fun x y => decide (h y < h x)) :=
    Computable₂.mk (Primrec.nat_lt.decide.to_comp.comp (a.comp Computable.snd) (a.comp Computable.fst))
  exact Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp tag_pr.to_comp (a.comp col_pr.to_comp))
    ((computable_scan c Computable.id).comp col_pr.to_comp)

theorem record_infinite {h : ℕ → ℕ} (a : High h) : InfSet (record h) := by
  intro b
  let x := Nat.find (a b)
  have ge : b ≤ h x := Nat.find_spec (a b)
  have past : ∀ y < x, h y < h x := by
    intro y hy
    exact lt_of_lt_of_le (lt_of_not_ge (Nat.find_min (a b) hy)) ge
  refine ⟨Nat.pair x (h x), le_trans ge (Nat.right_le_pair ..), ?_⟩
  simpa [Tag,Col] using past

theorem record_pseudo {g : Rows ℕ} {h : ℕ → ℕ} (a : Lower g h) :
    Pseudo (label g) (record h) := by
  refine ⟨record_infinite a.1, ?_⟩
  intro e
  obtain ⟨x,hx⟩ := a.1 e
  obtain ⟨t,ht⟩ := a.2 e
  obtain ⟨b,hb⟩ := escape h (max (x+1) t)
  refine ⟨b,fun n hn hp => ?_⟩
  obtain ⟨he,past⟩ := record_iff.mp hp
  have hc := hb n hn he.le
  rw [label_iff,he]
  exact ⟨lt_of_le_of_lt hx (past x (by omega)),ht _ (by omega)⟩

/-- No row assumptions are needed in either direction of this equivalence. -/
theorem witness_equivalence (g : Rows ℕ) : NoPseudo (label g) ↔ NoLower g :=
  ⟨fun a _ h b => a _ (computable_record h) (record_pseudo b), label_maximal⟩

end LabelTower

#print axioms LabelTower.computable_record
#print axioms LabelTower.record_pseudo
#print axioms LabelTower.witness_equivalence
