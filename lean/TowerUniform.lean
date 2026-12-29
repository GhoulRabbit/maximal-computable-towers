import TowerSets

/-!
# Effective reductions in the column representation

The two single-call reductions have primitive recursive addresses and
decoders. For unordered input the queries are an initial interval of rows
in a single column and the decoder receives their conjunction.
-/

namespace LabelTower

def Single {α β : Type} [Primcodable α] [Primcodable β]
    (T : Rows α → Rows β) : Prop :=
  ∃ (q : ℕ × ℕ → ℕ) (D : (ℕ × ℕ) × α → β), Primrec q ∧ Primrec D ∧
    ∀ g e n, T g e n = D ((e,n), g e (q (e,n)))

theorem label_single : Single label := by
  refine ⟨fun z => Col z.2, fun w =>
    decide (w.1.1 < Tag w.1.2) && decide (Tag w.1.2 ≤ w.2),
    col_pr.comp Primrec.snd, ?_, fun _ _ _ => rfl⟩
  have t : Primrec (fun w : (ℕ × ℕ) × ℕ => Tag w.1.2) :=
    tag_pr.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.fst) t)
    (Primrec.nat_le.decide.comp t Primrec.snd)

theorem weigh_single : Single weigh :=
  ⟨Prod.snd, fun w => bif w.2 then w.1.2 else 0, Primrec.snd,
    Primrec.snd.cond (Primrec.snd.comp Primrec.fst) (Primrec.const 0),fun _ _ _ => rfl⟩

def scheduled (s : ℕ → ℕ) (A : Rows Bool) : Rows Bool :=
  label fun e => weigh (meet A) (s e)

theorem scheduled_strict {s : ℕ → ℕ} (inc : Monotone s) (unb : High s)
    {A : Rows Bool} (a : Centered A) : Strict (scheduled s A) := by
  apply Heights.strict
  refine ⟨fun i => a.heights.rows (s i),fun i => a.heights.high (s i), ?_, ?_⟩
  · intro i
    apply weigh_down (A := fun j => meet A (s j))
    exact ⟨0,fun _ _ t => meet_iff.mpr fun j hj =>
      meet_iff.mp t j (le_trans hj (inc (Nat.le_succ i)))⟩
  · intro f hf t
    apply a.heights.maximal f hf
    refine ⟨t.1,fun j => ?_⟩
    obtain ⟨i,hi⟩ := unb j
    apply Tail.weaken (t.2 i)
    intro x h
    apply le_trans h
    cases H : meet A (s i) x with
    | false => simp [weigh,H]
    | true =>
      have k : meet A j x = true := meet_iff.mpr
        fun k hk => meet_iff.mp H k (le_trans hk hi)
      simp [weigh,H,k]

def PrefixReads {β : Type} [Primcodable β] (s : ℕ → ℕ) (T : Rows Bool → Rows β) : Prop :=
  Computable s ∧
  ∃ (q : ℕ × ℕ → ℕ) (D : (ℕ × ℕ) × Bool → β), Primrec q ∧ Primrec D ∧
    ∀ A e n, T A e n = D ((e,n),meet A (s e) (q (e,n)))

theorem scheduled_prefix {s : ℕ → ℕ} (hs : Computable s) : PrefixReads s (scheduled s) := by
  refine ⟨hs,fun z => Col z.2,fun w =>
    decide (w.1.1 < Tag w.1.2) && decide (Tag w.1.2 ≤ (bif w.2 then Col w.1.2 else 0)),
    col_pr.comp Primrec.snd,?_,fun _ _ _ => rfl⟩
  have t : Primrec (fun w : (ℕ × ℕ) × Bool => w.1.2) := Primrec.snd.comp Primrec.fst
  exact Primrec.and.comp
    (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.fst) (tag_pr.comp t))
    (Primrec.nat_le.decide.comp (tag_pr.comp t)
      (Primrec.snd.cond (col_pr.comp t) (Primrec.const 0)))

theorem weighted_prefix {s : ℕ → ℕ} {T : Rows Bool → Rows Bool} (h : PrefixReads s T) :
    PrefixReads s (fun A => weigh (T A)) := by
  obtain ⟨a,q,D,hq,hD,r⟩ := h
  exact ⟨a,q,fun w => bif D w then w.1.2 else 0,hq,
    hD.cond (Primrec.snd.comp Primrec.fst) (Primrec.const 0),
    fun A e n => by simp only [weigh,r]⟩

/-- McDonald Question 5.1 in input-to-output order, then the reverse maps.
The last two clauses also give the centered-family extension. -/
theorem McDonald :
    (Single label ∧ ∀ g, Functions g → Strict (label g)) ∧
    (PrefixReads id strictify ∧ ∀ A, Chain A → Strict (strictify A)) ∧
    (PrefixReads id (fun A => weigh (strictify A)) ∧
      ∀ A, Chain A → Functions (weigh (strictify A))) ∧
    (Single label ∧ ∀ g, Functions g → Chain (label g)) ∧
    (Single weigh ∧ ∀ A, Strict A → Functions (weigh A)) ∧
    (∀ A, Strict A → Chain A) ∧ (∀ A, Chain A → Centered A) ∧
    (∀ A, Centered A → Strict (strictify A)) := by
  have h : PrefixReads id strictify := scheduled_prefix Computable.id
  exact ⟨⟨label_single,fun _ a => a.toHeights.strict⟩,
    ⟨h,fun _ a => a.centered.strict⟩,
    ⟨weighted_prefix h,fun _ a => a.centered.strict.functions⟩,
    ⟨label_single,fun _ a => a.toHeights.strict.chain⟩,
    ⟨weigh_single,fun _ a => a.functions⟩, fun _ a => a.chain, fun _ a => a.centered,
    fun _ a => a.strict⟩

end LabelTower

#print axioms LabelTower.label_single
#print axioms LabelTower.weigh_single
#print axioms LabelTower.scheduled_prefix
#print axioms LabelTower.McDonald
