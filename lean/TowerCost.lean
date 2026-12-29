import TowerBarrier

/-!
# Matching the upper and lower statements for both targets
-/

namespace LabelTower

variable {β : Type} [Primcodable β]

theorem PrefixReads.within {s : ℕ → ℕ} {T : Rows Bool → Rows β} (h : PrefixReads s T)
    (e : ℕ) : BoundedRow T e (s e + 1) := by
  obtain ⟨_,q,D,_,_,eq⟩ := h
  intro A n
  refine ⟨Finset.range (s e+1),by simp,fun B r => ?_⟩
  have same : meet B (s e) (q (e,n)) = meet A (s e) (q (e,n)) := by
    apply Bool.eq_iff_iff.mpr
    rw [meet_iff,meet_iff]
    constructor
    · intro a i hi
      rw [← r i (Finset.mem_range.mpr (by omega))]
      exact a i hi
    · intro a i hi
      rw [r i (Finset.mem_range.mpr (by omega))]
      exact a i hi
  rw [eq,eq,same]

theorem arbitrary_slow (s : ℕ → ℕ) (c : Computable s) (inc : Monotone s) (unb : High s) :
    PrefixReads s (scheduled s) ∧
    PrefixReads s (fun A => weigh (scheduled s A)) ∧
    (∀ e, BoundedRow (scheduled s) e (s e + 1)) ∧
    (∀ e, BoundedRow (fun A => weigh (scheduled s A)) e (s e + 1)) ∧
    ∀ A, Centered A → Strict (scheduled s A) ∧ Functions (weigh (scheduled s A)) := by
  have p := scheduled_prefix c
  have q := weighted_prefix p
  exact ⟨p,q,p.within,q.within,fun _ a =>
    ⟨scheduled_strict inc unb a,(scheduled_strict inc unb a).functions⟩⟩

theorem label_computable {g : Rows ℕ} (c : Computable₂ g) : Computable₂ (label g) :=
  Computable₂.mk (Primrec.and.to_comp.comp
    (Primrec.nat_lt.decide.comp Primrec.fst (tag_pr.comp Primrec.snd)).to_comp
    (Primrec.nat_le.decide.to_comp.comp (tag_pr.comp Primrec.snd).to_comp
      (c.comp Computable.fst (col_pr.comp Primrec.snd).to_comp)))

theorem label_inherits {T : Rows Bool → Rows ℕ} {A : Rows Bool} {e n : ℕ} {S : Finset ℕ}
    (h : RowsForce T A e (Col n) S) : RowsForce (fun B => label (T B)) A e n S := by
  intro B hb
  simp only [label,h B hb]

theorem function_width_diverges (T : Rows Bool → Rows ℕ)
    (a : ∀ A, Chain A → Functions (T A)) (ct : Computable₂ (T full))
    (finite : ∀ e, ∃ k, BoundedRow T e k) (m : ℕ) :
    Tail fun e => Often fun n => ∀ S, RowsForce T full e n S → m ≤ S.card := by
  have bound (e : ℕ) : ∃ k, BoundedRow (fun A => label (T A)) e k := by
    obtain ⟨k,hk⟩ := finite e
    refine ⟨k,fun A n => ?_⟩
    obtain ⟨S,s,g⟩ := hk A (Col n)
    exact ⟨S,s,label_inherits g⟩
  apply (width_diverges (fun A => label (T A)) (fun A h => (a A h).toHeights.strict)
    (label_computable ct) bound m).weaken
  intro e h b
  obtain ⟨k,hk⟩ := escape (T full e) b
  obtain ⟨n,hn,H,t⟩ := h k
  exact ⟨Col n,hk n hn (label_iff.mp H).2,fun S s => t S (label_inherits s)⟩

theorem no_fixed_bound_functions (T : Rows Bool → Rows ℕ)
    (a : ∀ A, Chain A → Functions (T A)) (ct : Computable₂ (T full))
    (k : ℕ) (width : ∀ e, BoundedRow T e k) : False := by
  obtain ⟨e,he⟩ := function_width_diverges T a ct (fun e => ⟨k,width e⟩) (k+1)
  obtain ⟨n,_,hx⟩ := he e le_rfl 0
  obtain ⟨S,le,hS⟩ := width e full n
  exact (Nat.not_succ_le_self _) (le_trans (hx S hS) le)

end LabelTower

#print axioms LabelTower.arbitrary_slow
#print axioms LabelTower.function_width_diverges
#print axioms LabelTower.no_fixed_bound_functions
