import Mathlib.Computability.PartrecCode

/-!
# Computable rows, eventual order, and witness classes

A row has its own program. There is no hypothesis giving these programs
as a computable sequence. The order on a weak tower may also be unknown.
-/

namespace LabelTower

abbrev Bits := ℕ → Bool
abbrev Rows (α : Type) := ℕ → ℕ → α
abbrev Col (n : ℕ) := (Nat.unpair n).1
abbrev Tag (n : ℕ) := (Nat.unpair n).2

def Often (p : ℕ → Prop) : Prop := ∀ b, ∃ x, b ≤ x ∧ p x
def Tail (p : ℕ → Prop) : Prop := ∃ b, ∀ x, b ≤ x → p x
def High (h : ℕ → ℕ) : Prop := ∀ k, ∃ x, k ≤ h x
def InfSet (p : Bits) : Prop := Often fun x => p x = true
def Sub (p q : Bits) : Prop := Tail fun x => p x = true → q x = true
def Below (f g : ℕ → ℕ) : Prop := Tail fun x => f x ≤ g x

def Pseudo (A : Rows Bool) (p : Bits) : Prop := InfSet p ∧ ∀ i, Sub p (A i)
def Lower (g : Rows ℕ) (h : ℕ → ℕ) : Prop := High h ∧ ∀ i, Below h (g i)

def NoPseudo (A : Rows Bool) : Prop := ∀ p, Computable p → Pseudo A p → False
def NoLower (g : Rows ℕ) : Prop := ∀ h, Computable h → Lower g h → False

structure Chain (A : Rows Bool) : Prop where
  rows : ∀ i, Computable (A i)
  infinite : ∀ i, InfSet (A i)
  comparable : ∀ i j, Sub (A i) (A j) ∨ Sub (A j) (A i)
  maximal : NoPseudo A

structure Strict (A : Rows Bool) : Prop where
  rows : ∀ i, Computable (A i)
  infinite : ∀ i, InfSet (A i)
  down : ∀ i, Sub (A (i+1)) (A i)
  drops : ∀ i, Often fun x => A i x = true ∧ A (i+1) x = false
  maximal : NoPseudo A

structure Centered (A : Rows Bool) : Prop where
  rows : ∀ i, Computable (A i)
  finite_meets : ∀ e, Often fun x => ∀ i ≤ e, A i x = true
  maximal : NoPseudo A

structure Heights (g : Rows ℕ) : Prop where
  rows : ∀ i, Computable (g i)
  high : ∀ i, High (g i)
  down : ∀ i, Below (g (i+1)) (g i)
  maximal : NoLower g

structure Functions (g : Rows ℕ)  : Prop extends Heights g where
  drops : ∀ i, Often fun x => g (i+1) x < g i x

theorem Tail.weaken {P Q : ℕ → Prop} (a : Tail P) (h : ∀ x, P x → Q x) : Tail Q := by
  obtain ⟨b,hb⟩ := a
  exact ⟨b, fun n hn => h n (hb n hn)⟩

theorem Tail.both {P Q : ℕ → Prop} (a : Tail P) (c : Tail Q) :
    Tail fun x => P x ∧ Q x := by
  obtain ⟨b,hb⟩ := a
  obtain ⟨k,hk⟩ := c
  exact ⟨max b k, fun n hn => ⟨hb n (by omega), hk n (by omega)⟩⟩

theorem Tail.initial {P : ℕ → ℕ → Prop} (k : ℕ) (h : ∀ i ≤ k, Tail (P i)) :
    Tail fun x => ∀ i ≤ k, P i x := by
  induction k with
  | zero => simpa using h 0 (le_refl _)
  | succ k ih =>
    apply ((ih (fun i hi => h i (by omega))).both (h (k+1) (le_refl _))).weaken
    rintro x ⟨a,b⟩ i hi
    rcases (Nat.le_succ_iff.mp hi) with e|e
    · exact a i e
    · subst i; exact b

theorem Sub.refl (p : Bits) : Sub p p := ⟨0, fun _ _ e => e⟩
theorem Sub.trans {p q s : Bits} (a : Sub p q) (b : Sub q s) : Sub p s :=
  Tail.weaken (Tail.both a b) fun _ h r => h.2 (h.1 r)

theorem Strict.sub {A : Rows Bool} (a : Strict A) {i j : ℕ} (h : i ≤ j) :
    Sub (A j) (A i) := by
  induction j, h using Nat.le_induction with
  | base => exact Sub.refl _
  | succ j _ ih => exact (a.down j).trans ih

theorem Strict.chain {A : Rows Bool} (a : Strict A) : Chain A := by
  refine ⟨a.rows,a.infinite,fun i j => ?_,a.maximal⟩
  exact (le_total j i).imp a.sub a.sub

theorem Chain.least {A : Rows Bool} (a : Chain A) (e : ℕ) :
    ∃ j ≤ e, ∀ i ≤ e, Sub (A j) (A i) := by
  induction e with
  | zero => exact ⟨0,le_refl _,by simpa using Sub.refl (A 0)⟩
  | succ e ih =>
    obtain ⟨j,hj,H⟩ := ih
    rcases a.comparable j (e+1) with nxt|nxt
    · refine ⟨j,by omega,fun i hi => ?_⟩
      rcases Nat.le_succ_iff.mp hi with a'|a'
      · exact H i a'
      · subst i; exact nxt
    · refine ⟨e+1,le_refl _,fun i hi => ?_⟩
      rcases Nat.le_succ_iff.mp hi with a'|a'
      · exact nxt.trans (H i a')
      · subst i; exact Sub.refl _

theorem Chain.centered {A : Rows Bool} (a : Chain A) : Centered A := by
  refine ⟨a.rows,?_,a.maximal⟩
  intro e n
  obtain ⟨j,_,H⟩ := a.least e
  obtain ⟨b,hb⟩ := Tail.initial (P := fun i x => A j x = true → A i x = true) e H
  obtain ⟨x,hx,h⟩ := a.infinite j (max b n)
  exact ⟨x, by omega, fun i hi => hb x (by omega) i hi h⟩

theorem cap (f : ℕ → ℕ) (n : ℕ) : ∃ b, ∀ x ≤ n, f x ≤ b := by
  induction n with
  | zero => exact ⟨f 0, by simp⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (f (n+1)), fun x hx => ?_⟩
    rcases Nat.le_succ_iff.mp hx with a|a
    · exact le_trans (h x a) (le_max_left ..)
    · subst x; exact le_max_right ..

theorem High.often {f : ℕ → ℕ} (a : High f) (k : ℕ) : Often fun x => k ≤ f x := by
  intro n
  obtain ⟨b,h⟩ := cap f n
  obtain ⟨x,hx⟩ := a (b + k + 1)
  refine ⟨x, ?_, by omega⟩
  by_contra hn
  have := h x (by omega)
  omega

/-- Over any bounded interval of columns only finitely many allowed labels occur. -/
theorem escape (f : ℕ → ℕ) (b : ℕ) :
    Tail fun n => Tag n ≤ f (Col n) → b ≤ Col n := by
  obtain ⟨k,h⟩ := cap f b
  refine ⟨Nat.pair b (k+1), fun n hn ht => ?_⟩
  by_contra small
  have a : Col n < b := by omega
  have c : Tag n < k+1 := Nat.lt_succ_of_le (le_trans ht (h _ a.le))
  have l := lt_trans (Nat.pair_lt_pair_left (Tag n) a) (Nat.pair_lt_pair_right b c)
  change Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 < _ at l
  rw [Nat.pair_unpair] at l
  exact (not_lt_of_ge hn) l

end LabelTower

#print axioms LabelTower.Chain.centered
#print axioms LabelTower.Strict.chain
#print axioms LabelTower.escape
