module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Incidence arrays and the two double counts. We use integers throughout so that
deficits, tangent slopes and all polynomial identities use ordinary subtraction. -/
open Finset
namespace PlaneCompletion
variable {α β : Type*} {M : α → β → ℤ}

structure Free (M : α → β → ℤ) : Prop where
  bit : ∀ i j, M i j = 0 ∨ M i j = 1
  rect : ∀ {i i' j j'}, i ≠ i' → M i j = 1 → M i' j = 1 → M i j' = 1 → M i' j' = 1 → j = j'

theorem Free.flip (f : Free M) : Free (Function.swap M) where
  bit i j := f.bit j i
  rect := by
    intro i i' j j' h a b c d
    by_contra hj
    exact h (f.rect hj a c b d)

def deg (M : α → β → ℤ) (B : Finset β) (i : α) := ∑ j ∈ B, M i j
def mass (M : α → β → ℤ) (A : Finset α) (B : Finset β) := ∑ i ∈ A, deg M B i
/-- A heavy row has at least q+1 marks. It is full at q+1 and long above q+1. -/
def heavy (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) :=
  A.filter fun i => q < deg M B i

theorem turn (M : α → β → ℤ) (A : Finset α) (B : Finset β) :
    mass M A B = mass (Function.swap M) B A := sum_comm

namespace Recovery

/-- Use the selected rows and columns as the label types of a new array. -/
def restrict (M : α → β → ℤ) (A : Finset α) (B : Finset β) (i : A) (j : B) := M i.val j.val

theorem restrictFree (f : Free M) (A : Finset α) (B : Finset β) : Free (restrict M A B) := by
  refine ⟨fun _ _ => f.bit _ _,?_⟩
  intro i k j l ne w x y z
  exact Subtype.ext (f.rect (i := i.val) (i' := k.val) (j := j.val) (j' := l.val)
    (fun h => ne (Subtype.ext h)) w x y z)

theorem restrictMass (M : α → β → ℤ) (A : Finset α) (B : Finset β) :
    mass (restrict M A B) univ univ = mass M A B := by
  change ∑ i ∈ A.attach, ∑ j ∈ B.attach, M i.val j.val = _
  simp only [sum_attach]
  rw [sum_attach A (fun i => ∑ j ∈ B, M i j)]
  rfl

end Recovery

theorem Free.nonneg (f : Free M) (i j) : 0 ≤ M i j := by
  rcases f.bit i j with e|e <;> simp [e]

theorem Free.common (f : Free M) (B : Finset β) {i k : α} (hne : i ≠ k) :
    (∑ j ∈ B, M i j * M k j) ≤ 1 := by
  by_cases h : ∃ j ∈ B, M i j = 1 ∧ M k j = 1
  · obtain ⟨j,hj,h1,h2⟩ := h
    rw [sum_eq_single_of_mem j hj, h1, h2, one_mul]
    intro l _ hl
    rcases f.bit i l with e | e
    · simp [e]
    rcases f.bit k l with d | d
    · simp [d]
    exact (hl (f.rect hne e d h1 h2)).elim
  · rw [sum_eq_zero]
    · decide
    intro j hj
    rcases f.bit i j with e|e
    · simp [e]
    rcases f.bit k j with d|d
    · simp [d]
    exact (h ⟨j,hj,e,d⟩).elim

theorem Free.row (f : Free M) {A : Finset α} (B : Finset β) {i : α} (hi : i ∈ A) :
    ∑ j ∈ B, M i j * (deg (Function.swap M) A j - 1) ≤ (A.card : ℤ) - 1 := by
  classical
  calc
    _ = ∑ k ∈ A.erase i, ∑ j ∈ B, M i j * M k j := by
      rw [sum_comm (s := A.erase i)]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, sum_erase_eq_sub hi]
      simp only [deg, Function.swap]
      rcases f.bit i j with e|e <;> simp [e]
    _ ≤ ∑ _k ∈ A.erase i, (1 : ℤ) :=
      sum_le_sum fun _ hk => f.common B (mem_erase.mp hk).1.symm
    _ = _ := by
      simp [card_erase_of_mem hi, Int.natCast_sub (card_pos.mpr ⟨i,hi⟩ : 1 ≤ A.card)]

theorem Free.cross (f : Free M) {A P : Finset α} (B : Finset β) (sub : P ⊆ A) :
    ∑ j ∈ B, deg (Function.swap M) P j * (deg (Function.swap M) A j - 1) ≤
      (P.card : ℤ) * (A.card - (1 : ℤ)) := by
  have e := sum_le_sum (s := P) fun i hi => f.row B (sub hi)
  rw [sum_comm, sum_const, nsmul_eq_mul] at e
  simpa only [deg, Function.swap, sum_mul] using e

theorem cons (x : ℤ) : 0 ≤ x*(x+1) := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem pairLine (S : Finset α) (x : α → ℤ) (j : ℤ) :
    2*j*(∑ i ∈ S, x i) - S.card*j*(j+1) + ∑ i ∈ S, (j-x i)*(j-x i+1) =
    ∑ i ∈ S, x i*(x i-1) := by
  rw [mul_assoc (S.card : ℤ), ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem tangent (S : Finset α) (x : α → ℤ) (j : ℤ) :
    2*j*(∑ i ∈ S, x i) - S.card*j*(j+1) ≤ ∑ i ∈ S, x i*(x i-1) := by
  rw [← pairLine S x j]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => cons _)

theorem Free.cut (f : Free M) (A : Finset α) (B : Finset β) (q : ℤ)
    {m : ℤ} (hm : 0 ≤ m) (he : m ≤ (heavy M A B q).card) {j : ℤ} (hj : 0 ≤ j) :
    2*j*(q+1)*m - B.card*j*(j+1) ≤ m*(m-1) := by
  obtain ⟨S,hs,eq⟩ := exists_subset_card_eq (s := heavy M A B q) (n := m.toNat) (by omega)
  have es : (S.card : ℤ) = m := by omega
  have hh : (∑ _i ∈ S, (q+1)) ≤ mass M S B :=
    sum_le_sum fun i hi => (show q+1 ≤ deg M B i by
      have := (mem_filter.mp (hs hi)).2
      omega)
  rw [sum_const, nsmul_eq_mul, es, turn] at hh
  have hc := (tangent B (deg (Function.swap M) S) j).trans (f.cross B (Subset.refl S))
  rw [es] at hc
  unfold mass at hh
  linarith only [hc, mul_le_mul_of_nonneg_left hh hj]

end PlaneCompletion
