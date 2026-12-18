module

public import PlaneCompletion.TestColumns

@[expose] public section

/-! Add the recovered columns, leaving the rows outside P blank on the new
columns. Complete the retained lines and identify the remaining rows. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
  {P : Finset α} {q c : ℤ} {i x : α} {j : β}

open Sum (inl inr)

abbrev Labels (M : α → β → ℤ) (q : ℤ) (P : Finset α) := β ⊕ Group M q P

local instance : DecidableEq (Labels M q P) := Classical.typeDecidableEq _

def augment (M : α → β → ℤ) (q : ℤ) (P : Finset α) (i : α) : Labels M q P → ℤ
  | inl j => M i j
  | inr B => U M q P i B

structure Rows (M : α → β → ℤ) (q r : ℤ) (P : Finset α) : Prop where
  order : 2 ≤ q
  pos : 0 ≤ r
  small : r ≤ q+1
  size : (P.card : ℤ) = planeSize q-r
  large : ∀ i, i ∉ P → r < deg M univ i ∧ q+2 < 2*deg M univ i

omit [Fintype α] in
theorem empty (hi : i ∉ P) (B : Group M q P) : U M q P i B = 0 := by
  simp [U,show i ∉ B.val from fun w => hi (subset B w)]

namespace Criterion
variable (g : Criterion M q c P) {r : ℤ}
include g

theorem size : (Fintype.card (Labels M q P) : ℤ) = planeSize q := by
  rw [Fintype.card_sum,Nat.cast_add,g.count,g.columns]; ring

theorem degreeFull (hi : i ∈ P) : deg (augment M q P) univ i = q+1 := by
  rw [deg,Fintype.sum_sum_type]
  change deg M univ i + ∑ B, U M q P i B = _
  rw [g.degree hi,loss]; ring

theorem cross (hi : i ∈ P) (hx : x ∈ P) (ne : i ≠ x) :
    hit (augment M q P) i x = 1 := by
  rw [hit,Fintype.sum_sum_type]
  change hit M i x + hit (U M q P) i x = _
  rw [g.gram hi hx,W,ite_eq_right ne]
  ring

theorem upper (ne : i ≠ x) : hit (augment M q P) i x ≤ 1 := by
  by_cases h : i ∈ P ∧ x ∈ P
  · exact (g.cross h.1 h.2 ne).le
  rw [hit,Fintype.sum_sum_type]
  change hit M i x + hit (U M q P) i x ≤ 1
  have e : hit (U M q P) i x = 0 := by
    apply sum_eq_zero
    intro B _
    by_cases a : i ∈ P
    · rw [empty (fun b => h ⟨a,b⟩),mul_zero]
    rw [empty a,zero_mul]
  rw [e,add_zero]
  exact g.free.common univ ne

theorem linear : Free (augment M q P) := by
  have bit (x : α) (z : Labels M q P) :
      augment M q P x z = 0 ∨ augment M q P x z = 1 := by
    cases z with
    | inl j => exact g.free.bit x j
    | inr B => simp [augment,U]; tauto
  refine ⟨bit,?_⟩
  intro i x y z ne a b d e
  by_contra h
  have sub : ({y,z} : Finset (Labels M q P)) ⊆ univ := subset_univ _
  have bound : (∑ k ∈ ({y,z} : Finset (Labels M q P)), augment M q P i k * augment M q P x k)
      ≤ hit (augment M q P) i x := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro k _ _
    exact mul_nonneg (by rcases bit i k with l|l <;> omega) (by rcases bit x k with l|l <;> omega)
  rw [sum_insert (by simpa using h : y ∉ ({z} : Finset _)),sum_singleton,a,b,d,e] at bound
  have := g.upper ne
  omega

theorem meet (hq : 2 ≤ q) : Intersecting (P.image (marks (augment M q P))) := by
  intro L hl K hk dis
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  have z : hit (augment M q P) i x = 0 := by
    apply sum_eq_zero
    intro k _
    rcases g.linear.bit i k with a|a
    · rw [a,zero_mul]
    rcases g.linear.bit x k with b|b
    · rw [b,mul_zero]
    exact (disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ k,a⟩)
      (mem_filter.mpr ⟨mem_univ k,b⟩)).elim
  by_cases ne : i = x
  · subst x
    have a := diag g.linear q i
    rw [W,loss,g.degreeFull hi,z,ite_eq_left rfl] at a
    omega
  rw [g.cross hi hx ne] at z
  contradiction

theorem retained (w : Rows M q r P) : Retained q r (augment M q P) P := by
  have old (x : α) (hx : x ∉ P) : ((marks (augment M q P) x).card : ℤ) = deg M univ x := by
    rw [marksSize g.linear,deg,Fintype.sum_sum_type]
    change deg M univ x + ∑ B, U M q P x B = _
    simp [empty hx]
  have a (x : α) : q+2 < 2*((marks (augment M q P) x).card : ℤ) := by
    by_cases h : x ∈ P
    · rw [marksSize g.linear,g.degreeFull h]; have := w.order; omega
    rw [old x h]; exact (w.large x h).2
  have enough (x : α) : 1 < (marks (augment M q P) x).card := by
    have := a x; have := w.order; omega
  refine ⟨g.linear,⟨w.order,g.size,?_,?_,linesLinear g.linear _⟩,enough,?_,?_⟩
  · exact (congrArg (fun n : ℕ => (n : ℤ))
      (card_image_of_injOn (distinct g.linear P (fun x _ => enough x)))).trans w.size
  · intro L h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [marksSize g.linear,g.degreeFull hx]
  · intro x hx; rw [old _ hx]; exact (w.large x hx).1
  · intro i x _
    have := a i; have := a x; omega

end Criterion
end PlaneCompletion.Recovery
