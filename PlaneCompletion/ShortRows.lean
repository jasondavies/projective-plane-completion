module

public import PlaneCompletion.RowExcess

@[expose] public section

/-! Delete the short rows. A full pencil then controls all the remaining row sizes. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {q b t : ℤ}

structure Data (q b t : ℤ) (M : α → β → ℤ) : Prop where
  order : 2 ≤ q
  rowsDeleted : 0 ≤ b
  holes : 0 ≤ t
  limit : b+t < q
  free : Free M
  rows : (Fintype.card α : ℤ) = planeSize q - b
  points : (Fintype.card β : ℤ) = planeSize q
  total : (q+1)*(planeSize q-b)-t ≤ mass M univ univ

def kept (M : α → β → ℤ) (q : ℤ) := (high M q).image (marks M)
def missing (M : α → β → ℤ) (q b : ℤ) : ℤ := b + (low M q).card

namespace Data
variable (g : Data q b t M)
include g

theorem few : missing M q b < q := by
  have a := g.total
  have v : q*((univ : Finset α).card : ℤ)+q^2+1 < mass M univ univ := by
    rw [card_univ,g.rows]
    unfold planeSize at a ⊢
    linarith only [a,g.limit]
  have h := manyRows g.free g.order g.points _ v
  have sizes := splitCard M univ univ q
  rw [card_univ,g.rows,planeSize] at sizes
  unfold missing low
  omega

theorem keptHeavy (L) (hl : L ∈ kept M q) : q+1 ≤ (L.card : ℤ) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  rw [marksSize g.free]
  exact (mem_filter.mp hi).2

theorem sizes :
    ((kept M q).card : ℤ) = planeSize q - missing M q b ∧
    (kept M q).card = (high M q).card := by
  have e : (kept M q).card = (high M q).card := by
    apply card_image_of_injOn
    apply distinct g.free
    intro i hi
    have := g.keptHeavy _ (mem_image_of_mem (marks M) hi)
    have := g.order; omega
  have s : ((high M q).card : ℤ) + (low M q).card = planeSize q-b := by
    rw [←g.rows,←card_univ]; exact splitCard _ _ _ _
  unfold missing
  exact ⟨by omega,e⟩

theorem core : Core q (missing M q b) (kept M q) := by
  have h := linesLinear g.free (high M q)
  refine ⟨g.order,g.points,g.sizes.1,?_,h⟩
  have big : ∃ x, q+1 ≤ ((pencil (kept M q) x).card : ℤ) := by
    by_contra! bad
    have le := sum_le_sum (s := univ) fun x _ =>
      show ((pencil (kept M q) x).card : ℤ) ≤ q by have := bad x; omega
    rw [count,sum_const,nsmul_eq_mul,card_univ,g.points] at le
    have lo := (sum_le_sum g.keptHeavy).trans le
    rw [sum_const,nsmul_eq_mul,g.sizes.1,planeSize] at lo
    have := g.few
    nlinarith [g.order]
  obtain ⟨x,hx⟩ := big
  exact (h.fullPoint g.order g.points g.keptHeavy hx).1

theorem excess :
    (∑ i ∈ low M q, (q - deg M univ i)) + (low M q).card ≤ t := by
  have full (i) (hi : i ∈ high M q) : deg M univ i = q+1 := by
    rw [←marksSize g.free]
    exact g.core.length _ (mem_image_of_mem (marks M) hi)
  have e := g.total
  rw [mass,←splitSum M univ univ q, sum_congr rfl full,sum_const,nsmul_eq_mul,
    ←g.sizes.2,g.sizes.1,missing] at e
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

theorem budget : ((low M q).card : ℤ) ≤ t := by
  have z := sum_nonneg (s := low M q) fun _ hi =>
    sub_nonneg.mpr (le_of_not_gt (mem_filter.mp hi).2)
  exact le_trans (le_add_of_nonneg_left z) g.excess

theorem range : 0 ≤ missing M q b ∧ missing M q b < q := by
  unfold missing
  have := g.rowsDeleted; have := g.limit; have := g.budget
  omega

theorem short {i} (hi : i ∈ low M q) :
    q-t+(low M q).card ≤ ((marks M i).card : ℤ) := by
  have le : q - deg M univ i ≤ ∑ j ∈ low M q, (q - deg M univ j) :=
    single_le_sum (fun _ h => sub_nonneg.mpr (le_of_not_gt (mem_filter.mp h).2)) hi
  rw [marksSize g.free]
  have := g.excess; omega

theorem enough (i : α) : missing M q b < ((marks M i).card : ℤ) ∧ 1 < (marks M i).card := by
  by_cases e : i ∈ low M q
  · have := g.short e
    have := card_pos.mpr ⟨i,e⟩
    have := g.limit; have := g.order; have := g.rowsDeleted
    unfold missing; omega
  · simp [low,light] at e
    have := marksSize g.free i
    have := g.order; have := g.few
    omega

end Data
end PlaneCompletion.OneSide
