module

public import PlaneCompletion.Moments

@[expose] public section

/-! Eliminate degrees above q+1 and control the remaining defects. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

def severe (M : α → β → ℤ) (q : ℤ) :=
  univ.filter fun i => 1 < loss M q i

theorem load_le (f : Free M) (q : ℤ) (j : β) :
    load M q j ≤ deg (swap M) univ j :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => f.nonneg _ _)

omit [Fintype α] [Fintype β] in
theorem deg_le_card (f : Free M) (A : Finset β) (i : α) : deg M A i ≤ A.card := by
  calc
    deg M A i ≤ ∑ _j ∈ A, (1 : ℤ) := sum_le_sum fun j _ => by
      rcases f.bit i j with h|h <;> omega
    _ = _ := by simp

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem bounded (i : α) : 0 ≤ loss M q i := by
  let z (j) := M i j * (deg (swap M) univ j - q)
  have e (j) : M i j * (deg (swap M) univ j - 1) = (q-1)*M i j + z j := by
    unfold z; ring
  have a := d.free.row univ (mem_univ i)
  rw [sum_congr rfl (fun j _ => e j),sum_add_distrib,←mul_sum,←deg,
    ←splitSum (swap M) univ univ q z,card_univ,d.rows] at a
  have h : load (swap M) q i ≤ ∑ j ∈ high (swap M) q, z j := by
    apply sum_le_sum
    intro j hj
    change M i j ≤ M i j * _
    exact le_mul_of_one_le_right (d.free.nonneg i j) (by have := (mem_filter.mp hj).2; omega)
  have l : -(∑ j ∈ low (swap M) q, (q-deg (swap M) univ j)) ≤ ∑ j ∈ low (swap M) q, z j := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro j hj
    unfold z
    have := (mem_filter.mp hj).2
    rcases d.free.bit i j with u|u <;> rw [u] <;> linarith
  unfold loss
  by_contra! bad
  have n := mul_le_mul_of_nonneg_left (show q+2 ≤ deg M univ i by omega)
    (show 0 ≤ q-1 by linarith only [d.range.order])
  unfold planeSize at a
  linarith only [n,a,l,h,d.flip.loadBound i,d.flip.shortfall,d.flip.bounds.1,
    d.range.small,d.range.order,d.range.rows]

theorem full (i : α) : i ∈ high M q ↔ loss M q i = 0 := by
  have z := d.bounded i
  unfold loss at *
  simp only [high,heavy,mem_filter,mem_univ,true_and]
  omega

theorem zero : extra M q = 0 := by
  have z (i) (hi : i ∈ high M q) : deg M univ i = q+1 :=
    (sub_eq_zero.mp ((d.full i).mp hi)).symm
  rw [extra,mass,sum_congr rfl z,sum_const,nsmul_eq_mul]; ring

theorem limits : 0 ≤ shift M q b c t ∧ shift M q b c t ≤ K := by
  have h := d.nonneg; have e := d.bounds.1
  rw [d.zero,add_zero] at e h
  exact ⟨h,e⟩

theorem varianceFull : variance M q c ≤ (q+K)*K - q*shift M q b c t := by
  have z := d.centred
  rw [d.zero] at z
  exact d.range.varianceFull d.limits.1 d.limits.2 z

theorem fullCount : 8*q^2 ≤ 9*((high M q).card : ℤ) := by
  have z := d.limits.1
  unfold shift at z
  linarith only [z,d.range.lower]

theorem short : ∑ i ∈ low M q, (q-deg M univ i) ≤ shift M q b c t := by
  have z := d.shortfall
  rwa [d.zero,add_zero] at z

theorem degree (i : α) : q-K ≤ deg M univ i := by
  by_cases z : q ≤ deg M univ i
  · linarith only [d.range.pos,z]
  have h : i ∈ low M q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have e : q - deg M univ i ≤ ∑ x ∈ low M q, (q-deg M univ x) :=
    single_le_sum (fun _ a => sub_nonneg.mpr (le_of_not_gt (mem_filter.mp a).2)) h
  linarith only [e,d.short,d.limits.2]

theorem numberSevere : ((severe M q).card : ℤ) ≤ shift M q b c t := by
  have s : severe M q ⊆ low M q := by
    intro i hi
    have := (mem_filter.mp hi).2
    unfold loss at this
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  calc
    _ = ∑ _ ∈ severe M q, (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ severe M q, (q-deg M univ i) := sum_le_sum fun i hi => by
      have := (mem_filter.mp hi).2
      unfold loss at this; omega
    _ ≤ ∑ i ∈ low M q, (q-deg M univ i) := sum_le_sum_of_subset_of_nonneg s
      (fun _ h _ => sub_nonneg.mpr (le_of_not_gt (mem_filter.mp h).2))
    _ ≤ _ := d.short

theorem losses : (∑ i, loss M q i) ≤ (q+1)*c+t := by
  unfold loss
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    d.rows,←mass]
  linarith only [d.total]

theorem wpos (i x : α) : 0 ≤ W M q i x := Recovery.nonneg d.free (d.bounded i) x

theorem misses (hi : i ∈ high M q) :
    ∑ x, W M q i x = (∑ j, M i j * loss (swap M) q j) - b := by
  have z := lossSum M q i
  rw [d.rows,planeSize, (sub_eq_zero.mp ((d.full i).mp hi)).symm] at z
  linarith only [z]

end Dense
end PlaneCompletion.Recovery
