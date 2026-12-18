module

public import PlaneCompletion.Disagreement

@[expose] public section

/-! Count the meetings inside a candidate line from a selected set of
ordinary rows. Charge meetings in full columns to exceptional columns. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

variable {A : Finset α}

def freq (M : α → β → ℤ) (q : ℤ) (i : α) (j : β) :=
  deg (swap M) (line M q i) j

def meetings (M : α → β → ℤ) (q : ℤ) (i : α) (A : Finset α) (B : Finset β) :=
  ∑ j ∈ B, deg (swap M) A j * (freq M q i j-1)

omit [Fintype α] [Fintype β] in
theorem monoDegree (f : Free M) {S T : Finset β} (s : S ⊆ T) (i : α) :
    deg M S i ≤ deg M T i :=
  sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => f.nonneg _ _)

theorem capacity (M : α → β → ℤ) (q : ℤ) (j : β) :
    deg (swap M) (low M q) j + loss (swap M) q j = spaceLeft M q j := by
  have e := splitSum M univ univ q (fun i => swap M j i)
  change load M q j + deg (swap M) (low M q) j = deg (swap M) univ j at e
  unfold loss spaceLeft
  omega

theorem regroup (M : α → β → ℤ) (q : ℤ) (i : α) (A : Finset α) (B : Finset β) :
    meetings M q i A B = ∑ x ∈ A, ∑ j ∈ B, M x j * (freq M q i j-1) := by
  rw [sum_comm (s := A)]
  simp only [meetings,deg,swap,sum_mul]

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem lineMeet (hx : x ∈ ord M q) (a : x ∈ line M q i) :
    ((diff M q i x).card : ℤ) ≤ ∑ j, M x j * (freq M q i j-1) := by
  have e : (∑ j, M x j * (freq M q i j-1)) =
      (∑ y ∈ (line M q i).erase x, hit M x y) := by
    unfold hit; rw [sum_comm (s := (line M q i).erase x)]
    apply sum_congr rfl
    intro j _
    rw [←mul_sum,sum_erase_eq_sub a]
    change M x j * (freq M q i j-1) = M x j * (freq M q i j-M x j)
    rcases d.free.bit x j with u|u <;> simp [u]
  rw [e]
  have s : diff M q i x ⊆ (line M q i).erase x := by
    intro y h
    obtain ⟨p,n⟩ := mem_sdiff.mp h
    exact mem_erase.mpr ⟨by rintro rfl; exact n (own d.free hx),p⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := hit M x) s
    (fun y _ _ => sum_nonneg fun j _ => mul_nonneg (d.free.nonneg _ _) (d.free.nonneg _ _)))
  rw [←mul_one ((diff M q i x).card : ℤ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y hy
  have ne := (mem_erase.mp (s hy)).1.symm
  have z := (off d.free q ne).resolve_right
    (fun u => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1,u⟩))
  rw [W,ite_eq_right ne] at z
  omega

theorem lowerMeet (w : Witness M q b c t K i A) :
    (A.card : ℝ) * margin q K ≤ (meetings M q i A univ : ℝ) := by
  rw [regroup,Int.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  have h := w.eligible hx
  exact (d.difference w.ordinary h (w.badLines x hx)).le.trans
    (by exact_mod_cast d.lineMeet h (w.onLine hx))

theorem yBound (hi : i ∈ ord M q) (hj : j ∈ high (swap M) q) :
    freq M q i j-1 ≤ ∑ z ∈ omitted (swap M) q, M i z * W (swap M) q z j := by
  have a : freq M q i j ≤ ∑ x, W M q i x * M x j := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := line M q i)
      (subset_univ _) (fun x _ _ => mul_nonneg (d.wpos _ _) (d.free.nonneg _ _)))
    apply sum_le_sum
    intro x hx
    rw [(mem_filter.mp hx).2,one_mul]
  rw [commute,(mem_filter.mp hi).2,(d.flip.full j).mp hj,sub_zero] at a
  have e : (∑ z ∈ omitted (swap M) q, M i z * W (swap M) q z j) =
      (∑ z, M i z * W (swap M) q z j) := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    rw [Wsym,onRetained (mem_sdiff.mpr ⟨mem_univ _,hz⟩) hj,mul_zero]
  rw [e]
  omega

theorem throughRow (hx : x ∈ ord M q) (z : β) :
    ∑ j ∈ high (swap M) q, M x j * W (swap M) q z j ≤ spaceLeft M q z := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => mul_nonneg (d.free.nonneg _ _) (d.flip.wpos _ _)))
  simp_rw [Wsym (swap M) q z]
  have h := commute M q x z
  rw [←capacity]
  have v : ∑ y, W M q x y * M y z ≤ deg (swap M) (low M q) z := by
    rw [←splitSum M univ univ q]
    have a (i) (hi : i ∈ high M q) : W M q x i * M i z = 0 := by
      rw [Wsym,onRetained (mem_filter.mp hx).1 hi,zero_mul]
    rw [sum_congr rfl a,sum_const_zero,zero_add]
    apply sum_le_sum
    intro i _
    change _ ≤ M i z
    apply mul_le_of_le_one_left (d.free.nonneg i z)
    by_cases ne : x = i
    · subst i; rw [diag d.free,(mem_filter.mp hx).2]
    rcases off d.free q ne with e|e <;> omega
  linarith only [h,v,d.bounded x]

theorem oneRow (hi : i ∈ ord M q) (hx : x ∈ ord M q) :
    ∑ j ∈ high (swap M) q, M x j * (freq M q i j-1) ≤ charge M q i := by
  have e := sum_le_sum (s := high (swap M) q) fun j hj =>
    mul_le_mul_of_nonneg_left (d.yBound hi hj) (d.free.nonneg x j)
  apply e.trans
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  simp_rw [mul_left_comm (M x _) (M i z)]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (d.throughRow hx z) (d.free.nonneg _ _)

theorem fullMeet (w : Witness M q b c t K i A) :
    meetings M q i A (high (swap M) q) ≤ ∑ z ∈ omitted (swap M) q, (spaceLeft M q z)^2 := by
  rw [regroup]
  have e : A ⊆ low M q := fun _ h => subLine w.ordinary (w.onLine h)
  apply le_trans (sum_le_sum (fun x hx =>
    (d.oneRow w.ordinary (w.eligible hx)).trans (w.least x hx)))
  unfold charge
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  have h := monoDegree d.free.flip e z
  have a : deg (swap M) A z ≤ spaceLeft M q z := by
    linarith only [h,capacity M q z,d.flip.bounded z]
  have n : 0 ≤ deg (swap M) A z := sum_nonneg fun _ _ => d.free.nonneg _ _
  rw [←sum_mul,sq]
  exact mul_le_mul_of_nonneg_right a (n.trans a)

end Dense
end PlaneCompletion.Recovery
