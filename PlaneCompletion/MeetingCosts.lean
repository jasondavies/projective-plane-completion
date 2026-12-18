module

public import PlaneCompletion.Meetings

@[expose] public section

/-! Bound the two meeting counts using the degree variances. The positive
part of the coefficient matters for the smallest parameters. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

variable {A : Finset α}

theorem partialSum (J : Finset β) :
    ∑ j ∈ J, (err M q c j)^2 ≤ variance M q c :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem numerical {s e y z : ℝ} (n : 0 ≤ z) (a : z ≤ y) (l : y ≤ s-1+e) :
    3*(z*(y-1)) ≤ max (4*s-7) 0 * z + 4*e^2 := by
  linarith only [sq_nonneg (z-2*e),mul_le_mul_of_nonneg_left a n,mul_le_mul_of_nonneg_left l n,
    mul_le_mul_of_nonneg_right (le_max_left (4*s-7) 0) n]

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem highCost (w : Witness M q b c t K i A) :
    2*meetings M q i A (high (swap M) q) ≤ q*K+3*variance M q c := by
  have e (j : β) : 2*(spaceLeft M q j)^2 ≤ 6*K + 3*(err M q c j)^2 := by
    rw [spaceLeft,err,sq_abs]
    linarith only [d.range.cr,d.range.holes,sq_nonneg (3*c-(q+1-load M q j))]
  have h := sum_le_sum (s := omitted (swap M) q) (fun j _ => e j)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at h
  linarith only [h,d.fullMeet w,partialSum (M := M) (q := q) (c := c) (omitted (swap M) q),
    mul_le_mul_of_nonneg_right d.flip.small.le (show 0 ≤ K by linarith only [d.range.pos])]

theorem lowDegree (j : β) (l : 1 ≤ loss (swap M) q j) :
    (deg (swap M) (low M q) j : ℝ) ≤ root K-1+err M q c j := by
  have e : deg (swap M) (low M q) j ≤ c-1+err M q c j := by
    have z := capacity M q j
    unfold spaceLeft at z
    unfold err
    linarith only [z,l,neg_le_abs (load M q j-(q+1-c))]
  have v : (deg (swap M) (low M q) j : ℝ) ≤ (c:ℝ)-1+err M q c j := by exact_mod_cast e
  linarith only [v,d.range.flip.width]

theorem lowCost (w : Witness M q b c t K i A) :
    3*(meetings M q i A (low (swap M) q) : ℝ) ≤
      max (4*root K-7) 0 * (mass M A (low (swap M) q) : ℝ) + 4*variance M q c := by
  have e (j) (hj : j ∈ low (swap M) q) :
      3*((deg (swap M) A j * (freq M q i j - 1) : ℤ) : ℝ) ≤
      max (4*root K-7) 0 * (deg (swap M) A j : ℝ) + 4*((err M q c j ^ 2 : ℤ) : ℝ) := by
    have s : line M q i ⊆ low M q := fun _ h => subLine w.ordinary h
    have a : 0 ≤ deg (swap M) A j := sum_nonneg fun _ _ => d.free.nonneg _ _
    have b : deg (swap M) A j ≤ freq M q i j := monoDegree d.free.flip w.onLine j
    have l := d.lowDegree j (by have := (mem_filter.mp hj).2; unfold loss; omega)
    have v : (freq M q i j : ℝ) ≤ deg (swap M) (low M q) j := by
      exact_mod_cast (monoDegree d.free.flip s j)
    push_cast
    exact numerical (by exact_mod_cast a) (by exact_mod_cast b) (v.trans l)
  have a := sum_le_sum e
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,
    ←Int.cast_sum,←Int.cast_sum,←Int.cast_sum,←meetings,←mass,←turn M] at a
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show ((∑ j ∈ low (swap M) q, err M q c j ^ 2 : ℤ) : ℝ) ≤ variance M q c by
      exact_mod_cast partialSum (M := M) (q := q) (c := c) (low (swap M) q)) (by norm_num)))

theorem errorSum (w : Witness M q b c t K i A) :
    ((∑ x ∈ A, err (swap M) q b x : ℤ) : ℝ) ≤ q*root K := by
  have v : ((∑ x ∈ A, err (swap M) q b x : ℤ) : ℝ)^2 ≤
      (A.card : ℝ)*((q+(K:ℝ))*K) := by exact_mod_cast d.flip.cs A
  have k := d.range.realK
  have p := d.range.realPos
  have z : (A.card : ℝ)*((q+(K:ℝ))*K) ≤ (q*root K)^2 := by
    rw [mul_pow,d.range.sq]
    have l : 0 ≤ ((q:ℝ)+K)*K := by
      have p' : (0:ℝ) ≤ K := by linarith
      positivity
    linarith only [mul_le_mul_of_nonneg_right w.upper l,
      mul_le_mul_of_nonneg_left d.range.varianceMax p.le,mul_nonneg (sq_nonneg (q:ℝ))
        (show (0:ℝ) ≤ K by linarith only [k])]
  have a := mul_nonneg p.le (show 0 ≤ root K by linarith only [d.range.unit])
  exact (le_abs_self _).trans ((sq_le_sq.mp (v.trans z)).trans (abs_of_nonneg a).le)

theorem lowMass (w : Witness M q b c t K i A) :
    6*(mass M A (low (swap M) q) : ℝ) ≤ q*(11*root K-5) := by
  have h (x) (hx : x ∈ A) :
      (deg M (low (swap M) q) x : ℝ) ≤ root K-1+(err (swap M) q b x : ℝ) :=
    d.flip.lowDegree x (mem_filter.mp (w.eligible hx)).2.ge
  have a := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←Int.cast_sum,←Int.cast_sum,←mass] at a
  linarith only [a,d.errorSum w,mul_le_mul_of_nonneg_right w.upper (sub_nonneg.mpr d.range.unit)]

end Dense
end PlaneCompletion.Recovery
