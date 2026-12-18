module

public import PlaneCompletion.Concentration

@[expose] public section

/-! Recover the heavy vertex counts, and estimate the variance of their
neighbourhood sizes using ordered pairs. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Uniform

variable {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
theorem secondMoment (f : Free M) (S : Finset α) (B : Finset β) :
    mass M S B ^ 2 - B.card * mass M S B ≤ (B.card:ℤ)*S.card*(S.card-1 : ℤ) := by
  let x := deg (swap M) S
  have t : ∑ j ∈ B, x j*(x j-1) ≤ (S.card:ℤ)*(S.card-1) :=
    f.cross B (Subset.refl S)
  have cs := sum_mul_sq_le_sq_mul_sq B x (fun _ => (1:ℤ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at cs
  have eq : ∑ j ∈ B, x j*(x j-1) = (∑ j ∈ B, x j^2) - ∑ j ∈ B, x j := by
    rw [←sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [eq] at t
  rw [turn]
  change (∑ j ∈ B, x j)^2 - _ * ∑ j ∈ B, x j ≤ _
  linarith only [cs,mul_le_mul_of_nonneg_left t (Int.natCast_nonneg B.card)]

end PlaneCompletion.Uniform

namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

structure Dense (M : α → β → ℤ) (q b c t K : ℤ) : Prop where
  range : Range q b c t K
  free : Free M
  rows : (Fintype.card α : ℤ) = planeSize q-b
  cols : (Fintype.card β : ℤ) = planeSize q-c
  total : (q+1)*(planeSize q-b-c)-t ≤ mass M univ univ

def shift (M : α → β → ℤ) (q b c t : ℤ) :=
  ((high M q).card : ℤ) - base q b c t

def extra (M : α → β → ℤ) (q : ℤ) :=
  mass M (high M q) univ - (q+1)*(high M q).card

def load (M : α → β → ℤ) (q : ℤ) (j : β) :=
  deg (swap M) (high M q) j

def err (M : α → β → ℤ) (q c : ℤ) (j : β) :=
  |load M q j - (q+1-c)|

def variance (M : α → β → ℤ) (q c : ℤ) :=
  ∑ j, (err M q c j)^2

omit [Fintype α] in
theorem moment (f : Free M) (A : Finset α) (z : ℤ) :
    ∑ j, (deg (swap M) A j - z)^2 ≤
    (A.card : ℤ)*(A.card-1 : ℤ) - (2*z-1)*mass M A univ + Fintype.card β*z^2 := by
  have h := f.cross (univ : Finset β) (Subset.refl A)
  have eq (d : ℤ) : (d-z)^2 = d*(d-1)-(2*z-1)*d+z^2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ]
  rw [turn]
  unfold mass
  gcongr

omit [Fintype α] in
theorem cauchy (x : α → ℤ) (A : Finset α) :
    (∑ i ∈ A, x i)^2 ≤ (A.card : ℤ)*∑ i ∈ A, (x i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℤ)) x
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using h

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem flip : Dense (swap M) q c b t K :=
  ⟨d.range.flip,d.free.flip,d.cols,d.rows,by rw [←turn M]; linarith only [d.total]⟩

theorem lower : q*((univ : Finset α).card : ℤ) + base q b c t ≤ mass M univ univ := by
  rw [card_univ,d.rows,base]
  linarith only [d.total]

theorem many : 0 < ((high M q).card : ℤ) :=
  hpos M univ univ q (by linarith only [d.lower,d.range.positive])

omit d in
theorem excess : 0 ≤ extra M q := sub_nonneg.mpr (totals M univ univ q).1

theorem highMass : base q b c t ≤ ∑ i ∈ high M q, (deg M univ i - q) := by
  rw [sum_sub_distrib,←mass,sum_const,nsmul_eq_mul]
  exact (show _ ≤ mass M (high M q) univ - _ from by
    linarith only [d.lower,(totals M univ univ q).2])

theorem shortfall :
    ∑ i ∈ low M q, (q-deg M univ i) ≤ shift M q b c t + extra M q := by
  have h := splitSum M univ univ q (deg M univ)
  change mass M (high M q) univ + mass M (low M q) univ = mass M univ univ at h
  have z : ((high M q).card : ℤ) + (low M q).card = (univ : Finset α).card :=
    splitCard M univ univ q
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mass,shift,extra]
  linarith only [d.lower,h,congrArg (q * ·) z]

theorem nonneg : 0 ≤ shift M q b c t + extra M q :=
  (sum_nonneg (fun _ h => sub_nonneg.mpr (le_of_not_gt (mem_filter.mp h).2))).trans d.shortfall

theorem rowMoment :
    ∑ i, (deg M univ i-q)^2 ≤ (b+2)*planeSize q := by
  have e := moment d.free.flip univ q
  rw [←turn M,card_univ,d.cols,d.rows,show swap (swap M) = M by rfl] at e
  have h := d.lower
  rw [card_univ,d.rows] at h
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*q-1 by linarith only [d.range.order])
  have z := mul_nonneg d.range.cols (show 0 ≤ q+2-c by
    linarith only [d.range.col,d.range.holes,d.range.small,d.range.pos])
  have v := mul_nonneg (show 0 ≤ q by linarith only [d.range.order])
    (show 0 ≤ q-2*t by linarith only [d.range.row,d.range.rows,d.range.small,d.range.pos])
  unfold base planeSize at *
  linarith only [d.range.rows,d.range.holes,d.range.order,e,z,v,a]

theorem ratio : 2*(planeSize q-c) ≤ (q+4-3*c)*(high M q).card := by
  apply d.range.enough (Int.natCast_nonneg _)
  have h : ∑ i ∈ high M q, (deg M univ i-q)^2 ≤ (b+2)*planeSize q :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans d.rowMoment
  exact (pow_le_pow_left₀ d.range.positive.le d.highMass 2).trans
    ((cauchy (fun i => deg M univ i-q) _).trans
      (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)))

theorem bounds : shift M q b c t + extra M q ≤ K ∧ extra M q ≤ 2*K := by
  apply d.range.bound (by simp [shift]) d.many (excess (M := M) (q := q)) d.nonneg d.ratio
  have h := Uniform.secondMoment d.free (high M q) univ
  rw [card_univ,d.cols] at h
  rw [extra,add_sub_cancel]
  exact h

theorem centred :
    variance M q c ≤ q*(t+b+c*(c-1)-shift M q b c t)+(b+t-shift M q b c t)^2-
      c*(c-1)^2-(2*q+1-2*c)*extra M q := by
  have e := moment d.free (high M q) (q+1-c)
  rw [d.cols] at e
  simp only [variance,err,sq_abs,load]
  apply e.trans_eq
  unfold extra shift base planeSize
  ring

theorem varianceBound : variance M q c ≤ (q+K)*K :=
  d.range.variance (excess (M := M) (q := q)) d.nonneg d.bounds d.centred

theorem loadBound (j : β) : 11*q < 18*load M q j := by
  apply d.range.many
  rw [←sq_abs]
  exact (single_le_sum (f := fun k => (err M q c k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans d.varianceBound

end Dense
end PlaneCompletion.Recovery
