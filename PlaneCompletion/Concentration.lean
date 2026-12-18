module

public import PlaneCompletion.Recognition

@[expose] public section

/-! Theorem 5. Bounds for a rectangular array close to the deletion count.
K can be any integer from max(b,c)²+t to q/9, with K positive. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

structure Range (q b c t K : ℤ) : Prop where
  rows : 0 ≤ b
  cols : 0 ≤ c
  holes : 0 ≤ t
  pos : 1 ≤ K
  small : 9*K ≤ q
  br : b^2+t ≤ K
  cr : c^2+t ≤ K

def base (q b c t : ℤ) := planeSize q-b-(q+1)*c-t

namespace Range
variable (r : Range q b c t K)
include r

theorem flip : Range q c b t K :=
  ⟨r.cols,r.rows,r.holes,r.pos,r.small,r.cr,r.br⟩

theorem order : 9 ≤ q := by linarith only [r.pos,r.small]
theorem row : b+t ≤ K := by linarith only [r.br,cons (b-1)]
theorem col : c+t ≤ K := r.flip.row
theorem quarter : 4*(b-1) ≤ K := by linarith only [r.br,r.holes,sq_nonneg (b-2)]
theorem sum : b+c+t ≤ K+1 := by
  rcases le_total b c with h|h
  · linarith only [h,r.cr,sq_nonneg (c-1)]
  · linarith only [h,r.br,sq_nonneg (b-1)]

theorem budget : t+b+c*(c-1) ≤ K := by
  rcases le_total b c with h|h
  · linarith only [h,r.cr]
  · nlinarith only [r.br,cons (b-c-1),mul_nonneg r.cols (sub_nonneg.mpr h)]

theorem lower : 8*q^2 ≤ 9*base q b c t := by
  unfold base planeSize
  nlinarith only [r.sum,r.small,r.col,r.holes,r.order,mul_nonneg
    (show 0 ≤ q-9*c by linarith only [r.small,r.col,r.holes]) (show 0 ≤ q by linarith only [r.order])]

theorem positive : 0 < base q b c t := by nlinarith only [r.lower,r.order]

theorem ratio : 72*planeSize q ≤ 91*base q b c t := by
  have e := r.lower
  unfold planeSize
  linarith only [e, mul_nonneg (show 0 ≤ q-9 by linarith only [r.order])
    (show 0 ≤ 10*q+9 by linarith only [r.order])]

theorem slope : 10*(b+2) ≤ 3*(q+4-3*c) := by
  have := r.small; have := r.pos; have := r.row; have := r.col; have := r.holes
  omega

/-- A first Cauchy bound makes the coefficient of excess positive. -/
theorem enough {h : ℤ} (n : 0 ≤ h)
    (a : base q b c t ^ 2 ≤ h*((b+2)*planeSize q)) :
    2*(planeSize q-c) ≤ (q+4-3*c)*h := by
  have N : 0 < planeSize q := by unfold planeSize; nlinarith [r.order]
  have sq : 3*planeSize q^2 ≤ 5*base q b c t^2 := by
    have z := mul_nonneg (sub_nonneg.mpr r.ratio)
      (show 0 ≤ 91*base q b c t + 72*planeSize q by linarith only [r.positive,N])
    linarith only [z,sq_nonneg (base q b c t)]
  have t' : 3*planeSize q ≤ 5*h*(b+2) := by
    apply le_of_mul_le_mul_right _ N
    linarith only [a,sq]
  linarith only [t',mul_le_mul_of_nonneg_right r.slope n,r.cols]

theorem bound {h P u : ℤ} (eh : h = base q b c t + u) (hp : 0 < h)
    (pp : 0 ≤ P) (up : 0 ≤ u+P) (coef : 2*(planeSize q-c) ≤ (q+4-3*c)*h)
    (cs : ((q+1)*h+P)^2-(planeSize q-c)*((q+1)*h+P) ≤ (planeSize q-c)*h*(h-1)) :
    u+P ≤ K ∧ P ≤ 2*K := by
  have eq : (planeSize q-c)*q-(q+c)*base q b c t =
      (q+c)*(t+b+c*(c-1))-c*(c-1)^2 := by unfold base planeSize; ring
  have qc : 0 < q+c := by linarith only [r.cols,r.order]
  have lim : (planeSize q-c)*q-(q+c)*base q b c t ≤ (q+c)*K := by
    rw [eq]
    exact (sub_le_self _ (mul_nonneg r.cols (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left r.budget qc.le)
  have e : 2*(u+P)+P ≤ 2*K := by
    apply le_of_mul_le_mul_left _ (mul_pos hp qc)
    have z := mul_le_mul_of_nonneg_right lim hp.le
    have d := mul_le_mul_of_nonneg_right coef pp
    have v := congrArg (fun x => (q+c)*h*x) eh
    unfold planeSize at z d cs
    linarith only [cs,z,d,v,sq_nonneg P]
  omega

theorem variance {u P V : ℤ} (pp : 0 ≤ P) (up : 0 ≤ u+P)
    (bounds : u+P ≤ K ∧ P ≤ 2*K)
    (v : V ≤ q*(t+b+c*(c-1)-u)+(b+t-u)^2-c*(c-1)^2-(2*q+1-2*c)*P) :
    V ≤ (q+K)*K := by
  have w : (b+t-u)^2 ≤ (K+P)^2 := by
    rw [sq_le_sq]
    exact (abs_le.mpr (by constructor <;> linarith only [r.row,r.rows,r.holes,up,bounds.1,pp])).trans
      (le_abs_self _)
  have z := mul_nonneg (show 0 ≤ q+1-2*c-2*K-P by
    linarith only [bounds.2,r.small,r.col,r.holes,r.pos]) pp
  have e := mul_le_mul_of_nonneg_left (show t+b+c*(c-1)-u ≤ K+P by
    linarith only [r.budget,up]) (show 0 ≤ q by linarith only [r.order])
  linarith only [w,v,z,e,mul_nonneg r.cols (sq_nonneg (c-1))]

theorem varianceFull {u V : ℤ} (up : 0 ≤ u) (ub : u ≤ K)
    (v : V ≤ q*(t+b+c*(c-1)-u)+(b+t-u)^2-c*(c-1)^2-(2*q+1-2*c)*0) :
    V ≤ (q+K)*K-q*u := by
  have w : (b+t-u)^2 ≤ K^2 := by
    rw [sq_le_sq]
    exact (abs_le.mpr (by constructor <;> linarith only [r.row,r.rows,r.holes,up,ub])).trans
      (le_abs_self _)
  linarith only [w,v,mul_nonneg r.cols (sq_nonneg (c-1)),
    mul_le_mul_of_nonneg_left r.budget (show 0 ≤ q by linarith only [r.order])]

theorem many {x : ℤ} (v : (x-(q+1-c))^2 ≤ (q+K)*K) : 11*q < 18*x := by
  have a : 81*(q+K)*K ≤ 10*q^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr r.small)
      (show 0 ≤ 10*q+9*K by linarith only [r.order,r.pos])]
  have e : 36*(q+1-c-x) < 13*q := by
    by_contra! bad
    linarith only [a,v,mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ 36*(q+1-c-x)+13*q by linarith only [bad,r.order]),r.order,
      sq_nonneg (q-1)]
  linarith only [e,r.flip.quarter,r.small]

end Range
end PlaneCompletion.Recovery
