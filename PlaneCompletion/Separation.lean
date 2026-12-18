module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import PlaneCompletion.Differences

@[expose] public section

/-! Lower bounds on the two set differences, by averaging twice. Only
these numerical estimates and the final comparison need real numbers. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

def root (K : ℤ) := Real.sqrt (K : ℝ)

def margin (q K : ℤ) : ℝ := 5*(q : ℝ)/6+1-7*root K/3

namespace Range
variable (r : Range q b c t K)
include r

theorem realQ : (9:ℝ) ≤ q := by exact_mod_cast r.order
theorem realK : (1:ℝ) ≤ K := by exact_mod_cast r.pos
theorem limit : (9:ℝ)*K ≤ q := by exact_mod_cast r.small
theorem sq : (root K)^2 = K := Real.sq_sqrt (by linarith only [r.realK])
theorem unit : 1 ≤ root K := by
  nlinarith only [r.realK,r.sq,show 0 ≤ root K from Real.sqrt_nonneg _]
theorem width : (b : ℝ) ≤ root K := by
  have v : (b : ℝ)^2 ≤ K := by exact_mod_cast (show b^2 ≤ K by linarith only [r.br,r.holes])
  nlinarith only [v,r.sq,r.unit]
theorem realPos : (0:ℝ) < q := by linarith only [r.realQ]

theorem marginBounds : (K : ℝ) < margin q K ∧ margin q K ≤ 5*(q:ℝ)/6 := by
  unfold margin
  constructor <;> nlinarith only [r.limit,r.sq,r.unit]

theorem varianceMax : (9:ℝ)*(q+(K:ℝ))*K ≤ 10*q*(K:ℝ) := by
  linarith only [mul_le_mul_of_nonneg_right r.limit (show (0:ℝ) ≤ K by linarith only [r.realK])]

theorem rough {n m e z : ℤ} (small : 6*z < q) (lo : 4*q < 9*n)
    (avg : n*(q+1-b-z-m) ≤ e) (cs : e^2 ≤ n*((q+K)*K)) :
    5*q < 8*m := by
  have h : 5* (e:ℝ) < 8*n*root K := by
    have a : 4*(q:ℝ) < 9*n := by exact_mod_cast lo
    have b : (e:ℝ)^2 ≤ n*((q+(K:ℝ))*K) := by exact_mod_cast cs
    have p : (0:ℝ) < n := by linarith only [a,r.realPos]
    have t : (0:ℝ) < K := by linarith only [r.realK]
    have l : 25*((q+(K:ℝ))*K) < 64*n*(root K)^2 := by
      rw [r.sq]
      linarith only [r.varianceMax,mul_lt_mul_of_pos_right a t,mul_pos r.realPos t]
    have v := mul_lt_mul_of_pos_left l p
    have pos := mul_pos p (show 0 < root K by linarith only [r.unit])
    nlinarith only [b,v,pos]
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := r.order; omega)
  have p : (n:ℝ)*(q+1-(b:ℝ)-z-m) ≤ e := by exact_mod_cast avg
  have v : 5*((q:ℝ)+1-b-z-m) < 8*root K := by
    apply lt_of_mul_lt_mul_left _ npos.le
    linarith only [h,p]
  have sz : 6*(z:ℝ) < q := by exact_mod_cast small
  have e : 5*(q:ℝ) < 8*m := by
    linarith only [v,sz,r.limit,r.sq,r.width,r.unit,sq_nonneg (root K-1)]
  exact_mod_cast e

theorem sharp {n m e z : ℤ} (small : 6*z < q) (lo : 5*q < 8*n)
    (avg : n*(q+1-b-z-m) ≤ e) (cs : e^2 ≤ n*((q+K)*K)) :
    margin q K < m := by
  have a : 5*(q:ℝ) < 8*n := by exact_mod_cast lo
  have p : (0:ℝ) < n := by linarith only [a,r.realPos]
  have h : 3*(e:ℝ) < 4*n*root K := by
    have b : (e:ℝ)^2 ≤ n*((q+(K:ℝ))*K) := by exact_mod_cast cs
    have t : (0:ℝ) < K := by linarith only [r.realK]
    have l : 9*((q+(K:ℝ))*K) < 16*n*(root K)^2 := by
      rw [r.sq]
      linarith only [r.varianceMax,mul_lt_mul_of_pos_right a t]
    have v := mul_lt_mul_of_pos_left l p
    have pos := mul_pos p (show 0 < root K by linarith only [r.unit])
    nlinarith only [b,v,pos]
  have le : (n:ℝ)*(q+1-(b:ℝ)-z-m) ≤ e := by exact_mod_cast avg
  have v : 3*((q:ℝ)+1-b-z-m) < 4*root K := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [h,le]
  have sz : 6*(z:ℝ) < q := by exact_mod_cast small
  unfold margin
  linarith only [v,sz,r.width]

end Range

variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

theorem Dense.difference (d : Dense M q b c t K) (hi : i ∈ ord M q) (hx : x ∈ ord M q)
    (ne : line M q i ≠ line M q x) :
    margin q K < ((diff M q i x).card : ℝ) := by
  have e := d.range.rough d.small (d.distinct hi hx ne) (d.average hi hx) (d.flip.cs _)
  simpa using d.range.sharp d.small e (d.average hx hi) (d.flip.cs _)

end PlaneCompletion.Recovery
