module

public import PlaneCompletion.SwitchBlocks

@[expose] public section

/-! Nested complements produce a non-completable square with bounded degrees. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
variable {t : ℕ} {l : ℤ}

def nestedCount (x l : ℤ) := x^6 + x^3 + x - l*(2*x^2-2*x+3)

theorem nestedBlock (ht : IsPrimePow t) (lo : 0 ≤ l) (hi : 2*l < t) :
    Block ((t:ℤ)^6) ((t:ℤ)^4-l+1) ((t:ℤ)^4-l+1) (nestedCount t l) := by
  obtain ⟨_,M,A,B,C,a,b,c,d,f⟩ := tower ht (by decide : 0 < 2) (by decide : 0 < 3)
  have lt := ht.one_lt
  obtain ⟨P,u,T,v,x,y,e⟩ := c.star (by omega) ((t:ℤ)-l).toNat (by omega)
  have h : (((t:ℤ)-l).toNat:ℤ) = t-l := by omega
  rw [h] at x y e
  obtain ⟨m,n,w⟩ := c.delete u v x y e
  obtain ⟨m',n',w'⟩ := b.delete (sdiff_subset.trans f) (sdiff_subset.trans f) m n w
  rw [←pow_mul] at a
  refine ⟨_,_,M,A,B \ (C \ P),A,B \ (C \ T),a,sdiff_subset.trans d,sdiff_subset.trans d,?_,?_,?_⟩
  · rw [m']; unfold side; ring
  · rw [n']; unfold side; ring
  · rw [w']; unfold bound side nestedCount; ring

private theorem margins {x l : ℤ} (hx : 2 ≤ x) (lo : 0 ≤ l) (hi : 2*l < x) :
    x^6+x^2+1 < nestedCount x l ∧ nestedCount x l < (x^4-l+1)*(x^2+1) ∧
    0 ≤ x^4-l ∧ x^4-l ≤ x^4 := by
  have u : x ≤ x^4 := by simpa using pow_le_pow_right₀ (show 1 ≤ x by omega) (show 1 ≤ 4 by decide)
  refine ⟨?_,?_,by omega,by omega⟩
  · have a : 0 < 2*x^2-2*x+3 := by nlinarith [sq_nonneg (x-1)]
    unfold nestedCount
    linarith only [mul_nonneg (show 0 ≤ x-1-2*l by omega) a.le,
      mul_pos (show 0 < x-1 by omega) (show 0 < 2*x-1 by omega)]
  · have a : x^3 ≤ x^4 := pow_le_pow_right₀ (by omega) (by decide)
    unfold nestedCount
    linarith only [a, sq_nonneg (x-1),hx,mul_nonneg lo (show 0 ≤ x^2-2*x+2 by
      linarith only [sq_nonneg (x-1)])]

private theorem switchMargin {x d e : ℤ} (hx : 2 ≤ x) (hd : d ≤ x^4) (he : x^6 < e) :
    (x^6+1)*d+d-e < (x^6)^2-x^6 := by
  have a : 4 ≤ x^2 := by nlinarith
  have b : 16 ≤ x^4 := by nlinarith
  have m : x^4 ≤ x^6 := pow_le_pow_right₀ (by omega) (by decide)
  have u : 0 < x^6*(x^2-1)-2 := by
    linarith only [b,m,mul_nonneg (show 0 ≤ x^6 by omega) (show 0 ≤ x^2-4 by omega)]
  linarith only [he,mul_le_mul_of_nonneg_left hd (show 0 ≤ x^6+2 by omega),
    mul_pos (show 0 < x^4 by omega) u]

theorem nestedSwitch (ht : IsPrimePow t) :
    let b := (t:ℤ)^4-((t:ℤ)-1)/2
    let q := (t:ℤ)^6
    ∃ e, 2 ≤ e ∧ BoundedObstruction q b b (baseline q b b+e) := by
  let l := ((t:ℤ)-1)/2
  have h : 2 ≤ (t:ℤ) := by have := ht.one_lt; omega
  have lo : 0 ≤ l := by omega
  have hi : 2*l < t := by omega
  obtain ⟨large,small,d,z⟩ := margins h lo hi
  obtain ⟨e,w,a⟩ := (nestedBlock ht lo hi).omitRow small
  have u : (t:ℤ)^4 ≤ (t:ℤ)^6 := pow_le_pow_right₀ (by omega) (by decide)
  have v : (t:ℤ) ≤ (t:ℤ)^4 := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ t by omega) (show 1 ≤ 4 by decide)
  dsimp only
  refine ⟨e-(t:ℤ)^6,by omega,?_⟩
  rw [←add_sub_assoc]
  exact w.switched (by omega) (z.trans u) d (switchMargin h z (by omega))

end PlaneCompletion.Recovery
