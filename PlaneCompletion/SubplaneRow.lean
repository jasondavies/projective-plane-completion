module

public import PlaneCompletion.AffineShape

@[expose] public section

/-! Replacing the lines of a subplane by a single long row realises the
affine bound in the unique exceptional case below q² rows. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {m s : ℤ}

theorem subplaneRow (hs : 2 ≤ s) (eq : q = s^2) (p : ContainsPlane q s) :
    RectExact (q^2+1-s) (planeSize q) (q*(q^2+1-s)+q^2+1) := by
  have hq : 2 ≤ q := by nlinarith [hs]
  have cap := oneSidedUpper (m := q^2+1-s) hq (by unfold planeSize; omega)
  rw [max_eq_right (show q^2+1-s ≤ q^2+1 by omega),←add_assoc (q*(q^2+1-s))] at cap
  obtain ⟨α,β,M,A,P,B,D,g,h,sub,inside⟩ := p
  let R := A \ P
  let N : Option R → β → ℤ
    | none,j => if j ∈ D then 1 else 0
    | some i,j => M i.val j
  have cross (i : R) (x y : β) (a : N none x = 1) (b : N (some i) x = 1)
      (c : N none y = 1) (d : N (some i) y = 1) : x = y := by
    by_contra ne
    have hx : x ∈ D := by simpa [N] using a
    have hy : y ∈ D := by simpa [N] using c
    obtain ⟨j,hj,w,v⟩ := h.flip.join hx hy ne
    have n : j ≠ i.val := fun z => (mem_sdiff.mp i.property).2 (z ▸ hj)
    exact ne (g.free.rect (j := x) (j' := y) n w b v d)
  have f : Free N := by
    refine ⟨?_,?_⟩
    · rintro (_|i) j
      · simp only [N]; split <;> simp
      exact g.free.bit _ _
    rintro (_|i) (_|j) x y n a b c d
    · contradiction
    · exact cross j x y a b c d
    · exact cross i x y b a d c
    exact g.free.rect (i := i.val) (i' := j.val) (j := x) (j' := y)
      (fun z => n (congrArg some (Subtype.ext z))) a b c d
  have size : (Fintype.card R : ℤ) = q^2-s := by
    rw [Fintype.card_coe,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
      g.rows,h.rows,planeSize,planeSize]
    linarith only [eq]
  refine ⟨cap,_,_,N,univ,B,f,?_,g.cols,?_⟩
  · rw [card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one,size]; ring
  have old (i : R) : deg N B (some i) = q+1 := g.row _ (mem_sdiff.mp i.property).1
  have row : deg N B none = planeSize s := by
    simp only [deg,N,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr inside,h.cols]
  rw [mass,Fintype.sum_option,row,sum_congr rfl (fun i _ => old i),
    sum_const,nsmul_eq_mul,card_univ,size,planeSize]
  linarith only [eq]

theorem belowAffineIff (hq : 2 ≤ q) (lo : 2 ≤ m) (hi : m < q^2) :
    RectExact m (planeSize q) (q*m+q^2+1) ↔
      q = (q^2+1-m)^2 ∧ ContainsPlane q (q^2+1-m) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,f,a,b,e⟩
    exact affineEquality hq lo hi f a b e.ge
  rintro ⟨z,p⟩
  have a := subplaneRow (by omega : 2 ≤ q^2+1-m) z p
  rwa [sub_sub_cancel] at a

theorem squareOrder {s : ℕ} (h : IsPrimePow s) :
    let q := (s:ℤ)^2
    RectExact (q^2+1-s) (planeSize q) (q*(q^2+1-s)+q^2+1) :=
  subplaneRow (by have := h.one_lt; omega) rfl (embedded h (by decide : 0 < 2))

/-- The Fano subplane gives one extra mark at this order. -/
theorem exact15by21 : RectExact 15 21 77 := by
  have h := squareOrder Nat.prime_two.isPrimePow
  exact h

theorem beforeAffine (hq : 2 ≤ q) (p : HasPlane q) :
    RectExact (q^2-1) (planeSize q) ((q+1)*(q^2-1)+1+(if q=4 then 1 else 0)) := by
  by_cases z : q = 4
  · subst q
    exact exact15by21
  rw [ite_eq_right z,add_zero,show (q+1)*(q^2-1)+1 = q*(q^2-1)+q^2 by ring]
  have cap : RectUpper (q^2-1) (planeSize q) (q*(q^2-1)+q^2) := by
    refine belowAffine hq (by nlinarith) (by omega) ?_
    rintro ⟨e,_⟩
    rw [show q^2+1-(q^2-1)=2 by ring] at e
    exact z e
  obtain ⟨_,α,β,M,A,B,f,a,b,e⟩ := affineExact hq p
  have pick : ∃ i ∈ A, deg M B i ≤ q+1 := by
    by_contra! bad
    have h := sum_le_sum (s := A) (fun i hi => show q+2 ≤ deg M B i by have := bad i hi; omega)
    rw [sum_const,nsmul_eq_mul,a,←mass,e] at h
    nlinarith
  obtain ⟨i,hi,d⟩ := pick
  have r : ((A.erase i).card : ℤ) = q^2-1 := by
    rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one,a]
  refine ⟨cap,α,β,M,A.erase i,B,f,r,b,le_antisymm (cap M _ _ f r b) ?_⟩
  rw [mass,sum_erase_eq_sub hi,←mass,e]
  linarith only [d]

end PlaneCompletion.Recovery
