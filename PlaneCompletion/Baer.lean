module

public import PlaneCompletion.SingleLine
public import PlaneCompletion.OneSided
public import PlaneCompletion.Subfield

@[expose] public section

/-! The exceptional row is precisely the point set of a subplane of order k
inside a plane of order k². Remove it, then restore the missing lines. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide.Boundary

variable {β : Type} [Fintype β] {F : Finset (Finset β)}
  {L K : Finset β} {q k : ℤ} {x y z : β}

namespace Single
variable (g : Single q k F L)
include g

theorem equalGap (hk : 2 ≤ k) (hx : x ∈ L) : gap q F x = k-1 := by
  have e := single_le_sum (s := L) (fun y h => sub_nonneg.mpr (g.minimum h)) hx
  rw [g.spare] at e
  have := g.square hk
  have := g.minimum hx
  omega

theorem hits (hk : 2 ≤ k) : Intersecting (F.erase L) := by
  intro K h J j d
  obtain ⟨n,a⟩ := mem_erase.mp h
  obtain ⟨x,e⟩ := card_pos.mp (show 0 < (K ∩ L).card by rw [g.transverse a n]; decide)
  obtain ⟨i,u⟩ := mem_inter.mp e
  have v : ∑ z ∈ K, gap q F z = (q-1)*excess q K+k-1 := by
    rw [sum_eq_single_of_mem x i,g.equalGap hk u,g.zero a n]; ring
    intro y hy ne
    exact g.gapOff fun b => ne (card_le_one.mp (g.base.linear a g.mem n)
      y (mem_inter.mpr ⟨hy,b⟩) x e)
  have ne : J ≠ K := fun r => disjoint_left.mp d i (r.symm ▸ i)
  have p := (g.lineCount a).2 v J (mem_erase.mp j).2 ne
  rw [disjoint_iff_inter_eq_empty.mp d.symm] at p
  simp at p

theorem regular : Core q (q+1+k) (F.erase L) := by
  refine ⟨g.order,g.base.points,?_,?_,fun _ a _ b =>
    g.base.linear (mem_erase.mp a).2 (mem_erase.mp b).2⟩
  · rw [card_erase_of_mem g.mem,Nat.cast_sub (card_pos.mpr ⟨L,g.mem⟩),
      Nat.cast_one,g.base.lines,planeSize]
    ring
  intro J hj
  have h := g.zero (mem_erase.mp hj).2 (mem_erase.mp hj).1
  exact sub_eq_zero.mp h

theorem extend (hk : 2 ≤ k) :
    ∃ T, Core q 0 T ∧ F.erase L ⊆ T := by
  apply g.regular.restoreMany (r := q+1) (d := k) (by have := g.order; omega) le_rfl
    (by omega) (g.hits hk)
  have sub : univ \ L ⊆ singles q (F.erase L) := by
    intro z hz
    have c := (mem_sdiff.mp hz).2
    have a : pencil (F.erase L) z = pencil F z := by
      ext J
      simp only [pencil,mem_filter,mem_erase]
      grind
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have b := g.gapOff c
    rw [defect,a]
    unfold gap at b
    omega
  refine le_trans ?_ (Int.ofNat_le.mpr (card_le_card sub))
  rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,g.base.points,g.length,planeSize]
  have := g.square hk
  have lo : 2 ≤ q-k := by nlinarith only [this,hk]
  linarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ q by omega),lo]

/-- A specific completion of the ordinary lines. Its extra lines on the long
row form a plane, with no choice of a coordinate field. -/
theorem recover (hk : 2 ≤ k) :
    ∃ (T : Finset (Finset β)) (A : Finset T),
      Core q 0 T ∧ F.erase L ⊆ T ∧ Plane k (entry T) A L ∧
        ∀ J : T, J ∈ A ↔ J.val ∉ F.erase L := by
  obtain ⟨T,t,s⟩ := g.extend hk
  let U := univ.filter fun J : T => J.val ∈ F.erase L
  have im : U.image Subtype.val = F.erase L := by
    ext J
    simp [U]
    grind
  have sz : (U.card : ℤ) = q^2-k := by
    rw [←card_image_of_injective _ (Subtype.val_injective (p := (· ∈ T))),im,g.regular.lines,
      planeSize]
    ring
  have one (J : T) (h : J ∈ U) : deg (entry T) L J = 1 := by
    obtain ⟨a,b⟩ := mem_erase.mp (mem_filter.mp h).2
    simp only [deg,entry,sum_boole,filter_mem_eq_inter,inter_comm L,g.transverse b a,Nat.cast_one]
  have old : mass (entry T) U L = q^2-k := by
    rw [mass,sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one,sz]
  have cols : (L.card : ℤ) = planeSize k := by
    rw [g.length,g.square hk,planeSize]; ring
  have rows : ((univ \ U).card : ℤ) = planeSize k := by
    rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
      t.plane.rows,sz,planeSize,planeSize]
    linarith only [g.square hk]
  refine ⟨T,univ \ U,t,s,t.plane.free.planeAt (by omega) rows cols ?_,fun J => ?_⟩
  · have whole : mass (entry T) univ L = planeSize k*(q+1) := by
      rw [turn,mass,sum_congr rfl (fun z (_ : z ∈ L) => t.plane.col z (mem_univ _)),
        sum_const,nsmul_eq_mul,cols]
    have a : mass (entry T) (univ \ U) L =
        mass (entry T) univ L-mass (entry T) U L := sum_sdiff_eq_sub (subset_univ _)
    rw [a,old,whole,g.square hk,planeSize]
    exact le_of_eq (by ring)
  simp [U]

theorem subplane (hk : 2 ≤ k) : ContainsPlane q k := by
  obtain ⟨T,A,h,_,p,_⟩ := g.recover hk
  exact ⟨_,_,entry T,univ,A,univ,L,h.plane,p,subset_univ _,subset_univ _⟩

end Single
end PlaneCompletion.OneSide.Boundary
