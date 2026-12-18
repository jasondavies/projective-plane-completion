module

public import PlaneCompletion.MeetingCosts

@[expose] public section

/-! Theorem 5. The meeting counts force agreement of the traces, so
the completion criterion applies after setting aside the exceptional rows. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

theorem Range.impossible {u V : ℝ} (r : Range q b c t K)
    (pos : 0 ≤ u) (var : V ≤ (q+(K:ℝ))*K-q*u)
    (le : 18*(margin q K*(margin q K-u)) ≤
      9*(q:ℝ)*K+51*V+max (4*root K-7) 0*q*(11*root K-5)) : False := by
  have small := mul_le_mul_of_nonneg_right r.marginBounds.2 pos
  have bound : 18*margin q K^2 ≤
      9*(q:ℝ)*K+51*((q+(K:ℝ))*K)+max (4*root K-7) 0*q*(11*root K-5) := by
    linarith only [small,le,var,mul_nonneg r.realPos.le pos]
  have low : (q:ℝ)*(25*(K:ℝ)/4+5/3-35*root K/9) ≤ margin q K^2 := by
    unfold margin
    linarith only [mul_le_mul_of_nonneg_left r.limit r.realPos.le,sq_nonneg (1-7*root K/3)]
  have e : 281*(K:ℝ)-420*root K+180 ≤ 6*max (4*root K-7) 0*(11*root K-5) := by
    apply le_of_mul_le_mul_left _ r.realPos
    linarith only [bound,low,r.varianceMax]
  rw [←r.sq] at e
  rcases le_total (4*root K-7) 0 with h|h
  · rw [max_eq_right h] at e
    linarith only [e,r.unit,sq_nonneg (root K-1)]
  rw [max_eq_left h] at e
  linarith only [e,r.unit,sq_nonneg (root K)]

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem agree : bad M q = ∅ := by
  by_contra n
  obtain ⟨i,A,w⟩ := d.chooseBad (ne_empty_iff_nonempty.mp n)
  have split : meetings M q i A (high (swap M) q) + meetings M q i A (low (swap M) q) =
      meetings M q i A univ := splitSum (swap M) univ univ q _
  have l := d.lowerMeet w
  rw [←split,Int.cast_add] at l
  have z : (0:ℝ) ≤ shift M q b c t := by exact_mod_cast d.limits.1
  have v : (variance M q c : ℝ) ≤ (q+(K:ℝ))*K-q*(shift M q b c t : ℝ) := by
    exact_mod_cast d.varianceFull
  have m : 0 < margin q K := by linarith only [d.range.marginBounds.1,d.range.realK]
  have a : 2*(meetings M q i A (high (swap M) q) : ℝ) ≤ (q:ℝ)*K+3*variance M q c := by
    exact_mod_cast d.highCost w
  apply d.range.impossible z v
  linarith only [l,a,d.lowCost w,mul_lt_mul_of_pos_right w.lower m,
    mul_le_mul_of_nonneg_left (d.lowMass w) (le_max_right (4*root K-7) 0)]

theorem criterion : Criterion M q c (retained M q) where
  free := d.free
  columns := d.cols
  bounded i _ := d.bounded i
  meets _ _ z _ hx := onRetained hx ((d.full _).mpr z)
  fixed j := Or.inr (d.fixed j)
  first := d.first
  isolate _ hi _ := d.isolate hi
  agrees := by
    intro i hi x hx e
    by_contra ne
    have h : i ∈ bad M q := mem_filter.mpr ⟨hi,x,hx,e,Ne.symm ne⟩
    rw [d.agree] at h
    contradiction

theorem recognise : UniqueCompletion q M := by
  have h := d.range
  have := h.order; have := h.pos; have := h.small
  have := h.rows; have := h.row; have := h.holes; have := d.small
  apply d.criterion.recognise (r := b+(omitted M q).card)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · rw [retained,card_sdiff_of_subset (subset_univ _),
      Nat.cast_sub (card_le_card (subset_univ _)),card_univ,d.rows]
    ring
  · intro i _
    have := d.degree i
    omega

end Dense

/-- An array retaining all columns has the same uniqueness property
even if the competing plane uses a different type of column labels. -/
theorem allColumns (hq : 2 ≤ q) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (lim : b+t < q) (f : Free M)
    (na : (Fintype.card α : ℤ) = planeSize q-b) (nb : (Fintype.card β : ℤ) = planeSize q)
    (lo : (q+1)*(planeSize q-b)-t ≤ mass M univ univ) : UniqueCompletion q M := by
  obtain ⟨T,u,s,unique⟩ := oneSidedCompletion hq hb ht lim f na nb lo
  refine ⟨T,β,inferInstance,inferInstance,entry T,u,Embedding.refl β,
    ⟨s.plane,s.keeps⟩,?_⟩
  intro γ δ _ _ N i j p
  have sz := p.plane.cols
  rw [card_univ] at sz
  let τ := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j.injective,by omega⟩)
  obtain ⟨σ,⟨a,e⟩,one⟩ := unique (fun x y => N x (τ y)) i ⟨p.permute τ,p.keeps⟩
  refine ⟨(σ,τ),⟨a,fun _ => rfl,e⟩,?_⟩
  rintro ⟨m,n⟩ ⟨r,z,g⟩
  have eq : n = τ := Equiv.ext (fun k => z k)
  subst n
  exact Prod.ext (one m ⟨r,g⟩) rfl

/-- Completion within t marks of the rectangular deletion count. -/
theorem stability (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (lim : 9*(max b c ^ 2 + t) ≤ q) (f : Free M)
    (na : (Fintype.card α : ℤ) = planeSize q-b)
    (nb : (Fintype.card β : ℤ) = planeSize q-c)
    (lo : (q+1)*(planeSize q-b-c)-t ≤ mass M univ univ) : UniqueCompletion q M := by
  have h : b^2 ≤ max b c ^ 2 := pow_le_pow_left₀ hb (le_max_left b c) 2
  have k : c^2 ≤ max b c ^ 2 := pow_le_pow_left₀ hc (le_max_right b c) 2
  by_cases v : 1 ≤ max b c ^ 2+t
  · have d : Dense M q b c t (max b c ^ 2+t) :=
      ⟨⟨hb,hc,ht,v,lim,by omega,by omega⟩,f,na,nb,lo⟩
    exact d.recognise
  have z : c = 0 := by nlinarith
  have x : b = 0 := by nlinarith
  have a : t = 0 := by nlinarith
  subst c
  rw [sub_zero] at nb lo
  exact allColumns hq hb ht (by omega) f na nb lo

end PlaneCompletion.Recovery
