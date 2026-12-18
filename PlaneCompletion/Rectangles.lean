module

public import PlaneCompletion.PlaneBlocks

@[expose] public section

/-! Corollary 6. The best block among all planes gives the exact
rectangular value. Equality forces all retained incidences to be present. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

open Sum (inl inr)
variable {γ δ : Type} [Fintype γ] [Fintype δ]
  {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ}

variable {e : ℤ}

def outside (f : α ↪ γ) := univ \ univ.image f

theorem outsideCard (f : α ↪ γ) (sz : (Fintype.card γ : ℤ) = planeSize q)
    (a : (Fintype.card α : ℤ) = side q b) : ((outside f).card : ℤ) = b := by
  have t := card_le_card (subset_univ (univ.image f))
  rw [card_image_of_injective _ f.injective,card_univ,card_univ] at t
  rw [outside,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ f.injective,
    card_univ,card_univ,Nat.cast_sub t,sz,a]
  unfold side planeSize; ring

namespace IntoPlane
variable (p : IntoPlane q M N f g)
include p

theorem block (a : (Fintype.card α : ℤ) = side q b) (v : (Fintype.card β : ℤ) = side q c) :
    Block q b c (mass N (outside f) (outside g)) :=
  ⟨γ,δ,N,univ,_,univ,_,p.plane,subset_univ _,subset_univ _,
    outsideCard f (by simpa using p.plane.rows) a, outsideCard g (by simpa using p.plane.cols) v,rfl⟩

theorem cost (a : (Fintype.card α : ℤ) = side q b) (v : (Fintype.card β : ℤ) = side q c) :
    ∑ i, ∑ j, (N (f i) (g j)-M i j) =
      baseline q b c + mass N (outside f) (outside g) - mass M univ univ := by
  have h := countRemainder p.plane (subset_univ (outside f)) (subset_univ (outside g))
    (outsideCard f (by simpa using p.plane.rows) a)
    (outsideCard g (by simpa using p.plane.cols) v)
  have z {A : Type} [Fintype A] (T : Finset A) : univ \ (univ \ T) = T := by ext; simp
  rw [outside,outside,z,z,mass,sum_image f.injective.injOn] at h
  simp only [deg,sum_image g.injective.injOn] at h
  simp only [sum_sub_distrib,h]
  rfl

omit [Fintype α] [Fintype β] in
theorem monotone (u : Free M) (i : α) (j : β) : 0 ≤ N (f i) (g j)-M i j := by
  rcases u.bit i j with h|h
  · rw [h,sub_zero]; exact p.plane.free.nonneg _ _
  rw [p.keeps i j h,h,sub_self]

theorem dense (u : Free M) (a : (Fintype.card α : ℤ) = side q b)
    (v : (Fintype.card β : ℤ) = side q c) :
    mass M univ univ ≤ baseline q b c + mass N (outside f) (outside g) := by
  rw [←sub_nonneg,←p.cost a v]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => p.monotone u i j

theorem exact (u : Free M) (a : (Fintype.card α : ℤ) = side q b)
    (v : (Fintype.card β : ℤ) = side q c) (h : Best q b c e)
    (eq : mass M univ univ = baseline q b c+e) :
    mass N (outside f) (outside g) = e ∧ ∀ i j, N (f i) (g j) = M i j := by
  have w : mass N (outside f) (outside g) = e := by
    have := h.2 _ (p.block a v)
    have := p.dense u a v
    omega
  have z := p.cost a v
  rw [eq,w,sub_self] at z
  refine ⟨w,fun i j => sub_eq_zero.mp ?_⟩
  have t := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ =>
    sum_nonneg (s := univ) (fun j _ => p.monotone u i j))).mp z i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ =>
    p.monotone u i j)).mp t j (mem_univ j)

end IntoPlane

/-- The common upper bound, with any cap on incidences in the deleted block. -/
theorem rectangular (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9*max b c ^ 2 ≤ q) (nonneg : 0 ≤ e) (cap : ∀ z, Block q b c z → z ≤ e) :
    RectUpper (side q b) (side q c) (baseline q b c + e) := by
  intro α β M A B f a v
  by_cases z : mass M A B < baseline q b c
  · omega
  have m : (Fintype.card A : ℤ) = side q b := by simpa using a
  have n : (Fintype.card B : ℤ) = side q c := by simpa using v
  have s := stability (t := 0) hq hb hc (by decide) (by simpa using lim) (restrictFree f A B)
    m n (by rw [restrictMass,sub_zero]; exact le_of_not_gt z)
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := s
  rw [←restrictMass]
  exact (p.dense (restrictFree f A B) m n).trans (add_le_add le_rfl (cap _ (p.block m n)))

theorem deletionUpper (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9*max b c ^ 2 ≤ q) (nonneg : 0 ≤ e) (small : RectUpper b c e) :
    RectUpper (side q b) (side q c) (baseline q b c + e) := by
  apply rectangular hq hb hc lim nonneg
  rintro _ ⟨_,_,M,_,P,_,T,p,_,_,a,v,rfl⟩
  exact small M P T p.free a v

theorem deletionExact (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9*max b c ^ 2 ≤ q) (h : Best q b c e) :
    RectExact (side q b) (side q c) (baseline q b c+e) ∧
    ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] (M : α → β → ℤ), Free M →
      (Fintype.card α : ℤ) = side q b → (Fintype.card β : ℤ) = side q c →
      mass M univ univ = baseline q b c+e →
      ∃ (γ δ : Type) (_ : Fintype γ) (_ : Fintype δ) (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        IntoPlane q M N f g ∧ mass N (outside f) (outside g) = e ∧
          ∀ i j, N (f i) (g j) = M i j := by
  refine ⟨⟨rectangular hq hb hc lim h.1.size.1 h.2,h.1.delete⟩,?_⟩
  intro α β _ _ M f a v z
  have s := stability (t := 0) hq hb hc (by decide) (by simpa using lim) f a v
    (by rw [z,sub_zero]; exact le_add_of_nonneg_right h.1.size.1)
  obtain ⟨γ,δ,i,j,N,u,w,p,_⟩ := s
  exact ⟨γ,δ,i,j,N,u,w,p,p.exact f a v h z⟩

theorem exactFormula (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9*max b c ^ 2 ≤ q) (p : HasPlane q) :
    ∃ e, Best q b c e ∧ RectExact (side q b) (side q c) (baseline q b c + e) := by
  have e : max b c ≤ planeSize q := by
    unfold planeSize; nlinarith only [lim,cons (max b c-1),sq_nonneg q]
  obtain ⟨e,a⟩ := bestExists p hb hc ((le_max_left _ _).trans e) ((le_max_right _ _).trans e)
  exact ⟨e,a,(deletionExact hq hb hc lim a).1⟩

theorem rectangularGap (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9*max b c ^ 2 ≤ q) (no : ¬ HasPlane q) :
    RectUpper (side q b) (side q c) (baseline q b c - (q/9-max b c ^ 2) - 1) := by
  intro α β M A B f a v
  by_contra! bad
  apply no
  apply UniqueCompletion.existsPlane
    (M := restrict M A B)
  apply stability (t := q/9-max b c ^ 2) hq hb hc (by omega) (by omega) (restrictFree f A B)
  · simpa [side,planeSize] using a
  · simpa [side,planeSize] using v
  · rw [restrictMass]; unfold baseline at bad; omega

/-- Sharpness at z(b,c) is equivalent to realising the extremal block
in at least one plane. No plane is assumed to exist. -/
theorem deletionIff (hq : 2 ≤ q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (lim : 9*max b c ^ 2 ≤ q) (he : 0 ≤ e) (small : RectUpper b c e) :
    RectExact (side q b) (side q c) (baseline q b c+e) ↔ Block q b c e := by
  constructor
  · rintro ⟨_,α,β,M,A,B,f,a,v,z⟩
    have m : (Fintype.card A : ℤ) = side q b := by simpa using a
    have n : (Fintype.card B : ℤ) = side q c := by simpa using v
    have s := stability (t := 0) hq hb hc (by decide) (by simpa using lim)
      (restrictFree f A B) m n (by rw [restrictMass,z,sub_zero]; exact le_add_of_nonneg_right he)
    obtain ⟨_,_,_,_,N,i,j,p,_⟩ := s
    have a := p.dense (restrictFree f A B) m n
    rw [restrictMass,z] at a
    have block := p.block m n
    have le : mass N (outside i) (outside j) ≤ e := by
      obtain ⟨_,_,L,_,P,_,T,w,_,_,x,y,l⟩ := block
      rw [←l]
      exact small L P T w.free x y
    exact (show mass N (outside i) (outside j) = e by omega) ▸ block
  exact fun w => ⟨deletionUpper hq hb hc lim he small,w.delete⟩

end PlaneCompletion.Recovery
