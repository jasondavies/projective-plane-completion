module

public import PlaneCompletion.Augment

@[expose] public section

/-! A completion may add marks anywhere. Each ordinary row in the
retained set identifies a unique new column in every completion. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
  {P : Finset α} {q c : ℤ} {i x : α} {j : β}

open Sum (inl inr)
variable {γ δ : Type} [Fintype γ] [Fintype δ]
  {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ}

structure IntoPlane (q : ℤ) (M : α → β → ℤ) (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ) : Prop where
  plane : Plane q N univ univ
  keeps : ∀ i j, M i j = 1 → N (f i) (g j) = 1

/-- Both equivalences fix the original labels. They are written in opposite
directions so the incidence identity has one change of variable per side. -/
def UniqueCompletion (q : ℤ) (M : α → β → ℤ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (L : A → B → ℤ) (u : α ↪ A) (v : β ↪ B),
    IntoPlane q M L u v ∧
      ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        IntoPlane q M N f g → ∃! e : (γ ≃ A) × (B ≃ δ),
          (∀ i, e.1 (f i) = u i) ∧ (∀ j, e.2 (v j) = g j) ∧
            ∀ a b, N a (e.2 b) = L (e.1 a) b

namespace IntoPlane
variable (p : IntoPlane q M N f g)
include p

omit [Fintype α] [Fintype β] in
theorem flip : IntoPlane q (swap M) (swap N) g f :=
  ⟨p.plane.flip,fun i j => p.keeps j i⟩

omit [Fintype α] in
theorem old (i : α) : (marks M i).image g ⊆ marks N (f i) := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,p.keeps i j (mem_filter.mp hj).2⟩

omit [Fintype α] in
theorem extra (l : Free M) (i : α) :
    (((marks N (f i) \ (marks M i).image g).card : ℤ)) = loss M q i := by
  rw [card_sdiff_of_subset (p.old i),Nat.cast_sub (card_le_card (p.old i)),
    card_image_of_injective _ g.injective,marksSize l,marksSize p.plane.free,
    p.plane.row _ (mem_univ _)]
  rfl

omit [Fintype α] in
theorem noSpace (l : Free M) (h : loss M q i = 0) (a : N (f i) (g j) = 1) :
    M i j = 1 := by
  have d := (p.extra l i).trans h
  have e : marks N (f i) ⊆ (marks M i).image g :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨t,ht,r⟩ := mem_image.mp (e (mem_filter.mpr ⟨mem_univ _,a⟩))
  rw [←g.injective r]
  exact (mem_filter.mp ht).2

theorem fixed (l : Criterion M q c P) (hi : i ∈ P) (a : N (f i) (g j) = 1) :
    M i j = 1 := by
  rcases l.fixed j with z|⟨x,hx,h,b⟩
  · exact p.flip.noSpace l.free.flip z a
  by_cases ne : x = i
  · exact ne ▸ b
  obtain ⟨k,d,e⟩ := (meet_iff l.free q ne).mp (l.meets x hx h i hi)
  have eq := p.plane.free.rect (f.injective.ne ne) (p.keeps _ _ b) a
    (p.keeps _ _ d) (p.keeps _ _ e)
  exact (g.injective eq).symm ▸ e

theorem forced (l : Criterion M q c P) (hi : i ∈ ordinary M q P) :
    ∃ y : δ, (∀ j, y ≠ g j) ∧ (∀ x ∈ P, N (f x) y = 1 ↔ x ∈ trace M q P i) ∧
      ∀ z, (∀ j, z ≠ g j) → N (f i) z = 1 → z = y := by
  have h := (p.extra l.free i).trans (mem_filter.mp hi).2
  obtain ⟨y,eq⟩ := card_eq_one.mp (show (marks N (f i) \ (marks M i).image g).card = 1 by omega)
  have hy := mem_sdiff.mp (show y ∈ marks N (f i) \ (marks M i).image g by simp [eq])
  have a := (mem_filter.mp hy.1).2
  have outside (j) : y ≠ g j := by
    rintro rfl
    exact hy.2 (mem_image_of_mem g (mem_filter.mpr
      ⟨mem_univ _,p.fixed l (mem_filter.mp hi).1 a⟩))
  have uniq (z) (out : ∀ j, z ≠ g j) (b : N (f i) z = 1) : z = y := by
    rw [←mem_singleton,←eq]
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,?_⟩
    intro t
    obtain ⟨j,_,e⟩ := mem_image.mp t
    exact out j e.symm
  refine ⟨y,outside,?_,uniq⟩
  intro x hx
  by_cases ne : i = x
  · subst x; exact iff_of_true a (own l.free hi)
  constructor
  · intro b
    refine mem_filter.mpr ⟨hx,(off l.free q ne).resolve_left ?_⟩
    intro z
    obtain ⟨j,u,v⟩ := (meet_iff l.free q ne).mp z
    exact outside j (p.plane.free.rect (f.injective.ne ne) a b (p.keeps _ _ u) (p.keeps _ _ v))
  · intro b
    obtain ⟨z,_,u,v⟩ := p.plane.join (mem_univ _) (mem_univ _) (f.injective.ne ne)
    have out (j) : z ≠ g j := by
      rintro rfl
      have d := (meet_iff l.free q ne).mpr
        ⟨j,p.fixed l (mem_filter.mp hi).1 u,p.fixed l hx v⟩
      exact zero_ne_one (d.symm.trans (mem_filter.mp b).2)
    exact uniq z out u ▸ v

theorem align (l : Criterion M q c P) :
    ∃! τ : Labels M q P ≃ δ, (∀ j, τ (inl j) = g j) ∧
      ∀ i x, augment M q P i x = 1 → N (f i) (τ x) = 1 := by
  choose rep hr he using (fun B : Group M q P => representative B)
  choose col out inc uniq using (fun B => p.forced l (hr B))
  have inj : Injective col := by
    intro A B e
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ P
    · rw [←he A,←he B,←inc A x hx,←inc B x hx,e]
    exact iff_of_false (fun h => hx (subset A h)) (fun h => hx (subset B h))
  let τ : Labels M q P → δ := Sum.elim g col
  have bij : Bijective τ := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by have := p.plane.cols; rw [card_univ] at this; have := l.size; omega⟩
    intro x y e
    cases x <;> cases y
    · exact congrArg inl (g.injective e)
    · exact (out _ _ e.symm).elim
    · exact (out _ _ e).elim
    · exact congrArg inr (inj e)
  refine ⟨Equiv.ofBijective τ bij,⟨fun _ => rfl,?_⟩,?_⟩
  · intro i x a
    cases x with
    | inl j => exact p.keeps _ _ a
    | inr B =>
      have b := (incidence B i).mp a
      exact (inc B i (subset B b)).mpr ((he B).symm ▸ b)
  · rintro σ ⟨old',keeps⟩
    apply Equiv.ext
    intro x
    cases x with
    | inl j => exact old' j
    | inr B =>
      apply uniq B
      · intro j e
        rw [←old' j] at e
        cases σ.injective e
      · apply keeps
        exact (incidence B _).mpr ((he B) ▸ own l.free (hr B))

end IntoPlane
end PlaneCompletion.Recovery
