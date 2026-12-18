module

public import PlaneCompletion.Align

@[expose] public section

/-! The completion criterion with arbitrary old and new labels. The more
general version allows holes in the rows outside the retained set P. -/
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

omit [Fintype α] [Fintype β] in
theorem IntoPlane.permute (p : IntoPlane q M N f g) {B : Type} [Fintype B] (τ : B ≃ δ) :
    Plane q (fun a b => N a (τ b)) univ univ := by
  refine ⟨⟨fun _ _ => p.plane.free.bit _ _,?_⟩,p.plane.rows,?_,?_,?_⟩
  · intro u v x y ne a b d e
    exact τ.injective (p.plane.free.rect ne a b d e)
  · rw [card_univ,Fintype.card_congr τ,←card_univ]; exact p.plane.cols
  · intro a ha
    exact (Equiv.sum_comp τ (N a)).trans (p.plane.row a ha)
  · exact fun b _ => p.plane.col (τ b) (mem_univ _)

omit [Fintype α] [Fintype β] in
/-- Once the new columns are uniquely determined, completing the rows
on that column set suffices for uniqueness with both label sets varying. -/
theorem recogniseColumns {D : Type} [Fintype D] {R : α → D → ℤ}
    (v : β ↪ D) (oldCells : ∀ i j, M i j = 1 → R i (v j) = 1)
    (align : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ)
      (g : β ↪ δ), IntoPlane q M N f g → ∃! τ : D ≃ δ, (∀ j, τ (v j) = g j) ∧
        ∀ i x, R i x = 1 → N (f i) (τ x) = 1)
    {r : ℤ} (a : Retained q r R P)
    (uniq : ∃! T, Core q 0 T ∧ P.image (marks R) ⊆ T) :
    UniqueCompletion q M := by
  obtain ⟨T,u,s,unique⟩ := a.complete uniq
  refine ⟨T,D,inferInstance,inferInstance,entry T,u,v,
    ⟨s.plane,fun i j e => s.keeps i (v j) (oldCells i j e)⟩,?_⟩
  intro γ δ _ _ N f g p
  obtain ⟨τ,⟨old,keep⟩,one⟩ := align N f g p
  obtain ⟨σ,⟨points,inc⟩,only⟩ := unique (fun a b => N a (τ b)) f ⟨p.permute τ,keep⟩
  refine ⟨(σ,τ),⟨points,old,inc⟩,?_⟩
  rintro ⟨m,n⟩ ⟨x,y,z⟩
  change ∀ a b, N a (n b) = entry T (m a) b at z
  have eq : n = τ := by
    refine one n ⟨y,?_⟩
    intro i j e
    rw [z,show m (f i) = u i from x i]
    exact s.keeps i j e
  subst n
  exact Prod.ext (only m ⟨x,z⟩) rfl

/-- Set aside the rows outside P, recover columns on P, then restore
the omitted rows by their marked points. -/
theorem Criterion.recognise {r : ℤ} (l : Criterion M q c P) (w : Rows M q r P) :
    UniqueCompletion q M := by
  have a := l.retained w
  exact recogniseColumns (R := augment M q P) ⟨inl,fun _ _ e => Sum.inl.inj e⟩
    (fun _ _ e => e) (fun _ _ _ p => p.align l) a
    (a.core.intersectingCompletion w.pos w.small (l.meet w.order))

/-- Lemma 4. On the whole array, the given marks agree exactly with the
induced old submatrix in every completion. -/
theorem criterion {b : ℤ} (l : Criterion M q c univ) (hq : 2 ≤ q)
    (pos : 0 ≤ b) (bound : b ≤ q+1) (sz : (Fintype.card α : ℤ) = planeSize q-b) :
    UniqueCompletion q M ∧
    ∀ {γ δ : Type} [Fintype γ] [Fintype δ] {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ},
      IntoPlane q M N f g → ∀ i j, N (f i) (g j) = M i j := by
  refine ⟨l.recognise (r := b) ⟨hq,pos,bound,by rwa [card_univ],by simp⟩,?_⟩
  intro γ δ _ _ N f g h i j
  rcases l.free.bit i j with z|z
  · rcases h.plane.free.bit (f i) (g j) with u|u
    · exact u.trans z.symm
    have := h.fixed l (mem_univ i) u
    omega
  exact (h.keeps i j z).trans z.symm

omit [Fintype α] [Fintype β] in
theorem UniqueCompletion.existsPlane (h : UniqueCompletion q M) : HasPlane q := by
  obtain ⟨A,B,a,b,L,_,_,e,_⟩ := h
  exact ⟨A,B,L,univ,univ,e.plane⟩

end PlaneCompletion.Recovery
