module

public import PlaneCompletion.ShortRows
public import PlaneCompletion.UniformLines
public import PlaneCompletion.JoiningLines

@[expose] public section

/-! Theorem 3. All columns are retained. The old rows embed in the
completed plane and may gain marks. Uniqueness fixes every old label. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {M : α → β → ℤ} {P : γ → β → ℤ} {q b t : ℤ}

/-- A completion on the original column set, with the old row labels retained
by the embedding f. There is no restriction on initially empty cells. -/
structure CompletesRows (q : ℤ) (M : α → β → ℤ) (P : γ → β → ℤ) (f : α ↪ γ) : Prop where
  plane : Plane q P univ univ
  keeps : ∀ i x, M i x = 1 → P (f i) x = 1

namespace OneSide
variable {T : Finset (Finset β)}

def entry (T : Finset (Finset β)) (L : T) (x : β) : ℤ := if x ∈ L.val then 1 else 0

omit [Fintype β] in
@[simp] theorem marked (L : T) (x : β) : entry T L x = 1 ↔ x ∈ L.val := by
  simp [entry]

theorem Core.plane (p : Core q 0 T) : Plane q (entry T) univ univ := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i x; unfold entry; split <;> simp
  · intro L K x y ne a b c d
    simp only [marked] at a b c d
    exact card_le_one.mp (p.linear L.property K.property (fun e => ne (Subtype.ext e)))
      x (mem_inter.mpr ⟨a,b⟩) y (mem_inter.mpr ⟨c,d⟩)
  · simpa using p.lines
  · rw [card_univ]; exact p.points
  · intro L _
    simp [deg,entry,p.length _ L.property]
  · intro x _
    change (∑ L ∈ T.attach, if x ∈ L.val then (1 : ℤ) else 0) = q+1
    rw [sum_attach T (fun L => if x ∈ L then (1 : ℤ) else 0),sum_boole]
    exact p.full rfl x

/-- A family R of full rows, together with shorter rows that must be restored.
The bound on pairs ensures that distinct labels give distinct lines. -/
structure Retained (q r : ℤ) (M : α → β → ℤ) (R : Finset α) : Prop where
  free : Free M
  core : Core q r (R.image (marks M))
  enough : ∀ i, 1 < (marks M i).card
  few : ∀ i, i ∉ R → r < ((marks M i).card : ℤ)
  separated : ∀ i j, i ≠ j → q+2 < ((marks M i).card : ℤ)+(marks M j).card

namespace Retained
omit [Fintype α]
variable {r : ℤ} {R : Finset α} (g : Retained q r M R)
include g

/-- Each pair of points in a discarded row has its join among the added lines.
The de Bruijn–Erdős inequality puts the whole row on one of them. -/
theorem restore (p : Core q 0 T) (s : R.image (marks M) ⊆ T) (i : α) :
    ∃ L ∈ T, marks M i ⊆ L := by
  by_cases hi : i ∈ R
  · exact ⟨_,s (mem_image_of_mem (marks M) hi),Subset.rfl⟩
  have few : (T \ R.image (marks M)).card < (marks M i).card := by
    rw [card_sdiff_of_subset s]
    have := card_le_card s; have := g.core.lines; have := p.lines; have := g.few i hi
    omega
  have lin : Linear (T \ R.image (marks M)) :=
    fun _ h _ k => p.linear (mem_sdiff.mp h).1 (mem_sdiff.mp k).1
  have join (x) (a : x ∈ marks M i) (y) (b : y ∈ marks M i) (ne : x ≠ y) :
      ∃ L ∈ T \ R.image (marks M), x ∈ L ∧ y ∈ L := by
    obtain ⟨L,hl,c,d⟩ := p.joined rfl ne
    refine ⟨L,mem_sdiff.mpr ⟨hl,?_⟩,c,d⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have u := overlap g.free (show i ≠ j by rintro rfl; contradiction)
    exact ne (card_le_one.mp u x (mem_inter.mpr ⟨a,c⟩) y (mem_inter.mpr ⟨b,d⟩))
  obtain ⟨L,h,v⟩ := collinear lin (g.enough i) few join
  exact ⟨L,(mem_sdiff.mp h).1,v⟩

theorem separate (p : Core q 0 T) (f : α → T) (s : ∀ i, marks M i ⊆ (f i).val) :
    Injective f := by
  intro i j e
  by_contra ne
  have u : marks M i ∪ marks M j ⊆ (f j).val := union_subset (e ▸ s i) (s j)
  have size := card_le_card u
  have := p.length _ (f j).property
  have := card_union_add_card_inter (marks M i) (marks M j)
  have := overlap g.free ne
  have := g.separated i j ne
  omega

theorem embed (p : Core q 0 T) (s : R.image (marks M) ⊆ T) :
    ∃ f : α ↪ T, CompletesRows q M (entry T) f := by
  have h (i) : ∃ L : T, marks M i ⊆ L.val := by
    obtain ⟨L,hL,a⟩ := g.restore p s i
    exact ⟨⟨L,hL⟩,a⟩
  choose f hf using h
  exact ⟨⟨f,g.separate p f hf⟩,p.plane,fun i x e =>
    (marked (f i) x).mpr (hf i (mem_filter.mpr ⟨mem_univ _,e⟩))⟩

/-- In any completion the long rows already had all their marks. -/
theorem other {j : α ↪ γ} (c : CompletesRows q M P j) :
    Core q 0 (univ.image (marks P)) ∧ R.image (marks M) ⊆ univ.image (marks P) := by
  have len (u : γ) : ((marks P u).card : ℤ) = q+1 :=
    (marksSize c.plane.free u).trans (c.plane.row u (mem_univ _))
  have inj := distinct c.plane.free univ (fun u _ => by have := len u; have := g.core.order; omega)
  refine ⟨⟨g.core.order,g.core.points,?_,?_,linesLinear c.plane.free univ⟩,?_⟩
  · rw [card_image_of_injOn inj,c.plane.rows,sub_zero]
  · intro L hl
    obtain ⟨u,_,rfl⟩ := mem_image.mp hl
    exact len u
  · intro L hl
    have sz := g.core.length _ hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    have sub : marks M i ⊆ marks P (j i) := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,c.keeps i x (mem_filter.mp hx).2⟩
    rw [eq_of_subset_of_card_le sub (by have := len (j i); omega)]
    exact mem_image_of_mem _ (mem_univ _)

theorem relabel {i : α ↪ T} {j : α ↪ γ}
    (p : Core q 0 T) (e : CompletesRows q M (entry T) i)
    (c : CompletesRows q M P j) (eq : univ.image (marks P) = T) :
    ∃! σ : γ ≃ T, (∀ u, σ (j u) = i u) ∧ ∀ v x, P v x = entry T (σ v) x := by
  let f (v : γ) : T := ⟨marks P v,eq ▸ mem_image_of_mem (marks P) (mem_univ v)⟩
  have inj : Injective f := by
    intro u v h
    apply distinct c.plane.free univ _ (mem_univ u) (mem_univ v) (congrArg Subtype.val h)
    intro w hw
    have a := marksSize c.plane.free w
    rw [c.plane.row _ hw] at a
    have := g.core.order; omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by
      rw [Fintype.card_coe]
      have a := c.plane.rows
      rw [card_univ] at a
      have := p.lines; omega⟩
  refine ⟨Equiv.ofBijective f bij,⟨?_,?_⟩,?_⟩
  · intro u
    apply Subtype.ext
    apply p.linear.identify (f (j u)).property (i u).property (g.enough u)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,c.keeps u x (mem_filter.mp hx).2⟩
    · intro x hx
      exact (marked _ _).mp (e.keeps u x (mem_filter.mp hx).2)
  · intro v x
    change P v x = if x ∈ marks P v then 1 else 0
    rcases c.plane.free.bit v x with h|h <;> simp [marks,h]
  · rintro σ ⟨_,a⟩
    ext v x
    change x ∈ (σ v).val ↔ x ∈ marks P v
    simp only [marks,mem_filter,mem_univ,true_and,a,marked]

theorem complete (unique : ∃! T, Core q 0 T ∧ R.image (marks M) ⊆ T) :
    ∃ (T : Finset (Finset β)) (i : α ↪ T), CompletesRows q M (entry T) i ∧
      ∀ {γ : Type} [Fintype γ] (P : γ → β → ℤ) (j : α ↪ γ), CompletesRows q M P j →
        ∃! σ : γ ≃ T, (∀ u, σ (j u) = i u) ∧ ∀ v x, P v x = entry T (σ v) x := by
  obtain ⟨T,⟨p,s⟩,uniq⟩ := unique
  obtain ⟨i,e⟩ := g.embed p s
  exact ⟨T,i,e,fun _ _ c => g.relabel p e c (uniq _ (g.other c))⟩

end Retained

theorem Data.retained (g : Data q b t M) : Retained q (missing M q b) M (high M q) := by
  refine ⟨g.free,g.core,fun i => (g.enough i).2,fun i _ => (g.enough i).1,?_⟩
  intro i j ne
  by_contra! bad
  have short (k : α) (h : (marks M k).card ≤ q) : k ∈ low M q := by
    rw [marksSize g.free] at h
    exact mem_filter.mpr ⟨mem_univ _,not_lt.mpr h⟩
  have a := short i (by have := (g.enough j).2; omega)
  have c := short j (by have := g.enough i; omega)
  have := one_lt_card.mpr ⟨i,a,j,c,ne⟩
  have sub : ({i,j} : Finset α) ⊆ low M q := insert_subset a (singleton_subset_iff.mpr c)
  have d : (∑ k ∈ ({i,j} : Finset α), (q-deg M univ k)) ≤
      ∑ k ∈ low M q, (q-deg M univ k) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ h _ =>
      sub_nonneg.mpr (le_of_not_gt (mem_filter.mp h).2))
  rw [sum_insert (by simpa using ne : i ∉ ({j} : Finset α)),sum_singleton,
    ←marksSize g.free,←marksSize g.free] at d
  have := g.limit; have := g.rowsDeleted
  have := g.excess; have := g.core.order
  omega

end OneSide

open OneSide

/-- Theorem 3. The plane can be indexed by its lines on the original
column set. Every other completion agrees by a unique relabelling of rows
that fixes the embedded old rows. -/
theorem oneSidedCompletion (hq : 2 ≤ q) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (lim : b+t < q) (f : Free M)
    (na : (Fintype.card α : ℤ) = planeSize q-b) (nb : (Fintype.card β : ℤ) = planeSize q)
    (massLower : (q+1)*(planeSize q-b)-t ≤ mass M univ univ) :
    ∃ (T : Finset (Finset β)) (i : α ↪ T), CompletesRows q M (entry T) i ∧
      ∀ {γ : Type} [Fintype γ] (P : γ → β → ℤ) (j : α ↪ γ), CompletesRows q M P j →
        ∃! σ : γ ≃ T, (∀ u, σ (j u) = i u) ∧ ∀ v x, P v x = entry T (σ v) x := by
  have g : Data q b t M := ⟨hq,hb,ht,by omega,f,na,nb,massLower⟩
  exact g.retained.complete (g.core.complete g.range.1 g.range.2)

/-- Existence in the same incidence-matrix sense as the other plane results. -/
def HasPlane (q : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β), Plane q M A B

/-- The square case of Theorem 3. In the absence of a plane, the
shortfall from (q+1)N is at least q. -/
theorem noPlaneGap (hq : 2 ≤ q) (no : ¬ HasPlane q) :
    Upper (planeSize q) ((q+1)*planeSize q - q) := by
  intro α β M A B f ca cb
  by_contra! bad
  let R : A → B → ℤ := fun i j => M i.val j.val
  have fr : Free R := by
    refine ⟨fun _ _ => f.bit _ _,?_⟩
    intro i k j l ne w x y z
    exact Subtype.ext (f.rect (i := i.val) (i' := k.val) (j := j.val) (j' := l.val)
      (fun h => ne (Subtype.ext h)) w x y z)
  have me : mass R univ univ = mass M A B := by
    change ∑ i ∈ A.attach, ∑ j ∈ B.attach, M i.val j.val = _
    simp only [sum_attach]
    rw [sum_attach A (fun i => ∑ j ∈ B, M i j)]
    rfl
  obtain ⟨T,_,p,_⟩ := oneSidedCompletion (b := 0) (t := q-1) hq
    (by decide) (by omega) (by omega) fr (by simpa using ca) (by simpa using cb)
    (by rw [me,sub_zero]; omega)
  exact no ⟨T,B,entry T,univ,univ,p.plane⟩

end PlaneCompletion
