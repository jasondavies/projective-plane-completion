module

public import PlaneCompletion.PencilDefects

@[expose] public section

/-! A point of defect one forces the next line. Induction shows that every
completion contains the same family of lines, independently of all choices. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} [Fintype β] {F T : Finset (Finset β)} {L : Finset β} {x : β} {q r : ℤ}

def Intersecting (F : Finset (Finset β)) : Prop :=
  ∀ ⦃L⦄, L ∈ F → ∀ ⦃K⦄, K ∈ F → ¬Disjoint L K

namespace Core
variable (g : Core q r F)
include g

theorem addLine (meet : Intersecting F) (a : defect q F x = 1) :
    Core q (r-1) (insert (forced F x) F) ∧ Intersecting (insert (forced F x) F) := by
  have sz := g.forcedSize a
  have size (L) (hl : L ∈ F) : (L ∩ forced F x).card = 1 := by
    by_cases hx : x ∈ L
    · have sub : L ∩ forced F x ⊆ {x} := by
        intro y hy
        obtain ⟨b,c⟩ := mem_inter.mp hy
        rw [mem_singleton]
        by_contra ne
        exact (mem_sdiff.mp c).2 (mem_biUnion.mpr
          ⟨L,mem_filter.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨ne,b⟩⟩)
      apply le_antisymm ((card_le_card sub).trans (card_singleton _).le)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_univ _,missSelf F x⟩⟩⟩
    have e (K) (hk : K ∈ pencil F x) : (L ∩ K).card = 1 := by
      obtain ⟨u,v⟩ := mem_filter.mp hk
      have ne : L ≠ K := by rintro rfl; contradiction
      have pos : 0 < (L ∩ K).card := card_pos.mpr (ne_empty_iff_nonempty.mp
        (fun z => meet hl u (disjoint_iff_inter_eq_empty.mpr z)))
      exact le_antisymm (g.linear hl u ne) pos
    have b := g.linear.trace hx
    rw [sum_congr rfl e,sum_const,smul_eq_mul,mul_one] at b
    have eq : L ∩ forced F x = L \ covered F x := by ext; simp [forced]
    rw [eq]
    have := card_sdiff_add_card_inter L (covered F x)
    have := g.length L hl
    unfold defect at a
    omega
  have nf : forced F x ∉ F := by
    intro bad
    have h := size _ bad
    rw [inter_self] at h
    have := g.order; omega
  have cross (L) (hl : L ∈ F) : ¬Disjoint L (forced F x) := by
    intro d
    have e := size _ hl
    rw [disjoint_iff_inter_eq_empty.mp d, card_empty] at e
    contradiction
  refine ⟨⟨g.order,g.points,?_,?_,?_⟩,?_⟩
  · rw [card_insert_of_notMem nf,Nat.cast_add,Nat.cast_one,g.lines]; ring
  · intro L hl
    rcases mem_insert.mp hl with rfl|h
    · exact sz
    exact g.length L h
  · intro L hl K hk ne
    rcases mem_insert.mp hl with rfl|h
    · rw [inter_comm]; exact (size K ((mem_insert.mp hk).resolve_left ne.symm)).le
    rcases mem_insert.mp hk with rfl|k
    · exact (size L h).le
    exact g.linear h k ne
  · intro L hl K hk
    rcases mem_insert.mp hl with rfl|h
    · rcases mem_insert.mp hk with rfl|k
      · intro d
        have z := disjoint_iff_inter_eq_empty.mp d
        rw [inter_self] at z
        rw [z,card_empty] at sz
        have := g.order; omega
      exact fun d => cross K k d.symm
    rcases mem_insert.mp hk with rfl|k
    · exact cross L h
    exact meet h k

theorem full (z : r = 0) (x : β) : ((pencil F x).card : ℤ) = q+1 := by
  have a := (sum_eq_zero_iff_of_nonneg (s := univ) (fun y _ => g.nonneg y)).mp
    (by rw [g.total,z,zero_mul]) x (mem_univ _)
  unfold defect at a; omega

theorem joined (z : r = 0) {y : β} (ne : x ≠ y) : ∃ L ∈ F, x ∈ L ∧ y ∈ L := by
  have c := g.linear.coverSize x
  rw [sum_congr rfl (g := fun _ => q) (fun L hl => by
    rw [g.length _ (mem_filter.mp hl).1]; ring),sum_const,nsmul_eq_mul,g.full z] at c
  have e : insert x (covered F x) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_insert_of_notMem (missSelf F x)]
    have := g.points
    unfold planeSize at this; nlinarith
  have hy : y ∈ covered F x := (mem_insert.mp (show y ∈ insert x (covered F x) by
    rw [e]; simp)).resolve_left ne.symm
  obtain ⟨L,h,v⟩ := mem_biUnion.mp hy
  exact ⟨L,(mem_filter.mp h).1,(mem_filter.mp h).2,(mem_erase.mp v).2⟩

theorem forcedMem (a : defect q F x = 1) (p : Core q 0 T) (sub : F ⊆ T) :
    forced F x ∈ T := by
  have extra : ¬ pencil T x ⊆ pencil F x := by
    intro s
    have := card_le_card s
    have := p.full rfl x
    unfold defect at a; omega
  obtain ⟨L,hl,hf⟩ := not_subset.mp extra
  obtain ⟨u,v⟩ := mem_filter.mp hl
  have le : L ⊆ forced F x := by
    intro y hy
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨K,hk,h'⟩ := mem_biUnion.mp h
    have ne : L ≠ K := by rintro rfl; contradiction
    obtain ⟨i,j⟩ := mem_filter.mp hk
    obtain ⟨d,w⟩ := mem_erase.mp h'
    exact d (card_le_one.mp (p.linear u (sub i) ne) y (mem_inter.mpr ⟨hy,w⟩)
      x (mem_inter.mpr ⟨v,j⟩))
  have eq := eq_of_subset_of_card_le le (by have := p.length L u; have := g.forcedSize a; omega)
  exact eq ▸ u

omit g in
theorem intersectingCompletion {r : ℤ} {F : Finset (Finset β)}
    (p₀ : Core q r F) (pos : 0 ≤ r) (small : r ≤ q+1) (meet : Intersecting F) :
    ∃! T, Core q 0 T ∧ F ⊆ T := by
  by_cases z : r = 0
  · subst r
    refine ⟨F,⟨p₀,Subset.rfl⟩,?_⟩
    rintro T ⟨p,s⟩
    exact (eq_of_subset_of_card_le s (by have := p₀.lines; have := p.lines; omega)).symm
  obtain ⟨x,a⟩ := p₀.ordinary small (by omega)
  obtain ⟨p₁,m⟩ := p₀.addLine meet a
  obtain ⟨T,⟨p,s⟩,uniq⟩ := p₁.intersectingCompletion (by omega) (by omega) m
  refine ⟨T,⟨p,Subset.trans (subset_insert _ _) s⟩,?_⟩
  rintro U ⟨u,v⟩
  exact uniq U ⟨u,insert_subset (p₀.forcedMem a u v) v⟩
termination_by r.toNat
decreasing_by omega

end Core

def singles (q : ℤ) (F : Finset (Finset β)) := univ.filter fun x => defect q F x = 1

/-- With many points of defect one the restoring argument can start
even if more than q+1 lines are missing. -/
theorem Core.restoreMany {F : Finset (Finset β)} {d : ℤ} (g : Core q (r+d) F)
    (pos : 0 ≤ r) (small : r ≤ q+1) (extra : 0 ≤ d)
    (meet : Intersecting F) (many : d*(q+1) ≤ ((singles q F).card : ℤ)) :
    ∃ T, Core q 0 T ∧ F ⊆ T := by
  by_cases z : d = 0
  · rw [z,add_zero] at g
    exact (g.intersectingCompletion pos small meet).exists
  have p := mul_pos (show 0 < d by omega) (show 0 < q+1 by have := g.order; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (singles q F).card by omega)
  have a := (mem_filter.mp hx).2
  obtain ⟨u,v⟩ := g.addLine meet a
  have sub : singles q F ⊆ singles q (insert (forced F x) F) ∪ forced F x := by
    intro y hy
    by_cases b : y ∈ forced F x
    · exact mem_union.mpr (Or.inr b)
    have eq : pencil (insert (forced F x) F) y = pencil F y := by
      ext L
      simp only [pencil,mem_filter,mem_insert]
      grind
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,?_⟩))
    rw [defect,eq]; exact (mem_filter.mp hy).2
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [show r+d-1 = r+(d-1) by omega] at u
  have left : (d-1)*(q+1) ≤ ((singles q (insert (forced F x) F)).card : ℤ) := by
    rw [sub_mul,one_mul]
    have := g.forcedSize a
    omega
  obtain ⟨T,t,j⟩ := u.restoreMany pos small (by omega) v left
  exact ⟨T,t,(subset_insert _ _).trans j⟩
termination_by d.toNat
decreasing_by omega

end PlaneCompletion.OneSide
