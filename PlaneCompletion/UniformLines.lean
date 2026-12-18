module

public import PlaneCompletion.DisjointLines
public import PlaneCompletion.Secants

@[expose] public section

/-! At most one line could consist entirely of points of defect at least two.
But a disjoint pair would force at least two such lines. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} [Fintype β] {F D T : Finset (Finset β)} {L K : Finset β}
  {x y z : β} {q r : ℤ}

namespace Core
variable (g : Core q r F)
include g

private theorem newCount (t : Core q 0 T) (sub : clean q F ⊆ T) :
    ((T \ clean q F).card : ℤ) = r + (severe q F).card := by
  have h : severe q F ⊆ F := filter_subset _ _
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),t.lines,clean,
    card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),g.lines]
  ring

private theorem allJoins (t : Core q 0 T) (hl : L ∈ severe q F) :
    Spans (T \ clean q F) L := by
  intro x hx y hy ne
  obtain ⟨J,hj,a,b⟩ := t.joined rfl ne
  refine ⟨J,mem_sdiff.mpr ⟨hj,?_⟩,a,b⟩
  intro bad
  obtain ⟨p,h⟩ := mem_sdiff.mp bad
  have eq := g.linear.identify p (mem_filter.mp hl).1
    (one_lt_card.mpr ⟨x,mem_inter.mpr ⟨a,hx⟩,y,mem_inter.mpr ⟨b,hy⟩,ne⟩)
    inter_subset_left inter_subset_right
  exact h (eq.symm ▸ hl)

omit g in
private theorem three (t : Core q 0 T) (sub : clean q F ⊆ T)
    (hl : L ∈ severe q F) (hx : x ∈ L) :
    (3:ℤ) ≤ (pencil (T \ clean q F) x).card := by
  have e : pencil (T \ clean q F) x = pencil T x \ pencil (clean q F) x := by
    ext; simp [pencil]; tauto
  have strict : pencil (clean q F) x ⊂ pencil F x := by
    refine ⟨filter_subset_filter _ sdiff_subset,fun p => ?_⟩
    have a := p (mem_filter.mpr ⟨(mem_filter.mp hl).1,hx⟩)
    exact (mem_sdiff.mp (mem_filter.mp a).1).2 hl
  rw [e,card_sdiff_of_subset (show pencil (clean q F) x ⊆ pencil T x from filter_subset_filter _ sub)]
  have w := (mem_filter.mp hl).2 x hx
  have := card_lt_card strict
  have := t.full rfl x
  unfold defect at w
  omega

private theorem singleSevere (pos : 0 ≤ r) (small : r < q) :
    (severe q F).card ≤ 1 := by
  by_contra! many
  obtain ⟨L,hl,K,hk,ne⟩ := one_lt_card.mp many
  obtain ⟨T,t,sub⟩ := g.completeClean pos small
  let D := T \ clean q F
  have d : D ⊆ T := sdiff_subset
  have b : 3*(D.card : ℤ) ≤ 4*q-3 := by
    have := g.fewSevere pos small
    rw [show (D.card : ℤ) = _ from g.newCount t sub]
    omega
  have lin : Linear D := fun _ a _ c => t.linear (d a) (d c)
  have hq := g.order
  have l := g.length _ (mem_filter.mp hl).1
  have k := g.length _ (mem_filter.mp hk).1
  have w := g.linear (mem_filter.mp hl).1 (mem_filter.mp hk).1 ne
  have space : q.toNat ≤ (L \ K).card := by
    have := card_sdiff_add_card_inter L K
    omega
  obtain ⟨S,s,a⟩ := exists_subset_card_eq space
  obtain ⟨U,u,v⟩ := exists_subset_card_eq (s := K) (n := q.toNat) (by omega)
  have cleanPair : Disjoint S U := disjoint_left.mpr fun _ z h => (mem_sdiff.mp (s z)).2 (u h)
  have p := secants hq lin b l (g.allJoins t hl) (fun x h => three t sub hl h)
    (s.trans sdiff_subset) (by omega)
  have c := secants hq lin b k (g.allJoins t hk) (fun x h => three t sub hk h) u (by omega)
  have r1 := add_le_add p c
  rw [←sum_union cleanPair] at r1
  have r2 := r1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    show 0 ≤ perPoint D i by
      unfold perPoint
      linarith only [cons (((pencil D i).card : ℤ)-1)]))
  have total := t.internalPairs D d
  have miss := sum_nonneg (s := D) (fun J _ => Int.natCast_nonneg (missed D J).card)
  have b' := pow_le_pow_left₀ (by positivity) (show 3*(D.card : ℤ) ≤ 4*q by omega) 2
  unfold perPoint at r2
  linarith only [r2,total,miss,b',sq_pos_of_pos (show 0 < q by omega),Int.natCast_nonneg D.card]

theorem meet (pos : 0 ≤ r) (small : r < q) (hl : L ∈ F) (hk : K ∈ F) :
    ¬Disjoint L K := by
  intro d
  have := g.manySevere small hl hk d
  have := g.singleSevere pos small
  omega

/-- At least q²+2 full-length lines on q²+q+1 points force the plane
for every order q ≥ 2. -/
theorem complete (pos : 0 ≤ r) (small : r < q) :
    ∃! T, Core q 0 T ∧ F ⊆ T :=
  g.intersectingCompletion pos (by omega) (fun _ a _ b => g.meet pos small a b)

end Core
end PlaneCompletion.OneSide
