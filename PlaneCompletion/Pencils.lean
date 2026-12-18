module

public import PlaneCompletion.Geometry

@[expose] public section

/-! Lines are subsets of the fixed set of labelled points. The pencil through a
point partitions the other points it covers. -/
open Finset
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide

variable {β : Type} {F : Finset (Finset β)} {L K : Finset β} {x : β} {q r : ℤ}

def Linear (F : Finset (Finset β)) : Prop :=
  ∀ ⦃L⦄, L ∈ F → ∀ ⦃K⦄, K ∈ F → L ≠ K → (L ∩ K).card ≤ 1

def pencil (F : Finset (Finset β)) (x : β) := F.filter fun L => x ∈ L

def covered (F : Finset (Finset β)) (x : β) :=
  (pencil F x).biUnion fun L => L.erase x

theorem double (F : Finset (Finset β)) (w : β → ℤ) [Fintype β] :
    ∑ x, (pencil F x).card * w x = ∑ L ∈ F, ∑ x ∈ L, w x := by
  simp only [pencil, ← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem count (F : Finset (Finset β)) [Fintype β] :
    (∑ x, ((pencil F x).card : ℤ)) = ∑ L ∈ F, (L.card : ℤ) := by
  simpa using double F (fun _ => 1)

theorem Linear.identify (h : Linear F) (hl : L ∈ F) (hk : K ∈ F)
    {S : Finset β} (sz : 1 < S.card) (a : S ⊆ L) (b : S ⊆ K) : L = K :=
  by_contra fun ne => sz.not_ge ((card_le_card (subset_inter a b)).trans (h hl hk ne))

theorem Linear.pencilDisjoint (h : Linear F) (x : β) :
    (↑(pencil F x) : Set (Finset β)).PairwiseDisjoint (fun L => L.erase x) := by
  intro L hl K hk ne
  obtain ⟨a,b⟩ := mem_filter.mp hl
  obtain ⟨c,d⟩ := mem_filter.mp hk
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  exact (mem_erase.mp hy).1 (card_le_one.mp (h a c ne) y
    (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp hy').2⟩) x (mem_inter.mpr ⟨b,d⟩))

theorem Linear.coverSize (h : Linear F) (x : β) :
    ((covered F x).card : ℤ) = ∑ L ∈ pencil F x, ((L.card : ℤ)-1) := by
  rw [covered,card_biUnion (h.pencilDisjoint x),Nat.cast_sum]
  apply sum_congr rfl
  intro L hl
  have a := (mem_filter.mp hl).2
  rw [card_erase_of_mem a, Int.natCast_sub (card_pos.mpr ⟨x,a⟩)]
  rfl

theorem missSelf (F : Finset (Finset β)) (x : β) : x ∉ covered F x := by
  simp [covered]

theorem Linear.trace (h : Linear F) (hx : x ∉ L) :
    (L ∩ covered F x).card = ∑ K ∈ pencil F x, (L ∩ K).card := by
  have e : L ∩ covered F x = (pencil F x).biUnion fun K => L ∩ (K.erase x) := by
    ext y
    simp only [mem_inter,covered,mem_biUnion]
    grind
  have d : (↑(pencil F x) : Set (Finset β)).PairwiseDisjoint
      (fun K => L ∩ (K.erase x)) := by
    intro K a J b ne
    exact Disjoint.mono inter_subset_right inter_subset_right (h.pencilDisjoint x a b ne)
  rw [e,card_biUnion d]
  apply sum_congr rfl
  intro K _
  congr 1
  ext y
  simp only [mem_inter,mem_erase]
  grind

variable [Fintype β]

theorem Linear.capacity (h : Linear F) (x : β) :
    (∑ L ∈ pencil F x, ((L.card : ℤ)-1)) ≤ (Fintype.card β : ℤ)-1 := by
  rw [←h.coverSize]
  have e := card_le_univ (insert x (covered F x))
  rw [card_insert_of_notMem (missSelf F x)] at e
  omega

/-- A pencil of at least q+1 heavy lines partitions the entire point set off x.
This bounds the lengths of the other lines as well. -/
theorem Linear.fullPoint (h : Linear F) (hq : 2 ≤ q)
    (n : (Fintype.card β : ℤ) = planeSize q)
    (hHeavy : ∀ L ∈ F, q+1 ≤ (L.card : ℤ)) (big : q+1 ≤ ((pencil F x).card : ℤ)) :
    (∀ L ∈ F, (L.card : ℤ) = q+1) ∧
    ∀ L ∈ F, x ∈ L → ∀ K ∈ F, ¬Disjoint L K := by
  have lo (L) (hl : L ∈ pencil F x) : q ≤ (L.card : ℤ)-1 := by
    have := hHeavy L (mem_filter.mp hl).1
    omega
  have b := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul] at b
  have c := h.capacity x
  unfold planeSize at n
  have eq : ((pencil F x).card : ℤ) = q+1 := by nlinarith
  have tight : (∑ _L ∈ pencil F x, q) = ∑ L ∈ pencil F x, ((L.card : ℤ)-1) := by
    rw [sum_const,nsmul_eq_mul]; nlinarith
  have all : insert x (covered F x) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_insert_of_notMem (missSelf F x)]
    have z := h.coverSize x
    nlinarith
  have off (K) (hk : K ∈ F) (hx : x ∉ K) :
      (K.card : ℤ) = q+1 ∧ ∀ L ∈ pencil F x, (K ∩ L).card = 1 := by
    have sub : K ⊆ covered F x := by
      intro y hy
      have : y ∈ insert x (covered F x) := by rw [all]; simp
      exact (mem_insert.mp this).resolve_left (by rintro rfl; contradiction)
    have le (L) (hl : L ∈ pencil F x) : (K ∩ L).card ≤ 1 :=
      h hk (mem_filter.mp hl).1 (by rintro rfl; exact hx (mem_filter.mp hl).2)
    have a := h.trace hx
    rw [inter_eq_left.mpr sub] at a
    have b' := sum_le_sum le
    rw [sum_const,smul_eq_mul,mul_one] at b'
    have := hHeavy K hk
    refine ⟨by omega,(sum_eq_sum_iff_of_le le).mp ?_⟩
    rw [sum_const,smul_eq_mul,mul_one]; omega
  constructor
  · intro K hk
    by_cases hx : x ∈ K
    · have := (sum_eq_sum_iff_of_le lo).mp tight K (mem_filter.mpr ⟨hk,hx⟩)
      omega
    exact (off K hk hx).1
  · intro L hl hx K hk bad
    have hx' : x ∉ K := disjoint_left.mp bad hx
    have a := (off K hk hx').2 L (mem_filter.mpr ⟨hl,hx⟩)
    rw [disjoint_iff_inter_eq_empty.mp bad.symm] at a
    simp at a

/-- The full-length rows after discarding short rows, with r rows absent. -/
structure Core (q r : ℤ) (F : Finset (Finset β)) : Prop where
  order : 2 ≤ q
  points : (Fintype.card β : ℤ) = planeSize q
  lines : (F.card : ℤ) = planeSize q - r
  length : ∀ L ∈ F, (L.card : ℤ) = q+1
  linear : Linear F

def defect (q : ℤ) (F : Finset (Finset β)) (x : β) := q+1-((pencil F x).card : ℤ)
def missed (F : Finset (Finset β)) (L : Finset β) := F.filter (Disjoint L)

namespace Core
variable (g : Core q r F)
include g

theorem nonneg (x : β) : 0 ≤ defect q F x := by
  have a := g.linear.capacity x
  rw [sum_congr rfl (g := fun _ => q) (fun L hl => by
    rw [g.length _ (mem_filter.mp hl).1]; ring),sum_const,nsmul_eq_mul,g.points,planeSize] at a
  unfold defect
  nlinarith [g.order]

theorem total : (∑ x, defect q F x) = r*(q+1) := by
  simp only [defect,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,g.points,count]
  rw [sum_congr rfl g.length,sum_const,nsmul_eq_mul,g.lines]
  ring

theorem notDisjoint (hl : L ∈ F) : ¬Disjoint L L := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by have := g.length L hl; have := g.order; omega)
  exact fun d => disjoint_left.mp d hx hx

theorem misses (hl : L ∈ F) :
    ((missed F L).card : ℤ) = (∑ x ∈ L, defect q F x)-r := by
  have split (K) (hk : K ∈ F) :
      ((K ∩ L).card : ℤ) = 1 + (if L = K then q else 0) - (if Disjoint L K then 1 else 0) := by
    by_cases e : L = K
    · subst K
      rw [ite_eq_right (g.notDisjoint hl), inter_self, g.length L hl, ite_eq_left rfl]
      ring
    rw [ite_eq_right e]
    by_cases d : Disjoint L K
    · simp [d,disjoint_iff_inter_eq_empty.mp d.symm]
    rw [ite_eq_right d]
    have lo : 0 < (K ∩ L).card :=
      card_pos.mpr (ne_empty_iff_nonempty.mp (fun h => d (disjoint_iff_inter_eq_empty.mpr h).symm))
    have hi := g.linear hk hl (Ne.symm e)
    omega
  have z := double F (fun x => if x ∈ L then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one] at z
  rw [sum_congr rfl split,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_ite_eq,ite_eq_left hl,sum_boole,g.lines] at z
  unfold missed defect
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,g.length L hl]
  unfold planeSize at z
  linarith

theorem pairs :
    (∑ L ∈ F, ((missed F L).card : ℤ)) = r*(q+r) - ∑ x, (defect q F x)^2 := by
  rw [sum_congr rfl (fun _ hl => g.misses hl),sum_sub_distrib,←double,sum_const,
    nsmul_eq_mul,g.lines]
  have z (x : β) : ((pencil F x).card : ℤ)*defect q F x =
      (q+1)*defect q F x - (defect q F x)^2 := by unfold defect; ring
  simp_rw [z]
  rw [sum_sub_distrib,←mul_sum,g.total,planeSize]
  ring

theorem many (hl : L ∈ F) (hk : K ∈ F) (d : Disjoint L K) :
    q+1-r ≤ ((missed F L).card : ℤ) := by
  have a (x) (hx : x ∈ L) : 1 ≤ defect q F x := by
    by_contra! bad
    unfold defect at bad
    exact (g.linear.fullPoint g.order g.points (fun i hi => (g.length i hi).ge)
      (x := x) (by omega)).2 L hl hx K hk d
  have z := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,mul_one,g.length L hl] at z
  rw [g.misses hl]; omega

theorem ordinary (small : r ≤ q+1) (pos : 0 < r) : ∃ x, defect q F x = 1 := by
  by_contra! bad
  have z := sum_le_sum (s := (univ : Finset β)) fun x _ =>
    show 2*defect q F x ≤ (defect q F x)^2 by
      rcases (g.nonneg x).eq_or_lt with e|e
      · rw [←e]; norm_num
      have a := bad x
      nlinarith [show 2 ≤ defect q F x by omega]
  rw [←mul_sum,g.total] at z
  have b : 0 ≤ r*(q+r) - ∑ x, (defect q F x)^2 := by
    rw [←g.pairs]
    exact sum_nonneg fun _ _ => Int.natCast_nonneg _
  nlinarith only [b,z,mul_pos pos (show 0 < q+2-r by omega)]

end Core
end PlaneCompletion.OneSide
