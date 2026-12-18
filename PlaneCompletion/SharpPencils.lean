module

public import PlaneCompletion.Unjoined
public import PlaneCompletion.PencilDefects

@[expose] public section

/-! At the affine bound, the positive excess is concentrated on one line. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.OneSide.Boundary

variable {β : Type} [Fintype β] {F : Finset (Finset β)}
  {L K : Finset β} {q k : ℤ} {x y z : β}

omit [Fintype β] in
theorem avoid (hl : L ∈ F) (hx : x ∉ L) : L ∈ F \ pencil F x :=
  mem_sdiff.mpr ⟨hl,fun a => hx (mem_filter.mp a).2⟩

theorem onLine (hl : L ∈ F) (hx : x ∈ L) (hy : y ∈ unjoined F x) : y ∉ L := by
  intro b
  have a := (mem_sdiff.mp hy).2
  by_cases e : y = x
  · exact a (mem_insert.mpr (Or.inl e))
  exact a (mem_insert.mpr (Or.inr (mem_biUnion.mpr
    ⟨L,mem_filter.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨e,b⟩⟩)))

theorem away (hy : y ∈ unjoined F x) : y ∈ forced F x :=
  mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hy).2 (mem_insert.mpr (Or.inr h))⟩

theorem forceCard (F : Finset (Finset β)) (x : β) :
    (forced F x).card = (unjoined F x).card+1 := by
  have a : unjoined F x = (forced F x).erase x := by ext; simp [unjoined,forced]
  rw [a,card_erase_add_one (mem_forced F x)]

namespace Family

variable (g : Family q k 0 F)
include g

theorem tight (a : weight q F x = gap q F x+1)
    (b : gap q F x = 0 ∨ weight q F x = k) :
    (∀ z ∈ unjoined F x, gap q F z = 0) ∧
    ∀ L ∈ F, x ∉ L → ((L ∩ unjoined F x).card : ℤ) = 1+gap q F x+excess q L := by
  have h := g.identity x
  have u (z) (_ : z ∈ unjoined F x) := g.upper z
  have v (L) (hl : L ∈ F \ pencil F x) : 0 ≤ remainder q F x L := sub_nonneg.mpr (g.trace hl)
  have eq : (∑ z ∈ unjoined F x, gap q F z) +
      ∑ L ∈ F \ pencil F x, remainder q F x L = 0 := by
    rw [h]
    rcases b with z|z
    · rw [a,z]; ring
    rw [←z,a]; ring
  obtain ⟨left,right⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg u) (sum_nonneg v)).mp eq
  refine ⟨(sum_eq_zero_iff_of_nonneg u).mp left, fun L hl n => ?_⟩
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg v).mp right L (avoid hl n))

theorem pencilWeight (hl : L ∈ F) (hx : x ∈ L) : excess q L ≤ weight q F x :=
  single_le_sum (s := pencil F x) (fun _ h => g.nonneg _ (mem_filter.mp h).1)
    (mem_filter.mpr ⟨hl,hx⟩)

theorem weightOne (hq : 2 ≤ q) (a : gap q F x = 0) (p : 0 < weight q F x) :
    weight q F x = 1 := by
  have b := (sum_nonneg (fun z _ => g.upper z)).trans (g.bound x)
  rw [a] at b
  by_contra h
  linarith only [b,mul_pos (show 0 < q-1 by omega) (show 0 < weight q F x-1 by omega)]

theorem restZero (a : weight q F x = 1) (hl : L ∈ F) (hx : x ∈ L)
    (p : 0 < excess q L) (hk : K ∈ F) (v : x ∈ K) (ne : K ≠ L) :
    excess q K = 0 := by
  have w := single_le_sum (s := (pencil F x).erase L)
    (fun J h => g.nonneg J (mem_filter.mp (mem_erase.mp h).2).1)
    (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hk,v⟩⟩)
  rw [sum_erase_eq_sub (show L ∈ pencil F x from mem_filter.mpr ⟨hl,hx⟩)] at w
  unfold weight load at a
  have := g.nonneg _ hk
  omega

theorem fullTrace (a : gap q F x = 0) (p : weight q F x = 1) (hl : L ∈ F)
    (v : excess q L = 0) : (L ∩ forced F x).card = 1 := by
  by_cases e : x ∈ L
  · have h : L ∩ forced F x = {x} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨mem_inter.mpr ⟨e,mem_forced _ _⟩,
        fun _ h => not_joined (mem_inter.mp h).2 hl e (mem_inter.mp h).1⟩
    rw [h,card_singleton]
  have h : L ∩ forced F x = L ∩ unjoined F x := by
    ext z
    simp [forced,unjoined]
    grind
  rw [h]
  have b := (g.tight (show weight q F x = gap q F x+1 by omega) (Or.inl a)).2 L hl e
  omega

/-- A second long line would give two q-sets differing in one point.
Every regular line through the differing point would have to use its mate. -/
private theorem second (hq : 3 ≤ q) (a : gap q F x = 0) (p : weight q F x = 1)
    (hl : L ∈ F) (pos : 0 < excess q L) (off : x ∉ L) : False := by
  obtain ⟨b,v⟩ := g.tight (show weight q F x = gap q F x+1 by omega) (Or.inl a)
  have size := v L hl off
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp (show 1 < (L ∩ unjoined F x).card by omega)
  obtain ⟨i,zx⟩ := mem_inter.mp hz
  obtain ⟨j,wx⟩ := mem_inter.mp hw
  have c := b z zx
  have u := g.weightOne (by omega) c (pos.trans_le (g.pencilWeight hl i))
  have t := g.weightOne (by omega) (b w wx) (pos.trans_le (g.pencilWeight hl j))
  have diff : (forced F x \ forced F z).card ≤ 1 := by
    have sub : forced F x \ forced F z ⊆ (L ∩ unjoined F x).erase z := by
      intro y hy
      obtain ⟨h,n⟩ := mem_sdiff.mp hy
      have yz : y ≠ z := by rintro rfl; exact n (mem_forced _ _)
      have cov : y ∈ covered F z := by
        by_contra q
        exact n (mem_sdiff.mpr ⟨mem_univ _,q⟩)
      obtain ⟨J,hJ,hj⟩ := mem_biUnion.mp cov
      obtain ⟨m,k⟩ := mem_filter.mp hJ
      have l := (mem_erase.mp hj).2
      have eq : J = L := by
        by_contra bad
        have e := g.fullTrace a p m (g.restZero u hl i pos m k bad)
        exact yz (card_le_one.mp e.le _ (mem_inter.mpr ⟨l,h⟩) _ (mem_inter.mpr ⟨k,away zx⟩))
      subst J
      have yx : y ≠ x := by rintro rfl; contradiction
      exact mem_erase.mpr ⟨yz,mem_inter.mpr ⟨l,mem_sdiff.mpr ⟨mem_univ _,fun r =>
        (mem_insert.mp r).elim yx (mem_sdiff.mp h).2⟩⟩⟩
    have e := g.pencilWeight hl i
    have := card_erase_add_one hz
    have := card_le_card sub
    omega
  have other : (forced F z \ forced F x).card ≤ 1 := by
    have xx := g.size x
    have zz := g.size z
    rw [a,p] at xx
    rw [c,u] at zz
    have := forceCard F x
    have := forceCard F z
    rw [card_sdiff,inter_comm] at diff
    rw [card_sdiff]
    omega
  have two : 1 < ((pencil F w).erase L).card := by
    have := card_erase_add_one (show L ∈ pencil F w from mem_filter.mpr ⟨hl,j⟩)
    have h := b _ wx
    unfold gap at h
    omega
  have point (J) (h : J ∈ (pencil F w).erase L) :
      ∃ y ∈ forced F z \ forced F x, y ∈ J := by
    obtain ⟨d,f⟩ := mem_erase.mp h
    obtain ⟨l,m⟩ := mem_filter.mp f
    have e := g.restZero t hl j pos l m d
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (J ∩ forced F z).card by
      rw [g.fullTrace c u l e]; decide)
    obtain ⟨n,r⟩ := mem_inter.mp hy
    refine ⟨y,mem_sdiff.mpr ⟨r,?_⟩,n⟩
    intro bad
    have eq := card_le_one.mp (g.fullTrace a p l e).le
      _ (mem_inter.mpr ⟨n,bad⟩) _ (mem_inter.mpr ⟨m,away wx⟩)
    subst y
    exact ne (not_joined r hl i j).symm
  obtain ⟨J,hJ,K,hK,d⟩ := one_lt_card.mp two
  obtain ⟨y,v',n⟩ := point J hJ
  obtain ⟨y',w',n'⟩ := point K hK
  have e := card_le_one.mp other _ v' _ w'
  subst y'
  obtain ⟨j1,j2⟩ := mem_filter.mp (mem_erase.mp hJ).2
  obtain ⟨k1,k2⟩ := mem_filter.mp (mem_erase.mp hK).2
  have eq := card_le_one.mp (g.linear j1 k1 d)
    _ (mem_inter.mpr ⟨n,n'⟩) _ (mem_inter.mpr ⟨j2,k2⟩)
  exact (mem_sdiff.mp v').2 (eq ▸ away wx)

theorem allThrough (p : weight q F x = k) (hl : L ∈ F) (a : 0 < excess q L) :
    x ∈ L := by
  by_contra off
  have b := single_le_sum (s := F \ pencil F x)
    (fun J h => g.nonneg J (mem_sdiff.mp h).1) (avoid hl off)
  rw [sum_sdiff_eq_sub (show pencil F x ⊆ F from filter_subset _ _),g.total] at b
  unfold weight load at p
  omega

theorem uniqueLong (hk : 1 ≤ k) (small : k < q) (hl : L ∈ F) (a : 0 < excess q L)
    (hv : K ∈ F) (d : 0 < excess q K) : L = K := by
  by_contra ne
  change L ≠ K at ne
  have two : 2 ≤ k := by
    have u := single_le_sum (s := F.erase L) (fun J h => g.nonneg J (mem_erase.mp h).2)
      (mem_erase.mpr ⟨ne.symm,hv⟩)
    rw [sum_erase_eq_sub hl,g.total] at u
    omega
  obtain ⟨x,hx,ratio⟩ := g.minimum (by omega) le_rfl (by omega)
  have m := g.squeeze hx ratio
  let y := gap q F x
  let p := weight q F x
  have hy : 0 ≤ y := g.upper x
  have hp : y < p := hx
  have le : p ≤ k := by simpa [p] using g.cap x
  have w : 0 < p*(q-1)-y*k := sub_pos.mpr
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (show 0 < k by omega))
      (mul_le_mul_of_nonneg_left (show k ≤ q-1 by omega) (by omega)))
  have t := mul_nonneg hy (sub_nonneg.mpr le)
  have eq : p = y+1 := by
    by_contra e
    linarith only [m,t,mul_pos (show 0 < p-y-1 by omega) w]
  by_cases e : y = 0
  · have hit (J) (b : J ∈ F) (c : 0 < excess q J) : x ∈ J := by
      by_contra off
      exact g.second (by omega) e (show p = 1 by omega) b c off
    have hz := g.restZero (show p = 1 by omega) hl (hit _ hl a) a hv (hit _ hv d) ne.symm
    omega
  have pk : p = k := by
    by_contra f
    linarith only [m,mul_pos (show 0 < y by omega) (show 0 < k-p by omega),
      mul_nonneg (show 0 ≤ p-y-1 by omega) w.le]
  have all (z : β) (_ : z ∈ univ) :
      weight q F z ≤ gap q F z + if z = x then 1 else 0 := by
    split
    · rename_i h
      subst z
      exact eq.le
    rename_i hz
    have diff : weight q F z < k := by
      by_contra! bad
      have sz := g.cap z
      have b : weight q F z = k := by omega
      exact hz (card_le_one.mp (g.linear hl hv ne)
        z (mem_inter.mpr ⟨g.allThrough b hl a,g.allThrough b hv d⟩)
        x (mem_inter.mpr ⟨g.allThrough pk hl a,g.allThrough pk hv d⟩))
    by_contra! bad
    have l : k ≤ p*(weight q F z-gap q F z) := by
      rw [pk]
      exact le_mul_of_one_le_right (by omega) (by omega)
    have id := congrArg (fun n => n*weight q F z) eq
    linarith only [diff,l,id,ratio z]
  have ub := sum_le_sum all
  rw [sum_add_distrib,g.gapSum] at ub
  simp only [sum_ite_eq',mem_univ,ite_true] at ub
  linarith only [ub,g.weightSum,hk]

theorem concentration (hk : 1 ≤ k) (small : k < q) :
    ∃ L ∈ F, excess q L = k ∧ ∀ J ∈ F, J ≠ L → excess q J = 0 := by
  have pos : ∃ L ∈ F, 0 < excess q L := by
    by_contra! h
    have u := sum_nonpos h
    rw [g.total] at u
    omega
  obtain ⟨L,hl,a⟩ := pos
  have zero (J) (hj : J ∈ F) (ne : J ≠ L) : excess q J = 0 :=
    le_antisymm (not_lt.mp fun d => ne (g.uniqueLong hk small hj d hl a)) (g.nonneg _ hj)
  refine ⟨L,hl,?_,zero⟩
  have h := g.total
  rwa [sum_eq_single_of_mem L hl zero,add_zero] at h

end Family
end PlaneCompletion.OneSide.Boundary
