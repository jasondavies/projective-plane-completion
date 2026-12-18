module

public import PlaneCompletion.FullRows

@[expose] public section

/-! Every full neighbour of an exceptional row misses a column.
The total number of misses controls the union of those neighbourhoods. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

def omitted (M : α → β → ℤ) (q : ℤ) :=
  univ.filter fun x => ∃ i ∈ high M q, W M q i x ≠ 0

def retained (M : α → β → ℤ) (q : ℤ) := univ \ omitted M q

def incomplete (M : α → β → ℤ) (q : ℤ) :=
  (high M q).filter fun i => ∃ x, W M q i x ≠ 0

def intact (M : α → β → ℤ) (q : ℤ) :=
  (high (swap M) q).filter fun j => marks (swap M) j ⊆ retained M q

theorem onRetained (hx : x ∈ retained M q) (hi : i ∈ high M q) : W M q i x = 0 := by
  by_contra z
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,i,hi,z⟩)

omit [Fintype α] [Fintype β] in
theorem limited (f : Free M) (A : Finset α) (B : Finset β) :
    2*mass M A B ≤ 2*(B.card : ℤ) + A.card*(A.card-1 : ℤ) := by
  have d := f.cross B (Subset.refl A)
  have e : ∑ j ∈ B, 2*deg (swap M) A j ≤
      ∑ j ∈ B, (2+deg (swap M) A j*(deg (swap M) A j-1)) :=
    sum_le_sum fun j _ => by linarith only [cons (deg (swap M) A j-2)]
  rw [←mul_sum,←mass,←turn M,sum_add_distrib,sum_const,nsmul_eq_mul] at e
  linarith only [e,d]

theorem Range.few {n e : ℤ} (r : Range q b c t K) (sz : n = (3*K+1)/2)
    (cs : e^2 ≤ n*((q+K)*K))
    (u : 2*(n*(q+1-b)-e) ≤ 2*((q+c)*K)+n*(n-1)) : False := by
  have p := r.pos; have lim := r.small
  have sm : K ≤ 2 → b ≤ 1 ∧ c ≤ 1 := by
    intro k
    constructor
    · nlinarith only [r.br,r.holes,k,cons (b-2)]
    · nlinarith only [r.cr,r.holes,k,cons (c-2)]
  by_cases a : K ≤ 2
  · obtain ⟨hb,hc⟩ := sm a
    interval_cases K
    · have eq : n = 2 := by omega
      rw [eq] at cs u
      have l : q-2 ≤ e := by linarith only [u,hb,hc]
      nlinarith only [cs,l,lim]
    · have eq : n = 3 := by omega
      rw [eq] at cs u
      have l : q-5 ≤ e := by linarith only [u,hb,hc]
      nlinarith only [cs,l,lim]
  have npos : 0 < n := by omega
  have z : 6*e < n*q := by
    by_contra! bad
    have j : 36*((q+K)*K) < n*q^2 := by
      have w : 9*(q+K) ≤ 10*q := by omega
      have l : 40*K < n*q := by
        nlinarith only [show 3*K ≤ 2*n by omega, npos, show 27 ≤ q by omega, show 0 < K by omega]
      linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ K by omega),
        mul_lt_mul_of_pos_right l (show 0 < q by omega)]
    have pos : 0 < n*q := mul_pos npos (by omega)
    nlinarith only [mul_lt_mul_of_pos_left j npos,cs,mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ 6*e+n*q by omega)]
  have w : 2*(q+1-b)-(n-1) ≥ 2*(q-K) := by have := r.quarter; omega
  have a : 12*c < q := by have := r.flip.quarter; omega
  linarith only [u,z,mul_le_mul_of_nonneg_left w npos.le,
    mul_le_mul_of_nonneg_left lim npos.le,
    mul_le_mul_of_nonneg_left (show 3*K ≤ 2*n by omega) (show 0 ≤ q by omega),
    mul_lt_mul_of_pos_right a (show 0 < K by omega)]

namespace Dense
variable (d : Dense M q b c t K)
include d

theorem allMiss :
    ∑ i ∈ high M q, ∑ x, W M q i x ≤ (q+b)*K := by
  have v : ∑ j, load M q j * loss (swap M) q j ≤ ∑ j, q*loss (swap M) q j := by
    apply sum_le_sum
    intro j _
    rcases (d.flip.bounded j).eq_or_lt with z|z
    · rw [←z,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ z.le
    apply (load_le d.free q j).trans
    unfold loss at z; omega
  rw [←mul_sum] at v
  rw [sum_congr rfl (fun _ hi => d.misses hi),sum_sub_distrib,sum_comm]
  simp only [←sum_mul,sum_const,nsmul_eq_mul]
  have h : base q b c t ≤ ((high M q).card : ℤ) := sub_nonneg.mp d.limits.1
  have bc : b*c+t ≤ K := by linarith only [d.range.br,d.range.cr,sq_nonneg (b-c)]
  have z := mul_le_mul_of_nonneg_left h d.range.rows
  unfold base planeSize at z
  change (∑ j, load M q j * loss (swap M) q j) - _ ≤ _
  have q0 : 0 ≤ q := by linarith only [d.range.order]
  linarith only [v,z,mul_le_mul_of_nonneg_left d.flip.losses q0,
    mul_le_mul_of_nonneg_left bc q0,mul_le_mul_of_nonneg_left d.range.sum d.range.rows]

theorem fewIncomplete : ((incomplete M q).card : ℤ) ≤ (q+b)*K := by
  apply le_trans _ d.allMiss
  rw [incomplete,←sum_boole]
  apply sum_le_sum
  intro i _
  split
  next h =>
    obtain ⟨x,hx⟩ := h
    exact le_trans (show 1 ≤ W M q i x by have := d.wpos i x; omega)
      (single_le_sum (fun y _ => d.wpos i y) (mem_univ x))
  exact sum_nonneg (fun y _ => d.wpos i y)

theorem partner (hi : i ∈ high M q) (hx : W M q i x ≠ 0) (hj : j ∈ high (swap M) q)
    (h : M x j = 1) : ∃ k, M i k = 1 ∧ W (swap M) q k j ≠ 0 := by
  have pos : 0 < ∑ y, W M q i y * M y j :=
    lt_of_lt_of_le (show 0 < W M q i x * M x j by rw [h,mul_one]; have := d.wpos i x; omega)
      (single_le_sum (fun y _ => mul_nonneg (d.wpos i y) (d.free.nonneg y j)) (mem_univ x))
  rw [commute,(d.full i).mp hi,(d.flip.full j).mp hj,add_zero,sub_zero] at pos
  by_contra! bad
  have z : ∑ k, M i k * W (swap M) q k j = 0 := by
    apply sum_eq_zero
    intro k _
    rcases d.free.bit i k with a|a
    · rw [a,zero_mul]
    rw [bad k a,mul_zero]
  omega

theorem broken (hx : x ∈ omitted M q) (hj : j ∈ high (swap M) q) (h : M x j = 1) :
    j ∈ incomplete (swap M) q := by
  obtain ⟨i,hi,ne⟩ := (mem_filter.mp hx).2
  obtain ⟨k,_,w⟩ := d.partner hi ne hj h
  exact mem_filter.mpr ⟨hj,k,by rwa [Wsym]⟩

theorem isTest (hj : j ∈ intact M q) : test M q (retained M q) j := by
  obtain ⟨h,s⟩ := mem_filter.mp hj
  refine ⟨s,?_⟩
  intro k
  by_contra ne
  obtain ⟨i,hi,ik⟩ : ∃ i ∈ high M q, M i k = 1 := by
    by_contra! bad
    have z : load M q k = 0 := by
      apply sum_eq_zero
      intro i hi
      exact (d.free.bit i k).resolve_right (bad i hi)
    linarith only [z,d.loadBound k,d.range.order]
  obtain ⟨x,a,z⟩ := d.flip.partner h ne hi ik
  exact z ((Wsym M q x i).trans (onRetained (s (mem_filter.mpr ⟨mem_univ _,a⟩)) hi))

theorem cs (A : Finset β) :
    (∑ j ∈ A, err M q c j)^2 ≤ (A.card : ℤ)*((q+K)*K) := by
  have s : ∑ j ∈ A, (err M q c j)^2 ≤ variance M q c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
  exact (cauchy _ A).trans (mul_le_mul_of_nonneg_left (s.trans d.varianceBound) (Int.natCast_nonneg _))

theorem few : 2*((omitted M q).card : ℤ) < 3*K := by
  by_contra! bad
  have pos := d.range.pos
  obtain ⟨A,s,sz⟩ := exists_subset_card_eq (s := omitted M q) (n := ((3*K+1)/2).toNat)
    (by omega)
  have e : (A.card : ℤ) = (3*K+1)/2 := by omega
  apply d.range.few e (d.flip.cs A)
  have h : (A.card : ℤ)*(q+1-b) - ∑ i ∈ A, err (swap M) q b i ≤
      mass M A (incomplete (swap M) q) := by
    rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have eq : load (swap M) q i = deg M (incomplete (swap M) q) i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj ne
      exact (d.free.bit i j).resolve_right (fun z => ne (d.broken (s hi) hj z))
    rw [←eq,err]
    linarith only [neg_le_abs (load (swap M) q i - (q+1-b))]
  linarith only [h,limited d.free A (incomplete (swap M) q),d.flip.fewIncomplete]

theorem small : 6*((omitted M q).card : ℤ) < q := by
  linarith only [d.few,d.range.small]

end Dense
end PlaneCompletion.Recovery
