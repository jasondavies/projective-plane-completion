module

public import PlaneCompletion.Rectangles
public import PlaneCompletion.Subfield

@[expose] public section

/-! The deleted configurations of sizes eight and eleven come from
complements inside the plane of order three. -/
open Finset Function
open scoped Classical
noncomputable section
namespace PlaneCompletion.Recovery
open OneSide
variable {q b c t K : ℤ}

theorem squareUpper (hq : 2 ≤ q) (hb : 0 ≤ b) (lim : 9*b^2 ≤ q)
    {e : ℤ} (he : 0 ≤ e) (small : Upper b e) : Upper (side q b) (bound q b e) := by
  rw [show bound q b e = baseline q b b + e by unfold bound baseline planeSize; ring]
  exact deletionUpper hq hb hb (by simpa using lim) he small

private theorem orient {n a q : ℤ} {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    (f : Free M) (hq : 1 ≤ q) (hn : n = q^2+q+1-r) (ha : 0 < a)
    (na : (A.card : ℤ) = n) (nb : (B.card : ℤ) = n) (he : q*n+a ≤ mass M A B) :
    ∃ h k H X, Counts q r n a (mass M A B) h k H X := by
  rcases le_total (heavy (swap M) B A q).card (heavy M A B q).card with h|h
  · exact ⟨_,_,_,_, f.counts hq hn ha na nb he h⟩
  · rw [turn] at he ⊢
    exact ⟨_,_,_,_, f.flip.counts hq hn ha nb na he h⟩

private theorem upperOf {q r n a : ℤ} (hq : 1 ≤ q) (hn : n = q^2+q+1-r) (ha : 0 < a)
    (bad : ∀ {e h k H X}, Counts q r n a e h k H X → False) :
    Upper n (q*n+a-1) := by
  intro α β M A B f na nb
  by_contra! he
  obtain ⟨_,_,_,_,g⟩ := orient f hq hn ha na nb (by omega)
  exact bad g

theorem eightSmall : Upper 8 24 := by
  apply upperOf (q := 3) (n := 8) (r := 5) (a := 1) (by decide) (by decide) (by decide)
  intro e h k H X g
  have lo : 2 ≤ h := by linarith only [g.overlap,g.order,g.nonneg]
  have hi : h ≤ 3 := by
    by_contra! bad
    have t := g.cut 4 1 (by decide) (by omega) (by decide)
    contradiction
  linarith only [g.lines 0 1,g.big,g.overlap,g.kpos,lo,
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- The same two counts prove the small upper bound at eleven. -/
theorem elevenSmall : Upper 11 39 := by
  apply upperOf (q := 3) (n := 11) (r := 2) (a := 7) (by decide) (by decide) (by decide)
  intro e h k H X g
  have low : 4 ≤ h := by linarith only [g.overlap,g.order,g.nonneg]
  have high : h < 9 := by
    by_contra! bad
    have := g.cut 9 3 (by decide) bad (by decide)
    contradiction
  have p := g.lines 1 2
  have le : h*(h-1) ≥ 4*H-4*h-38 := by linarith only [p,g.overlap]
  by_cases a : h ≤ 7
  · linarith only [g.marks,g.rest,le,a,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr a)]
  have u : h = 8 := by omega
  rw [u] at le
  linarith only [u,le,g.big]

theorem sharpEight (hq : 576 ≤ q) : Upper (side q 8) (bound q 8 24) :=
  squareUpper (by omega) (by decide) (by norm_num; omega) (by decide) eightSmall

theorem sharpEleven (hq : 1089 ≤ q) : Upper (side q 11) (bound q 11 39) :=
  squareUpper (by omega) (by decide) (by norm_num; omega) (by decide) elevenSmall

theorem thirds (h : ContainsPlane q 3) :
    (576 ≤ q → Exact (side q 8) (bound q 8 24)) ∧
    (1089 ≤ q → Exact (side q 11) (bound q 11 39)) := by
  obtain ⟨_,_,_,_,_,_,_,p,s,u,v⟩ := h
  constructor
  · intro hq
    obtain ⟨_,a,_,b,x,y,z⟩ := s.star (by decide) 4 (by decide)
    exact ⟨sharpEight hq,p.nested s u v a b x y z⟩
  · intro hq
    obtain ⟨_,a,_,b,x,y,z⟩ := s.star (by decide) 1 (by decide)
    exact ⟨sharpEleven hq,p.nested s u v a b x y z⟩

theorem powersEight {k : ℕ} (h : 6 ≤ k) :
    Exact (side (3^k) 8) (bound (3^k) 8 24) := by
  have p := embedded ((isPrimePow_nat_iff 3).mpr ⟨3,1,by decide,by decide,rfl⟩)
    (show 0 < k by omega)
  exact (thirds p).1 (le_trans (by decide : (576:ℤ) ≤ 3^6) (pow_le_pow_right₀ (by decide) h))

theorem powersEleven {k : ℕ} (h : 7 ≤ k) :
    Exact (side (3^k) 11) (bound (3^k) 11 39) := by
  have p := embedded ((isPrimePow_nat_iff 3).mpr ⟨3,1,by decide,by decide,rfl⟩)
    (show 0 < k by omega)
  exact (thirds p).2 (le_trans (by decide : (1089:ℤ) ≤ 3^7) (pow_le_pow_right₀ (by decide) h))

end PlaneCompletion.Recovery
