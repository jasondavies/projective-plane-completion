module

public import PlaneCompletion.Basic

@[expose] public section

open Finset Function
namespace PlaneCompletion
variable {α β : Type*} {M : α → β → ℤ} {A : Finset α} {B : Finset β} {q : ℤ}

def light (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) :=
  A.filter fun i => ¬ q < deg M B i

theorem splitSum (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) (g : α → ℤ) :
    ∑ i ∈ heavy M A B q, g i + ∑ i ∈ light M A B q, g i = ∑ i ∈ A, g i :=
  sum_filter_add_sum_filter_not A _ g

theorem splitCard (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) :
    ((heavy M A B q).card : ℤ) + (light M A B q).card = A.card := by
  simpa using splitSum M A B q (fun _ => 1)

theorem totals (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) :
    let P := heavy M A B q
    (q+1)*P.card ≤ mass M P B ∧ mass M A B - q*(A.card - (P.card : ℤ)) ≤ mass M P B := by
  have i : (∑ _ ∈ heavy M A B q, (q+1)) ≤ mass M (heavy M A B q) B := by
    apply sum_le_sum
    intro x hx
    have := (mem_filter.mp hx).2
    omega
  have j : (∑ x ∈ light M A B q, deg M B x) ≤ ∑ _ ∈ light M A B q, q :=
    sum_le_sum fun _ hx => le_of_not_gt (mem_filter.mp hx).2
  rw [sum_const, nsmul_eq_mul] at i j
  dsimp only
  unfold mass at *
  constructor
  · linarith
  · linarith [splitSum M A B q (deg M B), congrArg (q * ·) (splitCard M A B q)]

theorem Free.one (f : Free M) (A : Finset α) (B : Finset β) (q : ℤ) :
    let P := heavy M A B q
    let T := heavy (swap M) B A q
    (q-1)*mass M P B + mass M P T -
       (q-1)*(mass (swap M) T A - q*T.card - (mass M A B-q*B.card))
      ≤ (P.card : ℤ)*(A.card-(1:ℤ)) := by
  intro P T
  let U := light (swap M) B A q
  let x := deg (swap M) P
  let d := deg (swap M) A
  have hp : P ⊆ A := filter_subset _ _
  have hi : ∑ j ∈ T, q*x j ≤ ∑ j ∈ T, x j * (d j-1) := by
    apply sum_le_sum
    intro j hj
    have e : q < d j := (mem_filter.mp hj).2
    rw [mul_comm q]
    exact mul_le_mul_of_nonneg_left (by omega) (sum_nonneg fun i _ => f.nonneg i j)
  have lo : ∑ j ∈ U, ((q-1)*x j - (q-1)*(q-d j)) ≤ ∑ j ∈ U, x j*(d j-1) := by
    apply sum_le_sum
    intro j hj
    have e : d j ≤ q := le_of_not_gt (mem_filter.mp hj).2
    have e' : x j ≤ d j := sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => f.nonneg i j)
    rcases eq_or_lt_of_le e with ee|ee
    · rw [ee]; exact le_of_eq (by ring)
    nlinarith only [mul_nonneg (show 0 ≤ q-1-x j by omega) (sub_nonneg.mpr e)]
  rw [← mul_sum] at hi
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at lo
  have cx := f.cross B hp
  change ∑ j ∈ B, x j * (d j - 1) ≤ _ at cx
  rw [← splitSum (swap M) B A q] at cx
  rw [turn M P B, turn M P T, turn M A B]
  change (q-1)*(∑ j ∈ B, x j) + (∑ j ∈ T, x j) -
    (q-1)*((∑ j ∈ T, d j) - q*T.card - ((∑ j ∈ B, d j) - q*B.card)) ≤ _
  rw [← splitSum (swap M) B A q x, ← splitSum (swap M) B A q d]
  have sc : (T.card : ℤ) + U.card = B.card := splitCard _ _ _ _
  change (∑ j ∈ T, x j * (d j-1)) + (∑ j ∈ U, x j * (d j-1)) ≤ _ at cx
  rw [← sc]
  change (q-1)*((∑ j ∈ T, x j)+(∑ j ∈ U, x j)) + _ -
    (q-1)*((∑ j ∈ T, d j) - _ - ((∑ j ∈ T, d j)+(∑ j ∈ U, d j) - _)) ≤ _
  linarith only [hi,lo,cx]

/-- Counts after orienting the array so that the number of heavy rows is larger. -/
structure Counts (q r n a e h k H X : ℤ) : Prop where
  size : n = q^2+q+1-r
  marks : q*n+a ≤ e
  pos : 0 < h
  kpos : 0 < k
  order : k ≤ h
  big : (q+1)*h ≤ H
  rest : e-q*(n-h) ≤ H
  nonneg : 0 ≤ X
  overlap : 2*X ≤ (2*q-r)*(h+k)-2*(q-1)*a
  cut : ∀ m j : ℤ, 0 ≤ m → m ≤ h → 0 ≤ j → 2*j*(q+1)*m-n*j*(j+1) ≤ m*(m-1)
  lines : ∀ b L : ℤ, 2*b*X-k*b*(b+1)+2*L*(H-X)-(n-k)*L*(L+1) ≤ h*(h-1)
  cs : ∀ L D : ℤ, 0 ≤ D → D ≤ L*k-X →
    (2*L*H-n*L*(L+1)+D-h*(h-1))*h+D^2 ≤ 0

theorem hpos (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ)
    (e : q*A.card < mass M A B) : (0:ℤ) < (heavy M A B q).card := by
  by_contra! h
  have z := card_eq_zero.mp (show (heavy M A B q).card = 0 by omega)
  have := (totals M A B q).2
  simp [z, mass] at this
  unfold mass at e
  linarith

theorem Free.counts (f : Free M) {r n a : ℤ} (hq : 1 ≤ q)
    (hn : n = q^2+q+1-r) (ha : 0 < a)
    (na : (A.card : ℤ) = n) (nb : (B.card : ℤ) = n) (he : q*n+a ≤ mass M A B)
    (ord : (heavy (swap M) B A q).card ≤ (heavy M A B q).card) :
    let P := heavy M A B q
    let T := heavy (swap M) B A q
    Counts q r n a (mass M A B) P.card T.card (mass M P B) (mass M P T) := by
  intro P T
  let U := light (swap M) B A q
  let x := deg (swap M) P
  have sc : (T.card : ℤ)+U.card = n := (splitCard _ _ _ _).trans nb
  have hx : (∑ j ∈ T, x j) = mass M P T := (turn M P T).symm
  have hu : (∑ j ∈ U, x j) = mass M P B - mass M P T := by
    rw [turn M P B, ← hx]
    exact eq_sub_of_add_eq' (splitSum (swap M) B A q x)
  have pair : ∑ j ∈ B, x j*(x j-1) ≤ (P.card : ℤ)*(P.card-1) :=
    f.cross B (Subset.refl P)
  have kp : (0:ℤ) < T.card := hpos (swap M) B A q (by rw [nb, ← turn]; omega)
  have hk : (T.card : ℤ) ≤ P.card := by exact_mod_cast ord
  refine ⟨hn,he,by omega,kp,hk,(totals M A B q).1,by rw [←na]; exact (totals M A B q).2,
    sum_nonneg fun i _ => sum_nonneg fun j _ => f.nonneg i j,?_,?_,?_,?_⟩
  · have c := f.one A B q
    have d := f.flip.one B A q
    rw [show swap (swap M) = M from rfl] at d
    dsimp only at d c
    rw [← turn M A B, ← turn M P T] at d
    rw [na, nb] at c d
    rw [hn] at c d he
    dsimp [P,T] at *
    linarith only [c,d,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hq)]
  · intro m j hm hmh hj
    rw [← nb]
    exact f.cut A B q hm hmh hj
  · intro b L
    have z := add_le_add (tangent T x b) (tangent U x L)
    rw [hx, hu] at z
    rw [← splitSum (swap M) B A q] at pair
    have := z.trans pair
    rw [←sc]
    linarith only [this]
  · intro L D hd hs
    let y := fun j => L-x j
    have sy : ∑ j ∈ T, y j = L*T.card - mass M P T := by
      simp only [y,sum_sub_distrib,sum_const,nsmul_eq_mul,hx]; ring
    have cs := sum_mul_sq_le_sq_mul_sq T y (fun _ => (1:ℤ))
    simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,sy] at cs
    have c1 : D^2 ≤ (∑ j ∈ T, y j^2)*P.card :=
      (pow_le_pow_left₀ hd hs 2).trans (cs.trans (mul_le_mul_of_nonneg_left hk
        (sum_nonneg fun _ _ => sq_nonneg _)))
    rw [← pairLine B x L, ← splitSum (swap M) B A q (fun j => (L-x j)*(L-x j+1)), nb] at pair
    have ht : ∑ j ∈ T, (L-x j)*(L-x j+1) = (∑ j ∈ T, y j^2) + ∑ j ∈ T, y j := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by unfold y; ring
    have pos : 0 ≤ ∑ j ∈ U, (L-x j)*(L-x j+1) := sum_nonneg fun _ _ => cons _
    rw [ht,sy,show (∑ j ∈ B, x j) = mass M P B from (turn M P B).symm] at pair
    change _ + (_ + ∑ j ∈ U, (L-x j)*(L-x j+1)) ≤ _ at pair
    have z : 2*L*mass M P B-n*L*(L+1)+D-P.card*(P.card-(1:ℤ)) ≤ -(∑ j ∈ T, y j^2) := by
      linarith only [pair, hs, pos]
    linarith only [c1,mul_le_mul_of_nonneg_right z (show (0:ℤ) ≤ P.card by omega)]

end PlaneCompletion
