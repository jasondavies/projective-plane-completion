module

public import PlaneCompletion.Geometry

@[expose] public section

open Finset Function
namespace PlaneCompletion
variable {α β : Type} [Fintype α] [Fintype β] {q s : ℤ} {M : α → β → ℤ}
open scoped Classical

def hit (M : α → β → ℤ) (i j : α) := ∑ t, M i t * M j t
noncomputable def W (M : α → β → ℤ) (q : ℤ) (i j : α) :=
  1 + (if i = j then q else 0) - hit M i j

omit [Fintype α] in
theorem Wsym (M : α → β → ℤ) (q : ℤ) (i j : α) : W M q i j = W M q j i := by
  unfold W hit; simp [eq_comm,mul_comm]

end PlaneCompletion
