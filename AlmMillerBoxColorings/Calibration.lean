module

public import AlmMillerBoxColorings.Defs

/-!
# Calibration Theorem on `[2] × [2] × [2]`

Certifies anti-vacuity of `IsBoxFree` by exhibiting a box-free 2-coloring of `[2] × [2] × [2]`.
-/

@[expose] public section

namespace AlmMillerBoxColorings

/-- Coloring the origin `(0, 0, 0)` with `true` and all other seven corners with `false`
is box-free on `[2] × [2] × [2]`. -/
theorem exists_boxFree_2_2_2 : HasBoxFree2Coloring 2 2 2 := by
  refine ⟨fun x y z => x.val == 0 && y.val == 0 && z.val == 0, ?_⟩
  intro x₁ x₂ hx y₁ y₂ hy z₁ z₂ hz hbox
  have hx1 : x₁.val = 0 := by omega
  have hx2 : x₂.val = 1 := by omega
  have hy1 : y₁.val = 0 := by omega
  have hy2 : y₂.val = 1 := by omega
  have hz1 : z₁.val = 0 := by omega
  have h1 : (x₁.val == 0 && y₁.val == 0 && z₁.val == 0) = true := by
    simp [hx1, hy1, hz1]
  have h2 : (x₁.val == 0 && y₂.val == 0 && z₁.val == 0) = false := by
    simp [hx1, hy2, hz1]
  have hcontra := hbox.1
  dsimp only at hcontra
  rw [h1, h2] at hcontra
  exact Bool.noConfusion hcontra

end AlmMillerBoxColorings
