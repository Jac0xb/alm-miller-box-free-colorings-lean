module

/-!
# Box-Free 2-Colorings of 3D Grids (`arXiv:2611.19635`)

Formalizes two new world-record box-free 2-colorings of three-dimensional grids
beating Jeremy F. Alm and Alex Miller (*"Constructive and computational methods for
extremal and near-extremal box colorings"*, `arXiv:2611.19635`, November 2026):

1. `exists_boxFree_11_11_11`: existence of a box-free 2-coloring of `[11] × [11] × [11]`
   (improving the largest known box-free cube from `10 × 10 × 10` to `11 × 11 × 11`, and
   reducing the known monochromatic-box count on `11^3` from `8` to `0`).
2. `exists_boxFree_5_7_51`: existence of a box-free 2-coloring of `[5] × [7] × [51]`
   (improving `5 × 7 × 50` to `5 × 7 × 51`).
3. `not_exists_boxFree_5_7_of_ge` and `not_exists_boxFree_5_7_53`: counting upper bound
   proving no box-free 2-coloring of `[5] × [7] × [c]` exists for any `c ≥ 53`.
4. `exists_boxFree_2_2_2`: anti-vacuity calibration on `[2] × [2] × [2]`.
-/

@[expose] public section

namespace AlmMillerBoxColorings

/-- A 2-coloring `f : Fin a → Fin b → Fin c → Bool` of the 3-dimensional grid
`[a] × [b] × [c]` is *box-free* if no axis-parallel box `{x₁, x₂} × {y₁, y₂} × {z₁, z₂}`
(`x₁ < x₂`, `y₁ < y₂`, `z₁ < z₂`) has all eight corners of the same color. -/
def IsBoxFree {a b c : Nat} (f : Fin a → Fin b → Fin c → Bool) : Prop :=
  ∀ x₁ x₂ : Fin a, x₁ < x₂ →
  ∀ y₁ y₂ : Fin b, y₁ < y₂ →
  ∀ z₁ z₂ : Fin c, z₁ < z₂ →
    ¬ (f x₁ y₁ z₁ = f x₁ y₂ z₁ ∧
       f x₁ y₁ z₁ = f x₂ y₁ z₁ ∧
       f x₁ y₁ z₁ = f x₂ y₂ z₁ ∧
       f x₁ y₁ z₁ = f x₁ y₁ z₂ ∧
       f x₁ y₁ z₁ = f x₁ y₂ z₂ ∧
       f x₁ y₁ z₁ = f x₂ y₁ z₂ ∧
       f x₁ y₁ z₁ = f x₂ y₂ z₂)

/-- Existence of a box-free 2-coloring of the 3-dimensional grid `[a] × [b] × [c]`. -/
def HasBoxFree2Coloring (a b c : Nat) : Prop :=
  ∃ f : Fin a → Fin b → Fin c → Bool, IsBoxFree f

/-- Theorem 1 (World Record 1): There exists a box-free 2-coloring of the `11 × 11 × 11` cube. -/
theorem exists_boxFree_11_11_11 : HasBoxFree2Coloring 11 11 11 := by
  sorry

/-- Theorem 2 (World Record 2): There exists a box-free 2-coloring of the `5 × 7 × 51` grid. -/
theorem exists_boxFree_5_7_51 : HasBoxFree2Coloring 5 7 51 := by
  sorry

/-- Theorem 3 (Counting Upper Bound): No box-free 2-coloring of `[5] × [7] × [c]` exists
for any `c ≥ 53`. -/
theorem not_exists_boxFree_5_7_of_ge (c : Nat) (hc : 53 ≤ c) :
    ¬ HasBoxFree2Coloring 5 7 c := by
  sorry

/-- Corollary 3a: No box-free 2-coloring of `[5] × [7] × [53]` exists. -/
theorem not_exists_boxFree_5_7_53 : ¬ HasBoxFree2Coloring 5 7 53 := by
  sorry

/-- Theorem 4 (Calibration): `[2] × [2] × [2]` admits a box-free 2-coloring. -/
theorem exists_boxFree_2_2_2 : HasBoxFree2Coloring 2 2 2 := by
  sorry

end AlmMillerBoxColorings
