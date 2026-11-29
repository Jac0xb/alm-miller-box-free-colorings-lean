module

/-!
# Box-Free 2-Colorings of 3D Grids (`arXiv:2611.19635`)

Formalizes two explicit box-free 2-colorings of three-dimensional grids improving upon the
constructions of Jeremy F. Alm and Alex Miller (*"Constructive and computational methods for
extremal and near-extremal box colorings"*, `arXiv:2611.19635`, November 2026), together
with their counting upper bound for `5 × 7 × c`:

1. `exists_boxFree_11_11_11`: existence of a box-free 2-coloring of `[11] × [11] × [11]`
   (improving upon Alm–Miller's `10 × 10 × 10` box-free cube and their 8-box coloring of `11^3`).
2. `exists_boxFree_5_7_51`: existence of a box-free 2-coloring of `[5] × [7] × [51]`
   (improving upon Alm–Miller's `5 × 7 × 50` construction).
3. `not_exists_boxFree_5_7_of_ge` and `not_exists_boxFree_5_7_53`: counting upper bound
   proving no box-free 2-coloring of `[5] × [7] × [c]` exists for any `c ≥ 53`.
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

/-- Theorem 1: There exists a box-free 2-coloring of the `11 × 11 × 11` cube. -/
theorem exists_boxFree_11_11_11 : HasBoxFree2Coloring 11 11 11 := by
  sorry

/-- Theorem 2: There exists a box-free 2-coloring of the `5 × 7 × 51` grid. -/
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

end AlmMillerBoxColorings
