module

/-!
# Core Definitions for `AlmMillerBoxColorings`

Verbatim copy of the definitions in `Challenge.lean`.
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

end AlmMillerBoxColorings
