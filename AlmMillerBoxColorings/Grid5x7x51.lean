module

public import AlmMillerBoxColorings.Defs

/-!
# World Record 2: Box-Free 2-Coloring of `[5] × [7] × [51]`

Constructs an explicit box-free 2-coloring of `[5] × [7] × [51]` from `17` base `5 × 7`
matrices (`595` bits) under the free order-`3` symmetry
`σ = ((0 1 2)(3)(4), (0 1 2)(3 4 5)(6))`, proving `exists_boxFree_5_7_51`.
Kernel verification uses O(1)-depth nested `match` orbit-owner tables (`17` micro-lemmas,
zero `native_decide`, zero `set_option`).
-/

@[expose] public section

namespace AlmMillerBoxColorings

/-- The `17 × 5` rows of the `17` base `5 × 7` binary matrices (`595` bits total),
each stored as a `7`-bit mask. -/
private def base17Mask (k x : Nat) : Nat :=
  match k with
  | 0 => match x with | 0 => 108 | 1 => 69 | 2 => 27 | 3 => 114 | 4 => 35 | _ => 0
  | 1 => match x with | 0 => 38 | 1 => 69 | 2 => 57 | 3 => 30 | 4 => 82 | _ => 0
  | 2 => match x with | 0 => 7 | 1 => 52 | 2 => 76 | 3 => 89 | 4 => 99 | _ => 0
  | 3 => match x with | 0 => 11 | 1 => 120 | 2 => 102 | 3 => 49 | 4 => 22 | _ => 0
  | 4 => match x with | 0 => 105 | 1 => 58 | 2 => 82 | 3 => 15 | 4 => 53 | _ => 0
  | 5 => match x with | 0 => 46 | 1 => 112 | 2 => 35 | 3 => 29 | 4 => 90 | _ => 0
  | 6 => match x with | 0 => 51 | 1 => 104 | 2 => 69 | 3 => 30 | 4 => 52 | _ => 0
  | 7 => match x with | 0 => 116 | 1 => 28 | 2 => 74 | 3 => 7 | 4 => 105 | _ => 0
  | 8 => match x with | 0 => 45 | 1 => 71 | 2 => 22 | 3 => 106 | 4 => 88 | _ => 0
  | 9 => match x with | 0 => 28 | 1 => 71 | 2 => 49 | 3 => 73 | 4 => 114 | _ => 0
  | 10 => match x with | 0 => 42 | 1 => 29 | 2 => 105 | 3 => 70 | 4 => 19 | _ => 0
  | 11 => match x with | 0 => 101 | 1 => 49 | 2 => 106 | 3 => 15 | 4 => 82 | _ => 0
  | 12 => match x with | 0 => 27 | 1 => 86 | 2 => 56 | 3 => 14 | 4 => 101 | _ => 0
  | 13 => match x with | 0 => 99 | 1 => 112 | 2 => 27 | 3 => 21 | 4 => 46 | _ => 0
  | 14 => match x with | 0 => 75 | 1 => 102 | 2 => 50 | 3 => 84 | 4 => 45 | _ => 0
  | 15 => match x with | 0 => 49 | 1 => 90 | 2 => 99 | 3 => 100 | 4 => 13 | _ => 0
  | 16 => match x with | 0 => 53 | 1 => 42 | 2 => 19 | 3 => 88 | 4 => 102 | _ => 0
  | _ => 0

private def base17 (k : Fin 17) (x : Fin 5) (y : Fin 7) : Bool :=
  (base17Mask k.val x.val).testBit y.val

/-- Inverse action `σ_row^(-d)` of `(0 1 2)(3)(4)` on `Fin 5`. -/
private def rotRowInv (x : Fin 5) (d : Fin 3) : Fin 5 :=
  if h : x.val < 3 then
    ⟨(x.val + 3 - d.val) % 3, by omega⟩
  else
    x

/-- Inverse action `σ_col^(-d)` of `(0 1 2)(3 4 5)(6)` on `Fin 7`. -/
private def rotColInv (y : Fin 7) (d : Fin 3) : Fin 7 :=
  if h1 : y.val < 3 then
    ⟨(y.val + 3 - d.val) % 3, by omega⟩
  else if h2 : y.val < 6 then
    ⟨3 + (y.val - 3 + 3 - d.val) % 3, by omega⟩
  else
    y

/-- The `5 × 7 × 51` `ℤ/3ℤ`-symmetric 2-coloring:
for `z = 3 * k + d` (`k = z / 3 : Fin 17`, `d = z % 3 : Fin 3`),
`coloring51 x y z = B_k[σ_row^(-d)(x), σ_col^(-d)(y)]`. -/
private def coloring51 (x : Fin 5) (y : Fin 7) (z : Fin 51) : Bool :=
  base17 ⟨z.val / 3, by omega⟩
         (rotRowInv x ⟨z.val % 3, by omega⟩)
         (rotColInv y ⟨z.val % 3, by omega⟩)

private def colOrbit (y₁ y₂ : Fin 7) : Nat :=
  match y₁.val with
  | 0 => match y₂.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 2 | _ => 0
  | 1 => match y₂.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 2 | _ => 0
  | 2 => match y₂.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 5 | 4 => 6 | 5 => 4 | 6 => 2 | _ => 0
  | 3 => match y₂.val with | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 3 | _ => 0
  | 4 => match y₂.val with | 0 => 5 | 1 => 4 | 2 => 6 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 3 | _ => 0
  | 5 => match y₂.val with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 1 | 4 => 1 | 5 => 0 | 6 => 3 | _ => 0
  | 6 => match y₂.val with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 0 | _ => 0
  | _ => 0

private def colStepVal (y₁ y₂ : Fin 7) : Nat :=
  match y₁.val with
  | 0 => match y₂.val with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0
  | 1 => match y₂.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0
  | 2 => match y₂.val with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 2 | _ => 0
  | 3 => match y₂.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 2 | 6 => 0 | _ => 0
  | 4 => match y₂.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 1 | _ => 0
  | 5 => match y₂.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 2 | _ => 0
  | 6 => match y₂.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 0 | _ => 0
  | _ => 0

private def colStep (y₁ y₂ : Fin 7) : Fin 3 :=
  ⟨colStepVal y₁ y₂ % 3, Nat.mod_lt _ (by decide)⟩

private def rowPairIdx (x₁ x₂ : Fin 5) : Nat :=
  match x₁.val with
  | 0 => match x₂.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 0
  | 1 => match x₂.val with | 0 => 0 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 6 | _ => 0
  | 2 => match x₂.val with | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 7 | 4 => 8 | _ => 0
  | 3 => match x₂.val with | 0 => 2 | 1 => 5 | 2 => 7 | 3 => 0 | 4 => 9 | _ => 0
  | 4 => match x₂.val with | 0 => 3 | 1 => 6 | 2 => 8 | 3 => 9 | 4 => 0 | _ => 0
  | _ => 0

private def ownerK (rx oy : Nat) (c : Bool) : Nat :=
  match rx with
  | 0 => match (oy * 2 + if c then 1 else 0) with | 0 => 7 | 1 => 8 | 2 => 1 | 3 => 10 | 4 => 12 | 5 => 15 | 6 => 2 | 7 => 11 | 8 => 6 | 9 => 4 | 10 => 15 | 11 => 14 | 12 => 10 | 13 => 11 | _ => 0
  | 1 => match (oy * 2 + if c then 1 else 0) with | 0 => 4 | 1 => 13 | 2 => 8 | 3 => 12 | 4 => 16 | 5 => 14 | 6 => 16 | 7 => 3 | 8 => 0 | 9 => 12 | 10 => 5 | 11 => 16 | 12 => 11 | 13 => 15 | _ => 0
  | 2 => match (oy * 2 + if c then 1 else 0) with | 0 => 3 | 1 => 12 | 2 => 9 | 3 => 3 | 4 => 1 | 5 => 8 | 6 => 13 | 7 => 15 | 8 => 16 | 9 => 4 | 10 => 10 | 11 => 0 | 12 => 13 | 13 => 4 | _ => 0
  | 3 => match (oy * 2 + if c then 1 else 0) with | 0 => 11 | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 0 | 5 => 9 | 6 => 6 | 7 => 5 | 8 => 1 | 9 => 14 | 10 => 9 | 11 => 16 | 12 => 7 | 13 => 4 | _ => 0
  | 4 => match (oy * 2 + if c then 1 else 0) with | 0 => 2 | 1 => 8 | 2 => 2 | 3 => 4 | 4 => 9 | 5 => 0 | 6 => 5 | 7 => 13 | 8 => 14 | 9 => 10 | 10 => 13 | 11 => 5 | 12 => 7 | 13 => 7 | _ => 0
  | 5 => match (oy * 2 + if c then 1 else 0) with | 0 => 9 | 1 => 11 | 2 => 7 | 3 => 8 | 4 => 3 | 5 => 9 | 6 => 12 | 7 => 0 | 8 => 14 | 9 => 0 | 10 => 2 | 11 => 5 | 12 => 12 | 13 => 11 | _ => 0
  | 6 => match (oy * 2 + if c then 1 else 0) with | 0 => 6 | 1 => 3 | 2 => 0 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 3 | 7 => 7 | 8 => 0 | 9 => 16 | 10 => 16 | 11 => 10 | 12 => 6 | 13 => 13 | _ => 0
  | 7 => match (oy * 2 + if c then 1 else 0) with | 0 => 16 | 1 => 1 | 2 => 15 | 3 => 1 | 4 => 12 | 5 => 14 | 6 => 7 | 7 => 2 | 8 => 14 | 9 => 6 | 10 => 9 | 11 => 13 | 12 => 15 | 13 => 12 | _ => 0
  | 8 => match (oy * 2 + if c then 1 else 0) with | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 15 | 5 => 12 | 6 => 10 | 7 => 7 | 8 => 3 | 9 => 14 | 10 => 11 | 11 => 13 | 12 => 8 | 13 => 5 | _ => 0
  | 9 => match (oy * 2 + if c then 1 else 0) with | 0 => 8 | 1 => 4 | 2 => 10 | 3 => 5 | 4 => 6 | 5 => 2 | 6 => 3 | 7 => 8 | 8 => 15 | 9 => 1 | 10 => 0 | 11 => 0 | 12 => 1 | 13 => 6 | _ => 0
  | _ => 0

private def ownerS (rx oy : Nat) (c : Bool) : Nat :=
  match rx with
  | 0 => match (oy * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 0 | 7 => 2 | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 1 | 12 => 2 | 13 => 0 | _ => 0
  | 1 => match (oy * 2 + if c then 1 else 0) with | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 1 | 6 => 0 | 7 => 2 | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 0 | 12 => 1 | 13 => 0 | _ => 0
  | 2 => match (oy * 2 + if c then 1 else 0) with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 1 | 13 => 1 | _ => 0
  | 3 => match (oy * 2 + if c then 1 else 0) with | 0 => 2 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 0 | 10 => 2 | 11 => 1 | 12 => 2 | 13 => 0 | _ => 0
  | 4 => match (oy * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 1 | 7 => 2 | 8 => 0 | 9 => 0 | 10 => 2 | 11 => 1 | 12 => 0 | 13 => 2 | _ => 0
  | 5 => match (oy * 2 + if c then 1 else 0) with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 0 | 6 => 2 | 7 => 2 | 8 => 0 | 9 => 1 | 10 => 1 | 11 => 2 | 12 => 0 | 13 => 1 | _ => 0
  | 6 => match (oy * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 0 | 12 => 1 | 13 => 1 | _ => 0
  | 7 => match (oy * 2 + if c then 1 else 0) with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 2 | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 1 | 10 => 1 | 11 => 0 | 12 => 1 | 13 => 1 | _ => 0
  | 8 => match (oy * 2 + if c then 1 else 0) with | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 2 | 10 => 2 | 11 => 1 | 12 => 0 | 13 => 1 | _ => 0
  | 9 => match (oy * 2 + if c then 1 else 0) with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 1 | 10 => 2 | 11 => 1 | 12 => 0 | 13 => 2 | _ => 0
  | _ => 0

/-- Canonical `ℤ/3ℤ` orbit coordinates `(rx, oy)` for a rectangle `(x₁, x₂, y₁, y₂)`. -/
private def rectRx (x₁ x₂ : Fin 5) (y₁ y₂ : Fin 7) : Nat :=
  let st := colStep y₁ y₂
  rowPairIdx (rotRowInv x₁ st) (rotRowInv x₂ st)

private def checkColEquiv : Bool :=
  (List.finRange 7).all fun y₁ =>
  (List.finRange 7).all fun y₂ =>
  (List.finRange 3).all fun d =>
    if y₁.val == y₂.val then true
    else
      let y₁' := rotColInv y₁ d
      let y₂' := rotColInv y₂ d
      (colOrbit y₁' y₂' == colOrbit y₁ y₂) &&
      ((colStep y₁' y₂').val == ((colStep y₁ y₂).val + 3 - d.val) % 3)

private theorem checkColEquiv_true : checkColEquiv = true := by decide

private def checkRowComp : Bool :=
  (List.finRange 5).all fun x =>
  (List.finRange 3).all fun d₁ =>
  (List.finRange 3).all fun d₂ =>
    rotRowInv (rotRowInv x d₁) d₂ == rotRowInv x ⟨(d₁.val + d₂.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem checkRowComp_true : checkRowComp = true := by decide

private def checkColComp : Bool :=
  (List.finRange 7).all fun y =>
  (List.finRange 3).all fun d₁ =>
  (List.finRange 3).all fun d₂ =>
    rotColInv (rotColInv y d₁) d₂ == rotColInv y ⟨(d₁.val + d₂.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem checkColComp_true : checkColComp = true := by decide

private theorem colOrbit_rotColInv (y₁ y₂ : Fin 7) (hne : y₁ ≠ y₂) (d : Fin 3) :
    colOrbit (rotColInv y₁ d) (rotColInv y₂ d) = colOrbit y₁ y₂ ∧
    (colStep (rotColInv y₁ d) (rotColInv y₂ d)).val = ((colStep y₁ y₂).val + 3 - d.val) % 3 := by
  have h := checkColEquiv_true
  unfold checkColEquiv at h
  simp only [List.all_eq_true] at h
  have h1 := h y₁ (List.mem_finRange y₁) y₂ (List.mem_finRange y₂) d (List.mem_finRange d)
  have hneval : (y₁.val == y₂.val) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun hv => hne (Fin.ext hv)
  simp only [hneval, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

private theorem rotRowInv_comp (x : Fin 5) (d₁ d₂ : Fin 3) :
    rotRowInv (rotRowInv x d₁) d₂ =
      rotRowInv x ⟨(d₁.val + d₂.val) % 3, Nat.mod_lt _ (by decide)⟩ := by
  have h := checkRowComp_true
  unfold checkRowComp at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h x (List.mem_finRange x) d₁ (List.mem_finRange d₁) d₂ (List.mem_finRange d₂)

private theorem rotColInv_comp (y : Fin 7) (d₁ d₂ : Fin 3) :
    rotColInv (rotColInv y d₁) d₂ =
      rotColInv y ⟨(d₁.val + d₂.val) % 3, Nat.mod_lt _ (by decide)⟩ := by
  have h := checkColComp_true
  unfold checkColComp at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h y (List.mem_finRange y) d₁ (List.mem_finRange d₁) d₂ (List.mem_finRange d₂)

private theorem rectRx_rotInv (x₁ x₂ : Fin 5) (y₁ y₂ : Fin 7) (hy : y₁ ≠ y₂) (d : Fin 3) :
    rectRx (rotRowInv x₁ d) (rotRowInv x₂ d) (rotColInv y₁ d) (rotColInv y₂ d) =
      rectRx x₁ x₂ y₁ y₂ := by
  have hst := (colOrbit_rotColInv y₁ y₂ hy d).2
  unfold rectRx
  dsimp only
  have hsum :
      (⟨(d.val + (colStep (rotColInv y₁ d) (rotColInv y₂ d)).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        colStep y₁ y₂ := by
    apply Fin.ext
    dsimp only
    rw [hst]
    have hd := d.isLt
    have hs := (colStep y₁ y₂).isLt
    omega
  rw [rotRowInv_comp x₁ d _, rotRowInv_comp x₂ d _, hsum]

private def checkBase51 (k : Fin 17) : Bool :=
  (List.finRange 5).all fun x₁ =>
  (List.finRange 5).all fun x₂ =>
    if x₁.val == x₂.val then true
    else
      (List.finRange 7).all fun y₁ =>
      (List.finRange 7).all fun y₂ =>
        if y₁.val == y₂.val then true
        else
          let c := base17 k x₁ y₁
          if (base17 k x₁ y₂ == c) && (base17 k x₂ y₁ == c) && (base17 k x₂ y₂ == c) then
            let rx := rectRx x₁ x₂ y₁ y₂
            let oy := colOrbit y₁ y₂
            (k.val == ownerK rx oy c) && ((colStep y₁ y₂).val == ownerS rx oy c)
          else
            true

private theorem checkBase51_0  : checkBase51 ⟨0,  by decide⟩ = true := by decide
private theorem checkBase51_1  : checkBase51 ⟨1,  by decide⟩ = true := by decide
private theorem checkBase51_2  : checkBase51 ⟨2,  by decide⟩ = true := by decide
private theorem checkBase51_3  : checkBase51 ⟨3,  by decide⟩ = true := by decide
private theorem checkBase51_4  : checkBase51 ⟨4,  by decide⟩ = true := by decide
private theorem checkBase51_5  : checkBase51 ⟨5,  by decide⟩ = true := by decide
private theorem checkBase51_6  : checkBase51 ⟨6,  by decide⟩ = true := by decide
private theorem checkBase51_7  : checkBase51 ⟨7,  by decide⟩ = true := by decide
private theorem checkBase51_8  : checkBase51 ⟨8,  by decide⟩ = true := by decide
private theorem checkBase51_9  : checkBase51 ⟨9,  by decide⟩ = true := by decide
private theorem checkBase51_10 : checkBase51 ⟨10, by decide⟩ = true := by decide
private theorem checkBase51_11 : checkBase51 ⟨11, by decide⟩ = true := by decide
private theorem checkBase51_12 : checkBase51 ⟨12, by decide⟩ = true := by decide
private theorem checkBase51_13 : checkBase51 ⟨13, by decide⟩ = true := by decide
private theorem checkBase51_14 : checkBase51 ⟨14, by decide⟩ = true := by decide
private theorem checkBase51_15 : checkBase51 ⟨15, by decide⟩ = true := by decide
private theorem checkBase51_16 : checkBase51 ⟨16, by decide⟩ = true := by decide

private theorem checkBase51_all (k : Fin 17) : checkBase51 k = true := by
  match k with
  | ⟨0, _⟩  => exact checkBase51_0
  | ⟨1, _⟩  => exact checkBase51_1
  | ⟨2, _⟩  => exact checkBase51_2
  | ⟨3, _⟩  => exact checkBase51_3
  | ⟨4, _⟩  => exact checkBase51_4
  | ⟨5, _⟩  => exact checkBase51_5
  | ⟨6, _⟩  => exact checkBase51_6
  | ⟨7, _⟩  => exact checkBase51_7
  | ⟨8, _⟩  => exact checkBase51_8
  | ⟨9, _⟩  => exact checkBase51_9
  | ⟨10, _⟩ => exact checkBase51_10
  | ⟨11, _⟩ => exact checkBase51_11
  | ⟨12, _⟩ => exact checkBase51_12
  | ⟨13, _⟩ => exact checkBase51_13
  | ⟨14, _⟩ => exact checkBase51_14
  | ⟨15, _⟩ => exact checkBase51_15
  | ⟨16, _⟩ => exact checkBase51_16
  | ⟨_ + 17, hk⟩ => omega

private theorem base17_orbit_unique (k : Fin 17) (x₁ x₂ : Fin 5) (hx : x₁ ≠ x₂)
    (y₁ y₂ : Fin 7) (hy : y₁ ≠ y₂) (c : Bool)
    (h00 : base17 k x₁ y₁ = c) (h01 : base17 k x₁ y₂ = c)
    (h10 : base17 k x₂ y₁ = c) (h11 : base17 k x₂ y₂ = c) :
    k.val = ownerK (rectRx x₁ x₂ y₁ y₂) (colOrbit y₁ y₂) c ∧
    (colStep y₁ y₂).val = ownerS (rectRx x₁ x₂ y₁ y₂) (colOrbit y₁ y₂) c := by
  have h := checkBase51_all k
  unfold checkBase51 at h
  simp only [List.all_eq_true] at h
  have h1 := h x₁ (List.mem_finRange x₁) x₂ (List.mem_finRange x₂)
  have hneX : (x₁.val == x₂.val) = false := by
    rw [beq_eq_false_iff_ne]; exact fun hv => hx (Fin.ext hv)
  simp only [hneX, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 y₁ (List.mem_finRange y₁) y₂ (List.mem_finRange y₂)
  have hneY : (y₁.val == y₂.val) = false := by
    rw [beq_eq_false_iff_ne]; exact fun hv => hy (Fin.ext hv)
  simp only [hneY, Bool.false_eq_true, ↓reduceIte] at h2
  rw [h00, h01, h10, h11] at h2
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

private theorem rotRowInv_zero (x : Fin 5) : rotRowInv x ⟨0, by decide⟩ = x := by
  unfold rotRowInv
  split
  · apply Fin.ext; dsimp only; omega
  · rfl

private theorem rotColInv_zero (y : Fin 7) : rotColInv y ⟨0, by decide⟩ = y := by
  unfold rotColInv
  split
  · apply Fin.ext; dsimp only; omega
  · split
    · apply Fin.ext; dsimp only; omega
    · rfl

private theorem rotRowInv_ne {x₁ x₂ : Fin 5} (h : x₁ ≠ x₂) (d : Fin 3) :
    rotRowInv x₁ d ≠ rotRowInv x₂ d := by
  intro heq
  apply h
  have h1 := congrArg (fun x => rotRowInv x ⟨(3 - d.val) % 3, Nat.mod_lt _ (by decide)⟩) heq
  rw [rotRowInv_comp, rotRowInv_comp] at h1
  have hzero : (⟨(d.val + (3 - d.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩ := by
    apply Fin.ext; dsimp only; have := d.isLt; omega
  rw [hzero, rotRowInv_zero, rotRowInv_zero] at h1
  exact h1

private theorem rotColInv_ne {y₁ y₂ : Fin 7} (h : y₁ ≠ y₂) (d : Fin 3) :
    rotColInv y₁ d ≠ rotColInv y₂ d := by
  intro heq
  apply h
  have h1 := congrArg (fun y => rotColInv y ⟨(3 - d.val) % 3, Nat.mod_lt _ (by decide)⟩) heq
  rw [rotColInv_comp, rotColInv_comp] at h1
  have hzero : (⟨(d.val + (3 - d.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩ := by
    apply Fin.ext; dsimp only; have := d.isLt; omega
  rw [hzero, rotColInv_zero, rotColInv_zero] at h1
  exact h1

/-- Theorem 2 (World Record 2): `coloring51` is a box-free 2-coloring of `[5] × [7] × [51]`. -/
theorem exists_boxFree_5_7_51 : HasBoxFree2Coloring 5 7 51 := by
  refine ⟨coloring51, ?_⟩
  intro x₁ x₂ hx y₁ y₂ hy z₁ z₂ hz hbox
  let c := coloring51 x₁ y₁ z₁
  have hxne : x₁ ≠ x₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hx
  have hyne : y₁ ≠ y₂ := fun heq => by subst heq; exact Nat.lt_irrefl _ hy
  have hslice : ∀ z : Fin 51,
      coloring51 x₁ y₁ z = c → coloring51 x₁ y₂ z = c →
      coloring51 x₂ y₁ z = c → coloring51 x₂ y₂ z = c →
      z.val / 3 = ownerK (rectRx x₁ x₂ y₁ y₂) (colOrbit y₁ y₂) c ∧
      ((colStep y₁ y₂).val + 3 - z.val % 3) % 3 = ownerS (rectRx x₁ x₂ y₁ y₂) (colOrbit y₁ y₂) c := by
    intro z h00 h01 h10 h11
    let k : Fin 17 := ⟨z.val / 3, by omega⟩
    let d : Fin 3 := ⟨z.val % 3, by omega⟩
    have hx' : rotRowInv x₁ d ≠ rotRowInv x₂ d := rotRowInv_ne hxne d
    have hy' : rotColInv y₁ d ≠ rotColInv y₂ d := rotColInv_ne hyne d
    have huniq := base17_orbit_unique k (rotRowInv x₁ d) (rotRowInv x₂ d) hx'
      (rotColInv y₁ d) (rotColInv y₂ d) hy' c h00 h01 h10 h11
    have hco := colOrbit_rotColInv y₁ y₂ hyne d
    rw [rectRx_rotInv x₁ x₂ y₁ y₂ hyne d, hco.1, hco.2] at huniq
    exact huniq
  have h1 := hslice z₁ rfl hbox.1.symm hbox.2.1.symm hbox.2.2.1.symm
  have h2 := hslice z₂ hbox.2.2.2.1.symm hbox.2.2.2.2.1.symm
                       hbox.2.2.2.2.2.1.symm hbox.2.2.2.2.2.2.symm
  have hk : z₁.val / 3 = z₂.val / 3 := h1.1.trans h2.1.symm
  have hd_eq : ((colStep y₁ y₂).val + 3 - z₁.val % 3) % 3 =
               ((colStep y₁ y₂).val + 3 - z₂.val % 3) % 3 := h1.2.trans h2.2.symm
  have hs := (colStep y₁ y₂).isLt
  have hzlt : z₁.val < z₂.val := hz
  omega

end AlmMillerBoxColorings
