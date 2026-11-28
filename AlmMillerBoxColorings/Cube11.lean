module

public import AlmMillerBoxColorings.Defs

/-!
# World Record 1: Box-Free 2-Coloring of `[11] × [11] × [11]`

Constructs an explicit box-free 2-coloring of `[11] × [11] × [11]` from a single `121`-bit
diagonally-circulant generator matrix `M₁₁`, proving `exists_boxFree_11_11_11`.
Kernel verification uses O(1)-depth nested `match` orbit-owner tables (`3,025` checks split
into `5` micro-lemmas of `605` checks each, zero `native_decide`, zero `set_option`).
-/

@[expose] public section

namespace AlmMillerBoxColorings

/-- The `11` rows of the `121`-bit generator matrix `M₁₁` as `11`-bit masks. -/
private def m11RowMask (u : Nat) : Nat :=
  match u with
  | 0 => 1622
  | 1 => 287
  | 2 => 1221
  | 3 => 1354
  | 4 => 483
  | 5 => 1937
  | 6 => 1222
  | 7 => 802
  | 8 => 700
  | 9 => 633
  | 10 => 1956
  | _ => 0

/-- Entry `(u, v)` of the `121`-bit generator matrix `M₁₁`. -/
private def m11 (u v : Fin 11) : Bool :=
  (m11RowMask u.val).testBit v.val

/-- The `11 × 11 × 11` diagonally-circulant 2-coloring
`f₁₁(x, y, z) = M₁₁[(x - z) mod 11, (y - z) mod 11]`. -/
private def coloring11 (x y z : Fin 11) : Bool :=
  m11 ⟨(x.val + 11 - z.val) % 11, Nat.mod_lt _ (by decide)⟩
      ⟨(y.val + 11 - z.val) % 11, Nat.mod_lt _ (by decide)⟩

private def owner11_0 (dy : Fin 5) (off : Fin 11) (c : Bool) : Nat :=
  match dy.val with
  | 0 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 7 | 7 => 4 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 8 | 14 => 0 | 15 => 8 | 16 => 6 | 17 => 0 | 18 => 4 | 19 => 0 | 20 => 0 | 21 => 10 | _ => 0
  | 1 => match (off.val * 2 + if c then 1 else 0) with | 0 => 8 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 8 | 5 => 0 | 6 => 0 | 7 => 3 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 8 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 5 | 19 => 0 | 20 => 3 | 21 => 1 | _ => 0
  | 2 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 10 | 2 => 10 | 3 => 0 | 4 => 0 | 5 => 5 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 4 | 10 => 6 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | _ => 0
  | 3 => match (off.val * 2 + if c then 1 else 0) with | 0 => 8 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 2 | 7 => 4 | 8 => 1 | 9 => 2 | 10 => 6 | 11 => 3 | 12 => 3 | 13 => 0 | 14 => 0 | 15 => 9 | 16 => 0 | 17 => 8 | 18 => 0 | 19 => 7 | 20 => 7 | 21 => 10 | _ => 0
  | 4 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 8 | 4 => 2 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 8 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 3 | 20 => 7 | 21 => 0 | _ => 0
  | _ => 0

private def owner11_1 (dy : Fin 5) (off : Fin 11) (c : Bool) : Nat :=
  match dy.val with
  | 0 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 4 | 6 => 8 | 7 => 5 | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 5 | 17 => 0 | 18 => 9 | 19 => 0 | 20 => 4 | 21 => 0 | _ => 0
  | 1 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 0 | 10 => 0 | 11 => 3 | 12 => 1 | 13 => 9 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 8 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 8 | _ => 0
  | 2 => match (off.val * 2 + if c then 1 else 0) with | 0 => 7 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 6 | 5 => 0 | 6 => 7 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 8 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 9 | 18 => 5 | 19 => 0 | 20 => 3 | 21 => 0 | _ => 0
  | 3 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 8 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 0 | 10 => 0 | 11 => 2 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 1 | 16 => 5 | 17 => 8 | 18 => 0 | 19 => 7 | 20 => 0 | 21 => 0 | _ => 0
  | 4 => match (off.val * 2 + if c then 1 else 0) with | 0 => 4 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 1 | 6 => 0 | 7 => 4 | 8 => 8 | 9 => 2 | 10 => 4 | 11 => 8 | 12 => 7 | 13 => 9 | 14 => 2 | 15 => 6 | 16 => 0 | 17 => 4 | 18 => 8 | 19 => 10 | 20 => 0 | 21 => 0 | _ => 0
  | _ => 0

private def owner11_2 (dy : Fin 5) (off : Fin 11) (c : Bool) : Nat :=
  match dy.val with
  | 0 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 7 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 10 | 9 => 0 | 10 => 0 | 11 => 9 | 12 => 0 | 13 => 0 | 14 => 7 | 15 => 0 | 16 => 1 | 17 => 2 | 18 => 4 | 19 => 0 | 20 => 4 | 21 => 1 | _ => 0
  | 1 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 10 | 5 => 5 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 8 | 12 => 3 | 13 => 0 | 14 => 0 | 15 => 3 | 16 => 7 | 17 => 0 | 18 => 4 | 19 => 0 | 20 => 2 | 21 => 0 | _ => 0
  | 2 => match (off.val * 2 + if c then 1 else 0) with | 0 => 8 | 1 => 10 | 2 => 0 | 3 => 4 | 4 => 10 | 5 => 9 | 6 => 0 | 7 => 0 | 8 => 7 | 9 => 0 | 10 => 0 | 11 => 2 | 12 => 4 | 13 => 0 | 14 => 7 | 15 => 1 | 16 => 0 | 17 => 10 | 18 => 9 | 19 => 7 | 20 => 0 | 21 => 5 | _ => 0
  | 3 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 8 | 4 => 3 | 5 => 9 | 6 => 0 | 7 => 3 | 8 => 7 | 9 => 4 | 10 => 0 | 11 => 2 | 12 => 4 | 13 => 0 | 14 => 0 | 15 => 1 | 16 => 3 | 17 => 4 | 18 => 0 | 19 => 7 | 20 => 2 | 21 => 0 | _ => 0
  | 4 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 10 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 4 | 13 => 0 | 14 => 5 | 15 => 8 | 16 => 3 | 17 => 0 | 18 => 0 | 19 => 3 | 20 => 7 | 21 => 5 | _ => 0
  | _ => 0

private def owner11_3 (dy : Fin 5) (off : Fin 11) (c : Bool) : Nat :=
  match dy.val with
  | 0 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 2 | 10 => 0 | 11 => 8 | 12 => 2 | 13 => 8 | 14 => 5 | 15 => 0 | 16 => 6 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | _ => 0
  | 1 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 5 | 10 => 0 | 11 => 8 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0 | 16 => 3 | 17 => 0 | 18 => 0 | 19 => 10 | 20 => 3 | 21 => 0 | _ => 0
  | 2 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 6 | 4 => 0 | 5 => 7 | 6 => 2 | 7 => 0 | 8 => 7 | 9 => 6 | 10 => 6 | 11 => 2 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 1 | 16 => 0 | 17 => 2 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | _ => 0
  | 3 => match (off.val * 2 + if c then 1 else 0) with | 0 => 7 | 1 => 2 | 2 => 10 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 2 | 7 => 1 | 8 => 3 | 9 => 2 | 10 => 6 | 11 => 3 | 12 => 0 | 13 => 5 | 14 => 7 | 15 => 0 | 16 => 3 | 17 => 0 | 18 => 8 | 19 => 0 | 20 => 9 | 21 => 1 | _ => 0
  | 4 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 2 | 15 => 6 | 16 => 0 | 17 => 9 | 18 => 0 | 19 => 0 | 20 => 3 | 21 => 5 | _ => 0
  | _ => 0

private def owner11_4 (dy : Fin 5) (off : Fin 11) (c : Bool) : Nat :=
  match dy.val with
  | 0 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 0 | 5 => 5 | 6 => 0 | 7 => 5 | 8 => 10 | 9 => 5 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 6 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 10 | 18 => 0 | 19 => 0 | 20 => 7 | 21 => 0 | _ => 0
  | 1 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 5 | 6 => 0 | 7 => 5 | 8 => 0 | 9 => 6 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 10 | 14 => 5 | 15 => 0 | 16 => 6 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | _ => 0
  | 2 => match (off.val * 2 + if c then 1 else 0) with | 0 => 7 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 6 | 5 => 5 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 6 | 10 => 6 | 11 => 9 | 12 => 4 | 13 => 10 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 5 | 19 => 0 | 20 => 6 | 21 => 0 | _ => 0
  | 3 => match (off.val * 2 + if c then 1 else 0) with | 0 => 8 | 1 => 6 | 2 => 0 | 3 => 7 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 6 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 7 | 21 => 0 | _ => 0
  | 4 => match (off.val * 2 + if c then 1 else 0) with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 4 | 6 => 0 | 7 => 0 | 8 => 9 | 9 => 0 | 10 => 6 | 11 => 8 | 12 => 0 | 13 => 6 | 14 => 5 | 15 => 4 | 16 => 6 | 17 => 0 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0 | _ => 0
  | _ => 0

private def owner11 (dx dy : Fin 5) (off : Fin 11) (c : Bool) : Nat :=
  match dx.val with
  | 0 => owner11_0 dy off c
  | 1 => owner11_1 dy off c
  | 2 => owner11_2 dy off c
  | 3 => owner11_3 dy off c
  | 4 => owner11_4 dy off c
  | _ => 0

private def checkSlice11 (dx : Fin 5) : Bool :=
  (List.finRange 5).all fun dy =>
  (List.finRange 11).all fun off =>
  (List.finRange 11).all fun u0 =>
    let u1 : Fin 11 := ⟨(u0.val + dx.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
    let v0 : Fin 11 := ⟨(u0.val + off.val) % 11, Nat.mod_lt _ (by decide)⟩
    let v1 : Fin 11 := ⟨(v0.val + dy.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
    let c := m11 u0 v0
    if (m11 u0 v1 == c) && (m11 u1 v0 == c) && (m11 u1 v1 == c) then
      u0.val == owner11 dx dy off c
    else
      true

private theorem checkSlice11_0 : checkSlice11 ⟨0, by decide⟩ = true := by decide
private theorem checkSlice11_1 : checkSlice11 ⟨1, by decide⟩ = true := by decide
private theorem checkSlice11_2 : checkSlice11 ⟨2, by decide⟩ = true := by decide
private theorem checkSlice11_3 : checkSlice11 ⟨3, by decide⟩ = true := by decide
private theorem checkSlice11_4 : checkSlice11 ⟨4, by decide⟩ = true := by decide

private theorem checkSlice11_all (dx : Fin 5) : checkSlice11 dx = true := by
  match dx with
  | ⟨0, _⟩ => exact checkSlice11_0
  | ⟨1, _⟩ => exact checkSlice11_1
  | ⟨2, _⟩ => exact checkSlice11_2
  | ⟨3, _⟩ => exact checkSlice11_3
  | ⟨4, _⟩ => exact checkSlice11_4
  | ⟨_ + 5, hd⟩ => omega

private theorem m11_orbit_unique (dx dy : Fin 5) (off u0 : Fin 11) (c : Bool)
    (h00 : m11 u0 ⟨(u0.val + off.val) % 11, Nat.mod_lt _ (by decide)⟩ = c)
    (h01 : m11 u0 ⟨(((u0.val + off.val) % 11) + dy.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ = c)
    (h10 : m11 ⟨(u0.val + dx.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
               ⟨(u0.val + off.val) % 11, Nat.mod_lt _ (by decide)⟩ = c)
    (h11 : m11 ⟨(u0.val + dx.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
               ⟨(((u0.val + off.val) % 11) + dy.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ = c) :
    u0.val = owner11 dx dy off c := by
  have h := checkSlice11_all dx
  unfold checkSlice11 at h
  simp only [List.all_eq_true] at h
  have h1 := h dy (List.mem_finRange dy) off (List.mem_finRange off) u0 (List.mem_finRange u0)
  rw [h00, h01, h10, h11] at h1
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at h1
  exact h1

/-- Normalize any pair `a < b` in `Fin 11` to `(u, d)` with `d : Fin 5` (`d+1 ∈ {1..5}`)
such that `{a, b} = {u, (u + d + 1) mod 11}`. -/
private theorem norm_pair_11 (a b : Fin 11) (hab : a < b) :
    ∃ (u : Fin 11) (d : Fin 5),
      let v : Fin 11 := ⟨(u.val + d.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have ha := a.isLt
  have hb := b.isLt
  have hlt : a.val < b.val := hab
  if hle : b.val - a.val ≤ 5 then
    refine ⟨a, ⟨b.val - a.val - 1, by omega⟩, Or.inl ⟨rfl, Fin.ext ?_⟩⟩
    dsimp only; omega
  else
    refine ⟨b, ⟨11 + a.val - b.val - 1, by omega⟩, Or.inr ⟨rfl, Fin.ext ?_⟩⟩
    dsimp only; omega

private theorem sub11_add_eq (a d z : Nat) (ha : a < 11) (hz : z < 11) :
    (((a + d) % 11) + 11 - z) % 11 = (((a + 11 - z) % 11) + d) % 11 := by
  omega

private theorem sub11_off_eq (x0 y0 z : Nat) (hx : x0 < 11) (hy : y0 < 11) (hz : z < 11) :
    (y0 + 11 - z) % 11 = (((x0 + 11 - z) % 11) + ((y0 + 11 - x0) % 11)) % 11 := by
  omega

/-- Theorem 1 (World Record 1): `coloring11` is a box-free 2-coloring of `[11] × [11] × [11]`. -/
theorem exists_boxFree_11_11_11 : HasBoxFree2Coloring 11 11 11 := by
  refine ⟨coloring11, ?_⟩
  intro x₁ x₂ hx y₁ y₂ hy z₁ z₂ hz hbox
  have ⟨x0, dx, hxnorm⟩ := norm_pair_11 x₁ x₂ hx
  have ⟨y0, dy, hynorm⟩ := norm_pair_11 y₁ y₂ hy
  let x0' : Fin 11 := ⟨(x0.val + dx.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
  let y0' : Fin 11 := ⟨(y0.val + dy.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
  let c := coloring11 x₁ y₁ z₁
  have hcorner : ∀ x y z, (x = x₁ ∨ x = x₂) → (y = y₁ ∨ y = y₂) → (z = z₁ ∨ z = z₂) →
      coloring11 x y z = c := by
    intro x y z hxm hym hzm
    cases hxm with
    | inl hx1 =>
      subst hx1
      cases hym with
      | inl hy1 =>
        subst hy1
        cases hzm with
        | inl hz1 => subst hz1; rfl
        | inr hz2 => subst hz2; exact hbox.2.2.2.1.symm
      | inr hy2 =>
        subst hy2
        cases hzm with
        | inl hz1 => subst hz1; exact hbox.1.symm
        | inr hz2 => subst hz2; exact hbox.2.2.2.2.1.symm
    | inr hx2 =>
      subst hx2
      cases hym with
      | inl hy1 =>
        subst hy1
        cases hzm with
        | inl hz1 => subst hz1; exact hbox.2.1.symm
        | inr hz2 => subst hz2; exact hbox.2.2.2.2.2.1.symm
      | inr hy2 =>
        subst hy2
        cases hzm with
        | inl hz1 => subst hz1; exact hbox.2.2.1.symm
        | inr hz2 => subst hz2; exact hbox.2.2.2.2.2.2.symm
  have hx0_mem : x0 = x₁ ∨ x0 = x₂ :=
    match hxnorm with
    | Or.inl ⟨h1, _⟩ => Or.inl h1
    | Or.inr ⟨h1, _⟩ => Or.inr h1
  have hx0'_mem : x0' = x₁ ∨ x0' = x₂ :=
    match hxnorm with
    | Or.inl ⟨_, h2⟩ => Or.inr h2
    | Or.inr ⟨_, h2⟩ => Or.inl h2
  have hy0_mem : y0 = y₁ ∨ y0 = y₂ :=
    match hynorm with
    | Or.inl ⟨h1, _⟩ => Or.inl h1
    | Or.inr ⟨h1, _⟩ => Or.inr h1
  have hy0'_mem : y0' = y₁ ∨ y0' = y₂ :=
    match hynorm with
    | Or.inl ⟨_, h2⟩ => Or.inr h2
    | Or.inr ⟨_, h2⟩ => Or.inl h2
  let off : Fin 11 := ⟨(y0.val + 11 - x0.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hslice : ∀ z : Fin 11, (z = z₁ ∨ z = z₂) →
      (x0.val + 11 - z.val) % 11 = owner11 dx dy off c := by
    intro z hzm
    let u0 : Fin 11 := ⟨(x0.val + 11 - z.val) % 11, Nat.mod_lt _ (by decide)⟩
    have hu1 : (⟨(x0'.val + 11 - z.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) =
        ⟨(u0.val + dx.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      exact sub11_add_eq x0.val (dx.val + 1) z.val x0.isLt z.isLt
    have hv0 : (⟨(y0.val + 11 - z.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) =
        ⟨(u0.val + off.val) % 11, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      exact sub11_off_eq x0.val y0.val z.val x0.isLt y0.isLt z.isLt
    have hv1 : (⟨(y0'.val + 11 - z.val) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) =
        ⟨(((u0.val + off.val) % 11) + dy.val + 1) % 11, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      have h1 := sub11_add_eq y0.val (dy.val + 1) z.val y0.isLt z.isLt
      have h2 := sub11_off_eq x0.val y0.val z.val x0.isLt y0.isLt z.isLt
      change (((y0.val + dy.val + 1) % 11) + 11 - z.val) % 11 =
             ((((x0.val + 11 - z.val) % 11 + (y0.val + 11 - x0.val) % 11) % 11) + dy.val + 1) % 11
      rw [Nat.add_assoc y0.val dy.val 1, Nat.add_assoc _ dy.val 1, h1, h2]
    have c00 : coloring11 x0 y0 z = c := hcorner x0 y0 z hx0_mem hy0_mem hzm
    have c01 : coloring11 x0 y0' z = c := hcorner x0 y0' z hx0_mem hy0'_mem hzm
    have c10 : coloring11 x0' y0 z = c := hcorner x0' y0 z hx0'_mem hy0_mem hzm
    have c11 : coloring11 x0' y0' z = c := hcorner x0' y0' z hx0'_mem hy0'_mem hzm
    unfold coloring11 at c00 c01 c10 c11
    rw [hv0] at c00 c10
    rw [hv1] at c01 c11
    rw [hu1] at c10 c11
    exact m11_orbit_unique dx dy off u0 c c00 c01 c10 c11
  have heq1 := hslice z₁ (Or.inl rfl)
  have heq2 := hslice z₂ (Or.inr rfl)
  have hsame : (x0.val + 11 - z₁.val) % 11 = (x0.val + 11 - z₂.val) % 11 := heq1.trans heq2.symm
  have hx0lt := x0.isLt
  have hz1lt := z₁.isLt
  have hz2lt := z₂.isLt
  have hzlt : z₁.val < z₂.val := hz
  omega

end AlmMillerBoxColorings
