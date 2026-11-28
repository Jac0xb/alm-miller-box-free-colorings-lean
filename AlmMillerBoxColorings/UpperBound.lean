module

public import AlmMillerBoxColorings.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith

/-!
# Counting Upper Bound for `[5] × [7] × [c]` (`c ≥ 53`)

Proves `not_exists_boxFree_5_7_of_ge` and `not_exists_boxFree_5_7_53` via elementary
double counting on ordered monochromatic rectangles (`4 * ρ(5, 7) ≥ 32` inside `4 * 420 = 1680`
ordered rectangle slots, so `32 * c ≤ 1680` forces `c ≤ 52`).
-/

@[expose] public section

open scoped BigOperators

namespace AlmMillerBoxColorings

private lemma sq_sub_add_two (t : ℕ) : 2 * t ≤ (t * t - t) + 2 := by
  cases t with
  | zero => omega
  | succ k =>
    have hmul : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
      omega
    rw [hmul]
    cases k with
    | zero => omega
    | succ m => nlinarith

private lemma col_five_bound (w : ℕ) (hw : w ≤ 5) :
    8 ≤ (w * w - w) + ((5 - w) * (5 - w) - (5 - w)) := by
  match w with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | _ + 6 => omega

private def ordPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  (Finset.univ : Finset (Fin m)).offDiag

private lemma card_ordPairs (m : ℕ) : (ordPairs m).card = m * m - m := by
  simp [ordPairs, Finset.offDiag_card]

private def monoOrderedRects {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c) :
    Finset ((Fin 5 × Fin 5) × (Fin 7 × Fin 7) × Bool) :=
  (ordPairs 5 ×ˢ (ordPairs 7 ×ˢ (Finset.univ : Finset Bool))).filter (fun s =>
    let p := s.1
    let q := s.2.1
    let col := s.2.2
    f p.1 q.1 z = col ∧ f p.1 q.2 z = col ∧ f p.2 q.1 z = col ∧ f p.2 q.2 z = col)

private def colAgree {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c)
    (p : Fin 5 × Fin 5) (col : Bool) : Finset (Fin 7) :=
  (Finset.univ : Finset (Fin 7)).filter (fun y => f p.1 y z = col ∧ f p.2 y z = col)

private def rowColor {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c)
    (y : Fin 7) (col : Bool) : Finset (Fin 5) :=
  (Finset.univ : Finset (Fin 5)).filter (fun x => f x y z = col)

private lemma card_monoOrderedRects_eq {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c) :
    (monoOrderedRects f z).card =
      ∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).offDiag.card := by
  unfold monoOrderedRects
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro col _
  rw [← Finset.card_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_offDiag, colAgree, ordPairs, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hq, h1, h2, h3, h4⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩, hq⟩,
         fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩, hq⟩ => ⟨hq, h1, h2, h3, h4⟩⟩

private lemma sum_colAgree_eq {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c) :
    (∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).card) =
      ∑ y : Fin 7, ∑ col : Bool, (rowColor f z y col).offDiag.card := by
  have hL : ∀ p ∈ ordPairs 5, ∀ col : Bool,
      (colAgree f z p col).card = ∑ y : Fin 7, if f p.1 y z = col ∧ f p.2 y z = col then 1 else 0 := by
    intro p _ col
    unfold colAgree
    rw [Finset.card_filter]
  have hR : ∀ y : Fin 7, ∀ col : Bool,
      (rowColor f z y col).offDiag.card =
        ∑ p ∈ ordPairs 5, if f p.1 y z = col ∧ f p.2 y z = col then 1 else 0 := by
    intro y col
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, rowColor, ordPairs, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, hne⟩ => ⟨hne, h1, h2⟩, fun ⟨hne, h1, h2⟩ => ⟨h1, h2, hne⟩⟩
  calc ∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).card
      = ∑ p ∈ ordPairs 5, ∑ col : Bool, ∑ y : Fin 7,
          if f p.1 y z = col ∧ f p.2 y z = col then 1 else 0 := by
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun col _ => hL p hp col
    _ = ∑ p ∈ ordPairs 5, ∑ y : Fin 7, ∑ col : Bool,
          if f p.1 y z = col ∧ f p.2 y z = col then 1 else 0 := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ y : Fin 7, ∑ p ∈ ordPairs 5, ∑ col : Bool,
          if f p.1 y z = col ∧ f p.2 y z = col then 1 else 0 := Finset.sum_comm
    _ = ∑ y : Fin 7, ∑ col : Bool, ∑ p ∈ ordPairs 5,
          if f p.1 y z = col ∧ f p.2 y z = col then 1 else 0 := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y : Fin 7, ∑ col : Bool, (rowColor f z y col).offDiag.card := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun col _ => (hR y col).symm

private lemma rowColor_sum_ge_eight {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c)
    (y : Fin 7) :
    8 ≤ ∑ col : Bool, (rowColor f z y col).offDiag.card := by
  have hbool : ∀ g : Bool → ℕ, (∑ col : Bool, g col) = g true + g false := by
    intro g; simp
  rw [hbool, Finset.offDiag_card, Finset.offDiag_card]
  set w := (rowColor f z y true).card
  have hw_le : w ≤ 5 := by
    calc w ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp
  have hcomp : (rowColor f z y false).card = 5 - w := by
    have hsum : w + (rowColor f z y false).card = 5 := by
      have hnot : rowColor f z y false = (Finset.univ : Finset (Fin 5)).filter (fun x => ¬ (f x y z = true)) := by
        ext x; simp [rowColor]
      rw [hnot]
      simpa [w, rowColor] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun x => f x y z = true)
    omega
  rw [hcomp]
  exact col_five_bound w hw_le

private lemma card_monoOrderedRects_ge_32 {c : ℕ} (f : Fin 5 → Fin 7 → Fin c → Bool) (z : Fin c) :
    32 ≤ (monoOrderedRects f z).card := by
  have hsum56 : 56 ≤ ∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).card := by
    rw [sum_colAgree_eq]
    calc 56 = ∑ _y : Fin 7, (8 : ℕ) := by simp
      _ ≤ ∑ y : Fin 7, ∑ col : Bool, (rowColor f z y col).offDiag.card :=
          Finset.sum_le_sum fun y _ => rowColor_sum_ge_eight f z y
  have hconv :
      2 * (∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).card) ≤
        (∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).offDiag.card) + 80 := by
    have hstep :
        ∑ p ∈ ordPairs 5, ∑ col : Bool, (2 * (colAgree f z p col).card) ≤
          ∑ p ∈ ordPairs 5, ∑ col : Bool, ((colAgree f z p col).offDiag.card + 2) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun col _ => ?_
      rw [Finset.offDiag_card]
      exact sq_sub_add_two (colAgree f z p col).card
    have hL : 2 * (∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).card) =
        ∑ p ∈ ordPairs 5, ∑ col : Bool, (2 * (colAgree f z p col).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    have hR : (∑ p ∈ ordPairs 5, ∑ col : Bool, ((colAgree f z p col).offDiag.card + 2)) =
        (∑ p ∈ ordPairs 5, ∑ col : Bool, (colAgree f z p col).offDiag.card) + 80 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        card_ordPairs]
      have h80 : (5 * 5 - 5) • (2 • (2 : ℕ)) = 80 := by decide
      rw [h80]
    rw [hL, ← hR]
    exact hstep
  rw [card_monoOrderedRects_eq]
  omega

private lemma monoOrderedRects_disjoint {c : ℕ} {f : Fin 5 → Fin 7 → Fin c → Bool}
    (hf : IsBoxFree f) {z₁ z₂ : Fin c} (hne : z₁ ≠ z₂) :
    Disjoint (monoOrderedRects f z₁) (monoOrderedRects f z₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rcases s with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, col⟩
  simp only [monoOrderedRects, Finset.mem_filter, Finset.mem_product, ordPairs,
    Finset.mem_offDiag, Finset.mem_univ, true_and] at hs₁ hs₂
  have hxne : x₁ ≠ x₂ := hs₁.1.1
  have hyne : y₁ ≠ y₂ := hs₁.1.2.1
  have hcol_all : ∀ x y z, (x = x₁ ∨ x = x₂) → (y = y₁ ∨ y = y₂) → (z = z₁ ∨ z = z₂) →
      f x y z = col := by
    intro x y z hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact hs₁.2.1
    · exact hs₂.2.1
    · exact hs₁.2.2.1
    · exact hs₂.2.2.1
    · exact hs₁.2.2.2.1
    · exact hs₂.2.2.2.1
    · exact hs₁.2.2.2.2
    · exact hs₂.2.2.2.2
  have order_pair : ∀ {m : ℕ} (a b : Fin m), a ≠ b →
      ∃ u v : Fin m, u < v ∧ (u = a ∨ u = b) ∧ (v = a ∨ v = b) := by
    intro m a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨b, a, hgt, Or.inr rfl, Or.inl rfl⟩
  rcases order_pair x₁ x₂ hxne with ⟨a₁, a₂, ha, ha₁, ha₂⟩
  rcases order_pair y₁ y₂ hyne with ⟨b₁, b₂, hb, hb₁, hb₂⟩
  rcases order_pair z₁ z₂ hne with ⟨w₁, w₂, hw, hw₁, hw₂⟩
  apply hf a₁ a₂ ha b₁ b₂ hb w₁ w₂ hw
  have h111 := hcol_all a₁ b₁ w₁ ha₁ hb₁ hw₁
  rw [h111]
  exact ⟨(hcol_all a₁ b₂ w₁ ha₁ hb₂ hw₁).symm,
         (hcol_all a₂ b₁ w₁ ha₂ hb₁ hw₁).symm,
         (hcol_all a₂ b₂ w₁ ha₂ hb₂ hw₁).symm,
         (hcol_all a₁ b₁ w₂ ha₁ hb₁ hw₂).symm,
         (hcol_all a₁ b₂ w₂ ha₁ hb₂ hw₂).symm,
         (hcol_all a₂ b₁ w₂ ha₂ hb₁ hw₂).symm,
         (hcol_all a₂ b₂ w₂ ha₂ hb₂ hw₂).symm⟩

/-- Theorem 3 (Counting Upper Bound): No box-free 2-coloring of `[5] × [7] × [c]` exists
for any `c ≥ 53`. -/
theorem not_exists_boxFree_5_7_of_ge (c : ℕ) (hc : 53 ≤ c) :
    ¬ HasBoxFree2Coloring 5 7 c := by
  rintro ⟨f, hf⟩
  have hsub : (Finset.univ : Finset (Fin c)).biUnion (monoOrderedRects f) ⊆
      ordPairs 5 ×ˢ (ordPairs 7 ×ˢ (Finset.univ : Finset Bool)) := by
    intro s hs
    rcases Finset.mem_biUnion.mp hs with ⟨z, _, hz⟩
    exact (Finset.mem_filter.mp hz).1
  have hcard_union :
      ((Finset.univ : Finset (Fin c)).biUnion (monoOrderedRects f)).card =
        ∑ z : Fin c, (monoOrderedRects f z).card :=
    Finset.card_biUnion (fun z₁ _ z₂ _ hne => monoOrderedRects_disjoint hf hne)
  have hupper : ∑ z : Fin c, (monoOrderedRects f z).card ≤ 1680 := by
    rw [← hcard_union]
    calc ((Finset.univ : Finset (Fin c)).biUnion (monoOrderedRects f)).card
        ≤ (ordPairs 5 ×ˢ (ordPairs 7 ×ˢ (Finset.univ : Finset Bool))).card :=
          Finset.card_le_card hsub
      _ = 1680 := by
          simp only [Finset.card_product, card_ordPairs, Finset.card_univ, Fintype.card_bool]
  have hlower : 32 * c ≤ ∑ z : Fin c, (monoOrderedRects f z).card := by
    calc 32 * c = ∑ _z : Fin c, (32 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ z : Fin c, (monoOrderedRects f z).card :=
          Finset.sum_le_sum fun z _ => card_monoOrderedRects_ge_32 f z
  omega

/-- Corollary 3a: No box-free 2-coloring of `[5] × [7] × [53]` exists. -/
theorem not_exists_boxFree_5_7_53 : ¬ HasBoxFree2Coloring 5 7 53 :=
  not_exists_boxFree_5_7_of_ge 53 (le_refl 53)

end AlmMillerBoxColorings
