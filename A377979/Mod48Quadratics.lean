/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import A377979.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modulo-48 Quadratic Forms, Strict Mod-8 Interleaving & Rational OGF (`OEIS A377979`)

Importing `A377979.Defs` alone, this module establishes Pillar 2 of the `OEIS A377979` formalization:
1. Universal nonnegativity of the four quadratic polynomials `12m^2 + m`, `12m^2 + 11m + 3`,
   `12m^2 + 5m + 1`, and `12m^2 + 7m + 1` over `m : ℤ`, together with their modulo-48 square
   completions `(24m + 1)^2`, `(24m + 11)^2`, `(24m + 5)^2`, and `(24m + 7)^2`.
2. Pairwise injectivity and disjointness within `{quadExpA, quadExpD}` and `{quadExpC, quadExpB}`,
   the complete integer classification of `X^2 - Y^2 = 24`, the sole cross-family collision at
   `d = 1` (`quadExpD 0 = quadExpC 0 = 1`), and characterizations of `IsMod48BalaExponent` and
   `IsMod48CompanionExponent`.
3. Exact coefficient evaluation of `balaPartialEulerSeries` and `balaFalseThetaSeries` from their
   bilateral `HasSum` hypotheses, yielding Conjecture 1 (`bala_conjecture_1_bounded_coeffs_of_hasSum`)
   and the modulo-48 discriminant characterization (`bala_partial_euler_mod48_of_hasSum`).
4. The explicit modulo-8 sequence `balaExplicitEnumerator`, strict monotonicity on `{i | 1 ≤ i}`,
   bijective exhaustion of `{quadExpA m, quadExpB m, quadExpC m, quadExpD m}`, unique existence of
   `IsA377979Enumerator`, `a = balaExplicitEnumerator`, Conjectures 2, 3, 4, and 5, plus exact
   `{-1, 0, 1}` bounds and `+ - + -` sign alternation for `balaFalseThetaSeries`.
-/

@[expose] public section

namespace OeisA377979

open scoped PowerSeries.WithPiTopology

/-! ### 1. Nonnegativity, Integer Casts & Modulo-48 Square Completions -/

theorem quadFormA_nonneg (m : ℤ) : 0 ≤ 12 * m ^ 2 + m := by
  rcases le_or_gt 0 m with hm | hm
  · nlinarith
  · have hm1 : m ≤ -1 := by omega
    nlinarith

theorem quadFormB_nonneg (m : ℤ) : 0 ≤ 12 * m ^ 2 + 11 * m + 3 := by
  rcases le_or_gt 0 m with hm | hm
  · nlinarith
  · have hm1 : m ≤ -1 := by omega
    nlinarith

theorem quadFormC_nonneg (m : ℤ) : 0 ≤ 12 * m ^ 2 + 5 * m + 1 := by
  rcases le_or_gt 0 m with hm | hm
  · nlinarith
  · have hm1 : m ≤ -1 := by omega
    nlinarith

theorem quadFormD_nonneg (m : ℤ) : 0 ≤ 12 * m ^ 2 + 7 * m + 1 := by
  rcases le_or_gt 0 m with hm | hm
  · nlinarith
  · have hm1 : m ≤ -1 := by omega
    nlinarith

@[simp]
theorem natCast_quadExpA (m : ℤ) : (quadExpA m : ℤ) = 12 * m ^ 2 + m :=
  Int.toNat_of_nonneg (quadFormA_nonneg m)

@[simp]
theorem natCast_quadExpB (m : ℤ) : (quadExpB m : ℤ) = 12 * m ^ 2 + 11 * m + 3 :=
  Int.toNat_of_nonneg (quadFormB_nonneg m)

@[simp]
theorem natCast_quadExpC (m : ℤ) : (quadExpC m : ℤ) = 12 * m ^ 2 + 5 * m + 1 :=
  Int.toNat_of_nonneg (quadFormC_nonneg m)

@[simp]
theorem natCast_quadExpD (m : ℤ) : (quadExpD m : ℤ) = 12 * m ^ 2 + 7 * m + 1 :=
  Int.toNat_of_nonneg (quadFormD_nonneg m)

theorem one_le_quadExpB (m : ℤ) : 1 ≤ quadExpB m := by
  have h : (1 : ℤ) ≤ (quadExpB m : ℤ) := by
    rw [natCast_quadExpB]
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have hm1 : m ≤ -1 := by omega
      nlinarith
  omega

theorem one_le_quadExpC (m : ℤ) : 1 ≤ quadExpC m := by
  have h : (1 : ℤ) ≤ (quadExpC m : ℤ) := by
    rw [natCast_quadExpC]
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have hm1 : m ≤ -1 := by omega
      nlinarith
  omega

theorem mod48_quadExpA (m : ℤ) : 48 * (quadExpA m : ℤ) + 1 = (24 * m + 1) ^ 2 := by
  rw [natCast_quadExpA]; ring

theorem mod48_quadExpD (m : ℤ) : 48 * (quadExpD m : ℤ) + 1 = (24 * m + 7) ^ 2 := by
  rw [natCast_quadExpD]; ring

theorem mod48_quadExpC (m : ℤ) : 48 * (quadExpC m : ℤ) - 23 = (24 * m + 5) ^ 2 := by
  rw [natCast_quadExpC]; ring

theorem mod48_quadExpB (m : ℤ) : 48 * (quadExpB m : ℤ) - 23 = (24 * m + 11) ^ 2 := by
  rw [natCast_quadExpB]; ring

@[simp] theorem quadExpA_zero : quadExpA 0 = 0 := by decide
@[simp] theorem quadExpB_zero : quadExpB 0 = 3 := by decide
@[simp] theorem quadExpC_zero : quadExpC 0 = 1 := by decide
@[simp] theorem quadExpD_zero : quadExpD 0 = 1 := by decide

/-! ### 2. Pairwise Injectivity, `X^2 - Y^2 = 24` & Sole `d = 1` Collision -/

theorem quadExpA_injective : Function.Injective quadExpA := by
  intro m₁ m₂ h
  have hsq : (24 * m₁ + 1) ^ 2 = (24 * m₂ + 1) ^ 2 := by
    rw [← mod48_quadExpA, ← mod48_quadExpA, h]
  have hfac : ((24 * m₁ + 1) - (24 * m₂ + 1)) * ((24 * m₁ + 1) + (24 * m₂ + 1)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

theorem quadExpD_injective : Function.Injective quadExpD := by
  intro m₁ m₂ h
  have hsq : (24 * m₁ + 7) ^ 2 = (24 * m₂ + 7) ^ 2 := by
    rw [← mod48_quadExpD, ← mod48_quadExpD, h]
  have hfac : ((24 * m₁ + 7) - (24 * m₂ + 7)) * ((24 * m₁ + 7) + (24 * m₂ + 7)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

theorem quadExpA_ne_quadExpD (m₁ m₂ : ℤ) : quadExpA m₁ ≠ quadExpD m₂ := by
  intro h
  have hsq : (24 * m₁ + 1) ^ 2 = (24 * m₂ + 7) ^ 2 := by
    rw [← mod48_quadExpA, ← mod48_quadExpD, h]
  have hfac : ((24 * m₁ + 1) - (24 * m₂ + 7)) * ((24 * m₁ + 1) + (24 * m₂ + 7)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

theorem quadExpB_injective : Function.Injective quadExpB := by
  intro m₁ m₂ h
  have hsq : (24 * m₁ + 11) ^ 2 = (24 * m₂ + 11) ^ 2 := by
    rw [← mod48_quadExpB, ← mod48_quadExpB, h]
  have hfac : ((24 * m₁ + 11) - (24 * m₂ + 11)) * ((24 * m₁ + 11) + (24 * m₂ + 11)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

theorem quadExpC_injective : Function.Injective quadExpC := by
  intro m₁ m₂ h
  have hsq : (24 * m₁ + 5) ^ 2 = (24 * m₂ + 5) ^ 2 := by
    rw [← mod48_quadExpC, ← mod48_quadExpC, h]
  have hfac : ((24 * m₁ + 5) - (24 * m₂ + 5)) * ((24 * m₁ + 5) + (24 * m₂ + 5)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

theorem quadExpB_ne_quadExpC (m₁ m₂ : ℤ) : quadExpB m₁ ≠ quadExpC m₂ := by
  intro h
  have hsq : (24 * m₁ + 11) ^ 2 = (24 * m₂ + 5) ^ 2 := by
    rw [← mod48_quadExpB, ← mod48_quadExpC, h]
  have hfac : ((24 * m₁ + 11) - (24 * m₂ + 5)) * ((24 * m₁ + 11) + (24 * m₂ + 5)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

private theorem nat_sq_sub_sq_eq_24 :
    ∀ a ∈ Finset.range 13, ∀ b ∈ Finset.range 13,
      a ^ 2 = b ^ 2 + 24 → (a = 5 ∧ b = 1) ∨ (a = 7 ∧ b = 5) := by decide

/-- Complete integer solution set of `X^2 - Y^2 = 24`. -/
theorem sq_sub_sq_eq_24_iff (X Y : ℤ) :
    X ^ 2 - Y ^ 2 = 24 ↔
      ((X = 5 ∨ X = -5) ∧ (Y = 1 ∨ Y = -1)) ∨
        ((X = 7 ∨ X = -7) ∧ (Y = 5 ∨ Y = -5)) := by
  constructor
  · intro h
    let u : ℤ := if 0 ≤ X then X else -X
    let v : ℤ := if 0 ≤ Y then Y else -Y
    have hu0 : 0 ≤ u := by dsimp [u]; split_ifs <;> omega
    have hv0 : 0 ≤ v := by dsimp [v]; split_ifs <;> omega
    have hu_sq : u ^ 2 = X ^ 2 := by dsimp [u]; split_ifs <;> ring
    have hv_sq : v ^ 2 = Y ^ 2 := by dsimp [v]; split_ifs <;> ring
    have huv : u ^ 2 - v ^ 2 = 24 := by linarith
    have hvu : v + 1 ≤ u := by
      have hpos : 0 < (u - v) * (u + v) := by nlinarith
      by_contra hcon
      have hnonpos : (u - v) * (u + v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have hu12 : u ≤ 12 := by
      have hprod : 0 ≤ (u - 1 - v) * (u - 1 + v) := mul_nonneg (by omega) (by omega)
      nlinarith
    have hun : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
    have hvn : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv0
    have hun_mem : u.toNat ∈ Finset.range 13 := by simp [Finset.mem_range]; omega
    have hvn_mem : v.toNat ∈ Finset.range 13 := by simp [Finset.mem_range]; omega
    have hnat_sq : u.toNat ^ 2 = v.toNat ^ 2 + 24 := by
      have hint : ((u.toNat ^ 2 : ℕ) : ℤ) = ((v.toNat ^ 2 + 24 : ℕ) : ℤ) := by
        push_cast
        rw [hun, hvn]
        linarith
      exact Int.ofNat.inj hint
    have hcases := nat_sq_sub_sq_eq_24 u.toNat hun_mem v.toNat hvn_mem hnat_sq
    have hu_def : u = if 0 ≤ X then X else -X := rfl
    have hv_def : v = if 0 ≤ Y then Y else -Y := rfl
    rcases hcases with ⟨hu5, hv1⟩ | ⟨hu7, hv5⟩
    · left
      constructor <;> (split_ifs at hu_def hv_def <;> omega)
    · right
      constructor <;> (split_ifs at hu_def hv_def <;> omega)
  · rintro (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;> norm_num

theorem quadExpA_ne_quadExpB (m₁ m₂ : ℤ) : quadExpA m₁ ≠ quadExpB m₂ := by
  intro h
  have hdiff : (24 * m₁ + 1) ^ 2 - (24 * m₂ + 11) ^ 2 = 24 := by
    rw [← mod48_quadExpA, ← mod48_quadExpB, h]; ring
  have hsol := (sq_sub_sq_eq_24_iff (24 * m₁ + 1) (24 * m₂ + 11)).mp hdiff
  omega

theorem quadExpA_ne_quadExpC (m₁ m₂ : ℤ) : quadExpA m₁ ≠ quadExpC m₂ := by
  intro h
  have hdiff : (24 * m₁ + 1) ^ 2 - (24 * m₂ + 5) ^ 2 = 24 := by
    rw [← mod48_quadExpA, ← mod48_quadExpC, h]; ring
  have hsol := (sq_sub_sq_eq_24_iff (24 * m₁ + 1) (24 * m₂ + 5)).mp hdiff
  omega

theorem quadExpD_ne_quadExpB (m₁ m₂ : ℤ) : quadExpD m₁ ≠ quadExpB m₂ := by
  intro h
  have hdiff : (24 * m₁ + 7) ^ 2 - (24 * m₂ + 11) ^ 2 = 24 := by
    rw [← mod48_quadExpD, ← mod48_quadExpB, h]; ring
  have hsol := (sq_sub_sq_eq_24_iff (24 * m₁ + 7) (24 * m₂ + 11)).mp hdiff
  omega

/-- Sole cross-family collision: `quadExpD m₁ = quadExpC m₂` occurs only at `m₁ = m₂ = 0` (`d = 1`). -/
theorem quadExpD_eq_quadExpC_iff (m₁ m₂ : ℤ) :
    quadExpD m₁ = quadExpC m₂ ↔ m₁ = 0 ∧ m₂ = 0 := by
  constructor
  · intro h
    have hdiff : (24 * m₁ + 7) ^ 2 - (24 * m₂ + 5) ^ 2 = 24 := by
      rw [← mod48_quadExpD, ← mod48_quadExpC, h]; ring
    have hsol := (sq_sub_sq_eq_24_iff (24 * m₁ + 7) (24 * m₂ + 5)).mp hdiff
    omega
  · rintro ⟨rfl, rfl⟩
    decide

theorem quadExpA_eq_zero_iff (m : ℤ) : quadExpA m = 0 ↔ m = 0 :=
  ⟨fun h => quadExpA_injective (h.trans quadExpA_zero.symm), fun h => h ▸ quadExpA_zero⟩

theorem quadExpB_ne_zero (m : ℤ) : quadExpB m ≠ 0 := by
  have h := one_le_quadExpB m; omega

theorem quadExpC_ne_zero (m : ℤ) : quadExpC m ≠ 0 := by
  have h := one_le_quadExpC m; omega

theorem quadExpD_ne_zero (m : ℤ) : quadExpD m ≠ 0 := by
  intro h
  exact quadExpA_ne_quadExpD 0 m (quadExpA_zero.trans h.symm)

theorem quadExpA_ne_one (m : ℤ) : quadExpA m ≠ 1 := by
  intro h
  exact quadExpA_ne_quadExpD m 0 (h.trans quadExpD_zero.symm)

theorem quadExpB_ne_one (m : ℤ) : quadExpB m ≠ 1 := by
  intro h
  exact quadExpB_ne_quadExpC m 0 (h.trans quadExpC_zero.symm)

theorem quadExpC_eq_one_iff (m : ℤ) : quadExpC m = 1 ↔ m = 0 :=
  ⟨fun h => quadExpC_injective (h.trans quadExpC_zero.symm), fun h => h ▸ quadExpC_zero⟩

theorem quadExpD_eq_one_iff (m : ℤ) : quadExpD m = 1 ↔ m = 0 :=
  ⟨fun h => quadExpD_injective (h.trans quadExpD_zero.symm), fun h => h ▸ quadExpD_zero⟩

/-! ### 3. Characterizations of `IsMod48BalaExponent` and `IsMod48CompanionExponent` -/

private theorem mod48_sq_rem_one :
    ∀ r ∈ Finset.range 24, r ^ 2 % 48 = 1 → r = 1 ∨ r = 7 ∨ r = 17 ∨ r = 23 := by decide

private theorem mod48_sq_rem_25 :
    ∀ r ∈ Finset.range 24, r ^ 2 % 48 = 25 → r = 5 ∨ r = 11 ∨ r = 13 ∨ r = 19 := by decide

theorem sq_eq_48_mul_add_one_iff (k : ℕ) :
    (∃ x : ℤ, x ^ 2 = 48 * (k : ℤ) + 1) ↔
      (∃ m : ℤ, k = quadExpA m) ∨ (∃ m : ℤ, k = quadExpD m) := by
  constructor
  · rintro ⟨x, hx⟩
    let q : ℤ := x / 24
    let r : ℤ := x % 24
    have hdiv : 24 * q + r = x := by omega
    have hr0 : 0 ≤ r := by omega
    have hr24 : r < 24 := by omega
    have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hrn_mem : r.toNat ∈ Finset.range 24 := by simp [Finset.mem_range]; omega
    have hx_decomp : x = 24 * q + (r.toNat : ℤ) := by rw [hrn, hdiv]
    have hsq_exp : 48 * (12 * q ^ 2 + q * (r.toNat : ℤ)) + ((r.toNat ^ 2 : ℕ) : ℤ) =
        48 * (k : ℤ) + 1 := by
      push_cast
      calc 48 * (12 * q ^ 2 + q * (r.toNat : ℤ)) + (r.toNat : ℤ) ^ 2
          = (24 * q + (r.toNat : ℤ)) ^ 2 := by ring
        _ = x ^ 2 := by rw [← hx_decomp]
        _ = 48 * (k : ℤ) + 1 := hx
    have hmod_int : ((r.toNat ^ 2 % 48 : ℕ) : ℤ) = 1 := by
      rw [Int.natCast_emod]
      omega
    have hmod_nat : r.toNat ^ 2 % 48 = 1 := Int.ofNat.inj hmod_int
    rcases mod48_sq_rem_one r.toNat hrn_mem hmod_nat with hr1 | hr7 | hr17 | hr23
    · left
      refine ⟨q, ?_⟩
      have hA := mod48_quadExpA q
      have hx' : x ^ 2 = (24 * q + 1) ^ 2 := by rw [hx_decomp, hr1]; norm_num
      omega
    · right
      refine ⟨q, ?_⟩
      have hD := mod48_quadExpD q
      have hx' : x ^ 2 = (24 * q + 7) ^ 2 := by rw [hx_decomp, hr7]; norm_num
      omega
    · right
      refine ⟨-q - 1, ?_⟩
      have hD := mod48_quadExpD (-q - 1)
      have hx' : x ^ 2 = (24 * (-q - 1) + 7) ^ 2 := by
        rw [hx_decomp, hr17]; push_cast; ring
      omega
    · left
      refine ⟨-q - 1, ?_⟩
      have hA := mod48_quadExpA (-q - 1)
      have hx' : x ^ 2 = (24 * (-q - 1) + 1) ^ 2 := by
        rw [hx_decomp, hr23]; push_cast; ring
      omega
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨24 * m + 1, (mod48_quadExpA m).symm⟩
    · exact ⟨24 * m + 7, (mod48_quadExpD m).symm⟩

theorem sq_eq_48_mul_sub_23_iff (d : ℕ) :
    (∃ y : ℤ, y ^ 2 = 48 * (d : ℤ) - 23) ↔
      (∃ m : ℤ, d = quadExpB m) ∨ (∃ m : ℤ, d = quadExpC m) := by
  constructor
  · rintro ⟨y, hy⟩
    let q : ℤ := y / 24
    let r : ℤ := y % 24
    have hdiv : 24 * q + r = y := by omega
    have hr0 : 0 ≤ r := by omega
    have hr24 : r < 24 := by omega
    have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hrn_mem : r.toNat ∈ Finset.range 24 := by simp [Finset.mem_range]; omega
    have hy_decomp : y = 24 * q + (r.toNat : ℤ) := by rw [hrn, hdiv]
    have hsq_exp : 48 * (12 * q ^ 2 + q * (r.toNat : ℤ)) + ((r.toNat ^ 2 : ℕ) : ℤ) =
        48 * (d : ℤ) - 23 := by
      push_cast
      calc 48 * (12 * q ^ 2 + q * (r.toNat : ℤ)) + (r.toNat : ℤ) ^ 2
          = (24 * q + (r.toNat : ℤ)) ^ 2 := by ring
        _ = y ^ 2 := by rw [← hy_decomp]
        _ = 48 * (d : ℤ) - 23 := hy
    have hmod_int : ((r.toNat ^ 2 % 48 : ℕ) : ℤ) = 25 := by
      rw [Int.natCast_emod]
      omega
    have hmod_nat : r.toNat ^ 2 % 48 = 25 := Int.ofNat.inj hmod_int
    rcases mod48_sq_rem_25 r.toNat hrn_mem hmod_nat with hr5 | hr11 | hr13 | hr19
    · right
      refine ⟨q, ?_⟩
      have hC := mod48_quadExpC q
      have hy' : y ^ 2 = (24 * q + 5) ^ 2 := by rw [hy_decomp, hr5]; norm_num
      omega
    · left
      refine ⟨q, ?_⟩
      have hB := mod48_quadExpB q
      have hy' : y ^ 2 = (24 * q + 11) ^ 2 := by rw [hy_decomp, hr11]; norm_num
      omega
    · left
      refine ⟨-q - 1, ?_⟩
      have hB := mod48_quadExpB (-q - 1)
      have hy' : y ^ 2 = (24 * (-q - 1) + 11) ^ 2 := by
        rw [hy_decomp, hr13]; push_cast; ring
      omega
    · right
      refine ⟨-q - 1, ?_⟩
      have hC := mod48_quadExpC (-q - 1)
      have hy' : y ^ 2 = (24 * (-q - 1) + 5) ^ 2 := by
        rw [hy_decomp, hr19]; push_cast; ring
      omega
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨24 * m + 11, (mod48_quadExpB m).symm⟩
    · exact ⟨24 * m + 5, (mod48_quadExpC m).symm⟩

theorem sq_eq_48_mul_add_25_iff (k : ℕ) :
    (∃ y : ℤ, y ^ 2 = 48 * (k : ℤ) + 25) ↔
      (∃ m : ℤ, k = quadExpB m - 1) ∨ (∃ m : ℤ, k = quadExpC m - 1) := by
  have heq : (48 * (k : ℤ) + 25 : ℤ) = 48 * ((k + 1 : ℕ) : ℤ) - 23 := by push_cast; ring
  rw [heq, sq_eq_48_mul_sub_23_iff (k + 1)]
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · left; exact ⟨m, by omega⟩
    · right; exact ⟨m, by omega⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · left; refine ⟨m, ?_⟩; have := one_le_quadExpB m; omega
    · right; refine ⟨m, ?_⟩; have := one_le_quadExpC m; omega

/-- Characterization of `IsMod48BalaExponent d` in terms of `{quadExpA, quadExpB, quadExpC, quadExpD}`. -/
theorem isMod48BalaExponent_iff (d : ℕ) :
    IsMod48BalaExponent d ↔
      (∃ m : ℤ, d = quadExpA m) ∨ (∃ m : ℤ, d = quadExpB m) ∨
        (∃ m : ℤ, d = quadExpC m) ∨ (∃ m : ℤ, d = quadExpD m) := by
  unfold IsMod48BalaExponent
  rw [sq_eq_48_mul_add_one_iff, sq_eq_48_mul_sub_23_iff]
  tauto

/-- Characterization of `IsMod48CompanionExponent k` in terms of `{quadExpA, quadExpD}` and
`{quadExpB - 1, quadExpC - 1}`. -/
theorem isMod48CompanionExponent_iff (k : ℕ) :
    IsMod48CompanionExponent k ↔
      (∃ m : ℤ, k = quadExpA m) ∨ (∃ m : ℤ, k = quadExpD m) ∨
        (∃ m : ℤ, k = quadExpB m - 1) ∨ (∃ m : ℤ, k = quadExpC m - 1) := by
  unfold IsMod48CompanionExponent
  rw [sq_eq_48_mul_add_one_iff, sq_eq_48_mul_add_25_iff]
  tauto

/-- Shifted characterization of `IsMod48CompanionExponent (d + 1)` matching Theorem 10. -/
theorem isMod48CompanionExponent_succ_iff (d : ℕ) :
    IsMod48CompanionExponent (d + 1) ↔
      (∃ m : ℤ, d + 1 = quadExpA m) ∨ (∃ m : ℤ, d + 1 = quadExpD m) ∨
        (∃ m : ℤ, d + 2 = quadExpB m) ∨ (∃ m : ℤ, d + 2 = quadExpC m) := by
  rw [isMod48CompanionExponent_iff]
  constructor
  · rintro (hA | hD | ⟨m, hB⟩ | ⟨m, hC⟩)
    · exact Or.inl hA
    · exact Or.inr (Or.inl hD)
    · have := one_le_quadExpB m; exact Or.inr (Or.inr (Or.inl ⟨m, by omega⟩))
    · have := one_le_quadExpC m; exact Or.inr (Or.inr (Or.inr ⟨m, by omega⟩))
  · rintro (hA | hD | ⟨m, hB⟩ | ⟨m, hC⟩)
    · exact Or.inl hA
    · exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr (Or.inl ⟨m, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, by omega⟩))

/-- For `k ≠ 0`, `48k + 1 = x^2` and `48k + 25 = y^2` are mutually exclusive (`y^2 - x^2 = 24`
hits `k = 0` uniquely). -/
theorem mod48_companion_disjoint_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    ¬((∃ x : ℤ, x ^ 2 = 48 * (k : ℤ) + 1) ∧ (∃ y : ℤ, y ^ 2 = 48 * (k : ℤ) + 25)) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hdiff : y ^ 2 - x ^ 2 = 24 := by linarith
  rcases (sq_sub_sq_eq_24_iff y x).mp hdiff with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    omega

/-! ### 4. Bilateral Coefficient Evaluations & Conjecture 1 + Theorem 8 (Mod-48 Part) -/

noncomputable abbrev partialEulerSummand (m : ℤ) : PowerSeries ℤ :=
  (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
    PowerSeries.X ^ quadExpB m -
    PowerSeries.X ^ quadExpC m -
    PowerSeries.X ^ quadExpD m

noncomputable abbrev falseThetaSummand (m : ℤ) : PowerSeries ℤ :=
  (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
      (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m - PowerSeries.X ^ quadExpC m) +
    (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
      PowerSeries.X ^ quadExpB m

private theorem coeff_partialEulerSummand (d : ℕ) (m : ℤ) :
    (partialEulerSummand m).coeff d =
      (if d = quadExpA m then 1 else 0) +
        (if d = quadExpB m then 1 else 0) -
        (if d = quadExpC m then 1 else 0) -
        (if d = quadExpD m then 1 else 0) := by
  simp only [partialEulerSummand, map_sub, map_add, PowerSeries.coeff_X_pow]

private theorem coeff_sign_mul (P : PowerSeries ℤ) (d : ℕ) (c : Prop) [Decidable c] :
    ((if c then (1 : PowerSeries ℤ) else -1) * P).coeff d =
      (if c then (1 : ℤ) else -1) * P.coeff d := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc, one_mul, one_mul]
  · rw [ite_eq_right hc, ite_eq_right hc, neg_one_mul, map_neg, neg_one_mul]

private theorem coeff_falseThetaSummand (d : ℕ) (m : ℤ) :
    (falseThetaSummand m).coeff d =
      (if m ≤ 0 then (1 : ℤ) else -1) *
          ((if d = quadExpA m then 1 else 0) +
            (if d = quadExpD m then 1 else 0) -
            (if d = quadExpC m then 1 else 0)) +
        (if 0 ≤ m then (1 : ℤ) else -1) *
          (if d = quadExpB m then 1 else 0) := by
  simp only [falseThetaSummand, map_add, map_sub, coeff_sign_mul, PowerSeries.coeff_X_pow]

theorem balaPartialEulerSeries_coeff_one
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) :
    balaPartialEulerSeries.coeff 1 = -2 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hS 1
  have h0 : HasSum (fun m : ℤ => (partialEulerSummand m).coeff 1) (-2) := by
    have hsingle := hasSum_single (f := fun m : ℤ => (partialEulerSummand m).coeff 1) (0 : ℤ) ?_
    · have hval : (partialEulerSummand 0).coeff 1 = -2 := by
        rw [coeff_partialEulerSummand]; decide
      rwa [hval] at hsingle
    · intro m hm
      rw [coeff_partialEulerSummand]
      have hA : 1 ≠ quadExpA m := (quadExpA_ne_one m).symm
      have hB : 1 ≠ quadExpB m := (quadExpB_ne_one m).symm
      have hC : 1 ≠ quadExpC m := fun h => hm ((quadExpC_eq_one_iff m).mp h.symm)
      have hD : 1 ≠ quadExpD m := fun h => hm ((quadExpD_eq_one_iff m).mp h.symm)
      simp [hA, hB, hC, hD]
  exact hd.unique h0

theorem balaPartialEulerSeries_coeff_quadExpA
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) (m : ℤ) :
    balaPartialEulerSeries.coeff (quadExpA m) = 1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hS (quadExpA m)
  have hsingle := hasSum_single (f := fun k : ℤ => (partialEulerSummand k).coeff (quadExpA m)) m ?_
  · have hval : (partialEulerSummand m).coeff (quadExpA m) = 1 := by
      rw [coeff_partialEulerSummand]
      simp [quadExpA_ne_quadExpB, quadExpA_ne_quadExpC, quadExpA_ne_quadExpD]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_partialEulerSummand]
    have hA : quadExpA m ≠ quadExpA k := fun h => hk (quadExpA_injective h).symm
    simp [hA, quadExpA_ne_quadExpB, quadExpA_ne_quadExpC, quadExpA_ne_quadExpD]

theorem balaPartialEulerSeries_coeff_quadExpB
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) (m : ℤ) :
    balaPartialEulerSeries.coeff (quadExpB m) = 1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hS (quadExpB m)
  have hsingle := hasSum_single (f := fun k : ℤ => (partialEulerSummand k).coeff (quadExpB m)) m ?_
  · have hval : (partialEulerSummand m).coeff (quadExpB m) = 1 := by
      rw [coeff_partialEulerSummand]
      simp [(quadExpA_ne_quadExpB m m).symm, quadExpB_ne_quadExpC, (quadExpD_ne_quadExpB m m).symm]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_partialEulerSummand]
    have hB : quadExpB m ≠ quadExpB k := fun h => hk (quadExpB_injective h).symm
    simp [(quadExpA_ne_quadExpB k m).symm, hB, quadExpB_ne_quadExpC, (quadExpD_ne_quadExpB k m).symm]

theorem balaPartialEulerSeries_coeff_quadExpC
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) {m : ℤ} (hm : m ≠ 0) :
    balaPartialEulerSeries.coeff (quadExpC m) = -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hS (quadExpC m)
  have hsingle := hasSum_single (f := fun k : ℤ => (partialEulerSummand k).coeff (quadExpC m)) m ?_
  · have hval : (partialEulerSummand m).coeff (quadExpC m) = -1 := by
      rw [coeff_partialEulerSummand]
      have hD : quadExpC m ≠ quadExpD m := fun h => hm ((quadExpD_eq_quadExpC_iff m m).mp h.symm).2
      simp [(quadExpA_ne_quadExpC m m).symm, (quadExpB_ne_quadExpC m m).symm, hD]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_partialEulerSummand]
    have hC : quadExpC m ≠ quadExpC k := fun h => hk (quadExpC_injective h).symm
    have hD : quadExpC m ≠ quadExpD k := fun h => hm ((quadExpD_eq_quadExpC_iff k m).mp h.symm).2
    simp [(quadExpA_ne_quadExpC k m).symm, (quadExpB_ne_quadExpC k m).symm, hC, hD]

theorem balaPartialEulerSeries_coeff_quadExpD
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) {m : ℤ} (hm : m ≠ 0) :
    balaPartialEulerSeries.coeff (quadExpD m) = -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hS (quadExpD m)
  have hsingle := hasSum_single (f := fun k : ℤ => (partialEulerSummand k).coeff (quadExpD m)) m ?_
  · have hval : (partialEulerSummand m).coeff (quadExpD m) = -1 := by
      rw [coeff_partialEulerSummand]
      have hC : quadExpD m ≠ quadExpC m := fun h => hm ((quadExpD_eq_quadExpC_iff m m).mp h).1
      simp [(quadExpA_ne_quadExpD m m).symm, quadExpD_ne_quadExpB, hC]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_partialEulerSummand]
    have hC : quadExpD m ≠ quadExpC k := fun h => hm ((quadExpD_eq_quadExpC_iff m k).mp h).1
    have hD : quadExpD m ≠ quadExpD k := fun h => hk (quadExpD_injective h).symm
    simp [(quadExpA_ne_quadExpD k m).symm, quadExpD_ne_quadExpB, hC, hD]

theorem balaPartialEulerSeries_coeff_eq_zero_of_not_quad
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) {d : ℕ}
    (hA : ∀ m : ℤ, d ≠ quadExpA m) (hB : ∀ m : ℤ, d ≠ quadExpB m)
    (hC : ∀ m : ℤ, d ≠ quadExpC m) (hD : ∀ m : ℤ, d ≠ quadExpD m) :
    balaPartialEulerSeries.coeff d = 0 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hS d
  have hzero : HasSum (fun m : ℤ => (partialEulerSummand m).coeff d) 0 := by
    refine hasSum_zero.congr_fun fun m => ?_
    rw [coeff_partialEulerSummand]
    simp [hA m, hB m, hC m, hD m]
  exact hd.unique hzero

/-- Peter Bala's Conjecture 1 (`bala_conjecture_1_bounded_coeffs`) deduced from `hS`. -/
theorem bala_conjecture_1_bounded_coeffs_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    balaPartialEulerSeries.coeff 1 = -2 ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaPartialEulerSeries.coeff d = -1 ∨
          balaPartialEulerSeries.coeff d = 0 ∨
          balaPartialEulerSeries.coeff d = 1) := by
  refine ⟨balaPartialEulerSeries_coeff_one hS, fun d hd1 => ?_⟩
  by_cases hA : ∃ m : ℤ, d = quadExpA m
  · rcases hA with ⟨m, rfl⟩
    exact Or.inr (Or.inr (balaPartialEulerSeries_coeff_quadExpA hS m))
  by_cases hB : ∃ m : ℤ, d = quadExpB m
  · rcases hB with ⟨m, rfl⟩
    exact Or.inr (Or.inr (balaPartialEulerSeries_coeff_quadExpB hS m))
  by_cases hC : ∃ m : ℤ, d = quadExpC m
  · rcases hC with ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpC_zero)
    exact Or.inl (balaPartialEulerSeries_coeff_quadExpC hS hm0)
  by_cases hD : ∃ m : ℤ, d = quadExpD m
  · rcases hD with ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpD_zero)
    exact Or.inl (balaPartialEulerSeries_coeff_quadExpD hS hm0)
  · push Not at hA hB hC hD
    exact Or.inr (Or.inl (balaPartialEulerSeries_coeff_eq_zero_of_not_quad hS hA hB hC hD))

/-- Unconditional support characterization of `balaPartialEulerSeries` across all `d : ℕ`. -/
theorem balaPartialEulerSeries_coeff_ne_zero_iff_quad
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) (d : ℕ) :
    balaPartialEulerSeries.coeff d ≠ 0 ↔
      (∃ m : ℤ, d = quadExpA m) ∨ (∃ m : ℤ, d = quadExpB m) ∨
        (∃ m : ℤ, d = quadExpC m) ∨ (∃ m : ℤ, d = quadExpD m) := by
  rcases eq_or_ne d 1 with rfl | hd1
  · constructor
    · intro _; exact Or.inr (Or.inr (Or.inl ⟨0, quadExpC_zero.symm⟩))
    · intro _; rw [balaPartialEulerSeries_coeff_one hS]; omega
  · constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (balaPartialEulerSeries_coeff_eq_zero_of_not_quad hS
        hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩)
      · rw [balaPartialEulerSeries_coeff_quadExpA hS m]; omega
      · rw [balaPartialEulerSeries_coeff_quadExpB hS m]; omega
      · have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpC_zero)
        rw [balaPartialEulerSeries_coeff_quadExpC hS hm0]; omega
      · have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpD_zero)
        rw [balaPartialEulerSeries_coeff_quadExpD hS hm0]; omega

/-- Modulo-48 discriminant characterization of Theorem 8 deduced from `hS`. -/
theorem bala_partial_euler_mod48_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    ∀ d : ℕ, d ≠ 1 →
      (balaPartialEulerSeries.coeff d ≠ 0 ↔ IsMod48BalaExponent d) := by
  intro d _
  rw [balaPartialEulerSeries_coeff_ne_zero_iff_quad hS d, isMod48BalaExponent_iff d]

/-- Full Theorem 8 (`bala_partial_euler_bilateral_theta_and_mod48`) deduced from `hS`. -/
theorem bala_partial_euler_bilateral_theta_and_mod48_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaPartialEulerSeries.coeff d ≠ 0 ↔ IsMod48BalaExponent d) :=
  ⟨hS, bala_partial_euler_mod48_of_hasSum hS⟩

/-! ### 5. False-Theta Bilateral Coefficient Evaluations (`R(q)`) -/

theorem balaFalseThetaSeries_coeff_one
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) :
    balaFalseThetaSeries.coeff 1 = 0 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR 1
  have hzero : HasSum (fun m : ℤ => (falseThetaSummand m).coeff 1) 0 := by
    refine hasSum_zero.congr_fun fun m => ?_
    rw [coeff_falseThetaSummand]
    rcases eq_or_ne m 0 with rfl | hm
    · decide
    · have hA : 1 ≠ quadExpA m := (quadExpA_ne_one m).symm
      have hB : 1 ≠ quadExpB m := (quadExpB_ne_one m).symm
      have hC : 1 ≠ quadExpC m := fun h => hm ((quadExpC_eq_one_iff m).mp h.symm)
      have hD : 1 ≠ quadExpD m := fun h => hm ((quadExpD_eq_one_iff m).mp h.symm)
      simp [hA, hB, hC, hD]
  exact hd.unique hzero

theorem balaFalseThetaSeries_coeff_quadExpA
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) (m : ℤ) :
    balaFalseThetaSeries.coeff (quadExpA m) = if m ≤ 0 then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR (quadExpA m)
  have hsingle := hasSum_single (f := fun k : ℤ => (falseThetaSummand k).coeff (quadExpA m)) m ?_
  · have hval : (falseThetaSummand m).coeff (quadExpA m) = if m ≤ 0 then 1 else -1 := by
      rw [coeff_falseThetaSummand]
      simp [quadExpA_ne_quadExpB, quadExpA_ne_quadExpC, quadExpA_ne_quadExpD]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_falseThetaSummand]
    have hA : quadExpA m ≠ quadExpA k := fun h => hk (quadExpA_injective h).symm
    simp [hA, quadExpA_ne_quadExpB, quadExpA_ne_quadExpC, quadExpA_ne_quadExpD]

theorem balaFalseThetaSeries_coeff_quadExpB
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) (m : ℤ) :
    balaFalseThetaSeries.coeff (quadExpB m) = if 0 ≤ m then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR (quadExpB m)
  have hsingle := hasSum_single (f := fun k : ℤ => (falseThetaSummand k).coeff (quadExpB m)) m ?_
  · have hval : (falseThetaSummand m).coeff (quadExpB m) = if 0 ≤ m then 1 else -1 := by
      rw [coeff_falseThetaSummand]
      simp [(quadExpA_ne_quadExpB m m).symm, quadExpB_ne_quadExpC, (quadExpD_ne_quadExpB m m).symm]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_falseThetaSummand]
    have hB : quadExpB m ≠ quadExpB k := fun h => hk (quadExpB_injective h).symm
    simp [(quadExpA_ne_quadExpB k m).symm, hB, quadExpB_ne_quadExpC, (quadExpD_ne_quadExpB k m).symm]

theorem balaFalseThetaSeries_coeff_quadExpC
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) {m : ℤ} (hm : m ≠ 0) :
    balaFalseThetaSeries.coeff (quadExpC m) = if m ≤ 0 then -1 else 1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR (quadExpC m)
  have hsingle := hasSum_single (f := fun k : ℤ => (falseThetaSummand k).coeff (quadExpC m)) m ?_
  · have hval : (falseThetaSummand m).coeff (quadExpC m) = if m ≤ 0 then -1 else 1 := by
      rw [coeff_falseThetaSummand]
      have hD : quadExpC m ≠ quadExpD m := fun h => hm ((quadExpD_eq_quadExpC_iff m m).mp h.symm).2
      simp [(quadExpA_ne_quadExpC m m).symm, (quadExpB_ne_quadExpC m m).symm, hD]
      split_ifs <;> omega
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_falseThetaSummand]
    have hC : quadExpC m ≠ quadExpC k := fun h => hk (quadExpC_injective h).symm
    have hD : quadExpC m ≠ quadExpD k := fun h => hm ((quadExpD_eq_quadExpC_iff k m).mp h.symm).2
    simp [(quadExpA_ne_quadExpC k m).symm, (quadExpB_ne_quadExpC k m).symm, hC, hD]

theorem balaFalseThetaSeries_coeff_quadExpD
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) {m : ℤ} (hm : m ≠ 0) :
    balaFalseThetaSeries.coeff (quadExpD m) = if m ≤ 0 then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR (quadExpD m)
  have hsingle := hasSum_single (f := fun k : ℤ => (falseThetaSummand k).coeff (quadExpD m)) m ?_
  · have hval : (falseThetaSummand m).coeff (quadExpD m) = if m ≤ 0 then 1 else -1 := by
      rw [coeff_falseThetaSummand]
      have hC : quadExpD m ≠ quadExpC m := fun h => hm ((quadExpD_eq_quadExpC_iff m m).mp h).1
      simp [(quadExpA_ne_quadExpD m m).symm, quadExpD_ne_quadExpB, hC]
    rw [hval] at hsingle
    exact hd.unique hsingle
  · intro k hk
    rw [coeff_falseThetaSummand]
    have hC : quadExpD m ≠ quadExpC k := fun h => hm ((quadExpD_eq_quadExpC_iff m k).mp h).1
    have hD : quadExpD m ≠ quadExpD k := fun h => hk (quadExpD_injective h).symm
    simp [(quadExpA_ne_quadExpD k m).symm, quadExpD_ne_quadExpB, hC, hD]

theorem balaFalseThetaSeries_coeff_eq_zero_of_not_quad
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) {d : ℕ}
    (hA : ∀ m : ℤ, d ≠ quadExpA m) (hB : ∀ m : ℤ, d ≠ quadExpB m)
    (hC : ∀ m : ℤ, d ≠ quadExpC m) (hD : ∀ m : ℤ, d ≠ quadExpD m) :
    balaFalseThetaSeries.coeff d = 0 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR d
  have hzero : HasSum (fun m : ℤ => (falseThetaSummand m).coeff d) 0 := by
    refine hasSum_zero.congr_fun fun m => ?_
    rw [coeff_falseThetaSummand]
    simp [hA m, hB m, hC m, hD m]
  exact hd.unique hzero

theorem balaFalseThetaSeries_coeff_zero
    (hR : HasSum falseThetaSummand balaFalseThetaSeries) :
    balaFalseThetaSeries.coeff 0 = 1 := by
  have h := balaFalseThetaSeries_coeff_quadExpA hR 0
  simpa [quadExpA_zero] using h

/-- Global `{-1, 0, 1}` coefficient bound of Theorem 9 deduced from `hR`. -/
theorem bala_false_theta_bounded_coeffs_of_hasSum
    (hR : HasSum
      (fun m : ℤ =>
        (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
            (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m -
              PowerSeries.X ^ quadExpC m) +
          (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
            PowerSeries.X ^ quadExpB m)
      balaFalseThetaSeries) :
    ∀ d : ℕ,
      balaFalseThetaSeries.coeff d = -1 ∨
        balaFalseThetaSeries.coeff d = 0 ∨
        balaFalseThetaSeries.coeff d = 1 := by
  intro d
  rcases eq_or_ne d 1 with rfl | hd1
  · exact Or.inr (Or.inl (balaFalseThetaSeries_coeff_one hR))
  by_cases hA : ∃ m : ℤ, d = quadExpA m
  · rcases hA with ⟨m, rfl⟩
    rw [balaFalseThetaSeries_coeff_quadExpA hR m]; split_ifs <;> omega
  by_cases hB : ∃ m : ℤ, d = quadExpB m
  · rcases hB with ⟨m, rfl⟩
    rw [balaFalseThetaSeries_coeff_quadExpB hR m]; split_ifs <;> omega
  by_cases hC : ∃ m : ℤ, d = quadExpC m
  · rcases hC with ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpC_zero)
    rw [balaFalseThetaSeries_coeff_quadExpC hR hm0]; split_ifs <;> omega
  by_cases hD : ∃ m : ℤ, d = quadExpD m
  · rcases hD with ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpD_zero)
    rw [balaFalseThetaSeries_coeff_quadExpD hR hm0]; split_ifs <;> omega
  · push Not at hA hB hC hD
    exact Or.inr (Or.inl (balaFalseThetaSeries_coeff_eq_zero_of_not_quad hR hA hB hC hD))

/-- Peter Bala's Conjecture 5 (`bala_conjecture_5_false_theta_support`) deduced from `hS` and `hR`. -/
theorem bala_conjecture_5_false_theta_support_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries)
    (hR : HasSum
      (fun m : ℤ =>
        (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
            (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m -
              PowerSeries.X ^ quadExpC m) +
          (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
            PowerSeries.X ^ quadExpB m)
      balaFalseThetaSeries) :
    balaFalseThetaSeries.coeff 0 = 1 ∧
      balaFalseThetaSeries.coeff 1 = 0 ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaFalseThetaSeries.coeff d ≠ 0 ↔ balaPartialEulerSeries.coeff d ≠ 0) := by
  refine ⟨balaFalseThetaSeries_coeff_zero hR, balaFalseThetaSeries_coeff_one hR, fun d hd1 => ?_⟩
  rw [balaPartialEulerSeries_coeff_ne_zero_iff_quad hS d]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    exact hne (balaFalseThetaSeries_coeff_eq_zero_of_not_quad hR
      hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩)
    · rw [balaFalseThetaSeries_coeff_quadExpA hR m]; split_ifs <;> omega
    · rw [balaFalseThetaSeries_coeff_quadExpB hR m]; split_ifs <;> omega
    · have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpC_zero)
      rw [balaFalseThetaSeries_coeff_quadExpC hR hm0]; split_ifs <;> omega
    · have hm0 : m ≠ 0 := fun h => hd1 (h ▸ quadExpD_zero)
      rw [balaFalseThetaSeries_coeff_quadExpD hR hm0]; split_ifs <;> omega

/-! ### 6. Explicit Mod-8 Enumerator, Bijective Exhaustion & Uniqueness -/

/-- Explicit modulo-8 quadratic sequence matching `OEIS A377979` (`0, 0, 1, 3, 4, 6, 8, 11, 13, ...`). -/
def balaExplicitEnumerator : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    let n := (m + 1) / 8
    match (m + 1) % 8 with
    | 0 => 12 * n ^ 2 + 5 * n + 1
    | 1 => 12 * n ^ 2 + 7 * n + 1
    | 2 => 12 * n ^ 2 + 11 * n + 3
    | 3 => 12 * n ^ 2 + 13 * n + 4
    | 4 => 12 * n ^ 2 + 17 * n + 6
    | 5 => 12 * n ^ 2 + 19 * n + 8
    | 6 => 12 * n ^ 2 + 23 * n + 11
    | _ => 12 * n ^ 2 + 25 * n + 13

@[simp] theorem balaExplicitEnumerator_zero : balaExplicitEnumerator 0 = 0 := rfl
@[simp] theorem balaExplicitEnumerator_one : balaExplicitEnumerator 1 = 0 := rfl
@[simp] theorem balaExplicitEnumerator_two : balaExplicitEnumerator 2 = 1 := rfl

theorem balaExplicitEnumerator_eight_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    balaExplicitEnumerator (8 * n + 1) = 12 * n ^ 2 + 5 * n + 1 := by
  cases n with
  | zero => omega
  | succ n' =>
    change balaExplicitEnumerator ((8 * n' + 7) + 2) = _
    dsimp only [balaExplicitEnumerator]
    have hdiv : (8 * n' + 7 + 1) / 8 = n' + 1 := by omega
    have hmod : (8 * n' + 7 + 1) % 8 = 0 := by omega
    rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_two (n : ℕ) :
    balaExplicitEnumerator (8 * n + 2) = 12 * n ^ 2 + 7 * n + 1 := by
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 1) / 8 = n := by omega
  have hmod : (8 * n + 1) % 8 = 1 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_three (n : ℕ) :
    balaExplicitEnumerator (8 * n + 3) = 12 * n ^ 2 + 11 * n + 3 := by
  change balaExplicitEnumerator ((8 * n + 1) + 2) = _
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 1 + 1) / 8 = n := by omega
  have hmod : (8 * n + 1 + 1) % 8 = 2 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_four (n : ℕ) :
    balaExplicitEnumerator (8 * n + 4) = 12 * n ^ 2 + 13 * n + 4 := by
  change balaExplicitEnumerator ((8 * n + 2) + 2) = _
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 2 + 1) / 8 = n := by omega
  have hmod : (8 * n + 2 + 1) % 8 = 3 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_five (n : ℕ) :
    balaExplicitEnumerator (8 * n + 5) = 12 * n ^ 2 + 17 * n + 6 := by
  change balaExplicitEnumerator ((8 * n + 3) + 2) = _
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 3 + 1) / 8 = n := by omega
  have hmod : (8 * n + 3 + 1) % 8 = 4 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_six (n : ℕ) :
    balaExplicitEnumerator (8 * n + 6) = 12 * n ^ 2 + 19 * n + 8 := by
  change balaExplicitEnumerator ((8 * n + 4) + 2) = _
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 4 + 1) / 8 = n := by omega
  have hmod : (8 * n + 4 + 1) % 8 = 5 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_seven (n : ℕ) :
    balaExplicitEnumerator (8 * n + 7) = 12 * n ^ 2 + 23 * n + 11 := by
  change balaExplicitEnumerator ((8 * n + 5) + 2) = _
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 5 + 1) / 8 = n := by omega
  have hmod : (8 * n + 5 + 1) % 8 = 6 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_eight (n : ℕ) :
    balaExplicitEnumerator (8 * n + 8) = 12 * n ^ 2 + 25 * n + 13 := by
  change balaExplicitEnumerator ((8 * n + 6) + 2) = _
  dsimp only [balaExplicitEnumerator]
  have hdiv : (8 * n + 6 + 1) / 8 = n := by omega
  have hmod : (8 * n + 6 + 1) % 8 = 7 := by omega
  rw [hdiv, hmod]; rfl

theorem balaExplicitEnumerator_eight_mul_add_one_eq_quadExpC {n : ℕ} (hn : 1 ≤ n) :
    balaExplicitEnumerator (8 * n + 1) = quadExpC (n : ℤ) := by
  rw [balaExplicitEnumerator_eight_mul_add_one hn]
  have h : ((12 * n ^ 2 + 5 * n + 1 : ℕ) : ℤ) = (quadExpC (n : ℤ) : ℤ) := by
    rw [natCast_quadExpC]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_two_eq_quadExpD (n : ℕ) :
    balaExplicitEnumerator (8 * n + 2) = quadExpD (n : ℤ) := by
  rw [balaExplicitEnumerator_eight_mul_add_two]
  have h : ((12 * n ^ 2 + 7 * n + 1 : ℕ) : ℤ) = (quadExpD (n : ℤ) : ℤ) := by
    rw [natCast_quadExpD]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_three_eq_quadExpB (n : ℕ) :
    balaExplicitEnumerator (8 * n + 3) = quadExpB (n : ℤ) := by
  rw [balaExplicitEnumerator_eight_mul_add_three]
  have h : ((12 * n ^ 2 + 11 * n + 3 : ℕ) : ℤ) = (quadExpB (n : ℤ) : ℤ) := by
    rw [natCast_quadExpB]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_four_eq_quadExpB (n : ℕ) :
    balaExplicitEnumerator (8 * n + 4) = quadExpB (-(n : ℤ) - 1) := by
  rw [balaExplicitEnumerator_eight_mul_add_four]
  have h : ((12 * n ^ 2 + 13 * n + 4 : ℕ) : ℤ) = (quadExpB (-(n : ℤ) - 1) : ℤ) := by
    rw [natCast_quadExpB]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_five_eq_quadExpD (n : ℕ) :
    balaExplicitEnumerator (8 * n + 5) = quadExpD (-(n : ℤ) - 1) := by
  rw [balaExplicitEnumerator_eight_mul_add_five]
  have h : ((12 * n ^ 2 + 17 * n + 6 : ℕ) : ℤ) = (quadExpD (-(n : ℤ) - 1) : ℤ) := by
    rw [natCast_quadExpD]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_six_eq_quadExpC (n : ℕ) :
    balaExplicitEnumerator (8 * n + 6) = quadExpC (-(n : ℤ) - 1) := by
  rw [balaExplicitEnumerator_eight_mul_add_six]
  have h : ((12 * n ^ 2 + 19 * n + 8 : ℕ) : ℤ) = (quadExpC (-(n : ℤ) - 1) : ℤ) := by
    rw [natCast_quadExpC]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_seven_eq_quadExpA (n : ℕ) :
    balaExplicitEnumerator (8 * n + 7) = quadExpA (-(n : ℤ) - 1) := by
  rw [balaExplicitEnumerator_eight_mul_add_seven]
  have h : ((12 * n ^ 2 + 23 * n + 11 : ℕ) : ℤ) = (quadExpA (-(n : ℤ) - 1) : ℤ) := by
    rw [natCast_quadExpA]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_eight_mul_add_eight_eq_quadExpA (n : ℕ) :
    balaExplicitEnumerator (8 * n + 8) = quadExpA ((n : ℤ) + 1) := by
  rw [balaExplicitEnumerator_eight_mul_add_eight]
  have h : ((12 * n ^ 2 + 25 * n + 13 : ℕ) : ℤ) = (quadExpA ((n : ℤ) + 1) : ℤ) := by
    rw [natCast_quadExpA]; push_cast; ring
  exact Int.ofNat.inj h

theorem balaExplicitEnumerator_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    balaExplicitEnumerator k < balaExplicitEnumerator (k + 1) := by
  rcases eq_or_ne k 1 with rfl | hk1
  · decide
  · let n : ℕ := (k - 1) / 8
    have hn_def : n = (k - 1) / 8 := rfl
    rcases (by omega : (k - 1) % 8 = 0 ∨ (k - 1) % 8 = 1 ∨ (k - 1) % 8 = 2 ∨
      (k - 1) % 8 = 3 ∨ (k - 1) % 8 = 4 ∨ (k - 1) % 8 = 5 ∨
      (k - 1) % 8 = 6 ∨ (k - 1) % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr
    · have hn1 : 1 ≤ n := by omega
      rw [show k = 8 * n + 1 by omega, show 8 * n + 1 + 1 = 8 * n + 2 by omega,
        balaExplicitEnumerator_eight_mul_add_one hn1, balaExplicitEnumerator_eight_mul_add_two]
      nlinarith
    · rw [show k = 8 * n + 2 by omega, show 8 * n + 2 + 1 = 8 * n + 3 by omega,
        balaExplicitEnumerator_eight_mul_add_two, balaExplicitEnumerator_eight_mul_add_three]
      nlinarith
    · rw [show k = 8 * n + 3 by omega, show 8 * n + 3 + 1 = 8 * n + 4 by omega,
        balaExplicitEnumerator_eight_mul_add_three, balaExplicitEnumerator_eight_mul_add_four]
      nlinarith
    · rw [show k = 8 * n + 4 by omega, show 8 * n + 4 + 1 = 8 * n + 5 by omega,
        balaExplicitEnumerator_eight_mul_add_four, balaExplicitEnumerator_eight_mul_add_five]
      nlinarith
    · rw [show k = 8 * n + 5 by omega, show 8 * n + 5 + 1 = 8 * n + 6 by omega,
        balaExplicitEnumerator_eight_mul_add_five, balaExplicitEnumerator_eight_mul_add_six]
      nlinarith
    · rw [show k = 8 * n + 6 by omega, show 8 * n + 6 + 1 = 8 * n + 7 by omega,
        balaExplicitEnumerator_eight_mul_add_six, balaExplicitEnumerator_eight_mul_add_seven]
      nlinarith
    · rw [show k = 8 * n + 7 by omega, show 8 * n + 7 + 1 = 8 * n + 8 by omega,
        balaExplicitEnumerator_eight_mul_add_seven, balaExplicitEnumerator_eight_mul_add_eight]
      nlinarith
    · rw [show k = 8 * n + 8 by omega, show 8 * n + 8 + 1 = 8 * (n + 1) + 1 by omega,
        balaExplicitEnumerator_eight_mul_add_eight,
        balaExplicitEnumerator_eight_mul_add_one (by omega)]
      nlinarith

/-- Strict monotonicity of `balaExplicitEnumerator` on `{i | 1 ≤ i}`. -/
theorem balaExplicitEnumerator_strictMonoOn {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    balaExplicitEnumerator i < balaExplicitEnumerator j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact balaExplicitEnumerator_lt_succ hi
    · exact (ih hlt).trans (balaExplicitEnumerator_lt_succ (by omega))

/-- Bijective exhaustion of `{quadExpA m, quadExpB m, quadExpC m, quadExpD m}` by
`{balaExplicitEnumerator k | 1 ≤ k}`. -/
theorem exists_balaExplicitEnumerator_iff_quad (d : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ balaExplicitEnumerator k = d) ↔
      (∃ m : ℤ, d = quadExpA m) ∨ (∃ m : ℤ, d = quadExpB m) ∨
        (∃ m : ℤ, d = quadExpC m) ∨ (∃ m : ℤ, d = quadExpD m) := by
  constructor
  · rintro ⟨k, hk1, rfl⟩
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · exact Or.inl ⟨0, by decide⟩
    · let n : ℕ := (k - 1) / 8
      have hn_def : n = (k - 1) / 8 := rfl
      rcases (by omega : (k - 1) % 8 = 0 ∨ (k - 1) % 8 = 1 ∨ (k - 1) % 8 = 2 ∨
        (k - 1) % 8 = 3 ∨ (k - 1) % 8 = 4 ∨ (k - 1) % 8 = 5 ∨
        (k - 1) % 8 = 6 ∨ (k - 1) % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr
      · have hn1 : 1 ≤ n := by omega
        rw [show k = 8 * n + 1 by omega, balaExplicitEnumerator_eight_mul_add_one_eq_quadExpC hn1]
        exact Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))
      · rw [show k = 8 * n + 2 by omega, balaExplicitEnumerator_eight_mul_add_two_eq_quadExpD]
        exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
      · rw [show k = 8 * n + 3 by omega, balaExplicitEnumerator_eight_mul_add_three_eq_quadExpB]
        exact Or.inr (Or.inl ⟨n, rfl⟩)
      · rw [show k = 8 * n + 4 by omega, balaExplicitEnumerator_eight_mul_add_four_eq_quadExpB]
        exact Or.inr (Or.inl ⟨-(n : ℤ) - 1, rfl⟩)
      · rw [show k = 8 * n + 5 by omega, balaExplicitEnumerator_eight_mul_add_five_eq_quadExpD]
        exact Or.inr (Or.inr (Or.inr ⟨-(n : ℤ) - 1, rfl⟩))
      · rw [show k = 8 * n + 6 by omega, balaExplicitEnumerator_eight_mul_add_six_eq_quadExpC]
        exact Or.inr (Or.inr (Or.inl ⟨-(n : ℤ) - 1, rfl⟩))
      · rw [show k = 8 * n + 7 by omega, balaExplicitEnumerator_eight_mul_add_seven_eq_quadExpA]
        exact Or.inl ⟨-(n : ℤ) - 1, rfl⟩
      · rw [show k = 8 * n + 8 by omega, balaExplicitEnumerator_eight_mul_add_eight_eq_quadExpA]
        exact Or.inl ⟨(n : ℤ) + 1, rfl⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩)
    · rcases lt_trichotomy m 0 with hm | rfl | hm
      · let n : ℕ := (-m - 1).toNat
        have hm_eq : m = -(n : ℤ) - 1 := by
          have : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          omega
        exact ⟨8 * n + 7, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_seven_eq_quadExpA n⟩
      · exact ⟨1, le_refl 1, by decide⟩
      · let n : ℕ := (m - 1).toNat
        have hm_eq : m = (n : ℤ) + 1 := by
          have : (n : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
          omega
        exact ⟨8 * n + 8, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_eight_eq_quadExpA n⟩
    · rcases le_or_gt 0 m with hm | hm
      · let n : ℕ := m.toNat
        have hm_eq : m = (n : ℤ) := (Int.toNat_of_nonneg hm).symm
        exact ⟨8 * n + 3, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_three_eq_quadExpB n⟩
      · let n : ℕ := (-m - 1).toNat
        have hm_eq : m = -(n : ℤ) - 1 := by
          have : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          omega
        exact ⟨8 * n + 4, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_four_eq_quadExpB n⟩
    · rcases lt_trichotomy m 0 with hm | rfl | hm
      · let n : ℕ := (-m - 1).toNat
        have hm_eq : m = -(n : ℤ) - 1 := by
          have : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          omega
        exact ⟨8 * n + 6, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_six_eq_quadExpC n⟩
      · exact ⟨2, by omega, by decide⟩
      · let n : ℕ := m.toNat
        have hn1 : 1 ≤ n := by
          have : (n : ℤ) = m := Int.toNat_of_nonneg (by omega)
          omega
        have hm_eq : m = (n : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        exact ⟨8 * n + 1, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_one_eq_quadExpC hn1⟩
    · rcases le_or_gt 0 m with hm | hm
      · let n : ℕ := m.toNat
        have hm_eq : m = (n : ℤ) := (Int.toNat_of_nonneg hm).symm
        exact ⟨8 * n + 2, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_two_eq_quadExpD n⟩
      · let n : ℕ := (-m - 1).toNat
        have hm_eq : m = -(n : ℤ) - 1 := by
          have : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
          omega
        exact ⟨8 * n + 5, by omega,
          hm_eq ▸ balaExplicitEnumerator_eight_mul_add_five_eq_quadExpD n⟩

theorem isA377979Enumerator_balaExplicitEnumerator
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) :
    IsA377979Enumerator balaExplicitEnumerator :=
  ⟨rfl, fun _ _ hi hij => balaExplicitEnumerator_strictMonoOn hi hij, fun d =>
    (exists_balaExplicitEnumerator_iff_quad d).trans
      (balaPartialEulerSeries_coeff_ne_zero_iff_quad hS d).symm⟩

/-- Any two functions satisfying `IsA377979Enumerator` coincide everywhere. -/
theorem isA377979Enumerator_unique {f g : ℕ → ℕ}
    (hf : IsA377979Enumerator f) (hg : IsA377979Enumerator g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hf.1.trans hg.1.symm
    · have hn1 : 1 ≤ n := by omega
      have hfn_mem : balaPartialEulerSeries.coeff (f n) ≠ 0 :=
        (hf.2.2 (f n)).mp ⟨n, hn1, rfl⟩
      obtain ⟨m₁, hm₁_ge, hgm₁⟩ := (hg.2.2 (f n)).mpr hfn_mem
      have h_gn_le_fn : g n ≤ f n := by
        rcases lt_trichotomy m₁ n with hlt | rfl | hgt
        · have heq := ih m₁ hlt
          have hstrict := hf.2.1 m₁ n hm₁_ge hlt
          omega
        · omega
        · have hstrict := hg.2.1 n m₁ hn1 hgt
          omega
      have hgn_mem : balaPartialEulerSeries.coeff (g n) ≠ 0 :=
        (hg.2.2 (g n)).mp ⟨n, hn1, rfl⟩
      obtain ⟨m₂, hm₂_ge, hfm₂⟩ := (hf.2.2 (g n)).mpr hgn_mem
      have h_fn_le_gn : f n ≤ g n := by
        rcases lt_trichotomy m₂ n with hlt | rfl | hgt
        · have heq := ih m₂ hlt
          have hstrict := hg.2.1 m₂ n hm₂_ge hlt
          omega
        · omega
        · have hstrict := hf.2.1 n m₂ hn1 hgt
          omega
      omega

/-- Unique existence of the `OEIS A377979` enumerator (left conjunct of Theorem 2) from `hS`. -/
theorem enumerator_exists_unique_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    ∃! f : ℕ → ℕ, IsA377979Enumerator f :=
  ⟨balaExplicitEnumerator, isA377979Enumerator_balaExplicitEnumerator hS,
    fun _ hf => isA377979Enumerator_unique hf (isA377979Enumerator_balaExplicitEnumerator hS)⟩

theorem isA377979Enumerator_a_of_hasSum
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) :
    IsA377979Enumerator a :=
  (show a = Classical.epsilon IsA377979Enumerator from rfl) ▸
    Classical.epsilon_spec ⟨balaExplicitEnumerator, isA377979Enumerator_balaExplicitEnumerator hS⟩

/-- Canonical sequence `a` coincides identically with `balaExplicitEnumerator` given `hS`. -/
theorem a_eq_balaExplicitEnumerator_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    a = balaExplicitEnumerator :=
  isA377979Enumerator_unique
    (isA377979Enumerator_a_of_hasSum hS)
    (isA377979Enumerator_balaExplicitEnumerator hS)

/-! ### 7. Conjectures 2, 3, 4 & Theorem 9 Alternating Signs -/

/-- Peter Bala's Conjecture 3 (`bala_conjecture_3_quasi_polynomial`) deduced from `hS`. -/
theorem bala_conjecture_3_quasi_polynomial_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    (∀ n : ℕ, 1 ≤ n → a (8 * n + 1) = 12 * n ^ 2 + 5 * n + 1) ∧
      (∀ n : ℕ,
        a (8 * n + 2) = 12 * n ^ 2 + 7 * n + 1 ∧
        a (8 * n + 3) = 12 * n ^ 2 + 11 * n + 3 ∧
        a (8 * n + 4) = 12 * n ^ 2 + 13 * n + 4 ∧
        a (8 * n + 5) = 12 * n ^ 2 + 17 * n + 6 ∧
        a (8 * n + 6) = 12 * n ^ 2 + 19 * n + 8 ∧
        a (8 * n + 7) = 12 * n ^ 2 + 23 * n + 11 ∧
        a (8 * n + 8) = 12 * n ^ 2 + 25 * n + 13) := by
  rw [a_eq_balaExplicitEnumerator_of_hasSum hS]
  exact ⟨fun n hn => balaExplicitEnumerator_eight_mul_add_one hn, fun n =>
    ⟨balaExplicitEnumerator_eight_mul_add_two n,
      balaExplicitEnumerator_eight_mul_add_three n,
      balaExplicitEnumerator_eight_mul_add_four n,
      balaExplicitEnumerator_eight_mul_add_five n,
      balaExplicitEnumerator_eight_mul_add_six n,
      balaExplicitEnumerator_eight_mul_add_seven n,
      balaExplicitEnumerator_eight_mul_add_eight n⟩⟩

/-- Peter Bala's Conjecture 2 (`bala_conjecture_2_sign_cycle`) deduced from `hS`. -/
theorem bala_conjecture_2_sign_cycle_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries)
    (n : ℕ) (hn : 3 ≤ n) :
    balaPartialEulerSeries.coeff (a n) =
      if ((n - 3) / 2) % 2 = 0 then 1 else -1 := by
  rw [a_eq_balaExplicitEnumerator_of_hasSum hS]
  let q : ℕ := (n - 3) / 8
  have hq_def : q = (n - 3) / 8 := rfl
  rcases (by omega : (n - 3) % 8 = 0 ∨ (n - 3) % 8 = 1 ∨ (n - 3) % 8 = 2 ∨
    (n - 3) % 8 = 3 ∨ (n - 3) % 8 = 4 ∨ (n - 3) % 8 = 5 ∨
    (n - 3) % 8 = 6 ∨ (n - 3) % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr
  · rw [show n = 8 * q + 3 by omega, balaExplicitEnumerator_eight_mul_add_three_eq_quadExpB,
      balaPartialEulerSeries_coeff_quadExpB hS, ite_eq_left (by omega)]
  · rw [show n = 8 * q + 4 by omega, balaExplicitEnumerator_eight_mul_add_four_eq_quadExpB,
      balaPartialEulerSeries_coeff_quadExpB hS, ite_eq_left (by omega)]
  · rw [show n = 8 * q + 5 by omega, balaExplicitEnumerator_eight_mul_add_five_eq_quadExpD,
      balaPartialEulerSeries_coeff_quadExpD hS (by omega), ite_eq_right (by omega)]
  · rw [show n = 8 * q + 6 by omega, balaExplicitEnumerator_eight_mul_add_six_eq_quadExpC,
      balaPartialEulerSeries_coeff_quadExpC hS (by omega), ite_eq_right (by omega)]
  · rw [show n = 8 * q + 7 by omega, balaExplicitEnumerator_eight_mul_add_seven_eq_quadExpA,
      balaPartialEulerSeries_coeff_quadExpA hS, ite_eq_left (by omega)]
  · rw [show n = 8 * q + 8 by omega, balaExplicitEnumerator_eight_mul_add_eight_eq_quadExpA,
      balaPartialEulerSeries_coeff_quadExpA hS, ite_eq_left (by omega)]
  · rw [show n = 8 * (q + 1) + 1 by omega,
      balaExplicitEnumerator_eight_mul_add_one_eq_quadExpC (by omega),
      balaPartialEulerSeries_coeff_quadExpC hS (by omega), ite_eq_right (by omega)]
  · rw [show n = 8 * (q + 1) + 2 by omega,
      balaExplicitEnumerator_eight_mul_add_two_eq_quadExpD,
      balaPartialEulerSeries_coeff_quadExpD hS (by omega), ite_eq_right (by omega)]

/-- Strict `+ - + -` sign alternation of `balaFalseThetaSeries` (middle conjunct of Theorem 9). -/
theorem bala_false_theta_alternating_signs_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries)
    (hR : HasSum
      (fun m : ℤ =>
        (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
            (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m -
              PowerSeries.X ^ quadExpC m) +
          (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
            PowerSeries.X ^ quadExpB m)
      balaFalseThetaSeries) :
    ∀ n : ℕ, 3 ≤ n →
      balaFalseThetaSeries.coeff (a n) = if (n - 3) % 2 = 0 then 1 else -1 := by
  intro n hn
  rw [a_eq_balaExplicitEnumerator_of_hasSum hS]
  let q : ℕ := (n - 3) / 8
  have hq_def : q = (n - 3) / 8 := rfl
  rcases (by omega : (n - 3) % 8 = 0 ∨ (n - 3) % 8 = 1 ∨ (n - 3) % 8 = 2 ∨
    (n - 3) % 8 = 3 ∨ (n - 3) % 8 = 4 ∨ (n - 3) % 8 = 5 ∨
    (n - 3) % 8 = 6 ∨ (n - 3) % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr
  · rw [show n = 8 * q + 3 by omega, balaExplicitEnumerator_eight_mul_add_three_eq_quadExpB,
      balaFalseThetaSeries_coeff_quadExpB hR, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [show n = 8 * q + 4 by omega, balaExplicitEnumerator_eight_mul_add_four_eq_quadExpB,
      balaFalseThetaSeries_coeff_quadExpB hR, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [show n = 8 * q + 5 by omega, balaExplicitEnumerator_eight_mul_add_five_eq_quadExpD,
      balaFalseThetaSeries_coeff_quadExpD hR (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
  · rw [show n = 8 * q + 6 by omega, balaExplicitEnumerator_eight_mul_add_six_eq_quadExpC,
      balaFalseThetaSeries_coeff_quadExpC hR (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
  · rw [show n = 8 * q + 7 by omega, balaExplicitEnumerator_eight_mul_add_seven_eq_quadExpA,
      balaFalseThetaSeries_coeff_quadExpA hR, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [show n = 8 * q + 8 by omega, balaExplicitEnumerator_eight_mul_add_eight_eq_quadExpA,
      balaFalseThetaSeries_coeff_quadExpA hR, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [show n = 8 * (q + 1) + 1 by omega,
      balaExplicitEnumerator_eight_mul_add_one_eq_quadExpC (by omega),
      balaFalseThetaSeries_coeff_quadExpC hR (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rw [show n = 8 * (q + 1) + 2 by omega,
      balaExplicitEnumerator_eight_mul_add_two_eq_quadExpD,
      balaFalseThetaSeries_coeff_quadExpD hR (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- Full Theorem 9 (`bala_false_theta_exact_coeffs_and_alternating_signs`) deduced from `hS` and `hR`. -/
theorem bala_false_theta_exact_coeffs_and_alternating_signs_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries)
    (hR : HasSum
      (fun m : ℤ =>
        (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
            (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m -
              PowerSeries.X ^ quadExpC m) +
          (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
            PowerSeries.X ^ quadExpB m)
      balaFalseThetaSeries) :
    (∀ d : ℕ,
      balaFalseThetaSeries.coeff d = -1 ∨
        balaFalseThetaSeries.coeff d = 0 ∨
        balaFalseThetaSeries.coeff d = 1) ∧
      (∀ n : ℕ, 3 ≤ n →
        balaFalseThetaSeries.coeff (a n) = if (n - 3) % 2 = 0 then 1 else -1) ∧
      HasSum
        (fun m : ℤ =>
          (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
              (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m -
                PowerSeries.X ^ quadExpC m) +
            (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
              PowerSeries.X ^ quadExpB m)
        balaFalseThetaSeries :=
  ⟨bala_false_theta_bounded_coeffs_of_hasSum hR,
    bala_false_theta_alternating_signs_of_hasSum hS hR, hR⟩

/-! ### 8. Conjecture 4 — Rational Ordinary Generating Function -/

theorem isUnit_ogfDenom : IsUnit ogfDenom := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [ogfDenom]

private def ogfLhsCoeff (p : ℕ → ℕ) (k : ℕ) : ℤ :=
  (p k : ℤ) -
    (if 1 ≤ k then (p (k - 1) : ℤ) else 0) -
    2 * (if 2 ≤ k then (p (k - 2) : ℤ) else 0) +
    2 * (if 3 ≤ k then (p (k - 3) : ℤ) else 0) +
    2 * (if 4 ≤ k then (p (k - 4) : ℤ) else 0) -
    2 * (if 5 ≤ k then (p (k - 5) : ℤ) else 0) -
    2 * (if 6 ≤ k then (p (k - 6) : ℤ) else 0) +
    2 * (if 7 ≤ k then (p (k - 7) : ℤ) else 0) +
    (if 8 ≤ k then (p (k - 8) : ℤ) else 0) -
    (if 9 ≤ k then (p (k - 9) : ℤ) else 0)

private def ogfRhsCoeff (k : ℕ) : ℤ :=
  (if k = 10 then 1 else 0) -
    (if k = 9 then 1 else 0) -
    2 * (if k = 8 then 1 else 0) +
    3 * (if k = 7 then 1 else 0) +
    2 * (if k = 6 then 1 else 0) -
    2 * (if k = 5 then 1 else 0) -
    (if k = 4 then 1 else 0) +
    2 * (if k = 3 then 1 else 0) +
    (if k = 2 then 1 else 0)

private theorem coeff_two_mul_int (g : PowerSeries ℤ) (k : ℕ) :
    (2 * g).coeff k = 2 * g.coeff k := by
  have h : (2 : PowerSeries ℤ) * g = g + g := two_mul g
  rw [h, map_add]
  ring

private theorem coeff_three_mul_int (g : PowerSeries ℤ) (k : ℕ) :
    (3 * g).coeff k = 3 * g.coeff k := by
  have h : (3 : PowerSeries ℤ) * g = g + g + g := by ring
  rw [h, map_add, map_add]
  ring

private theorem coeff_exponentOgfSeries_mul_ogfDenom (k : ℕ) :
    (exponentOgfSeries * ogfDenom).coeff k = ogfLhsCoeff a k := by
  have hexp : exponentOgfSeries * ogfDenom =
      exponentOgfSeries -
        PowerSeries.X ^ 1 * exponentOgfSeries -
        2 * (PowerSeries.X ^ 2 * exponentOgfSeries) +
        2 * (PowerSeries.X ^ 3 * exponentOgfSeries) +
        2 * (PowerSeries.X ^ 4 * exponentOgfSeries) -
        2 * (PowerSeries.X ^ 5 * exponentOgfSeries) -
        2 * (PowerSeries.X ^ 6 * exponentOgfSeries) +
        2 * (PowerSeries.X ^ 7 * exponentOgfSeries) +
        PowerSeries.X ^ 8 * exponentOgfSeries -
        PowerSeries.X ^ 9 * exponentOgfSeries := by
    unfold ogfDenom
    ring
  rw [hexp]
  simp only [map_sub, map_add, coeff_two_mul_int, PowerSeries.coeff_X_pow_mul',
    exponentOgfSeries, PowerSeries.coeff_mk]
  rfl

private theorem coeff_ogfNumer_eq_ogfRhsCoeff (k : ℕ) :
    ogfNumer.coeff k = ogfRhsCoeff k := by
  have hexp : ogfNumer =
      PowerSeries.X ^ 10 -
        PowerSeries.X ^ 9 -
        2 * PowerSeries.X ^ 8 +
        3 * PowerSeries.X ^ 7 +
        2 * PowerSeries.X ^ 6 -
        2 * PowerSeries.X ^ 5 -
        PowerSeries.X ^ 4 +
        2 * PowerSeries.X ^ 3 +
        PowerSeries.X ^ 2 := by
    unfold ogfNumer
    ring
  rw [hexp]
  simp only [map_sub, map_add, coeff_two_mul_int, coeff_three_mul_int, PowerSeries.coeff_X_pow]
  rfl

private theorem ogfLhsCoeff_eq_ogfRhsCoeff_lt_11 :
    ∀ k ∈ Finset.range 11,
      ogfLhsCoeff balaExplicitEnumerator k = ogfRhsCoeff k := by decide

private theorem ogfLhsCoeff_eq_ogfRhsCoeff (k : ℕ) :
    ogfLhsCoeff balaExplicitEnumerator k = ogfRhsCoeff k := by
  rcases lt_or_ge k 11 with hlt | hge
  · exact ogfLhsCoeff_eq_ogfRhsCoeff_lt_11 k (Finset.mem_range.mpr hlt)
  · have hrhs : ogfRhsCoeff k = 0 := by
      unfold ogfRhsCoeff
      split_ifs <;> omega
    rw [hrhs]
    unfold ogfLhsCoeff
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    let q : ℕ := (k - 11) / 8
    have hq_def : q = (k - 11) / 8 := rfl
    rcases (by omega : (k - 11) % 8 = 0 ∨ (k - 11) % 8 = 1 ∨ (k - 11) % 8 = 2 ∨
      (k - 11) % 8 = 3 ∨ (k - 11) % 8 = 4 ∨ (k - 11) % 8 = 5 ∨
      (k - 11) % 8 = 6 ∨ (k - 11) % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr
    · rw [show k - 9 = 8 * q + 2 by omega, show k - 8 = 8 * q + 3 by omega,
        show k - 7 = 8 * q + 4 by omega, show k - 6 = 8 * q + 5 by omega,
        show k - 5 = 8 * q + 6 by omega, show k - 4 = 8 * q + 7 by omega,
        show k - 3 = 8 * q + 8 by omega, show k - 2 = 8 * (q + 1) + 1 by omega,
        show k - 1 = 8 * (q + 1) + 2 by omega, show k = 8 * (q + 1) + 3 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * q + 3 by omega, show k - 8 = 8 * q + 4 by omega,
        show k - 7 = 8 * q + 5 by omega, show k - 6 = 8 * q + 6 by omega,
        show k - 5 = 8 * q + 7 by omega, show k - 4 = 8 * q + 8 by omega,
        show k - 3 = 8 * (q + 1) + 1 by omega, show k - 2 = 8 * (q + 1) + 2 by omega,
        show k - 1 = 8 * (q + 1) + 3 by omega, show k = 8 * (q + 1) + 4 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * q + 4 by omega, show k - 8 = 8 * q + 5 by omega,
        show k - 7 = 8 * q + 6 by omega, show k - 6 = 8 * q + 7 by omega,
        show k - 5 = 8 * q + 8 by omega, show k - 4 = 8 * (q + 1) + 1 by omega,
        show k - 3 = 8 * (q + 1) + 2 by omega, show k - 2 = 8 * (q + 1) + 3 by omega,
        show k - 1 = 8 * (q + 1) + 4 by omega, show k = 8 * (q + 1) + 5 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * q + 5 by omega, show k - 8 = 8 * q + 6 by omega,
        show k - 7 = 8 * q + 7 by omega, show k - 6 = 8 * q + 8 by omega,
        show k - 5 = 8 * (q + 1) + 1 by omega, show k - 4 = 8 * (q + 1) + 2 by omega,
        show k - 3 = 8 * (q + 1) + 3 by omega, show k - 2 = 8 * (q + 1) + 4 by omega,
        show k - 1 = 8 * (q + 1) + 5 by omega, show k = 8 * (q + 1) + 6 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * q + 6 by omega, show k - 8 = 8 * q + 7 by omega,
        show k - 7 = 8 * q + 8 by omega, show k - 6 = 8 * (q + 1) + 1 by omega,
        show k - 5 = 8 * (q + 1) + 2 by omega, show k - 4 = 8 * (q + 1) + 3 by omega,
        show k - 3 = 8 * (q + 1) + 4 by omega, show k - 2 = 8 * (q + 1) + 5 by omega,
        show k - 1 = 8 * (q + 1) + 6 by omega, show k = 8 * (q + 1) + 7 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * q + 7 by omega, show k - 8 = 8 * q + 8 by omega,
        show k - 7 = 8 * (q + 1) + 1 by omega, show k - 6 = 8 * (q + 1) + 2 by omega,
        show k - 5 = 8 * (q + 1) + 3 by omega, show k - 4 = 8 * (q + 1) + 4 by omega,
        show k - 3 = 8 * (q + 1) + 5 by omega, show k - 2 = 8 * (q + 1) + 6 by omega,
        show k - 1 = 8 * (q + 1) + 7 by omega, show k = 8 * (q + 1) + 8 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * q + 8 by omega, show k - 8 = 8 * (q + 1) + 1 by omega,
        show k - 7 = 8 * (q + 1) + 2 by omega, show k - 6 = 8 * (q + 1) + 3 by omega,
        show k - 5 = 8 * (q + 1) + 4 by omega, show k - 4 = 8 * (q + 1) + 5 by omega,
        show k - 3 = 8 * (q + 1) + 6 by omega, show k - 2 = 8 * (q + 1) + 7 by omega,
        show k - 1 = 8 * (q + 1) + 8 by omega, show k = 8 * (q + 2) + 1 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega),
        balaExplicitEnumerator_eight_mul_add_one (n := q + 2) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring
    · rw [show k - 9 = 8 * (q + 1) + 1 by omega, show k - 8 = 8 * (q + 1) + 2 by omega,
        show k - 7 = 8 * (q + 1) + 3 by omega, show k - 6 = 8 * (q + 1) + 4 by omega,
        show k - 5 = 8 * (q + 1) + 5 by omega, show k - 4 = 8 * (q + 1) + 6 by omega,
        show k - 3 = 8 * (q + 1) + 7 by omega, show k - 2 = 8 * (q + 1) + 8 by omega,
        show k - 1 = 8 * (q + 2) + 1 by omega, show k = 8 * (q + 2) + 2 by omega,
        balaExplicitEnumerator_eight_mul_add_one (n := q + 1) (by omega),
        balaExplicitEnumerator_eight_mul_add_one (n := q + 2) (by omega)]
      simp only [balaExplicitEnumerator_eight_mul_add_two,
        balaExplicitEnumerator_eight_mul_add_three,
        balaExplicitEnumerator_eight_mul_add_four,
        balaExplicitEnumerator_eight_mul_add_five,
        balaExplicitEnumerator_eight_mul_add_six,
        balaExplicitEnumerator_eight_mul_add_seven,
        balaExplicitEnumerator_eight_mul_add_eight]
      push_cast; ring

theorem exponentOgfSeries_mul_ogfDenom_of_hasSum
    (hS : HasSum partialEulerSummand balaPartialEulerSeries) :
    exponentOgfSeries * ogfDenom = ogfNumer := by
  ext k
  rw [coeff_exponentOgfSeries_mul_ogfDenom, a_eq_balaExplicitEnumerator_of_hasSum hS,
    coeff_ogfNumer_eq_ogfRhsCoeff]
  exact ogfLhsCoeff_eq_ogfRhsCoeff k

/-- Peter Bala's Conjecture 4 (`bala_conjecture_4_rational_ogf`) deduced from `hS`. -/
theorem bala_conjecture_4_rational_ogf_of_hasSum
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    IsUnit ogfDenom ∧
      exponentOgfSeries * ogfDenom = ogfNumer ∧
      ∀ u : (PowerSeries ℤ)ˣ, (u : PowerSeries ℤ) = ogfDenom →
        exponentOgfSeries = ogfNumer * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have hmul := exponentOgfSeries_mul_ogfDenom_of_hasSum hS
  refine ⟨isUnit_ogfDenom, hmul, fun u hu => ?_⟩
  calc exponentOgfSeries
      = exponentOgfSeries * ((u : PowerSeries ℤ) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := by
        rw [Units.mul_inv, mul_one]
    _ = (exponentOgfSeries * ogfDenom) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
        rw [← mul_assoc, hu]
    _ = ogfNumer * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
        rw [hmul]

end OeisA377979
