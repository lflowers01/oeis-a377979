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

public import A377979.Mod48Quadratics

/-!
# Kernel-Checked Prefix, Gap & Boundary Sharpness Audit (`OEIS A377979`)

Importing `A377979.Mod48Quadratics`, this module establishes:
1. Kernel-checked (`decide`) prefix locks on `balaExplicitEnumerator` (`0..18`) and the four
   quadratic forms `quadExpA..quadExpD` (`-3..3`).
2. Gap-vanishing lemmas certifying `balaPartialEulerSeries.coeff d = 0` and
   `balaFalseThetaSeries.coeff d = 0` whenever `balaExplicitEnumerator k < d < balaExplicitEnumerator (k + 1)`.
3. Ready-to-apply `bala_a377979_initial_values_of_hasSum` matching Theorem 12
   (`bala_a377979_initial_values`) from the bilateral `HasSum` hypotheses `hS` and `hR`.
4. Sharpness witnesses locking the `d ≠ 1` boundary in Conjectures 1 and 5 and the `1 ≤ n`
   guard in `a (8 * n + 1)` of Conjecture 3.
-/

@[expose] public section

namespace OeisA377979

open scoped PowerSeries.WithPiTopology

/-! ### 1. Computable Kernel-Checked Prefix Locks -/

/-- Kernel-checked `OEIS A377979` prefix values (`0..18`) on `balaExplicitEnumerator`. -/
theorem audit_balaExplicitEnumerator_prefix :
    balaExplicitEnumerator 0 = 0 ∧
      balaExplicitEnumerator 1 = 0 ∧
      balaExplicitEnumerator 2 = 1 ∧
      balaExplicitEnumerator 3 = 3 ∧
      balaExplicitEnumerator 4 = 4 ∧
      balaExplicitEnumerator 5 = 6 ∧
      balaExplicitEnumerator 6 = 8 ∧
      balaExplicitEnumerator 7 = 11 ∧
      balaExplicitEnumerator 8 = 13 ∧
      balaExplicitEnumerator 9 = 18 ∧
      balaExplicitEnumerator 10 = 20 ∧
      balaExplicitEnumerator 11 = 26 ∧
      balaExplicitEnumerator 12 = 29 ∧
      balaExplicitEnumerator 13 = 35 ∧
      balaExplicitEnumerator 14 = 39 ∧
      balaExplicitEnumerator 15 = 46 ∧
      balaExplicitEnumerator 16 = 50 ∧
      balaExplicitEnumerator 17 = 59 ∧
      balaExplicitEnumerator 18 = 63 := by decide

/-- Kernel-checked sample table of `quadExpA..quadExpD` across `-3..3`. -/
theorem audit_quadExp_values :
    (quadExpA (-3) = 105 ∧ quadExpA (-2) = 46 ∧ quadExpA (-1) = 11 ∧
      quadExpA 0 = 0 ∧ quadExpA 1 = 13 ∧ quadExpA 2 = 50 ∧ quadExpA 3 = 111) ∧
    (quadExpB (-3) = 78 ∧ quadExpB (-2) = 29 ∧ quadExpB (-1) = 4 ∧
      quadExpB 0 = 3 ∧ quadExpB 1 = 26 ∧ quadExpB 2 = 73 ∧ quadExpB 3 = 144) ∧
    (quadExpC (-3) = 94 ∧ quadExpC (-2) = 39 ∧ quadExpC (-1) = 8 ∧
      quadExpC 0 = 1 ∧ quadExpC 1 = 18 ∧ quadExpC 2 = 59 ∧ quadExpC 3 = 124) ∧
    (quadExpD (-3) = 88 ∧ quadExpD (-2) = 35 ∧ quadExpD (-1) = 6 ∧
      quadExpD 0 = 1 ∧ quadExpD 1 = 20 ∧ quadExpD 2 = 63 ∧ quadExpD 3 = 130) := by decide

/-! ### 2. Gap-Vanishing Helpers & Theorem 12 (`bala_a377979_initial_values_of_hasSum`) -/

/-- Any degree `d` strictly between consecutive terms `balaExplicitEnumerator k` and
`balaExplicitEnumerator (k + 1)` (`1 ≤ k`) has zero coefficient in `balaPartialEulerSeries`. -/
theorem balaPartialEulerSeries_coeff_eq_zero_of_gap
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries)
    {k d : ℕ} (hk : 1 ≤ k)
    (hlo : balaExplicitEnumerator k < d)
    (hhi : d < balaExplicitEnumerator (k + 1)) :
    balaPartialEulerSeries.coeff d = 0 := by
  have henum := isA377979Enumerator_balaExplicitEnumerator hS
  by_contra hne
  obtain ⟨n, hn1, hfn⟩ := (henum.2.2 d).mpr hne
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · have hmono := balaExplicitEnumerator_strictMonoOn hn1 hlt
    omega
  · omega
  · have hk1_le : k + 1 ≤ n := hgt
    rcases Nat.eq_or_lt_of_le hk1_le with heq | hgt'
    · rw [← heq] at hfn
      omega
    · have hmono := balaExplicitEnumerator_strictMonoOn (by omega : 1 ≤ k + 1) hgt'
      omega

/-- Any degree `d ≠ 1` strictly between consecutive terms `balaExplicitEnumerator k` and
`balaExplicitEnumerator (k + 1)` (`1 ≤ k`) has zero coefficient in `balaFalseThetaSeries`. -/
theorem balaFalseThetaSeries_coeff_eq_zero_of_gap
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
      balaFalseThetaSeries)
    {k d : ℕ} (hk : 1 ≤ k) (hd1 : d ≠ 1)
    (hlo : balaExplicitEnumerator k < d)
    (hhi : d < balaExplicitEnumerator (k + 1)) :
    balaFalseThetaSeries.coeff d = 0 := by
  have hS0 := balaPartialEulerSeries_coeff_eq_zero_of_gap hS hk hlo hhi
  have hsupp := (bala_conjecture_5_false_theta_support_of_hasSum hS hR).2.2 d hd1
  by_contra hR_ne
  exact (hsupp.mp hR_ne) hS0

/-- Ready-to-apply helper discharging Theorem 12 (`bala_a377979_initial_values`) directly from
the bilateral quadratic `HasSum` decompositions `hS` and `hR`. -/
theorem bala_a377979_initial_values_of_hasSum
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
    (a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧
      a 6 = 8 ∧ a 7 = 11 ∧ a 8 = 13 ∧ a 9 = 18 ∧ a 10 = 20) ∧
    (balaPartialEulerSeries.coeff 0 = 1 ∧ balaPartialEulerSeries.coeff 1 = -2 ∧
      balaPartialEulerSeries.coeff 2 = 0 ∧ balaPartialEulerSeries.coeff 3 = 1 ∧
      balaPartialEulerSeries.coeff 4 = 1 ∧ balaPartialEulerSeries.coeff 6 = -1) ∧
    (balaFalseThetaSeries.coeff 0 = 1 ∧ balaFalseThetaSeries.coeff 1 = 0 ∧
      balaFalseThetaSeries.coeff 2 = 0 ∧ balaFalseThetaSeries.coeff 3 = 1 ∧
      balaFalseThetaSeries.coeff 4 = -1 ∧ balaFalseThetaSeries.coeff 6 = 1) := by
  have ha_eq := a_eq_balaExplicitEnumerator_of_hasSum hS
  have ha_vals :
      a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧
        a 6 = 8 ∧ a 7 = 11 ∧ a 8 = 13 ∧ a 9 = 18 ∧ a 10 = 20 := by
    rw [ha_eq]; decide
  have ha3 : a 3 = 3 := ha_vals.2.2.1
  have ha4 : a 4 = 4 := ha_vals.2.2.2.1
  have ha5 : a 5 = 6 := ha_vals.2.2.2.2.1
  have hS0 : balaPartialEulerSeries.coeff 0 = 1 := by
    have h := balaPartialEulerSeries_coeff_quadExpA hS 0
    rwa [quadExpA_zero] at h
  have hS1 : balaPartialEulerSeries.coeff 1 = -2 := balaPartialEulerSeries_coeff_one hS
  have hS2 : balaPartialEulerSeries.coeff 2 = 0 :=
    balaPartialEulerSeries_coeff_eq_zero_of_gap hS (k := 2) (by omega) (by decide) (by decide)
  have hS3 : balaPartialEulerSeries.coeff 3 = 1 := by
    have h := bala_conjecture_2_sign_cycle_of_hasSum hS 3 (by omega)
    rw [ha3] at h
    exact h.trans (by decide)
  have hS4 : balaPartialEulerSeries.coeff 4 = 1 := by
    have h := bala_conjecture_2_sign_cycle_of_hasSum hS 4 (by omega)
    rw [ha4] at h
    exact h.trans (by decide)
  have hS6 : balaPartialEulerSeries.coeff 6 = -1 := by
    have h := bala_conjecture_2_sign_cycle_of_hasSum hS 5 (by omega)
    rw [ha5] at h
    exact h.trans (by decide)
  have hR0 : balaFalseThetaSeries.coeff 0 = 1 := balaFalseThetaSeries_coeff_zero hR
  have hR1 : balaFalseThetaSeries.coeff 1 = 0 := balaFalseThetaSeries_coeff_one hR
  have hR2 : balaFalseThetaSeries.coeff 2 = 0 :=
    balaFalseThetaSeries_coeff_eq_zero_of_gap hS hR (k := 2) (by omega) (by omega)
      (by decide) (by decide)
  have hR_alt := bala_false_theta_alternating_signs_of_hasSum hS hR
  have hR3 : balaFalseThetaSeries.coeff 3 = 1 := by
    have h := hR_alt 3 (by omega)
    rw [ha3] at h
    exact h.trans (by decide)
  have hR4 : balaFalseThetaSeries.coeff 4 = -1 := by
    have h := hR_alt 4 (by omega)
    rw [ha4] at h
    exact h.trans (by decide)
  have hR6 : balaFalseThetaSeries.coeff 6 = 1 := by
    have h := hR_alt 5 (by omega)
    rw [ha5] at h
    exact h.trans (by decide)
  exact ⟨ha_vals, ⟨hS0, hS1, hS2, hS3, hS4, hS6⟩, ⟨hR0, hR1, hR2, hR3, hR4, hR6⟩⟩

/-! ### 3. Boundary Sharpness Witnesses -/

/-- Guard sharpness in Conjecture 3: at `n = 0`, `a (8 * 0 + 1) = 0 ≠ 1 = 12 * 0 ^ 2 + 5 * 0 + 1`. -/
theorem a_eight_mul_zero_add_one_ne_quasi
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    a (8 * 0 + 1) ≠ 12 * 0 ^ 2 + 5 * 0 + 1 := by
  rw [a_eq_balaExplicitEnumerator_of_hasSum hS]
  decide

/-- Exception sharpness in Conjecture 1: at `d = 1`, `balaPartialEulerSeries.coeff 1 = -2`
lies outside `{-1, 0, 1}`. -/
theorem balaPartialEulerSeries_coeff_one_not_in_unit_range
    (hS : HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries) :
    ¬(balaPartialEulerSeries.coeff 1 = -1 ∨
      balaPartialEulerSeries.coeff 1 = 0 ∨
      balaPartialEulerSeries.coeff 1 = 1) := by
  rw [balaPartialEulerSeries_coeff_one hS]
  omega

/-- Support-exception sharpness in Conjecture 5: at `d = 1`, `balaFalseThetaSeries.coeff 1 = 0`
whereas `balaPartialEulerSeries.coeff 1 = -2 ≠ 0`. -/
theorem false_theta_support_mismatch_at_one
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
    ¬(balaFalseThetaSeries.coeff 1 ≠ 0 ↔ balaPartialEulerSeries.coeff 1 ≠ 0) := by
  rw [balaFalseThetaSeries_coeff_one hR, balaPartialEulerSeries_coeff_one hS]
  omega

end OeisA377979
