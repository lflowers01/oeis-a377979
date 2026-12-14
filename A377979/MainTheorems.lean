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

public import A377979.PartialEuler
public import A377979.Mod48Quadratics
public import A377979.FalseTheta
public import A377979.Audit

/-!
# Main Target Theorem Assembly (`OEIS A377979`)

Combines the bilateral modulo-48 partial-Euler decomposition (`A377979.PartialEuler`), the
quadratic discriminant and modulo-8 enumerator arithmetic (`A377979.Mod48Quadratics`), the
unit-only `PowerSeries ℤ` false-theta decompositions (`A377979.FalseTheta`), and the prefix and
gap-vanishing checks (`A377979.Audit`) to discharge all 12 target declarations of `Challenge.lean`.
-/

@[expose] public section

namespace OeisA377979

open scoped PowerSeries.WithPiTopology

/-- 2. Single-valued existence of the 1-based OEIS A377979 enumerator `a` and of `R_{a, ε}(q) ∈ ℤ⟦q⟧`
for every `a ≥ 1` and `ε : ℕ`. -/
theorem enumerator_and_false_theta_exists_unique :
    (∃! f : ℕ → ℕ, IsA377979Enumerator f) ∧
      ∀ a_step eps : ℕ, 1 ≤ a_step →
        ∃! R : PowerSeries ℤ, IsBalaFalseThetaParamSeries a_step eps R :=
  ⟨enumerator_exists_unique_of_hasSum bala_partial_euler_bilateral_theta_hasSum,
    false_theta_param_exists_unique⟩

/-- 3. Peter Bala's Conjecture 1 on OEIS A377979 (Dec 16, 2024): `[q^1] S(q) = -2`, and for every
`d ≠ 1`, `[q^d] S(q) ∈ {-1, 0, 1}`. -/
theorem bala_conjecture_1_bounded_coeffs :
    balaPartialEulerSeries.coeff 1 = -2 ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaPartialEulerSeries.coeff d = -1 ∨
          balaPartialEulerSeries.coeff d = 0 ∨
          balaPartialEulerSeries.coeff d = 1) :=
  bala_conjecture_1_bounded_coeffs_of_hasSum bala_partial_euler_bilateral_theta_hasSum

/-- 4. Peter Bala's Conjecture 2 on OEIS A377979 (Dec 16, 2024): starting at `q^3` (`n ≥ 3`),
the nonzero coefficients follow the sign pattern `+ + - - + + - - ...`. -/
theorem bala_conjecture_2_sign_cycle (n : ℕ) (hn : 3 ≤ n) :
    balaPartialEulerSeries.coeff (a n) =
      if ((n - 3) / 2) % 2 = 0 then 1 else -1 :=
  bala_conjecture_2_sign_cycle_of_hasSum bala_partial_euler_bilateral_theta_hasSum n hn

/-- 5. Peter Bala's Conjecture 3 on OEIS A377979 (Dec 16, 2024): all eight modulo-8 quadratic
formulas (eventually period-8 quasi-polynomial: `1 ≤ n` on `8n + 1`, `0 ≤ n` on `8n + 2 .. 8n + 8`) for `a(n)`. -/
theorem bala_conjecture_3_quasi_polynomial :
    (∀ n : ℕ, 1 ≤ n → a (8 * n + 1) = 12 * n ^ 2 + 5 * n + 1) ∧
      (∀ n : ℕ,
        a (8 * n + 2) = 12 * n ^ 2 + 7 * n + 1 ∧
        a (8 * n + 3) = 12 * n ^ 2 + 11 * n + 3 ∧
        a (8 * n + 4) = 12 * n ^ 2 + 13 * n + 4 ∧
        a (8 * n + 5) = 12 * n ^ 2 + 17 * n + 6 ∧
        a (8 * n + 6) = 12 * n ^ 2 + 19 * n + 8 ∧
        a (8 * n + 7) = 12 * n ^ 2 + 23 * n + 11 ∧
        a (8 * n + 8) = 12 * n ^ 2 + 25 * n + 13) :=
  bala_conjecture_3_quasi_polynomial_of_hasSum bala_partial_euler_bilateral_theta_hasSum

/-- 6. Peter Bala's Conjecture 4 on OEIS A377979 (Dec 16, 2024): rational ordinary generating
function `∑_{n ≥ 1} a(n) x^n = ogfNumer / ogfDenom` in `ℤ⟦x⟧`. -/
theorem bala_conjecture_4_rational_ogf :
    IsUnit ogfDenom ∧
      exponentOgfSeries * ogfDenom = ogfNumer ∧
      ∀ u : (PowerSeries ℤ)ˣ, (u : PowerSeries ℤ) = ogfDenom →
        exponentOgfSeries = ogfNumer * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
  bala_conjecture_4_rational_ogf_of_hasSum bala_partial_euler_bilateral_theta_hasSum

/-- 7. Adapted from Peter Bala's Conjecture 5 on OEIS A377979 (Jan 21, 2025, making the `d ≠ 1`
deletion explicit): the nonzero exponents of `R(q) = ∑_{n ≥ 0} q^(3n) / ∏_{k=1}^{2n} (1 + q^k)`
coincide with those of `S(q)` away from `q^1`. -/
theorem bala_conjecture_5_false_theta_support :
    balaFalseThetaSeries.coeff 0 = 1 ∧
      balaFalseThetaSeries.coeff 1 = 0 ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaFalseThetaSeries.coeff d ≠ 0 ↔ balaPartialEulerSeries.coeff d ≠ 0) :=
  bala_conjecture_5_false_theta_support_of_hasSum
    bala_partial_euler_bilateral_theta_hasSum bala_false_theta_hasSum

/-- 8. Bilateral Modulo-48 Theta Decomposition & Discriminant Characterization of `S(q)`. -/
theorem bala_partial_euler_bilateral_theta_and_mod48 :
    HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaPartialEulerSeries.coeff d ≠ 0 ↔ IsMod48BalaExponent d) :=
  bala_partial_euler_bilateral_theta_and_mod48_of_hasSum bala_partial_euler_bilateral_theta_hasSum

/-- 9. Strengthening 1 — Exact `{-1, 0, 1}` Coefficients, Strict `+ - + -` Sign Alternation, and
Signed False-Theta Decomposition of `R(q)`. -/
theorem bala_false_theta_exact_coeffs_and_alternating_signs :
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
  bala_false_theta_exact_coeffs_and_alternating_signs_of_hasSum
    bala_partial_euler_bilateral_theta_hasSum bala_false_theta_hasSum

/-- 12. Concrete OEIS A377979 initial-term and boundary non-vacuity checks (`a(1)..a(10)`). -/
theorem bala_a377979_initial_values :
    (a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧
      a 6 = 8 ∧ a 7 = 11 ∧ a 8 = 13 ∧ a 9 = 18 ∧ a 10 = 20) ∧
    (balaPartialEulerSeries.coeff 0 = 1 ∧ balaPartialEulerSeries.coeff 1 = -2 ∧
      balaPartialEulerSeries.coeff 2 = 0 ∧ balaPartialEulerSeries.coeff 3 = 1 ∧
      balaPartialEulerSeries.coeff 4 = 1 ∧ balaPartialEulerSeries.coeff 6 = -1) ∧
    (balaFalseThetaSeries.coeff 0 = 1 ∧ balaFalseThetaSeries.coeff 1 = 0 ∧
      balaFalseThetaSeries.coeff 2 = 0 ∧ balaFalseThetaSeries.coeff 3 = 1 ∧
      balaFalseThetaSeries.coeff 4 = -1 ∧ balaFalseThetaSeries.coeff 6 = 1) :=
  bala_a377979_initial_values_of_hasSum
    bala_partial_euler_bilateral_theta_hasSum bala_false_theta_hasSum

end OeisA377979
