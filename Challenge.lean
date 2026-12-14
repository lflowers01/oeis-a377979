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

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Int

/-!
# Challenge: Peter Bala's Partial-Euler and False-Theta Conjectures (OEIS A377979)

*Primary source of conjecture statements:*
* Peter Bala, [OEIS A377979](https://oeis.org/A377979) (authored Dec 16, 2024; false-theta
  conjecture added Jan 21, 2025; `revision = 19`, `2025-01-29T22:31:11-05:00`, pinned at
  `oeis/oeisdata` commit `21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f`, blob
  `41a63275b172cc7b8c9cd3bdfee87fba5136eaf3`).

*Classical and formalization credits:*
* Euler's pentagonal number theorem (`Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`),
  Rothe (1811), Rogers (1917), Jackson (1928), Watson (1929), Slater (1951, 1952, #38/#39/#83/#86),
  Fine (*Basic Hypergeometric Series and Applications*, 1988, Secs. 9 & 14) and Peter Bala's
  Jan 19, 2025 comment on `OEIS A143062`, Warnaar (2003), Mc Laughlin-Sills-Zimmer (2008, Eq. S.38
  partial-Euler identity for `OEIS A268539`), Berndt-Kim-Yee (2010, Thm. 3.2) on `R_{1,0}(q)`
  (`OEIS A154293`), `lefttosolve2/open-math-agents` (`proofs/oeis-a268539.lean` merged PRs `#68494`
  and `#147521` on `OEIS A268539`, and `proofs/oeis-a154293.lean` merged PR `#13223` on Pol's
  `A193828 / 2` relation and Mathar's o.g.f. for `OEIS A154293`), `AxiomMath/RogersRamanujan`,
  `tomdif/RamanujanLean`, and Isabelle AFP (`Pentagonal_Number_Theorem`, `Rogers_Ramanujan`,
  `Theta_Functions`, `Combinatorial_Q_Analogues`, `Euler_Partition`) are prior work; no priority
  is claimed for them.
-/

@[expose] public section

namespace OeisA377979

open scoped PowerSeries.WithPiTopology

/-- Tail Euler product `∏_{k ≥ 2n + 1} (1 - q^k) = ∏'_{j ≥ 0} (1 - X^(2n + 1 + j))` in `ℤ⟦X⟧`. -/
noncomputable def tailEulerProd (n : ℕ) : PowerSeries ℤ :=
  ∏' j : ℕ, (1 - PowerSeries.X ^ (2 * n + 1 + j) : PowerSeries ℤ)

/-- Predicate specifying `U(q) = ∑_{n ≥ 0} q^(2n(n + 1)) ∏_{k ≥ 2n + 1} (1 - q^k)` in `ℤ⟦q⟧`. -/
def IsUnscaledPartialEulerSeries (U : PowerSeries ℤ) : Prop :=
  HasSum
    (fun n : ℕ => (PowerSeries.X ^ (2 * n * (n + 1)) : PowerSeries ℤ) * tailEulerProd n)
    U

/-- Canonical unscaled partial-Euler sum `U(q) ∈ ℤ⟦q⟧`. -/
noncomputable def unscaledPartialEulerSeries : PowerSeries ℤ :=
  Classical.epsilon IsUnscaledPartialEulerSeries

/-- Peter Bala's partial-Euler series `S(q) = (1 - q) ∑_{n ≥ 0} q^(2n(n+1)) ∏_{k ≥ 2n+1} (1 - q^k)`. -/
noncomputable def balaPartialEulerSeries : PowerSeries ℤ :=
  (1 - PowerSeries.X) * unscaledPartialEulerSeries

/-- Intrinsic specification of the 1-based OEIS A377979 sequence (`%O A377979 1,3`), normalized by
`f 0 = 0`: `f` strictly increases on `{n | 1 ≤ n}` and enumerates `{d : ℕ | [q^d] S(q) ≠ 0}`. -/
def IsA377979Enumerator (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → f i < f j) ∧
    (∀ d : ℕ, (∃ n : ℕ, 1 ≤ n ∧ f n = d) ↔ balaPartialEulerSeries.coeff d ≠ 0)

/-- Canonical 1-based exponent sequence `a(n)` of OEIS A377979 (`a(0) = 0, a(1) = 0, a(2) = 1, a(3) = 3, ...`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Classical.epsilon IsA377979Enumerator n

/-- Generating series `∑_{n ≥ 1} a(n) x^n = ∑_{n ≥ 0} a(n) x^n` (since `a(0) = a(1) = 0`) in `ℤ⟦x⟧`. -/
noncomputable def exponentOgfSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (a n : ℤ)

/-- Numerator `x^2 (x^8 - x^7 - 2x^6 + 3x^5 + 2x^4 - 2x^3 - x^2 + 2x + 1)` of Bala's conjectural o.g.f. -/
noncomputable def ogfNumer : PowerSeries ℤ :=
  PowerSeries.X ^ 2 *
    (PowerSeries.X ^ 8 - PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 6 + 3 * PowerSeries.X ^ 5 +
      2 * PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1)

/-- Denominator `(1 + x)^2 (1 - x)^3 (1 + x^4)` of Bala's conjectural o.g.f. -/
noncomputable def ogfDenom : PowerSeries ℤ :=
  (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 4)

/-- Finite positive `q`-Pochhammer `(-X; X)_m = ∏_{k = 1}^m (1 + X^k)` in `ℤ⟦X⟧` (`constantCoeff = 1`). -/
noncomputable def posQPochhammer (m : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range m, (1 + PowerSeries.X ^ (k + 1))

/-- Parametric false-theta series `R_{a, ε}(q) = ∑_{n ≥ 0} q^(a * n) / ∏_{k = 1}^{2n + ε} (1 + q^k)`. -/
def IsBalaFalseThetaParamSeries (a_step eps : ℕ) (R : PowerSeries ℤ) : Prop :=
  HasSum
    (fun n : ℕ =>
      (PowerSeries.X ^ (a_step * n) : PowerSeries ℤ) *
        PowerSeries.invOfUnit (posQPochhammer (2 * n + eps)) 1)
    R

/-- Peter Bala's Jan 21, 2025 false-theta series `R(q) = ∑_{n ≥ 0} q^(3n) / ∏_{k=1}^{2n} (1 + q^k)`. -/
noncomputable def balaFalseThetaSeries : PowerSeries ℤ :=
  Classical.epsilon (IsBalaFalseThetaParamSeries 3 0)

/-- Uncrowded odd-denominator companion `R_{3,1}(q) = ∑_{n ≥ 0} q^(3n) / ∏_{k=1}^{2n+1} (1 + q^k)`. -/
noncomputable def balaFalseThetaCompanionSeries : PowerSeries ℤ :=
  Classical.epsilon (IsBalaFalseThetaParamSeries 3 1)

/-- Nonnegative quadratic exponents `12m^2 + r*m + c` (`m : ℤ`) of the bilateral theta decomposition. -/
def quadExpA (m : ℤ) : ℕ := (12 * m ^ 2 + m).toNat
def quadExpB (m : ℤ) : ℕ := (12 * m ^ 2 + 11 * m + 3).toNat
def quadExpC (m : ℤ) : ℕ := (12 * m ^ 2 + 5 * m + 1).toNat
def quadExpD (m : ℤ) : ℕ := (12 * m ^ 2 + 7 * m + 1).toNat

/-- Modulo-48 square-discriminant predicate characterizing nonzero exponents `d ≠ 1` of `S(q)`. -/
def IsMod48BalaExponent (d : ℕ) : Prop :=
  (∃ x : ℤ, x ^ 2 = 48 * (d : ℤ) + 1) ∨ (∃ y : ℤ, y ^ 2 = 48 * (d : ℤ) - 23)

/-- Modulo-48 square-discriminant predicate characterizing shifted support `d + 1` of `R_{3,1}(q)`. -/
def IsMod48CompanionExponent (k : ℕ) : Prop :=
  (∃ x : ℤ, x ^ 2 = 48 * (k : ℤ) + 1) ∨ (∃ y : ℤ, y ^ 2 = 48 * (k : ℤ) + 25)

-- ============================================================================
-- Target Theorems (`12` `sorry` placeholders)
-- ============================================================================

/-- 1. Multipliability of every `tailEulerProd n` and single-valued existence of `U(q) ∈ ℤ⟦q⟧`. -/
theorem partial_euler_exists_unique :
    (∀ n : ℕ, Multipliable (fun j : ℕ => (1 - PowerSeries.X ^ (2 * n + 1 + j) : PowerSeries ℤ))) ∧
      ∃! U : PowerSeries ℤ, IsUnscaledPartialEulerSeries U := sorry

/-- 2. Single-valued existence of the 1-based OEIS A377979 enumerator `a` and of `R_{a, ε}(q) ∈ ℤ⟦q⟧`
for every `a ≥ 1` and `ε : ℕ`. -/
theorem enumerator_and_false_theta_exists_unique :
    (∃! f : ℕ → ℕ, IsA377979Enumerator f) ∧
      ∀ a_step eps : ℕ, 1 ≤ a_step →
        ∃! R : PowerSeries ℤ, IsBalaFalseThetaParamSeries a_step eps R := sorry

/-- 3. Peter Bala's Conjecture 1 on OEIS A377979 (Dec 16, 2024): `[q^1] S(q) = -2`, and for every
`d ≠ 1`, `[q^d] S(q) ∈ {-1, 0, 1}`. -/
theorem bala_conjecture_1_bounded_coeffs :
    balaPartialEulerSeries.coeff 1 = -2 ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaPartialEulerSeries.coeff d = -1 ∨
          balaPartialEulerSeries.coeff d = 0 ∨
          balaPartialEulerSeries.coeff d = 1) := sorry

/-- 4. Peter Bala's Conjecture 2 on OEIS A377979 (Dec 16, 2024): starting at `q^3` (`n ≥ 3`),
the nonzero coefficients follow the sign pattern `+ + - - + + - - ...`. -/
theorem bala_conjecture_2_sign_cycle (n : ℕ) (hn : 3 ≤ n) :
    balaPartialEulerSeries.coeff (a n) =
      if ((n - 3) / 2) % 2 = 0 then 1 else -1 := sorry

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
        a (8 * n + 8) = 12 * n ^ 2 + 25 * n + 13) := sorry

/-- 6. Peter Bala's Conjecture 4 on OEIS A377979 (Dec 16, 2024): rational ordinary generating
function `∑_{n ≥ 1} a(n) x^n = ogfNumer / ogfDenom` in `ℤ⟦x⟧`. -/
theorem bala_conjecture_4_rational_ogf :
    IsUnit ogfDenom ∧
      exponentOgfSeries * ogfDenom = ogfNumer ∧
      ∀ u : (PowerSeries ℤ)ˣ, (u : PowerSeries ℤ) = ogfDenom →
        exponentOgfSeries = ogfNumer * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := sorry

/-- 7. Adapted from Peter Bala's Conjecture 5 on OEIS A377979 (Jan 21, 2025, making the `d ≠ 1`
deletion explicit): the nonzero exponents of `R(q) = ∑_{n ≥ 0} q^(3n) / ∏_{k=1}^{2n} (1 + q^k)`
coincide with those of `S(q)` away from `q^1`. -/
theorem bala_conjecture_5_false_theta_support :
    balaFalseThetaSeries.coeff 0 = 1 ∧
      balaFalseThetaSeries.coeff 1 = 0 ∧
      ∀ d : ℕ, d ≠ 1 →
        (balaFalseThetaSeries.coeff d ≠ 0 ↔ balaPartialEulerSeries.coeff d ≠ 0) := sorry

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
        (balaPartialEulerSeries.coeff d ≠ 0 ↔ IsMod48BalaExponent d) := sorry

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
        balaFalseThetaSeries := sorry

/-- 10. Strengthening 2 — Uncrowded Odd-Denominator Companion `R_{3,1}(q)`: `{-1, 0, 1}`
coefficients and exact modulo-48 shifted support. -/
theorem bala_false_theta_companion_r31 :
    (∀ d : ℕ,
      balaFalseThetaCompanionSeries.coeff d = -1 ∨
        balaFalseThetaCompanionSeries.coeff d = 0 ∨
        balaFalseThetaCompanionSeries.coeff d = 1) ∧
      ∀ d : ℕ,
        balaFalseThetaCompanionSeries.coeff d ≠ 0 ↔ IsMod48CompanionExponent (d + 1) := sorry

/-- 11. Strengthening 3 — Parametric Odd-Exponent Unit Range (`k ≤ 3`), Witnesses (`k = 4`, `a = 2`) & Tail Bound:
for `k ≤ 3` (`a ∈ {1, 3, 5, 7}`), `R_{2k+1, 0}(q)` has coefficients in `{-1, 0, 1}` for all `d : ℕ`,
whereas `[q^67] R_{9, 0}(q) = 2` at `k = 4`; for every `k : ℕ` and `d > k^2 / 2`,
`-(2 : ℤ) ^ k ≤ R_{2k+1, 0}.coeff d ∧ R_{2k+1, 0}.coeff d ≤ (2 : ℤ) ^ k`, whereas
`[q^6] R_{2, 0}(q) = 2` at even step `a = 2`. -/
theorem parametric_odd_false_theta_dichotomy :
    (∀ k : ℕ, k ≤ 3 → ∀ R : PowerSeries ℤ, IsBalaFalseThetaParamSeries (2 * k + 1) 0 R →
      ∀ d : ℕ, R.coeff d = -1 ∨ R.coeff d = 0 ∨ R.coeff d = 1) ∧
    (∀ R9 : PowerSeries ℤ, IsBalaFalseThetaParamSeries 9 0 R9 → R9.coeff 67 = 2) ∧
    (∀ k : ℕ, ∀ R : PowerSeries ℤ, IsBalaFalseThetaParamSeries (2 * k + 1) 0 R →
      ∀ d : ℕ, k ^ 2 / 2 < d → (-(2 : ℤ) ^ k ≤ R.coeff d ∧ R.coeff d ≤ (2 : ℤ) ^ k)) ∧
    (∀ R2 : PowerSeries ℤ, IsBalaFalseThetaParamSeries 2 0 R2 → R2.coeff 6 = 2) := sorry

/-- 12. Concrete OEIS A377979 initial-term and boundary non-vacuity checks (`a(1)..a(10)`). -/
theorem bala_a377979_initial_values :
    (a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧
      a 6 = 8 ∧ a 7 = 11 ∧ a 8 = 13 ∧ a 9 = 18 ∧ a 10 = 20) ∧
    (balaPartialEulerSeries.coeff 0 = 1 ∧ balaPartialEulerSeries.coeff 1 = -2 ∧
      balaPartialEulerSeries.coeff 2 = 0 ∧ balaPartialEulerSeries.coeff 3 = 1 ∧
      balaPartialEulerSeries.coeff 4 = 1 ∧ balaPartialEulerSeries.coeff 6 = -1) ∧
    (balaFalseThetaSeries.coeff 0 = 1 ∧ balaFalseThetaSeries.coeff 1 = 0 ∧
      balaFalseThetaSeries.coeff 2 = 0 ∧ balaFalseThetaSeries.coeff 3 = 1 ∧
      balaFalseThetaSeries.coeff 4 = -1 ∧ balaFalseThetaSeries.coeff 6 = 1) := sorry

end OeisA377979
