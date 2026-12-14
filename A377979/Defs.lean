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
# Shared Definitions: Peter Bala's Partial-Euler and False-Theta Conjectures (OEIS A377979)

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

end OeisA377979
