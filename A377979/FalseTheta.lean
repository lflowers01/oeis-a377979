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
public import A377979.Mod48Quadratics
public import A377979.PartialEuler
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# False-Theta Identities, Companion Series & Odd-vs-Even Dichotomy (`OEIS A377979`)

This module establishes the formal `PowerSeries ℤ` results for Peter Bala's false-theta series
`R(q) = ∑_{n ≥ 0} q^(3n) / ∏_{k=1}^{2n} (1 + q^k)` (`OEIS A377979`), its odd-denominator
companion `R_{3,1}(q)`, and the parametric family `R_{a, ε}(q)`.
-/

@[expose] public section

namespace OeisA377979

open scoped PowerSeries.WithPiTopology

/-! ### 1. Positive `q`-Pochhammer Units & Parametric Existence/Uniqueness -/

@[simp]
theorem posQPochhammer_zero : posQPochhammer 0 = 1 := rfl

theorem posQPochhammer_succ (m : ℕ) :
    posQPochhammer (m + 1) = posQPochhammer m * (1 + PowerSeries.X ^ (m + 1)) :=
  Finset.prod_range_succ _ m

@[simp]
theorem constantCoeff_posQPochhammer (m : ℕ) :
    PowerSeries.constantCoeff (posQPochhammer m) = 1 := by
  unfold posQPochhammer
  rw [map_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (Nat.succ_ne_zero k), add_zero]

theorem posQPochhammer_mul_invOfUnit (m : ℕ) :
    posQPochhammer m * PowerSeries.invOfUnit (posQPochhammer m) 1 = 1 :=
  PowerSeries.mul_invOfUnit (posQPochhammer m) 1
    ((constantCoeff_posQPochhammer m).trans Units.val_one.symm)

theorem invOfUnit_mul_posQPochhammer (m : ℕ) :
    PowerSeries.invOfUnit (posQPochhammer m) 1 * posQPochhammer m = 1 :=
  PowerSeries.invOfUnit_mul (posQPochhammer m) 1
    ((constantCoeff_posQPochhammer m).trans Units.val_one.symm)

@[simp]
theorem constantCoeff_invOfUnit_posQPochhammer (m : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.invOfUnit (posQPochhammer m) 1) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (posQPochhammer_mul_invOfUnit m)
  rw [map_mul, constantCoeff_posQPochhammer, one_mul, map_one] at h
  exact h

@[simp]
theorem invOfUnit_one :
    PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
  simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)

@[simp]
theorem invOfUnit_posQPochhammer_zero :
    PowerSeries.invOfUnit (posQPochhammer 0) 1 = 1 := by
  simp

theorem one_add_X_pow_mul_invOfUnit_posQPochhammer_succ (m : ℕ) :
    (1 + PowerSeries.X ^ (m + 1)) *
        PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1 =
      PowerSeries.invOfUnit (posQPochhammer m) 1 := by
  calc
    (1 + PowerSeries.X ^ (m + 1)) *
          PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1
        = (PowerSeries.invOfUnit (posQPochhammer m) 1 * posQPochhammer m) *
            ((1 + PowerSeries.X ^ (m + 1)) *
              PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1) := by
          rw [invOfUnit_mul_posQPochhammer, one_mul]
    _ = PowerSeries.invOfUnit (posQPochhammer m) 1 *
          ((posQPochhammer m * (1 + PowerSeries.X ^ (m + 1))) *
            PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1) := by ring
    _ = PowerSeries.invOfUnit (posQPochhammer m) 1 := by
          rw [← posQPochhammer_succ, posQPochhammer_mul_invOfUnit, mul_one]

theorem X_pow_mul_invOfUnit_posQPochhammer_succ (m : ℕ) :
    PowerSeries.X ^ (m + 1) *
        PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1 =
      PowerSeries.invOfUnit (posQPochhammer m) 1 -
        PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1 := by
  calc
    PowerSeries.X ^ (m + 1) *
          PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1
        = (1 + PowerSeries.X ^ (m + 1)) *
            PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1 -
          PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1 := by ring
    _ = PowerSeries.invOfUnit (posQPochhammer m) 1 -
          PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1 := by
          rw [one_add_X_pow_mul_invOfUnit_posQPochhammer_succ]

/-- Summand `X^(a_step * n) * (-X; X)_{2n + eps}⁻¹` of `R_{a_step, eps}(X)` in `ℤ⟦X⟧`. -/
noncomputable def balaFalseThetaParamTerm (a_step eps n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X ^ (a_step * n) : PowerSeries ℤ) *
    PowerSeries.invOfUnit (posQPochhammer (2 * n + eps)) 1

theorem coeff_balaFalseThetaParamTerm_eq_zero_of_lt {a_step eps n d : ℕ}
    (hd : d < a_step * n) :
    (balaFalseThetaParamTerm a_step eps n).coeff d = 0 := by
  unfold balaFalseThetaParamTerm
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Coefficientwise canonical construction of `R_{a_step, eps}(X)` for `1 ≤ a_step`. -/
noncomputable def balaFalseThetaParamConstruct (a_step eps : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1), (balaFalseThetaParamTerm a_step eps n).coeff d

theorem isBalaFalseThetaParamSeries_construct {a_step : ℕ} (eps : ℕ) (ha : 1 ≤ a_step) :
    IsBalaFalseThetaParamSeries a_step eps (balaFalseThetaParamConstruct a_step eps) := by
  rw [IsBalaFalseThetaParamSeries, PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
  intro d
  rw [balaFalseThetaParamConstruct, PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have hdn : d < n := by
    rw [Finset.mem_range] at hn
    omega
  have hlt : d < a_step * n := lt_of_lt_of_le hdn (Nat.le_mul_of_pos_left n ha)
  exact coeff_balaFalseThetaParamTerm_eq_zero_of_lt hlt

/-- Single-valued existence of `R_{a_step, eps}(q) ∈ ℤ⟦q⟧` for every `1 ≤ a_step` and `eps : ℕ`. -/
theorem false_theta_param_exists_unique :
    ∀ a_step eps : ℕ, 1 ≤ a_step →
      ∃! R : PowerSeries ℤ, IsBalaFalseThetaParamSeries a_step eps R := by
  intro a_step eps ha
  refine ⟨balaFalseThetaParamConstruct a_step eps,
    isBalaFalseThetaParamSeries_construct eps ha, fun R hR => ?_⟩
  exact hR.unique (isBalaFalseThetaParamSeries_construct eps ha)

theorem isBalaFalseThetaSeries :
    IsBalaFalseThetaParamSeries 3 0 balaFalseThetaSeries :=
  Classical.epsilon_spec (false_theta_param_exists_unique 3 0 (by omega)).exists

theorem isBalaFalseThetaCompanionSeries :
    IsBalaFalseThetaParamSeries 3 1 balaFalseThetaCompanionSeries :=
  Classical.epsilon_spec (false_theta_param_exists_unique 3 1 (by omega)).exists

theorem eq_construct_of_isBalaFalseThetaParamSeries {a_step eps : ℕ} {R : PowerSeries ℤ}
    (ha : 1 ≤ a_step) (hR : IsBalaFalseThetaParamSeries a_step eps R) :
    R = balaFalseThetaParamConstruct a_step eps :=
  hR.unique (isBalaFalseThetaParamSeries_construct eps ha)

theorem coeff_of_isBalaFalseThetaParamSeries {a_step eps : ℕ} {R : PowerSeries ℤ}
    (hR : IsBalaFalseThetaParamSeries a_step eps R) {d M : ℕ}
    (hM : ∀ n : ℕ, M ≤ n → d < a_step * n) :
    R.coeff d = ∑ n ∈ Finset.range M, (balaFalseThetaParamTerm a_step eps n).coeff d := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hR d
  have hfin : HasSum (fun n : ℕ => (balaFalseThetaParamTerm a_step eps n).coeff d)
      (∑ n ∈ Finset.range M, (balaFalseThetaParamTerm a_step eps n).coeff d) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    exact coeff_balaFalseThetaParamTerm_eq_zero_of_lt (hM n (by omega))
  exact hd.unique hfin

/-! ### 2. Master Identity II Reductions & Even-Exponent Sharpness (`R_{2,0}.coeff 6 = 2`) -/

/-- Canonical `a_step = 1, eps = 0` series `R_{1,0}(q)` (`OEIS A154293`). -/
noncomputable def r10Series : PowerSeries ℤ :=
  balaFalseThetaParamConstruct 1 0

/-- Canonical `a_step = 1, eps = 1` series `R_{1,1}(q)` (`OEIS A268539`). -/
noncomputable def r11Series : PowerSeries ℤ :=
  balaFalseThetaParamConstruct 1 1

theorem isBalaFalseThetaParamSeries_r10 : IsBalaFalseThetaParamSeries 1 0 r10Series :=
  isBalaFalseThetaParamSeries_construct 0 (by omega)

theorem isBalaFalseThetaParamSeries_r11 : IsBalaFalseThetaParamSeries 1 1 r11Series :=
  isBalaFalseThetaParamSeries_construct 1 (by omega)

theorem balaFalseThetaParamTerm_three_zero_succ (m : ℕ) :
    balaFalseThetaParamTerm 3 0 (m + 1) =
      PowerSeries.X * balaFalseThetaParamTerm 1 1 m -
        balaFalseThetaParamTerm 1 0 (m + 1) := by
  unfold balaFalseThetaParamTerm
  have hstep := X_pow_mul_invOfUnit_posQPochhammer_succ (2 * m + 1)
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (3 * (m + 1)) =
      PowerSeries.X ^ (m + 1) * PowerSeries.X ^ (2 * m + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h2m : 2 * (m + 1) + 0 = 2 * m + 1 + 1 := by omega
  have h1m : 1 * (m + 1) = m + 1 := Nat.one_mul _
  have h1m0 : 1 * m = m := Nat.one_mul _
  have hxm : (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) =
      PowerSeries.X * PowerSeries.X ^ m := by
    rw [← pow_succ']
  rw [h2m, h1m, h1m0, hpow, mul_assoc, hstep, mul_sub, hxm, mul_assoc]

theorem balaFalseThetaParamTerm_one_sub_eq_X_mul_three_one (n : ℕ) :
    balaFalseThetaParamTerm 1 0 n - balaFalseThetaParamTerm 1 1 n =
      PowerSeries.X * balaFalseThetaParamTerm 3 1 n := by
  unfold balaFalseThetaParamTerm
  have hstep := X_pow_mul_invOfUnit_posQPochhammer_succ (2 * n)
  have h2n0 : 2 * n + 0 = 2 * n := Nat.add_zero _
  have h1n : 1 * n = n := Nat.one_mul _
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ n * PowerSeries.X ^ (2 * n + 1) =
      PowerSeries.X * PowerSeries.X ^ (3 * n) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [h2n0, h1n, ← mul_sub, ← hstep, ← mul_assoc, hpow, mul_assoc]

/-- Master Identity II reduction: `R(q) = 2 - R_{1,0}(q) + q * R_{1,1}(q)` in `ℤ⟦q⟧`. -/
theorem balaFalseThetaSeries_eq_two_sub_r10_add_X_mul_r11 :
    balaFalseThetaSeries = 2 - r10Series + PowerSeries.X * r11Series := by
  ext d
  have hR := coeff_of_isBalaFalseThetaParamSeries isBalaFalseThetaSeries (d := d) (M := d + 2)
    (fun n hn => by omega)
  have h10 := coeff_of_isBalaFalseThetaParamSeries isBalaFalseThetaParamSeries_r10
    (d := d) (M := d + 2) (fun n hn => by omega)
  rw [hR, Finset.sum_range_succ' _ (d + 1), map_add, map_sub, h10,
    Finset.sum_range_succ' _ (d + 1)]
  have ht0_30 : balaFalseThetaParamTerm 3 0 0 = 1 := by
    simp [balaFalseThetaParamTerm]
  have ht0_10 : balaFalseThetaParamTerm 1 0 0 = 1 := by
    simp [balaFalseThetaParamTerm]
  have h2 : (2 : PowerSeries ℤ) = 1 + 1 := by ring
  have hx11 : (PowerSeries.X * r11Series).coeff d =
      ∑ m ∈ Finset.range (d + 1), (PowerSeries.X * balaFalseThetaParamTerm 1 1 m).coeff d := by
    rcases d with _ | k
    · simp [balaFalseThetaParamTerm]
    · have h11 := coeff_of_isBalaFalseThetaParamSeries isBalaFalseThetaParamSeries_r11
        (d := k) (M := k + 1) (fun n hn => by omega)
      have hxk : ∀ f : PowerSeries ℤ, (PowerSeries.X * f).coeff (k + 1) = f.coeff k := by
        intro f
        simp
      rw [hxk, h11, Finset.sum_range_succ _ (k + 1)]
      have hlast : (PowerSeries.X * balaFalseThetaParamTerm 1 1 (k + 1)).coeff (k + 1) = 0 := by
        rw [hxk]
        exact coeff_balaFalseThetaParamTerm_eq_zero_of_lt (by omega)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun m _ => (hxk _).symm
  rw [ht0_30, ht0_10, h2, map_add, hx11]
  have hsum :
      (∑ m ∈ Finset.range (d + 1), (balaFalseThetaParamTerm 3 0 (m + 1)).coeff d) =
        (∑ m ∈ Finset.range (d + 1), (PowerSeries.X * balaFalseThetaParamTerm 1 1 m).coeff d) -
          (∑ m ∈ Finset.range (d + 1), (balaFalseThetaParamTerm 1 0 (m + 1)).coeff d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [balaFalseThetaParamTerm_three_zero_succ, map_sub]
  rw [hsum]
  ring

/-- Companion identity: `q * R_{3,1}(q) = R_{1,0}(q) - R_{1,1}(q)` in `ℤ⟦q⟧`. -/
theorem X_mul_balaFalseThetaCompanionSeries_eq_r10_sub_r11 :
    PowerSeries.X * balaFalseThetaCompanionSeries = r10Series - r11Series := by
  have hsum : HasSum (fun n : ℕ => PowerSeries.X * balaFalseThetaParamTerm 3 1 n)
      (r10Series - r11Series) := by
    have hsub := isBalaFalseThetaParamSeries_r10.sub isBalaFalseThetaParamSeries_r11
    exact hsub.congr_fun fun n => (balaFalseThetaParamTerm_one_sub_eq_X_mul_three_one n).symm
  have hmul : HasSum (fun n : ℕ => PowerSeries.X * balaFalseThetaParamTerm 3 1 n)
      (PowerSeries.X * balaFalseThetaCompanionSeries) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
    intro d
    rcases d with _ | k
    · simp only [PowerSeries.coeff_zero_X_mul]
      exact hasSum_zero
    · have hxk : ∀ f : PowerSeries ℤ, (PowerSeries.X * f).coeff (k + 1) = f.coeff k := by
        intro f
        simp
      simp_rw [hxk]
      exact (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp
        isBalaFalseThetaCompanionSeries k
  exact hmul.unique hsum

theorem coeff_invOfUnit_posQPochhammer_eq_of_sub_mul (m k : ℕ) (Q R_rem : PowerSeries ℤ)
    (hcong : 1 - posQPochhammer m * Q = PowerSeries.X ^ (k + 1) * R_rem)
    {i : ℕ} (hi : i ≤ k) :
    (PowerSeries.invOfUnit (posQPochhammer m) 1).coeff i = Q.coeff i := by
  have hdiff :
      PowerSeries.invOfUnit (posQPochhammer m) 1 - Q =
        PowerSeries.X ^ (k + 1) * (R_rem * PowerSeries.invOfUnit (posQPochhammer m) 1) := by
    calc
      PowerSeries.invOfUnit (posQPochhammer m) 1 - Q
          = (1 - posQPochhammer m * Q) *
              PowerSeries.invOfUnit (posQPochhammer m) 1 := by
            rw [sub_mul, one_mul, mul_right_comm, posQPochhammer_mul_invOfUnit, one_mul]
      _ = PowerSeries.X ^ (k + 1) * (R_rem * PowerSeries.invOfUnit (posQPochhammer m) 1) := by
            rw [hcong, mul_assoc]
  have hc := congrArg (fun f : PowerSeries ℤ => f.coeff i) hdiff
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at hc
  omega

/-- Even-exponent non-unit witness at `a_step = 2`: `[q^6] R_{2,0}(q) = 2`. -/
theorem coeff_six_of_isBalaFalseThetaParamSeries_two (R2 : PowerSeries ℤ)
    (hR2 : IsBalaFalseThetaParamSeries 2 0 R2) :
    R2.coeff 6 = 2 := by
  rw [coeff_of_isBalaFalseThetaParamSeries hR2 (d := 6) (M := 4) (fun n hn => by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have ht0 : (balaFalseThetaParamTerm 2 0 0).coeff 6 = 0 := by
    simp [balaFalseThetaParamTerm]
  have ht1 : (balaFalseThetaParamTerm 2 0 1).coeff 6 = 1 := by
    unfold balaFalseThetaParamTerm
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
    change (PowerSeries.invOfUnit (posQPochhammer 2) 1).coeff 4 = 1
    have hp2 : posQPochhammer 2 = (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) := by
      simp [posQPochhammer, Finset.prod_range_succ]
    rw [coeff_invOfUnit_posQPochhammer_eq_of_sub_mul 2 4
      ((1 - PowerSeries.X) * (1 + PowerSeries.X ^ 4)) (PowerSeries.X ^ 3)
      (by rw [hp2]; ring) le_rfl]
    have hexp : ((1 - PowerSeries.X) * (1 + PowerSeries.X ^ 4) : PowerSeries ℤ) =
        1 - PowerSeries.X + PowerSeries.X ^ 4 - PowerSeries.X ^ 5 := by ring
    rw [hexp]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have ht2 : (balaFalseThetaParamTerm 2 0 2).coeff 6 = 0 := by
    unfold balaFalseThetaParamTerm
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
    change (PowerSeries.invOfUnit (posQPochhammer 4) 1).coeff 2 = 0
    have hp4 : posQPochhammer 4 =
        (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
          (1 + PowerSeries.X ^ 3) * (1 + PowerSeries.X ^ 4) := by
      simp [posQPochhammer, Finset.prod_range_succ]
    rw [coeff_invOfUnit_posQPochhammer_eq_of_sub_mul 4 2
      (1 - PowerSeries.X)
      (-1 + PowerSeries.X ^ 5 + PowerSeries.X ^ 8)
      (by rw [hp4]; ring) le_rfl]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  have ht3 : (balaFalseThetaParamTerm 2 0 3).coeff 6 = 1 := by
    unfold balaFalseThetaParamTerm
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega)]
    change (PowerSeries.invOfUnit (posQPochhammer 6) 1).coeff 0 = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit_posQPochhammer]
  omega

/-! ### 3. Pentagonal False-Theta Identity for `gSeries 0` -/

namespace FalseThetaAux

open Classical

noncomputable def mkTriangular (F : ℕ → PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => ∑ m ∈ Finset.range (d + 1), (F m).coeff d

theorem hasSum_mkTriangular {F : ℕ → PowerSeries ℤ}
    (hF : ∀ m d, d < m → (F m).coeff d = 0) :
    HasSum F (mkTriangular F) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
  intro d
  rw [mkTriangular, PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  exact hF m d (by omega)

theorem coeff_mkTriangular_eq_sum {F : ℕ → PowerSeries ℤ}
    (hF : ∀ m d, d < m → (F m).coeff d = 0) {d N : ℕ} (hN : d < N) :
    (mkTriangular F).coeff d = (∑ m ∈ Finset.range N, F m).coeff d := by
  rw [map_sum]
  exact PartialEulerAux.coeff_of_hasSum_finset (hasSum_mkTriangular hF) d (Finset.range N)
    fun m hm => hF m d (by rw [Finset.mem_range] at hm; omega)

theorem coeff_mul_mkTriangular_eq_sum {F : ℕ → PowerSeries ℤ}
    (hF : ∀ m d, d < m → (F m).coeff d = 0) (P : PowerSeries ℤ) {d N : ℕ} (hN : d < N) :
    (P * mkTriangular F).coeff d = (P * ∑ m ∈ Finset.range N, F m).coeff d :=
  PartialEulerAux.coeff_mul_eq_of_coeff_le_eq (fun _ _ => rfl) fun _ hi =>
    coeff_mkTriangular_eq_sum hF (by omega)

noncomputable def shiftPosQPochhammer (r m : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range m, (1 + PowerSeries.X ^ (r + i + 1))

@[simp]
theorem shiftPosQPochhammer_zero_right (r : ℕ) : shiftPosQPochhammer r 0 = 1 := rfl

theorem shiftPosQPochhammer_zero_left (m : ℕ) :
    shiftPosQPochhammer 0 m = posQPochhammer m := by
  unfold shiftPosQPochhammer posQPochhammer
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.zero_add]

theorem shiftPosQPochhammer_succ_right (r m : ℕ) :
    shiftPosQPochhammer r (m + 1) =
      shiftPosQPochhammer r m * (1 + PowerSeries.X ^ (r + m + 1)) :=
  Finset.prod_range_succ _ m

theorem shiftPosQPochhammer_succ_left (r m : ℕ) :
    shiftPosQPochhammer r (m + 1) =
      (1 + PowerSeries.X ^ (r + 1)) * shiftPosQPochhammer (r + 1) m := by
  unfold shiftPosQPochhammer
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  omega

@[simp]
theorem constantCoeff_shiftPosQPochhammer (r m : ℕ) :
    PowerSeries.constantCoeff (shiftPosQPochhammer r m) = 1 := by
  unfold shiftPosQPochhammer
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega : r + i + 1 ≠ 0), add_zero]

theorem shiftPosQPochhammer_mul_invOfUnit (r m : ℕ) :
    shiftPosQPochhammer r m * PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 = 1 :=
  PowerSeries.mul_invOfUnit (shiftPosQPochhammer r m) 1
    ((constantCoeff_shiftPosQPochhammer r m).trans Units.val_one.symm)

theorem invOfUnit_mul_shiftPosQPochhammer (r m : ℕ) :
    PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 * shiftPosQPochhammer r m = 1 :=
  PowerSeries.invOfUnit_mul (shiftPosQPochhammer r m) 1
    ((constantCoeff_shiftPosQPochhammer r m).trans Units.val_one.symm)

theorem one_add_last_mul_invOfUnit_shift (r m : ℕ) :
    (1 + PowerSeries.X ^ (r + m + 1)) *
        PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 =
      PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 := by
  calc
    (1 + PowerSeries.X ^ (r + m + 1)) *
          PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1
        = (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 * shiftPosQPochhammer r m) *
            ((1 + PowerSeries.X ^ (r + m + 1)) *
              PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) := by
          rw [invOfUnit_mul_shiftPosQPochhammer, one_mul]
    _ = PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 *
          ((shiftPosQPochhammer r m * (1 + PowerSeries.X ^ (r + m + 1))) *
            PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) := by ring
    _ = PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 := by
          rw [← shiftPosQPochhammer_succ_right, shiftPosQPochhammer_mul_invOfUnit, mul_one]

theorem X_pow_mul_invOfUnit_shift_succ (r m : ℕ) :
    PowerSeries.X ^ (r + m + 1) *
        PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 =
      PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 -
        PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 := by
  calc
    PowerSeries.X ^ (r + m + 1) *
          PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1
        = (1 + PowerSeries.X ^ (r + m + 1)) *
            PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 -
          PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 := by ring
    _ = PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1 -
          PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 := by
          rw [one_add_last_mul_invOfUnit_shift]

theorem one_add_head_mul_invOfUnit_shift (r m : ℕ) :
    (1 + PowerSeries.X ^ (r + 1)) *
        PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1 =
      PowerSeries.invOfUnit (shiftPosQPochhammer (r + 1) m) 1 := by
  calc
    (1 + PowerSeries.X ^ (r + 1)) *
          PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1
        = (PowerSeries.invOfUnit (shiftPosQPochhammer (r + 1) m) 1 *
            shiftPosQPochhammer (r + 1) m) *
            ((1 + PowerSeries.X ^ (r + 1)) *
              PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) := by
          rw [invOfUnit_mul_shiftPosQPochhammer, one_mul]
    _ = PowerSeries.invOfUnit (shiftPosQPochhammer (r + 1) m) 1 *
          (((1 + PowerSeries.X ^ (r + 1)) * shiftPosQPochhammer (r + 1) m) *
            PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) := by ring
    _ = PowerSeries.invOfUnit (shiftPosQPochhammer (r + 1) m) 1 := by
          rw [← shiftPosQPochhammer_succ_left, shiftPosQPochhammer_mul_invOfUnit, mul_one]

noncomputable def omegaTerm (r m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X ^ ((2 * r + 1) * m) : PowerSeries ℤ) *
    (PowerSeries.C ((-1 : ℤ) ^ m) *
      PowerSeries.expand 2 (Nat.succ_ne_zero 1)
        (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1))

noncomputable def omegaSeries (r : ℕ) : PowerSeries ℤ :=
  mkTriangular (omegaTerm r)

theorem coeff_omegaTerm_eq_zero_of_lt (r : ℕ) : ∀ m d, d < m → (omegaTerm r m).coeff d = 0 := by
  intro m d hd
  have hle : m ≤ (2 * r + 1) * m := Nat.le_mul_of_pos_left m (by omega)
  rw [omegaTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

@[simp]
theorem omegaTerm_zero (r : ℕ) : omegaTerm r 0 = 1 := by
  simp [omegaTerm]

theorem one_add_even_mul_omegaTerm_step (r m : ℕ) :
    (1 + PowerSeries.X ^ (2 * r + 2)) *
        (omegaTerm r (m + 1) + PowerSeries.X ^ (2 * r + 1) * omegaTerm r m) =
      PowerSeries.X ^ (4 * r + 3) * omegaTerm (r + 1) m := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  unfold omegaTerm
  have hcs : PowerSeries.C ((-1 : ℤ) ^ (m + 1)) = -PowerSeries.C ((-1 : ℤ) ^ m) := by
    rw [pow_succ, mul_neg_one, map_neg]
  have hxp : (PowerSeries.X : PowerSeries ℤ) ^ (2 * r + 1) *
      PowerSeries.X ^ ((2 * r + 1) * m) = PowerSeries.X ^ ((2 * r + 1) * (m + 1)) := by
    rw [← pow_add]; congr 1; ring
  have hexp_sub :
      PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1) -
        PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) =
      PowerSeries.X ^ (2 * r + 2 * m + 2) *
        PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) := by
    rw [← map_sub, ← X_pow_mul_invOfUnit_shift_succ, map_mul, map_pow, PowerSeries.expand_X,
      ← pow_mul]
    congr 2; omega
  have hexp_head :
      (1 + PowerSeries.X ^ (2 * r + 2)) *
        PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1) =
      PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer (r + 1) m) 1) := by
    have h1 : (1 + PowerSeries.X ^ (2 * r + 2) : PowerSeries ℤ) =
        PowerSeries.expand 2 h2 (1 + PowerSeries.X ^ (r + 1)) := by
      rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2
    rw [h1, ← map_mul, one_add_head_mul_invOfUnit_shift]
  have hx_comb :
      (PowerSeries.X : PowerSeries ℤ) ^ ((2 * r + 1) * (m + 1)) *
        PowerSeries.X ^ (2 * r + 2 * m + 2) =
      PowerSeries.X ^ (4 * r + 3) * PowerSeries.X ^ ((2 * (r + 1) + 1) * m) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hcs]
  calc
    (1 + PowerSeries.X ^ (2 * r + 2)) *
        (PowerSeries.X ^ ((2 * r + 1) * (m + 1)) *
            (-PowerSeries.C ((-1 : ℤ) ^ m) *
              PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1)) +
          PowerSeries.X ^ (2 * r + 1) *
            (PowerSeries.X ^ ((2 * r + 1) * m) *
              (PowerSeries.C ((-1 : ℤ) ^ m) *
                PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1))))
        = PowerSeries.C ((-1 : ℤ) ^ m) *
            (PowerSeries.X ^ ((2 * r + 1) * (m + 1)) *
              ((1 + PowerSeries.X ^ (2 * r + 2)) *
                (PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1) -
                  PowerSeries.expand 2 h2
                    (PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1)))) := by
          have : PowerSeries.X ^ (2 * r + 1) *
              (PowerSeries.X ^ ((2 * r + 1) * m) *
                (PowerSeries.C ((-1 : ℤ) ^ m) *
                  PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1))) =
              PowerSeries.X ^ ((2 * r + 1) * (m + 1)) *
                (PowerSeries.C ((-1 : ℤ) ^ m) *
                  PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (shiftPosQPochhammer r m) 1)) := by
            rw [← mul_assoc, hxp]
          rw [this]; ring
    _ = PowerSeries.C ((-1 : ℤ) ^ m) *
          ((PowerSeries.X ^ ((2 * r + 1) * (m + 1)) * PowerSeries.X ^ (2 * r + 2 * m + 2)) *
            ((1 + PowerSeries.X ^ (2 * r + 2)) *
              PowerSeries.expand 2 h2
                (PowerSeries.invOfUnit (shiftPosQPochhammer r (m + 1)) 1))) := by
          rw [hexp_sub]; ring
    _ = PowerSeries.X ^ (4 * r + 3) *
          (PowerSeries.X ^ ((2 * (r + 1) + 1) * m) *
            (PowerSeries.C ((-1 : ℤ) ^ m) *
              PowerSeries.expand 2 h2
                (PowerSeries.invOfUnit (shiftPosQPochhammer (r + 1) m) 1))) := by
          rw [hx_comb, hexp_head]; ring

theorem omegaSeries_step (r : ℕ) :
    (1 + PowerSeries.X ^ (2 * r + 2)) * ((1 + PowerSeries.X ^ (2 * r + 1)) * omegaSeries r) =
      (1 + PowerSeries.X ^ (2 * r + 2)) + PowerSeries.X ^ (4 * r + 3) * omegaSeries (r + 1) := by
  ext d
  set N := d + 1
  rw [omegaSeries, omegaSeries, ← mul_assoc,
    coeff_mul_mkTriangular_eq_sum (coeff_omegaTerm_eq_zero_of_lt r) _ (N := N + 1) (by omega),
    map_add,
    coeff_mul_mkTriangular_eq_sum (coeff_omegaTerm_eq_zero_of_lt (r + 1)) _ (N := N) (by omega)]
  have hsplit :
      ((1 + PowerSeries.X ^ (2 * r + 2)) * (1 + PowerSeries.X ^ (2 * r + 1))) *
          (∑ m ∈ Finset.range (N + 1), omegaTerm r m) =
        (1 + PowerSeries.X ^ (2 * r + 2)) +
          PowerSeries.X ^ (4 * r + 3) * (∑ m ∈ Finset.range N, omegaTerm (r + 1) m) +
          (1 + PowerSeries.X ^ (2 * r + 2)) * (PowerSeries.X ^ (2 * r + 1) * omegaTerm r N) := by
    have hs1 : ∑ m ∈ Finset.range (N + 1), omegaTerm r m =
        (∑ m ∈ Finset.range N, omegaTerm r (m + 1)) + 1 := by
      rw [Finset.sum_range_succ', omegaTerm_zero]
    have hs2 : PowerSeries.X ^ (2 * r + 1) * (∑ m ∈ Finset.range (N + 1), omegaTerm r m) =
        (∑ m ∈ Finset.range N, PowerSeries.X ^ (2 * r + 1) * omegaTerm r m) +
          PowerSeries.X ^ (2 * r + 1) * omegaTerm r N := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
    have hmid :
        (∑ m ∈ Finset.range N,
          (1 + PowerSeries.X ^ (2 * r + 2)) *
            (omegaTerm r (m + 1) + PowerSeries.X ^ (2 * r + 1) * omegaTerm r m)) =
        (1 + PowerSeries.X ^ (2 * r + 2)) *
          ((∑ m ∈ Finset.range N, omegaTerm r (m + 1)) +
            (∑ m ∈ Finset.range N, PowerSeries.X ^ (2 * r + 1) * omegaTerm r m)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    calc
      ((1 + PowerSeries.X ^ (2 * r + 2)) * (1 + PowerSeries.X ^ (2 * r + 1))) *
            (∑ m ∈ Finset.range (N + 1), omegaTerm r m)
          = (1 + PowerSeries.X ^ (2 * r + 2)) *
              ((∑ m ∈ Finset.range (N + 1), omegaTerm r m) +
                PowerSeries.X ^ (2 * r + 1) * (∑ m ∈ Finset.range (N + 1), omegaTerm r m)) := by
            ring
      _ = (1 + PowerSeries.X ^ (2 * r + 2)) +
            (∑ m ∈ Finset.range N,
              (1 + PowerSeries.X ^ (2 * r + 2)) *
                (omegaTerm r (m + 1) + PowerSeries.X ^ (2 * r + 1) * omegaTerm r m)) +
            (1 + PowerSeries.X ^ (2 * r + 2)) * (PowerSeries.X ^ (2 * r + 1) * omegaTerm r N) := by
            rw [hs2, hs1, hmid]
            ring
      _ = (1 + PowerSeries.X ^ (2 * r + 2)) +
            PowerSeries.X ^ (4 * r + 3) * (∑ m ∈ Finset.range N, omegaTerm (r + 1) m) +
            (1 + PowerSeries.X ^ (2 * r + 2)) * (PowerSeries.X ^ (2 * r + 1) * omegaTerm r N) := by
            simp_rw [one_add_even_mul_omegaTerm_step, ← Finset.mul_sum]
  have htail : ((1 + PowerSeries.X ^ (2 * r + 2)) *
      (PowerSeries.X ^ (2 * r + 1) * omegaTerm r N)).coeff d = 0 := by
    unfold omegaTerm
    have hrew : (1 + PowerSeries.X ^ (2 * r + 2)) *
        (PowerSeries.X ^ (2 * r + 1) *
          (PowerSeries.X ^ ((2 * r + 1) * N) *
            (PowerSeries.C ((-1 : ℤ) ^ N) *
              PowerSeries.expand 2 (Nat.succ_ne_zero 1)
                (PowerSeries.invOfUnit (shiftPosQPochhammer r N) 1)))) =
        PowerSeries.X ^ ((2 * r + 1) * (N + 1)) *
          ((1 + PowerSeries.X ^ (2 * r + 2)) *
            (PowerSeries.C ((-1 : ℤ) ^ N) *
              PowerSeries.expand 2 (Nat.succ_ne_zero 1)
                (PowerSeries.invOfUnit (shiftPosQPochhammer r N) 1))) := by
      have : (PowerSeries.X : PowerSeries ℤ) ^ (2 * r + 1) * PowerSeries.X ^ ((2 * r + 1) * N) =
          PowerSeries.X ^ ((2 * r + 1) * (N + 1)) := by
        rw [← pow_add]; congr 1; ring
      calc
        _ = (1 + PowerSeries.X ^ (2 * r + 2)) *
              ((PowerSeries.X ^ (2 * r + 1) * PowerSeries.X ^ ((2 * r + 1) * N)) *
                (PowerSeries.C ((-1 : ℤ) ^ N) *
                  PowerSeries.expand 2 (Nat.succ_ne_zero 1)
                    (PowerSeries.invOfUnit (shiftPosQPochhammer r N) 1))) := by ring
        _ = _ := by rw [this]; ring
    have hle : N + 1 ≤ (2 * r + 1) * (N + 1) := Nat.le_mul_of_pos_left (N + 1) (by omega)
    rw [hrew, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hsplit, map_add, map_add, htail, add_zero]

noncomputable def omegaState (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ (r * (2 * r + 1)) *
    PowerSeries.invOfUnit (posQPochhammer (2 * r)) 1 * omegaSeries r

theorem omegaState_step (r : ℕ) :
    omegaState r =
      PowerSeries.X ^ (r * (2 * r + 1)) *
          PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1 +
        omegaState (r + 1) := by
  have h1 := one_add_X_pow_mul_invOfUnit_posQPochhammer_succ (2 * r + 1)
  have h2 := one_add_X_pow_mul_invOfUnit_posQPochhammer_succ (2 * r)
  have hstep := congrArg
    (fun u => PowerSeries.X ^ (r * (2 * r + 1)) *
      PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1 * u)
    (omegaSeries_step r)
  have hlhs :
      PowerSeries.X ^ (r * (2 * r + 1)) *
          PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1 *
          ((1 + PowerSeries.X ^ (2 * r + 2)) * ((1 + PowerSeries.X ^ (2 * r + 1)) * omegaSeries r)) =
        omegaState r := by
    calc
      PowerSeries.X ^ (r * (2 * r + 1)) *
            PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1 *
            ((1 + PowerSeries.X ^ (2 * r + 2)) * ((1 + PowerSeries.X ^ (2 * r + 1)) * omegaSeries r))
          = PowerSeries.X ^ (r * (2 * r + 1)) *
              ((1 + PowerSeries.X ^ (2 * r + 1)) *
                ((1 + PowerSeries.X ^ (2 * r + 2)) *
                  PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1)) * omegaSeries r := by
            ring
      _ = PowerSeries.X ^ (r * (2 * r + 1)) *
            ((1 + PowerSeries.X ^ (2 * r + 1)) *
              PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1) * omegaSeries r := by
            rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, h1]
      _ = omegaState r := by
            rw [h2]; rfl
  have hrhs :
      PowerSeries.X ^ (r * (2 * r + 1)) *
          PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1 *
          ((1 + PowerSeries.X ^ (2 * r + 2)) + PowerSeries.X ^ (4 * r + 3) * omegaSeries (r + 1)) =
        PowerSeries.X ^ (r * (2 * r + 1)) *
            PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1 +
          omegaState (r + 1) := by
    have hexp : (PowerSeries.X : PowerSeries ℤ) ^ (r * (2 * r + 1)) * PowerSeries.X ^ (4 * r + 3) =
        PowerSeries.X ^ ((r + 1) * (2 * (r + 1) + 1)) := by
      rw [← pow_add]; congr 1; ring
    rw [mul_add]
    congr 1
    · calc
        PowerSeries.X ^ (r * (2 * r + 1)) *
              PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1 *
              (1 + PowerSeries.X ^ (2 * r + 2))
            = PowerSeries.X ^ (r * (2 * r + 1)) *
                ((1 + PowerSeries.X ^ (2 * r + 2)) *
                  PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1) := by ring
        _ = PowerSeries.X ^ (r * (2 * r + 1)) *
              PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1 := by
              rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, h1]
    · unfold omegaState
      calc
        PowerSeries.X ^ (r * (2 * r + 1)) *
              PowerSeries.invOfUnit (posQPochhammer (2 * r + 2)) 1 *
              (PowerSeries.X ^ (4 * r + 3) * omegaSeries (r + 1))
            = (PowerSeries.X ^ (r * (2 * r + 1)) * PowerSeries.X ^ (4 * r + 3)) *
                PowerSeries.invOfUnit (posQPochhammer (2 * (r + 1))) 1 * omegaSeries (r + 1) := by
              rw [show 2 * (r + 1) = 2 * r + 2 by omega]; ring
        _ = _ := by rw [hexp]
  rwa [hlhs, hrhs] at hstep

theorem omegaSeries_zero_eq_sum_add_state (R : ℕ) :
    omegaSeries 0 =
      (∑ r ∈ Finset.range R,
        PowerSeries.X ^ (r * (2 * r + 1)) *
          PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1) +
        omegaState R := by
  induction R with
  | zero =>
    simp [omegaState]
  | succ R ih =>
    rw [ih, omegaState_step R, Finset.sum_range_succ, add_assoc]

noncomputable def phiTerm (j k n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X ^ (n * (n - 1) / 2 + k * n) : PowerSeries ℤ) *
    (PowerSeries.C ((-1 : ℤ) ^ n) * PowerSeries.invOfUnit (shiftPosQPochhammer j n) 1)

noncomputable def phiSeries (j k : ℕ) : PowerSeries ℤ :=
  mkTriangular (phiTerm j k)

theorem coeff_phiTerm_eq_zero_of_lt {j k : ℕ} (hk : 1 ≤ k) :
    ∀ n d, d < n → (phiTerm j k n).coeff d = 0 := by
  intro n d hd
  have hle : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  rw [phiTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

@[simp]
theorem phiTerm_zero (j k : ℕ) : phiTerm j k 0 = 1 := by
  simp [phiTerm]

theorem sum_range_two_mul {A : Type*} [AddCommMonoid A] (f : ℕ → A) (R : ℕ) :
    ∑ n ∈ Finset.range (2 * R), f n = ∑ r ∈ Finset.range R, (f (2 * r) + f (2 * r + 1)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show 2 * (R + 1) = 2 * R + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem phiTerm_zero_one_pair (r : ℕ) :
    phiTerm 0 1 (2 * r) + phiTerm 0 1 (2 * r + 1) =
      PowerSeries.X ^ (r * (2 * r + 1)) *
        PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1 := by
  unfold phiTerm
  rw [shiftPosQPochhammer_zero_left, shiftPosQPochhammer_zero_left]
  have hev : (2 * r) * (2 * r - 1) / 2 + 1 * (2 * r) = r * (2 * r + 1) := by
    rw [Nat.one_mul, PartialEulerAux.tri_pred_add (2 * r)]
    have : (2 * r + 1) * (2 * r) = (r * (2 * r + 1)) * 2 := by ring
    rw [this, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
  have hod : (2 * r + 1) * (2 * r + 1 - 1) / 2 + 1 * (2 * r + 1) =
      r * (2 * r + 1) + (2 * r + 1) := by
    rw [Nat.add_sub_cancel, Nat.one_mul]
    have : (2 * r + 1) * (2 * r) = (r * (2 * r + 1)) * 2 := by ring
    rw [this, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
  have hc0 : PowerSeries.C ((-1 : ℤ) ^ (2 * r)) = 1 := by simp
  have hc1 : PowerSeries.C ((-1 : ℤ) ^ (2 * r + 1)) = -1 := by simp [pow_succ]
  rw [hev, hod, hc0, hc1, one_mul, neg_one_mul, pow_add]
  have hstep := X_pow_mul_invOfUnit_posQPochhammer_succ (2 * r)
  calc
    PowerSeries.X ^ (r * (2 * r + 1)) * PowerSeries.invOfUnit (posQPochhammer (2 * r)) 1 +
        PowerSeries.X ^ (r * (2 * r + 1)) * PowerSeries.X ^ (2 * r + 1) *
          (-PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1)
        = PowerSeries.X ^ (r * (2 * r + 1)) *
            (PowerSeries.invOfUnit (posQPochhammer (2 * r)) 1 -
              PowerSeries.X ^ (2 * r + 1) *
                PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1) := by ring
    _ = PowerSeries.X ^ (r * (2 * r + 1)) *
          PowerSeries.invOfUnit (posQPochhammer (2 * r + 1)) 1 := by
          rw [hstep]; ring

theorem omegaSeries_zero_eq_phiSeries_zero_one : omegaSeries 0 = phiSeries 0 1 := by
  ext d
  set R := d + 1
  rw [omegaSeries_zero_eq_sum_add_state R, map_add,
    phiSeries, coeff_mkTriangular_eq_sum (coeff_phiTerm_eq_zero_of_lt (by omega)) (N := 2 * R)
      (by omega),
    sum_range_two_mul]
  have hst : (omegaState R).coeff d = 0 := by
    unfold omegaState
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right]
    have : R ≤ R * (2 * R + 1) := Nat.le_mul_of_pos_right R (by omega)
    omega
  rw [hst, add_zero]
  simp_rw [phiTerm_zero_one_pair]

theorem one_add_head_mul_phiTerm_succ (j k m : ℕ) :
    (1 + PowerSeries.X ^ (j + 1)) * phiTerm j k (m + 1) =
      -(PowerSeries.X ^ k * phiTerm (j + 1) (k + 1) m) := by
  unfold phiTerm
  have hexp : (m + 1) * (m + 1 - 1) / 2 + k * (m + 1) =
      k + (m * (m - 1) / 2 + (k + 1) * m) := by
    rw [Nat.add_sub_cancel, ← PartialEulerAux.tri_pred_add m]
    ring
  have hcs : PowerSeries.C ((-1 : ℤ) ^ (m + 1)) = -PowerSeries.C ((-1 : ℤ) ^ m) := by
    rw [pow_succ, mul_neg_one, map_neg]
  rw [hexp, pow_add PowerSeries.X k, hcs]
  calc
    (1 + PowerSeries.X ^ (j + 1)) *
        (PowerSeries.X ^ k * PowerSeries.X ^ (m * (m - 1) / 2 + (k + 1) * m) *
          (-PowerSeries.C ((-1 : ℤ) ^ m) *
            PowerSeries.invOfUnit (shiftPosQPochhammer j (m + 1)) 1))
        = -(PowerSeries.X ^ k *
            (PowerSeries.X ^ (m * (m - 1) / 2 + (k + 1) * m) *
              (PowerSeries.C ((-1 : ℤ) ^ m) *
                ((1 + PowerSeries.X ^ (j + 1)) *
                  PowerSeries.invOfUnit (shiftPosQPochhammer j (m + 1)) 1)))) := by ring
    _ = -(PowerSeries.X ^ k *
          (PowerSeries.X ^ (m * (m - 1) / 2 + (k + 1) * m) *
            (PowerSeries.C ((-1 : ℤ) ^ m) *
              PowerSeries.invOfUnit (shiftPosQPochhammer (j + 1) m) 1))) := by
          rw [one_add_head_mul_invOfUnit_shift]

theorem phiSeries_head_step {j k : ℕ} (hk : 1 ≤ k) :
    (1 + PowerSeries.X ^ (j + 1)) * phiSeries j k =
      (1 + PowerSeries.X ^ (j + 1)) - PowerSeries.X ^ k * phiSeries (j + 1) (k + 1) := by
  ext d
  set N := d + 1
  rw [phiSeries, phiSeries,
    coeff_mul_mkTriangular_eq_sum (coeff_phiTerm_eq_zero_of_lt hk) _ (N := N + 1) (by omega),
    map_sub,
    coeff_mul_mkTriangular_eq_sum (coeff_phiTerm_eq_zero_of_lt (by omega)) _ (N := N) (by omega)]
  rw [Finset.sum_range_succ', phiTerm_zero, mul_add, mul_one, Finset.mul_sum]
  simp_rw [one_add_head_mul_phiTerm_succ, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [map_add, map_neg]; ring

theorem phiTerm_last_step (j k m : ℕ) :
    phiTerm j k (m + 1) + PowerSeries.X ^ k * phiTerm j (k + 1) m +
        PowerSeries.X ^ j * phiTerm j (k + 1) (m + 1) = 0 := by
  unfold phiTerm
  have hexp1 : k + (m * (m - 1) / 2 + (k + 1) * m) =
      (m + 1) * (m + 1 - 1) / 2 + k * (m + 1) := by
    rw [Nat.add_sub_cancel, ← PartialEulerAux.tri_pred_add m]
    ring
  have hexp2 : ((m + 1) * (m + 1 - 1) / 2 + k * (m + 1)) + (j + m + 1) =
      j + ((m + 1) * (m + 1 - 1) / 2 + (k + 1) * (m + 1)) := by
    rw [Nat.add_sub_cancel]; ring
  have hcs : PowerSeries.C ((-1 : ℤ) ^ (m + 1)) = -PowerSeries.C ((-1 : ℤ) ^ m) := by
    rw [pow_succ, mul_neg_one, map_neg]
  have hinv := X_pow_mul_invOfUnit_shift_succ j m
  have ht2 :
      PowerSeries.X ^ k *
        (PowerSeries.X ^ (m * (m - 1) / 2 + (k + 1) * m) *
          (PowerSeries.C ((-1 : ℤ) ^ m) *
            PowerSeries.invOfUnit (shiftPosQPochhammer j m) 1)) =
      PowerSeries.X ^ ((m + 1) * (m + 1 - 1) / 2 + k * (m + 1)) *
        (PowerSeries.C ((-1 : ℤ) ^ m) *
          PowerSeries.invOfUnit (shiftPosQPochhammer j m) 1) := by
    rw [← mul_assoc, ← pow_add, hexp1]
  have ht3 :
      PowerSeries.X ^ j *
        (PowerSeries.X ^ ((m + 1) * (m + 1 - 1) / 2 + (k + 1) * (m + 1)) *
          (PowerSeries.C ((-1 : ℤ) ^ (m + 1)) *
            PowerSeries.invOfUnit (shiftPosQPochhammer j (m + 1)) 1)) =
      -(PowerSeries.C ((-1 : ℤ) ^ m) *
        PowerSeries.X ^ ((m + 1) * (m + 1 - 1) / 2 + k * (m + 1)) *
        (PowerSeries.X ^ (j + m + 1) *
          PowerSeries.invOfUnit (shiftPosQPochhammer j (m + 1)) 1)) := by
    rw [hcs, ← mul_assoc, ← pow_add, ← hexp2, pow_add]
    ring
  rw [ht2, ht3, hinv, hcs]
  ring

theorem phiSeries_last_step {j k : ℕ} (hk : 1 ≤ k) :
    phiSeries j k =
      (1 + PowerSeries.X ^ j) -
        (PowerSeries.X ^ j + PowerSeries.X ^ k) * phiSeries j (k + 1) := by
  ext d
  set N := d + 1
  have hk1 : 1 ≤ k + 1 := by omega
  rw [phiSeries, phiSeries,
    coeff_mkTriangular_eq_sum (coeff_phiTerm_eq_zero_of_lt hk) (N := N + 1) (by omega),
    map_sub,
    coeff_mul_mkTriangular_eq_sum (coeff_phiTerm_eq_zero_of_lt hk1) _ (N := N + 1) (by omega)]
  have hsum_zero :
      (∑ m ∈ Finset.range (N + 1), phiTerm j k m) +
        (PowerSeries.X ^ j + PowerSeries.X ^ k) *
          (∑ m ∈ Finset.range (N + 1), phiTerm j (k + 1) m) =
      (1 + PowerSeries.X ^ j) + PowerSeries.X ^ k * phiTerm j (k + 1) N := by
    have hs1 : ∑ m ∈ Finset.range (N + 1), phiTerm j k m =
        (∑ m ∈ Finset.range N, phiTerm j k (m + 1)) + 1 := by
      rw [Finset.sum_range_succ', phiTerm_zero]
    have hs2 : PowerSeries.X ^ j * (∑ m ∈ Finset.range (N + 1), phiTerm j (k + 1) m) =
        (∑ m ∈ Finset.range N, PowerSeries.X ^ j * phiTerm j (k + 1) (m + 1)) +
          PowerSeries.X ^ j := by
      rw [Finset.sum_range_succ', phiTerm_zero, mul_add, mul_one, Finset.mul_sum]
    have hs3 : PowerSeries.X ^ k * (∑ m ∈ Finset.range (N + 1), phiTerm j (k + 1) m) =
        (∑ m ∈ Finset.range N, PowerSeries.X ^ k * phiTerm j (k + 1) m) +
          PowerSeries.X ^ k * phiTerm j (k + 1) N := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hcomb :
        (∑ m ∈ Finset.range N, phiTerm j k (m + 1)) +
          (∑ m ∈ Finset.range N, PowerSeries.X ^ k * phiTerm j (k + 1) m) +
          (∑ m ∈ Finset.range N, PowerSeries.X ^ j * phiTerm j (k + 1) (m + 1)) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun m _ => phiTerm_last_step j k m
    calc
      (∑ m ∈ Finset.range (N + 1), phiTerm j k m) +
            (PowerSeries.X ^ j + PowerSeries.X ^ k) *
              (∑ m ∈ Finset.range (N + 1), phiTerm j (k + 1) m)
          = (∑ m ∈ Finset.range (N + 1), phiTerm j k m) +
              PowerSeries.X ^ j * (∑ m ∈ Finset.range (N + 1), phiTerm j (k + 1) m) +
              PowerSeries.X ^ k * (∑ m ∈ Finset.range (N + 1), phiTerm j (k + 1) m) := by ring
      _ = ((∑ m ∈ Finset.range N, phiTerm j k (m + 1)) +
              (∑ m ∈ Finset.range N, PowerSeries.X ^ k * phiTerm j (k + 1) m) +
              (∑ m ∈ Finset.range N, PowerSeries.X ^ j * phiTerm j (k + 1) (m + 1))) +
            (1 + PowerSeries.X ^ j) + PowerSeries.X ^ k * phiTerm j (k + 1) N := by
            rw [hs1, hs2, hs3]; ring
      _ = (1 + PowerSeries.X ^ j) + PowerSeries.X ^ k * phiTerm j (k + 1) N := by
            rw [hcomb, zero_add]
  have htail : (PowerSeries.X ^ k * phiTerm j (k + 1) N).coeff d = 0 := by
    unfold phiTerm
    rw [← mul_assoc, ← pow_add, PowerSeries.coeff_X_pow_mul', ite_eq_right]
    have : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N hk1
    omega
  have hc := congrArg (fun f : PowerSeries ℤ => f.coeff d) hsum_zero
  rw [map_add, map_add, htail, add_zero] at hc
  linarith

theorem phiSeries_diag_step (j : ℕ) :
    phiSeries j (2 * j + 1) =
      (1 - PowerSeries.X ^ (2 * j + 1)) +
        PowerSeries.X ^ (3 * j + 2) * phiSeries (j + 1) (2 * (j + 1) + 1) := by
  have hh := phiSeries_head_step (j := j) (k := 2 * j + 1) (by omega)
  have hl := phiSeries_last_step (j := j + 1) (k := 2 * j + 2) (by omega)
  have hfac : (PowerSeries.X ^ (j + 1) + PowerSeries.X ^ (2 * j + 2) : PowerSeries ℤ) =
      (1 + PowerSeries.X ^ (j + 1)) * PowerSeries.X ^ (j + 1) := by
    rw [add_mul, one_mul, ← pow_add, show j + 1 + (j + 1) = 2 * j + 2 by omega]
  have hcomb :
      (1 + PowerSeries.X ^ (j + 1)) * phiSeries j (2 * j + 1) =
        (1 + PowerSeries.X ^ (j + 1)) *
          ((1 - PowerSeries.X ^ (2 * j + 1)) +
            PowerSeries.X ^ (3 * j + 2) * phiSeries (j + 1) (2 * (j + 1) + 1)) := by
    have hx : (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1) * PowerSeries.X ^ (j + 1) =
        PowerSeries.X ^ (3 * j + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hh, hl, hfac, show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega]
    calc
      (1 + PowerSeries.X ^ (j + 1)) -
          PowerSeries.X ^ (2 * j + 1) *
            (1 + PowerSeries.X ^ (j + 1) -
              (1 + PowerSeries.X ^ (j + 1)) * PowerSeries.X ^ (j + 1) *
                phiSeries (j + 1) (2 * (j + 1) + 1))
          = (1 + PowerSeries.X ^ (j + 1)) *
              ((1 - PowerSeries.X ^ (2 * j + 1)) +
                (PowerSeries.X ^ (2 * j + 1) * PowerSeries.X ^ (j + 1)) *
                  phiSeries (j + 1) (2 * (j + 1) + 1)) := by ring
      _ = _ := by rw [hx]
  have hc0 : PowerSeries.constantCoeff (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ) =
      ((1 : ℤˣ) : ℤ) := by
    simp [zero_pow (Nat.succ_ne_zero j)]
  have hinv := PowerSeries.invOfUnit_mul (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ) 1 hc0
  have hmul := congrArg
    (fun u => PowerSeries.invOfUnit (1 + PowerSeries.X ^ (j + 1) : PowerSeries ℤ) 1 * u) hcomb
  simpa only [← mul_assoc, hinv, one_mul] using hmul

theorem pent_pos_exp_succ (j : ℕ) :
    j * (3 * j + 1) / 2 + (3 * j + 2) = (j + 1) * (3 * (j + 1) + 1) / 2 := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) * (3 * (m + m) + 1) = 2 * (m * (6 * m + 1)) := by ring
    have h2 : (m + m + 1) * (3 * (m + m + 1) + 1) = 2 * ((2 * m + 1) * (3 * m + 2)) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    ring
  · have h1 : (2 * m + 1) * (3 * (2 * m + 1) + 1) = 2 * ((2 * m + 1) * (3 * m + 2)) := by ring
    have h2 : (2 * m + 1 + 1) * (3 * (2 * m + 1 + 1) + 1) =
        2 * ((m + 1) * (6 * m + 7)) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    ring

noncomputable def fineTerm (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ (j * (3 * j + 1) / 2) * (1 - PowerSeries.X ^ (2 * j + 1))

theorem le_pent_pos_exp (j : ℕ) : j ≤ j * (3 * j + 1) / 2 := by
  have : 2 * j ≤ j * (3 * j + 1) := by
    rcases j with _ | j
    · simp
    · nlinarith
  omega

theorem coeff_fineTerm_eq_zero_of_lt : ∀ j d, d < j → (fineTerm j).coeff d = 0 := by
  intro j d hd
  have hle := le_pent_pos_exp j
  rw [fineTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

theorem phiSeries_zero_one_eq_sum_fineTerm (J : ℕ) :
    phiSeries 0 1 =
      (∑ j ∈ Finset.range J, fineTerm j) +
        PowerSeries.X ^ (J * (3 * J + 1) / 2) * phiSeries J (2 * J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih, phiSeries_diag_step J, mul_add, ← mul_assoc, ← pow_add, pent_pos_exp_succ,
      Finset.sum_range_succ, ← fineTerm, add_assoc]

theorem omegaSeries_zero_eq_mkTriangular_fineTerm :
    omegaSeries 0 = mkTriangular fineTerm := by
  ext d
  set J := d + 1
  rw [omegaSeries_zero_eq_phiSeries_zero_one,
    coeff_mkTriangular_eq_sum coeff_fineTerm_eq_zero_of_lt (N := J) (by omega),
    phiSeries_zero_one_eq_sum_fineTerm J, map_add]
  have hrem : (PowerSeries.X ^ (J * (3 * J + 1) / 2) * phiSeries J (2 * J + 1)).coeff d = 0 := by
    have hle := le_pent_pos_exp J
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hrem, add_zero]

/-! ### 4. `gSeries` Parity Bisection & Bilateral Quadratic Decompositions -/

noncomputable def gTerm (k m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X ^ ((2 * k + 1) * m) : PowerSeries ℤ) *
    (PowerSeries.C ((-1 : ℤ) ^ m) *
      PowerSeries.expand 2 (Nat.succ_ne_zero 1)
        (PowerSeries.invOfUnit (posQPochhammer m) 1))

noncomputable def gSeries (k : ℕ) : PowerSeries ℤ :=
  mkTriangular (gTerm k)

theorem coeff_gTerm_eq_zero_of_lt (k : ℕ) : ∀ m d, d < m → (gTerm k m).coeff d = 0 := by
  intro m d hd
  have hle : m ≤ (2 * k + 1) * m := Nat.le_mul_of_pos_left m (by omega)
  rw [gTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

@[simp]
theorem gTerm_zero (k : ℕ) : gTerm k 0 = 1 := by
  simp [gTerm]

theorem gSeries_zero_eq_fine : gSeries 0 = mkTriangular fineTerm := by
  have h : gTerm 0 = omegaTerm 0 := by
    funext m
    simp [gTerm, omegaTerm, shiftPosQPochhammer_zero_left]
  rw [gSeries, h, ← omegaSeries, omegaSeries_zero_eq_mkTriangular_fineTerm]

theorem gTerm_even (k n : ℕ) :
    gTerm k (2 * n) =
      PowerSeries.expand 2 (Nat.succ_ne_zero 1) (balaFalseThetaParamTerm (2 * k + 1) 0 n) := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  unfold gTerm balaFalseThetaParamTerm
  have hc : PowerSeries.C ((-1 : ℤ) ^ (2 * n)) = 1 := by simp
  rw [hc, one_mul, Nat.add_zero, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
  congr 2; ring

theorem coeff_two_mul_gTerm_odd (k n d : ℕ) :
    (gTerm k (2 * n + 1)).coeff (2 * d) = 0 := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  unfold gTerm
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_expand 2 h2, ite_eq_right, mul_zero]
    have hodd : (2 * k + 1) * (2 * n + 1) = 2 * (2 * k * n + k + n) + 1 := by ring
    omega
  · rfl

theorem coeff_two_mul_gSeries (k d : ℕ) :
    (gSeries k).coeff (2 * d) = (balaFalseThetaParamConstruct (2 * k + 1) 0).coeff d := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  set R := 2 * d + 1
  rw [gSeries, coeff_mkTriangular_eq_sum (coeff_gTerm_eq_zero_of_lt k) (N := 2 * R) (by omega),
    map_sum, sum_range_two_mul,
    coeff_of_isBalaFalseThetaParamSeries
      (isBalaFalseThetaParamSeries_construct 0 (by omega : 1 ≤ 2 * k + 1))
      (d := d) (M := R) (fun n hn => by
        have : n ≤ (2 * k + 1) * n := Nat.le_mul_of_pos_left n (by omega)
        omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_two_mul_gTerm_odd, add_zero, gTerm_even, PowerSeries.coeff_expand_mul 2 h2]

theorem coeff_two_mul_add_one_gTerm_zero_even (n d : ℕ) :
    (gTerm 0 (2 * n)).coeff (2 * d + 1) = 0 := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  rw [gTerm_even, PowerSeries.coeff_expand 2 h2, ite_eq_right (by omega)]

theorem coeff_two_mul_add_one_gTerm_zero_odd (n d : ℕ) :
    (gTerm 0 (2 * n + 1)).coeff (2 * d + 1) = -(balaFalseThetaParamTerm 1 1 n).coeff d := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  have hrew : gTerm 0 (2 * n + 1) =
      -(PowerSeries.X * PowerSeries.expand 2 h2 (balaFalseThetaParamTerm 1 1 n)) := by
    unfold gTerm balaFalseThetaParamTerm
    have hc : PowerSeries.C ((-1 : ℤ) ^ (2 * n + 1)) = -1 := by simp [pow_succ]
    rw [hc, neg_one_mul, mul_neg, Nat.zero_add, Nat.one_mul, Nat.one_mul,
      map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, ← mul_assoc, ← pow_succ']
  have hxk : ∀ f : PowerSeries ℤ, (PowerSeries.X * f).coeff (2 * d + 1) = f.coeff (2 * d) := by
    intro f; simp
  rw [hrew, map_neg, hxk, PowerSeries.coeff_expand_mul 2 h2]

theorem coeff_two_mul_add_one_gSeries_zero (d : ℕ) :
    (gSeries 0).coeff (2 * d + 1) = -r11Series.coeff d := by
  set R := 2 * d + 2
  rw [gSeries, coeff_mkTriangular_eq_sum (coeff_gTerm_eq_zero_of_lt 0) (N := 2 * R) (by omega),
    map_sum, sum_range_two_mul,
    coeff_of_isBalaFalseThetaParamSeries isBalaFalseThetaParamSeries_r11
      (d := d) (M := R) (fun n hn => by omega),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_two_mul_add_one_gTerm_zero_even, zero_add, coeff_two_mul_add_one_gTerm_zero_odd]

theorem fine_exp_four_mul (n : ℕ) :
    (4 * n) * (3 * (4 * n) + 1) / 2 = 2 * quadExpA (n : ℤ) ∧
      (4 * n) * (3 * (4 * n) + 1) / 2 + (2 * (4 * n) + 1) =
        2 * (quadExpC (n : ℤ) - 1) + 1 := by
  have h1 : (4 * n) * (3 * (4 * n) + 1) = 2 * (2 * (12 * n ^ 2 + n)) := by ring
  have hqA : quadExpA (n : ℤ) = 12 * n ^ 2 + n := by
    have h := natCast_quadExpA (n : ℤ)
    have : 12 * (n : ℤ) ^ 2 + (n : ℤ) = ((12 * n ^ 2 + n : ℕ) : ℤ) := by push_cast; ring
    omega
  have hqC : quadExpC (n : ℤ) = 12 * n ^ 2 + 5 * n + 1 := by
    have h := natCast_quadExpC (n : ℤ)
    have : 12 * (n : ℤ) ^ 2 + 5 * (n : ℤ) + 1 =
        ((12 * n ^ 2 + 5 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    omega
  rw [h1, hqA, hqC]; omega

theorem fine_exp_four_mul_add_one (n : ℕ) :
    (4 * n + 1) * (3 * (4 * n + 1) + 1) / 2 = 2 * quadExpD (n : ℤ) ∧
      (4 * n + 1) * (3 * (4 * n + 1) + 1) / 2 + (2 * (4 * n + 1) + 1) =
        2 * (quadExpB (n : ℤ) - 1) + 1 := by
  have h1 : (4 * n + 1) * (3 * (4 * n + 1) + 1) = 2 * (2 * (12 * n ^ 2 + 7 * n + 1)) := by ring
  have hqD : quadExpD (n : ℤ) = 12 * n ^ 2 + 7 * n + 1 := by
    have h := natCast_quadExpD (n : ℤ)
    have : 12 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 1 =
        ((12 * n ^ 2 + 7 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    omega
  have hqB : quadExpB (n : ℤ) = 12 * n ^ 2 + 11 * n + 3 := by
    have h := natCast_quadExpB (n : ℤ)
    have : 12 * (n : ℤ) ^ 2 + 11 * (n : ℤ) + 3 =
        ((12 * n ^ 2 + 11 * n + 3 : ℕ) : ℤ) := by push_cast; ring
    omega
  rw [h1, hqD, hqB]; omega

theorem fine_exp_four_mul_add_two (n : ℕ) :
    (4 * n + 2) * (3 * (4 * n + 2) + 1) / 2 =
        2 * (quadExpB (-(n : ℤ) - 1) - 1) + 1 ∧
      (4 * n + 2) * (3 * (4 * n + 2) + 1) / 2 + (2 * (4 * n + 2) + 1) =
        2 * quadExpD (-(n : ℤ) - 1) := by
  have h1 : (4 * n + 2) * (3 * (4 * n + 2) + 1) =
      2 * (2 * (12 * n ^ 2 + 13 * n + 3) + 1) := by ring
  have hqB : quadExpB (-(n : ℤ) - 1) = 12 * n ^ 2 + 13 * n + 4 := by
    have h := natCast_quadExpB (-(n : ℤ) - 1)
    have : 12 * (-(n : ℤ) - 1) ^ 2 + 11 * (-(n : ℤ) - 1) + 3 =
        ((12 * n ^ 2 + 13 * n + 4 : ℕ) : ℤ) := by push_cast; ring
    omega
  have hqD : quadExpD (-(n : ℤ) - 1) = 12 * n ^ 2 + 17 * n + 6 := by
    have h := natCast_quadExpD (-(n : ℤ) - 1)
    have : 12 * (-(n : ℤ) - 1) ^ 2 + 7 * (-(n : ℤ) - 1) + 1 =
        ((12 * n ^ 2 + 17 * n + 6 : ℕ) : ℤ) := by push_cast; ring
    omega
  rw [h1, hqB, hqD]; omega

theorem fine_exp_four_mul_add_three (n : ℕ) :
    (4 * n + 3) * (3 * (4 * n + 3) + 1) / 2 =
        2 * (quadExpC (-(n : ℤ) - 1) - 1) + 1 ∧
      (4 * n + 3) * (3 * (4 * n + 3) + 1) / 2 + (2 * (4 * n + 3) + 1) =
        2 * quadExpA (-(n : ℤ) - 1) := by
  have h1 : (4 * n + 3) * (3 * (4 * n + 3) + 1) =
      2 * (2 * (12 * n ^ 2 + 19 * n + 7) + 1) := by ring
  have hqC : quadExpC (-(n : ℤ) - 1) = 12 * n ^ 2 + 19 * n + 8 := by
    have h := natCast_quadExpC (-(n : ℤ) - 1)
    have : 12 * (-(n : ℤ) - 1) ^ 2 + 5 * (-(n : ℤ) - 1) + 1 =
        ((12 * n ^ 2 + 19 * n + 8 : ℕ) : ℤ) := by push_cast; ring
    omega
  have hqA : quadExpA (-(n : ℤ) - 1) = 12 * n ^ 2 + 23 * n + 11 := by
    have h := natCast_quadExpA (-(n : ℤ) - 1)
    have : 12 * (-(n : ℤ) - 1) ^ 2 + (-(n : ℤ) - 1) =
        ((12 * n ^ 2 + 23 * n + 11 : ℕ) : ℤ) := by push_cast; ring
    omega
  rw [h1, hqC, hqA]; omega

theorem fineTerm_eq_sub (j : ℕ) :
    fineTerm j =
      PowerSeries.X ^ (j * (3 * j + 1) / 2) -
        PowerSeries.X ^ (j * (3 * j + 1) / 2 + (2 * j + 1)) := by
  unfold fineTerm
  rw [mul_sub, mul_one, ← pow_add]

def symSet (N : ℕ) : Finset ℤ :=
  (Finset.range N).image (fun n : ℕ => (n : ℤ)) ∪
    (Finset.range N).image (fun n : ℕ => -(n : ℤ) - 1)

theorem sum_symSet {A : Type*} [AddCommMonoid A] (h : ℤ → A) (N : ℕ) :
    ∑ m ∈ symSet N, h m = ∑ n ∈ Finset.range N, (h (n : ℤ) + h (-(n : ℤ) - 1)) := by
  unfold symSet
  have hdisj : Disjoint
      ((Finset.range N).image (fun n : ℕ => (n : ℤ)))
      ((Finset.range N).image (fun n : ℕ => -(n : ℤ) - 1)) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨n₂, _, h2⟩ := Finset.mem_image.mp hx2
    omega
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_image (fun a _ b _ hab => by omega),
    ← Finset.sum_add_distrib]

theorem not_mem_symSet {N : ℕ} {m : ℤ} (hm : m ∉ symSet N) :
    (N : ℤ) ≤ m ∨ m ≤ -(N : ℤ) - 1 := by
  rcases le_or_gt 0 m with h0 | h0
  · left
    by_contra hlt
    apply hm
    unfold symSet
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m.toNat, ?_, ?_⟩)
    · rw [Finset.mem_range]; omega
    · omega
  · right
    by_contra hgt
    apply hm
    unfold symSet
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(-m - 1).toNat, ?_, ?_⟩)
    · rw [Finset.mem_range]; omega
    · omega

noncomputable def r10Summand (m : ℤ) : PowerSeries ℤ :=
  (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
    (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m)

noncomputable def r11Summand (m : ℤ) : PowerSeries ℤ :=
  (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
    (PowerSeries.X ^ (quadExpC m - 1) + PowerSeries.X ^ (quadExpB m - 1))

theorem coeff_r10Summand (m : ℤ) (d : ℕ) :
    (r10Summand m).coeff d =
      (if 0 ≤ m then (1 : ℤ) else -1) *
        ((if d = quadExpA m then 1 else 0) + (if d = quadExpD m then 1 else 0)) := by
  unfold r10Summand
  rcases le_or_gt 0 m with h | h
  · rw [ite_eq_left h, ite_eq_left h, one_mul, one_mul, map_add,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h), neg_one_mul, neg_one_mul,
      map_neg, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]

theorem coeff_r11Summand (m : ℤ) (d : ℕ) :
    (r11Summand m).coeff d =
      (if 0 ≤ m then (1 : ℤ) else -1) *
        ((if d = quadExpC m - 1 then 1 else 0) + (if d = quadExpB m - 1 then 1 else 0)) := by
  unfold r11Summand
  rcases le_or_gt 0 m with h | h
  · rw [ite_eq_left h, ite_eq_left h, one_mul, one_mul, map_add,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h), neg_one_mul, neg_one_mul,
      map_neg, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]

theorem hasSum_r10 : HasSum r10Summand r10Series := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
  intro d
  have hval : r10Series.coeff d = ∑ m ∈ symSet (d + 2), (r10Summand m).coeff d := by
    have hg := coeff_two_mul_gSeries 0 d
    rw [Nat.mul_zero, Nat.zero_add, ← r10Series, gSeries_zero_eq_fine,
      coeff_mkTriangular_eq_sum coeff_fineTerm_eq_zero_of_lt (N := 4 * (d + 2)) (by omega),
      map_sum, PartialEulerAux.sum_range_four_mul] at hg
    rw [← hg, sum_symSet]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hf0 := fine_exp_four_mul n
    have hf1 := fine_exp_four_mul_add_one n
    have hf2 := fine_exp_four_mul_add_two n
    have hf3 := fine_exp_four_mul_add_three n
    rw [fineTerm_eq_sub (4 * n), fineTerm_eq_sub (4 * n + 1),
      fineTerm_eq_sub (4 * n + 2), fineTerm_eq_sub (4 * n + 3),
      hf0.2, hf0.1, hf1.2, hf1.1, hf2.2, hf2.1, hf3.2, hf3.1]
    have hodd : ∀ e : ℕ, (if 2 * d = 2 * e + 1 then (1 : ℤ) else 0) = 0 := by
      intro e; exact ite_eq_right (by omega)
    have hev : ∀ e : ℕ, (if 2 * d = 2 * e then (1 : ℤ) else 0) = if d = e then 1 else 0 := by
      intro e; split_ifs <;> omega
    simp only [map_sub, PowerSeries.coeff_X_pow, coeff_r10Summand,
      ite_eq_left (Int.natCast_nonneg n),
      ite_eq_right (by omega : ¬(0 ≤ -(n : ℤ) - 1)),
      hodd, hev]
    ring
  rw [hval]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  have hout := not_mem_symSet hm
  push_cast at hout
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hsq1 : 2 * m - 1 ≤ m ^ 2 := by
    linarith [sq_nonneg (m - 1), show (m - 1) ^ 2 = m ^ 2 - 2 * m + 1 by ring]
  have hsq2 : -2 * m - 1 ≤ m ^ 2 := by
    linarith [sq_nonneg (m + 1), show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
  have hA : d < quadExpA m := by
    suffices (d : ℤ) < (quadExpA m : ℤ) by omega
    have := natCast_quadExpA m
    rcases hout with hhi | hlo <;> linarith
  have hD : d < quadExpD m := by
    suffices (d : ℤ) < (quadExpD m : ℤ) by omega
    have := natCast_quadExpD m
    rcases hout with hhi | hlo <;> linarith
  rw [coeff_r10Summand,
    ite_eq_right (by omega : d ≠ quadExpA m),
    ite_eq_right (by omega : d ≠ quadExpD m),
    add_zero, mul_zero]

theorem hasSum_r11 : HasSum r11Summand r11Series := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
  intro d
  have hval : r11Series.coeff d = ∑ m ∈ symSet (d + 2), (r11Summand m).coeff d := by
    have hg := coeff_two_mul_add_one_gSeries_zero d
    rw [gSeries_zero_eq_fine,
      coeff_mkTriangular_eq_sum coeff_fineTerm_eq_zero_of_lt (N := 4 * (d + 2)) (by omega),
      map_sum, PartialEulerAux.sum_range_four_mul] at hg
    have hg' : r11Series.coeff d =
        -∑ n ∈ Finset.range (d + 2),
          ((fineTerm (4 * n)).coeff (2 * d + 1) +
            (fineTerm (4 * n + 1)).coeff (2 * d + 1) +
            (fineTerm (4 * n + 2)).coeff (2 * d + 1) +
            (fineTerm (4 * n + 3)).coeff (2 * d + 1)) := by linarith
    rw [hg', ← Finset.sum_neg_distrib, sum_symSet]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hf0 := fine_exp_four_mul n
    have hf1 := fine_exp_four_mul_add_one n
    have hf2 := fine_exp_four_mul_add_two n
    have hf3 := fine_exp_four_mul_add_three n
    rw [fineTerm_eq_sub (4 * n), fineTerm_eq_sub (4 * n + 1),
      fineTerm_eq_sub (4 * n + 2), fineTerm_eq_sub (4 * n + 3),
      hf0.2, hf0.1, hf1.2, hf1.1, hf2.2, hf2.1, hf3.2, hf3.1]
    have hev : ∀ e : ℕ, (if 2 * d + 1 = 2 * e then (1 : ℤ) else 0) = 0 := by
      intro e; exact ite_eq_right (by omega)
    have hod : ∀ e : ℕ,
        (if 2 * d + 1 = 2 * e + 1 then (1 : ℤ) else 0) = if d = e then 1 else 0 := by
      intro e; split_ifs <;> omega
    simp only [map_sub, PowerSeries.coeff_X_pow, coeff_r11Summand,
      ite_eq_left (Int.natCast_nonneg n),
      ite_eq_right (by omega : ¬(0 ≤ -(n : ℤ) - 1)),
      hev, hod]
    ring
  rw [hval]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  have hout := not_mem_symSet hm
  push_cast at hout
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hsq1 : 2 * m - 1 ≤ m ^ 2 := by
    linarith [sq_nonneg (m - 1), show (m - 1) ^ 2 = m ^ 2 - 2 * m + 1 by ring]
  have hsq2 : -2 * m - 1 ≤ m ^ 2 := by
    linarith [sq_nonneg (m + 1), show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
  have hC : d + 1 < quadExpC m := by
    suffices (d : ℤ) + 1 < (quadExpC m : ℤ) by omega
    have := natCast_quadExpC m
    rcases hout with hhi | hlo <;> linarith
  have hB : d + 1 < quadExpB m := by
    suffices (d : ℤ) + 1 < (quadExpB m : ℤ) by omega
    have := natCast_quadExpB m
    rcases hout with hhi | hlo <;> linarith
  rw [coeff_r11Summand,
    ite_eq_right (by omega : d ≠ quadExpC m - 1),
    ite_eq_right (by omega : d ≠ quadExpB m - 1),
    add_zero, mul_zero]

theorem r10Series_coeff_quadExpA (m : ℤ) :
    r10Series.coeff (quadExpA m) = if 0 ≤ m then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hasSum_r10 (quadExpA m)
  have hs := hasSum_single (f := fun k : ℤ => (r10Summand k).coeff (quadExpA m)) m ?_
  · have hv : (r10Summand m).coeff (quadExpA m) = if 0 ≤ m then 1 else -1 := by
      rw [coeff_r10Summand]; simp [quadExpA_ne_quadExpD]
    rw [hv] at hs
    exact hd.unique hs
  · intro k hk
    rw [coeff_r10Summand]
    have hA : quadExpA m ≠ quadExpA k := fun h => hk (quadExpA_injective h).symm
    simp [hA, quadExpA_ne_quadExpD]

theorem r10Series_coeff_quadExpD (m : ℤ) :
    r10Series.coeff (quadExpD m) = if 0 ≤ m then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hasSum_r10 (quadExpD m)
  have hs := hasSum_single (f := fun k : ℤ => (r10Summand k).coeff (quadExpD m)) m ?_
  · have hv : (r10Summand m).coeff (quadExpD m) = if 0 ≤ m then 1 else -1 := by
      rw [coeff_r10Summand]; simp [(quadExpA_ne_quadExpD m m).symm]
    rw [hv] at hs
    exact hd.unique hs
  · intro k hk
    rw [coeff_r10Summand]
    have hD : quadExpD m ≠ quadExpD k := fun h => hk (quadExpD_injective h).symm
    simp [(quadExpA_ne_quadExpD k m).symm, hD]

theorem r10Series_coeff_eq_zero {k : ℕ}
    (hA : ∀ m : ℤ, k ≠ quadExpA m) (hD : ∀ m : ℤ, k ≠ quadExpD m) :
    r10Series.coeff k = 0 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hasSum_r10 k
  have hz : HasSum (fun m : ℤ => (r10Summand m).coeff k) 0 := by
    refine hasSum_zero.congr_fun fun m => ?_
    rw [coeff_r10Summand]; simp [hA m, hD m]
  exact hd.unique hz

theorem r10Series_coeff_info (k : ℕ) :
    (r10Series.coeff k = -1 ∨ r10Series.coeff k = 0 ∨ r10Series.coeff k = 1) ∧
      (r10Series.coeff k ≠ 0 ↔ ∃ x : ℤ, x ^ 2 = 48 * (k : ℤ) + 1) := by
  rw [sq_eq_48_mul_add_one_iff]
  by_cases hA : ∃ m : ℤ, k = quadExpA m
  · rcases hA with ⟨m, rfl⟩
    rw [r10Series_coeff_quadExpA]
    refine ⟨by split_ifs <;> omega, ?_⟩
    constructor
    · intro _; exact Or.inl ⟨m, rfl⟩
    · intro _; split_ifs <;> omega
  by_cases hD : ∃ m : ℤ, k = quadExpD m
  · rcases hD with ⟨m, rfl⟩
    rw [r10Series_coeff_quadExpD]
    refine ⟨by split_ifs <;> omega, ?_⟩
    constructor
    · intro _; exact Or.inr ⟨m, rfl⟩
    · intro _; split_ifs <;> omega
  · have hA' : ∀ m : ℤ, k ≠ quadExpA m := fun m hm => hA ⟨m, hm⟩
    have hD' : ∀ m : ℤ, k ≠ quadExpD m := fun m hm => hD ⟨m, hm⟩
    rw [r10Series_coeff_eq_zero hA' hD']
    exact ⟨Or.inr (Or.inl rfl), by tauto⟩

theorem r11Series_coeff_quadExpC (m : ℤ) :
    r11Series.coeff (quadExpC m - 1) = if 0 ≤ m then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hasSum_r11 (quadExpC m - 1)
  have hneB : ∀ k : ℤ, quadExpC m - 1 ≠ quadExpB k - 1 := by
    intro k h
    have hc := one_le_quadExpC m
    have hb := one_le_quadExpB k
    exact quadExpB_ne_quadExpC k m (by omega)
  have hs := hasSum_single (f := fun k : ℤ => (r11Summand k).coeff (quadExpC m - 1)) m ?_
  · have hv : (r11Summand m).coeff (quadExpC m - 1) = if 0 ≤ m then 1 else -1 := by
      rw [coeff_r11Summand]; simp [hneB m]
    rw [hv] at hs
    exact hd.unique hs
  · intro k hk
    rw [coeff_r11Summand]
    have hC : quadExpC m - 1 ≠ quadExpC k - 1 := by
      intro h
      have hc1 := one_le_quadExpC m
      have hc2 := one_le_quadExpC k
      exact hk (quadExpC_injective (by omega)).symm
    simp [hC, hneB k]

theorem r11Series_coeff_quadExpB (m : ℤ) :
    r11Series.coeff (quadExpB m - 1) = if 0 ≤ m then 1 else -1 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hasSum_r11 (quadExpB m - 1)
  have hneC : ∀ k : ℤ, quadExpB m - 1 ≠ quadExpC k - 1 := by
    intro k h
    have hb := one_le_quadExpB m
    have hc := one_le_quadExpC k
    exact quadExpB_ne_quadExpC m k (by omega)
  have hs := hasSum_single (f := fun k : ℤ => (r11Summand k).coeff (quadExpB m - 1)) m ?_
  · have hv : (r11Summand m).coeff (quadExpB m - 1) = if 0 ≤ m then 1 else -1 := by
      rw [coeff_r11Summand]; simp [hneC m]
    rw [hv] at hs
    exact hd.unique hs
  · intro k hk
    rw [coeff_r11Summand]
    have hB : quadExpB m - 1 ≠ quadExpB k - 1 := by
      intro h
      have hb1 := one_le_quadExpB m
      have hb2 := one_le_quadExpB k
      exact hk (quadExpB_injective (by omega)).symm
    simp [hneC k, hB]

theorem r11Series_coeff_eq_zero {k : ℕ}
    (hB : ∀ m : ℤ, k ≠ quadExpB m - 1) (hC : ∀ m : ℤ, k ≠ quadExpC m - 1) :
    r11Series.coeff k = 0 := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hasSum_r11 k
  have hz : HasSum (fun m : ℤ => (r11Summand m).coeff k) 0 := by
    refine hasSum_zero.congr_fun fun m => ?_
    rw [coeff_r11Summand]; simp [hC m, hB m]
  exact hd.unique hz

theorem r11Series_coeff_info (k : ℕ) :
    (r11Series.coeff k = -1 ∨ r11Series.coeff k = 0 ∨ r11Series.coeff k = 1) ∧
      (r11Series.coeff k ≠ 0 ↔ ∃ y : ℤ, y ^ 2 = 48 * (k : ℤ) + 25) := by
  rw [sq_eq_48_mul_add_25_iff]
  by_cases hB : ∃ m : ℤ, k = quadExpB m - 1
  · rcases hB with ⟨m, rfl⟩
    rw [r11Series_coeff_quadExpB]
    refine ⟨by split_ifs <;> omega, ?_⟩
    constructor
    · intro _; exact Or.inl ⟨m, rfl⟩
    · intro _; split_ifs <;> omega
  by_cases hC : ∃ m : ℤ, k = quadExpC m - 1
  · rcases hC with ⟨m, rfl⟩
    rw [r11Series_coeff_quadExpC]
    refine ⟨by split_ifs <;> omega, ?_⟩
    constructor
    · intro _; exact Or.inr ⟨m, rfl⟩
    · intro _; split_ifs <;> omega
  · have hB' : ∀ m : ℤ, k ≠ quadExpB m - 1 := fun m hm => hB ⟨m, hm⟩
    have hC' : ∀ m : ℤ, k ≠ quadExpC m - 1 := fun m hm => hC ⟨m, hm⟩
    rw [r11Series_coeff_eq_zero hB' hC']
    exact ⟨Or.inr (Or.inl rfl), by tauto⟩

/-! ### 5. Odd-Exponent Recurrence `gSeries (k + 1)` & Parametric Range Helpers -/

theorem gTerm_succ_step (k m : ℕ) :
    gTerm (k + 1) (m + 1) + gTerm k (m + 1) +
      PowerSeries.X ^ (2 * k + 1) * gTerm k m = 0 := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  unfold gTerm
  have hexp : (2 * (k + 1) + 1) * (m + 1) = (2 * k + 1) * (m + 1) + (2 * m + 2) := by ring
  have hexp2 : (2 * k + 1) + (2 * k + 1) * m = (2 * k + 1) * (m + 1) := by ring
  have hcs : PowerSeries.C ((-1 : ℤ) ^ (m + 1)) = -PowerSeries.C ((-1 : ℤ) ^ m) := by
    rw [pow_succ, mul_neg_one, map_neg]
  have hinv :
      PowerSeries.X ^ (2 * m + 2) *
          PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1) =
        PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer m) 1) -
          PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1) := by
    rw [← map_sub, ← X_pow_mul_invOfUnit_posQPochhammer_succ, map_mul, map_pow,
      PowerSeries.expand_X, ← pow_mul]
    congr 2
  have ht1 :
      PowerSeries.X ^ ((2 * (k + 1) + 1) * (m + 1)) *
        (PowerSeries.C ((-1 : ℤ) ^ (m + 1)) *
          PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1)) =
      -(PowerSeries.C ((-1 : ℤ) ^ m) * PowerSeries.X ^ ((2 * k + 1) * (m + 1)) *
        (PowerSeries.X ^ (2 * m + 2) *
          PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer (m + 1)) 1))) := by
    rw [hexp, pow_add, hcs]; ring
  have ht3 :
      PowerSeries.X ^ (2 * k + 1) *
        (PowerSeries.X ^ ((2 * k + 1) * m) *
          (PowerSeries.C ((-1 : ℤ) ^ m) *
            PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer m) 1))) =
      PowerSeries.X ^ ((2 * k + 1) * (m + 1)) *
        (PowerSeries.C ((-1 : ℤ) ^ m) *
          PowerSeries.expand 2 h2 (PowerSeries.invOfUnit (posQPochhammer m) 1)) := by
    rw [← mul_assoc, ← pow_add, hexp2]
  rw [ht1, ht3, hinv, hcs]
  ring

theorem gSeries_succ (k : ℕ) :
    gSeries (k + 1) = 2 - (1 + PowerSeries.X ^ (2 * k + 1)) * gSeries k := by
  ext d
  set N := d + 1
  rw [gSeries, gSeries,
    coeff_mkTriangular_eq_sum (coeff_gTerm_eq_zero_of_lt (k + 1)) (N := N + 1) (by omega),
    map_sub,
    coeff_mul_mkTriangular_eq_sum (coeff_gTerm_eq_zero_of_lt k) _ (N := N + 1) (by omega)]
  have hsum :
      (∑ m ∈ Finset.range (N + 1), gTerm (k + 1) m) +
        (1 + PowerSeries.X ^ (2 * k + 1)) * (∑ m ∈ Finset.range (N + 1), gTerm k m) =
      2 + PowerSeries.X ^ (2 * k + 1) * gTerm k N := by
    have hs1 : ∑ m ∈ Finset.range (N + 1), gTerm (k + 1) m =
        (∑ m ∈ Finset.range N, gTerm (k + 1) (m + 1)) + 1 := by
      rw [Finset.sum_range_succ', gTerm_zero]
    have hs2 : ∑ m ∈ Finset.range (N + 1), gTerm k m =
        (∑ m ∈ Finset.range N, gTerm k (m + 1)) + 1 := by
      rw [Finset.sum_range_succ', gTerm_zero]
    have hs3 : PowerSeries.X ^ (2 * k + 1) * (∑ m ∈ Finset.range (N + 1), gTerm k m) =
        (∑ m ∈ Finset.range N, PowerSeries.X ^ (2 * k + 1) * gTerm k m) +
          PowerSeries.X ^ (2 * k + 1) * gTerm k N := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hcomb :
        (∑ m ∈ Finset.range N, gTerm (k + 1) (m + 1)) +
          (∑ m ∈ Finset.range N, gTerm k (m + 1)) +
          (∑ m ∈ Finset.range N, PowerSeries.X ^ (2 * k + 1) * gTerm k m) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun m _ => gTerm_succ_step k m
    calc
      (∑ m ∈ Finset.range (N + 1), gTerm (k + 1) m) +
            (1 + PowerSeries.X ^ (2 * k + 1)) * (∑ m ∈ Finset.range (N + 1), gTerm k m)
          = (∑ m ∈ Finset.range (N + 1), gTerm (k + 1) m) +
              (∑ m ∈ Finset.range (N + 1), gTerm k m) +
              PowerSeries.X ^ (2 * k + 1) * (∑ m ∈ Finset.range (N + 1), gTerm k m) := by ring
      _ = ((∑ m ∈ Finset.range N, gTerm (k + 1) (m + 1)) +
              (∑ m ∈ Finset.range N, gTerm k (m + 1)) +
              (∑ m ∈ Finset.range N, PowerSeries.X ^ (2 * k + 1) * gTerm k m)) +
            2 + PowerSeries.X ^ (2 * k + 1) * gTerm k N := by
            rw [hs1, hs3, hs2]; ring
      _ = 2 + PowerSeries.X ^ (2 * k + 1) * gTerm k N := by
            rw [hcomb, zero_add]
  have htail : (PowerSeries.X ^ (2 * k + 1) * gTerm k N).coeff d = 0 := by
    unfold gTerm
    rw [← mul_assoc, ← pow_add, PowerSeries.coeff_X_pow_mul', ite_eq_right]
    have : N ≤ (2 * k + 1) * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  have hc := congrArg (fun f : PowerSeries ℤ => f.coeff d) hsum
  rw [map_add, map_add, htail, add_zero] at hc
  linarith

noncomputable def oddProd : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => (1 + PowerSeries.X ^ (2 * k + 1)) * oddProd k

noncomputable def cPoly : ℕ → PowerSeries ℤ
  | 0 => 0
  | k + 1 => 2 - (1 + PowerSeries.X ^ (2 * k + 1)) * cPoly k

theorem gSeries_eq_cPoly_add (k : ℕ) :
    gSeries k = cPoly k + PowerSeries.C ((-1 : ℤ) ^ k) * (oddProd k * gSeries 0) := by
  induction k with
  | zero => simp [cPoly, oddProd]
  | succ k ih =>
    rw [gSeries_succ, ih, cPoly, oddProd, pow_succ (-1 : ℤ) k, mul_neg_one, map_neg]
    ring

theorem coeff_cPoly_eq_zero {k n : ℕ} (hn : k ^ 2 ≤ n) : (cPoly k).coeff n = 0 := by
  induction k generalizing n with
  | zero => simp [cPoly]
  | succ k ih =>
    rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring] at hn
    have h2 : (2 : PowerSeries ℤ).coeff n = 0 := by
      have hc2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := by simp
      rw [hc2, PowerSeries.coeff_C, ite_eq_right (by omega)]
    rw [cPoly, map_sub, h2, zero_sub, add_mul, one_mul, map_add, ih (by omega), zero_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), ih (by omega), neg_zero]

noncomputable def finePosSeries : PowerSeries ℤ :=
  mkTriangular fun j => PowerSeries.X ^ (j * (3 * j + 1) / 2)

noncomputable def fineNegSeries : PowerSeries ℤ :=
  mkTriangular fun j => PowerSeries.X ^ (j * (3 * j + 1) / 2 + (2 * j + 1))

theorem coeff_finePos_lt : ∀ j d, d < j →
    (PowerSeries.X ^ (j * (3 * j + 1) / 2) : PowerSeries ℤ).coeff d = 0 := by
  intro j d hd
  have := le_pent_pos_exp j
  rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

theorem coeff_fineNeg_lt : ∀ j d, d < j →
    (PowerSeries.X ^ (j * (3 * j + 1) / 2 + (2 * j + 1)) : PowerSeries ℤ).coeff d = 0 := by
  intro j d hd
  rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

theorem gSeries_zero_eq_pos_sub_neg : gSeries 0 = finePosSeries - fineNegSeries := by
  ext n
  rw [gSeries_zero_eq_fine, map_sub, mkTriangular, finePosSeries, fineNegSeries,
    mkTriangular, mkTriangular, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fineTerm_eq_sub, map_sub]

theorem coeff_mkTriangular_X_pow_eq_ite {e : ℕ → ℕ} (he_le : ∀ j, j ≤ e j)
    (he_mono : StrictMono e) (n : ℕ) :
    (mkTriangular fun j => (PowerSeries.X ^ e j : PowerSeries ℤ)).coeff n =
      if ∃ j, n = e j then 1 else 0 := by
  rw [mkTriangular, PowerSeries.coeff_mk]
  split_ifs with hex
  · obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_mem : j₀ ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]; have := he_le j₀; omega
    rw [Finset.sum_eq_single j₀]
    · rw [PowerSeries.coeff_X_pow, ite_eq_left hj₀]
    · intro j _ hne
      rw [PowerSeries.coeff_X_pow, ite_eq_right]
      intro hje
      exact hne (he_mono.injective (hje.symm.trans hj₀))
    · intro hnot; exact absurd hj₀_mem hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [PowerSeries.coeff_X_pow, ite_eq_right]
    intro hje
    exact hex ⟨j, hje⟩

theorem pent_pos_strictMono : StrictMono (fun j : ℕ => j * (3 * j + 1) / 2) :=
  strictMono_nat_of_lt_succ fun j => by
    rw [← pent_pos_exp_succ]
    omega

theorem pent_neg_strictMono : StrictMono (fun j : ℕ => j * (3 * j + 1) / 2 + (2 * j + 1)) :=
  strictMono_nat_of_lt_succ fun j => by
    have := pent_pos_exp_succ j
    omega

theorem coeff_finePosSeries_eq_ite (n : ℕ) :
    finePosSeries.coeff n = if ∃ j : ℕ, n = j * (3 * j + 1) / 2 then 1 else 0 :=
  coeff_mkTriangular_X_pow_eq_ite le_pent_pos_exp pent_pos_strictMono n

theorem coeff_fineNegSeries_eq_ite (n : ℕ) :
    fineNegSeries.coeff n =
      if ∃ j : ℕ, n = j * (3 * j + 1) / 2 + (2 * j + 1) then 1 else 0 :=
  coeff_mkTriangular_X_pow_eq_ite (fun j => by omega) pent_neg_strictMono n

theorem coeff_gSeries_zero_unit (n : ℕ) :
    (gSeries 0).coeff n = -1 ∨ (gSeries 0).coeff n = 0 ∨ (gSeries 0).coeff n = 1 := by
  rw [gSeries_zero_eq_pos_sub_neg, map_sub, coeff_finePosSeries_eq_ite, coeff_fineNegSeries_eq_ite]
  split_ifs <;> omega

theorem coeff_oddProd_mul_gSeries_zero_bounds (k n : ℕ) :
    -(2 : ℤ) ^ k ≤ (oddProd k * gSeries 0).coeff n ∧
      (oddProd k * gSeries 0).coeff n ≤ (2 : ℤ) ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [oddProd, one_mul, pow_zero]
    rcases coeff_gSeries_zero_unit n with h | h | h <;> omega
  | succ k ih =>
    rw [oddProd, mul_assoc, add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
    have h1 := ih n
    have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by ring
    rw [hpow]
    split_ifs with hle
    · have h2 := ih (n - (2 * k + 1))
      constructor <;> linarith
    · constructor <;> linarith [pow_nonneg (by omega : (0 : ℤ) ≤ 2) k]

theorem sparse_window_sum_zero_or_one {e : ℕ → ℕ}
    (he_small : ∀ j, j < 3 → e j < 15)
    (he_gap : ∀ j, 3 ≤ j → e j + 10 ≤ e (j + 1))
    (S : Finset ℕ) (hS : ∀ s ∈ S, s ≤ 9) {n : ℕ} (hn : 24 ≤ n) :
    (∑ s ∈ S, (if ∃ j, n - s = e j then (1 : ℤ) else 0)) = 0 ∨
      (∑ s ∈ S, (if ∃ j, n - s = e j then (1 : ℤ) else 0)) = 1 := by
  have hgap_lt : ∀ j₁ j₂, 3 ≤ j₁ → j₁ < j₂ → e j₁ + 10 ≤ e j₂ := by
    intro j₁ j₂ hj₁ hlt
    induction j₂ with
    | zero => omega
    | succ j₂ ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · exact he_gap j₁ hj₁
      · have := ih hlt'
        have := he_gap j₂ (by omega)
        omega
  by_cases hex : ∃ s ∈ S, ∃ j, n - s = e j
  · right
    obtain ⟨s₀, hs₀, j₀, hj₀⟩ := hex
    rw [Finset.sum_eq_single s₀]
    · exact ite_eq_left ⟨j₀, hj₀⟩
    · intro s hs hne
      rw [ite_eq_right]
      rintro ⟨j, hj⟩
      have hs₀_le := hS s₀ hs₀
      have hs_le := hS s hs
      have hj₀_ge : 3 ≤ j₀ := by
        by_contra hlt
        have := he_small j₀ (by omega)
        omega
      have hj_ge : 3 ≤ j := by
        by_contra hlt
        have := he_small j (by omega)
        omega
      rcases lt_trichotomy j₀ j with hlt | rfl | hgt
      · have := hgap_lt j₀ j hj₀_ge hlt; omega
      · omega
      · have := hgap_lt j j₀ hj_ge hgt; omega
    · intro hnot; exact absurd hs₀ hnot
  · left
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [ite_eq_right]
    intro hj
    exact hex ⟨s, hs, hj⟩

theorem coeff_sum_X_pow_mul_gSeries_zero_unit (S : Finset ℕ) (hS : ∀ s ∈ S, s ≤ 9)
    {n : ℕ} (hn : 24 ≤ n) :
    ((∑ s ∈ S, (PowerSeries.X ^ s : PowerSeries ℤ)) * gSeries 0).coeff n = -1 ∨
      ((∑ s ∈ S, (PowerSeries.X ^ s : PowerSeries ℤ)) * gSeries 0).coeff n = 0 ∨
      ((∑ s ∈ S, (PowerSeries.X ^ s : PowerSeries ℤ)) * gSeries 0).coeff n = 1 := by
  rw [gSeries_zero_eq_pos_sub_neg, mul_sub, map_sub, Finset.sum_mul, Finset.sum_mul,
    map_sum, map_sum]
  have hpos_rw :
      ∑ s ∈ S, ((PowerSeries.X ^ s : PowerSeries ℤ) * finePosSeries).coeff n =
        ∑ s ∈ S, (if ∃ j : ℕ, n - s = j * (3 * j + 1) / 2 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have := hS s hs
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_finePosSeries_eq_ite]
  have hneg_rw :
      ∑ s ∈ S, ((PowerSeries.X ^ s : PowerSeries ℤ) * fineNegSeries).coeff n =
        ∑ s ∈ S,
          (if ∃ j : ℕ, n - s = j * (3 * j + 1) / 2 + (2 * j + 1) then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have := hS s hs
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), coeff_fineNegSeries_eq_ite]
  rw [hpos_rw, hneg_rw]
  have hp := sparse_window_sum_zero_or_one
    (e := fun j => j * (3 * j + 1) / 2)
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega)
    (fun j hj => by rw [← pent_pos_exp_succ]; omega)
    S hS hn
  have hn' := sparse_window_sum_zero_or_one
    (e := fun j => j * (3 * j + 1) / 2 + (2 * j + 1))
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega)
    (fun j hj => by have := pent_pos_exp_succ j; omega)
    S hS hn
  rcases hp with hp | hp <;> rcases hn' with hn' | hn' <;> omega

noncomputable def fineTrunc4 : PowerSeries ℤ :=
  ∑ j ∈ Finset.range 4, fineTerm j

theorem coeff_gSeries_zero_eq_fineTrunc4 {m : ℕ} (hm : m ≤ 25) :
    (gSeries 0).coeff m = fineTrunc4.coeff m := by
  rw [gSeries_zero_eq_fine,
    coeff_mkTriangular_eq_sum coeff_fineTerm_eq_zero_of_lt (N := 26) (by omega),
    map_sum, fineTrunc4, map_sum]
  have hsplit : Finset.range 26 = Finset.range 4 ∪ Finset.Ico 4 26 := by
    ext j; simp [Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 26) := by
    refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
    simp [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hrem : ∑ j ∈ Finset.Ico 4 26, (fineTerm j).coeff m = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj4 : 4 ≤ j := (Finset.mem_Ico.mp hj).1
    have hbig : 52 ≤ j * (3 * j + 1) := by nlinarith
    rw [fineTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hrem, add_zero]

theorem coeff_gSeries_two_unit (d : ℕ) :
    (gSeries 2).coeff (2 * d) = -1 ∨
      (gSeries 2).coeff (2 * d) = 0 ∨
      (gSeries 2).coeff (2 * d) = 1 := by
  rcases le_or_gt 12 d with hd | hd
  · rw [gSeries_eq_cPoly_add 2, map_add, coeff_cPoly_eq_zero (by omega : 2 ^ 2 ≤ 2 * d),
      zero_add, show PowerSeries.C ((-1 : ℤ) ^ 2) = 1 by simp, one_mul]
    have hS : oddProd 2 = ∑ s ∈ ({0, 1, 3, 4} : Finset ℕ), (PowerSeries.X ^ s : PowerSeries ℤ) := by
      simp [oddProd]; ring
    rw [hS]
    exact coeff_sum_X_pow_mul_gSeries_zero_unit _ (by decide) (by omega)
  · rw [gSeries_eq_cPoly_add 2, map_add,
      show PowerSeries.C ((-1 : ℤ) ^ 2) = 1 by simp, one_mul,
      PartialEulerAux.coeff_mul_eq_of_coeff_le_eq (fun _ _ => rfl)
        (fun i hi => coeff_gSeries_zero_eq_fineTrunc4 (by omega : i ≤ 25)),
      ← map_add]
    have hexp : cPoly 2 + oddProd 2 * fineTrunc4 =
        (1 : PowerSeries ℤ) - PowerSeries.X ^ 5 + PowerSeries.X ^ 7 - PowerSeries.X ^ 9 +
          PowerSeries.X ^ 10 + PowerSeries.X ^ 11 - PowerSeries.X ^ 12 - PowerSeries.X ^ 13 +
          PowerSeries.X ^ 18 + PowerSeries.X ^ 19 - PowerSeries.X ^ 22 - PowerSeries.X ^ 23 -
          PowerSeries.X ^ 25 - PowerSeries.X ^ 26 := by
      simp only [cPoly, oddProd, fineTrunc4, Finset.sum_range_succ, Finset.sum_range_zero, fineTerm]
      ring
    rw [hexp]
    have hd12 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
        d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases hd12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]

theorem coeff_gSeries_three_unit (d : ℕ) :
    (gSeries 3).coeff (2 * d) = -1 ∨
      (gSeries 3).coeff (2 * d) = 0 ∨
      (gSeries 3).coeff (2 * d) = 1 := by
  rcases le_or_gt 12 d with hd | hd
  · rw [gSeries_eq_cPoly_add 3, map_add, coeff_cPoly_eq_zero (by omega : 3 ^ 2 ≤ 2 * d),
      zero_add, show PowerSeries.C ((-1 : ℤ) ^ 3) = -1 by simp, neg_one_mul, map_neg]
    have hS : oddProd 3 =
        ∑ s ∈ ({0, 1, 3, 4, 5, 6, 8, 9} : Finset ℕ), (PowerSeries.X ^ s : PowerSeries ℤ) := by
      simp [oddProd]; ring
    rw [hS]
    rcases coeff_sum_X_pow_mul_gSeries_zero_unit ({0, 1, 3, 4, 5, 6, 8, 9} : Finset ℕ)
      (by decide) (n := 2 * d) (by omega) with h | h | h <;>
      omega
  · rw [gSeries_eq_cPoly_add 3,
      show PowerSeries.C ((-1 : ℤ) ^ 3) = -1 by simp, neg_one_mul, ← sub_eq_add_neg]
    have hcongr :
        (cPoly 3 - oddProd 3 * gSeries 0).coeff (2 * d) =
          (cPoly 3 - oddProd 3 * fineTrunc4).coeff (2 * d) := by
      rw [map_sub, map_sub,
        PartialEulerAux.coeff_mul_eq_of_coeff_le_eq (fun _ _ => rfl)
          (fun i hi => coeff_gSeries_zero_eq_fineTrunc4 (by omega : i ≤ 25))]
    rw [hcongr]
    have hexp : cPoly 3 - oddProd 3 * fineTrunc4 =
        (1 : PowerSeries ℤ) - PowerSeries.X ^ 7 + PowerSeries.X ^ 9 - PowerSeries.X ^ 11 +
          PowerSeries.X ^ 13 + PowerSeries.X ^ 14 - PowerSeries.X ^ 15 - PowerSeries.X ^ 16 +
          PowerSeries.X ^ 17 - PowerSeries.X ^ 19 + PowerSeries.X ^ 22 - PowerSeries.X ^ 24 +
          PowerSeries.X ^ 25 + PowerSeries.X ^ 26 + PowerSeries.X ^ 27 + PowerSeries.X ^ 28 +
          PowerSeries.X ^ 30 + PowerSeries.X ^ 31 := by
      simp only [cPoly, oddProd, fineTrunc4, Finset.sum_range_succ, Finset.sum_range_zero, fineTerm]
      ring
    rw [hexp]
    have hd12 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
        d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases hd12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]

theorem coeff_gSeries_zero_window_118_134 {m : ℕ} (hlo : 118 ≤ m) (hhi : m ≤ 134) :
    (gSeries 0).coeff m = (PowerSeries.X ^ 126 : PowerSeries ℤ).coeff m := by
  rw [gSeries_zero_eq_pos_sub_neg, map_sub, coeff_finePosSeries_eq_ite,
    coeff_fineNegSeries_eq_ite, PowerSeries.coeff_X_pow]
  have hneg : ¬(∃ j : ℕ, m = j * (3 * j + 1) / 2 + (2 * j + 1)) := by
    rintro ⟨j, rfl⟩
    rcases le_or_gt j 8 with hj | hj
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have : 9 ≤ j := hj
      have hbig : 252 ≤ j * (3 * j + 1) := by nlinarith
      omega
  have hpos : (∃ j : ℕ, m = j * (3 * j + 1) / 2) ↔ m = 126 := by
    constructor
    · rintro ⟨j, rfl⟩
      rcases lt_trichotomy j 9 with hj | rfl | hj
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
          omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · rfl
      · have : 10 ≤ j := hj
        have hbig : 310 ≤ j * (3 * j + 1) := by nlinarith
        omega
    · rintro rfl; exact ⟨9, rfl⟩
  rw [ite_eq_right hneg, sub_zero]
  by_cases hm : m = 126
  · rw [ite_eq_left (hpos.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hpos.mp hm), ite_eq_right hm]

theorem coeff_134_gSeries_four : (gSeries 4).coeff 134 = 2 := by
  rw [gSeries_eq_cPoly_add 4, map_add, coeff_cPoly_eq_zero (by omega : 4 ^ 2 ≤ 134),
    zero_add, show PowerSeries.C ((-1 : ℤ) ^ 4) = 1 by simp, one_mul]
  let S4 : Finset ℕ := {0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16}
  have hP4 : oddProd 4 =
      (∑ s ∈ S4, (PowerSeries.X ^ s : PowerSeries ℤ)) + PowerSeries.X ^ 8 := by
    simp [oddProd, S4]; ring
  have hS4_le : ∀ s ∈ S4, s ≤ 16 := by decide
  have hterm : ∀ s : ℕ, s ≤ 16 →
      ((PowerSeries.X ^ s : PowerSeries ℤ) * gSeries 0).coeff 134 =
        (PowerSeries.X ^ (s + 126) : PowerSeries ℤ).coeff 134 := by
    intro s hs
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
      coeff_gSeries_zero_window_118_134 (by omega) (by omega),
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    split_ifs <;> omega
  rw [hP4, add_mul, map_add, Finset.sum_mul, map_sum, hterm 8 (by omega)]
  have hsum_val :
      ∑ s ∈ S4, ((PowerSeries.X ^ s : PowerSeries ℤ) * gSeries 0).coeff 134 = 1 := by
    have hcongr :
        ∑ s ∈ S4, ((PowerSeries.X ^ s : PowerSeries ℤ) * gSeries 0).coeff 134 =
          ∑ s ∈ S4, (if 134 = s + 126 then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hterm s (hS4_le s hs), PowerSeries.coeff_X_pow]
    rw [hcongr]
    decide
  rw [hsum_val, show 8 + 126 = 134 by omega, PowerSeries.coeff_X_pow, ite_eq_left rfl]
  omega

end FalseThetaAux

/-! ### 6. Target False-Theta Theorems for `MainTheorems.lean` & `Challenge.lean` -/

/-- Signed bilateral quadratic `HasSum` decomposition of Peter Bala's false-theta series `R(q)`. -/
theorem bala_false_theta_hasSum :
    HasSum
      (fun m : ℤ =>
        (if m ≤ 0 then (1 : PowerSeries ℤ) else -1) *
            (PowerSeries.X ^ quadExpA m + PowerSeries.X ^ quadExpD m -
              PowerSeries.X ^ quadExpC m) +
          (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
            PowerSeries.X ^ quadExpB m)
      balaFalseThetaSeries := by
  have htwo : HasSum (fun m : ℤ => if m = 0 then (2 : PowerSeries ℤ) else 0) 2 := by
    simpa using hasSum_single (f := fun m : ℤ => if m = 0 then (2 : PowerSeries ℤ) else 0) (0 : ℤ)
      (fun m hm => ite_eq_right hm)
  have hx11 : HasSum
      (fun m : ℤ =>
        (if 0 ≤ m then (1 : PowerSeries ℤ) else -1) *
          (PowerSeries.X ^ quadExpC m + PowerSeries.X ^ quadExpB m))
      (PowerSeries.X * r11Series) := by
    refine (FalseThetaAux.hasSum_r11.mul_left PowerSeries.X).congr_fun fun m => ?_
    unfold FalseThetaAux.r11Summand
    have hc : PowerSeries.X * (PowerSeries.X ^ (quadExpC m - 1) : PowerSeries ℤ) =
        PowerSeries.X ^ quadExpC m := by
      rw [← pow_succ', Nat.sub_add_cancel (one_le_quadExpC m)]
    have hb : PowerSeries.X * (PowerSeries.X ^ (quadExpB m - 1) : PowerSeries ℤ) =
        PowerSeries.X ^ quadExpB m := by
      rw [← pow_succ', Nat.sub_add_cancel (one_le_quadExpB m)]
    rw [← hc, ← hb]; ring
  have hcomb := (htwo.sub FalseThetaAux.hasSum_r10).add hx11
  rw [← balaFalseThetaSeries_eq_two_sub_r10_add_X_mul_r11] at hcomb
  refine hcomb.congr_fun fun m => ?_
  unfold FalseThetaAux.r10Summand
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · rw [ite_eq_right (by omega : m ≠ 0),
      ite_eq_right (by omega : ¬(0 ≤ m)),
      ite_eq_left (by omega : m ≤ 0)]
    ring
  · simp only [ ↓reduceIte, le_refl, quadExpA_zero, quadExpC_zero, quadExpD_zero,
      pow_zero, pow_one]
    ring
  · rw [ite_eq_right (by omega : m ≠ 0),
      ite_eq_left (by omega : 0 ≤ m),
      ite_eq_right (by omega : ¬(m ≤ 0))]
    ring

/-- Strengthening 2 — Uncrowded Odd-Denominator Companion `R_{3,1}(q)`: `{-1, 0, 1}`
coefficients and exact modulo-48 shifted support. -/
theorem bala_false_theta_companion_r31 :
    (∀ d : ℕ,
      balaFalseThetaCompanionSeries.coeff d = -1 ∨
        balaFalseThetaCompanionSeries.coeff d = 0 ∨
        balaFalseThetaCompanionSeries.coeff d = 1) ∧
      ∀ d : ℕ,
        balaFalseThetaCompanionSeries.coeff d ≠ 0 ↔ IsMod48CompanionExponent (d + 1) := by
  have hcoeff : ∀ d : ℕ,
      balaFalseThetaCompanionSeries.coeff d =
        r10Series.coeff (d + 1) - r11Series.coeff (d + 1) := by
    intro d
    have hxk : (PowerSeries.X * balaFalseThetaCompanionSeries).coeff (d + 1) =
        balaFalseThetaCompanionSeries.coeff d := by simp
    rw [← hxk, X_mul_balaFalseThetaCompanionSeries_eq_r10_sub_r11, map_sub]
  constructor
  · intro d
    rw [hcoeff d]
    obtain ⟨hb10, hs10⟩ := FalseThetaAux.r10Series_coeff_info (d + 1)
    obtain ⟨hb11, hs11⟩ := FalseThetaAux.r11Series_coeff_info (d + 1)
    have hdisj := mod48_companion_disjoint_of_ne_zero (Nat.succ_ne_zero d)
    by_cases h10 : r10Series.coeff (d + 1) = 0
    · rw [h10]; rcases hb11 with h | h | h <;> omega
    · have h11 : r11Series.coeff (d + 1) = 0 := by
        by_contra h11
        exact hdisj ⟨hs10.mp h10, hs11.mp h11⟩
      rw [h11]; rcases hb10 with h | h | h <;> omega
  · intro d
    rw [hcoeff d]
    obtain ⟨_, hs10⟩ := FalseThetaAux.r10Series_coeff_info (d + 1)
    obtain ⟨_, hs11⟩ := FalseThetaAux.r11Series_coeff_info (d + 1)
    have hdisj := mod48_companion_disjoint_of_ne_zero (Nat.succ_ne_zero d)
    unfold IsMod48CompanionExponent
    rw [← hs10, ← hs11]
    constructor
    · intro hne
      by_contra hboth
      push Not at hboth
      rw [hboth.1, hboth.2] at hne
      exact hne rfl
    · rintro (h10 | h11)
      · have h11_zero : r11Series.coeff (d + 1) = 0 := by
          by_contra h11
          exact hdisj ⟨hs10.mp h10, hs11.mp h11⟩
        omega
      · have h10_zero : r10Series.coeff (d + 1) = 0 := by
          by_contra h10
          exact hdisj ⟨hs10.mp h10, hs11.mp h11⟩
        omega

/-- Strengthening 3 — Parametric Odd-Exponent Unit Range (`k ≤ 3`), Witnesses (`k = 4`, `a = 2`) & Tail Bound. -/
theorem parametric_odd_false_theta_dichotomy :
    (∀ k : ℕ, k ≤ 3 → ∀ R : PowerSeries ℤ, IsBalaFalseThetaParamSeries (2 * k + 1) 0 R →
      ∀ d : ℕ, R.coeff d = -1 ∨ R.coeff d = 0 ∨ R.coeff d = 1) ∧
    (∀ R9 : PowerSeries ℤ, IsBalaFalseThetaParamSeries 9 0 R9 → R9.coeff 67 = 2) ∧
    (∀ k : ℕ, ∀ R : PowerSeries ℤ, IsBalaFalseThetaParamSeries (2 * k + 1) 0 R →
      ∀ d : ℕ, k ^ 2 / 2 < d → (-(2 : ℤ) ^ k ≤ R.coeff d ∧ R.coeff d ≤ (2 : ℤ) ^ k)) ∧
    (∀ R2 : PowerSeries ℤ, IsBalaFalseThetaParamSeries 2 0 R2 → R2.coeff 6 = 2) := by
  refine ⟨?_, ?_, ?_, coeff_six_of_isBalaFalseThetaParamSeries_two⟩
  · intro k hk R hR d
    rw [eq_construct_of_isBalaFalseThetaParamSeries (by omega) hR,
      ← FalseThetaAux.coeff_two_mul_gSeries]
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl
    · exact FalseThetaAux.coeff_gSeries_zero_unit (2 * d)
    · rw [FalseThetaAux.coeff_two_mul_gSeries]
      have hR3 := eq_construct_of_isBalaFalseThetaParamSeries (by omega) isBalaFalseThetaSeries
      rw [show 2 * 1 + 1 = 3 by omega, ← hR3]
      exact bala_false_theta_bounded_coeffs_of_hasSum bala_false_theta_hasSum d
    · exact FalseThetaAux.coeff_gSeries_two_unit d
    · exact FalseThetaAux.coeff_gSeries_three_unit d
  · intro R9 hR9
    have h9 : 9 = 2 * 4 + 1 := rfl
    rw [h9] at hR9
    rw [eq_construct_of_isBalaFalseThetaParamSeries (by omega) hR9,
      ← FalseThetaAux.coeff_two_mul_gSeries,
      show 2 * 67 = 134 by omega,
      FalseThetaAux.coeff_134_gSeries_four]
  · intro k R hR d hd
    rw [eq_construct_of_isBalaFalseThetaParamSeries (by omega) hR,
      ← FalseThetaAux.coeff_two_mul_gSeries,
      FalseThetaAux.gSeries_eq_cPoly_add,
      map_add,
      FalseThetaAux.coeff_cPoly_eq_zero (by omega : k ^ 2 ≤ 2 * d),
      zero_add,
      PowerSeries.coeff_C_mul]
    have hb := FalseThetaAux.coeff_oddProd_mul_gSeries_zero_bounds k (2 * d)
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hs : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [hs, one_mul]; exact hb
    · have hs : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_succ]
      rw [hs, neg_one_mul]; constructor <;> linarith

end OeisA377979
