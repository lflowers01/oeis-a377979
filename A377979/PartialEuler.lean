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
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Partial-Euler Master Identity & Bilateral Modulo-48 Theta Series (OEIS A377979)

This module establishes convergence and the bilateral modulo-48 theta decomposition of Peter Bala's
partial-Euler series `S(q) = balaPartialEulerSeries` in `PowerSeries ℤ`:

1. Multipliability of every shifted Euler tail product and unique existence of
   `unscaledPartialEulerSeries` (`partial_euler_exists_unique`, `unscaledPartialEulerSeries_spec`).
2. Polymorphic finite Rothe-Cauchy `q`-binomial expansion (`rothe_finite_cauchy`) over any
   commutative ring, specialized at `(Q = X^2, z = X^3)` in `PowerSeries ℤ` with
   `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ` and `HasProd.even_mul_odd` to prove
   Master Identity I (`master_identity_one`).
3. Degree-`2d` bisection after multiplying Master Identity I by `1 - X`, yielding
   `bala_partial_euler_bilateral_theta_hasSum` and finite-window coefficient formulas
   `balaPartialEulerSeries_coeff_eq_sum` and `balaPartialEulerSeries_coeff_eq`.
-/

@[expose] public section

namespace OeisA377979

open Filter
open scoped PowerSeries.WithPiTopology Topology

namespace PartialEulerAux

theorem existsUnique_hasSum_of_finset {ι : Type*} (f : ι → PowerSeries ℤ)
    (S : ℕ → Finset ι) (hS : ∀ d i, i ∉ S d → (f i).coeff d = 0) :
    ∃! G : PowerSeries ℤ, HasSum f G := by
  let g : PowerSeries ℤ := PowerSeries.mk fun d => ∑ i ∈ S d, (f i).coeff d
  have hg : HasSum f g := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
    intro d
    rw [PowerSeries.coeff_mk]
    exact hasSum_sum_of_ne_finset_zero (hS d)
  exact ⟨g, hg, fun G hG => hG.unique hg⟩

theorem coeff_of_hasSum_finset {ι : Type*} {f : ι → PowerSeries ℤ} {G : PowerSeries ℤ}
    (hG : HasSum f G) (d : ℕ) (s : Finset ι) (hs : ∀ i, i ∉ s → (f i).coeff d = 0) :
    G.coeff d = ∑ i ∈ s, (f i).coeff d :=
  ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hG d).unique
    (hasSum_sum_of_ne_finset_zero hs)

theorem multipliable_one_sub_X_pow_arith {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    Multipliable (fun j : ℕ => (1 - PowerSeries.X ^ (a + s * j) : PowerSeries ℤ)) := by
  simp_rw [sub_eq_add_neg]
  refine PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ
    (f := fun j : ℕ => -((PowerSeries.X : PowerSeries ℤ) ^ (a + s * j))) ?_
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d => Filter.eventually_atTop.mpr ⟨d + 1, ?_⟩
  intro j hj
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  have hle : j ≤ s * j := Nat.le_mul_of_pos_left j hs
  exact_mod_cast (by omega : d < a + s * j)

theorem multipliable_one_add_X_pow_arith {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    Multipliable (fun j : ℕ => (1 + PowerSeries.X ^ (a + s * j) : PowerSeries ℤ)) := by
  refine PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ
    (f := fun j : ℕ => ((PowerSeries.X : PowerSeries ℤ) ^ (a + s * j))) ?_
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d => Filter.eventually_atTop.mpr ⟨d + 1, ?_⟩
  intro j hj
  rw [PowerSeries.order_X_pow]
  have hle : j ≤ s * j := Nat.le_mul_of_pos_left j hs
  exact_mod_cast (by omega : d < a + s * j)

theorem multipliable_tailEulerProd (n : ℕ) :
    Multipliable (fun j : ℕ => (1 - PowerSeries.X ^ (2 * n + 1 + j) : PowerSeries ℤ)) := by
  simpa only [Nat.one_mul] using
    multipliable_one_sub_X_pow_arith (a := 2 * n + 1) (s := 1) (by omega) (by omega)

theorem coeff_prod_range_one_sub_eq_tprod {f : ℕ → PowerSeries ℤ}
    (hmul : Multipliable (fun j => 1 - f j)) {M d : ℕ}
    (hord : ∀ j, M ≤ j → (d : ENat) < (f j).order) :
    (∏ j ∈ Finset.range M, (1 - f j)).coeff d = (∏' j : ℕ, (1 - f j)).coeff d := by
  set c : ℤ := (∏' j : ℕ, (1 - f j)).coeff d
  have ht := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp
    hmul.tendsto_prod_tprod_nat d
  have hmem : ({c} : Set ℤ) ∈ nhds c :=
    IsOpen.mem_nhds (isOpen_discrete ({c} : Set ℤ)) rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht hmem)
  set K := max M N
  have hK : (∏ j ∈ Finset.range K, (1 - f j)).coeff d = c :=
    Set.mem_singleton_iff.mp (hN K (le_max_right M N))
  have hMK : M ≤ K := le_max_left M N
  have hsplit : ∏ j ∈ Finset.range K, (1 - f j) =
      (∏ j ∈ Finset.range M, (1 - f j)) * ∏ j ∈ Finset.Ico M K, (1 - f j) :=
    (Finset.prod_range_mul_prod_Ico (fun j => 1 - f j) hMK).symm
  rw [← hK, hsplit]
  symm
  exact PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (Finset.Ico M K)
    (∏ j ∈ Finset.range M, (1 - f j)) f fun j hj => hord j (Finset.mem_Ico.mp hj).1

theorem coeff_mul_eq_of_coeff_le_eq {R : Type*} [Semiring R] {f₁ f₂ g₁ g₂ : PowerSeries R} {d : ℕ}
    (h₁ : ∀ i ≤ d, f₁.coeff i = g₁.coeff i) (h₂ : ∀ i ≤ d, f₂.coeff i = g₂.coeff i) :
    (f₁ * f₂).coeff d = (g₁ * g₂).coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

def qBinom {R : Type*} [CommRing R] (Q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, j + 1 => qBinom Q m j + Q ^ (j + 1) * qBinom Q m (j + 1)

def qFact {R : Type*} [CommRing R] (Q : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (1 - Q ^ (k + 1))

@[simp]
theorem qFact_zero {R : Type*} [CommRing R] (Q : R) : qFact Q 0 = 1 := rfl

theorem qFact_succ {R : Type*} [CommRing R] (Q : R) (n : ℕ) :
    qFact Q (n + 1) = qFact Q n * (1 - Q ^ (n + 1)) :=
  Finset.prod_range_succ _ n

@[simp]
theorem qBinom_zero_right {R : Type*} [CommRing R] (Q : R) (m : ℕ) : qBinom Q m 0 = 1 := by
  cases m <;> rfl

theorem qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (Q : R) {m j : ℕ} (h : m < j) :
    qBinom Q m j = 0 := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [qBinom, ih (by omega : m < j), ih (by omega : m < j + 1), mul_zero, add_zero]

@[simp]
theorem qBinom_self {R : Type*} [CommRing R] (Q : R) (m : ℕ) : qBinom Q m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [qBinom, ih, qBinom_eq_zero_of_lt Q (Nat.lt_succ_self m)]

theorem qFact_mul_qBinom {R : Type*} [CommRing R] (Q : R) {m j : ℕ} (hj : j ≤ m) :
    qFact Q j * qFact Q (m - j) * qBinom Q m j = qFact Q m := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le hj with hjeq | hjlt
      · obtain rfl : j = m := by omega
        simp
      · have hjle : j ≤ m := by omega
        have hj1le : j + 1 ≤ m := by omega
        have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hsub2 : m - j = m - (j + 1) + 1 := by omega
        rw [hsub1, qBinom, mul_add]
        have ht1 : qFact Q (j + 1) * qFact Q (m - j) * qBinom Q m j =
            (1 - Q ^ (j + 1)) * qFact Q m := by
          rw [qFact_succ Q j]
          calc
            (qFact Q j * (1 - Q ^ (j + 1))) * qFact Q (m - j) * qBinom Q m j
                = (1 - Q ^ (j + 1)) * (qFact Q j * qFact Q (m - j) * qBinom Q m j) := by ring
            _ = (1 - Q ^ (j + 1)) * qFact Q m := by rw [ih hjle]
        have ht2 : qFact Q (j + 1) * qFact Q (m - j) * (Q ^ (j + 1) * qBinom Q m (j + 1)) =
            Q ^ (j + 1) * (1 - Q ^ (m - j)) * qFact Q m := by
          rw [hsub2, qFact_succ Q (m - (j + 1)), ← hsub2]
          calc
            qFact Q (j + 1) * (qFact Q (m - (j + 1)) * (1 - Q ^ (m - j))) *
                  (Q ^ (j + 1) * qBinom Q m (j + 1))
                = Q ^ (j + 1) * (1 - Q ^ (m - j)) *
                    (qFact Q (j + 1) * qFact Q (m - (j + 1)) * qBinom Q m (j + 1)) := by ring
            _ = Q ^ (j + 1) * (1 - Q ^ (m - j)) * qFact Q m := by rw [ih hj1le]
        rw [ht1, ht2, qFact_succ Q m]
        have hpow : Q ^ (j + 1) * Q ^ (m - j) = Q ^ (m + 1) := by
          rw [← pow_add, show j + 1 + (m - j) = m + 1 by omega]
        calc
          (1 - Q ^ (j + 1)) * qFact Q m + Q ^ (j + 1) * (1 - Q ^ (m - j)) * qFact Q m
              = (1 - Q ^ (j + 1) * Q ^ (m - j)) * qFact Q m := by ring
          _ = qFact Q m * (1 - Q ^ (m + 1)) := by rw [hpow, mul_comm]

theorem tri_pred_add (r : ℕ) : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  cases r with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [h, Nat.add_mul_div_right _ _ (Nat.succ_pos 1)]

theorem qFact_X_sq_ne_zero (m : ℕ) :
    qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) m ≠ 0 := by
  intro h0
  have hc : PowerSeries.constantCoeff (qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) m) = 1 := by
    simp [qFact, map_prod]
  rw [h0, map_zero] at hc
  exact zero_ne_one hc

theorem qBinom_mul_qFact_eq_prod_Ico {M m : ℕ} (hm : m ≤ M) :
    qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) M m *
        qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M =
      (∏ k ∈ Finset.Ico m M, (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (k + 1))) *
        (∏ k ∈ Finset.Ico (M - m) M, (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (k + 1))) := by
  set Q : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) ^ 2
  have hsplit1 : qFact Q M = qFact Q m * ∏ k ∈ Finset.Ico m M, (1 - Q ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ hm).symm
  have hsplit2 : qFact Q M = qFact Q (M - m) * ∏ k ∈ Finset.Ico (M - m) M, (1 - Q ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ (Nat.sub_le M m)).symm
  apply mul_left_cancel₀ (mul_ne_zero (qFact_X_sq_ne_zero m) (qFact_X_sq_ne_zero (M - m)))
  calc
    qFact Q m * qFact Q (M - m) * (qBinom Q M m * qFact Q M)
        = (qFact Q m * qFact Q (M - m) * qBinom Q M m) * qFact Q M := by ring
    _ = qFact Q M * qFact Q M := by rw [qFact_mul_qBinom Q hm]
    _ = (qFact Q m * ∏ k ∈ Finset.Ico m M, (1 - Q ^ (k + 1))) *
          (qFact Q (M - m) * ∏ k ∈ Finset.Ico (M - m) M, (1 - Q ^ (k + 1))) :=
          congrArg₂ (· * ·) hsplit1 hsplit2
    _ = qFact Q m * qFact Q (M - m) *
          ((∏ k ∈ Finset.Ico m M, (1 - Q ^ (k + 1))) *
            (∏ k ∈ Finset.Ico (M - m) M, (1 - Q ^ (k + 1)))) := by ring

theorem two_mul_tri_pred_add_three_mul (m : ℕ) :
    2 * (m * (m - 1) / 2) + 3 * m = m * (m + 2) := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self k
    have hmul : (k + 1) * k = r * 2 := by rw [Nat.mul_comm, hr]; ring
    rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
    have hr2 : 2 * r = k * (k + 1) := by omega
    calc
      2 * r + 3 * (k + 1) = k * (k + 1) + 3 * (k + 1) := by rw [hr2]
      _ = (k + 1) * (k + 1 + 2) := by ring

theorem hasProd_evalNegHom {ι : Type*} {f : ι → PowerSeries ℤ} {P : PowerSeries ℤ}
    (hf : HasProd f P) :
    HasProd (fun i => PowerSeries.evalNegHom (f i)) (PowerSeries.evalNegHom P) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ] at hf ⊢
  intro d
  simp_rw [← map_prod, PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  exact ((continuous_of_discreteTopology (f := fun x : ℤ => (-1 : ℤ) ^ d * x)).tendsto _).comp
    (hf d)

theorem evalNegHom_pentagonalSeries_eq_prod :
    (1 + PowerSeries.X) *
        ((∏' i : ℕ, (1 + PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ)) *
          (∏' k : ℕ, (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ))) =
      PowerSeries.evalNegHom (PowerSeries.pentagonalSeries ℤ) := by
  have hp := hasProd_evalNegHom (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
  have hodd_tail :=
    (multipliable_one_add_X_pow_arith (a := 3) (s := 2) (by omega) (by omega)).hasProd
  have hodd_shift : (fun i : ℕ => (1 + PowerSeries.X ^ (3 + 2 * i) : PowerSeries ℤ)) =
      fun i : ℕ => (1 + PowerSeries.X ^ (2 * (i + 1) + 1) : PowerSeries ℤ) := by
    funext i; congr 2; omega
  have hodd_tail_eq :
      (∏' i : ℕ, (1 + PowerSeries.X ^ (3 + 2 * i) : PowerSeries ℤ)) =
        ∏' i : ℕ, (1 + PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ) :=
    tprod_congr fun i => by congr 2; omega
  rw [hodd_tail_eq, hodd_shift] at hodd_tail
  have hodd := HasProd.zero_mul
    (f := fun n : ℕ => (1 + PowerSeries.X ^ (2 * n + 1) : PowerSeries ℤ)) hodd_tail
  simp only [Nat.mul_zero, Nat.zero_add, pow_one] at hodd
  have heven :=
    (multipliable_one_sub_X_pow_arith (a := 2) (s := 2) (by omega) (by omega)).hasProd
  have heven_eq :
      (fun k : ℕ => (1 - PowerSeries.X ^ (2 + 2 * k) : PowerSeries ℤ)) =
        fun k : ℕ => (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ) := by
    funext k; congr 2; omega
  have heven_tprod :
      (∏' k : ℕ, (1 - PowerSeries.X ^ (2 + 2 * k) : PowerSeries ℤ)) =
        ∏' k : ℕ, (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ) :=
    tprod_congr fun k => by congr 2; omega
  rw [heven_tprod, heven_eq] at heven
  let g : ℕ → PowerSeries ℤ := fun n =>
    PowerSeries.evalNegHom (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)
  have hg_even : (fun k : ℕ => g (2 * k)) =
      fun k : ℕ => (1 + PowerSeries.X ^ (2 * k + 1) : PowerSeries ℤ) := by
    funext k
    simp only [g, map_sub, map_one, map_pow, PowerSeries.evalNegHom_X]
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ, sub_neg_eq_add]
  have hg_odd : (fun k : ℕ => g (2 * k + 1)) =
      fun k : ℕ => (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ) := by
    funext k
    simp only [g, map_sub, map_one, map_pow, PowerSeries.evalNegHom_X]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_sq, ← pow_mul,
      show 2 * (k + 1) = 2 * k + 2 by omega]
  rw [← hg_even] at hodd
  rw [← hg_odd] at heven
  have hcomb := hodd.even_mul_odd heven
  rw [mul_assoc] at hcomb
  have hres := hcomb.unique hp
  rwa [hg_odd] at hres

noncomputable def wTerm (m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X ^ (m * (m + 2)) : PowerSeries ℤ) *
    ∏' j : ℕ, (1 - PowerSeries.X ^ (2 * m + 2 + 2 * j) : PowerSeries ℤ)

theorem summable_wTerm : Summable wTerm := by
  obtain ⟨W, hW, _⟩ := existsUnique_hasSum_of_finset wTerm
    (fun d => Finset.range (d + 1)) fun d m hm => by
      rw [Finset.mem_range] at hm
      have hle : m ≤ m * (m + 2) := Nat.le_mul_of_pos_right m (by omega)
      rw [wTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  exact hW.summable

theorem coeff_tsum_wTerm (d : ℕ) {N : ℕ} (hN : d + 1 ≤ N) :
    (∑' m : ℕ, wTerm m).coeff d = ∑ m ∈ Finset.range N, (wTerm m).coeff d :=
  coeff_of_hasSum_finset summable_wTerm.hasSum d (Finset.range N) fun m hm => by
    rw [Finset.mem_range] at hm
    have hle : m ≤ m * (m + 2) := Nat.le_mul_of_pos_right m (by omega)
    rw [wTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

theorem coeff_wTerm_eq_rothe_summand {d m : ℕ} (hm : m ≤ d + 1) :
    ((PowerSeries.X ^ (m * (m + 2)) : PowerSeries ℤ) *
        (qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) (d + 1) m *
          qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (d + 1))).coeff d =
      (wTerm m).coeff d := by
  rw [wTerm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · set M := d + 1
    set r := d - m * (m + 2)
    have hm2 : m * 2 ≤ m * (m + 2) := Nat.mul_le_mul_left m (by omega)
    rw [qBinom_mul_qFact_eq_prod_Ico hm]
    have hord_outer : ∀ k ∈ Finset.Ico (M - m) M,
        (r : ENat) < (((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (k + 1)).order := by
      intro k hk
      rw [← pow_mul, PowerSeries.order_X_pow]
      have hk_lo : M - m ≤ k := (Finset.mem_Ico.mp hk).1
      exact_mod_cast (by omega : r < 2 * (k + 1))
    rw [PowerSeries.coeff_mul_prod_one_sub_of_lt_order r _ _ _ hord_outer]
    have hreindex :
        ∏ k ∈ Finset.Ico m M, (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (k + 1)) =
          ∏ j ∈ Finset.range (M - m),
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 2 + 2 * j)) := by
      refine Finset.prod_bij (fun k _ => k - m)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h => by
          have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
        (fun j hj =>
          ⟨m + j, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩)
        (fun k hk => ?_)
      have := Finset.mem_Ico.mp hk
      rw [← pow_mul]
      congr 2; omega
    rw [hreindex]
    exact coeff_prod_range_one_sub_eq_tprod
      (multipliable_one_sub_X_pow_arith (a := 2 * m + 2) (s := 2) (by omega) (by omega))
      (M := M - m) (d := r) fun j hj => by
        rw [PowerSeries.order_X_pow]
        exact_mod_cast (by omega : r < 2 * m + 2 + 2 * j)
  · rfl

noncomputable def evenBisect {R : Type*} [Semiring R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun d => f.coeff (2 * d)

@[simp]
theorem coeff_evenBisect {R : Type*} [Semiring R] (f : PowerSeries R) (d : ℕ) :
    (evenBisect f).coeff d = f.coeff (2 * d) :=
  PowerSeries.coeff_mk d _

theorem hasSum_evenBisect {ι : Type*} {g : ι → PowerSeries ℤ} {F : PowerSeries ℤ}
    (hF : HasSum g F) :
    HasSum (fun i => evenBisect (g i)) (evenBisect F) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ] at hF ⊢
  intro d
  simpa only [coeff_evenBisect] using hF (2 * d)

theorem evenBisect_expand_two (f : PowerSeries ℤ) :
    evenBisect (PowerSeries.expand 2 (Nat.succ_ne_zero 1) f) = f := by
  ext d
  rw [coeff_evenBisect, PowerSeries.coeff_expand_mul 2 (Nat.succ_ne_zero 1)]

theorem evenBisect_one_sub_X_sq_mul (f : PowerSeries ℤ) :
    evenBisect ((1 - PowerSeries.X ^ 2) * f) = (1 - PowerSeries.X) * evenBisect f := by
  ext d
  rw [coeff_evenBisect, sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub, coeff_evenBisect,
    PowerSeries.coeff_X_pow_mul', ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
  cases d with
  | zero => simp
  | succ k =>
    rw [ite_eq_left (by omega : 2 ≤ 2 * (k + 1)), ite_eq_left (by omega : 1 ≤ k + 1),
      show 2 * (k + 1) - 2 = 2 * k by omega, show k + 1 - 1 = k by omega, coeff_evenBisect]

theorem expand_two_tailEulerProd (n : ℕ) :
    PowerSeries.expand 2 (Nat.succ_ne_zero 1) (tailEulerProd n) =
      ∏' j : ℕ, (1 - PowerSeries.X ^ (4 * n + 2 + 2 * j) : PowerSeries ℤ) := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  ext d
  set M := d + 1
  have hfin :
      PowerSeries.expand 2 h2
          (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (2 * n + 1 + j) : PowerSeries ℤ)) =
        ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (4 * n + 2 + 2 * j) : PowerSeries ℤ) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 2; omega
  have hrhs := coeff_prod_range_one_sub_eq_tprod
    (multipliable_one_sub_X_pow_arith (a := 4 * n + 2) (s := 2) (by omega) (by omega))
    (M := M) (d := d) fun j hj => by
      rw [PowerSeries.order_X_pow]
      exact_mod_cast (by omega : d < 4 * n + 2 + 2 * j)
  rw [← hrhs, ← hfin, PowerSeries.coeff_expand 2 h2, PowerSeries.coeff_expand 2 h2]
  split_ifs with hdvd
  · rw [tailEulerProd]
    symm
    exact coeff_prod_range_one_sub_eq_tprod (multipliable_tailEulerProd n)
      (M := M) (d := d / 2) fun j hj => by
        rw [PowerSeries.order_X_pow]
        have hdiv : d / 2 ≤ d := Nat.div_le_self d 2
        exact_mod_cast (by omega : d / 2 < 2 * n + 1 + j)
  · rfl

theorem evenBisect_wTerm_even (n : ℕ) :
    evenBisect (wTerm (2 * n)) =
      (PowerSeries.X ^ (2 * n * (n + 1)) : PowerSeries ℤ) * tailEulerProd n := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  have hrew : wTerm (2 * n) =
      PowerSeries.expand 2 h2
        ((PowerSeries.X ^ (2 * n * (n + 1)) : PowerSeries ℤ) * tailEulerProd n) := by
    rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, expand_two_tailEulerProd]
    unfold wTerm
    refine congrArg₂ (· * ·) ?_ ?_
    · congr 1; ring
    · refine tprod_congr fun j => ?_
      congr 2; ring
  rw [hrew, evenBisect_expand_two]

theorem evenBisect_wTerm_odd (n : ℕ) : evenBisect (wTerm (2 * n + 1)) = 0 := by
  have h2 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  ext d
  rw [coeff_evenBisect, map_zero, wTerm, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · set r := 2 * d - (2 * n + 1) * (2 * n + 1 + 2)
    have hrodd : ¬(2 ∣ r) := by
      have hprod : (2 * n + 1) * (2 * n + 1 + 2) = 2 * (2 * n * n + 4 * n + 1) + 1 := by ring
      omega
    have htprod := coeff_prod_range_one_sub_eq_tprod
      (multipliable_one_sub_X_pow_arith (a := 2 * (2 * n + 1) + 2) (s := 2) (by omega) (by omega))
      (M := r + 1) (d := r) fun j hj => by
        rw [PowerSeries.order_X_pow]
        exact_mod_cast (by omega : r < 2 * (2 * n + 1) + 2 + 2 * j)
    have hexp :
        ∏ j ∈ Finset.range (r + 1),
            (1 - PowerSeries.X ^ (2 * (2 * n + 1) + 2 + 2 * j) : PowerSeries ℤ) =
          PowerSeries.expand 2 h2
            (∏ j ∈ Finset.range (r + 1),
              (1 - PowerSeries.X ^ (2 * n + 2 + j) : PowerSeries ℤ)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
      congr 2; omega
    rw [← htprod, hexp, PowerSeries.coeff_expand 2 h2, ite_eq_right hrodd]
  · rfl

theorem negOnePow_sq (z : ℤ) :
    ((Int.negOnePow z : ℤˣ) : ℤ) * ((Int.negOnePow z : ℤˣ) : ℤ) = 1 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.negOnePow_add, Units.val_mul]
    simp [ih]
  | pred _ _ =>
    rw [sub_eq_add_neg, Int.negOnePow_add, Units.val_mul]
    simp

theorem natCast_quadExpA (m : ℤ) : (quadExpA m : ℤ) = 12 * m ^ 2 + m :=
  Int.toNat_of_nonneg (by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : m ≤ -1 := by omega
      nlinarith)

theorem natCast_quadExpB (m : ℤ) : (quadExpB m : ℤ) = 12 * m ^ 2 + 11 * m + 3 :=
  Int.toNat_of_nonneg (by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : m ≤ -1 := by omega
      nlinarith [sq_nonneg (m + 1)])

theorem natCast_quadExpC (m : ℤ) : (quadExpC m : ℤ) = 12 * m ^ 2 + 5 * m + 1 :=
  Int.toNat_of_nonneg (by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : m ≤ -1 := by omega
      nlinarith)

theorem natCast_quadExpD (m : ℤ) : (quadExpD m : ℤ) = 12 * m ^ 2 + 7 * m + 1 :=
  Int.toNat_of_nonneg (by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : m ≤ -1 := by omega
      nlinarith)

theorem quadExpB_ge_one (m : ℤ) : 1 ≤ quadExpB m := by
  have h := natCast_quadExpB m
  have hp : 1 ≤ 12 * m ^ 2 + 11 * m + 3 := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : m ≤ -1 := by omega
      nlinarith [sq_nonneg (m + 1)]
  omega

theorem quadExpC_ge_one (m : ℤ) : 1 ≤ quadExpC m := by
  have h := natCast_quadExpC m
  have hp : 1 ≤ 12 * m ^ 2 + 5 * m + 1 := by
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · have : m ≤ -1 := by omega
      nlinarith
  omega

theorem pentagonal_neg_four_mul (m : ℤ) : pentagonal (-4 * m) = 2 * quadExpA m := by
  apply Nat.cast_injective (R := ℤ)
  have hp := two_mul_natCast_pentagonal (-4 * m)
  have hq := natCast_quadExpA m
  push_cast
  linarith [show (-4 * m) * (3 * (-4 * m) - 1) = 4 * (12 * m ^ 2 + m) by ring]

theorem pentagonal_neg_four_mul_sub_one (m : ℤ) : pentagonal (-4 * m - 1) = 2 * quadExpD m := by
  apply Nat.cast_injective (R := ℤ)
  have hp := two_mul_natCast_pentagonal (-4 * m - 1)
  have hq := natCast_quadExpD m
  push_cast
  linarith [show (-4 * m - 1) * (3 * (-4 * m - 1) - 1) = 4 * (12 * m ^ 2 + 7 * m + 1) by ring]

theorem pentagonal_four_mul_add_one (m : ℤ) :
    pentagonal (4 * m + 1) = 2 * (quadExpC m - 1) + 1 := by
  apply Nat.cast_injective (R := ℤ)
  have hp := two_mul_natCast_pentagonal (4 * m + 1)
  have hq := natCast_quadExpC m
  have hge := quadExpC_ge_one m
  have hcast : ((2 * (quadExpC m - 1) + 1 : ℕ) : ℤ) = 2 * (quadExpC m : ℤ) - 1 := by omega
  rw [hcast]
  linarith [show (4 * m + 1) * (3 * (4 * m + 1) - 1) = 4 * (12 * m ^ 2 + 5 * m + 1) - 2 by ring]

theorem pentagonal_four_mul_add_two (m : ℤ) :
    pentagonal (4 * m + 2) = 2 * (quadExpB m - 1) + 1 := by
  apply Nat.cast_injective (R := ℤ)
  have hp := two_mul_natCast_pentagonal (4 * m + 2)
  have hq := natCast_quadExpB m
  have hge := quadExpB_ge_one m
  have hcast : ((2 * (quadExpB m - 1) + 1 : ℕ) : ℤ) = 2 * (quadExpB m : ℤ) - 1 := by omega
  rw [hcast]
  linarith [show (4 * m + 2) * (3 * (4 * m + 2) - 1) = 4 * (12 * m ^ 2 + 11 * m + 3) - 2 by ring]

noncomputable def pTerm (k : ℤ) : PowerSeries ℤ :=
  (1 - PowerSeries.X) *
    ((((Int.negOnePow k : ℤˣ) : ℤ) : PowerSeries ℤ) * (-PowerSeries.X) ^ pentagonal k)

theorem evenBisect_X_pow_two_mul (e : ℕ) :
    evenBisect (PowerSeries.X ^ (2 * e) : PowerSeries ℤ) = PowerSeries.X ^ e := by
  ext d
  rw [coeff_evenBisect, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> omega

theorem evenBisect_X_pow_two_mul_add_one (e : ℕ) :
    evenBisect (PowerSeries.X ^ (2 * e + 1) : PowerSeries ℤ) = 0 := by
  ext d
  rw [coeff_evenBisect, map_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

theorem evenBisect_one_sub_X_mul_even (e : ℕ) :
    evenBisect ((1 - PowerSeries.X) * (-PowerSeries.X : PowerSeries ℤ) ^ (2 * e)) =
      PowerSeries.X ^ e := by
  have hpow : (-PowerSeries.X : PowerSeries ℤ) ^ (2 * e) = PowerSeries.X ^ (2 * e) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hpow, sub_mul, one_mul, ← pow_succ']
  ext d
  rw [coeff_evenBisect, map_sub, ← coeff_evenBisect, ← coeff_evenBisect,
    evenBisect_X_pow_two_mul, evenBisect_X_pow_two_mul_add_one, map_zero, sub_zero]

theorem evenBisect_one_sub_X_mul_odd (e : ℕ) :
    evenBisect ((1 - PowerSeries.X) * (-PowerSeries.X : PowerSeries ℤ) ^ (2 * e + 1)) =
      PowerSeries.X ^ (e + 1) := by
  have hpow : (-PowerSeries.X : PowerSeries ℤ) ^ (2 * e + 1) = -(PowerSeries.X ^ (2 * e + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
  have hmul : (1 - PowerSeries.X) * (-(PowerSeries.X ^ (2 * e + 1) : PowerSeries ℤ)) =
      PowerSeries.X ^ (2 * (e + 1)) - PowerSeries.X ^ (2 * e + 1) := by
    rw [show 2 * (e + 1) = 1 + (2 * e + 1) by omega, pow_add, pow_one]
    ring
  rw [hpow, hmul]
  ext d
  rw [coeff_evenBisect, map_sub, ← coeff_evenBisect, ← coeff_evenBisect,
    evenBisect_X_pow_two_mul, evenBisect_X_pow_two_mul_add_one, map_zero, sub_zero]

theorem evenBisect_neg (f : PowerSeries ℤ) : evenBisect (-f) = -evenBisect f := by
  ext d; simp

theorem evenBisect_pTerm_zero (m : ℤ) :
    evenBisect (pTerm (-4 * m)) = PowerSeries.X ^ quadExpA m := by
  have hsgn : ((Int.negOnePow (-4 * m) : ℤˣ) : ℤ) = 1 := by
    rw [show -4 * m = (-2 * m) + (-2 * m) by ring, Int.negOnePow_add, Units.val_mul,
      negOnePow_sq]
  unfold pTerm
  rw [hsgn, Int.cast_one, one_mul, pentagonal_neg_four_mul, evenBisect_one_sub_X_mul_even]

theorem evenBisect_pTerm_three (m : ℤ) :
    evenBisect (pTerm (-4 * m - 1)) = -(PowerSeries.X ^ quadExpD m) := by
  have hsgn : ((Int.negOnePow (-4 * m - 1) : ℤˣ) : ℤ) = -1 := by
    rw [show -4 * m - 1 = ((-2 * m) + (-2 * m)) + (-1) by ring, Int.negOnePow_add,
      Int.negOnePow_add, Units.val_mul, Units.val_mul, negOnePow_sq]
    simp
  unfold pTerm
  rw [hsgn, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, evenBisect_neg,
    pentagonal_neg_four_mul_sub_one, evenBisect_one_sub_X_mul_even]

theorem evenBisect_pTerm_one (m : ℤ) :
    evenBisect (pTerm (4 * m + 1)) = -(PowerSeries.X ^ quadExpC m) := by
  have hsgn : ((Int.negOnePow (4 * m + 1) : ℤˣ) : ℤ) = -1 := by
    rw [show 4 * m + 1 = ((2 * m) + (2 * m)) + 1 by ring, Int.negOnePow_add,
      Int.negOnePow_add, Units.val_mul, Units.val_mul, negOnePow_sq]
    simp
  have hge := quadExpC_ge_one m
  unfold pTerm
  rw [hsgn, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, evenBisect_neg,
    pentagonal_four_mul_add_one, evenBisect_one_sub_X_mul_odd, Nat.sub_add_cancel hge]

theorem evenBisect_pTerm_two (m : ℤ) :
    evenBisect (pTerm (4 * m + 2)) = PowerSeries.X ^ quadExpB m := by
  have hsgn : ((Int.negOnePow (4 * m + 2) : ℤˣ) : ℤ) = 1 := by
    rw [show 4 * m + 2 = (2 * m + 1) + (2 * m + 1) by ring, Int.negOnePow_add, Units.val_mul,
      negOnePow_sq]
  have hge := quadExpB_ge_one m
  unfold pTerm
  rw [hsgn, Int.cast_one, one_mul, pentagonal_four_mul_add_two,
    evenBisect_one_sub_X_mul_odd, Nat.sub_add_cancel hge]

theorem sum_range_four_mul {A : Type*} [AddCommMonoid A] (g : ℕ → A) (N : ℕ) :
    ∑ n ∈ Finset.range (4 * N), g n =
      ∑ j ∈ Finset.range N, (g (4 * j) + g (4 * j + 1) + g (4 * j + 2) + g (4 * j + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 4 * (N + 1) = 4 * N + 3 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [add_assoc]

theorem sum_Icc_four_branches {A : Type*} [AddCommMonoid A] (f : ℤ → A) (K : ℕ) :
    ∑ k ∈ Finset.Icc (-4 * (K : ℤ) - 1) (4 * (K : ℤ) + 2), f k =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (f (-4 * m) + f (4 * m + 2) + f (4 * m + 1) + f (-4 * m - 1)) := by
  have h1 : ∑ k ∈ Finset.Icc (-4 * (K : ℤ) - 1) (4 * (K : ℤ) + 2), f k =
      ∑ n ∈ Finset.range (4 * (2 * K + 1)), f ((n : ℤ) - 4 * (K : ℤ) - 1) := by
    symm
    refine Finset.sum_bij (fun n _ => (n : ℤ) - 4 * (K : ℤ) - 1)
      (fun n hn => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hn; omega))
      (fun n₁ _ n₂ _ h => by omega)
      (fun k hk => ⟨(k + 4 * (K : ℤ) + 1).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ => rfl)
  rw [h1, sum_range_four_mul]
  have h2 : ∑ j ∈ Finset.range (2 * K + 1),
        (f (((4 * j : ℕ) : ℤ) - 4 * (K : ℤ) - 1) +
          f (((4 * j + 1 : ℕ) : ℤ) - 4 * (K : ℤ) - 1) +
          f (((4 * j + 2 : ℕ) : ℤ) - 4 * (K : ℤ) - 1) +
          f (((4 * j + 3 : ℕ) : ℤ) - 4 * (K : ℤ) - 1)) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((f (-4 * (-m)) + f (-4 * (-m) - 1)) + (f (4 * m + 2) + f (4 * m + 1))) := by
    refine Finset.sum_bij (fun j _ => (j : ℤ) - (K : ℤ))
      (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ _ j₂ _ h => by omega)
      (fun m hm => ⟨(m + (K : ℤ)).toNat,
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
        by have := Finset.mem_Icc.mp hm; omega⟩)
      (fun j _ => ?_)
    have e0 : ((4 * j : ℕ) : ℤ) - 4 * (K : ℤ) - 1 = -4 * (-((j : ℤ) - (K : ℤ))) - 1 := by
      push_cast; ring
    have e1 : ((4 * j + 1 : ℕ) : ℤ) - 4 * (K : ℤ) - 1 = -4 * (-((j : ℤ) - (K : ℤ))) := by
      push_cast; ring
    have e2 : ((4 * j + 2 : ℕ) : ℤ) - 4 * (K : ℤ) - 1 = 4 * ((j : ℤ) - (K : ℤ)) + 1 := by
      push_cast; ring
    have e3 : ((4 * j + 3 : ℕ) : ℤ) - 4 * (K : ℤ) - 1 = 4 * ((j : ℤ) - (K : ℤ)) + 2 := by
      push_cast; ring
    rw [e0, e1, e2, e3]
    abel
  have hneg : ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (f (-4 * (-m)) + f (-4 * (-m) - 1)) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (f (-4 * m) + f (-4 * m - 1)) := by
    refine Finset.sum_bij (fun m _ => -m)
      (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ _ m₂ _ h => by omega)
      (fun m hm => ⟨-m, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega), neg_neg m⟩)
      (fun _ _ => rfl)
  rw [h2, Finset.sum_add_distrib, hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by abel

theorem coeff_evenBisect_pTerm_eq_zero_of_not_mem {d : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-4 * ((d + 1 : ℕ) : ℤ) - 1) (4 * ((d + 1 : ℕ) : ℤ) + 2)) :
    (evenBisect (pTerm k)).coeff d = 0 := by
  have hgt : 2 * d + 1 < pentagonal k := by
    have hp := two_mul_natCast_pentagonal k
    have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
    rw [Finset.mem_Icc] at hk
    push_cast at hk
    have hbig : 4 * (d : ℤ) + 4 ≤ k * (3 * k - 1) := by
      rcases le_or_gt k (-4 * ((d : ℤ) + 1) - 2) with hlo | hhi
      · nlinarith
      · have hhi' : 4 * ((d : ℤ) + 1) + 3 ≤ k := by omega
        nlinarith
    omega
  set c : ℤ := ((Int.negOnePow k : ℤˣ) : ℤ) * (-1 : ℤ) ^ pentagonal k
  have hpTerm : pTerm k =
      PowerSeries.C c * PowerSeries.X ^ pentagonal k -
        PowerSeries.C c * PowerSeries.X ^ (pentagonal k + 1) := by
    unfold pTerm
    have hc : PowerSeries.C c =
        (((Int.negOnePow k : ℤˣ) : ℤ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ pentagonal k := by
      simp [c]
    have hx : (-PowerSeries.X : PowerSeries ℤ) ^ pentagonal k =
        (-1 : PowerSeries ℤ) ^ pentagonal k * PowerSeries.X ^ pentagonal k := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hx, pow_succ', hc]
    ring
  rw [coeff_evenBisect, hpTerm, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_self]

noncomputable def thetaTerm (m : ℤ) : PowerSeries ℤ :=
  (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
    PowerSeries.X ^ quadExpB m -
    PowerSeries.X ^ quadExpC m -
    PowerSeries.X ^ quadExpD m

theorem coeff_thetaTerm_eq_zero_of_not_mem {d : ℕ} {m : ℤ}
    (hm : m ∉ Finset.Icc (-(d : ℤ) - 1) ((d : ℤ) + 1)) :
    (thetaTerm m).coeff d = 0 := by
  rw [Finset.mem_Icc] at hm
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hA : d < quadExpA m := by
    have h := natCast_quadExpA m
    rcases le_or_gt m (-(d : ℤ) - 2) with hlo | hhi
    · nlinarith
    · have : (d : ℤ) + 2 ≤ m := by omega
      nlinarith
  have hB : d < quadExpB m := by
    have h := natCast_quadExpB m
    rcases le_or_gt m (-(d : ℤ) - 2) with hlo | hhi
    · nlinarith
    · have : (d : ℤ) + 2 ≤ m := by omega
      nlinarith
  have hC : d < quadExpC m := by
    have h := natCast_quadExpC m
    rcases le_or_gt m (-(d : ℤ) - 2) with hlo | hhi
    · nlinarith
    · have : (d : ℤ) + 2 ≤ m := by omega
      nlinarith
  have hD : d < quadExpD m := by
    have h := natCast_quadExpD m
    rcases le_or_gt m (-(d : ℤ) - 2) with hlo | hhi
    · nlinarith
    · have : (d : ℤ) + 2 ≤ m := by omega
      nlinarith
  simp only [thetaTerm, map_sub, map_add, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega : d ≠ quadExpA m), ite_eq_right (by omega : d ≠ quadExpB m),
    ite_eq_right (by omega : d ≠ quadExpC m), ite_eq_right (by omega : d ≠ quadExpD m)]
  ring

end PartialEulerAux

/-- Multipliability of every `tailEulerProd n` and unique existence of `U(q) ∈ ℤ⟦q⟧`. -/
theorem partial_euler_exists_unique :
    (∀ n : ℕ, Multipliable (fun j : ℕ => (1 - PowerSeries.X ^ (2 * n + 1 + j) : PowerSeries ℤ))) ∧
      ∃! U : PowerSeries ℤ, IsUnscaledPartialEulerSeries U := by
  refine ⟨PartialEulerAux.multipliable_tailEulerProd, ?_⟩
  refine PartialEulerAux.existsUnique_hasSum_of_finset
    (fun n : ℕ => (PowerSeries.X ^ (2 * n * (n + 1)) : PowerSeries ℤ) * tailEulerProd n)
    (fun d => Finset.range (d + 1)) fun d n hn => ?_
  rw [Finset.mem_range] at hn
  have hle : n ≤ 2 * n * (n + 1) := by nlinarith
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Specification of `unscaledPartialEulerSeries` via `Classical.epsilon`. -/
theorem unscaledPartialEulerSeries_spec :
    IsUnscaledPartialEulerSeries unscaledPartialEulerSeries :=
  Classical.epsilon_spec partial_euler_exists_unique.2.exists

/-- Rothe's finite Cauchy polynomial identity over any commutative ring `R`. -/
theorem rothe_finite_cauchy {R : Type*} [CommRing R] (Q z : R) (M : ℕ) :
    ∏ i ∈ Finset.range M, (1 + z * Q ^ i) =
      ∑ m ∈ Finset.range (M + 1),
        Q ^ (m * (m - 1) / 2) * PartialEulerAux.qBinom Q M m * z ^ m := by
  induction M generalizing z with
  | zero => simp [PartialEulerAux.qBinom]
  | succ M ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∏ i ∈ Finset.range M, (1 + z * Q ^ (i + 1)) =
        ∏ i ∈ Finset.range M, (1 + (z * Q) * Q ^ i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pow_succ']
      ring
    rw [hshift, pow_zero, mul_one, ih (z * Q)]
    set c : ℕ → R := fun m => Q ^ ((m + 1) * m / 2) * PartialEulerAux.qBinom Q M m * z ^ m
    have hc_eq : ∑ m ∈ Finset.range (M + 1),
          Q ^ (m * (m - 1) / 2) * PartialEulerAux.qBinom Q M m * (z * Q) ^ m =
        ∑ m ∈ Finset.range (M + 1), c m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [c, mul_pow, ← PartialEulerAux.tri_pred_add m, pow_add]
      ring
    rw [hc_eq, mul_add, mul_one, Finset.sum_mul]
    have hpad : ∑ m ∈ Finset.range (M + 1), c m =
        (∑ j ∈ Finset.range (M + 1), c (j + 1)) + c 0 := by
      have hzero : c (M + 1) = 0 := by
        simp [c, PartialEulerAux.qBinom_eq_zero_of_lt Q (Nat.lt_succ_self M)]
      rw [← add_zero (∑ m ∈ Finset.range (M + 1), c m), ← hzero,
        ← Finset.sum_range_succ c (M + 1), Finset.sum_range_succ' c (M + 1)]
    rw [hpad, Finset.sum_range_succ'
      (fun m => Q ^ (m * (m - 1) / 2) * PartialEulerAux.qBinom Q (M + 1) m * z ^ m) (M + 1)]
    have hc0 : c 0 = Q ^ (0 * (0 - 1) / 2) * PartialEulerAux.qBinom Q (M + 1) 0 * z ^ 0 := by
      simp [c]
    have hstep : ∑ j ∈ Finset.range (M + 1), (c (j + 1) + c j * z) =
        ∑ j ∈ Finset.range (M + 1),
          Q ^ ((j + 1) * (j + 1 - 1) / 2) *
            PartialEulerAux.qBinom Q (M + 1) (j + 1) * z ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, Nat.add_sub_cancel, PartialEulerAux.qBinom,
        ← PartialEulerAux.tri_pred_add (j + 1), pow_add, pow_succ]
      ring
    rw [add_right_comm, ← Finset.sum_add_distrib, hstep, hc0]

/-- Master Identity I: step-1 Rothe expansion equated to `evalNegHom (pentagonalSeries ℤ)`. -/
theorem master_identity_one :
    (1 + PowerSeries.X) *
        (∑' m : ℕ,
          (PowerSeries.X ^ (m * (m + 2)) : PowerSeries ℤ) *
            ∏' j : ℕ, (1 - PowerSeries.X ^ (2 * m + 2 + 2 * j) : PowerSeries ℤ)) =
      PowerSeries.evalNegHom (PowerSeries.pentagonalSeries ℤ) := by
  suffices htsum : (∑' m : ℕ, PartialEulerAux.wTerm m) =
      (∏' i : ℕ, (1 + PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ)) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ)) by
    have hdef : (∑' m : ℕ,
        (PowerSeries.X ^ (m * (m + 2)) : PowerSeries ℤ) *
          ∏' j : ℕ, (1 - PowerSeries.X ^ (2 * m + 2 + 2 * j) : PowerSeries ℤ)) =
      ∑' m : ℕ, PartialEulerAux.wTerm m := rfl
    rw [hdef, htsum]
    exact PartialEulerAux.evalNegHom_pentagonalSeries_eq_prod
  ext d
  set M := d + 1
  have hrothe := congrArg
    (fun u => (u * PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M).coeff d)
    (rothe_finite_cauchy ((PowerSeries.X : PowerSeries ℤ) ^ 2)
      ((PowerSeries.X : PowerSeries ℤ) ^ 3) M)
  have hlhs :
      ((∏ i ∈ Finset.range M,
          (1 + ((PowerSeries.X : PowerSeries ℤ) ^ 3) *
            ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ i)) *
        PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M).coeff d =
      ((∏' i : ℕ, (1 + PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ)) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ))).coeff d := by
    refine PartialEulerAux.coeff_mul_eq_of_coeff_le_eq (fun u hu => ?_) (fun u hu => ?_)
    · have h1 : ∏ i ∈ Finset.range M,
            (1 + ((PowerSeries.X : PowerSeries ℤ) ^ 3) *
              ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ i) =
          ∏ i ∈ Finset.range M, (1 - (-(PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, ← pow_add, sub_neg_eq_add]
        congr 2; omega
      have h2 : (∏' i : ℕ, (1 + PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ)) =
          ∏' i : ℕ, (1 - (-(PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ))) :=
        tprod_congr fun _ => (sub_neg_eq_add _ _).symm
      have hmul : Multipliable
          (fun i : ℕ => 1 - (-(PowerSeries.X ^ (2 * i + 3) : PowerSeries ℤ))) := by
        simpa only [sub_neg_eq_add, show ∀ i : ℕ, 3 + 2 * i = 2 * i + 3 by intro i; omega] using
          PartialEulerAux.multipliable_one_add_X_pow_arith (a := 3) (s := 2) (by omega) (by omega)
      rw [h1, h2]
      exact PartialEulerAux.coeff_prod_range_one_sub_eq_tprod hmul (M := M) (d := u) fun i hi => by
        rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
        exact_mod_cast (by omega : u < 2 * i + 3)
    · have h1 : PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M =
          ∏ k ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 2)) := by
        unfold PartialEulerAux.qFact
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
      have hmul : Multipliable
          (fun k : ℕ => (1 - PowerSeries.X ^ (2 * k + 2) : PowerSeries ℤ)) := by
        simpa only [show ∀ k : ℕ, 2 + 2 * k = 2 * k + 2 by intro k; omega] using
          PartialEulerAux.multipliable_one_sub_X_pow_arith (a := 2) (s := 2) (by omega) (by omega)
      rw [h1]
      exact PartialEulerAux.coeff_prod_range_one_sub_eq_tprod hmul (M := M) (d := u) fun k hk => by
        rw [PowerSeries.order_X_pow]
        exact_mod_cast (by omega : u < 2 * k + 2)
  have hrhs :
      ((∑ m ∈ Finset.range (M + 1),
          ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (m * (m - 1) / 2) *
            PartialEulerAux.qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) M m *
            ((PowerSeries.X : PowerSeries ℤ) ^ 3) ^ m) *
        PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M).coeff d =
      (∑' m : ℕ, PartialEulerAux.wTerm m).coeff d := by
    rw [Finset.sum_mul, map_sum, PartialEulerAux.coeff_tsum_wTerm d (by omega : d + 1 ≤ M + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow :
        ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (m * (m - 1) / 2) *
            PartialEulerAux.qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) M m *
            ((PowerSeries.X : PowerSeries ℤ) ^ 3) ^ m *
          PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M =
        (PowerSeries.X ^ (m * (m + 2)) : PowerSeries ℤ) *
          (PartialEulerAux.qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) (d + 1) m *
            PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (d + 1)) := by
      have hexp :
          ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (m * (m - 1) / 2) *
              ((PowerSeries.X : PowerSeries ℤ) ^ 3) ^ m =
            PowerSeries.X ^ (m * (m + 2)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, PartialEulerAux.two_mul_tri_pred_add_three_mul]
      calc
        ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (m * (m - 1) / 2) *
              PartialEulerAux.qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) M m *
              ((PowerSeries.X : PowerSeries ℤ) ^ 3) ^ m *
            PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M
            = (((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (m * (m - 1) / 2) *
                ((PowerSeries.X : PowerSeries ℤ) ^ 3) ^ m) *
              (PartialEulerAux.qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) M m *
                PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M) := by ring
        _ = (PowerSeries.X ^ (m * (m + 2)) : PowerSeries ℤ) *
              (PartialEulerAux.qBinom ((PowerSeries.X : PowerSeries ℤ) ^ 2) (d + 1) m *
                PartialEulerAux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (d + 1)) := by
              rw [hexp]
    rw [hpow, PartialEulerAux.coeff_wTerm_eq_rothe_summand hmle]
  exact hrhs.symm.trans (hrothe.symm.trans hlhs)

/-- Finite-window sum formula for `[q^d] balaPartialEulerSeries` over `m ∈ [-d - 1, d + 1]`. -/
theorem balaPartialEulerSeries_coeff_eq_sum (d : ℕ) :
    balaPartialEulerSeries.coeff d =
      ∑ m ∈ Finset.Icc (-(d : ℤ) - 1) ((d : ℤ) + 1),
        (((PowerSeries.X ^ quadExpA m : PowerSeries ℤ)).coeff d +
          ((PowerSeries.X ^ quadExpB m : PowerSeries ℤ)).coeff d -
          ((PowerSeries.X ^ quadExpC m : PowerSeries ℤ)).coeff d -
          ((PowerSeries.X ^ quadExpD m : PowerSeries ℤ)).coeff d) := by
  have hmaster : (1 - PowerSeries.X ^ 2) * (∑' m : ℕ, PartialEulerAux.wTerm m) =
      (1 - PowerSeries.X) * PowerSeries.evalNegHom (PowerSeries.pentagonalSeries ℤ) := by
    have hm := congrArg ((1 - PowerSeries.X) * ·) master_identity_one
    simpa only [PartialEulerAux.wTerm, ← mul_assoc,
      show (1 - PowerSeries.X) * (1 + PowerSeries.X) = (1 - PowerSeries.X ^ 2 : PowerSeries ℤ)
        by ring] using hm
  have hbis_w : PartialEulerAux.evenBisect (∑' m : ℕ, PartialEulerAux.wTerm m) =
      unscaledPartialEulerSeries := by
    have hall := PartialEulerAux.hasSum_evenBisect PartialEulerAux.summable_wTerm.hasSum
    have hev : HasSum (fun n : ℕ => PartialEulerAux.evenBisect (PartialEulerAux.wTerm (2 * n)))
        unscaledPartialEulerSeries := by
      simpa only [PartialEulerAux.evenBisect_wTerm_even, IsUnscaledPartialEulerSeries] using
        unscaledPartialEulerSeries_spec
    have hod : HasSum
        (fun n : ℕ => PartialEulerAux.evenBisect (PartialEulerAux.wTerm (2 * n + 1))) 0 := by
      simpa only [PartialEulerAux.evenBisect_wTerm_odd] using
        (hasSum_zero : HasSum (fun _ : ℕ => (0 : PowerSeries ℤ)) 0)
    simpa only [add_zero] using hall.unique (hev.even_add_odd hod)
  have hS_eq : balaPartialEulerSeries =
      PartialEulerAux.evenBisect
        ((1 - PowerSeries.X) * PowerSeries.evalNegHom (PowerSeries.pentagonalSeries ℤ)) := by
    rw [← hmaster, PartialEulerAux.evenBisect_one_sub_X_sq_mul, hbis_w, balaPartialEulerSeries]
  have hp_eval : HasSum PartialEulerAux.pTerm
      ((1 - PowerSeries.X) * PowerSeries.evalNegHom (PowerSeries.pentagonalSeries ℤ)) := by
    have hp := PowerSeries.WithPiTopology.hasSum_pentagonalSeries ℤ
    have heval : HasSum
        (fun k : ℤ =>
          PowerSeries.evalNegHom ((Int.negOnePow k : PowerSeries ℤ) * PowerSeries.X ^ pentagonal k))
        (PowerSeries.evalNegHom (PowerSeries.pentagonalSeries ℤ)) := by
      rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ] at hp ⊢
      intro u
      simp_rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
      exact (hp u).mul_left ((-1 : ℤ) ^ u)
    refine (heval.mul_left (1 - PowerSeries.X)).congr_fun fun k => ?_
    unfold PartialEulerAux.pTerm
    congr 1
    rw [map_mul, map_intCast, map_pow, PowerSeries.evalNegHom_X]
  have hp_bis : HasSum (fun k : ℤ => PartialEulerAux.evenBisect (PartialEulerAux.pTerm k))
      balaPartialEulerSeries := by
    rw [hS_eq]
    exact PartialEulerAux.hasSum_evenBisect hp_eval
  have hc := PartialEulerAux.coeff_of_hasSum_finset hp_bis d
    (Finset.Icc (-4 * ((d + 1 : ℕ) : ℤ) - 1) (4 * ((d + 1 : ℕ) : ℤ) + 2))
    fun k hk => PartialEulerAux.coeff_evenBisect_pTerm_eq_zero_of_not_mem hk
  rw [hc, PartialEulerAux.sum_Icc_four_branches]
  have hIcc : Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) =
      Finset.Icc (-(d : ℤ) - 1) ((d : ℤ) + 1) := by
    congr 1; omega
  rw [hIcc]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PartialEulerAux.evenBisect_pTerm_zero, PartialEulerAux.evenBisect_pTerm_two,
    PartialEulerAux.evenBisect_pTerm_one, PartialEulerAux.evenBisect_pTerm_three,
    map_neg, map_neg]
  ring

/-- Explicit Kronecker-indicator sum for `[q^d] balaPartialEulerSeries` over `[-d - 1, d + 1]`. -/
theorem balaPartialEulerSeries_coeff_eq (d : ℕ) :
    balaPartialEulerSeries.coeff d =
      ∑ m ∈ Finset.Icc (-(d : ℤ) - 1) ((d : ℤ) + 1),
        ((if d = quadExpA m then (1 : ℤ) else 0) +
          (if d = quadExpB m then 1 else 0) -
          (if d = quadExpC m then 1 else 0) -
          (if d = quadExpD m then 1 else 0)) := by
  rw [balaPartialEulerSeries_coeff_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [PowerSeries.coeff_X_pow]

/-- Bilateral modulo-48 theta `HasSum` decomposition of `balaPartialEulerSeries`. -/
theorem bala_partial_euler_bilateral_theta_hasSum :
    HasSum
      (fun m : ℤ =>
        (PowerSeries.X ^ quadExpA m : PowerSeries ℤ) +
          PowerSeries.X ^ quadExpB m -
          PowerSeries.X ^ quadExpC m -
          PowerSeries.X ^ quadExpD m)
      balaPartialEulerSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
  intro d
  rw [balaPartialEulerSeries_coeff_eq_sum d]
  refine (hasSum_sum_of_ne_finset_zero
    (s := Finset.Icc (-(d : ℤ) - 1) ((d : ℤ) + 1))
    (f := fun m : ℤ => (PartialEulerAux.thetaTerm m).coeff d)
    fun m hm => PartialEulerAux.coeff_thetaTerm_eq_zero_of_not_mem hm).congr_fun fun m => ?_
  simp only [PartialEulerAux.thetaTerm, map_sub, map_add]

end OeisA377979
