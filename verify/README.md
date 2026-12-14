# Standalone Exact Verification Suite for OEIS A377979

This folder contains an independent, zero-dependency Python verification script (`check_a377979.py`) and its recorded output (`verification-results.json`) for Peter Bala's December 2024 and January 2025 partial-Euler and false-theta conjectures on `OEIS A377979` together with the companion series `R_{3,1}(q)` and the parametric false-theta family `R_{a,0}(q)`.

Every mathematical computation uses Python's built-in `int` and `fractions.Fraction` types only, with zero floating-point operations (elapsed wall-clock timing uses `time.perf_counter()`) and zero third-party packages.

---

## What `check_a377979.py` Verifies

At default degree bounds `n_s = 2000` and `n_r = 600` (`--n-s 2000 --n-r 600`), the script executes 14 exact checks:

1. **Published OEIS A377979 Prefix and 84-Cell Table 1 Fixture (`check_01_oeis_prefix_66`):** Evaluates `S(q) = (1 - q) * sum_{n >= 0} q^(2n(n+1)) * prod_{k >= 2n+1} (1 - q^k)` in `Z[[q]]` via incremental unit inversion through `q^2000` (`102` nonzero exponents), confirms `[q^0] S(q) = 1` and `[q^1] S(q) = -2`, matches all `66` published terms (`0, 1, 3, ..., 825`) in `seq/A377/A377979.seq`, and asserts exact cell-for-cell agreement across all `84` entries (`0 <= d <= 13` for the `6` series `S(q)`, `R(q)`, `R_{3,1}(q)`, `R_{1,0}(q)`, `R_{1,1}(q)`, and `R_{2,0}(q)`) against the Table 1 fixture `TABLE1_FIXTURE`.
2. **Master Identity I and Pentagonal Bisection (`check_02_step1_pentagonal_bisection_S`):** Confirms `(1 + X) * sum_{m >= 0} X^(m(m+2)) * (X^(2m+2); X^2)_inf = (-X; X^2)_inf * (X^2; X^2)_inf = sum_{k in Z} (-1)^k * (-X)^(k(3k-1)/2)` through degree `2 * min(n_s, 600) = 1200`, verifies that extracting even powers of `(1 - X)` times this series equals `S(q)` through `q^600`, and verifies the bilateral modulo-48 theta expansion `sum_{m in Z} (q^(12m^2+m) + q^(12m^2+11m+3) - q^(12m^2+5m+1) - q^(12m^2+7m+1))` against `S(q)` through `q^2000`.
3. **Schur-Bressoud `q`-Binomials and Quintuple Products (`check_03_qbinom_and_quintuple_products`):** Confirms the finite Schur-Bressoud `q`-binomial polynomial identity for `0 <= n <= 10` and computationally cross-checks the classical `Q = q^8` quintuple-product decomposition `J_1(q) + J_2(q) = S(q)` (cf. Watson 1929; `J_1(q)` and `-q^(-1) J_2(q)` are the `(q; q)_inf`-cleared fivefold product sides of the `Q = q^8` specializations of Slater 1952 identities `#39`/`#83` [with antecedent in Jackson 1928, p. 170] and `#38`/`#86` (equivalently, `(q^8; q^8)_inf` times their four remaining numerator factors), with the latter entering `S(q)` multiplied by `-q`) through degree `min(n_s, 600) = 600`.
4. **Modulo-48 Square Completion and Sole Collision (`check_04_mod48_square_disjointness`):** Confirms `48 * Q_A(m) + 1 = (24m + 1)^2`, `48 * Q_D(m) + 1 = (24m + 7)^2`, `48 * Q_C(m) - 23 = (24m + 5)^2`, and `48 * Q_B(m) - 23 = (24m + 11)^2` across `-50 <= m <= 50` and verifies that `e = 1` (`Q_D(0) = Q_C(0) = 1`, `(X, Y) = (7, 5)` in `X^2 - Y^2 = 24`) is the sole collision among all four branches.
5. **Bala Conjecture 1 (`check_05_conjecture1_bounded_coeffs`):** Confirms `[q^1] S(q) = -2` and `[q^d] S(q) in {-1, 0, 1}` for every `0 <= d <= 2000` with `d != 1`.
6. **Bala Conjecture 2 (`check_06_conjecture2_sign_cycle`):** Confirms across all `100` nonzero terms from `q^3` (`n >= 3`) through `q^2000` that `[q^(a(n))] S(q)` follows the 4-periodic sign cycle `+ + - - + + - - ...`.
7. **Bala Conjecture 3 (`check_07_conjecture3_eight_quadratics`):** Confirms strict monotonicity and the eventually period-8 quasi-polynomial formulas (`n >= 2`, i.e., `a(8n + 1) = 12n^2 + 5n + 1` for `n >= 1` and `a(8n + r) = 12n^2 + c_r * n + d_r` for `r in {2..8}` and `n >= 0`) across all `102` nonzero exponents up to `2000`, together with the `A033577` and `A033578` polynomial cross-references.
8. **Bala Conjecture 4 (`check_08_conjecture4_rational_ogf`):** Confirms both the unit-inverted power series and cleared-denominator polynomial identity `(sum_{k >= 1} a(k) * x^k) * (1 + x)^2 * (1 - x)^3 * (1 + x^4) = x^2 * (x^8 - x^7 - 2x^6 + 3x^5 + 2x^4 - 2x^3 - x^2 + 2x + 1)` through `x^102`.
9. **Bala Conjecture 5 (`check_09_conjecture5_false_theta_support`):** Evaluates `R(q) = sum_{n >= 0} q^(3n) / prod_{k = 1}^{2n} (1 + q^k)` through `q^600` (`55` nonzero exponents) and confirms `[q^0] R(q) = 1`, `[q^1] R(q) = 0`, and `[q^d] R(q) != 0` iff `[q^d] S(q) != 0` for all `0 <= d <= 600` with `d != 1`.
10. **Strengthening 1 on `R(q)` (`check_10_strengthening_R_closed_form_and_alternation`):** Confirms `R(q) = 2 - R_{1,0}(q) + q * R_{1,1}(q)` through `q^600`, exact agreement with the branch-signed bilateral false-theta expansion, `[q^d] R(q) in {-1, 0, 1}` for every `0 <= d <= 600`, and strict `+ - + - ...` sign alternation from `q^3` onward.
11. **Master Identity II and Fine's Pentagonal False-Theta Series (`check_11_master_identity_II_and_fine_false_theta`):** Confirms `W_0(X) = sum_{m >= 0} (-1)^m * X^m / (-X^2; X^2)_m = sum_{k >= 0} X^(k(3k+1)/2) * (1 - X^(2k+1)) = R_{1,0}(X^2) - X * R_{1,1}(X^2)` (`OEIS A143062`, Fine 1988), confirms Peter Bala's January 19, 2025 conjectural formula `2 - F(-X^3, X^2) = (1 + X) * W_0(X)` on [`OEIS A143062`](https://github.com/oeis/oeisdata/blob/21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f/seq/A143/A143062.seq) (`seq/A143/A143062.seq`, `oeis/oeisdata@21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f`) through `X^600`, and confirms even-degree bisection to `R(q)` through `q^300`.
12. **Parametric Odd-vs-Even Exponent Checks (`check_12_parametric_odd_vs_even_exponent_law`):** Evaluates `G_k(X) = 2 - (1 + X^(2k-1)) * G_{k-1}(X)` and even-degree bisection to `R_{2k+1,0}(q)` across `k in {0, 1, 2, 3, 4, 5}` (`a in {1, 3, 5, 7, 9, 11}`) through degree `250`, confirms `{-1, 0, 1}` coefficients across `0 <= d <= 250` for `k <= 3` (`a in {1, 3, 5, 7}`), confirms on the finite prefix `0 <= d <= 250` that `d = 67` (`[q^67] R_{9,0}(q) = 2`) is the earliest degree outside `{-1, 0, 1}` at `k = 4` (with `9` non-unit terms on `0 <= d <= 250`, alongside `42` non-unit terms starting at `(77, 2)` with maximum magnitude `2` on `0 <= d <= 250` at `k = 5`), confirms the tail bound `-2^k <= [q^d] R_{2k+1,0}(q) <= 2^k` for `k^2 // 2 < d <= 250` across `k in {0..5}`, and evaluates `R_{2,0}(q)` (`a = 2`) on the finite prefix `0 <= d <= 400`, confirming `d = 6` (`[q^6] R_{2,0}(q) = 2`) as the earliest degree outside `{-1, 0, 1}` on `0 <= d <= 400`, `max_{d <= 60} |[q^d] R_{2,0}(q)| = 556`, and `[q^400] R_{2,0}(q) = max_{d <= 400} |[q^d] R_{2,0}(q)| = 1,552,050,243`.
13. **Odd-Denominator Companion `R_{3,1}(q)` (`check_13_companion_R31_closed_form`):** Confirms `R_{3,1}(q) = q^(-1) * (R_{1,0}(q) - R_{1,1}(q))`, `[q^d] R_{3,1}(q) in {-1, 0, 1}`, and strict `+ - + -` sign alternation on all `55` nonzero exponents through degree `599`.
14. **Offset, Table 1 Slice Cross-Lock, and Rational Evaluation Boundary Locks (`check_14_p3_boundary_and_rational_locks`):** Confirms `12 * 0^2 + 5 * 0 + 1 = 1 != 0 = a(1)` (verifying the `n >= 1` domain condition on `a(8n + 1)`), `[q^2] S(q) = [q^2] R(q) = 0`, slice agreement of the main computed `S`, `R`, `R_{3,1}`, `R_{1,0}`, `R_{1,1}`, and `R_{2,0}` arrays with all `84` entries of `TABLE1_FIXTURE`, and exact `fractions.Fraction` tail bounds on the rational generating function at `x = 1/2`.

---

## OEIS Fixture Source and License Attribution

The `66`-term numerical integer-prefix array `OEIS_A377979_DATA` in `check_a377979.py` is transcribed from [The On-Line Encyclopedia of Integer Sequences](https://oeis.org) (copyright The OEIS Foundation Inc., licensed under [The OEIS End-User License Agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement), CC BY-SA 4.0) at pinned snapshot [`oeis/oeisdata@21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f`](https://github.com/oeis/oeisdata/blob/21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f/seq/A377/A377979.seq) (`seq/A377/A377979.seq`, blob `41a63275b172cc7b8c9cd3bdfee87fba5136eaf3`, revision `19`, `2025-01-29T22:31:11-05:00`, authored by Peter Bala; cross-referencing `A033577` and `A033578` by N. J. A. Sloane and `A244806` by Robert G. Wilson v). Only the short numerical integer prefix is included for convention verification; no OEIS prose is redistributed.

---

## Reproducing the Verification

Run the default `n_s = 2000`, `n_r = 600` verification and all 13 deliberate single-parameter perturbation failing controls (`--selftest`, evaluated at `N_ctrl = 120` alongside `R_{9,0}` through `q^70`):

```sh
python verify/check_a377979.py --n-s 2000 --n-r 600 --selftest
```

Run reduced smoke bounds:

```sh
python verify/check_a377979.py --n-s 60 --n-r 60
python verify/check_a377979.py --n-s 120 --n-r 120 --selftest
```
