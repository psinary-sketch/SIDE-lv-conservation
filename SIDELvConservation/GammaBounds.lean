import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Vertical-line norm bounds for the Hadamard input of the completed zeta

Norm bounds for the factors of the completed Riemann zeta function on vertical lines; of these,
`Real.Gamma_le_two_mul_rpow` feeds the C₇-order discharge (via `Gamma_le_exp`), while the vertical-line and edge
bounds are standalone (the Phragmén–Lindelöf route they served was retired).
The Γ factor is the one piece absent from Mathlib at this pin; everything here is classical and of
general use.

## Main results

* `Complex.norm_Gamma_le_Gamma_re`: for `0 < re z`, `‖Γ z‖ ≤ Γ (re z)`. The complex Gamma is
  dominated in norm by the real Gamma of the real part, directly from the Euler integral and the
  triangle inequality under the integral.
* `Complex.norm_riemannZeta_le_tsum`: for `1 < re s`, `‖ζ s‖ ≤ ∑' n, 1 / n ^ (re s)`, from the
  Dirichlet series and term-by-term norm bounding. On the edge `re s = 2` this reads `‖ζ s‖ ≤ ζ 2`.

## Implementation notes

Written to Mathlib conventions (naming, granularity, docstrings, `Complex` namespace) so the file
can be upstreamed as a copy rather than a rewrite. The Gamma bound pushes the norm through the
Euler integral with `norm_integral_le_integral_norm`, rewriting the integrand pointwise on `Ioi 0`
via `Complex.norm_cpow_eq_rpow_re_of_pos`. The zeta bound pushes the norm through the Dirichlet
series with `norm_tsum_le_tsum_norm`, using `Complex.norm_natCast_cpow_of_re_ne_zero` term-by-term.
-/

open Set MeasureTheory
open scoped Real

namespace Complex

/-- For `0 < re z`, the complex Gamma function is bounded in norm by the real Gamma function of the
real part: `‖Γ z‖ ≤ Γ (re z)`.

Immediate from the Euler integral `Complex.Gamma_eq_integral` and the triangle inequality under the
integral: on `Ioi 0` the integrand satisfies `‖(-x).exp * (x : ℂ) ^ (z - 1)‖ = exp (-x) *
x ^ (re z - 1)` (via `norm_cpow_eq_rpow_re_of_pos`), which is exactly the integrand of
`Real.Gamma_eq_integral` at `re z`. -/
theorem norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  dsimp only [GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, norm_real, norm_cpow_eq_rpow_re_of_pos hx0,
    Real.norm_of_nonneg (Real.exp_nonneg _), sub_re, one_re]

/-- Vertical-line norm bound for the Riemann zeta function from its Dirichlet series: for
`1 < re s`, `‖ζ s‖ ≤ ∑' n, 1 / n ^ (re s)`. The right-hand side is the real value `ζ (re s)`; on
the edge `re s = 2` it is `ζ 2 = π ^ 2 / 6`.

Proof: rewrite `ζ` as `∑' n, 1 / (n : ℂ) ^ s` (`zeta_eq_tsum_one_div_nat_cpow`), push the norm
through the sum (`norm_tsum_le_tsum_norm`), and bound term-by-term with
`‖1 / (n : ℂ) ^ s‖ = 1 / n ^ (re s)` (`norm_natCast_cpow_of_re_ne_zero`, which also handles
`n = 0`). Summability of the norms is `summable_one_div_nat_rpow`. -/
theorem norm_riemannZeta_le_tsum {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
  have hs0 : s.re ≠ 0 := ne_of_gt (by linarith)
  have key : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ s‖ = 1 / (n : ℝ) ^ s.re := fun n => by
    rw [norm_div, norm_one, norm_natCast_cpow_of_re_ne_zero n hs0]
  have hsum : Summable fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖ := by
    simp_rw [key]; exact (Real.summable_one_div_nat_rpow (p := s.re)).mpr hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact (norm_tsum_le_tsum_norm hsum).trans_eq (tsum_congr key)

/-- **Edge bound on the line `re s = 2`.** The completed Riemann zeta `Λ₀ = completedRiemannZeta₀`
satisfies the explicit bound `‖Λ₀ s‖ ≤ π⁻¹ · (∑' n, 1 / n ^ 2) + 3/2` there. Since
`∑' n, 1 / n ^ 2 = ζ 2 = π ^ 2 / 6`, the constant is `π/6 + 3/2 ≈ 2.02`.

This is a right-edge datum of the shape `PhragmenLindelof.vertical_strip` would consume; no declaration in the kernel
consumes it (the C₇-order discharge took the theta-Mellin route). On `re s = 2` each factor
of `Λ = π ^ (-s/2) · Γ(s/2) · ζ s` is controlled: `‖π ^ (-s/2)‖ = π⁻¹`, `‖Γ(s/2)‖ ≤ Γ 1 = 1`
(`norm_Gamma_le_Gamma_re`, `re (s/2) = 1`), and `‖ζ s‖ ≤ ∑' n, 1 / n ^ 2` (`norm_riemannZeta_le_tsum`).
The correction terms of `Λ₀ = Λ + 1/s + 1/(1-s)` bound as `‖1/s‖ ≤ 1/2` (`‖s‖ ≥ re s = 2`) and
`‖1/(1-s)‖ ≤ 1` (`‖1-s‖ ≥ |re (1-s)| = 1`). An explicit constant, not an existential, so the edge
hypothesis is independently checkable by arithmetic. -/
theorem norm_completedZeta₀_le_of_re_eq_two {s : ℂ} (hs : s.re = 2) :
    ‖completedRiemannZeta₀ s‖ ≤ Real.pi⁻¹ * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) + 3 / 2 := by
  have hz1 : 1 < s.re := by rw [hs]; norm_num
  have hre2 : (s / 2).re = 1 := by
    rw [show (s / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * s from by push_cast; ring, re_ofReal_mul, hs]
    norm_num
  have hreneg : (-s / 2).re = -1 := by
    rw [show (-s / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) * s from by push_cast; ring, re_ofReal_mul, hs]
    norm_num
  -- Λ₀ = Λ + 1/s + 1/(1-s)
  have hΛ₀ : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    rw [completedRiemannZeta_eq]; ring
  -- Λ = π^(-s/2) · Γ(s/2) · ζ s
  have hΛ : completedRiemannZeta s = (π : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
    rw [completedZeta_eq_tsum_of_one_lt_re hz1, zeta_eq_tsum_one_div_nat_cpow hz1]
  -- the three factor bounds
  have hpi : ‖(π : ℂ) ^ (-s / 2)‖ = Real.pi⁻¹ := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hreneg, Real.rpow_neg_one]
  have hgam : ‖Gamma (s / 2)‖ ≤ 1 := by
    have h := norm_Gamma_le_Gamma_re (z := s / 2) (by rw [hre2]; norm_num)
    rwa [hre2, Real.Gamma_one] at h
  have hzeta : ‖riemannZeta s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ) := by
    have h := norm_riemannZeta_le_tsum hz1; rwa [hs] at h
  have hΛnorm : ‖completedRiemannZeta s‖ ≤ Real.pi⁻¹ * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) := by
    rw [hΛ, norm_mul, norm_mul, hpi]
    calc Real.pi⁻¹ * ‖Gamma (s / 2)‖ * ‖riemannZeta s‖
        ≤ Real.pi⁻¹ * 1 * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) := by gcongr
      _ = Real.pi⁻¹ * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) := by ring
  -- the two correction-term bounds
  have hnorm_s : ‖(1 : ℂ) / s‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    have hs2 : (2 : ℝ) ≤ ‖s‖ := by have h := abs_re_le_norm s; rw [hs] at h; simpa using h
    exact one_div_le_one_div_of_le (by norm_num) hs2
  have hnorm_1s : ‖(1 : ℂ) / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h1 : (1 : ℝ) ≤ ‖1 - s‖ := by
      have h := abs_re_le_norm (1 - s); rw [sub_re, one_re, hs] at h
      rwa [show |(1 : ℝ) - 2| = 1 from by norm_num] at h
    exact (one_div_le_one_div_of_le one_pos h1).trans_eq (by norm_num)
  -- assemble
  rw [hΛ₀]
  calc ‖completedRiemannZeta s + 1 / s + 1 / (1 - s)‖
      ≤ ‖completedRiemannZeta s + 1 / s‖ + ‖(1 : ℂ) / (1 - s)‖ := norm_add_le _ _
    _ ≤ ‖completedRiemannZeta s‖ + ‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / (1 - s)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.pi⁻¹ * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) + 1 / 2 + 1 := by gcongr
    _ = Real.pi⁻¹ * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) + 3 / 2 := by ring

/-- **Reflected edge on `re s = -1`**, free from the edge bound via the functional equation. Since
`completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s` (`completedRiemannZeta₀_one_sub`) and
`re (1 - s) = 2` when `re s = -1`, the `re s = 2` bound transports unchanged: the same explicit
constant `π/6 + 3/2` bounds `‖Λ₀‖` on the left edge of the critical strip. -/
theorem norm_completedZeta₀_le_of_re_eq_neg_one {s : ℂ} (hs : s.re = -1) :
    ‖completedRiemannZeta₀ s‖ ≤ Real.pi⁻¹ * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℝ)) + 3 / 2 := by
  rw [← completedRiemannZeta₀_one_sub s]
  exact norm_completedZeta₀_le_of_re_eq_two (by rw [sub_re, one_re, hs]; norm_num)

end Complex

namespace Real

/-- **Real-Gamma growth** — the classical order-one proof's last ingredient, and the only genuinely
new real-analysis fact in the W-8 route (no complex Stirling). For `1 ≤ a`,
`Γ a ≤ 2 · (2(a-1)/e)^(a-1)`.

The proof dominates the Gamma integrand by its maximum times a half-weight:
`t^{a-1}·e^{-t} ≤ (2(a-1)/e)^{a-1}·e^{-t/2}` on `Ioi 0`, the pointwise bound `t^{a-1}·e^{-t/2} ≤
(2(a-1)/e)^{a-1}` reducing after logs to `log u ≤ u - 1` (`Real.log_le_sub_one_of_pos`) at
`u = t/(2(a-1))`; then `∫₀^∞ e^{-t/2} = 2`. The logarithm of the bound sits inside `A·a·log(a+2)`,
the corrected C₇-order conjunct's form. -/
theorem Gamma_le_two_mul_rpow {a : ℝ} (ha : 1 ≤ a) :
    Gamma a ≤ 2 * (2 * (a - 1) / exp 1) ^ (a - 1) := by
  have hc0 : 0 ≤ a - 1 := by linarith
  set C := (2 * (a - 1) / exp 1) ^ (a - 1) with hC
  have hmax : ∀ t : ℝ, 0 < t → t ^ (a - 1) * exp (-t / 2) ≤ C := by
    intro t ht
    rcases eq_or_lt_of_le hc0 with h0 | hpos
    · rw [hC, ← h0, rpow_zero, rpow_zero, one_mul]
      exact exp_le_one_iff.mpr (by linarith)
    · rw [← log_le_log_iff (by positivity) (by rw [hC]; positivity),
        log_mul (by positivity) (exp_ne_zero _), log_rpow ht, log_exp, hC,
        log_rpow (by positivity), log_div (by positivity) (exp_ne_zero _), log_exp]
      have hlog := log_le_sub_one_of_pos (show (0:ℝ) < t / (2 * (a - 1)) by positivity)
      rw [log_div (by positivity) (by positivity)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hc0
      have hsimp : (a - 1) * (t / (2 * (a - 1)) - 1) = t / 2 - (a - 1) := by
        field_simp
      rw [hsimp] at hmul
      nlinarith [hmul]
  have hdom : ∀ t ∈ Set.Ioi (0 : ℝ), exp (-t) * t ^ (a - 1) ≤ C * exp (-t / 2) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have h1 := mul_le_mul_of_nonneg_right (hmax t ht) (exp_pos (-t / 2)).le
    rw [mul_assoc, ← exp_add, show -t / 2 + -t / 2 = -t by ring] at h1
    rwa [mul_comm (exp (-t)) (t ^ (a - 1))]
  have hexp_int : MeasureTheory.IntegrableOn (fun t => exp (-t / 2)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (a := (-1 / 2 : ℝ)) (by norm_num) 0
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    show exp (-1 / 2 * t) = exp (-t / 2)
    rw [show (-1 / 2 : ℝ) * t = -t / 2 by ring]
  have hExpInt : ∫ t in Set.Ioi (0 : ℝ), exp (-t / 2) = 2 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) (r := 1 / 2) one_pos (by norm_num)
    rw [Gamma_one, mul_one, show ((1 : ℝ) / (1 / 2)) = 2 by norm_num, rpow_one] at h
    calc ∫ t in Set.Ioi (0 : ℝ), exp (-t / 2)
        = ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * exp (-(1 / 2 * t)) := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro t _
          simp only [sub_self, rpow_zero, one_mul]
          congr 1; ring
      _ = 2 := h
  rw [Gamma_eq_integral (by linarith : (0 : ℝ) < a)]
  calc ∫ t in Set.Ioi (0 : ℝ), exp (-t) * t ^ (a - 1)
      ≤ ∫ t in Set.Ioi (0 : ℝ), C * exp (-t / 2) :=
        MeasureTheory.setIntegral_mono_on (GammaIntegral_convergent (by linarith))
          (hexp_int.const_mul C) measurableSet_Ioi hdom
    _ = C * ∫ t in Set.Ioi (0 : ℝ), exp (-t / 2) := MeasureTheory.integral_const_mul C _
    _ = C * 2 := by rw [hExpInt]
    _ = 2 * C := by ring

end Real
