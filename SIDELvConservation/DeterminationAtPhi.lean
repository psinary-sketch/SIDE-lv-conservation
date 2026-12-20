import SIDELvConservation.CouplingsAtPhi
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-!
# The determination of `Φ` by `C₂`, `C₄` and `C₅`, on one named premise

What this file proves.  Three of the seven conditions of `CouplingsAtPhi.lean`, as defined there and
used unchanged -- `C2_halfplane_nonvanishing`, `C4_modularity` and `C5_input` -- determine the
function on the positive reals: any `Φ : ℝ → ℂ` meeting all three equals the kernel's fixed function
`Phi` (T1_MellinFactorization.lean :26) at every `t > 0`, on ONE NAMED PREMISE, `HeckeThetaUnique`.

The premise.  `HeckeThetaUnique` is a definition of a proposition, not an axiom, and it is the
hypothesis of the theorem that uses it; it is not proved here.  It states Hecke's theorem (1936) for the
theta group, as Gelbart and Miller state its consequence ("the space M(2, 1/2, 1) is one dimensional,
and consists of multiples of the θ-function"): a function holomorphic on the upper half-plane with the
theta function's two laws (`τ ↦ τ + 2` and the inversion law, as `C4_modularity` writes them) and
moderate growth is a constant multiple of `jacobiTheta`.  The growth hypothesis is
`‖F τ‖ ≤ B · max 1 ((Im τ)^(-1/2))`, which is the growth the proof supplies.

The growth is not assumed.  `C4_C5_growth` proves it, with no premise, for the `F` that `C4_modularity`
supplies, from `C5_input` (the heat trace on the imaginary axis bounds `F` on the whole half-plane) and
the inversion law of `C4_modularity` (at `τ = i / y`).

Nothing here locates a zero of any function, and nothing here proves or refutes the Riemann
Hypothesis for any function.
-/

namespace SIDELvConservation

open Complex HurwitzZeta Set MeasureTheory

/-! ## [T](1) The premise -/

/-- **The premise (Hecke, 1936), a definition of a proposition, cited and not proved here.**
For every `F : ℂ → ℂ`: if `F` is differentiable at each `τ` with `0 < Im τ`, `F (2 + τ) = F τ` for
every `τ`, `F (-1 / τ) = (-i τ)^(1/2) · F τ` for each `τ` with `0 < Im τ` (clauses (i), (iii) and
(iv) of `C4_modularity` as written there), and `‖F τ‖ ≤ B · max 1 ((Im τ)^(-1/2))` on the upper
half-plane for some real `B`, then `F` is a constant multiple of `jacobiTheta` on the upper half-plane. -/
def HeckeThetaUnique : Prop :=
  ∀ F : ℂ → ℂ,
    (∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ F τ) →
    (∀ τ : ℂ, F (2 + τ) = F τ) →
    (∀ τ : ℂ, 0 < τ.im → F (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * F τ) →
    (∃ B : ℝ, ∀ τ : ℂ, 0 < τ.im → ‖F τ‖ ≤ B * max 1 (τ.im ^ (-(1 / 2 : ℝ)))) →
    ∃ c : ℂ, ∀ τ : ℂ, 0 < τ.im → F τ = c * jacobiTheta τ

/-! ## The heat trace of a non-negative spectrum, lifted to the upper half-plane -/

/-- The lift of the heat trace `∑ exp (-π μₙ t)` of `C5_input` to the upper half-plane:
`τ ↦ ∑ exp (π i μₙ τ)`, which is the heat trace at `t` when `τ = i t`. -/
noncomputable def heatLift (μ : ℤ → ℝ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (μ n : ℂ) * τ)

/-- The norm of one term of the lift. -/
theorem norm_heatTerm (m : ℝ) (τ : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * (m : ℂ) * τ)‖ = Real.exp (-Real.pi * m * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- `C5_input`'s heat trace converges as a real sum at each `t > 0`. -/
theorem heat_summable {Φ : ℝ → ℂ} {μ : ℤ → ℝ}
    (hs : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℤ => ((Real.exp (-Real.pi * μ n * t) : ℝ) : ℂ)) (2 * Φ t + 1))
    {t : ℝ} (ht : 0 < t) : Summable (fun n : ℤ => Real.exp (-Real.pi * μ n * t)) :=
  Complex.summable_ofReal.mp (hs t ht).summable

/-- Step 1: the lift is holomorphic on each half-plane `δ < Im τ` (Weierstrass M-test, the bound
being the heat trace at `δ`). -/
theorem heatLift_differentiableOn {μ : ℤ → ℝ} (hμ : ∀ n, 0 ≤ μ n) {δ : ℝ}
    (hsum : Summable (fun n : ℤ => Real.exp (-Real.pi * μ n * δ))) :
    DifferentiableOn ℂ (heatLift μ) {τ : ℂ | δ < τ.im} := by
  unfold heatLift
  refine differentiableOn_tsum_of_summable_norm hsum (fun n => ?_)
    (isOpen_lt continuous_const Complex.continuous_im) (fun n w hw => ?_)
  · exact ((differentiable_id.const_mul _).cexp).differentiableOn
  · show ‖Complex.exp (Real.pi * Complex.I * (μ n : ℂ) * w)‖ ≤ Real.exp (-Real.pi * μ n * δ)
    rw [norm_heatTerm]
    apply Real.exp_le_exp.mpr
    have h1 : δ < w.im := hw
    have h2 : 0 ≤ Real.pi * μ n := mul_nonneg Real.pi_pos.le (hμ n)
    nlinarith

/-- On the imaginary axis the lift is the heat trace of `C5_input`: `heatLift μ (i t) = 2 Φ t + 1`. -/
theorem heatLift_axis {Φ : ℝ → ℂ} {μ : ℤ → ℝ}
    (hs : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℤ => ((Real.exp (-Real.pi * μ n * t) : ℝ) : ℂ)) (2 * Φ t + 1))
    {t : ℝ} (ht : 0 < t) : heatLift μ (Complex.I * t) = 2 * Φ t + 1 := by
  rw [← (hs t ht).tsum_eq]
  unfold heatLift
  refine tsum_congr (fun n => ?_)
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((Real.pi : ℂ) * (μ n : ℂ) * (t : ℂ)) * Complex.I_mul_I

/-- The lift is bounded in norm by the real heat trace at the same height: `‖L τ‖ ≤ ∑ exp (-π μₙ Im τ)`. -/
theorem norm_heatLift_le {μ : ℤ → ℝ} {τ : ℂ}
    (hsum : Summable (fun n : ℤ => Real.exp (-Real.pi * μ n * τ.im))) :
    ‖heatLift μ τ‖ ≤ ∑' n : ℤ, Real.exp (-Real.pi * μ n * τ.im) := by
  have h : ∀ n : ℤ, ‖Complex.exp (Real.pi * Complex.I * (μ n : ℂ) * τ)‖
      = Real.exp (-Real.pi * μ n * τ.im) := fun n => norm_heatTerm (μ n) τ
  unfold heatLift
  calc ‖∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (μ n : ℂ) * τ)‖
      ≤ ∑' n : ℤ, ‖Complex.exp (Real.pi * Complex.I * (μ n : ℂ) * τ)‖ :=
        norm_tsum_le_tsum_norm (hsum.congr (fun n => (h n).symm))
    _ = ∑' n : ℤ, Real.exp (-Real.pi * μ n * τ.im) := tsum_congr h

/-- Step 2: a function holomorphic on the upper half-plane that equals the lift on the imaginary axis
equals it on the whole upper half-plane (the identity theorem; the half-plane is convex). -/
theorem eq_heatLift_of_axis {μ : ℤ → ℝ} (hμ : ∀ n, 0 ≤ μ n)
    (hsum : ∀ t : ℝ, 0 < t → Summable (fun n : ℤ => Real.exp (-Real.pi * μ n * t)))
    {F : ℂ → ℂ} (hF : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ F τ)
    (hax : ∀ t : ℝ, 0 < t → F (Complex.I * t) = heatLift μ (Complex.I * t)) :
    ∀ τ : ℂ, 0 < τ.im → F τ = heatLift μ τ := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hFa : AnalyticOnNhd ℂ F {τ : ℂ | 0 < τ.im} :=
    DifferentiableOn.analyticOnNhd (fun τ hτ => (hF τ hτ).differentiableWithinAt) hU
  have hGa : AnalyticOnNhd ℂ (heatLift μ) {τ : ℂ | 0 < τ.im} := by
    refine DifferentiableOn.analyticOnNhd (fun τ hτ => ?_) hU
    have hτ' : 0 < τ.im := hτ
    have hmem : τ ∈ {w : ℂ | τ.im / 2 < w.im} := by
      show τ.im / 2 < τ.im
      linarith
    exact ((heatLift_differentiableOn hμ (hsum _ (half_pos hτ'))).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hmem)).differentiableWithinAt
  have hconv : Convex ℝ {τ : ℂ | 0 < τ.im} := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hI : Complex.I ∈ {τ : ℂ | 0 < τ.im} := by
    show 0 < Complex.I.im
    simp
  have hfreq : ∃ᶠ z in nhdsWithin Complex.I {Complex.I}ᶜ, F z = heatLift μ z := by
    have hT : Filter.Tendsto (fun t : ℝ => Complex.I * (t : ℂ)) (nhdsWithin (1 : ℝ) {1}ᶜ)
        (nhdsWithin Complex.I {Complex.I}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) :=
          continuous_const.mul Complex.continuous_ofReal
        have h1 := hc.tendsto 1
        simp only [Complex.ofReal_one, mul_one] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        intro h
        apply ht
        show t = 1
        have h' : Complex.I * (t : ℂ) = Complex.I * ((1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_one, mul_one]
          exact h
        exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h'
    refine hT.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with t ht
    exact hax t ht
  exact fun τ hτ => hFa.eqOn_of_preconnected_of_frequently_eq hGa hconv.isPreconnected hI hfreq hτ

/-! ## [T](3) The bound, from `C4_modularity` and `C5_input`, with no premise -/

/-- **[T](3) THE BOUND.**  Let `C5_input Φ` hold, and let `F` carry the four clauses of
`C4_modularity` for `Φ`.  Then `‖F τ‖ ≤ B · max 1 ((Im τ)^(-1/2))` on the upper half-plane, with
`B` the heat trace at `t = 1`.  Steps 1 and 2: `F` is the lift of the heat trace, so `‖F τ‖` is at most
the heat trace at `Im τ`, which decreases.  Step 3: for `Im τ < 1` the inversion law at `i / y` gives
`F (i y) = y^(-1/2) · F (i / y)`.  No premise is used. -/
theorem C4_C5_growth (Φ : ℝ → ℂ) (h5 : C5_input Φ) (F : ℂ → ℂ)
    (hF1 : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ F τ)
    (hF2 : ∀ t : ℝ, 0 < t → F (Complex.I * t) = 2 * Φ t + 1)
    (hF3 : ∀ τ : ℂ, F (2 + τ) = F τ)
    (hF4 : ∀ τ : ℂ, 0 < τ.im → F (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * F τ) :
    ∃ B : ℝ, ∀ τ : ℂ, 0 < τ.im → ‖F τ‖ ≤ B * max 1 (τ.im ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨μ, hμ, hs⟩ := h5
  have hsum : ∀ t : ℝ, 0 < t → Summable (fun n : ℤ => Real.exp (-Real.pi * μ n * t)) :=
    fun t ht => heat_summable hs ht
  have heq : ∀ τ : ℂ, 0 < τ.im → F τ = heatLift μ τ :=
    eq_heatLift_of_axis hμ hsum hF1 (fun t ht => by rw [hF2 t ht, heatLift_axis hs ht])
  have hbound : ∀ τ : ℂ, 0 < τ.im → ‖F τ‖ ≤ ∑' n : ℤ, Real.exp (-Real.pi * μ n * τ.im) := by
    intro τ hτ
    rw [heq τ hτ]
    exact norm_heatLift_le (hsum _ hτ)
  have hmono : ∀ y : ℝ, 1 ≤ y →
      ∑' n : ℤ, Real.exp (-Real.pi * μ n * y) ≤ ∑' n : ℤ, Real.exp (-Real.pi * μ n * 1) := by
    intro y hy
    refine Summable.tsum_le_tsum (fun n => ?_) (hsum y (by linarith)) (hsum 1 one_pos)
    apply Real.exp_le_exp.mpr
    have h2 : 0 ≤ Real.pi * μ n := mul_nonneg Real.pi_pos.le (hμ n)
    nlinarith
  have haxis : ∀ y : ℝ, 0 < y →
      ‖F (Complex.I * y)‖ = ∑' n : ℤ, Real.exp (-Real.pi * μ n * y) := by
    intro y hy
    have hu : 2 * Φ y + 1 = ((∑' n : ℤ, Real.exp (-Real.pi * μ n * y) : ℝ) : ℂ) :=
      (hs y hy).unique (Complex.hasSum_ofReal.mpr (hsum y hy).hasSum)
    rw [hF2 y hy, hu, Complex.norm_of_nonneg (tsum_nonneg (fun n => (Real.exp_pos _).le))]
  set ℓ1 := ∑' n : ℤ, Real.exp (-Real.pi * μ n * 1) with hℓ1_def
  have hℓ1 : 0 ≤ ℓ1 := tsum_nonneg (fun n => (Real.exp_pos _).le)
  refine ⟨ℓ1, fun τ hτ => ?_⟩
  rcases le_or_gt 1 τ.im with h1 | h1
  · calc ‖F τ‖ ≤ ∑' n : ℤ, Real.exp (-Real.pi * μ n * τ.im) := hbound τ hτ
      _ ≤ ℓ1 := hmono _ h1
      _ = ℓ1 * 1 := (mul_one _).symm
      _ ≤ ℓ1 * max 1 (τ.im ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hℓ1
  · -- Step 3: the inversion law at `i / y`, `y = Im τ < 1`
    set y := τ.im with hy_def
    set r : ℝ := y⁻¹ with hr_def
    have hr : 0 < r := inv_pos.mpr hτ
    have hyr : (y : ℂ) * (r : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hr_def, mul_inv_cancel₀ hτ.ne', Complex.ofReal_one]
    have hτr : 0 < (Complex.I * (r : ℂ)).im := by
      rw [Complex.I_mul_im, Complex.ofReal_re]
      exact hr
    have hne : Complex.I * (r : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    have e1 : (-1 : ℂ) / (Complex.I * (r : ℂ)) = Complex.I * (y : ℂ) := by
      rw [div_eq_iff hne]
      linear_combination (-((y : ℂ) * (r : ℂ))) * Complex.I_mul_I + hyr
    have e2 : -Complex.I * (Complex.I * (r : ℂ)) = (r : ℂ) := by
      linear_combination (-(r : ℂ)) * Complex.I_mul_I
    have hinv : F (Complex.I * y) = (r : ℂ) ^ (1 / 2 : ℂ) * F (Complex.I * r) := by
      have h := hF4 _ hτr
      rw [e1, e2] at h
      exact h
    have hnorm : ‖(r : ℂ) ^ (1 / 2 : ℂ)‖ = y ^ (-(1 / 2 : ℝ)) := by
      have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hh, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.ofReal_re, hr_def,
        Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]
    calc ‖F τ‖ ≤ ∑' n : ℤ, Real.exp (-Real.pi * μ n * y) := hbound τ hτ
      _ = ‖F (Complex.I * y)‖ := (haxis y hτ).symm
      _ = y ^ (-(1 / 2 : ℝ)) * ‖F (Complex.I * r)‖ := by rw [hinv, norm_mul, hnorm]
      _ = y ^ (-(1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-Real.pi * μ n * r) := by rw [haxis r hr]
      _ ≤ y ^ (-(1 / 2 : ℝ)) * ℓ1 :=
          mul_le_mul_of_nonneg_left (hmono r ((one_le_inv₀ hτ).mpr h1.le))
            (Real.rpow_nonneg hτ.le _)
      _ = ℓ1 * y ^ (-(1 / 2 : ℝ)) := mul_comm _ _
      _ ≤ ℓ1 * max 1 (y ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (le_max_right _ _) hℓ1


/-! ## [T](2) The determination, on the premise -/

/-- The bridge the kernel's own proof of `C4_modularity_at_Phi` uses: on the imaginary axis the
theta function is the even kernel, `jacobiTheta (i t) = evenKernel 0 t`. -/
theorem jacobiTheta_I_mul_ofReal (t : ℝ) : jacobiTheta (Complex.I * t) = (evenKernel 0 t : ℂ) := by
  have h := evenKernel_def 0 t
  rw [QuotientAddGroup.mk_zero] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    Complex.exp_zero, one_mul, Complex.ofReal_zero, zero_mul] at h
  rw [jacobiTheta_eq_jacobiTheta₂, ← h]

/-- A function with a nonzero limit at infinity is not integrable on the positive reals. -/
theorem not_integrableOn_Ioi_of_tendsto {f : ℝ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) : ¬ IntegrableOn f (Ioi 0) := by
  intro hint
  have hL' : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hε : 0 < ‖L‖ / 2 := half_pos hL'
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hf.norm.eventually (lt_mem_nhds (half_lt_self hL')))
  have hsub : Ioi (max T 0) ⊆ Ioi 0 := Ioi_subset_Ioi (le_max_right _ _)
  have h2 : IntegrableOn (fun _ : ℝ => ‖L‖ / 2) (Ioi (max T 0)) := by
    refine Integrable.mono' (Integrable.norm (hint.mono_set hsub)) aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    rw [Real.norm_of_nonneg hε.le]
    exact (hT t (le_trans (le_max_left _ _) (le_of_lt ht))).le
  rw [integrableOn_const_iff] at h2
  rcases h2 with h | h
  · rw [enorm_eq_zero] at h
    exact hε.ne' h
  · rw [Real.volume_Ioi] at h
    exact lt_irrefl _ h

/-- The even kernel tends to `1` at infinity (from Mathlib's exponential decay of `evenKernel 0 - 1`). -/
theorem tendsto_evenKernel_zero_atTop :
    Filter.Tendsto (fun t : ℝ => (evenKernel 0 t : ℂ)) Filter.atTop (nhds 1) := by
  obtain ⟨p, hp, hO⟩ := isBigO_atTop_evenKernel_sub (0 : UnitAddCircle)
  have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-p * t)) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hp)
    refine h.congr (fun t => ?_)
    show Real.exp (-(p * t)) = Real.exp (-p * t)
    rw [neg_mul]
  have h0 := hO.trans_tendsto hexp
  rw [if_pos rfl] at h0
  have h1 : Filter.Tendsto (fun t : ℝ => evenKernel 0 t) Filter.atTop (nhds 1) := by
    have h := h0.add_const 1
    simp only [sub_add_cancel, zero_add] at h
    exact h
  have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
  rw [Complex.ofReal_one] at h2
  exact h2

/-- **[T](2) THE DETERMINATION.**  On the premise `HeckeThetaUnique`, the three conditions
`C2_halfplane_nonvanishing`, `C4_modularity` and `C5_input` of `CouplingsAtPhi.lean`, as defined there,
determine the function: `Φ t = Phi t` for every `t > 0`.  Step 4: the premise, with the bound
`C4_C5_growth`, gives `F = c · jacobiTheta`, so `2 Φ t + 1 = c · evenKernel 0 t`.  Step 5: if `c ≠ 1`
then `Φ` tends to `(c - 1) / 2 ≠ 0`, so it is not integrable on the positive reals and its Mellin
transform at `1` is `0`, against `C2_halfplane_nonvanishing` at `s = 2`.  No other hypothesis. -/
theorem couplings_determine_Phi (hH : HeckeThetaUnique) (Φ : ℝ → ℂ)
    (h2 : C2_halfplane_nonvanishing Φ) (h4 : C4_modularity Φ) (h5 : C5_input Φ) :
    ∀ t : ℝ, 0 < t → Φ t = Phi t := by
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := h4
  obtain ⟨c, hc⟩ := hH F hF1 hF3 hF4 (C4_C5_growth Φ h5 F hF1 hF2 hF3 hF4)
  have hK : ∀ t : ℝ, 0 < t → 2 * Φ t + 1 = c * (evenKernel 0 t : ℂ) := by
    intro t ht
    have him : 0 < (Complex.I * (t : ℂ)).im := by
      rw [Complex.I_mul_im, Complex.ofReal_re]
      exact ht
    rw [← hF2 t ht, hc _ him, jacobiTheta_I_mul_ofReal]
  have hc1 : c = 1 := by
    by_contra hne
    have hlim : Filter.Tendsto Φ Filter.atTop (nhds ((c - 1) / 2)) := by
      have h' : Filter.Tendsto (fun t : ℝ => (c * (evenKernel 0 t : ℂ) - 1) / 2) Filter.atTop
          (nhds ((c * 1 - 1) / 2)) :=
        ((tendsto_const_nhds.mul tendsto_evenKernel_zero_atTop).sub tendsto_const_nhds).div_const 2
      rw [mul_one] at h'
      refine h'.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      linear_combination (-1 / 2 : ℂ) * hK t ht
    have hnz : (c - 1) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
    have hmel : mellin Φ ((2 : ℂ) / 2) = 0 := by
      rw [mellin]
      apply integral_undef
      intro hint
      apply not_integrableOn_Ioi_of_tendsto hnz hlim
      refine IntegrableOn.congr_fun hint (fun t _ => ?_) measurableSet_Ioi
      rw [show (2 : ℂ) / 2 - 1 = 0 by norm_num, Complex.cpow_zero, one_smul]
    exact h2 2 (by norm_num) hmel
  intro t ht
  have h := hK t ht
  rw [hc1] at h
  simp only [Phi]
  linear_combination h / 2


/-! ## [T](4) The two controls -/

/-- The four clauses of `C4_modularity` for `Phi`, witnessed by `jacobiTheta` itself (the lines of the
kernel's proof of `C4_modularity_at_Phi`, with the witness named). -/
theorem C4_clauses_at_theta :
    (∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ jacobiTheta τ) ∧
    (∀ t : ℝ, 0 < t → jacobiTheta (Complex.I * t) = 2 * Phi t + 1) ∧
    (∀ τ : ℂ, jacobiTheta (2 + τ) = jacobiTheta τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      jacobiTheta (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ) := by
  refine ⟨fun τ hτ => differentiableAt_jacobiTheta hτ, ?_, jacobiTheta_two_add, ?_⟩
  · intro t _
    rw [jacobiTheta_I_mul_ofReal]
    simp only [Phi]
    ring
  · intro τ hτ
    have hS := jacobiTheta_S_smul ⟨τ, hτ⟩
    rw [UpperHalfPlane.modular_S_smul] at hS
    simp only [UpperHalfPlane.coe_mk_subtype] at hS
    have harg : (-1 / τ : ℂ) = (-τ)⁻¹ := by rw [neg_div, one_div, inv_neg]
    rw [harg]
    exact hS

/-- **[T](4)(ii) THE PREMISE IS NOT EMPTY OF CASES.**  The theta function meets the four hypotheses of
`HeckeThetaUnique`, the growth among them, by `C4_C5_growth` at `Phi` with the kernel's own discharge
`C5_input_at_Phi`. -/
theorem hecke_hypotheses_at_theta :
    (∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ jacobiTheta τ) ∧
    (∀ τ : ℂ, jacobiTheta (2 + τ) = jacobiTheta τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      jacobiTheta (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * jacobiTheta τ) ∧
    ∃ B : ℝ, ∀ τ : ℂ, 0 < τ.im → ‖jacobiTheta τ‖ ≤ B * max 1 (τ.im ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := C4_clauses_at_theta
  exact ⟨h1, h3, h4, C4_C5_growth Phi C5_input_at_Phi jacobiTheta h1 h2 h3 h4⟩

/-- **[T](4)(i) THE NEAREST CASE WHERE THE CONCLUSION FAILS: `C4_modularity` alone does not determine
the function.**  `Ψ t = (2 · evenKernel 0 t - 1) / 2` meets `C4_modularity` with `F = 2 · jacobiTheta`,
and `Ψ` differs from `Phi` at `t = 1`. -/
theorem C4_alone_does_not_determine :
    C4_modularity (fun t => (2 * (evenKernel 0 t : ℂ) - 1) / 2) ∧
      ∃ t : ℝ, 0 < t ∧ (2 * (evenKernel 0 t : ℂ) - 1) / 2 ≠ Phi t := by
  obtain ⟨h1, _, h3, h4⟩ := C4_clauses_at_theta
  refine ⟨⟨fun τ => 2 * jacobiTheta τ, fun τ hτ => (h1 τ hτ).const_mul 2, fun t _ => ?_,
    fun τ => ?_, fun τ hτ => ?_⟩, 1, one_pos, ?_⟩
  · show 2 * jacobiTheta (Complex.I * t) = 2 * ((2 * (evenKernel 0 t : ℂ) - 1) / 2) + 1
    rw [jacobiTheta_I_mul_ofReal]
    ring
  · show 2 * jacobiTheta (2 + τ) = 2 * jacobiTheta τ
    rw [h3]
  · show 2 * jacobiTheta (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) * (2 * jacobiTheta τ)
    rw [h4 τ hτ]
    ring
  · have hpos : 0 < evenKernel 0 1 := by
      have hs := hasSum_int_evenKernel (0 : ℝ) one_pos
      rw [QuotientAddGroup.mk_zero] at hs
      rw [← hs.tsum_eq]
      exact hs.summable.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    simp only [Phi]
    intro h
    have h0 : (evenKernel 0 1 : ℂ) = 0 := by linear_combination 2 * h
    exact hpos.ne' (by exact_mod_cast h0)

end SIDELvConservation
