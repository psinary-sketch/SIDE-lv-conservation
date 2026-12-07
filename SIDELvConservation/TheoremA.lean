import Mathlib
import SIDELvConservation.PartialPositivity

/-!
# Theorem A — the statement, its premises, and the lemmas of its written proof (b785, (R395)(4)(a))

The repair of W-ORD-FINITE-RANGE-PREMISE: `partialPositivity_finiteRange` (PartialPositivity.lean)
assumes its range in a premise (`TailBoundPremise`); Theorem A derives it in writing (The Residue of
the Riemann Hypothesis, Appendix A).  This file states Theorem A in the kernel's own objects and
compiles the steps of that proof as lemmas.  `PartialPositivity.lean` is not edited.

**The statement** (`TheoremAStatement`): for `T ≥ 14`, from `VerifiedZerosTo T`, the absence of
zeros of ordinate below 14 in absolute value (`NoZeroBelow14`, a named premise: no statement of the
three kernels gives it), the symmetry of the weights under `ρ ↦ 1 − ρ̄` (`WeightSymmetric`) and
the count of zeros (`ZeroCountBound`: `|N(t) − P(t)| ≤ 2 log t` for `t ≥ 14`,
`P(t) = (t/2π) log(t/2πe) + 7/8`), every limit of the symmetric partial sums
`Σ_{|Im ρ| < X} mult ρ · Re[1 − (1 − 1/ρ)^n]` is positive, for `1 ≤ n ≤ T²`.

* The zeros are `NontrivialZero` (PartialPositivity.lean), each counted once; multiplicity enters
  as the weight `mult`, the same weight in the sums and in the count.  For `mult = 1` the
  symmetry premise holds (`weightSymmetric_one`); for the analytic order it is the symmetry of
  the order under `ρ ↦ 1 − ρ̄`, carried as the premise.
* The symmetries of the zero set are derived from Mathlib: `riemannZeta_conj` and
  `riemannZeta_one_sub` (`conjZero`, `reflZero`, `sigmaZero`).
* The coefficient is the limit of the partial sums; the statement asks positivity of any limit,
  and does not assert that the limit exists.

**What is compiled here**: the statement and its premises; Step 1 (the angle, `step1_sinsq`),
Step 2 (the modulus, `normSq_one_sub_inv`, `step2_log_bound`), Step 3 (the pairs,
`step3_pair`, and their sum over a window, `step3_sum`), the elementary bounds of Steps 4 and 5
(`cosh_sub_one_le`, `one_sub_cos_ge`) and the per-zero bounds (`step4_term`, `step5_term`).
The constants are the kernel's own and are no sharper than the written proof needs.
`TheoremAStatement` itself is NOT proved in this file: the sums over the ordinates (Step 6, by
partial summation with the count) are not compiled.  No `sorry`, no axiom.
-/

namespace SIDELvConservation
namespace TheoremA

open Complex Filter Topology
open SIDELvConservation.PartialPositivity

/-! ## I. The zero set's symmetries, derived from Mathlib -/

lemma ne_neg_nat_of_re_pos {s : ℂ} (h : 0 < s.re) (n : ℕ) : s ≠ -(n : ℂ) := by
  intro hs
  have h1 : (-(n : ℂ)).re = -(n : ℝ) := by simp
  rw [hs, h1] at h
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma val_ne_zero (z : NontrivialZero) : z.1 ≠ 0 := by
  intro h
  have h2 := z.2.2.1
  rw [h, Complex.zero_re] at h2
  exact lt_irrefl _ h2

lemma val_ne_one (z : NontrivialZero) : z.1 ≠ 1 := by
  intro h
  have h2 := z.2.2.2
  rw [h, Complex.one_re] at h2
  exact lt_irrefl _ h2

/-- The conjugate of a nontrivial zero is one (`riemannZeta_conj`). -/
noncomputable def conjZero (z : NontrivialZero) : NontrivialZero :=
  (⟨(starRingEnd ℂ) z.1, by
    refine ⟨?_, ?_, ?_⟩
    · rw [riemannZeta_conj, z.2.1, map_zero]
    · rw [Complex.conj_re]; exact z.2.2.1
    · rw [Complex.conj_re]; exact z.2.2.2⟩ :
      {w : ℂ // riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1})

/-- `1 − ρ` is a nontrivial zero with `ρ` (`riemannZeta_one_sub`). -/
noncomputable def reflZero (z : NontrivialZero) : NontrivialZero :=
  (⟨1 - z.1, by
    refine ⟨?_, ?_, ?_⟩
    · rw [riemannZeta_one_sub (fun n => ne_neg_nat_of_re_pos z.2.2.1 n) (val_ne_one z), z.2.1,
        mul_zero]
    · rw [Complex.sub_re, Complex.one_re]; linarith [z.2.2.2]
    · rw [Complex.sub_re, Complex.one_re]; linarith [z.2.2.1]⟩ :
      {w : ℂ // riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1})

/-- `ρ* = 1 − ρ̄`, the partner of Step 3: the same ordinate, the real part reflected in `1/2`. -/
noncomputable def sigmaZero (z : NontrivialZero) : NontrivialZero := reflZero (conjZero z)

lemma sigmaZero_val (z : NontrivialZero) : (sigmaZero z).1 = 1 - (starRingEnd ℂ) z.1 := rfl

lemma sigmaZero_im (z : NontrivialZero) : (sigmaZero z).1.im = z.1.im := by
  rw [sigmaZero_val, Complex.sub_im, Complex.one_im, Complex.conj_im]
  ring

lemma sigmaZero_sigmaZero (z : NontrivialZero) : sigmaZero (sigmaZero z) = z := by
  apply Subtype.ext
  show 1 - (starRingEnd ℂ) (sigmaZero z).1 = z.1
  rw [sigmaZero_val, map_sub, map_one, Complex.conj_conj]
  ring

/-! ## II. The premises and the statement -/

/-- The zeros with `0 < Im ρ ≤ t`. -/
noncomputable def upperZeros (t : ℝ) : Finset NontrivialZero :=
  (lowFinset t).filter (fun z => 0 < z.1.im)

/-- `N(t)`, the zeros with `0 < Im ρ ≤ t`, each with its weight. -/
noncomputable def zeroCount (mult : NontrivialZero → ℕ) (t : ℝ) : ℝ :=
  ∑ z ∈ upperZeros t, (mult z : ℝ)

/-- `P(t) = (t/2π) log(t/2πe) + 7/8`. -/
noncomputable def countMain (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8

/-- **`ZeroCountBound mult` — the named premise of the count** (Appendix A, (I2)):
`|N(t) − P(t)| ≤ 2 log t` for every `t ≥ 14`.  Never claimed proved. -/
def ZeroCountBound (mult : NontrivialZero → ℕ) : Prop :=
  ∀ t : ℝ, 14 ≤ t → |zeroCount mult t - countMain t| ≤ 2 * Real.log t

/-- **`NoZeroBelow14` — a named premise** (Appendix A, (I1)): no nontrivial zero has
`|Im ρ| < 14`.  No statement of the three kernels gives it.  Never claimed proved. -/
def NoZeroBelow14 : Prop := ∀ z : NontrivialZero, 14 ≤ |z.1.im|

/-- **`WeightSymmetric mult` — a named premise**: the weight is the same at `ρ` and `1 − ρ̄`. -/
def WeightSymmetric (mult : NontrivialZero → ℕ) : Prop :=
  ∀ z : NontrivialZero, mult (sigmaZero z) = mult z

lemma weightSymmetric_one : WeightSymmetric (fun _ => 1) := fun _ => rfl

/-- The zeros with `|Im ρ| < X`. -/
noncomputable def windowZeros (X : ℝ) : Finset NontrivialZero :=
  (lowFinset X).filter (fun z => |z.1.im| < X)

lemma mem_windowZeros {X : ℝ} (z : NontrivialZero) : z ∈ windowZeros X ↔ |z.1.im| < X := by
  unfold windowZeros
  rw [Finset.mem_filter, mem_lowFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

lemma sigmaZero_mem_windowZeros {X : ℝ} (z : NontrivialZero) (hz : z ∈ windowZeros X) :
    sigmaZero z ∈ windowZeros X := by
  rw [mem_windowZeros, sigmaZero_im]
  exact (mem_windowZeros z).1 hz

/-- The symmetric partial sum `Σ_{|Im ρ| < X} mult ρ · Re[1 − (1 − 1/ρ)^n]`. -/
noncomputable def liPartial (mult : NontrivialZero → ℕ) (n : ℕ) (X : ℝ) : ℝ :=
  ∑ z ∈ windowZeros X, (mult z : ℝ) * blTerm z n

/-- **THEOREM A, AS A STATEMENT** (The Residue of the Riemann Hypothesis, Appendix A).  Stated,
not proved in this file. -/
def TheoremAStatement : Prop :=
  ∀ (T : ℝ) (mult : NontrivialZero → ℕ), 14 ≤ T → VerifiedZerosTo T → NoZeroBelow14 →
    WeightSymmetric mult → ZeroCountBound mult →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ T ^ 2 →
      ∀ L : ℝ, Tendsto (liPartial mult n) atTop (𝓝 L) → 0 < L

/-! ## III. The steps of Appendix A, each per zero -/

/-- `w = 1 − 1/ρ`. -/
noncomputable def wOf (z : NontrivialZero) : ℂ := 1 - 1 / z.1

lemma wOf_ne_zero (z : NontrivialZero) : wOf z ≠ 0 := by
  have hz := val_ne_zero z
  unfold wOf
  rw [show (1 : ℂ) - 1 / z.1 = (z.1 - 1) / z.1 by field_simp]
  exact div_ne_zero (sub_ne_zero.mpr (val_ne_one z)) hz

/-- **Step 2, the modulus**: `|1 − 1/ρ|² = 1 − (2β − 1)/|ρ|²`. -/
lemma normSq_one_sub_inv (z : ℂ) (hz : z ≠ 0) :
    Complex.normSq (1 - 1 / z) = 1 - (2 * z.re - 1) / Complex.normSq z := by
  have h0 : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hsub : Complex.normSq (z - 1) = Complex.normSq z - (2 * z.re - 1) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [show (1 : ℂ) - 1 / z = (z - 1) / z by field_simp, map_div₀, hsub, sub_div, div_self h0]

lemma wOf_re (z : NontrivialZero) :
    (wOf z).re = (z.1.re ^ 2 + z.1.im ^ 2 - z.1.re) / (z.1.re ^ 2 + z.1.im ^ 2) := by
  have hN : Complex.normSq z.1 = z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have hNpos : 0 < z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [← hN]; exact Complex.normSq_pos.mpr (val_ne_zero z)
  unfold wOf
  rw [Complex.sub_re, Complex.one_re, one_div, Complex.inv_re, hN, sub_div, div_self hNpos.ne']

lemma wOf_im (z : NontrivialZero) :
    (wOf z).im = z.1.im / (z.1.re ^ 2 + z.1.im ^ 2) := by
  have hN : Complex.normSq z.1 = z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  unfold wOf
  rw [Complex.sub_im, Complex.one_im, one_div, Complex.inv_im, hN]
  ring

/-- The polar form of a power: `Re(w^n) = |w|^n cos(n arg w)`. -/
lemma re_pow_polar (w : ℂ) (n : ℕ) :
    (w ^ n).re = ‖w‖ ^ n * Real.cos (n * Complex.arg w) := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  have e : (n : ℂ) * ((Complex.arg w : ℂ) * Complex.I)
      = (((n : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  conv_lhs => rw [← h]
  rw [mul_pow, ← Complex.exp_nat_mul, e, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- The real inequality of Step 3: with `a = r^n > 0` and `c ≤ 1`,
`(1 − a c) + (1 − a⁻¹ c) ≥ 2(1 − c) − (a + a⁻¹ − 2)`. -/
lemma pair_lower (a c : ℝ) (ha : 0 < a) (hc : c ≤ 1) :
    2 * (1 - c) - (a + a⁻¹ - 2) ≤ 1 - a * c + (1 - a⁻¹ * c) := by
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have h : 0 ≤ a + a⁻¹ - 2 := by nlinarith [sq_nonneg (a - 1), inv_pos.mpr ha]
  nlinarith [mul_nonneg h (sub_nonneg.mpr hc)]

/-- `1 − 1/(1 − c) = (1 − 1/c)⁻¹`: the partner's `w` is `1/w̄`. -/
lemma one_sub_inv_reflect (c : ℂ) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    1 - 1 / (1 - c) = (1 - 1 / c)⁻¹ := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have h2 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have e1 : (1 : ℂ) - 1 / c = (c - 1) / c := by field_simp
  have e2 : (1 : ℂ) - 1 / (1 - c) = -c / (1 - c) := by
    first
      | (field_simp; ring)
      | field_simp
  rw [e1, inv_div, e2, div_eq_div_iff h1 h2]
  ring

/-- **Step 3, the partner's term**: `Re[1 − (1/w̄)^n] = 1 − Re(w^n)/|w|^{2n}`. -/
lemma blTerm_sigma (z : NontrivialZero) (n : ℕ) :
    blTerm (sigmaZero z) n = 1 - ((wOf z) ^ n).re / Complex.normSq (wOf z) ^ n := by
  have hc : (starRingEnd ℂ) z.1 ≠ 0 := by
    intro h
    apply val_ne_zero z
    have := congrArg (starRingEnd ℂ) h
    rwa [Complex.conj_conj, map_zero] at this
  have hc1 : (starRingEnd ℂ) z.1 ≠ 1 := by
    intro h
    apply val_ne_one z
    have := congrArg (starRingEnd ℂ) h
    rwa [Complex.conj_conj, map_one] at this
  show (1 - (1 - 1 / (1 - (starRingEnd ℂ) z.1)) ^ n).re = _
  rw [one_sub_inv_reflect _ hc hc1]
  have hw : (1 : ℂ) - 1 / (starRingEnd ℂ) z.1 = (starRingEnd ℂ) (wOf z) := by
    unfold wOf
    rw [map_sub, map_one, map_div₀, map_one]
  rw [hw, inv_pow, ← map_pow (starRingEnd ℂ), Complex.sub_re, Complex.one_re, Complex.inv_re,
    Complex.conj_re, Complex.normSq_conj, map_pow]

/-- **Step 3, a pair**: `Re[1 − w^n] + Re[1 − w*^n] ≥ 2(1 − cos nθ) − 2(cosh(n log r) − 1)`,
with `w = r e^{iθ}`, for every nontrivial zero and its partner `1 − ρ̄` (on the line, the two
coincide and `log r = 0`). -/
lemma step3_pair (z : NontrivialZero) (n : ℕ) :
    2 * (1 - Real.cos (n * Complex.arg (wOf z))) - 2 * (Real.cosh (n * Real.log ‖wOf z‖) - 1)
      ≤ blTerm z n + blTerm (sigmaZero z) n := by
  have hw0 := wOf_ne_zero z
  have hr : 0 < ‖wOf z‖ := norm_pos_iff.mpr hw0
  have ha : 0 < ‖wOf z‖ ^ n := pow_pos hr n
  have h1 : blTerm z n = 1 - ‖wOf z‖ ^ n * Real.cos (n * Complex.arg (wOf z)) := by
    show (1 - (1 - 1 / z.1) ^ n).re = _
    rw [Complex.sub_re, Complex.one_re, show (1 : ℂ) - 1 / z.1 = wOf z from rfl, re_pow_polar]
  have h2 : blTerm (sigmaZero z) n
      = 1 - (‖wOf z‖ ^ n)⁻¹ * Real.cos (n * Complex.arg (wOf z)) := by
    rw [blTerm_sigma, re_pow_polar, Complex.normSq_eq_norm_sq]
    have hp : (‖wOf z‖ ^ 2) ^ n = (‖wOf z‖ ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hp, pow_two, mul_div_mul_left _ _ ha.ne', div_eq_inv_mul]
  have hexp : Real.exp (n * Real.log ‖wOf z‖) = ‖wOf z‖ ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  have hcosh : 2 * (Real.cosh (n * Real.log ‖wOf z‖) - 1)
      = ‖wOf z‖ ^ n + (‖wOf z‖ ^ n)⁻¹ - 2 := by
    rw [Real.cosh_eq, Real.exp_neg, hexp]
    ring
  rw [h1, h2, hcosh]
  first
    | exact pair_lower _ _ ha (Real.cos_le_one _)
    | nlinarith [pair_lower (‖wOf z‖ ^ n) (Real.cos (n * Complex.arg (wOf z))) ha
        (Real.cos_le_one _)]

/-- **Step 3, summed** over any finite set of zeros closed under `ρ ↦ 1 − ρ̄`, with symmetric
weights: the sum of the terms is at least `Σ mult (1 − cos nθ) − Σ mult (cosh(n log r) − 1)`. -/
lemma step3_sum (mult : NontrivialZero → ℕ) (hm : WeightSymmetric mult) (n : ℕ)
    (S : Finset NontrivialZero) (hS : ∀ z ∈ S, sigmaZero z ∈ S) :
    ∑ z ∈ S, (mult z : ℝ) * (1 - Real.cos (n * Complex.arg (wOf z)))
      - ∑ z ∈ S, (mult z : ℝ) * (Real.cosh (n * Real.log ‖wOf z‖) - 1)
      ≤ ∑ z ∈ S, (mult z : ℝ) * blTerm z n := by
  have hswap : ∑ z ∈ S, (mult z : ℝ) * blTerm (sigmaZero z) n
      = ∑ z ∈ S, (mult z : ℝ) * blTerm z n :=
    Finset.sum_nbij' sigmaZero sigmaZero hS hS (fun a _ => sigmaZero_sigmaZero a)
      (fun a _ => sigmaZero_sigmaZero a) (fun a _ => by simp only [hm a])
  have hpair : ∀ z ∈ S, (mult z : ℝ) * (2 * (1 - Real.cos (n * Complex.arg (wOf z)))
        - 2 * (Real.cosh (n * Real.log ‖wOf z‖) - 1))
      ≤ (mult z : ℝ) * (blTerm z n + blTerm (sigmaZero z) n) := by
    intro z _
    exact mul_le_mul_of_nonneg_left (step3_pair z n) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum hpair
  have hL : ∑ z ∈ S, (mult z : ℝ) * (2 * (1 - Real.cos (n * Complex.arg (wOf z)))
        - 2 * (Real.cosh (n * Real.log ‖wOf z‖) - 1))
      = 2 * (∑ z ∈ S, (mult z : ℝ) * (1 - Real.cos (n * Complex.arg (wOf z)))
        - ∑ z ∈ S, (mult z : ℝ) * (Real.cosh (n * Real.log ‖wOf z‖) - 1)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hR : ∑ z ∈ S, (mult z : ℝ) * (blTerm z n + blTerm (sigmaZero z) n)
      = 2 * ∑ z ∈ S, (mult z : ℝ) * blTerm z n := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hswap, two_mul]
  rw [hL, hR] at hsum
  linarith

/-- **Step 5's elementary bound**, from Mathlib's `Real.cos_bound`: for `|y| ≤ 1`,
`1 − cos y ≥ (43/96) y²`. -/
lemma one_sub_cos_ge {y : ℝ} (hy : |y| ≤ 1) : 43 / 96 * y ^ 2 ≤ 1 - Real.cos y := by
  have h := Real.cos_bound hy
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
  have h2 : |y| ^ 2 ≤ 1 := by nlinarith
  have h4 : |y| ^ 4 ≤ y ^ 2 := by
    have e : |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
    rw [e, ← hsq]
    nlinarith [sq_nonneg (|y|)]
  have h' := (abs_le.mp h).2
  nlinarith [h', h4]

/-- **Step 4's elementary bound**, from Mathlib's `Real.cosh_le_exp_half_sq`: for `|v| ≤ 1`,
`cosh v − 1 ≤ v²`. -/
lemma cosh_sub_one_le {v : ℝ} (hv : |v| ≤ 1) : Real.cosh v - 1 ≤ v ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq v
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
  have h2 : 1 - v ^ 2 / 2 ≤ Real.exp (-(v ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(v ^ 2 / 2))]
  have h3 : Real.exp (v ^ 2 / 2) * (1 - v ^ 2 / 2) ≤ 1 := by
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (v ^ 2 / 2)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
  have h5 : 1 ≤ (1 + v ^ 2) * (1 - v ^ 2 / 2) := by nlinarith [sq_nonneg v, hv2]
  have h6 : Real.exp (v ^ 2 / 2) ≤ 1 + v ^ 2 :=
    le_of_mul_le_mul_right (le_trans h3 h5) (by linarith)
  linarith

/-- `|log(1 − x)| ≤ (196/195)|x|` for `|x| ≤ 1/196`. -/
lemma abs_log_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 196) :
    |Real.log (1 - x)| ≤ 196 / 195 * |x| := by
  have hx1 : x ≤ 1 / 196 := (abs_le.mp hx).2
  have hy : 0 < 1 - x := by linarith
  have hy2 : 195 / 196 ≤ 1 - x := by linarith
  have hinv0 : 0 < (1 - x)⁻¹ := inv_pos.mpr hy
  have hinv1 : (1 - x)⁻¹ * (1 - x) = 1 := inv_mul_cancel₀ hy.ne'
  have hinv : (1 - x)⁻¹ ≤ 196 / 195 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 hinv0.le]
  have hup : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos hy]
  have hlo : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos hy
  have he : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination (-1 : ℝ) * hinv1
  have hxa : x ≤ |x| := le_abs_self x
  have hxb : -|x| ≤ x := neg_abs_le x
  have habs0 : 0 ≤ |x| := abs_nonneg x
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hxa hinv0.le, mul_le_mul_of_nonneg_left hinv habs0]
  · nlinarith

/-- **Step 2, the bound**: for a zero with `|γ| ≥ 14`, `|log |1 − 1/ρ|| ≤ (98/195)/γ²`. -/
lemma step2_log_bound (z : NontrivialZero) (hγ : 14 ≤ |z.1.im|) :
    |Real.log ‖wOf z‖| ≤ 98 / 195 / z.1.im ^ 2 := by
  have hz := val_ne_zero z
  have hβ0 : 0 < z.1.re := z.2.2.1
  have hβ1 : z.1.re < 1 := z.2.2.2
  have hγ2 : 196 ≤ z.1.im ^ 2 := by nlinarith [sq_abs z.1.im, abs_nonneg z.1.im]
  have hN : Complex.normSq z.1 = z.1.re ^ 2 + z.1.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have hNpos : 0 < z.1.re ^ 2 + z.1.im ^ 2 := by positivity
  have hx : |(2 * z.1.re - 1) / (z.1.re ^ 2 + z.1.im ^ 2)| ≤ 1 / z.1.im ^ 2 := by
    rw [abs_div, abs_of_pos hNpos]
    have h1 : |2 * z.1.re - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc |2 * z.1.re - 1| / (z.1.re ^ 2 + z.1.im ^ 2)
        ≤ 1 / (z.1.re ^ 2 + z.1.im ^ 2) := div_le_div_of_nonneg_right h1 hNpos.le
      _ ≤ 1 / z.1.im ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith [sq_nonneg z.1.re])
  have hx2 : |(2 * z.1.re - 1) / (z.1.re ^ 2 + z.1.im ^ 2)| ≤ 1 / 196 := by
    calc _ ≤ 1 / z.1.im ^ 2 := hx
      _ ≤ 1 / 196 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hγ2
  have hlog := abs_log_one_sub_le hx2
  have hsq : ‖wOf z‖ ^ 2 = 1 - (2 * z.1.re - 1) / (z.1.re ^ 2 + z.1.im ^ 2) := by
    rw [Complex.sq_norm]
    unfold wOf
    rw [normSq_one_sub_inv _ hz, hN]
  have hl2 : Real.log (‖wOf z‖ ^ 2) = 2 * Real.log ‖wOf z‖ := by
    first
      | (rw [Real.log_pow]; norm_num)
      | simp [Real.log_pow]
  rw [hsq] at hl2
  rw [hl2, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hlog
  have hm : 196 / 195 * |(2 * z.1.re - 1) / (z.1.re ^ 2 + z.1.im ^ 2)|
      ≤ 196 / 195 * (1 / z.1.im ^ 2) := mul_le_mul_of_nonneg_left hx (by norm_num)
  have e : 98 / 195 / z.1.im ^ 2 = 196 / 195 * (1 / z.1.im ^ 2) / 2 := by ring
  rw [e]
  linarith

/-- **Step 4, per zero**: for `|γ| ≥ 14` and `n ≤ γ²`,
`cosh(n log |1 − 1/ρ|) − 1 ≤ n² ((98/195)/γ²)²`. -/
lemma step4_term (z : NontrivialZero) (n : ℕ) (hγ : 14 ≤ |z.1.im|)
    (hn : (n : ℝ) ≤ z.1.im ^ 2) :
    Real.cosh (n * Real.log ‖wOf z‖) - 1 ≤ (n : ℝ) ^ 2 * (98 / 195 / z.1.im ^ 2) ^ 2 := by
  have hl := step2_log_bound z hγ
  have hγ2 : 196 ≤ z.1.im ^ 2 := by nlinarith [sq_abs z.1.im, abs_nonneg z.1.im]
  have hb0 : 0 ≤ 98 / 195 / z.1.im ^ 2 := by positivity
  have hv : |(n : ℝ) * Real.log ‖wOf z‖| ≤ 1 := by
    rw [abs_mul, Nat.abs_cast]
    have h1 : (n : ℝ) * |Real.log ‖wOf z‖| ≤ z.1.im ^ 2 * (98 / 195 / z.1.im ^ 2) :=
      mul_le_mul hn hl (abs_nonneg _) (by positivity)
    have h2 : z.1.im ^ 2 * (98 / 195 / z.1.im ^ 2) = 98 / 195 := by
      have hne : z.1.im ^ 2 ≠ 0 := (by linarith : (0 : ℝ) < z.1.im ^ 2).ne'
      have hne1 : z.1.im ≠ 0 := fun h => hne (by rw [h]; norm_num)
      first
        | (rw [mul_div_left_comm, div_self hne, mul_one])
        | (field_simp; ring)
        | field_simp
    linarith
  have hc := cosh_sub_one_le hv
  have hl2 : Real.log ‖wOf z‖ ^ 2 ≤ (98 / 195 / z.1.im ^ 2) ^ 2 := by
    calc Real.log ‖wOf z‖ ^ 2 = |Real.log ‖wOf z‖| ^ 2 := (sq_abs _).symm
      _ ≤ (98 / 195 / z.1.im ^ 2) ^ 2 := by nlinarith [abs_nonneg (Real.log ‖wOf z‖)]
  have e : ((n : ℝ) * Real.log ‖wOf z‖) ^ 2 = (n : ℝ) ^ 2 * Real.log ‖wOf z‖ ^ 2 := by ring
  rw [e] at hc
  nlinarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg (n : ℝ))]

/-- **Step 1, in the reals**: with `N = β² + γ²`, `A = (N − β)/N` and `B = γ/N` (the parts of
`1 − 1/ρ`), the squared sine of the angle, `B²/(A² + B²)`, satisfies `1 ≤ s (γ² + 1)` and
`s γ² ≤ 2`. -/
lemma step1_sinsq (β γ : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 196 ≤ γ ^ 2) :
    1 ≤ (γ / (β ^ 2 + γ ^ 2)) ^ 2 /
        (((β ^ 2 + γ ^ 2 - β) / (β ^ 2 + γ ^ 2)) ^ 2 + (γ / (β ^ 2 + γ ^ 2)) ^ 2)
        * (γ ^ 2 + 1) ∧
    (γ / (β ^ 2 + γ ^ 2)) ^ 2 /
        (((β ^ 2 + γ ^ 2 - β) / (β ^ 2 + γ ^ 2)) ^ 2 + (γ / (β ^ 2 + γ ^ 2)) ^ 2)
        * γ ^ 2 ≤ 2 := by
  have hN : 0 < β ^ 2 + γ ^ 2 := by positivity
  have hN0 : β ^ 2 + γ ^ 2 ≠ 0 := hN.ne'
  have hM : γ ^ 2 - 1 / 4 ≤ β ^ 2 + γ ^ 2 - β := by nlinarith [sq_nonneg (β - 1 / 2)]
  have hM' : β ^ 2 + γ ^ 2 - β ≤ γ ^ 2 := by nlinarith
  have hMpos : 0 < β ^ 2 + γ ^ 2 - β := by linarith
  have hD : 0 < (β ^ 2 + γ ^ 2 - β) ^ 2 + γ ^ 2 := by positivity
  have hD0 : (β ^ 2 + γ ^ 2 - β) ^ 2 + γ ^ 2 ≠ 0 := hD.ne'
  have e : (γ / (β ^ 2 + γ ^ 2)) ^ 2 /
        (((β ^ 2 + γ ^ 2 - β) / (β ^ 2 + γ ^ 2)) ^ 2 + (γ / (β ^ 2 + γ ^ 2)) ^ 2)
      = γ ^ 2 / ((β ^ 2 + γ ^ 2 - β) ^ 2 + γ ^ 2) := by
    first
      | (field_simp; ring)
      | field_simp
  rw [e]
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hD, one_mul]
    nlinarith [mul_le_mul hM' hM' hMpos.le (by positivity : (0 : ℝ) ≤ γ ^ 2)]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [mul_le_mul hM hM (by linarith) hMpos.le, mul_nonneg (sub_nonneg.mpr hγ) (sq_nonneg γ)]

/-- **Step 5, per zero**: for `|γ| ≥ 14` and `3n ≤ |γ|`,
`1 − cos(n θ) ≥ (43/96) n²/(γ² + 1)`, with `θ = arg(1 − 1/ρ)`. -/
lemma step5_term (z : NontrivialZero) (n : ℕ) (hγ : 14 ≤ |z.1.im|)
    (hn : 3 * (n : ℝ) ≤ |z.1.im|) :
    43 / 96 * (n : ℝ) ^ 2 / (z.1.im ^ 2 + 1) ≤ 1 - Real.cos (n * Complex.arg (wOf z)) := by
  have hβ0 : 0 < z.1.re := z.2.2.1
  have hβ1 : z.1.re < 1 := z.2.2.2
  have hγ2 : 196 ≤ z.1.im ^ 2 := by nlinarith [sq_abs z.1.im, abs_nonneg z.1.im]
  obtain ⟨hlo, hhi⟩ := step1_sinsq z.1.re z.1.im hβ0 hβ1 hγ2
  have hre0 : 0 ≤ (wOf z).re := by
    rw [wOf_re]
    apply div_nonneg <;> nlinarith
  have hθπ : |Complex.arg (wOf z)| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre0
  have hsin2 : Real.sin (Complex.arg (wOf z)) ^ 2
      = (wOf z).im ^ 2 / ((wOf z).re ^ 2 + (wOf z).im ^ 2) := by
    rw [Complex.sin_arg, div_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [wOf_re, wOf_im] at hsin2
  rw [← hsin2] at hlo hhi
  generalize Complex.arg (wOf z) = θ at hθπ hlo hhi ⊢
  have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hs1 : Real.sin θ ^ 2 ≤ θ ^ 2 := by
    have h := Real.abs_sin_le_abs (x := θ)
    nlinarith [abs_nonneg (Real.sin θ), sq_abs (Real.sin θ), sq_abs θ,
      mul_le_mul h h (abs_nonneg _) (abs_nonneg _)]
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hpi0 : Real.pi ≠ 0 := hpi.ne'
  have hs2 : θ ^ 2 ≤ 4 * Real.sin θ ^ 2 := by
    rcases le_total 0 θ with h | h
    · have h1 : θ ≤ Real.pi / 2 := le_trans (le_abs_self θ) hθπ
      have h3 := Real.mul_le_sin h h1
      have h4 : Real.pi / 2 * (2 / Real.pi * θ) = θ := by
        first
          | (field_simp; ring)
          | field_simp
      have h5 : θ ≤ Real.pi / 2 * Real.sin θ := by
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      have hs : 0 ≤ Real.sin θ := le_trans (mul_nonneg (by positivity) h) h3
      have h6 : Real.pi / 2 * Real.sin θ ≤ 2 * Real.sin θ := by nlinarith
      nlinarith [mul_le_mul (le_trans h5 h6) (le_trans h5 h6) h (le_trans h (le_trans h5 h6))]
    · have h7 : 0 ≤ -θ := neg_nonneg.mpr h
      have h1 : -θ ≤ Real.pi / 2 := le_trans (neg_le_abs θ) hθπ
      have h3 := Real.mul_le_sin h7 h1
      rw [Real.sin_neg] at h3
      have h4 : Real.pi / 2 * (2 / Real.pi * -θ) = -θ := by
        first
          | (field_simp; ring)
          | field_simp
      have h5 : -θ ≤ Real.pi / 2 * -Real.sin θ := by
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
      have hs : 0 ≤ -Real.sin θ := le_trans (mul_nonneg (by positivity) h7) h3
      have h6 : Real.pi / 2 * -Real.sin θ ≤ 2 * -Real.sin θ := by nlinarith
      nlinarith [mul_le_mul (le_trans h5 h6) (le_trans h5 h6) h7 (le_trans h7 (le_trans h5 h6))]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : 9 * (n : ℝ) ^ 2 ≤ z.1.im ^ 2 := by
    nlinarith [sq_abs z.1.im, abs_nonneg z.1.im]
  have hnθ : ((n : ℝ) * θ) ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg (n : ℝ)),
      mul_le_mul_of_nonneg_right hn2 hs0]
  have hab : |(n : ℝ) * θ| ≤ 1 := abs_le_of_sq_le_sq (by rw [one_pow]; exact hnθ) zero_le_one
  have hcos := one_sub_cos_ge hab
  rw [div_le_iff₀ (by positivity)]
  have ha : 43 / 96 * ((n : ℝ) * θ) ^ 2 * (z.1.im ^ 2 + 1)
      ≤ (1 - Real.cos ((n : ℝ) * θ)) * (z.1.im ^ 2 + 1) :=
    mul_le_mul_of_nonneg_right hcos (by positivity)
  have hb : (n : ℝ) ^ 2 * Real.sin θ ^ 2 * (z.1.im ^ 2 + 1)
      ≤ (n : ℝ) ^ 2 * θ ^ 2 * (z.1.im ^ 2 + 1) := by
    have := mul_le_mul_of_nonneg_left hs1 (sq_nonneg (n : ℝ))
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hc : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (Real.sin θ ^ 2 * (z.1.im ^ 2 + 1)) :=
    le_mul_of_one_le_right (sq_nonneg _) hlo
  nlinarith [ha, hb, hc]

end TheoremA
end SIDELvConservation
