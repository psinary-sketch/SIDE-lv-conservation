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
under `ρ ↦ ρ̄` (`WeightConjSymmetric`), and the count of zeros (`ZeroCountBound`:
`|N(t) − P(t)| ≤ 2 log t` for `t ≥ 14`, `P(t) = (t/2π) log(t/2πe) + 7/8`), every limit of the
symmetric partial sums `Σ_{|Im ρ| < X} mult ρ · Re[1 − (1 − 1/ρ)^n]` is positive, for
`1 ≤ n ≤ T²`.

* The zeros are `NontrivialZero` (PartialPositivity.lean), each counted once; multiplicity enters
  as the weight `mult`, the same weight in the sums and in the count.  For `mult = 1` both
  symmetry premises hold (`weightSymmetric_one`, `weightConjSymmetric_one`); for the analytic
  order they are its symmetries under `ρ ↦ 1 − ρ̄` and `ρ ↦ ρ̄`, carried as premises.  The count
  reads the upper half-plane; `WeightConjSymmetric` carries it to the lower.
* The symmetries of the zero set are derived from Mathlib: `riemannZeta_conj` and
  `riemannZeta_one_sub` (`conjZero`, `reflZero`, `sigmaZero`).
* The coefficient is the limit of the partial sums; the statement asks positivity of any limit,
  and does not assert that the limit exists.

**The proof** follows Appendix A step by step, with the kernel's own constants, no sharper than
the argument needs: Step 1 (the angle, `step1_sinsq`); Step 2 (the modulus,
`normSq_one_sub_inv`, `step2_log_bound`); Step 3 (the pairs, `step3_pair`, summed over a window,
`step3_sum`); Step 4 per zero (`cosh_sub_one_le`, `step4_term`); Step 5 per zero
(`one_sub_cos_ge`, `step5_term`, and on the window `|γ| ≥ n + 1` by the tangent,
`step5_window`); Step 6 by the count over blocks of ordinates in place of partial summation:
the window `T² + 1 < |γ| ≤ 2(T² + 1)` bounds the cosine side below (`cos_side_ge`,
`count_window_ge`: `(1/26) log T/T²`), and dyadic blocks `2^k T < |γ| ≤ 2^{k+1} T` bound the
hyperbolic side above (`cosh_side_le`, `block_sum_le`, `blocks_le`: `(9/10) log T/T³`), so the
partial sums stay above `n² log T/T³ · (T/26 − 0.4547) > 0` once `X > 2T² + 3` (`theoremA`).
No `sorry`, no axiom.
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

/-- **`WeightConjSymmetric mult` — a named premise**: the weight is the same at `ρ` and `ρ̄`.
The count `ZeroCountBound` reads the upper half-plane alone; this carries it to the lower. -/
def WeightConjSymmetric (mult : NontrivialZero → ℕ) : Prop :=
  ∀ z : NontrivialZero, mult (conjZero z) = mult z

lemma weightConjSymmetric_one : WeightConjSymmetric (fun _ => 1) := fun _ => rfl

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

/-- **THEOREM A, AS A STATEMENT** (The Residue of the Riemann Hypothesis, Appendix A).  Proved
below as `theoremA`. -/
def TheoremAStatement : Prop :=
  ∀ (T : ℝ) (mult : NontrivialZero → ℕ), 14 ≤ T → VerifiedZerosTo T → NoZeroBelow14 →
    WeightSymmetric mult → WeightConjSymmetric mult → ZeroCountBound mult →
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

/-! ## IV. Step 5 on the window `|γ| ≥ n + 1`, by the tangent -/

/-- **Step 5, on the window of Step 6**: for `|γ| ≥ 14` and `n + 1 ≤ |γ|`,
`1 − cos(n θ) ≥ (43/96) n²/(γ² + 1)`; here `|θ| ≤ |tan θ| = |γ|/(|ρ|² − β)` gives `|n θ| ≤ 1`. -/
lemma step5_window (z : NontrivialZero) (n : ℕ) (hγ : 14 ≤ |z.1.im|)
    (hn : (n : ℝ) + 1 ≤ |z.1.im|) :
    43 / 96 * (n : ℝ) ^ 2 / (z.1.im ^ 2 + 1) ≤ 1 - Real.cos (n * Complex.arg (wOf z)) := by
  have hβ0 : 0 < z.1.re := z.2.2.1
  have hβ1 : z.1.re < 1 := z.2.2.2
  have hγ2 : 196 ≤ z.1.im ^ 2 := by nlinarith [sq_abs z.1.im, abs_nonneg z.1.im]
  obtain ⟨hlo, -⟩ := step1_sinsq z.1.re z.1.im hβ0 hβ1 hγ2
  have hNpos : 0 < z.1.re ^ 2 + z.1.im ^ 2 := by positivity
  have hN0 : z.1.re ^ 2 + z.1.im ^ 2 ≠ 0 := hNpos.ne'
  have hM : z.1.im ^ 2 - 1 / 4 ≤ z.1.re ^ 2 + z.1.im ^ 2 - z.1.re := by
    nlinarith [sq_nonneg (z.1.re - 1 / 2)]
  have hMpos : 0 < z.1.re ^ 2 + z.1.im ^ 2 - z.1.re := by linarith
  have hre : 0 < (wOf z).re := by rw [wOf_re]; exact div_pos hMpos hNpos
  have hθπ : |Complex.arg (wOf z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan (Complex.arg (wOf z))
      = z.1.im / (z.1.re ^ 2 + z.1.im ^ 2 - z.1.re) := by
    rw [Complex.tan_arg, wOf_re, wOf_im, div_div_div_cancel_right₀ hN0]
  have hsin2 : Real.sin (Complex.arg (wOf z)) ^ 2
      = (wOf z).im ^ 2 / ((wOf z).re ^ 2 + (wOf z).im ^ 2) := by
    rw [Complex.sin_arg, div_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [wOf_re, wOf_im] at hsin2
  rw [← hsin2] at hlo
  generalize Complex.arg (wOf z) = θ at hθπ htan hlo ⊢
  have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hs1 : Real.sin θ ^ 2 ≤ θ ^ 2 := by
    have h := Real.abs_sin_le_abs (x := θ)
    nlinarith [abs_nonneg (Real.sin θ), sq_abs (Real.sin θ), sq_abs θ,
      mul_le_mul h h (abs_nonneg _) (abs_nonneg _)]
  have hθt : θ ^ 2 ≤ Real.tan θ ^ 2 := by
    have hlt := abs_lt.mp hθπ
    rcases le_total 0 θ with h | h
    · have h1 := Real.le_tan h hlt.2
      nlinarith
    · have h1 := Real.le_tan (neg_nonneg.mpr h) (by linarith [hlt.1])
      rw [Real.tan_neg] at h1
      nlinarith
  have hD : (n : ℝ) * |z.1.im| ≤ z.1.re ^ 2 + z.1.im ^ 2 - z.1.re := by
    have ha := abs_nonneg z.1.im
    have hsq : |z.1.im| ^ 2 = z.1.im ^ 2 := sq_abs _
    nlinarith [mul_le_mul_of_nonneg_left hn ha]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnθ : ((n : ℝ) * θ) ^ 2 ≤ 1 := by
    have h1 : (n : ℝ) ^ 2 * Real.tan θ ^ 2 ≤ 1 := by
      rw [htan, div_pow, mul_div_assoc', div_le_one (pow_pos hMpos 2)]
      have h2 := mul_le_mul hD hD (by positivity) hMpos.le
      have h3 : (n : ℝ) * |z.1.im| * ((n : ℝ) * |z.1.im|) = (n : ℝ) ^ 2 * z.1.im ^ 2 := by
        rw [← sq_abs z.1.im]
        ring
      nlinarith [h2, h3]
    nlinarith [mul_le_mul_of_nonneg_left hθt (sq_nonneg (n : ℝ))]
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

/-! ## V. The conjugate half-plane -/

lemma conjZero_im (z : NontrivialZero) : (conjZero z).1.im = -z.1.im := by
  show ((starRingEnd ℂ) z.1).im = -z.1.im
  rw [Complex.conj_im]

lemma conjZero_conjZero (z : NontrivialZero) : conjZero (conjZero z) = z := by
  apply Subtype.ext
  show (starRingEnd ℂ) ((starRingEnd ℂ) z.1) = z.1
  rw [Complex.conj_conj]

lemma conjZero_mem_windowZeros {X : ℝ} (z : NontrivialZero) (hz : z ∈ windowZeros X) :
    conjZero z ∈ windowZeros X := by
  rw [mem_windowZeros, conjZero_im, abs_neg]
  exact (mem_windowZeros z).1 hz

/-- Over a finite set closed under `ρ ↦ ρ̄`, with no real zero and a conjugation-invariant
summand, the sum is twice the sum over the upper half-plane. -/
lemma sum_eq_two_upper (S : Finset NontrivialZero) (hS : ∀ z ∈ S, conjZero z ∈ S)
    (h0 : ∀ z ∈ S, z.1.im ≠ 0) (g : NontrivialZero → ℝ)
    (hg : ∀ z ∈ S, g (conjZero z) = g z) :
    ∑ z ∈ S, g z = 2 * ∑ z ∈ S.filter (fun z => 0 < z.1.im), g z := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun z => 0 < z.1.im) g
  have h : ∑ z ∈ S.filter (fun z => ¬ 0 < z.1.im), g z
      = ∑ z ∈ S.filter (fun z => 0 < z.1.im), g z := by
    apply Finset.sum_nbij' conjZero conjZero
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨hS a ha.1, ?_⟩
      rw [conjZero_im]
      have h1 := h0 a ha.1
      have h2 := not_lt.mp ha.2
      have h3 : a.1.im < 0 := lt_of_le_of_ne h2 h1
      linarith
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨hS a ha.1, ?_⟩
      rw [conjZero_im]
      exact not_lt.mpr (by linarith [ha.2])
    · intro a _; exact conjZero_conjZero a
    · intro a _; exact conjZero_conjZero a
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact (hg a ha.1).symm
  rw [← hsplit, h]
  ring

/-! ## VI. The count over blocks of ordinates -/

lemma mem_upperZeros {t : ℝ} (z : NontrivialZero) :
    z ∈ upperZeros t ↔ |z.1.im| ≤ t ∧ 0 < z.1.im := by
  unfold upperZeros
  rw [Finset.mem_filter, mem_lowFinset]

/-- The upper zeros of the window `Y < |γ| ≤ 2Y` carry the weight `N(2Y) − N(Y)`. -/
lemma upper_block_sum (mult : NontrivialZero → ℕ) {Y X : ℝ} (hY : 0 ≤ Y) (hX : 2 * Y < X) :
    ∑ z ∈ ((windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y)).filter
        (fun z => 0 < z.1.im), (mult z : ℝ)
      = zeroCount mult (2 * Y) - zeroCount mult Y := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (upperZeros (2 * Y))
    (fun z => z.1.im ≤ Y) (fun z => (mult z : ℝ))
  have h1 : (upperZeros (2 * Y)).filter (fun z => z.1.im ≤ Y) = upperZeros Y := by
    ext z
    simp only [Finset.mem_filter, mem_upperZeros]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨by rw [abs_of_pos h2]; exact h3, h2⟩
    · rintro ⟨h3, h2⟩
      rw [abs_of_pos h2] at h3
      exact ⟨⟨by rw [abs_of_pos h2]; linarith, h2⟩, h3⟩
  have h2 : ((windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y)).filter
        (fun z => 0 < z.1.im) = (upperZeros (2 * Y)).filter (fun z => ¬ z.1.im ≤ Y) := by
    ext z
    simp only [Finset.mem_filter, mem_upperZeros, mem_windowZeros]
    constructor
    · rintro ⟨⟨_, h3, h4⟩, h5⟩
      rw [abs_of_pos h5] at h3 h4
      exact ⟨⟨by rw [abs_of_pos h5]; exact h4, h5⟩, not_le.mpr h3⟩
    · rintro ⟨⟨h3, h5⟩, h4⟩
      have h6 := not_le.mp h4
      rw [abs_of_pos h5] at h3
      refine ⟨⟨?_, ?_, ?_⟩, h5⟩
      · rw [abs_of_pos h5]; linarith
      · rw [abs_of_pos h5]; exact h6
      · rw [abs_of_pos h5]; exact h3
  rw [h2]
  unfold zeroCount
  rw [← hsplit, h1]
  ring

/-- Dyadic blocks: `Σ_{T < γ ≤ 2^K T} mult/γ⁴ ≤ Σ_{k<K} N(2^{k+1} T)/(2^k T)⁴`. -/
lemma block_sum_le (mult : NontrivialZero → ℕ) (T : ℝ) (hT : 0 < T) (K : ℕ) :
    ∑ z ∈ (upperZeros (2 ^ K * T)).filter (fun z => T < z.1.im), (mult z : ℝ) / z.1.im ^ 4
      ≤ ∑ k ∈ Finset.range K, zeroCount mult (2 ^ (k + 1) * T) / (2 ^ k * T) ^ 4 := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.mem_filter, mem_upperZeros] at hz
    exfalso
    have h1 := hz.1.1
    rw [pow_zero, one_mul] at h1
    have h2 := le_abs_self z.1.im
    linarith [hz.2]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    rw [← Finset.sum_filter_add_sum_filter_not
      ((upperZeros (2 ^ (K + 1) * T)).filter (fun z => T < z.1.im))
      (fun z => z.1.im ≤ 2 ^ K * T)]
    apply add_le_add
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) ih
      · intro z hz
        simp only [Finset.mem_filter, mem_upperZeros] at hz ⊢
        exact ⟨⟨by rw [abs_of_pos hz.1.1.2]; exact hz.2, hz.1.1.2⟩, hz.1.2⟩
      · intro z hz _
        simp only [Finset.mem_filter, mem_upperZeros] at hz
        have : 0 < z.1.im := hz.1.2
        positivity
    · have hb : 0 < (2 : ℝ) ^ K * T := by positivity
      calc ∑ z ∈ ((upperZeros (2 ^ (K + 1) * T)).filter (fun z => T < z.1.im)).filter
              (fun z => ¬ z.1.im ≤ 2 ^ K * T), (mult z : ℝ) / z.1.im ^ 4
          ≤ ∑ z ∈ ((upperZeros (2 ^ (K + 1) * T)).filter (fun z => T < z.1.im)).filter
              (fun z => ¬ z.1.im ≤ 2 ^ K * T), (mult z : ℝ) / (2 ^ K * T) ^ 4 := by
            apply Finset.sum_le_sum
            intro z hz
            rw [Finset.mem_filter] at hz
            have h1 : 2 ^ K * T < z.1.im := not_le.mp hz.2
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            have h3 : (2 ^ K * T) ^ 2 ≤ z.1.im ^ 2 := by nlinarith
            nlinarith [mul_le_mul h3 h3 (by positivity) (by positivity)]
        _ ≤ ∑ z ∈ upperZeros (2 ^ (K + 1) * T), (mult z : ℝ) / (2 ^ K * T) ^ 4 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro z hz
              rw [Finset.mem_filter, Finset.mem_filter] at hz
              exact hz.1.1
            · intro z _ _; positivity
        _ = zeroCount mult (2 ^ (K + 1) * T) / (2 ^ K * T) ^ 4 := by
            rw [zeroCount, Finset.sum_div]

lemma window_upper_subset {T X : ℝ} {K : ℕ} (hXK : X ≤ 2 ^ K * T) :
    ((windowZeros X).filter (fun z => T < |z.1.im|)).filter (fun z => 0 < z.1.im)
      ⊆ (upperZeros (2 ^ K * T)).filter (fun z => T < z.1.im) := by
  intro z hz
  simp only [Finset.mem_filter, mem_windowZeros, mem_upperZeros] at hz ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  rw [abs_of_pos h3] at h1 h2
  exact ⟨⟨by rw [abs_of_pos h3]; linarith, h3⟩, h2⟩

/-! ## VII. The two sums of Step 6, from the count -/

lemma nat_succ_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith

lemma log_ge_of_14 {T : ℝ} (hT : 14 ≤ T) : 3 * Real.log 2 ≤ Real.log T ∧ 5 / 2 ≤ Real.log T := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h14 : Real.log 14 = Real.log 8 + Real.log (7 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h74 : 1 - (7 / 4 : ℝ)⁻¹ ≤ Real.log (7 / 4) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h74' : (3 : ℝ) / 7 ≤ Real.log (7 / 4) := by
    have e : 1 - (7 / 4 : ℝ)⁻¹ = 3 / 7 := by norm_num
    rw [e] at h74
    exact h74
  have hl2 := Real.log_two_gt_d9
  have hmono : Real.log 14 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hmono8 : Real.log 8 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  constructor
  · linarith
  · first
      | linarith
      | (norm_num at hl2; linarith)

/-- The count on one dyadic block: `N(2^{k+1} T) ≤ (27/40) 4^k T log T` for `T ≥ 14`. -/
lemma count_block_num (mult : NontrivialZero → ℕ) (hC : ZeroCountBound mult) {T : ℝ}
    (hT : 14 ≤ T) (k : ℕ) :
    zeroCount mult (2 ^ (k + 1) * T) ≤ 27 / 40 * ((2 : ℝ) ^ k) ^ 2 * T * Real.log T := by
  obtain ⟨hL3, hL5⟩ := log_ge_of_14 hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hq1 := nat_succ_le_two_pow k
  have hlogq : Real.log ((2 : ℝ) ^ k) = k * Real.log 2 := Real.log_pow 2 k
  have hs : (2 : ℝ) ^ (k + 1) * T = 2 * (2 : ℝ) ^ k * T := by rw [pow_succ]; ring
  rw [hs]
  generalize hq : (2 : ℝ) ^ k = q at hq1 hlogq ⊢
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq1' : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hqT : 14 ≤ q * T := by nlinarith
  have hsp : 0 < 2 * q * T := by nlinarith
  have hb := hC (2 * q * T) (by linarith)
  have hup : zeroCount mult (2 * q * T) ≤ countMain (2 * q * T) + 2 * Real.log (2 * q * T) := by
    linarith [(abs_le.mp hb).2]
  have hlogs : Real.log (2 * q * T) = Real.log 2 + k * Real.log 2 + Real.log T := by
    rw [Real.log_mul (mul_pos two_pos hq0).ne' hT0.ne', Real.log_mul two_ne_zero hq0.ne', hlogq]
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hls_le : Real.log (2 * q * T) ≤ 4 / 3 * q * Real.log T := by
    rw [hlogs]
    have e1 := mul_le_mul_of_nonneg_right hq1 hl2pos.le
    have e2 := mul_le_mul_of_nonneg_left (by linarith : Real.log 2 ≤ Real.log T / 3) hq0.le
    have e3 := mul_le_mul_of_nonneg_right hq1' hL0
    nlinarith [e1, e2, e3]
  have hls0 : 0 ≤ Real.log (2 * q * T) := Real.log_nonneg (by linarith)
  have hpi3 := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have hE : 1 ≤ 2 * Real.pi * Real.exp 1 := by
    have h2e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := mul_le_mul hpi3.le h2e (by norm_num) hpi0.le
    linarith
  have hlogP : Real.log (2 * q * T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (2 * q * T) :=
    Real.log_le_log (div_pos hsp (by positivity)) (div_le_self hsp.le hE)
  have hcoef : 2 * q * T / (2 * Real.pi) ≤ q * T / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hpi3.le (mul_pos hq0 hT0).le
    nlinarith
  have hP : countMain (2 * q * T) ≤ q * T / 3 * Real.log (2 * q * T) + 7 / 8 := by
    unfold countMain
    have h1 : 2 * q * T / (2 * Real.pi) * Real.log (2 * q * T / (2 * Real.pi * Real.exp 1))
        ≤ 2 * q * T / (2 * Real.pi) * Real.log (2 * q * T) :=
      mul_le_mul_of_nonneg_left hlogP (div_nonneg hsp.le (by positivity))
    have h2 : 2 * q * T / (2 * Real.pi) * Real.log (2 * q * T)
        ≤ q * T / 3 * Real.log (2 * q * T) :=
      mul_le_mul_of_nonneg_right hcoef hls0
    linarith
  have hA : q * T / 3 * Real.log (2 * q * T) ≤ q * T / 3 * (4 / 3 * q * Real.log T) :=
    mul_le_mul_of_nonneg_left hls_le (div_nonneg (mul_pos hq0 hT0).le (by norm_num))
  have hqL0 : 0 ≤ q * Real.log T := mul_nonneg hq0.le hL0
  have h14' : 14 * (q * Real.log T) ≤ (q * T) * (q * Real.log T) :=
    mul_le_mul_of_nonneg_right hqT hqL0
  have hqL : Real.log T ≤ q * Real.log T := by
    have := mul_le_mul_of_nonneg_right hq1' hL0
    linarith
  nlinarith [hup, hP, hA, hls_le, h14', hqL]

lemma count_block_le (mult : NontrivialZero → ℕ) (hC : ZeroCountBound mult) {T : ℝ}
    (hT : 14 ≤ T) (k : ℕ) :
    zeroCount mult (2 ^ (k + 1) * T) / (2 ^ k * T) ^ 4
      ≤ 27 / 40 * Real.log T / T ^ 3 * ((1 : ℝ) / 4) ^ k := by
  have h := count_block_num mult hC hT k
  have hT0 : 0 < T := by linarith
  have hpos : (0 : ℝ) < (2 ^ k * T) ^ 4 := by positivity
  rw [div_le_iff₀ hpos]
  have h4 : ((1 : ℝ) / 4) ^ k * ((2 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
    norm_num
  have hT3 : T ^ 3 ≠ 0 := by positivity
  have hT43 : T ^ 4 / T ^ 3 = T := by
    rw [div_eq_iff hT3]
    ring
  have e : 27 / 40 * Real.log T / T ^ 3 * ((1 : ℝ) / 4) ^ k * (2 ^ k * T) ^ 4
      = 27 / 40 * ((2 : ℝ) ^ k) ^ 2 * T * Real.log T := by
    calc 27 / 40 * Real.log T / T ^ 3 * ((1 : ℝ) / 4) ^ k * (2 ^ k * T) ^ 4
        = 27 / 40 * Real.log T * (((1 : ℝ) / 4) ^ k * ((2 : ℝ) ^ k) ^ 2) * ((2 : ℝ) ^ k) ^ 2
            * (T ^ 4 / T ^ 3) := by ring
      _ = 27 / 40 * ((2 : ℝ) ^ k) ^ 2 * T * Real.log T := by
          rw [h4, hT43]
          ring
  rw [e]
  exact h

lemma geom_quarter (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 : ℝ) / 4) ^ k ≤ 4 / 3 - 4 / 3 * ((1 : ℝ) / 4) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- **Step 6, the sum of the fourth powers** over the blocks: at most `(9/10) log T/T³`. -/
lemma blocks_le (mult : NontrivialZero → ℕ) (hC : ZeroCountBound mult) {T : ℝ}
    (hT : 14 ≤ T) (K : ℕ) :
    ∑ k ∈ Finset.range K, zeroCount mult (2 ^ (k + 1) * T) / (2 ^ k * T) ^ 4
      ≤ 9 / 10 * Real.log T / T ^ 3 := by
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hT0 : 0 < T := by linarith
  have hc : 0 ≤ 27 / 40 * Real.log T / T ^ 3 :=
    div_nonneg (mul_nonneg (by norm_num) hL) (by positivity)
  calc _ ≤ ∑ k ∈ Finset.range K, 27 / 40 * Real.log T / T ^ 3 * ((1 : ℝ) / 4) ^ k :=
        Finset.sum_le_sum (fun k _ => count_block_le mult hC hT k)
    _ = 27 / 40 * Real.log T / T ^ 3 * ∑ k ∈ Finset.range K, ((1 : ℝ) / 4) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ 27 / 40 * Real.log T / T ^ 3 * (4 / 3) := by
        apply mul_le_mul_of_nonneg_left _ hc
        have h1 := geom_quarter K
        have h2 : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ K := by positivity
        linarith
    _ = 9 / 10 * Real.log T / T ^ 3 := by ring

set_option maxHeartbeats 800000 in
/-- **Step 6, the window**: with `Y = T² + 1`, `(43/48)(N(2Y) − N(Y))/(4Y² + 1) ≥ (1/26) log T/T²`. -/
lemma count_window_ge (mult : NontrivialZero → ℕ) (hC : ZeroCountBound mult) {T : ℝ}
    (hT : 14 ≤ T) :
    1 / 26 * Real.log T / T ^ 2
      ≤ 43 / 48 * (zeroCount mult (2 * (T ^ 2 + 1)) - zeroCount mult (T ^ 2 + 1))
          / (4 * (T ^ 2 + 1) ^ 2 + 1) := by
  obtain ⟨hL3, hL5⟩ := log_ge_of_14 hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hT2 : 196 ≤ T ^ 2 := by nlinarith
  have hl2T : Real.log (T ^ 2) = 2 * Real.log T := by
    rw [Real.log_pow]
    norm_num
  generalize hY : T ^ 2 + 1 = Y
  have hY197 : 197 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hYT : T ^ 2 ≤ Y := by linarith
  have hYT' : Y ≤ 197 / 196 * T ^ 2 := by linarith
  have hlY : 2 * Real.log T ≤ Real.log Y := by
    rw [← hl2T]
    exact Real.log_le_log (by positivity) hYT
  have hb2 := hC (2 * Y) (by linarith)
  have hb1 := hC Y (by linarith)
  have hN2 : countMain (2 * Y) - 2 * Real.log (2 * Y) ≤ zeroCount mult (2 * Y) := by
    linarith [(abs_le.mp hb2).1]
  have hN1 : zeroCount mult Y ≤ countMain Y + 2 * Real.log Y := by
    linarith [(abs_le.mp hb1).2]
  have hpi := Real.pi_pos
  have hexp := Real.exp_pos 1
  have h2Y0 : 2 * Y ≠ 0 := (mul_pos two_pos hYpos).ne'
  have hc0 : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
  have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y := Real.log_mul two_ne_zero hYpos.ne'
  have hlogc : Real.log (2 * Real.pi * Real.exp 1) = Real.log 2 + Real.log Real.pi + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_mul two_ne_zero hpi.ne',
      Real.log_exp]
  have hPdiff : countMain (2 * Y) - countMain Y
      = Y / (2 * Real.pi) * (Real.log Y + Real.log 2 - Real.log Real.pi - 1) := by
    unfold countMain
    rw [Real.log_div h2Y0 hc0, Real.log_div hYpos.ne' hc0, hlog2Y, hlogc]
    ring
  have hlpi : Real.log Real.pi ≤ 116 / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpi hexp)
    rw [Real.log_div hpi.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have h2 : Real.pi / Real.exp 1 ≤ 116 / 100 := by
      rw [div_le_iff₀ hexp]
      have h3 := Real.pi_lt_d2
      have h4 := Real.exp_one_gt_d9
      first
        | linarith
        | (norm_num at h3 h4 ⊢; linarith)
    linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlY5 : 5 ≤ Real.log Y := by linarith
  have hk : Real.log Y - 1467 / 1000 ≤ Real.log Y + Real.log 2 - Real.log Real.pi - 1 := by
    first
      | linarith
      | (norm_num at hl2; linarith)
  have hcY : 0 ≤ Y / (2 * Real.pi) := div_nonneg hYpos.le (by positivity)
  have hk' := mul_le_mul_of_nonneg_left hk hcY
  have hD1 : Y / (2 * Real.pi) * (Real.log Y - 1467 / 1000) - 4 * Real.log Y - 14 / 10
      ≤ zeroCount mult (2 * Y) - zeroCount mult Y := by
    first
      | linarith [hN2, hN1, hPdiff, hlog2Y, hk']
      | (norm_num at hl2'; linarith [hN2, hN1, hPdiff, hlog2Y, hk'])
  have hpi2 : 2 * Real.pi ≤ 63 / 10 := by
    have := Real.pi_lt_d2
    first
      | linarith
      | (norm_num at this; linarith)
  have hm0 : 0 ≤ Y * (Real.log Y - 1467 / 1000) := mul_nonneg hYpos.le (by linarith)
  have hD2 : Y * (Real.log Y - 1467 / 1000) / (63 / 10)
      ≤ Y / (2 * Real.pi) * (Real.log Y - 1467 / 1000) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left hm0 (by positivity) hpi2
  have hlYa : 7066 / 10000 * Real.log Y ≤ Real.log Y - 1467 / 1000 := by linarith
  have hD3 : Y * (7066 / 10000 * Real.log Y) ≤ Y * (Real.log Y - 1467 / 1000) :=
    mul_le_mul_of_nonneg_left hlYa hYpos.le
  have hlY0 : 0 ≤ Real.log Y := by linarith
  have hY1 : 197 * Real.log Y ≤ Y * Real.log Y := mul_le_mul_of_nonneg_right hY197 hlY0
  have hY2 : 5 * Y ≤ Y * Real.log Y := by
    have := mul_le_mul_of_nonneg_left hlY5 hYpos.le
    linarith
  have hD9 : 9 / 100 * (Y * Real.log Y) ≤ zeroCount mult (2 * Y) - zeroCount mult Y := by
    linarith [hD1, hD2, hD3, hY1, hlY5]
  have hden : 0 < 4 * Y ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ (pow_pos hT0 2) hden]
  have p1 : 9 / 100 * (Y * Real.log Y) * T ^ 2
      ≤ (zeroCount mult (2 * Y) - zeroCount mult Y) * T ^ 2 :=
    mul_le_mul_of_nonneg_right hD9 (sq_nonneg T)
  have p2 : Y * (2 * Real.log T) * T ^ 2 ≤ Y * Real.log Y * T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlY hYpos.le
    exact mul_le_mul_of_nonneg_right this (sq_nonneg T)
  have p3 : Real.log T * (Y * Y) ≤ Real.log T * (Y * (197 / 196 * T ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYT' hYpos.le) hL0
  have hYT2 : 38612 ≤ Y * T ^ 2 := by
    have := mul_le_mul hY197 hT2 (by norm_num) hYpos.le
    linarith
  have p4 : Real.log T * 38612 ≤ Real.log T * (Y * T ^ 2) :=
    mul_le_mul_of_nonneg_left hYT2 hL0
  have p5 : 0 ≤ Real.log T * (Y * T ^ 2) := mul_nonneg hL0 (by positivity)
  linarith [p1, p2, p3, p4, p5]

/-! ## VIII. The window inequality and Theorem A -/

lemma norm_wOf_onLine (z : NontrivialZero) (h : z.1.re = 1 / 2) : ‖wOf z‖ = 1 := by
  have hsq : ‖wOf z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    unfold wOf
    rw [normSq_one_sub_inv _ (val_ne_zero z), h]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg (wOf z)), hsq, Real.sqrt_one]

/-- **Step 5 summed**: the window `Y < |γ| ≤ 2Y`, `n + 1 ≤ Y`, bounds the cosine side below by
`(43/96) n²/(4Y² + 1) · 2 (N(2Y) − N(Y))`. -/
lemma cos_side_ge (mult : NontrivialZero → ℕ) (hc : WeightConjSymmetric mult)
    (h14 : NoZeroBelow14) {n : ℕ} {Y X : ℝ} (hYn : (n : ℝ) + 1 ≤ Y) (hX : 2 * Y < X) :
    43 / 96 * (n : ℝ) ^ 2 / (4 * Y ^ 2 + 1) * (2 * (zeroCount mult (2 * Y) - zeroCount mult Y))
      ≤ ∑ z ∈ windowZeros X, (mult z : ℝ) * (1 - Real.cos (n * Complex.arg (wOf z))) := by
  have hY0 : 0 ≤ Y := by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have hsub : ∑ z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y),
        (mult z : ℝ) * (1 - Real.cos (n * Complex.arg (wOf z)))
      ≤ ∑ z ∈ windowZeros X, (mult z : ℝ) * (1 - Real.cos (n * Complex.arg (wOf z))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro z _ _
    exact mul_nonneg (Nat.cast_nonneg _)
      (by linarith [Real.cos_le_one (n * Complex.arg (wOf z))])
  have hterm : ∀ z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y),
      (mult z : ℝ) * (43 / 96 * (n : ℝ) ^ 2 / (4 * Y ^ 2 + 1))
        ≤ (mult z : ℝ) * (1 - Real.cos (n * Complex.arg (wOf z))) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨_, h1, h2⟩ := hz
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h5 := step5_window z n (h14 z) (by linarith)
    refine le_trans ?_ h5
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have ha := abs_nonneg z.1.im
    have h6 : z.1.im ^ 2 ≤ 4 * Y ^ 2 := by
      nlinarith [sq_abs z.1.im, mul_le_mul h2 h2 ha (by linarith)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hS : ∀ z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y),
      conjZero z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    rw [conjZero_im, abs_neg]
    exact ⟨conjZero_mem_windowZeros z hz.1, hz.2⟩
  have h0 : ∀ z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y),
      z.1.im ≠ 0 := by
    intro z _ h
    have := h14 z
    rw [h, abs_zero] at this
    norm_num at this
  have hg : ∀ z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y),
      (fun z => (mult z : ℝ)) (conjZero z) = (fun z => (mult z : ℝ)) z := by
    intro z _
    show (mult (conjZero z) : ℝ) = mult z
    rw [hc z]
  have hsym := sum_eq_two_upper _ hS h0 (fun z => (mult z : ℝ)) hg
  rw [upper_block_sum mult hY0 hX] at hsym
  calc 43 / 96 * (n : ℝ) ^ 2 / (4 * Y ^ 2 + 1)
        * (2 * (zeroCount mult (2 * Y) - zeroCount mult Y))
      = (∑ z ∈ (windowZeros X).filter (fun z => Y < |z.1.im| ∧ |z.1.im| ≤ 2 * Y),
          (mult z : ℝ)) * (43 / 96 * (n : ℝ) ^ 2 / (4 * Y ^ 2 + 1)) := by
        rw [hsym]
        ring
    _ ≤ _ := hsum
    _ ≤ _ := hsub

/-- **Step 4 summed**: the zeros with `|γ| ≤ T` are on the line and add nothing; the others add
at most `(98/195)² n² mult/γ⁴` each, the sum taken twice over the upper half-plane. -/
lemma cosh_side_le (mult : NontrivialZero → ℕ) (hc : WeightConjSymmetric mult)
    (h14 : NoZeroBelow14) {T : ℝ} (hT0 : 0 ≤ T) (hV : VerifiedZerosTo T) {n : ℕ}
    (hnT : (n : ℝ) ≤ T ^ 2) {X : ℝ} :
    ∑ z ∈ windowZeros X, (mult z : ℝ) * (Real.cosh (n * Real.log ‖wOf z‖) - 1)
      ≤ (98 / 195) ^ 2 * (n : ℝ) ^ 2 * (2 * ∑ z ∈ ((windowZeros X).filter
          (fun z => T < |z.1.im|)).filter (fun z => 0 < z.1.im), (mult z : ℝ) / z.1.im ^ 4) := by
  rw [← Finset.sum_filter_add_sum_filter_not (windowZeros X) (fun z => T < |z.1.im|)]
  have hzero : ∑ z ∈ (windowZeros X).filter (fun z => ¬ T < |z.1.im|),
      (mult z : ℝ) * (Real.cosh (n * Real.log ‖wOf z‖) - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.mem_filter] at hz
    have hre := hV z (not_lt.mp hz.2)
    rw [norm_wOf_onLine z hre]
    simp
  rw [hzero, add_zero]
  have hterm : ∀ z ∈ (windowZeros X).filter (fun z => T < |z.1.im|),
      (mult z : ℝ) * (Real.cosh (n * Real.log ‖wOf z‖) - 1)
        ≤ (98 / 195) ^ 2 * (n : ℝ) ^ 2 * ((mult z : ℝ) / z.1.im ^ 4) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have h1 := hz.2
    have hT2 : (n : ℝ) ≤ z.1.im ^ 2 := by
      nlinarith [mul_self_lt_mul_self hT0 h1, sq_abs z.1.im]
    have h4 := step4_term z n (h14 z) hT2
    calc (mult z : ℝ) * (Real.cosh (n * Real.log ‖wOf z‖) - 1)
        ≤ (mult z : ℝ) * ((n : ℝ) ^ 2 * (98 / 195 / z.1.im ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = (98 / 195) ^ 2 * (n : ℝ) ^ 2 * ((mult z : ℝ) / z.1.im ^ 4) := by ring
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  have hS : ∀ z ∈ (windowZeros X).filter (fun z => T < |z.1.im|),
      conjZero z ∈ (windowZeros X).filter (fun z => T < |z.1.im|) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    rw [conjZero_im, abs_neg]
    exact ⟨conjZero_mem_windowZeros z hz.1, hz.2⟩
  have h0 : ∀ z ∈ (windowZeros X).filter (fun z => T < |z.1.im|), z.1.im ≠ 0 := by
    intro z _ h
    have := h14 z
    rw [h, abs_zero] at this
    norm_num at this
  have hg : ∀ z ∈ (windowZeros X).filter (fun z => T < |z.1.im|),
      (fun z => (mult z : ℝ) / z.1.im ^ 4) (conjZero z) = (fun z => (mult z : ℝ) / z.1.im ^ 4) z := by
    intro z _
    show (mult (conjZero z) : ℝ) / (conjZero z).1.im ^ 4 = (mult z : ℝ) / z.1.im ^ 4
    rw [hc z, conjZero_im]
    ring
  rw [← Finset.mul_sum, sum_eq_two_upper _ hS h0 (fun z => (mult z : ℝ) / z.1.im ^ 4) hg]

/-- **THEOREM A** (The Residue of the Riemann Hypothesis, Appendix A), from its named premises:
for `T ≥ 14` and `1 ≤ n ≤ T²`, every limit of the symmetric partial sums is positive. -/
theorem theoremA : TheoremAStatement := by
  intro T mult hT hV h14 hm hc hC n hn1 hnT lim hlim
  have hT0 : 0 < T := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hLog : 0 < Real.log T := Real.log_pos (by linarith)
  have hA := count_window_ge mult hC hT
  have hu : 0 < Real.log T / T ^ 3 := div_pos hLog (pow_pos hT0 3)
  have hT3 : T ^ 3 ≠ 0 := (pow_pos hT0 3).ne'
  have hT2 : T ^ 2 ≠ 0 := (pow_pos hT0 2).ne'
  have hT0' : T ≠ 0 := hT0.ne'
  have e : 1 / 26 * Real.log T / T ^ 2 = 1 / 26 * T * (Real.log T / T ^ 3) := by
    first
      | (field_simp; ring)
      | field_simp
      | (rw [div_eq_iff hT2]; field_simp; ring)
  have hk : 0 < T / 26 - (98 / 195) ^ 2 * 2 * (9 / 10) := by
    first
      | linarith
      | (norm_num; linarith)
  have hδ : 0 < 43 / 48 * (zeroCount mult (2 * (T ^ 2 + 1)) - zeroCount mult (T ^ 2 + 1))
        / (4 * (T ^ 2 + 1) ^ 2 + 1) - (98 / 195) ^ 2 * 2 * (9 / 10 * Real.log T / T ^ 3) := by
    have h1 := mul_pos hu hk
    have e9 : 9 / 10 * Real.log T / T ^ 3 = 9 / 10 * (Real.log T / T ^ 3) := by ring
    rw [e9]
    rw [e] at hA
    linarith [h1, hA]
  refine lt_of_lt_of_le (mul_pos hn2 hδ) (ge_of_tendsto hlim ?_)
  rw [Filter.eventually_atTop]
  refine ⟨2 * (T ^ 2 + 1) + 1, fun X hX => ?_⟩
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (X / T) (by norm_num : (1 : ℝ) < 2)
  have hXK : X ≤ 2 ^ K * T := by
    rw [div_lt_iff₀ hT0] at hK
    linarith
  have h3 := step3_sum mult hm n (windowZeros X) (fun z hz => sigmaZero_mem_windowZeros z hz)
  have hcos := cos_side_ge mult hc h14 (n := n) (Y := T ^ 2 + 1) (X := X) (by linarith)
    (by linarith)
  have hcosh := cosh_side_le mult hc h14 hT0.le hV hnT (X := X)
  have hsub : ∑ z ∈ ((windowZeros X).filter (fun z => T < |z.1.im|)).filter
        (fun z => 0 < z.1.im), (mult z : ℝ) / z.1.im ^ 4
      ≤ ∑ z ∈ (upperZeros (2 ^ K * T)).filter (fun z => T < z.1.im),
          (mult z : ℝ) / z.1.im ^ 4 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (window_upper_subset hXK)
    intro z _ _
    positivity
  have hblk := block_sum_le mult T hT0 K
  have hB := blocks_le mult hC hT K
  have hc0 : (0 : ℝ) ≤ (98 / 195) ^ 2 * (n : ℝ) ^ 2 * 2 := by positivity
  have hS := le_trans hsub (le_trans hblk hB)
  have hmul := mul_le_mul_of_nonneg_left hS hc0
  have hcos' : 43 / 96 * (n : ℝ) ^ 2 / (4 * (T ^ 2 + 1) ^ 2 + 1)
        * (2 * (zeroCount mult (2 * (T ^ 2 + 1)) - zeroCount mult (T ^ 2 + 1)))
      = (n : ℝ) ^ 2 * (43 / 48 * (zeroCount mult (2 * (T ^ 2 + 1)) - zeroCount mult (T ^ 2 + 1))
        / (4 * (T ^ 2 + 1) ^ 2 + 1)) := by ring
  show _ ≤ liPartial mult n X
  unfold liPartial
  linarith [h3, hcos, hcosh, hmul, hcos']

end TheoremA
end SIDELvConservation
