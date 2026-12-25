-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

/-!
# Herglotz–Nevanlinna and Half-Plane Poisson Representation

Proves the half-plane Herglotz–Poisson integral representation for holomorphic functions of
nonnegative real part on `ℂ₊ = {Re s > 0}` whose linear growth slope vanishes (`Re Y(η)/η → 0`),
together with boundary density identification when `Y` extends continuously to `overline(ℂ₊)`,
and the elementary finite-band box bound with constant `π`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

/-! ### Auxiliary lemmas -/

private theorem hz_den_lower {η ξ c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    2 * η ^ 2 ≤ (1 + η ^ 2 + ξ ^ 2) * ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) := by
  have key : 2 * ((1 + η ^ 2 + ξ ^ 2) * ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d))
      - 4 * η ^ 2 = ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) ^ 2
        + ((1 - (η ^ 2 + ξ ^ 2)) * d - 2 * ξ * c) ^ 2 := by
    linear_combination (-((1 - (η ^ 2 + ξ ^ 2)) ^ 2 + (2 * ξ) ^ 2)) * h
  have h1 := sq_nonneg ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d)
  have h2 := sq_nonneg ((1 - (η ^ 2 + ξ ^ 2)) * d - 2 * ξ * c)
  linarith

private theorem hz_den_pos {η ξ c d : ℝ} (hη : 0 < η) (h : c ^ 2 + d ^ 2 = 1) :
    0 < (η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d := by
  have h1 := hz_den_lower (η := η) (ξ := ξ) h
  have h2 : 0 < 2 * η ^ 2 := by positivity
  have h3 : 0 < 1 + η ^ 2 + ξ ^ 2 := by positivity
  exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) h3.le

private theorem hz_ker_le {η ξ c d : ℝ} (hη : 0 < η) (h : c ^ 2 + d ^ 2 = 1) :
    2 * η / ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) ≤ (1 + η ^ 2 + ξ ^ 2) / η := by
  rw [div_le_div_iff₀ (hz_den_pos hη h) hη]
  have h1 := hz_den_lower (η := η) (ξ := ξ) h
  linarith [h1, sq η]

private theorem hz_ker_half {η ξ c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) (hc : c ≠ 1) :
    2 * η / ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) =
      (1 + (-d / (1 - c)) ^ 2) * (η / (η ^ 2 + (ξ - -d / (1 - c)) ^ 2)) := by
  have he : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  obtain ⟨w, hw⟩ : ∃ w, w = -d / (1 - c) := ⟨_, rfl⟩
  rw [← hw]
  have hd : w * (1 - c) = -d := by rw [hw, div_mul_cancel₀ _ he]
  have h2 : (1 + w ^ 2) * (1 - c) = 2 := by
    apply mul_right_cancel₀ he
    linear_combination (w * (1 - c) - d) * hd + h
  have hD : (η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d
      = (1 - c) * (η ^ 2 + (ξ - w) ^ 2) := by
    linear_combination (2 * ξ) * hd - h2
  rw [hD, ← h2, mul_div_assoc', mul_right_comm, mul_comm (1 - c),
    mul_div_mul_right _ _ he]

private theorem hz_num {η ξ c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) :
    (c * (η + 1) + d * ξ - (η - 1)) ^ 2 + (d * (η + 1) - c * ξ + ξ) ^ 2 =
      2 * ((η ^ 2 + ξ ^ 2) * (1 - c) + (1 + c) + 2 * ξ * d) := by
  linear_combination ((η + 1) ^ 2 + ξ ^ 2) * h

private theorem hz_quot {η ξ D : ℝ} (hη : 0 < η) (hD : 0 < D) :
    (1 - ((η - 1) ^ 2 + (-ξ) ^ 2) / ((η + 1) ^ 2 + (-ξ) ^ 2)) /
      (2 * D / ((η + 1) ^ 2 + (-ξ) ^ 2)) = 2 * η / D := by
  have hB : 0 < (η + 1) ^ 2 + (-ξ) ^ 2 := by positivity
  rw [one_sub_div hB.ne', div_div_div_cancel_right₀ hB.ne',
    div_eq_div_iff (by positivity) hD.ne']
  ring

private theorem hz_ker_bound {t ξ ω : ℝ} (ht : 0 < t) :
    t / (t ^ 2 + (ξ - ω) ^ 2) ≤ (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) * (1 + ω ^ 2)⁻¹ := by
  have h1 : 0 < t ^ 2 + (ξ - ω) ^ 2 := by positivity
  have h2 : 0 < 1 + ω ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1 h2]
  have h3 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  have h4 : (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) * (t ^ 2 + (ξ - ω) ^ 2) - t * (1 + ω ^ 2)
      = t * (2 * ξ - ω) ^ 2 + 2 * t ^ 3 + t⁻¹ * ((1 + 2 * ξ ^ 2) * (ξ - ω) ^ 2) := by
    linear_combination (t * (1 + 2 * ξ ^ 2)) * h3
  have h5 : 0 ≤ t * (2 * ξ - ω) ^ 2 + 2 * t ^ 3 + t⁻¹ * ((1 + 2 * ξ ^ 2) * (ξ - ω) ^ 2) := by
    positivity
  linarith

private theorem hz_ker_bound2 {t ξ ω p C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 ≤ p)
    (hC : p * (1 + 2 * ξ ^ 2) ≤ C) :
    p * (t / (t ^ 2 + (ξ - ω) ^ 2)) ≤
      (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * p) * (1 + ω ^ 2)⁻¹ := by
  have h1 : 0 < t ^ 2 + (ξ - ω) ^ 2 := by positivity
  have h2 : 0 < 1 + ω ^ 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = t / (t ^ 2 + (ξ - ω) ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK1 : K * (t ^ 2 + (ξ - ω) ^ 2) = t := by rw [hK, div_mul_cancel₀ _ h1.ne']
  rw [← hK, ← div_eq_mul_inv, le_div_iff₀ h2]
  have h3 : K * (ξ - ω) ^ 2 ≤ 1 := by
    have : 0 ≤ K * t ^ 2 := by positivity
    linarith [hK1, mul_add K (t ^ 2) ((ξ - ω) ^ 2)]
  have h4 : p * (K * (ξ - ω) ^ 2) ≤ p * 1 := mul_le_mul_of_nonneg_left h3 hp
  have h5 : p * (1 + 2 * ξ ^ 2) * K ≤ C * K := mul_le_mul_of_nonneg_right hC hK0
  have h6 : 0 ≤ p * K * (2 * ξ - ω) ^ 2 := by positivity
  linarith [show p * K * (1 + ω ^ 2) = p * (1 + 2 * ξ ^ 2) * K + 2 * (p * (K * (ξ - ω) ^ 2))
    - p * K * (2 * ξ - ω) ^ 2 by ring]

private theorem hz_scale {t ω u : ℝ} (ht : 0 < t) :
    t / (t ^ 2 + (ω + t * u - ω) ^ 2) = t⁻¹ * (1 + u ^ 2)⁻¹ := by
  have h2 : 0 < 1 + u ^ 2 := by positivity
  rw [show t ^ 2 + (ω + t * u - ω) ^ 2 = t * (t * (1 + u ^ 2)) by ring,
    ← div_div, div_self ht.ne', one_div, mul_inv]

private theorem hz_box {a b x : ℝ} (h : a < b) (h1 : a ≤ x) (h2 : x ≤ b) :
    1 / (b - a) ≤ ((b - a) / 2) / (((b - a) / 2) ^ 2 + ((a + b) / 2 - x) ^ 2) := by
  have h3 : 0 < b - a := sub_pos.2 h
  rw [div_le_div_iff₀ h3 (by positivity)]
  linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    show (b - a) / 2 * (b - a) - 1 * (((b - a) / 2) ^ 2 + ((a + b) / 2 - x) ^ 2)
      = (x - a) * (b - x) by ring]

private theorem hz_box2 {W x : ℝ} (h : 0 < W) (h1 : 0 ≤ x) (h2 : x ≤ W) :
    1 / W ≤ 2 * (W / (W ^ 2 + x ^ 2)) := by
  rw [mul_div_assoc', div_le_div_iff₀ h (by positivity)]
  linarith [mul_nonneg (sub_nonneg.2 h2) (add_nonneg h.le h1),
    show 2 * W * W - 1 * (W ^ 2 + x ^ 2) = (W - x) * (W + x) by ring]

/-! Complex side: Cayley map and Poisson kernel. -/

private lemma hz_norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

private lemma hz_add_one (η ξ : ℝ) :
    (η : ℂ) - Complex.I * (ξ : ℂ) + 1 = ⟨η + 1, -ξ⟩ := by
  apply Complex.ext <;> simp

private lemma hz_sub_one (η ξ : ℝ) :
    (η : ℂ) - Complex.I * (ξ : ℂ) - 1 = ⟨η - 1, -ξ⟩ := by
  apply Complex.ext <;> simp

private lemma hz_add_one_ne {η : ℝ} (ξ : ℝ) (hη : 0 < η) :
    (η : ℂ) - Complex.I * (ξ : ℂ) + 1 ≠ 0 := by
  rw [hz_add_one]
  intro h
  have h1 : η + 1 = 0 := congrArg Complex.re h
  linarith

private lemma hz_circle (θ : ℝ) : circleMap 0 1 θ = ⟨Real.cos θ, Real.sin θ⟩ := by
  apply Complex.ext <;>
    simp [circleMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma hz_poissonKernel {η : ℝ} (ξ : ℝ) (hη : 0 < η) (θ : ℝ) :
    poissonKernel 0 (((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1))
      (circleMap 0 1 θ) =
    2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ) + 2 * ξ * Real.sin θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hne := hz_add_one_ne ξ hη
  have hzw : circleMap 0 1 θ -
      ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1) =
      (circleMap 0 1 θ * ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)
        - ((η : ℂ) - Complex.I * (ξ : ℂ) - 1)) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1) := by
    have hu := div_mul_cancel₀ ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) hne
    rw [eq_div_iff hne]
    linear_combination (-1 : ℂ) * hu
  have hmul : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) * ⟨η + 1, -ξ⟩ - ⟨η - 1, -ξ⟩ =
      ⟨Real.cos θ * (η + 1) + Real.sin θ * ξ - (η - 1),
        Real.sin θ * (η + 1) - Real.cos θ * ξ + ξ⟩ := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re]; ring
    · simp only [Complex.sub_im, Complex.mul_im]; ring
  rw [poissonKernel_def]
  simp only [sub_zero]
  rw [hzw, norm_div, norm_div, div_pow, div_pow, hz_add_one, hz_sub_one, hz_circle, hmul]
  simp only [hz_norm_mk]
  rw [hz_num hcs, hcs]
  exact hz_quot hη (hz_den_pos hη hcs)

private lemma hz_cayley_mem {η : ℝ} (ξ : ℝ) (hη : 0 < η) :
    ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)
      ∈ Metric.ball (0 : ℂ) 1 := by
  have hne := hz_add_one_ne ξ hη
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [hz_add_one, hz_sub_one, hz_norm_mk, hz_norm_mk]
  nlinarith

private lemma hz_one_sub_ne {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  have h1 : w = 1 := (sub_eq_zero.1 h).symm
  rw [mem_ball_zero_iff, h1, norm_one] at hw
  exact lt_irrefl _ hw

private lemma hz_cayley_inv {η : ℝ} (ξ : ℝ) (hη : 0 < η) :
    (1 + ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)) /
      (1 - ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) / ((η : ℂ) - Complex.I * (ξ : ℂ) + 1)) =
      (η : ℂ) - Complex.I * (ξ : ℂ) := by
  have hne := hz_add_one_ne ξ hη
  have h1 := hz_one_sub_ne (hz_cayley_mem ξ hη)
  have hu := div_mul_cancel₀ ((η : ℂ) - Complex.I * (ξ : ℂ) - 1) hne
  rw [div_eq_iff h1]
  linear_combination hu

private lemma hz_cayley_re {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hne := hz_one_sub_ne hw
  have h0 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hne
  have h1 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    have h2 := mem_ball_zero_iff.1 hw
    nlinarith [norm_nonneg w]
  have h3 : ((1 + w) / (1 - w)).re = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h3]
  exact div_pos (by linarith) h0

/-! Herglotz representation on the disk, with an angle measure on the real line. -/

private lemma hz_mem_ball {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 hz) h1

private lemma hz_norm_circle (θ : ℝ) : ‖circleMap 0 1 θ‖ ≤ 1 := by
  rw [norm_circleMap_zero, abs_one]

private lemma hz_disk_formula {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    {k : ℝ → ℝ} (hk : ∀ θ, poissonKernel 0 w (circleMap 0 1 θ) = k θ) :
    ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      ((2 * Real.pi)⁻¹ * (g ((r : ℂ) * circleMap 0 1 θ)).re) * k θ = (g ((r : ℂ) * w)).re := by
  have hf : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => (g ((r : ℂ) * z)).re)
      (Metric.closedBall (0 : ℂ) 1) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have a1 : AnalyticAt ℂ g ((r : ℂ) * x) :=
      hg.analyticAt (Metric.isOpen_ball.mem_nhds (hz_mem_ball h0 h1 hx1))
    have a2 : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) x := analyticAt_const.mul analyticAt_id
    have a3 : AnalyticAt ℂ (fun z : ℂ => g ((r : ℂ) * z)) x :=
      AnalyticAt.comp (g := g) (f := fun z : ℂ => (r : ℂ) * z) (x := x) a1 a2
    exact a3.harmonicAt_re
  have key := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hf hw
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    smul_eq_mul, ← integral_const_mul] at key
  refine Eq.trans ?_ key
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show ((2 * Real.pi)⁻¹ * (g ((r : ℂ) * circleMap 0 1 θ)).re) * k θ =
    (2 * Real.pi)⁻¹ * (poissonKernel 0 w (circleMap 0 1 θ) *
      (g ((r : ℂ) * circleMap 0 1 θ)).re)
  rw [hk θ]
  ring

private lemma hz_disk_measure {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (g w).re) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ (k : ℝ → ℝ) (C : ℝ), Continuous k → (∀ θ, ‖k θ‖ ≤ C) →
        (∀ θ, poissonKernel 0 w (circleMap 0 1 θ) = k θ) → (g w).re = ∫ θ, k θ ∂ρ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    rw [hr]
    show 0 ≤ (n : ℝ) / ((n : ℝ) + 1)
    positivity
  have hr1 : ∀ n, r n < 1 := fun n => by
    rw [hr]
    show (n : ℝ) / ((n : ℝ) + 1) < 1
    rw [div_lt_one (by positivity)]
    linarith
  have hrT : Tendsto r atTop (𝓝 1) := by
    rw [hr]; exact tendsto_natCast_div_add_atTop (1 : ℝ)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ → ℝ, ∀ n θ,
      d n θ = (2 * Real.pi)⁻¹ * (g ((r n : ℂ) * circleMap 0 1 θ)).re := ⟨_, fun _ _ => rfl⟩
  have hdc : ∀ n, Continuous (d n) := fun n => by
    have e : d n = fun θ => (2 * Real.pi)⁻¹ * (g ((r n : ℂ) * circleMap 0 1 θ)).re :=
      funext (hd n)
    rw [e]
    have c1 : Continuous fun θ : ℝ => (r n : ℂ) * circleMap 0 1 θ :=
      continuous_const.mul (continuous_circleMap 0 1)
    exact continuous_const.mul (Complex.continuous_re.comp
      (hg.continuousOn.comp_continuous c1
        fun θ => hz_mem_ball (hr0 n) (hr1 n) (hz_norm_circle θ)))
  have hd0 : ∀ n θ, 0 ≤ d n θ := fun n θ => by
    rw [hd]
    exact mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
      (hpos _ (hz_mem_ball (hr0 n) (hr1 n) (hz_norm_circle θ)))
  have hform : ∀ n, ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ k : ℝ → ℝ,
      (∀ θ, poissonKernel 0 w (circleMap 0 1 θ) = k θ) →
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), d n θ * k θ = (g ((r n : ℂ) * w)).re := by
    intro n w hw k hk
    rw [← hz_disk_formula hg (hr0 n) (hr1 n) hw hk]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show d n θ * k θ = _
    rw [hd]
  have hdi : ∀ n, Integrable (d n) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := fun n =>
    ((hdc n).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmass : ∀ n, ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ))) univ = ENNReal.ofReal (g 0).re := by
    intro n
    have h1 := hform n 0 (Metric.mem_ball_self one_pos) (fun _ => 1) (fun θ => by
      rw [poissonKernel_def]
      simp)
    simp only [mul_one, mul_zero] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hdi n) (ae_of_all _ (hd0 n)), h1]
  have hfin : ∀ n, IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ))) := fun n =>
    ⟨by rw [hmass n]; exact ENNReal.ofReal_lt_top⟩
  let P : ℕ → FiniteMeasure ℝ := fun n =>
    ⟨(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ)), hfin n⟩
  have hP : ∀ n, P n ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ Real.toNNReal (g 0).re ∧
      μ (Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0} := by
    intro n
    show (P n).mass ≤ Real.toNNReal (g 0).re ∧ (P n) (Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0
    refine ⟨?_, ?_⟩
    · apply ENNReal.coe_le_coe.1
      rw [FiniteMeasure.ennreal_mass]
      exact (hmass n).le
    · rw [FiniteMeasure.null_iff_toMeasure_null]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      have he : (Icc (0 : ℝ) (2 * Real.pi))ᶜ ∩ Ioc (0 : ℝ) (2 * Real.pi) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨h1, h2⟩
        exact h1 ⟨h2.1.le, h2.2⟩
      rw [he, measure_empty]
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_isCompact (Real.toNNReal (g 0).re)
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)))
  have hPT : Tendsto P (hyperfilter ℕ : Filter ℕ) (𝓟 {μ : FiniteMeasure ℝ |
      μ.mass ≤ Real.toNNReal (g 0).re ∧ μ (Icc (0 : ℝ) (2 * Real.pi))ᶜ = 0}) :=
    tendsto_principal.2 (Eventually.of_forall hP)
  obtain ⟨ρ, -, hρ⟩ := hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map P) hPT
  have hT : Tendsto P (hyperfilter ℕ : Filter ℕ) (𝓝 ρ) := hρ
  refine ⟨(ρ : Measure ℝ), inferInstance, ?_⟩
  intro w hw k C hkc hkC hk
  have h1 : Tendsto (fun n => ∫ θ, k θ ∂((P n : FiniteMeasure ℝ) : Measure ℝ))
      (hyperfilter ℕ : Filter ℕ) (𝓝 (∫ θ, k θ ∂(ρ : Measure ℝ))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hT)
      (BoundedContinuousFunction.ofNormedAddCommGroup k hkc C hkC)
  have h2 : ∀ n, ∫ θ, k θ ∂((P n : FiniteMeasure ℝ) : Measure ℝ) = (g ((r n : ℂ) * w)).re := by
    intro n
    show ∫ θ, k θ ∂((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ => ENNReal.ofReal (d n θ))) = _
    have hdm : Measurable fun θ : ℝ => ENNReal.ofReal (d n θ) :=
      ENNReal.measurable_ofReal.comp (hdc n).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hdm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← hform n w hw k hk]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show (ENNReal.ofReal (d n θ)).toReal • k θ = d n θ * k θ
    rw [ENNReal.toReal_ofReal (hd0 n θ), smul_eq_mul]
  have h3 : Tendsto (fun n => (r n : ℂ) * w) atTop (𝓝 w) := by
    have h4 : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hrT
    have h5 := h4.mul_const w
    rwa [Complex.ofReal_one, one_mul] at h5
  have h6 : ContinuousAt g w :=
    hg.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw)
  have h7 : Tendsto (fun n => (g ((r n : ℂ) * w)).re) atTop (𝓝 (g w).re) :=
    (Complex.continuous_re.tendsto _).comp (h6.tendsto.comp h3)
  have h8 : Tendsto (fun n => (g ((r n : ℂ) * w)).re) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (g w).re) := h7.mono_left Nat.hyperfilter_le_atTop
  simp only [h2] at h1
  exact tendsto_nhds_unique h8 h1

private lemma hz_angle_rep {Y : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re})
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ∀ η ξ : ℝ, 0 < η →
      (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
        ∫ θ, 2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
          + 2 * ξ * Real.sin θ) ∂ρ := by
  have hg : DifferentiableOn ℂ (fun w : ℂ => Y ((1 + w) / (1 - w))) (Metric.ball (0 : ℂ) 1) := by
    have n1 : DifferentiableOn ℂ (fun w : ℂ => 1 + w) (Metric.ball (0 : ℂ) 1) := by fun_prop
    have n2 : DifferentiableOn ℂ (fun w : ℂ => 1 - w) (Metric.ball (0 : ℂ) 1) := by fun_prop
    have h1 : DifferentiableOn ℂ (fun w : ℂ => (1 + w) / (1 - w)) (Metric.ball (0 : ℂ) 1) :=
      n1.div n2 fun w hw => hz_one_sub_ne hw
    exact hholo.comp h1 fun w hw => hz_cayley_re hw
  obtain ⟨ρ, hρ, hrep⟩ := hz_disk_measure hg fun w hw => hpos _ (hz_cayley_re hw)
  refine ⟨ρ, hρ, fun η ξ hη => ?_⟩
  have hD : ∀ θ : ℝ, 0 < (η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * ξ * Real.sin θ := fun θ => hz_den_pos hη (Real.cos_sq_add_sin_sq θ)
  have h := hrep _ (hz_cayley_mem ξ hη)
    (fun θ => 2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * ξ * Real.sin θ)) ((1 + η ^ 2 + ξ ^ 2) / η)
    (Continuous.div continuous_const
      (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).add
        (continuous_const.add Real.continuous_cos)).add
        (continuous_const.mul Real.continuous_sin)) fun θ => (hD θ).ne')
    (fun θ => by
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (hD θ).le)]
      exact hz_ker_le hη (Real.cos_sq_add_sin_sq θ))
    (fun θ => hz_poissonKernel ξ hη θ)
  exact (congrArg (fun z : ℂ => (Y z).re) (hz_cayley_inv ξ hη)).symm.trans h

/-- Vanishing slope at infinity excludes an atom at `θ ∈ 2πℤ`. -/
private lemma hz_no_atom {Y : ℂ → ℂ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hrep : ∀ η ξ : ℝ, 0 < η → (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
        ∫ θ, 2 * η / ((η ^ 2 + ξ ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
          + 2 * ξ * Real.sin θ) ∂ρ)
    (hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0)) :
    ∀ᵐ θ ∂ρ, Real.cos θ ≠ 1 := by
  have hA : MeasurableSet {θ : ℝ | Real.cos θ = 1} :=
    (isClosed_eq Real.continuous_cos continuous_const).measurableSet
  have hc1 : ∀ θ : ℝ, 0 ≤ 1 - Real.cos θ := fun θ => sub_nonneg.2 (Real.cos_le_one θ)
  have hc2 : ∀ θ : ℝ, 0 ≤ 1 + Real.cos θ := fun θ => by linarith [Real.neg_one_le_cos θ]
  have hden : ∀ η : ℝ, 1 ≤ η → ∀ θ : ℝ,
      2 ≤ η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ) := fun η hη θ => by
    have h1 : 1 ≤ η ^ 2 := one_le_pow₀ hη
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (hc1 θ)]
  have h1 : Tendsto (fun η : ℝ => ∫ θ, 2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ)) ∂ρ)
      atTop (𝓝 (∫ θ, ({θ : ℝ | Real.cos θ = 1}.indicator (fun _ => (1 : ℝ))) θ ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun η => ?_
      have hm : Measurable fun θ : ℝ =>
          2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ)) :=
        measurable_const.div ((measurable_const.mul
          (measurable_const.sub Real.measurable_cos)).add
          (measurable_const.add Real.measurable_cos))
      exact hm.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
      refine ae_of_all _ fun θ => ?_
      have h2 := hden η hη θ
      rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (by linarith)),
        div_le_one (by linarith)]
      exact h2
    · refine ae_of_all _ fun θ => ?_
      by_cases hθ : Real.cos θ = 1
      · rw [Set.indicator_of_mem (show θ ∈ {θ : ℝ | Real.cos θ = 1} from hθ)]
        refine tendsto_const_nhds.congr fun η => ?_
        rw [hθ]; norm_num
      · rw [Set.indicator_of_notMem (show θ ∉ {θ : ℝ | Real.cos θ = 1} from hθ)]
        have h3 : 0 < 1 - Real.cos θ :=
          lt_of_le_of_ne (hc1 θ) fun h => hθ (by linarith)
        refine Tendsto.div_atTop tendsto_const_nhds ?_
        exact tendsto_atTop_add_const_right _ _
          ((tendsto_pow_atTop two_ne_zero).atTop_mul_const h3)
  have h2 : Tendsto (fun η : ℝ => ∫ θ, 2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ)) ∂ρ)
      atTop (𝓝 0) := by
    refine hslope.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have h := hrep η 0 hη
    have e : (η : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = (η : ℂ) := by simp
    rw [e] at h
    rw [h, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show 2 * η / ((η ^ 2 + (0 : ℝ) ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * 0 * Real.sin θ) / η = 2 / (η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ))
    rw [show (η ^ 2 + (0 : ℝ) ^ 2) * (1 - Real.cos θ) + (1 + Real.cos θ)
      + 2 * 0 * Real.sin θ = η ^ 2 * (1 - Real.cos θ) + (1 + Real.cos θ) by ring,
      div_right_comm, mul_div_cancel_right₀ _ hη.ne']
  have h3 := tendsto_nhds_unique h1 h2
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.toReal_eq_zero_iff] at h3
  have h4 : ρ {θ : ℝ | Real.cos θ = 1} = 0 := h3.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  simpa only [ne_eq, not_not] using h4
/-! Real-variable side: identification of the boundary measure. -/

private lemma hz_locFin {μ : Measure ℝ}
    (h : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ⟨{a : ℝ | (2 + x ^ 2)⁻¹ < (1 + a ^ 2)⁻¹}, ?_,
    h.measure_gt_lt_top (by positivity)⟩⟩
  have hc : Continuous fun a : ℝ => (1 + a ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun a => by positivity
  refine (isOpen_lt continuous_const hc).mem_nhds ?_
  show (2 + x ^ 2)⁻¹ < (1 + x ^ 2)⁻¹
  exact inv_strictAnti₀ (by positivity) (by linarith)

private lemma hz_subst (ψ : ℝ → ℝ) (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) =
      ∫ u : ℝ, ψ (ω + t * u) * (1 + u ^ 2)⁻¹ := by
  have h1 : ∫ u : ℝ, ψ (ω + t * u) * (t / (t ^ 2 + (ω + t * u - ω) ^ 2)) =
      |t⁻¹| • ∫ y : ℝ, ψ (ω + y) * (t / (t ^ 2 + (ω + y - ω) ^ 2)) :=
    Measure.integral_comp_mul_left
      (fun y : ℝ => ψ (ω + y) * (t / (t ^ 2 + (ω + y - ω) ^ 2))) t
  have h2 : ∫ y : ℝ, ψ (ω + y) * (t / (t ^ 2 + (ω + y - ω) ^ 2)) =
      ∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) :=
    integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun ξ : ℝ => ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ω
  have h3 : ∫ u : ℝ, ψ (ω + t * u) * (t / (t ^ 2 + (ω + t * u - ω) ^ 2)) =
      t⁻¹ * ∫ u : ℝ, ψ (ω + t * u) * (1 + u ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show ψ (ω + t * u) * (t / (t ^ 2 + (ω + t * u - ω) ^ 2)) =
      t⁻¹ * (ψ (ω + t * u) * (1 + u ^ 2)⁻¹)
    rw [hz_scale ht]; ring
  rw [h3, abs_of_pos (inv_pos.2 ht), smul_eq_mul, h2] at h1
  exact (mul_left_cancel₀ (inv_ne_zero ht.ne') h1).symm

private lemma hz_lorentz (ω : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : ℝ, t / (t ^ 2 + (ξ - ω) ^ 2) = Real.pi ∧
      Integrable (fun ξ : ℝ => t / (t ^ 2 + (ξ - ω) ^ 2)) := by
  have h := hz_subst (fun _ => 1) ω ht
  simp only [one_mul] at h
  rw [integral_univ_inv_one_add_sq] at h
  refine ⟨h, ?_⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact Real.pi_ne_zero h.symm

private lemma hz_tendsto_conv {ψ : ℝ → ℝ} (hψ : Continuous ψ) {B : ℝ}
    (hB : ∀ x, ‖ψ x‖ ≤ B) (ω : ℝ) :
    Tendsto (fun t : ℝ => ∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * ψ ω)) := by
  have hinv : Continuous fun u : ℝ => (1 + u ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u => by positivity
  have h1 : Tendsto (fun t : ℝ => ∫ u : ℝ, ψ (ω + t * u) * (1 + u ^ 2)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ, ψ ω * (1 + u ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => B * (1 + u ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul B) ?_
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous fun u : ℝ => ψ (ω + t * u) := hψ.comp (by fun_prop)
      exact (hc.mul hinv).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun u => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + u ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    · refine ae_of_all _ fun u => ?_
      have h2 : Continuous fun t : ℝ => ψ (ω + t * u) := hψ.comp (by fun_prop)
      have h3 : Tendsto (fun t : ℝ => ψ (ω + t * u)) (𝓝 0) (𝓝 (ψ ω)) :=
        h2.tendsto' 0 _ (by simp)
      exact (h3.mono_left nhdsWithin_le_nhds).mul_const _
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm (ψ ω)] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hz_subst ψ ω (Set.mem_Ioi.1 ht)).symm

private lemma hz_conv_bound {ψ : ℝ → ℝ} (hi : Integrable ψ) {C : ℝ}
    (hC : ∀ ξ : ℝ, ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) ≤ C) (ω : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))‖ ≤
      (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := hz_lorentz ω ht
  have h3 : ∫ ξ : ℝ, ‖ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))‖ ≤
      ∫ ξ : ℝ, (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ξ => norm_nonneg _)
      (((h2.const_mul C).add (hi.norm.const_mul 2)).mul_const _) (ae_of_all _ fun ξ => ?_)
    show ‖ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))‖ ≤
      (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t / (t ^ 2 + (ξ - ω) ^ 2))]
    exact hz_ker_bound2 ht ht1 (norm_nonneg _) (hC ξ)
  have h4 : ∫ ξ : ℝ, (C * (t / (t ^ 2 + (ξ - ω) ^ 2)) + 2 * ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ =
      (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹ := by
    rw [integral_mul_const, integral_add (h2.const_mul C) (hi.norm.const_mul 2),
      integral_const_mul, integral_const_mul, h1]
  exact (norm_integral_le_integral_norm _).trans (h3.trans h4.le)

private lemma hz_prod_integrable {μ : Measure ℝ} [SFinite μ]
    (h : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ => ψ p.1 * (t / (t ^ 2 + (p.1 - p.2) ^ 2)))
      ((volume : Measure ℝ).prod μ) := by
  have hc : Continuous fun ξ : ℝ => ‖ψ ξ‖ * (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) :=
    hψ.norm.mul (by fun_prop)
  have hsc : HasCompactSupport fun ξ : ℝ => ‖ψ ξ‖ * (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) :=
    HasCompactSupport.mul_right (f := fun ξ : ℝ => ‖ψ ξ‖)
      (f' := fun ξ : ℝ => t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t) hs.norm
  have hb : Integrable (fun ξ : ℝ => ‖ψ ξ‖ * (t⁻¹ * (1 + 2 * ξ ^ 2) + 2 * t)) volume :=
    hc.integrable_of_hasCompactSupport hsc
  refine (hb.mul_prod h).mono' ?_ (ae_of_all _ fun p => ?_)
  · have hk : Continuous fun p : ℝ × ℝ => t / (t ^ 2 + (p.1 - p.2) ^ 2) :=
      continuous_const.div (by fun_prop) fun p => by positivity
    exact ((hψ.comp continuous_fst).mul hk).aestronglyMeasurable
  · show ‖ψ p.1 * (t / (t ^ 2 + (p.1 - p.2) ^ 2))‖ ≤
      ‖ψ p.1‖ * (t⁻¹ * (1 + 2 * p.1 ^ 2) + 2 * t) * (1 + p.2 ^ 2)⁻¹
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t / (t ^ 2 + (p.1 - p.2) ^ 2)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz_ker_bound ht) (norm_nonneg _)

private lemma hz_ext_cont {Y : ℂ → ℂ} (hcont : ContinuousOn Y {s : ℂ | 0 ≤ s.re}) :
    Continuous fun p : ℝ × ℝ => (Y (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ))).re := by
  have h1 : Continuous fun p : ℝ × ℝ => ((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  refine Complex.continuous_re.comp (hcont.comp_continuous h1 fun p => ?_)
  show 0 ≤ (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ)).re
  have h2 : (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ)).re = max p.1 0 := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  rw [h2]
  exact le_max_right _ _

private lemma hz_ext_zero {Y : ℂ → ℂ} (ξ : ℝ) :
    (Y (((max (0 : ℝ) 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re =
      (Y (-Complex.I * (ξ : ℂ))).re := by
  rw [max_self, Complex.ofReal_zero, zero_sub, neg_mul]

private lemma hz_identify {Y : ℂ → ℂ} (hcont : ContinuousOn Y {s : ℂ | 0 ≤ s.re})
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hint : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ)
    (hrep : ∀ η ξ : ℝ, 0 < η → (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
      (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + (ξ - ω) ^ 2)) ∂μ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∫ ω, ψ ω ∂μ = ∫ ξ : ℝ, ψ ξ * (Y (-Complex.I * (ξ : ℂ))).re := by
  have hU := hz_ext_cont hcont
  -- left side of Fubini: continuous up to `t = 0`
  have hL : Continuous fun t : ℝ =>
      ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re := by
    have h0 : Continuous fun p : ℝ × ℝ =>
        ψ p.2 * (Y (((max p.1 0 : ℝ) : ℂ) - Complex.I * (p.2 : ℂ))).re :=
      (hψ.comp continuous_snd).mul hU
    have h1 : Continuous (Function.uncurry fun (t ξ : ℝ) =>
        ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re) := h0
    have hK : IsCompact (tsupport ψ) := hs
    have h2 := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure ℝ)) h1 hK
    have h3 : (fun t : ℝ =>
        ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re) =
        fun t : ℝ => ∫ ξ in tsupport ψ,
          ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re := by
      funext t
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hξ, zero_mul]
    rw [h3]
    exact h2
  have hL0 : Tendsto (fun t : ℝ =>
      ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ξ : ℝ, ψ ξ * (Y (-Complex.I * (ξ : ℂ))).re)) := by
    have h1 := (hL.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [hz_ext_zero] at h1
    exact h1
  -- right side of Fubini: approximate identity
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hψ
  have hc2 : Continuous fun ξ : ℝ => ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) := hψ.norm.mul (by fun_prop)
  have hs2 : HasCompactSupport fun ξ : ℝ => ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) :=
    HasCompactSupport.mul_right (f := fun ξ : ℝ => ‖ψ ξ‖)
      (f' := fun ξ : ℝ => 1 + 2 * ξ ^ 2) hs.norm
  obtain ⟨C, hC⟩ := hs2.exists_bound_of_continuous hc2
  have hC' : ∀ ξ : ℝ, ‖ψ ξ‖ * (1 + 2 * ξ ^ 2) ≤ C := fun ξ =>
    (Real.le_norm_self _).trans (hC ξ)
  have hi : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hs
  have hR : Tendsto (fun t : ℝ =>
      ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ω, Real.pi * ψ ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω : ℝ => (C * Real.pi + 2 * ∫ ξ : ℝ, ‖ψ ξ‖) * (1 + ω ^ 2)⁻¹) ?_ ?_
      (hint.const_mul _) (ae_of_all _ fun ω => hz_tendsto_conv hψ hB ω)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hz_prod_integrable hint hψ hs (Set.mem_Ioi.1 ht)).integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact ae_of_all _ fun ω => hz_conv_bound hi hC' ω ht.1 ht.2
  have hR' := hR.const_mul (1 / Real.pi)
  have heq : (fun t : ℝ =>
      (1 / Real.pi) * ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ => ∫ ξ : ℝ, ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.1 ht
    have hsw : ∫ ξ : ℝ, (∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ) =
        ∫ ω, (∫ ξ : ℝ, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2))) ∂μ :=
      integral_integral_swap (f := fun ξ ω : ℝ => ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)))
        (hz_prod_integrable hint hψ hs ht0)
    rw [← hsw, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    show (1 / Real.pi) * (∫ ω, ψ ξ * (t / (t ^ 2 + (ξ - ω) ^ 2)) ∂μ) =
      ψ ξ * (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ξ : ℂ))).re
    rw [max_eq_left ht0.le, hrep t ξ ht0, integral_const_mul]
    ring
  have h := tendsto_nhds_unique (hR'.congr' heq) hL0
  rw [integral_const_mul, ← mul_assoc, one_div_mul_cancel Real.pi_ne_zero, one_mul] at h
  exact h

/-- General Herglotz–Poisson measure representation on the open right half-plane `ℂ₊` when the
linear slope at infinity vanishes (`Re Y(η) / η → 0`). -/
theorem herglotz_halfPlane_measure {Y : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re})
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re)
    (hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0)) :
    ∃ μ : Measure ℝ,
      Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ ∧
      ∀ (η ξ : ℝ), 0 < η →
        (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
          (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + (ξ - ω) ^ 2)) ∂μ := by
  obtain ⟨ρ, hρ, hrep⟩ := hz_angle_rep hholo hpos
  have hna := hz_no_atom hrep hslope
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, ∀ θ, W θ = -Real.sin θ / (1 - Real.cos θ) :=
    ⟨_, fun _ => rfl⟩
  have hWm : Measurable W := by
    have e : W = fun θ => -Real.sin θ / (1 - Real.cos θ) := funext hW
    rw [e]
    exact Real.measurable_sin.neg.div (measurable_const.sub Real.measurable_cos)
  have hq : ∀ x : ℝ, 0 ≤ 1 + x ^ 2 := fun x => by positivity
  have hqm : Measurable fun x : ℝ => 1 + x ^ 2 := by fun_prop
  have hdm : Measurable fun x : ℝ => ENNReal.ofReal (1 + x ^ 2) :=
    ENNReal.measurable_ofReal.comp hqm
  haveI : IsFiniteMeasure (Measure.map W ρ) := Measure.isFiniteMeasure_map ρ W
  refine ⟨ENNReal.ofReal Real.pi •
    (Measure.map W ρ).withDensity (fun x : ℝ => ENNReal.ofReal (1 + x ^ 2)), ?_, ?_⟩
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_withDensity_iff_integrable_smul' hdm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_const (1 : ℝ)).congr (ae_of_all _ fun x => ?_)
    show (1 : ℝ) = (ENNReal.ofReal (1 + x ^ 2)).toReal • (1 + x ^ 2)⁻¹
    rw [ENNReal.toReal_ofReal (hq x), smul_eq_mul, mul_inv_cancel₀ (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]
  · intro η ξ hη
    have hkn : Measurable fun x : ℝ => η ^ 2 + (ξ - x) ^ 2 := by fun_prop
    have hkm : Measurable fun x : ℝ =>
        (ENNReal.ofReal (1 + x ^ 2)).toReal • (η / (η ^ 2 + (ξ - x) ^ 2)) :=
      hdm.ennreal_toReal.smul (measurable_const.div hkn)
    rw [integral_smul_measure, ENNReal.toReal_ofReal Real.pi_nonneg,
      integral_withDensity_eq_integral_toReal_smul hdm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_map hWm.aemeasurable hkm.aestronglyMeasurable, smul_eq_mul, ← mul_assoc,
      one_div_mul_cancel Real.pi_ne_zero, one_mul, hrep η ξ hη]
    refine integral_congr_ae ?_
    filter_upwards [hna] with θ hθ
    rw [ENNReal.toReal_ofReal (hq _), smul_eq_mul, hW θ]
    exact hz_ker_half (Real.cos_sq_add_sin_sq θ) hθ

/-- Half-plane Poisson integral representation when `Y` is holomorphic on `ℂ₊`, continuous on
`overline(ℂ₊)`, has nonnegative real part on `ℂ₊`, and has vanishing linear slope `Re Y(η)/η → 0`. -/
theorem herglotz_halfPlane_poisson_continuous {Y : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re})
    (hcont : ContinuousOn Y {s : ℂ | 0 ≤ s.re})
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re)
    (hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0))
    {η ξ : ℝ} (hη : 0 < η) :
    Integrable (fun ω : ℝ => (η / (η ^ 2 + (ξ - ω) ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re) volume ∧
    (Y ((η : ℂ) - Complex.I * (ξ : ℂ))).re =
      lorentzAvgTwoSided η ξ (fun ω => (Y (-Complex.I * (ω : ℂ))).re) := by
  obtain ⟨μ, hint, hrep⟩ := herglotz_halfPlane_measure hholo hpos hslope
  haveI := hz_locFin hint
  have hU := hz_ext_cont hcont
  have hhc : Continuous fun ω : ℝ => (Y (-Complex.I * (ω : ℂ))).re := by
    have h1 := hU.comp (continuous_const.prodMk continuous_id : Continuous fun ω : ℝ => ((0 : ℝ), ω))
    exact h1.congr fun ω => hz_ext_zero ω
  have hh0 : ∀ ω : ℝ, 0 ≤ (Y (-Complex.I * (ω : ℂ))).re := by
    intro ω
    have h1 := hU.comp (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t, ω))
    have h2 : Tendsto (fun t : ℝ => (Y (((max t 0 : ℝ) : ℂ) - Complex.I * (ω : ℂ))).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (Y (-Complex.I * (ω : ℂ))).re) :=
      (h1.tendsto' 0 _ (hz_ext_zero ω)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.1 ht
    apply hpos
    rw [max_eq_left ht0.le, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    linarith
  have hdm : Measurable fun ω : ℝ => ENNReal.ofReal (Y (-Complex.I * (ω : ℂ))).re :=
    ENNReal.measurable_ofReal.comp hhc.measurable
  have hlt : ∀ᵐ ω : ℝ, ENNReal.ofReal (Y (-Complex.I * (ω : ℂ))).re < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  haveI : IsLocallyFiniteMeasure ((volume : Measure ℝ).withDensity
      fun ω : ℝ => ENNReal.ofReal (Y (-Complex.I * (ω : ℂ))).re) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hhc
  have hμ : μ = (volume : Measure ℝ).withDensity
      fun ω : ℝ => ENNReal.ofReal (Y (-Complex.I * (ω : ℂ))).re := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have h1 := hz_identify hcont hint hrep (ψ := fun x => f x) f.continuous f.hasCompactSupport
    rw [integral_withDensity_eq_integral_toReal_smul hdm hlt]
    refine h1.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    show f ω * (Y (-Complex.I * (ω : ℂ))).re =
      (ENNReal.ofReal (Y (-Complex.I * (ω : ℂ))).re).toReal • f ω
    rw [ENNReal.toReal_ofReal (hh0 ω), smul_eq_mul, mul_comm]
  have hfun : (fun ω : ℝ => (ENNReal.ofReal (Y (-Complex.I * (ω : ℂ))).re).toReal •
      (η / (η ^ 2 + (ξ - ω) ^ 2))) =
      fun ω : ℝ => (η / (η ^ 2 + (ξ - ω) ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re := by
    funext ω
    rw [ENNReal.toReal_ofReal (hh0 ω), smul_eq_mul, mul_comm]
  have hK : Integrable (fun ω : ℝ => η / (η ^ 2 + (ξ - ω) ^ 2)) μ := by
    have hc : Continuous fun ω : ℝ => η / (η ^ 2 + (ξ - ω) ^ 2) :=
      continuous_const.div (by fun_prop) fun ω => by positivity
    refine (hint.const_mul (η⁻¹ * (1 + 2 * ξ ^ 2) + 2 * η)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ η / (η ^ 2 + (ξ - ω) ^ 2))]
    exact hz_ker_bound hη
  refine ⟨?_, ?_⟩
  · rw [hμ, integrable_withDensity_iff_integrable_smul' hdm hlt, hfun] at hK
    exact hK
  · have h1 := hrep η ξ hη
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hdm hlt, hfun] at h1
    exact h1

/-- One-sided Lorentzian folding for conjugate-symmetric (`Y(s̄) = Y(s)̄`) positive-real functions. -/
theorem herglotz_halfPlane_poisson_even {Y : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ Y {s : ℂ | 0 < s.re})
    (hcont : ContinuousOn Y {s : ℂ | 0 ≤ s.re})
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re)
    (hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0))
    (heven : ∀ ω : ℝ, (Y (-Complex.I * ((-ω : ℝ) : ℂ))).re = (Y (-Complex.I * (ω : ℂ))).re)
    {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re)
      (Ioi (0 : ℝ)) volume ∧
    (Y (η : ℂ)).re = lorentzAvg η (fun ω => (Y (-Complex.I * (ω : ℂ))).re) := by
  obtain ⟨h1, h2⟩ := herglotz_halfPlane_poisson_continuous hholo hcont hpos hslope
    (ξ := 0) hη
  have e1 : (η : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = (η : ℂ) := by simp
  have e2 : ∀ ω : ℝ, (0 - ω) ^ 2 = ω ^ 2 := fun ω => by ring
  unfold lorentzAvgTwoSided at h2
  rw [e1] at h2
  simp only [e2] at h1 h2
  refine ⟨h1.integrableOn, ?_⟩
  have habs : ∀ ω : ℝ, (η / (η ^ 2 + |ω| ^ 2)) * (Y (-Complex.I * ((|ω| : ℝ) : ℂ))).re =
      (η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re := by
    intro ω
    rw [sq_abs]
    rcases le_total 0 ω with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven ω]
  have h3 : ∫ ω : ℝ, (η / (η ^ 2 + |ω| ^ 2)) * (Y (-Complex.I * ((|ω| : ℝ) : ℂ))).re =
      2 * ∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re :=
    integral_comp_abs
      (f := fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re)
  simp only [habs] at h3
  show (Y (η : ℂ)).re = (2 / Real.pi) *
    ∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re
  rw [h2, h3]
  ring

/-- Elementary finite-band box bound: the unweighted average over `[ω₁, ω₂]` is bounded by
`π` times the two-sided Lorentzian average centered at `ω₀ = (ω₁ + ω₂)/2` with half-width
`Δ = (ω₂ - ω₁)/2`. -/
theorem lorentz_box_bound_interval {F : ℝ → ℝ} {ω₁ ω₂ : ℝ} (hω : ω₁ < ω₂)
    (hF_nonneg : ∀ ω : ℝ, 0 ≤ F ω)
    (hF_int : Integrable (fun ω : ℝ =>
      (((ω₂ - ω₁) / 2) / (((ω₂ - ω₁) / 2) ^ 2 + ((ω₁ + ω₂) / 2 - ω) ^ 2)) * F ω) volume) :
    (1 / (ω₂ - ω₁)) * ∫ ω in ω₁..ω₂, F ω ≤
      Real.pi * lorentzAvgTwoSided ((ω₂ - ω₁) / 2) ((ω₁ + ω₂) / 2) F := by
  have hω' : 0 < ω₂ - ω₁ := sub_pos.2 hω
  have hK : ∀ ω : ℝ, 0 ≤
      (((ω₂ - ω₁) / 2) / (((ω₂ - ω₁) / 2) ^ 2 + ((ω₁ + ω₂) / 2 - ω) ^ 2)) * F ω := fun ω =>
    mul_nonneg (by positivity) (hF_nonneg ω)
  unfold lorentzAvgTwoSided
  rw [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul,
    intervalIntegral.integral_of_le hω.le, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc ω₁ ω₂) hF_int (ae_of_all _ hK))
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (one_div_nonneg.2 hω'.le) (hF_nonneg ω))
    hF_int.integrableOn (ae_restrict_of_forall_mem measurableSet_Ioc fun ω h => ?_)
  exact mul_le_mul_of_nonneg_right (hz_box hω h.1.le h.2) (hF_nonneg ω)

/-- One-sided box bound `(1/Ω) ∫_0^Ω F(ω) dω ≤ π * lorentzAvg Ω F` for nonnegative `F`. -/
theorem lorentz_box_bound_oneSided {F : ℝ → ℝ} {Ω : ℝ} (hΩ : 0 < Ω)
    (hF_nonneg : ∀ ω : ℝ, 0 ≤ F ω)
    (hF_int : IntegrableOn (fun ω : ℝ => (Ω / (Ω ^ 2 + ω ^ 2)) * F ω) (Ioi (0 : ℝ)) volume) :
    cesaroAvg Ω F ≤ Real.pi * lorentzAvg Ω F := by
  have hK : ∀ ω : ℝ, 0 ≤ 2 * ((Ω / (Ω ^ 2 + ω ^ 2)) * F ω) := fun ω =>
    mul_nonneg zero_le_two (mul_nonneg (by positivity) (hF_nonneg ω))
  have hI : IntegrableOn (fun ω : ℝ => 2 * ((Ω / (Ω ^ 2 + ω ^ 2)) * F ω)) (Ioi (0 : ℝ))
      volume := Integrable.const_mul hF_int 2
  have hr : Real.pi * lorentzAvg Ω F =
      ∫ ω in Ioi (0 : ℝ), 2 * ((Ω / (Ω ^ 2 + ω ^ 2)) * F ω) := by
    unfold lorentzAvg
    rw [integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [hr]
  unfold cesaroAvg
  rw [intervalIntegral.integral_of_le hΩ.le, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (s := Ioc (0 : ℝ) Ω) hI (ae_of_all _ hK)
    (Eventually.of_forall Ioc_subset_Ioi_self))
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (one_div_nonneg.2 hΩ.le) (hF_nonneg ω))
    (hI.mono_set Ioc_subset_Ioi_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ω h => ?_)
  show 1 / Ω * F ω ≤ 2 * ((Ω / (Ω ^ 2 + ω ^ 2)) * F ω)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hz_box2 hΩ h.1.le h.2) (hF_nonneg ω)

end WaveAmp
