-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.Tauberian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Theorem 5(a)–(b): 3D Heat-Kernel Amplification Law, Subdomain Propagation, and Topographic Scaling

Proves parts (a) and (b) of Theorem 5 (`thm:3d`):
- Exact Gaussian/Gamma flat half-space benchmark integral for `d ∈ {1, 2, 3}`.
- **Theorem 5(a):** Exact Gaussian-band and direction-averaged heat-kernel upper bound (2.31),
  exact equality whenever `μ_other = 0` (no trapped/guided/singular modes), and the paper's
  piecewise-constant face-adjacency propagation lemma showing that vanishing on an exterior
  subdomain forces `u = 0` across every connected subdomain.
- **Theorem 5(b):** Wide-band topographic and `c^{-d}` scaling law (2.32) via our Lean-proved
  Karamata Tauberian theorem (`karamata_laplace_tauberian`) over the cited Mosco/Davies blow-up
  input (`ConeBlowupData`), together with the exact ridge (`π / θ`), 3D conical peak
  (`2π / Θ_peak`), and `c^{-d}` specializations.
- Concrete flat half-space witness verifying joint consistency of `HeatKernelSpectralData` and
  `ConeBlowupData`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

private lemma hemisphereArea_pos {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3) :
    0 < hemisphereArea d := by
  rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]

private lemma flatHeatKernel_pos {d : ℕ} {ρ₀ c₀ t : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (ht : 0 < t) :
    0 < flatHeatKernel d ρ₀ c₀ t := by
  unfold flatHeatKernel
  have hbase : 0 < 4 * Real.pi * c₀ ^ 2 * t := by positivity
  exact div_pos two_pos (mul_pos hρ₀ (Real.rpow_pos_of_pos hbase _))

private lemma coneHeatKernel_pos {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x t : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) (ht : 0 < t) :
    0 < coneHeatKernel d Θ_loc ρ_x c_x t := by
  unfold coneHeatKernel
  have h1 : 0 < hemisphereArea d / Θ_loc := div_pos (hemisphereArea_pos hd) hΘ
  have hbase : 0 < 4 * Real.pi * c_x ^ 2 * t := by positivity
  exact mul_pos h1 (div_pos two_pos (mul_pos hρ (Real.rpow_pos_of_pos hbase _)))

private lemma integral_gaussian_Ioi_dim1 {t : ℝ} :
    ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) = Real.sqrt (Real.pi / t) / 2 := by
  have hfull : ∫ ω : ℝ, Real.exp (-t * ω ^ 2) = Real.sqrt (Real.pi / t) := integral_gaussian t
  have habs := integral_comp_abs (f := fun ω : ℝ => Real.exp (-t * ω ^ 2))
  simp only [sq_abs] at habs
  linarith

private lemma tendsto_exp_neg_mul_sq_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ω : ℝ => Real.exp (-t * ω ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun ω : ℝ => ω ^ 2) atTop atTop :=
    tendsto_pow_atTop (α := ℝ) two_ne_zero
  have hmul : Tendsto (fun ω : ℝ => -t * ω ^ 2) atTop atBot :=
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ht) hsq)
  exact Real.tendsto_exp_atBot.comp hmul

private lemma tendsto_mul_exp_neg_mul_sq_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ω : ℝ => ω * Real.exp (-t * ω ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun ω : ℝ => t⁻¹ * ω⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul t⁻¹
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun ω hω => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  have h1 : t * ω ^ 2 ≤ Real.exp (t * ω ^ 2) := by
    have := Real.add_one_le_exp (t * ω ^ 2)
    linarith
  have h2 : Real.exp (-t * ω ^ 2) ≤ (t * ω ^ 2)⁻¹ := by
    rw [show -t * ω ^ 2 = -(t * ω ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) h1
  calc ω * Real.exp (-t * ω ^ 2)
      ≤ ω * (t * ω ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 hω.le
    _ = t⁻¹ * ω⁻¹ := by
        have ht0 := ht.ne'
        have hω0 := hω.ne'
        field_simp

private lemma integrableOn_mul_exp_neg_mul_sq {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun ω : ℝ => ω * Real.exp (-t * ω ^ 2)) (Ioi (0 : ℝ)) volume := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hdom : IntegrableOn (fun ω : ℝ => (2 / t) * Real.exp (-(t / 2) * ω ^ 2) +
      Real.exp (-t * ω ^ 2)) (Ioi (0 : ℝ)) volume :=
    ((integrable_exp_neg_mul_sq hhalf).const_mul (2 / t)).integrableOn.add
      (integrable_exp_neg_mul_sq ht).integrableOn
  refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => ?_)
  have hω0 : 0 < ω := hω
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : ω ≤ ω ^ 2 + 1 := by nlinarith [sq_nonneg (ω - 1)]
  have hquad : (t / 2) * ω ^ 2 ≤ Real.exp ((t / 2) * ω ^ 2) := by
    have := Real.add_one_le_exp ((t / 2) * ω ^ 2)
    linarith
  have hsq : ω ^ 2 * Real.exp (-t * ω ^ 2) ≤ (2 / t) * Real.exp (-(t / 2) * ω ^ 2) := by
    have he : Real.exp (-t * ω ^ 2) =
        Real.exp (-(t / 2) * ω ^ 2) * (Real.exp ((t / 2) * ω ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    rw [he]
    have hinv : (Real.exp ((t / 2) * ω ^ 2))⁻¹ ≤ ((t / 2) * ω ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hquad
    calc ω ^ 2 * (Real.exp (-(t / 2) * ω ^ 2) * (Real.exp ((t / 2) * ω ^ 2))⁻¹)
        ≤ ω ^ 2 * (Real.exp (-(t / 2) * ω ^ 2) * ((t / 2) * ω ^ 2)⁻¹) := by
          gcongr
      _ = (2 / t) * Real.exp (-(t / 2) * ω ^ 2) := by
          have ht0 := ht.ne'
          have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0.ne'
          field_simp
  calc ω * Real.exp (-t * ω ^ 2)
      ≤ (ω ^ 2 + 1) * Real.exp (-t * ω ^ 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = ω ^ 2 * Real.exp (-t * ω ^ 2) + Real.exp (-t * ω ^ 2) := by ring
    _ ≤ (2 / t) * Real.exp (-(t / 2) * ω ^ 2) + Real.exp (-t * ω ^ 2) := by linarith

private lemma integrableOn_sq_exp_neg_mul_sq {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun ω : ℝ => ω ^ 2 * Real.exp (-t * ω ^ 2)) (Ioi (0 : ℝ)) volume := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hdom : IntegrableOn (fun ω : ℝ => (2 / t) * Real.exp (-(t / 2) * ω ^ 2))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_exp_neg_mul_sq hhalf).const_mul (2 / t)).integrableOn
  refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => ?_)
  have hω0 : 0 < ω := hω
  rw [Real.norm_of_nonneg (by positivity)]
  have hquad : (t / 2) * ω ^ 2 ≤ Real.exp ((t / 2) * ω ^ 2) := by
    have := Real.add_one_le_exp ((t / 2) * ω ^ 2)
    linarith
  have he : Real.exp (-t * ω ^ 2) =
      Real.exp (-(t / 2) * ω ^ 2) * (Real.exp ((t / 2) * ω ^ 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [he]
  have hinv : (Real.exp ((t / 2) * ω ^ 2))⁻¹ ≤ ((t / 2) * ω ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hquad
  calc ω ^ 2 * (Real.exp (-(t / 2) * ω ^ 2) * (Real.exp ((t / 2) * ω ^ 2))⁻¹)
      ≤ ω ^ 2 * (Real.exp (-(t / 2) * ω ^ 2) * ((t / 2) * ω ^ 2)⁻¹) := by gcongr
    _ = (2 / t) * Real.exp (-(t / 2) * ω ^ 2) := by
        have ht0 := ht.ne'
        have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0.ne'
        field_simp

private lemma integral_gaussian_Ioi_dim2 {t : ℝ} (ht : 0 < t) :
    ∫ ω in Ioi (0 : ℝ), ω * Real.exp (-t * ω ^ 2) = 1 / (2 * t) := by
  let F : ℝ → ℝ := fun ω => -(2 * t)⁻¹ * Real.exp (-t * ω ^ 2)
  have hderiv : ∀ ω ∈ Ici (0 : ℝ), HasDerivAt F (ω * Real.exp (-t * ω ^ 2)) ω := by
    intro ω _
    have h1 : HasDerivAt (fun x : ℝ => -t * x ^ 2) (-t * (2 * ω)) ω := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 ω).const_mul (-t))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-t * x ^ 2))
        (Real.exp (-t * ω ^ 2) * (-t * (2 * ω))) ω := h1.exp
    have h3 := h2.const_mul (-(2 * t)⁻¹)
    convert h3 using 1
    have ht0 := ht.ne'
    field_simp
  have htend : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul_sq_atTop ht).const_mul (-(2 * t)⁻¹)
    simpa [F] using h
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_mul_sq ht)
    htend
  rw [hval]
  simp [F, one_div]

private lemma integral_gaussian_Ioi_dim3 {t : ℝ} (ht : 0 < t) :
    ∫ ω in Ioi (0 : ℝ), ω ^ 2 * Real.exp (-t * ω ^ 2) = Real.sqrt (Real.pi / t) / (4 * t) := by
  let F : ℝ → ℝ := fun ω => -(2 * t)⁻¹ * (ω * Real.exp (-t * ω ^ 2))
  have hderiv : ∀ ω ∈ Ici (0 : ℝ),
      HasDerivAt F (ω ^ 2 * Real.exp (-t * ω ^ 2) - (2 * t)⁻¹ * Real.exp (-t * ω ^ 2)) ω := by
    intro ω _
    have h1 : HasDerivAt (fun x : ℝ => -t * x ^ 2) (-t * (2 * ω)) ω := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 ω).const_mul (-t))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-t * x ^ 2))
        (Real.exp (-t * ω ^ 2) * (-t * (2 * ω))) ω := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => x * Real.exp (-t * x ^ 2))
        (1 * Real.exp (-t * ω ^ 2) + ω * (Real.exp (-t * ω ^ 2) * (-t * (2 * ω)))) ω :=
      (hasDerivAt_id ω).mul h2
    have h4 := h3.const_mul (-(2 * t)⁻¹)
    convert h4 using 1
    have ht0 := ht.ne'
    field_simp
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_mul_exp_neg_mul_sq_atTop ht).const_mul (-(2 * t)⁻¹)
    simpa [F] using h
  have hint : IntegrableOn
      (fun ω : ℝ => ω ^ 2 * Real.exp (-t * ω ^ 2) - (2 * t)⁻¹ * Real.exp (-t * ω ^ 2))
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_sq_exp_neg_mul_sq ht).sub
      ((integrable_exp_neg_mul_sq ht).const_mul (2 * t)⁻¹).integrableOn
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hval
  have hsub : ∫ ω in Ioi (0 : ℝ),
        (ω ^ 2 * Real.exp (-t * ω ^ 2) - (2 * t)⁻¹ * Real.exp (-t * ω ^ 2)) =
      (∫ ω in Ioi (0 : ℝ), ω ^ 2 * Real.exp (-t * ω ^ 2)) -
        (2 * t)⁻¹ * ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) := by
    rw [integral_sub (integrableOn_sq_exp_neg_mul_sq ht)
      ((integrable_exp_neg_mul_sq ht).const_mul (2 * t)⁻¹).integrableOn, integral_const_mul]
  rw [hsub, integral_gaussian_Ioi_dim1] at hval
  have h1 : ∫ ω in Ioi (0 : ℝ), ω ^ 2 * Real.exp (-t * ω ^ 2) =
      (2 * t)⁻¹ * (Real.sqrt (Real.pi / t) / 2) := by linarith
  rw [h1]
  have ht0 := ht.ne'
  field_simp
  ring

private lemma gaussian_integral_Ioi_pos {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {t : ℝ} (ht : 0 < t) :
    0 < ∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) := by
  rcases hd with rfl | rfl | rfl
  · simp only [Nat.sub_self, pow_zero, one_mul, integral_gaussian_Ioi_dim1]
    have : 0 < Real.pi / t := div_pos Real.pi_pos ht
    positivity
  · simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one, integral_gaussian_Ioi_dim2 ht]
    positivity
  · simp only [show (3 : ℕ) - 1 = 2 by rfl, integral_gaussian_Ioi_dim3 ht]
    have : 0 < Real.pi / t := div_pos Real.pi_pos ht
    positivity

private lemma integrableOn_pow_exp_neg_mul_sq {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun ω : ℝ => Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * 1) (Ioi (0 : ℝ)) volume := by
  rcases hd with rfl | rfl | rfl
  · simpa using (integrable_exp_neg_mul_sq ht).integrableOn
  · refine (integrableOn_mul_exp_neg_mul_sq ht).congr_fun (fun ω _ => by ring) measurableSet_Ioi
  · refine (integrableOn_sq_exp_neg_mul_sq ht).congr_fun (fun ω _ => by ring) measurableSet_Ioi

/-- Exact flat half-space benchmark Gaussian integral for `d ∈ {1, 2, 3}`:
`(4 |S^{d-1}_+| / ((2π)^d ρ₀ c₀^d)) ∫_0^∞ ω^{d-1} e^{-t ω²} dω = 2 / (ρ₀ (4π c₀² t)^{d/2})`. -/
theorem flatHeatKernel_eq_gaussian_integral {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ t : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (ht : 0 < t) :
    (4 * hemisphereArea d / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
      (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2)) =
    flatHeatKernel d ρ₀ c₀ t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase : 0 < 4 * Real.pi * c₀ ^ 2 * t := by positivity
  unfold flatHeatKernel
  rcases hd with rfl | rfl | rfl
  · simp only [hemisphereArea, Nat.sub_self, pow_zero, one_mul, pow_one,
      integral_gaussian_Ioi_dim1, Nat.cast_one]
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_base : Real.sqrt (4 * Real.pi * c₀ ^ 2 * t) =
        2 * c₀ * Real.sqrt Real.pi * Real.sqrt t := by
      have h1 : 4 * Real.pi * c₀ ^ 2 * t = (2 * c₀) ^ 2 * (Real.pi * t) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul hpi.le]
      ring
    rw [hsqrt_base, Real.sqrt_div hpi.le]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have hρ0 := hρ₀.ne'
    have hc0 := hc₀.ne'
    have hpi0 := hpi.ne'
    field_simp
    nlinarith [hsqpi]
  · simp only [hemisphereArea, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
      integral_gaussian_Ioi_dim2 ht, Nat.cast_ofNat]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hρ0 := hρ₀.ne'
    have hc0 := hc₀.ne'
    have ht0 := ht.ne'
    have hpi0 := hpi.ne'
    field_simp
    ring
  · simp only [hemisphereArea, show (3 : ℕ) - 1 = 2 by rfl,
      integral_gaussian_Ioi_dim3 ht, Nat.cast_ofNat]
    have hrpow : (4 * Real.pi * c₀ ^ 2 * t) ^ ((3 : ℝ) / 2) =
        (4 * Real.pi * c₀ ^ 2 * t) * Real.sqrt (4 * Real.pi * c₀ ^ 2 * t) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hbase, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hsqrt_base : Real.sqrt (4 * Real.pi * c₀ ^ 2 * t) =
        2 * c₀ * Real.sqrt Real.pi * Real.sqrt t := by
      have h1 : 4 * Real.pi * c₀ ^ 2 * t = (2 * c₀) ^ 2 * (Real.pi * t) := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul hpi.le]
      ring
    rw [hrpow, hsqrt_base, Real.sqrt_div hpi.le]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have hρ0 := hρ₀.ne'
    have hc0 := hc₀.ne'
    have ht0 := ht.ne'
    have hpi0 := hpi.ne'
    field_simp
    nlinarith [hsqpi, mul_self_nonneg (Real.sqrt Real.pi),
      show Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi ^ 3 by
        calc Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt Real.pi
            = Real.pi ^ 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
          _ = Real.pi ^ 2 * Real.pi := by rw [hsqpi]
          _ = Real.pi ^ 3 := by ring]

/-- **Theorem 5(a) (Exact heat-kernel bound and equality):**
For `d ∈ {1, 2, 3}`, any `HeatKernelSpectralData d` `S`, and every `t > 0`:
1. The Gaussian-band and direction-averaged squared amplification is bounded above by
   `K_t(x, x) / K_t^{flat}(0, 0)`.
2. Exact equality holds whenever `S.μ_other (Ici 0) = 0` (no trapped/guided/singular spectrum at `x`). -/
theorem theorem_3d_part_a {d : ℕ} (S : HeatKernelSpectralData d) {t : ℝ} (ht : 0 < t) :
    ((∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) * S.ampSqDir ω) /
      (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2))) ≤
      S.K t / flatHeatKernel d S.ρ₀ S.c₀ t ∧
    (S.μ_other (Ici (0 : ℝ)) = 0 →
      ((∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) * S.ampSqDir ω) /
        (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2))) =
        S.K t / flatHeatKernel d S.ρ₀ S.c₀ t) := by
  have hspec := S.hspectral t ht
  set Cd := 4 * hemisphereArea d / ((2 * Real.pi) ^ d * S.ρ₀ * S.c₀ ^ d)
  have hCd : 0 < Cd := by
    have hha := hemisphereArea_pos S.hd
    have hρ := S.hρ₀
    have hc := S.hc₀
    have hpi := Real.pi_pos
    positivity
  have hflat : Cd * (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2)) =
      flatHeatKernel d S.ρ₀ S.c₀ t :=
    flatHeatKernel_eq_gaussian_integral S.hd S.hρ₀ S.hc₀ ht
  have hGpos : 0 < ∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) :=
    gaussian_integral_Ioi_pos S.hd ht
  have hFpos : 0 < flatHeatKernel d S.ρ₀ S.c₀ t := flatHeatKernel_pos S.hρ₀ S.hc₀ ht
  have hcomm : (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) * S.ampSqDir ω) =
      ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * S.ampSqDir ω :=
    setIntegral_congr_fun measurableSet_Ioi fun ω _ => by ring
  have hother_nonneg : 0 ≤ ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂S.μ_other :=
    integral_nonneg fun lam => (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hGpos hFpos, ← hflat, hcomm, hspec.2.2]
    nlinarith [hCd, hGpos, hother_nonneg]
  · intro hzero
    have hres : S.μ_other.restrict (Ici (0 : ℝ)) = 0 :=
      Measure.restrict_eq_zero.2 hzero
    have hother_zero : ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂S.μ_other = 0 := by
      simp [hres]
    rw [div_eq_div_iff hGpos.ne' hFpos.ne', ← hflat, hcomm, hspec.2.2, hother_zero, add_zero]
    ring

/-- **Theorem 5(a) (Piecewise-constant face-adjacency propagation step):**
Given finitely many subdomains indexed by `ι` connected by a symmetric face-adjacency relation
`adj`, if an eigenfunction `u` vanishes on an exterior subdomain `i₀` (Rellich's theorem) and
vanishing on any subdomain propagates to every adjacent subdomain sharing a `(d-1)`-dimensional
face (elliptic regularity + real-analytic unique continuation), then `u` vanishes on every
subdomain. -/
theorem piecewise_constant_face_propagation {ι : Type*} (adj : ι → ι → Prop)
    (hconn : ∀ i j : ι, Relation.ReflTransGen adj i j)
    (vanishes : ι → Prop)
    {i₀ : ι} (hext : vanishes i₀)
    (hstep : ∀ i j : ι, adj i j → vanishes i → vanishes j) :
    ∀ i : ι, vanishes i := by
  intro i
  induction hconn i₀ i with
  | refl => exact hext
  | tail _ h ih => exact hstep _ _ h ih

private lemma cone_div_flat_eq {d : ℕ}
    {Θ_loc ρ_x c_x ρ₀ c₀ t : ℝ}
    (hΘ : 0 < Θ_loc) (hρx : 0 < ρ_x) (hcx : 0 < c_x)
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (ht : 0 < t) :
    coneHeatKernel d Θ_loc ρ_x c_x t / flatHeatKernel d ρ₀ c₀ t =
      (hemisphereArea d / Θ_loc) * ((ρ₀ * c₀ ^ d) / (ρ_x * c_x ^ d)) := by
  unfold coneHeatKernel flatHeatKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4t : 0 < 4 * Real.pi * t := by positivity
  have hc₀_sq : (4 * Real.pi * c₀ ^ 2 * t) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * t) ^ ((d : ℝ) / 2) * c₀ ^ d := by
    rw [show 4 * Real.pi * c₀ ^ 2 * t = (4 * Real.pi * t) * (c₀ ^ 2) by ring,
      Real.mul_rpow h4t.le (sq_nonneg c₀), ← Real.rpow_natCast c₀ 2,
      ← Real.rpow_mul hc₀.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hcx_sq : (4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * t) ^ ((d : ℝ) / 2) * c_x ^ d := by
    rw [show 4 * Real.pi * c_x ^ 2 * t = (4 * Real.pi * t) * (c_x ^ 2) by ring,
      Real.mul_rpow h4t.le (sq_nonneg c_x), ← Real.rpow_natCast c_x 2,
      ← Real.rpow_mul hcx.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hc₀_sq, hcx_sq]
  have hpow_ne : (4 * Real.pi * t) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h4t _).ne'
  have hΘ_ne := hΘ.ne'
  have hρx_ne := hρx.ne'
  have hρ₀_ne := hρ₀.ne'
  have hcx_ne : c_x ^ d ≠ 0 := pow_ne_zero d hcx.ne'
  have hc₀_ne : c₀ ^ d ≠ 0 := pow_ne_zero d hc₀.ne'
  field_simp

private lemma flatHeatKernel_mul_rpow {d : ℕ} {ρ₀ c₀ t : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (ht : 0 < t) :
    t ^ ((d : ℝ) / 2) * flatHeatKernel d ρ₀ c₀ t =
      2 / (ρ₀ * (4 * Real.pi * c₀ ^ 2) ^ ((d : ℝ) / 2)) := by
  unfold flatHeatKernel
  have hbase : 0 < 4 * Real.pi * c₀ ^ 2 := by positivity
  rw [Real.mul_rpow hbase.le ht.le]
  have ht_ne : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hρ_ne := hρ₀.ne'
  have hb_ne : (4 * Real.pi * c₀ ^ 2) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
  field_simp

private lemma karamata_constant_eq {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) :
    ((d : ℝ) / (4 * hemisphereArea d / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d))) *
      ((2 / (ρ₀ * (4 * Real.pi * c₀ ^ 2) ^ ((d : ℝ) / 2))) /
        Real.Gamma ((d : ℝ) / 2 + 1)) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hρ_ne := hρ₀.ne'
  have hc_ne := hc₀.ne'
  have hpi_ne := hpi.ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  rcases hd with rfl | rfl | rfl
  · simp only [hemisphereArea, Nat.cast_one, pow_one]
    have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hpow : (4 * Real.pi * c₀ ^ 2) ^ ((1 : ℝ) / 2) = 2 * c₀ * Real.sqrt Real.pi := by
      rw [← Real.sqrt_eq_rpow, show 4 * Real.pi * c₀ ^ 2 = (2 * c₀) ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hG, hpow]
    field_simp
    nlinarith [hsqpi]
  · simp only [hemisphereArea, Nat.cast_ofNat]
    have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, mul_one]
    have hpow : (4 * Real.pi * c₀ ^ 2) ^ ((2 : ℝ) / 2) = 4 * Real.pi * c₀ ^ 2 := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    rw [hG, hpow]
    field_simp
    ring
  · simp only [hemisphereArea, Nat.cast_ofNat]
    have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 * Real.sqrt Real.pi / 4 := by
      rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hbase : 0 < 4 * Real.pi * c₀ ^ 2 := by positivity
    have hpow : (4 * Real.pi * c₀ ^ 2) ^ ((3 : ℝ) / 2) =
        8 * Real.pi * c₀ ^ 3 * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hbase, Real.rpow_one,
        ← Real.sqrt_eq_rpow, show 4 * Real.pi * c₀ ^ 2 = (2 * c₀) ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hG, hpow]
    field_simp
    nlinarith [hsqpi,
      show Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi ^ 3 by
        calc Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt Real.pi
            = Real.pi ^ 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
          _ = Real.pi ^ 2 * Real.pi := by rw [hsqpi]
          _ = Real.pi ^ 3 := by ring]

/-- **Theorem 5(b) (Wide-band topographic and `c^{-d}` scaling):**
Given `S : HeatKernelSpectralData d` and `C : ConeBlowupData d S`:
1. `lim_{t → 0⁺} K_t(x₀, x₀) / K_t^{flat}(0, 0) = (|S^{d-1}_+| / Θ_loc) * (ρ₀ c₀^d / (ρ_x c_x^d))`.
2. Upper bound: for every `ε > 0`, eventually as `Ω → ∞`,
   `(d / Ω^d) ∫_0^Ω ω^{d-1} |A(x₀, ω)|²_dir dω ≤ (|S^{d-1}_+| / Θ_loc) * (ρ₀ c₀^d / (ρ_x c_x^d)) + ε`.
3. Exact limit whenever `S.μ_other (Ici 0) = 0`:
   `lim_{Ω → ∞} (d / Ω^d) ∫_0^Ω ω^{d-1} |A(x₀, ω)|²_dir dω = (|S^{d-1}_+| / Θ_loc) * (ρ₀ c₀^d / (ρ_x c_x^d))`. -/
theorem theorem_3d_part_b {d : ℕ} (S : HeatKernelSpectralData d) (C : ConeBlowupData d S) :
    let limitVal := (hemisphereArea d / C.Θ_loc) * ((S.ρ₀ * S.c₀ ^ d) / (C.ρ_x * C.c_x ^ d))
    Tendsto (fun t : ℝ => S.K t / flatHeatKernel d S.ρ₀ S.c₀ t) (𝓝[>] (0 : ℝ)) (𝓝 limitVal) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (Ω : ℝ) in atTop,
        ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω) ≤ limitVal + ε) ∧
    (S.μ_other (Ici (0 : ℝ)) = 0 →
      Tendsto (fun Ω : ℝ => ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω))
        atTop (𝓝 limitVal)) := by
  intro limitVal
  have hd_pos : 0 < d := by rcases S.hd with rfl | rfl | rfl <;> omega
  have hd2_pos : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.2 hd_pos) two_pos
  have hlim_nonneg : 0 ≤ limitVal := by
    have h1 := hemisphereArea_pos S.hd
    have h2 := C.hΘ_loc
    have h3 := S.hρ₀
    have h4 := S.hc₀
    have h5 := C.hρ_x
    have h6 := C.hc_x
    positivity
  -- Part 1: heat-kernel ratio limit as t → 0⁺
  have hpart1 : Tendsto (fun t : ℝ => S.K t / flatHeatKernel d S.ρ₀ S.c₀ t)
      (𝓝[>] (0 : ℝ)) (𝓝 limitVal) := by
    have h1 := C.hblowup.mul_const limitVal
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hcone_pos : 0 < coneHeatKernel d C.Θ_loc C.ρ_x C.c_x t :=
      coneHeatKernel_pos S.hd C.hΘ_loc C.hρ_x C.hc_x ht0
    dsimp only [limitVal]
    rw [← cone_div_flat_eq C.hΘ_loc C.hρ_x C.hc_x S.hρ₀ S.hc₀ ht0]
    field_simp [hcone_pos.ne']
  -- Build the total local spectral measure μ_total = μ_body + μ_other|_{[0, ∞)}
  set Cd := 4 * hemisphereArea d / ((2 * Real.pi) ^ d * S.ρ₀ * S.c₀ ^ d)
  have hCd_pos : 0 < Cd := by
    have hha := hemisphereArea_pos S.hd
    have hρ := S.hρ₀
    have hc := S.hc₀
    have hpi := Real.pi_pos
    positivity
  let w : ℝ → ℝ := fun ω => Cd * ω ^ (d - 1) * S.ampSqDir ω
  have hw_meas : Measurable w :=
    (measurable_const.mul (continuous_pow (d - 1)).measurable).mul S.hamp_meas
  have hφ_meas : Measurable (fun ω : ℝ => ω ^ 2) := (continuous_pow 2).measurable
  let ν_body : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun ω => ENNReal.ofReal (w ω))
  let μ_body : Measure ℝ := Measure.map (fun ω : ℝ => ω ^ 2) ν_body
  let μ_total : Measure ℝ := μ_body + S.μ_other.restrict (Ici (0 : ℝ))
  have hw_lt_top : ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)), ENNReal.ofReal (w ω) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hw_nonneg : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ w ω := by
    intro ω hω
    have hω0 : 0 < ω := hω
    exact mul_nonneg (mul_nonneg hCd_pos.le (pow_nonneg hω0.le _)) (S.hamp_nonneg ω)
  have hw_ofReal_meas : Measurable (fun ω : ℝ => ENNReal.ofReal (w ω)) :=
    ENNReal.measurable_ofReal.comp hw_meas
  have hμ_body_res : μ_body.restrict (Ici (0 : ℝ)) = μ_body := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact (ae_map_iff hφ_meas.aemeasurable measurableSet_Ici).2
      (Eventually.of_forall fun ω => sq_nonneg ω)
  have hμ_total_res : μ_total.restrict (Ici (0 : ℝ)) = μ_total := by
    show (μ_body + S.μ_other.restrict (Ici (0 : ℝ))).restrict (Ici (0 : ℝ)) = _
    rw [Measure.restrict_add, hμ_body_res, Measure.restrict_restrict measurableSet_Ici, inter_self]
  have hbody_int : ∀ t : ℝ, 0 < t →
      Integrable (fun lam : ℝ => Real.exp (-t * lam)) μ_body ∧
      ∫ lam : ℝ, Real.exp (-t * lam) ∂μ_body =
        Cd * ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * S.ampSqDir ω := by
    intro t ht
    have hspec := (S.hspectral t ht).1
    have hf_meas : Measurable (fun lam : ℝ => Real.exp (-t * lam)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    have hprod_int : Integrable
        (fun ω : ℝ => (ENNReal.ofReal (w ω)).toReal • Real.exp (-t * ω ^ 2))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine (hspec.const_mul Cd).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      rw [ENNReal.toReal_ofReal (hw_nonneg ω hω), smul_eq_mul]
      simp only [w]
      ring
    have hν_int : Integrable (fun ω : ℝ => Real.exp (-t * ω ^ 2)) ν_body :=
      (integrable_withDensity_iff_integrable_smul' hw_ofReal_meas hw_lt_top).2 hprod_int
    refine ⟨(integrable_map_measure hf_meas.aestronglyMeasurable hφ_meas.aemeasurable).2 hν_int, ?_⟩
    rw [integral_map hφ_meas.aemeasurable hf_meas.aestronglyMeasurable]
    dsimp only [ν_body]
    rw [integral_withDensity_eq_integral_toReal_smul hw_ofReal_meas hw_lt_top,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω => ?_
    rw [ENNReal.toReal_ofReal (hw_nonneg ω hω), smul_eq_mul]
    simp only [w]
    ring
  have htotal_int : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_total := by
    intro t ht
    show Integrable (fun lam : ℝ => Real.exp (-t * lam)) (μ_total.restrict (Ici (0 : ℝ)))
    rw [hμ_total_res]
    exact (hbody_int t ht).1.add_measure (S.hspectral t ht).2.1
  have htotal_lap : ∀ t : ℝ, 0 < t →
      ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_total = S.K t := by
    intro t ht
    show ∫ lam, Real.exp (-t * lam) ∂(μ_total.restrict (Ici (0 : ℝ))) = S.K t
    rw [hμ_total_res, integral_add_measure (hbody_int t ht).1 (S.hspectral t ht).2.1,
      (hbody_int t ht).2, (S.hspectral t ht).2.2]
  -- Apply Karamata's Laplace Tauberian theorem to μ_total
  set flatCoeff := 2 / (S.ρ₀ * (4 * Real.pi * S.c₀ ^ 2) ^ ((d : ℝ) / 2))
  have hflatCoeff_pos : 0 < flatCoeff := by
    have hρ := S.hρ₀; have hc := S.hc₀; have hpi := Real.pi_pos
    have hbase : 0 < 4 * Real.pi * S.c₀ ^ 2 := by positivity
    exact div_pos two_pos (mul_pos hρ (Real.rpow_pos_of_pos hbase _))
  set Ctot := limitVal * flatCoeff
  have hCtot_nonneg : 0 ≤ Ctot := mul_nonneg hlim_nonneg hflatCoeff_pos.le
  have hlap_lim : Tendsto (fun t : ℝ =>
      t ^ ((d : ℝ) / 2) * ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_total)
      (𝓝[>] (0 : ℝ)) (𝓝 Ctot) := by
    have h1 := hpart1.mul_const flatCoeff
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hFpos : 0 < flatHeatKernel d S.ρ₀ S.c₀ t := flatHeatKernel_pos S.hρ₀ S.hc₀ ht0
    dsimp only [flatCoeff]
    rw [htotal_lap t ht0, ← flatHeatKernel_mul_rpow S.hρ₀ S.hc₀ ht0]
    field_simp [hFpos.ne']
  have hkar := (karamata_laplace_tauberian hd2_pos hCtot_nonneg htotal_int hlap_lim).comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have hkar_scaled : Tendsto (fun Ω : ℝ =>
      ((d : ℝ) / Cd) * ((Ω ^ 2) ^ (-((d : ℝ) / 2)) * (μ_total (Icc (0 : ℝ) (Ω ^ 2))).toReal))
      atTop (𝓝 limitVal) := by
    have h1 := hkar.const_mul ((d : ℝ) / Cd)
    have hconst : ((d : ℝ) / Cd) * (Ctot / Real.Gamma ((d : ℝ) / 2 + 1)) = limitVal := by
      have hk := karamata_constant_eq S.hd S.hρ₀ S.hc₀
      calc ((d : ℝ) / Cd) * (Ctot / Real.Gamma ((d : ℝ) / 2 + 1))
          = limitVal * (((d : ℝ) / Cd) * (flatCoeff / Real.Gamma ((d : ℝ) / 2 + 1))) := by
            simp only [Ctot]; ring
        _ = limitVal * 1 := by rw [hk]
        _ = limitVal := mul_one _
    rwa [hconst] at h1
  -- Identify μ_body([0, Ω²]) and compare to μ_total([0, Ω²]) for Ω > 0
  have hbody_mass : ∀ Ω : ℝ, 0 < Ω →
      μ_body (Icc (0 : ℝ) (Ω ^ 2)) < ⊤ ∧
      (μ_body (Icc (0 : ℝ) (Ω ^ 2))).toReal =
        Cd * ∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω := by
    intro Ω hΩ
    have hpre : ((fun ω : ℝ => ω ^ 2) ⁻¹' Icc (0 : ℝ) (Ω ^ 2)) ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) Ω := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Icc, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨⟨_, hle⟩, hpos⟩
        refine ⟨hpos, ?_⟩
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt hΩ.le two_ne_zero
        linarith
      · rintro ⟨hpos, hle⟩
        exact ⟨⟨sq_nonneg ω, pow_le_pow_left₀ hpos.le hle 2⟩, hpos⟩
    have hspec1 := (S.hspectral 1 one_pos).1
    have hint_w : IntegrableOn w (Ioc (0 : ℝ) Ω) volume := by
      have hdom : IntegrableOn
          (fun ω : ℝ => (Cd * Real.exp (Ω ^ 2)) *
            (Real.exp (-1 * ω ^ 2) * ω ^ (d - 1) * S.ampSqDir ω))
          (Ioc (0 : ℝ) Ω) volume :=
        IntegrableOn.mono_set (hspec1.const_mul (Cd * Real.exp (Ω ^ 2))) Ioc_subset_Ioi_self
      refine hdom.mono' hw_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω => ?_)
      have hω0 : 0 < ω := hω.1
      rw [Real.norm_of_nonneg (hw_nonneg ω hω0)]
      have hsq : ω ^ 2 ≤ Ω ^ 2 := pow_le_pow_left₀ hω0.le hω.2 2
      have hexp : 1 ≤ Real.exp (Ω ^ 2) * Real.exp (-1 * ω ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hnonneg : 0 ≤ Cd * ω ^ (d - 1) * S.ampSqDir ω := hw_nonneg ω hω0
      calc w ω = 1 * (Cd * ω ^ (d - 1) * S.ampSqDir ω) := by simp [w]
        _ ≤ (Real.exp (Ω ^ 2) * Real.exp (-1 * ω ^ 2)) *
            (Cd * ω ^ (d - 1) * S.ampSqDir ω) :=
          mul_le_mul_of_nonneg_right hexp hnonneg
        _ = (Cd * Real.exp (Ω ^ 2)) *
            (Real.exp (-1 * ω ^ 2) * ω ^ (d - 1) * S.ampSqDir ω) := by ring
    have hmeas_eq : μ_body (Icc (0 : ℝ) (Ω ^ 2)) =
        ∫⁻ ω in Ioc (0 : ℝ) Ω, ENNReal.ofReal (w ω) := by
      simp only [μ_body, ν_body]
      rw [Measure.map_apply hφ_meas measurableSet_Icc,
        withDensity_apply _ (hφ_meas measurableSet_Icc),
        Measure.restrict_restrict (hφ_meas measurableSet_Icc), hpre]
    have hofReal : ENNReal.ofReal (∫ ω in Ioc (0 : ℝ) Ω, w ω) =
        ∫⁻ ω in Ioc (0 : ℝ) Ω, ENNReal.ofReal (w ω) :=
      ofReal_integral_eq_lintegral_ofReal hint_w
        (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω => hw_nonneg ω hω.1)
    rw [hmeas_eq, ← hofReal]
    refine ⟨ENNReal.ofReal_lt_top, ?_⟩
    have hint_nonneg : 0 ≤ ∫ ω in Ioc (0 : ℝ) Ω, w ω :=
      setIntegral_nonneg measurableSet_Ioc fun ω hω => hw_nonneg ω hω.1
    rw [ENNReal.toReal_ofReal hint_nonneg, ← intervalIntegral.integral_of_le hΩ.le]
    have hpull : (∫ ω in (0 : ℝ)..Ω, w ω) = Cd * ∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ω _ => ?_
      simp [w, mul_assoc]
    exact hpull
  have hother_fin : ∀ Ω : ℝ, 0 < Ω → S.μ_other (Icc (0 : ℝ) (Ω ^ 2)) < ⊤ := by
    intro Ω hΩ
    have hspec1 := (S.hspectral 1 one_pos).2.1
    have hmeas_exp : Measurable (fun lam : ℝ => ENNReal.ofReal (Real.exp (-1 * lam))) := by
      fun_prop
    have hbound : S.μ_other (Icc (0 : ℝ) (Ω ^ 2)) ≤
        ENNReal.ofReal (Real.exp (Ω ^ 2)) *
          ∫⁻ lam in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-1 * lam)) ∂S.μ_other := by
      have h1 : S.μ_other (Icc (0 : ℝ) (Ω ^ 2)) =
          ∫⁻ _ in Icc (0 : ℝ) (Ω ^ 2), 1 ∂S.μ_other := by simp
      rw [h1, ← lintegral_const_mul _ hmeas_exp]
      calc ∫⁻ _ in Icc (0 : ℝ) (Ω ^ 2), (1 : ENNReal) ∂S.μ_other
          ≤ ∫⁻ lam in Icc (0 : ℝ) (Ω ^ 2),
              ENNReal.ofReal (Real.exp (Ω ^ 2)) * ENNReal.ofReal (Real.exp (-1 * lam)) ∂S.μ_other := by
            refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun lam hlam => ?_)
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith [hlam.2]))
        _ ≤ ∫⁻ lam in Ici (0 : ℝ),
              ENNReal.ofReal (Real.exp (Ω ^ 2)) * ENNReal.ofReal (Real.exp (-1 * lam)) ∂S.μ_other :=
            lintegral_mono_set Icc_subset_Ici_self
    refine lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hlt := hspec1.2
    refine lt_of_le_of_lt ?_ hlt
    refine lintegral_mono fun lam => ?_
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  have hrpow_eq : ∀ Ω : ℝ, 0 < Ω → (Ω ^ 2) ^ (-((d : ℝ) / 2)) = 1 / Ω ^ d := by
    intro Ω hΩ
    have e : ((2 : ℕ) : ℝ) * (-((d : ℝ) / 2)) = -(d : ℝ) := by push_cast; ring
    rw [← Real.rpow_natCast Ω 2, ← Real.rpow_mul hΩ.le, e, Real.rpow_neg hΩ.le,
      Real.rpow_natCast, one_div]
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part 2: eventual upper bound
    intro ε hε
    have hev : ∀ᶠ Ω : ℝ in atTop,
        ((d : ℝ) / Cd) * ((Ω ^ 2) ^ (-((d : ℝ) / 2)) * (μ_total (Icc (0 : ℝ) (Ω ^ 2))).toReal) <
          limitVal + ε :=
      hkar_scaled.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with Ω hlt hΩ
    have hbm := hbody_mass Ω hΩ
    have htot_ne_top : μ_total (Icc (0 : ℝ) (Ω ^ 2)) ≠ ⊤ := by
      show μ_body (Icc (0 : ℝ) (Ω ^ 2)) +
          S.μ_other.restrict (Ici (0 : ℝ)) (Icc (0 : ℝ) (Ω ^ 2)) ≠ ⊤
      rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 Icc_subset_Ici_self]
      exact ENNReal.add_ne_top.2 ⟨hbm.1.ne, (hother_fin Ω hΩ).ne⟩
    have hmono : (μ_body (Icc (0 : ℝ) (Ω ^ 2))).toReal ≤
        (μ_total (Icc (0 : ℝ) (Ω ^ 2))).toReal := by
      refine ENNReal.toReal_mono htot_ne_top ?_
      show μ_body (Icc (0 : ℝ) (Ω ^ 2)) ≤
        μ_body (Icc (0 : ℝ) (Ω ^ 2)) + S.μ_other.restrict (Ici (0 : ℝ)) (Icc (0 : ℝ) (Ω ^ 2))
      exact le_self_add
    have hcoeff_nonneg : 0 ≤ ((d : ℝ) / Cd) * (Ω ^ 2) ^ (-((d : ℝ) / 2)) := by
      rw [hrpow_eq Ω hΩ]
      positivity
    have hstep1 : ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω) =
        ((d : ℝ) / Cd) * ((Ω ^ 2) ^ (-((d : ℝ) / 2)) * (μ_body (Icc (0 : ℝ) (Ω ^ 2))).toReal) := by
      rw [hrpow_eq Ω hΩ, hbm.2]
      have hCd0 := hCd_pos.ne'
      have hΩ0 : Ω ^ d ≠ 0 := pow_ne_zero d hΩ.ne'
      field_simp
    calc ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω)
        = ((d : ℝ) / Cd) * (Ω ^ 2) ^ (-((d : ℝ) / 2)) * (μ_body (Icc (0 : ℝ) (Ω ^ 2))).toReal := by
          rw [hstep1]; ring
      _ ≤ ((d : ℝ) / Cd) * (Ω ^ 2) ^ (-((d : ℝ) / 2)) * (μ_total (Icc (0 : ℝ) (Ω ^ 2))).toReal :=
          mul_le_mul_of_nonneg_left hmono hcoeff_nonneg
      _ ≤ limitVal + ε := by linarith
  · -- Part 3: exact limit when μ_other([0, ∞)) = 0
    intro hzero
    have hres_zero : S.μ_other.restrict (Ici (0 : ℝ)) = 0 := Measure.restrict_eq_zero.2 hzero
    refine hkar_scaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    have hbm := hbody_mass Ω hΩ
    have htot_eq : μ_total = μ_body := by
      simp [μ_total, hres_zero]
    rw [htot_eq, hrpow_eq Ω hΩ, hbm.2]
    have hCd0 := hCd_pos.ne'
    have hΩ0 : Ω ^ d ≠ 0 := pow_ne_zero d hΩ.ne'
    field_simp

/-- **Theorem 5(b) (Specializations: 2D ridge `π/θ`, 3D peak `2π/Θ_peak`, and `c^{-d}` scaling):**
Exact algebraic specializations of the wide-band limit factor for:
(i) uniform-velocity 2D ridge of opening angle `θ > 0`: `π / θ`;
(ii) uniform-velocity 3D conical peak of solid angle `Θ_peak > 0`: `2π / Θ_peak`;
(iii) flat boundary (`Θ_loc = |S^{d-1}_+|`) at fixed density `ρ_x = ρ₀`: `(c₀ / c_x)^d`;
(iv) material contrast at flat boundary for `d = 2` with `κ = ρ c²`: `κ₀ / κ`. -/
theorem theorem_3d_part_b_specializations {ρ₀ c₀ c_x θ Θ_peak : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hcx : 0 < c_x) (hθ : 0 < θ) (hΘ : 0 < Θ_peak) :
    ((hemisphereArea 2 / θ) * ((ρ₀ * c₀ ^ 2) / (ρ₀ * c₀ ^ 2)) = Real.pi / θ) ∧
    ((hemisphereArea 3 / Θ_peak) * ((ρ₀ * c₀ ^ 3) / (ρ₀ * c₀ ^ 3)) = 2 * Real.pi / Θ_peak) ∧
    (∀ d : ℕ, d = 1 ∨ d = 2 ∨ d = 3 →
      (hemisphereArea d / hemisphereArea d) * ((ρ₀ * c₀ ^ d) / (ρ₀ * c_x ^ d)) =
        (c₀ / c_x) ^ d) ∧
    (∀ ρ_x : ℝ, 0 < ρ_x →
      (hemisphereArea 2 / hemisphereArea 2) * ((ρ₀ * c₀ ^ 2) / (ρ_x * c_x ^ 2)) =
        (ρ₀ * c₀ ^ 2) / (ρ_x * c_x ^ 2)) := by
  have _ := hθ
  have _ := hΘ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ρ₀ * c₀ ^ 2 ≠ 0 := by positivity
    simp [hemisphereArea, div_self h]
  · have h : ρ₀ * c₀ ^ 3 ≠ 0 := by positivity
    simp [hemisphereArea, div_self h]
  · intro d hd
    have hha : hemisphereArea d ≠ 0 := (hemisphereArea_pos hd).ne'
    have hρ : ρ₀ ≠ 0 := hρ₀.ne'
    have hcx' : c_x ^ d ≠ 0 := pow_ne_zero d hcx.ne'
    rw [div_self hha, one_mul, div_pow]
    field_simp
  · intro ρ_x _
    have hha : hemisphereArea 2 ≠ 0 := (hemisphereArea_pos (Or.inr (Or.inl rfl))).ne'
    rw [div_self hha, one_mul]

/-- Concrete flat half-space witness (`ampSqDir ≡ 1`, `μ_other = 0`, `Θ_loc = |S^{d-1}_+|`)
proving joint consistency of all hypotheses of `HeatKernelSpectralData` and `ConeBlowupData`. -/
theorem witness_flat_halfSpace_3d {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) :
    ∃ (S : HeatKernelSpectralData d) (C : ConeBlowupData d S),
      S.ρ₀ = ρ₀ ∧ S.c₀ = c₀ ∧ S.μ_other (Ici (0 : ℝ)) = 0 ∧
      C.Θ_loc = hemisphereArea d ∧ C.ρ_x = ρ₀ ∧ C.c_x = c₀ := by
  let S : HeatKernelSpectralData d := {
    hd := hd
    ρ₀ := ρ₀
    c₀ := c₀
    hρ₀ := hρ₀
    hc₀ := hc₀
    K := flatHeatKernel d ρ₀ c₀
    ampSqDir := fun _ => 1
    hamp_nonneg := fun _ => zero_le_one
    hamp_meas := measurable_const
    μ_other := 0
    hspectral := fun t ht => by
      refine ⟨integrableOn_pow_exp_neg_mul_sq hd ht, ?_, ?_⟩
      · show Integrable (fun lam : ℝ => Real.exp (-t * lam)) ((0 : Measure ℝ).restrict (Ici (0 : ℝ)))
        rw [Measure.restrict_zero]
        exact integrable_zero_measure
      rw [Measure.restrict_zero, integral_zero_measure, add_zero]
      have hcomm : (∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * 1) =
          ∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun ω _ => by ring
      rw [hcomm, flatHeatKernel_eq_gaussian_integral hd hρ₀ hc₀ ht]
  }
  let C : ConeBlowupData d S := {
    Θ_loc := hemisphereArea d
    hΘ_loc := hemisphereArea_pos hd
    ρ_x := ρ₀
    c_x := c₀
    hρ_x := hρ₀
    hc_x := hc₀
    hblowup := by
      have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      have hha : hemisphereArea d ≠ 0 := (hemisphereArea_pos hd).ne'
      have hFpos : 0 < flatHeatKernel d ρ₀ c₀ t := flatHeatKernel_pos hρ₀ hc₀ ht0
      have hcone : coneHeatKernel d (hemisphereArea d) ρ₀ c₀ t = flatHeatKernel d ρ₀ c₀ t := by
        unfold coneHeatKernel flatHeatKernel
        rw [div_self hha, one_mul]
      show (1 : ℝ) = flatHeatKernel d ρ₀ c₀ t / coneHeatKernel d (hemisphereArea d) ρ₀ c₀ t
      rw [hcone, div_self hFpos.ne']
  }
  exact ⟨S, C, rfl, rfl, rfl, rfl, rfl, rfl⟩

end WaveAmp
