-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Proofs.Trace3D
public import WaveAmp.Proofs.HeatKernel3D
public import WaveAmp.Proofs.Footprint3D
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Theorem 5 Own Steps Proved in Lean

Proves the paper-specific steps of Theorem 5 (pp. 15–16 of the paper):
- **Step 1 (`hspectral`):** Converts the given Wilcox (1975) / Yafaev (2010) squared-frequency
  pushforward density to ordinary integrals and derives `HeatKernelSpectralData.hspectral` with
  its exact `4 |S^{d-1}_+| / ((2π)^d ρ₀ c₀^d)` constant under `A_k := ψ_k / 2`.
- **Step 2 (`hstep`):** Proves that a weak Neumann eigenfunction vanishing on an adjacent
  subdomain satisfies `IsWeakHelmholtzOn` on any ball straddling the shared `(d-1)`-face,
  eliminating `hstep` via Weyl's lemma / weak Helmholtz unique continuation.
- **Step 3 (`μ_other = 0`):** Proves infinite volume of any half-space perturbation `D`
  (`volume D = ⊤`), proves `λ = 0` has no nonzero `L²` constant eigenfunction, and combines with
  even reflection + Rellich + Step 2 + Wilcox/Yafaev.
- **Step 4 (`hblowup`, pointwise limit + polar angular-mode elimination):**
  1. Derives the pointwise on-diagonal blow-up limit `t^{d/2} K_t → K_1^C(0, 0)` from strong
     unit-time semigroup convergence on compact subsets of the open tangent cone `C`
     (Mosco 1994; Kuwae–Shioya 2003) and uniform De Giorgi–Nash–Moser Hölder equicontinuity near
     `(0, 0)` (Davies 1989) by comparing with double averages over shrinking closed balls in `C`.
  2. Defines the modified Bessel function `besselI` via power series and proves from the polar
     separation-of-variables expansion of the infinite-cone Neumann heat kernel in angular
     eigenmodes `(μ_m, φ_m)` (Cheeger 1983, §3; Carslaw–Jaeger 1959) — with NO radiality and NO
     separate uniform mode-bound assumed — that for `d ∈ {1, 2, 3}` (allowing `μ_m ≥ 0` for
     `m > 0` in `d = 1` with `ν_m = +1/2` when `μ_m = 0`, covering the odd mode on the two-point
     whole-line link `Σ = {±1}`, while retaining `μ_m > 0` for `d ≥ 2`), every higher mode
     `m ≥ 1` has strictly positive exponent `2 ν_m - (d - 2) > 0` and vanishes as `r → 0+`,
     the ground mode `m = 0` converges to `coneHeatKernel d Θ_loc ρ_x c_x 1`, and fixed-radius
     summability of the nonnegative series yields a uniform dominating envelope on `(0, r₀]`,
     deducing `K_1^C(0, 0) = coneHeatKernel d Θ_loc ρ_x c_x 1` and `ConeBlowupData.hblowup`.
  3. Also verifies unconditionally that `coneRadialKernel` solves the cone heat equation with
     Neumann orthogonality, unit total mass, Dirac apex concentration, and apex value.
- **Step 6 (`hdecomp` + core/exterior trace split):** Derives the `L²(Γ, σ) + L^∞(Γ, σ)`
  core/exterior boundary-trace decomposition of `ψ ω k` from local `H^1` boundary trace on
  `Γ_core` plus incident/reflected plane waves (`‖e^{iθ₁} + e^{iθ₂}‖ ≤ 2`) and Sommerfeld
  radiating decay on `Γ_coreᶜ`; proves continuity of real-axis footprint mobility `φ ↦ Y_φ(η)`
  via Lax–Milgram, derives the truncated boundary density by approximation with localized
  bulk loads, and proves eq. (2.33) for arbitrary `φ ∈ L² ∩ L¹` via DCT and two uses of Fatou.
-/

@[expose] public section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal

namespace WaveAmp.Thm5

/-! ### Step 1: Normalized Spectral Decomposition `hspectral` from Wilcox (1975) / Yafaev (2010) -/

/-- **General change-of-variables lemma for a Wilcox/Yafaev spectral measure density:**
If `μ` has density `f(ω) dω` under the pushforward `ω ↦ ω²` on `(0, ∞)`, then for every
measurable nonnegative `g` on `[0, ∞)`, `g` is `μ`-integrable on `[0, ∞)` iff
`ω ↦ g(ω²) * f(ω)` is Lebesgue-integrable on `(0, ∞)`, with equal Bochner integrals. -/
private lemma integral_of_wilcox_density {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ f ω)
    (hg_meas : Measurable g) (hg_nn : ∀ lam ∈ Ici (0 : ℝ), 0 ≤ g lam)
    (hdens : ∀ h : ℝ → ℝ≥0∞, Measurable h →
      ∫⁻ lam in Ici (0 : ℝ), h lam ∂μ =
        ∫⁻ ω in Ioi (0 : ℝ), h (ω ^ 2) * ENNReal.ofReal (f ω)) :
    (IntegrableOn g (Ici (0 : ℝ)) μ ↔
      IntegrableOn (fun ω : ℝ => g (ω ^ 2) * f ω) (Ioi (0 : ℝ)) volume) ∧
    (IntegrableOn g (Ici (0 : ℝ)) μ →
      ∫ lam in Ici (0 : ℝ), g lam ∂μ = ∫ ω in Ioi (0 : ℝ), g (ω ^ 2) * f ω) := by
  have hlint_eq : ∫⁻ lam in Ici (0 : ℝ), ENNReal.ofReal (g lam) ∂μ =
      ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (g (ω ^ 2) * f ω) := by
    rw [hdens (fun lam => ENNReal.ofReal (g lam)) (ENNReal.continuous_ofReal.measurable.comp hg_meas)]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun ω _ => ?_)
    dsimp only
    rw [ENNReal.ofReal_mul (hg_nn (ω ^ 2) (sq_nonneg ω))]
  have hnorm_lhs : ∫⁻ lam in Ici (0 : ℝ), ‖g lam‖ₑ ∂μ =
      ∫⁻ lam in Ici (0 : ℝ), ENNReal.ofReal (g lam) ∂μ :=
    lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ici fun lam hlam => by
      dsimp only; rw [Real.eNorm_eq_ofReal (hg_nn lam hlam)])
  have hnorm_rhs : ∫⁻ ω in Ioi (0 : ℝ), ‖g (ω ^ 2) * f ω‖ₑ =
      ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal (g (ω ^ 2) * f ω) :=
    lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => by
      dsimp only; rw [Real.eNorm_eq_ofReal (mul_nonneg (hg_nn (ω ^ 2) (sq_nonneg ω)) (hf_nn ω hω))])
  have hmeas_rhs : Measurable (fun ω : ℝ => g (ω ^ 2) * f ω) :=
    (hg_meas.comp (measurable_id.pow_const 2)).mul hf_meas
  have hiff : IntegrableOn g (Ici (0 : ℝ)) μ ↔
      IntegrableOn (fun ω : ℝ => g (ω ^ 2) * f ω) (Ioi (0 : ℝ)) volume := by
    constructor
    · intro h
      refine ⟨hmeas_rhs.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, hnorm_rhs, ← hlint_eq, ← hnorm_lhs]
      exact h.2
    · intro h
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, hnorm_lhs, hlint_eq, ← hnorm_rhs]
      exact h.2
  refine ⟨hiff, fun h => ?_⟩
  have hrhs_int := hiff.1 h
  have h1 := ofReal_integral_eq_lintegral_ofReal h
    (ae_restrict_of_forall_mem measurableSet_Ici hg_nn)
  have h2 := ofReal_integral_eq_lintegral_ofReal hrhs_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
      mul_nonneg (hg_nn (ω ^ 2) (sq_nonneg ω)) (hf_nn ω hω))
  have hnn1 : 0 ≤ ∫ lam in Ici (0 : ℝ), g lam ∂μ :=
    setIntegral_nonneg measurableSet_Ici hg_nn
  have hnn2 : 0 ≤ ∫ ω in Ioi (0 : ℝ), g (ω ^ 2) * f ω :=
    setIntegral_nonneg measurableSet_Ioi fun ω hω =>
      mul_nonneg (hg_nn (ω ^ 2) (sq_nonneg ω)) (hf_nn ω hω)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).1 (by rw [h1, hlint_eq, ← h2])

/-- **Step 1 (Paper p. 15):** Derives the paper's normalized body-wave spectral decomposition
`HeatKernelSpectralData.hspectral` from the TWO separate textbook inputs:
(i) Reed–Simon I Thm VIII.6 / Davies (1989) spectral theorem for the self-adjoint Neumann operator `L`
(`K t = ∫ e^{-t λ} dμ_body + ∫ e^{-t λ} dμ_other`), and
(ii) Wilcox (1975) / Yafaev (2010) generalized eigenfunction spectral density on `H_ac(L)`
(`dμ_body(ω²) = ((2π)^d ρ₀ c₀^d)⁻¹ ω^{d-1} (∫ |ψ(ω,k)|² dμ_S) dω`).
Proves the `λ = ω²` change of variables and bare-flat-ground normalization `A ω k := ψ ω k / 2`! -/
theorem hspectral_of_wilcox_yafaev
    {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀)
    {α : Type*} [MeasurableSpace α] (μ_S : Measure α)
    (ψ : ℝ → α → ℂ) (K : ℝ → ℝ) (μ_body μ_other : Measure ℝ)
    (hamp_meas : Measurable (fun ω : ℝ =>
      (hemisphereArea d)⁻¹ * ∫ k : α, ‖ψ ω k / 2‖ ^ 2 ∂μ_S))
    (hspectral_heat : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_body ∧
      IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_other ∧
      K t = (∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_body) +
            ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_other)
    (hwilcox_density : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ lam in Ici (0 : ℝ), g lam ∂μ_body =
        ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) *
          ENNReal.ofReal ((1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
            ω ^ (d - 1) * (∫ k : α, ‖ψ ω k‖ ^ 2 ∂μ_S))) :
    ∃ S : HeatKernelSpectralData d,
      S.ρ₀ = ρ₀ ∧ S.c₀ = c₀ ∧ S.K = K ∧ S.μ_other = μ_other ∧
      S.ampSqDir = fun ω => (hemisphereArea d)⁻¹ * ∫ k : α, ‖ψ ω k / 2‖ ^ 2 ∂μ_S := by
  have hhem : 0 < hemisphereArea d := by
    rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]
  let ampSqDir : ℝ → ℝ := fun ω => (hemisphereArea d)⁻¹ * ∫ k : α, ‖ψ ω k / 2‖ ^ 2 ∂μ_S
  have hpsi_eq : ∀ ω : ℝ, ∫ k : α, ‖ψ ω k‖ ^ 2 ∂μ_S =
      4 * hemisphereArea d * ampSqDir ω := by
    intro ω
    have hnorm : ∀ k : α, ‖ψ ω k / 2‖ ^ 2 = (1 / 4 : ℝ) * ‖ψ ω k‖ ^ 2 := by
      intro k
      rw [norm_div, Complex.norm_ofNat, div_pow]
      ring
    simp only [ampSqDir, hnorm, integral_const_mul]
    have hne : hemisphereArea d ≠ 0 := hhem.ne'
    field_simp
  let C : ℝ := 1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)
  have hCpos : 0 < C := by
    have hpi := Real.pi_pos; positivity
  let dens : ℝ → ℝ := fun ω => C * ω ^ (d - 1) * (∫ k : α, ‖ψ ω k‖ ^ 2 ∂μ_S)
  have hdens_meas : Measurable dens := by
    have hpsi_meas : Measurable (fun ω : ℝ => ∫ k : α, ‖ψ ω k‖ ^ 2 ∂μ_S) := by
      have : (fun ω : ℝ => ∫ k : α, ‖ψ ω k‖ ^ 2 ∂μ_S) =
          fun ω => (4 * hemisphereArea d) * ampSqDir ω := funext hpsi_eq
      rw [this]
      exact measurable_const.mul hamp_meas
    exact (measurable_const.mul (measurable_id.pow_const (d - 1))).mul hpsi_meas
  have hdens_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ dens ω := fun ω hω =>
    mul_nonneg (mul_nonneg hCpos.le (pow_nonneg (le_of_lt hω) _))
      (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨{
    hd := hd
    ρ₀ := ρ₀
    c₀ := c₀
    hρ₀ := hρ₀
    hc₀ := hc₀
    K := K
    ampSqDir := ampSqDir
    hamp_nonneg := fun ω =>
      mul_nonneg (inv_nonneg.2 hhem.le) (integral_nonneg fun k => sq_nonneg _)
    hamp_meas := hamp_meas
    μ_other := μ_other
    hspectral := fun t ht => by
      obtain ⟨hbody_int, hother_w, hK_w⟩ := hspectral_heat t ht
      have hexp_meas : Measurable (fun lam : ℝ => Real.exp (-t * lam)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
      have hcov := integral_of_wilcox_density hdens_meas hdens_nn hexp_meas
        (fun _ _ => Real.exp_nonneg _) hwilcox_density
      have hint_dens : IntegrableOn (fun ω : ℝ => Real.exp (-t * ω ^ 2) * dens ω)
          (Ioi (0 : ℝ)) volume := hcov.1.1 hbody_int
      have hbody_eq : ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_body =
          ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * dens ω := hcov.2 hbody_int
      have hfactor : (C * (4 * hemisphereArea d)) ≠ 0 :=
        (mul_pos hCpos (mul_pos (by norm_num) hhem)).ne'
      have hint_a : IntegrableOn
          (fun ω : ℝ => Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * ampSqDir ω)
          (Ioi (0 : ℝ)) volume := by
        have hscaled : IntegrableOn
            (fun ω : ℝ => (C * (4 * hemisphereArea d))⁻¹ * (Real.exp (-t * ω ^ 2) * dens ω))
            (Ioi (0 : ℝ)) volume := hint_dens.const_mul (C * (4 * hemisphereArea d))⁻¹
        refine IntegrableOn.congr_fun hscaled (fun ω _ => ?_) measurableSet_Ioi
        dsimp only [dens]
        rw [hpsi_eq ω]
        field_simp
      refine ⟨hint_a, hother_w, ?_⟩
      rw [hK_w, hbody_eq]
      have hint_eq : ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * dens ω =
          ((4 * hemisphereArea d) / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
            ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * ampSqDir ω := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => ?_
        dsimp only [dens, C]
        rw [hpsi_eq ω]; ring
      rw [hint_eq]
  }, rfl, rfl, rfl, rfl, rfl⟩

/-- **Printed-theorem input for Step 1 (Reed–Simon I Thm VIII.6 / Davies 1989 + Wilcox 1975 / Yafaev 2010):**
Separates the two standard textbook theorems cleanly:
- `hspectral_heat`: Spectral theorem for the self-adjoint Neumann operator `L` at `x₀`
  (`K_t(x₀, x₀) = ∫_0^∞ e^{-t λ} dμ_body(λ) + ∫_0^∞ e^{-t λ} dμ_other(λ)`).
- `hwilcox_density`: Wilcox (1975, Ch. 5–6) / Yafaev (2010, Ch. 4) generalized eigenfunction
  spectral density on `H_ac(L)` (`dμ_body(ω²) = ((2π)^d ρ₀ c₀^d)⁻¹ ω^{d-1} (∫ |ψ|² dμ_S) dω`).
Does NOT assume the combined heat-kernel formula or the `A := ψ / 2` factor `4 |S^{d-1}_+|` —
`toHeatKernelSpectralData` PROVES both via `hspectral_of_wilcox_yafaev`! -/
structure WilcoxYafaevScatteringData (d : ℕ) (α : Type*) [MeasurableSpace α] where
  hd : d = 1 ∨ d = 2 ∨ d = 3
  ρ₀ : ℝ
  c₀ : ℝ
  hρ₀ : 0 < ρ₀
  hc₀ : 0 < c₀
  μ_S : Measure α
  ψ : ℝ → α → ℂ
  K : ℝ → ℝ
  μ_body : Measure ℝ
  μ_other : Measure ℝ
  hamp_meas : Measurable (fun ω : ℝ =>
    (hemisphereArea d)⁻¹ * ∫ k : α, ‖ψ ω k / 2‖ ^ 2 ∂μ_S)
  /-- Spectral theorem for the self-adjoint Neumann operator `L` (Reed–Simon I Thm VIII.6; Davies 1989). -/
  hspectral_heat : ∀ t : ℝ, 0 < t →
    IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_body ∧
    IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_other ∧
    K t = (∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_body) +
          ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_other
  /-- Wilcox (1975) / Yafaev (2010) generalized eigenfunction spectral density on `H_ac(L)`. -/
  hwilcox_density : ∀ g : ℝ → ℝ≥0∞, Measurable g →
    ∫⁻ lam in Ici (0 : ℝ), g lam ∂μ_body =
      ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) *
        ENNReal.ofReal ((1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
          ω ^ (d - 1) * (∫ k : α, ‖ψ ω k‖ ^ 2 ∂μ_S))

/-- Directionally averaged squared bare-flat-ground amplification `|S^{d-1}_+|⁻¹ ∫ |ψ/2|² dμ_S`. -/
noncomputable def WilcoxYafaevScatteringData.ampSqDir {d : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData d α) (ω : ℝ) : ℝ :=
  (hemisphereArea d)⁻¹ * ∫ k : α, ‖W.ψ ω k / 2‖ ^ 2 ∂W.μ_S

/-- Constructs `HeatKernelSpectralData d` from printed `WilcoxYafaevScatteringData d α`,
proving `HeatKernelSpectralData.hspectral` via `hspectral_of_wilcox_yafaev`. -/
noncomputable def WilcoxYafaevScatteringData.toHeatKernelSpectralData
    {d : ℕ} {α : Type*} [MeasurableSpace α] (W : WilcoxYafaevScatteringData d α) :
    HeatKernelSpectralData d :=
  Classical.choose (hspectral_of_wilcox_yafaev W.hd W.hρ₀ W.hc₀ W.μ_S W.ψ W.K W.μ_body W.μ_other
    W.hamp_meas W.hspectral_heat W.hwilcox_density)

lemma WilcoxYafaevScatteringData.toHeatKernelSpectralData_spec
    {d : ℕ} {α : Type*} [MeasurableSpace α] (W : WilcoxYafaevScatteringData d α) :
    W.toHeatKernelSpectralData.ρ₀ = W.ρ₀ ∧
    W.toHeatKernelSpectralData.c₀ = W.c₀ ∧
    W.toHeatKernelSpectralData.K = W.K ∧
    W.toHeatKernelSpectralData.μ_other = W.μ_other ∧
    W.toHeatKernelSpectralData.ampSqDir = W.ampSqDir :=
  Classical.choose_spec (hspectral_of_wilcox_yafaev W.hd W.hρ₀ W.hc₀ W.μ_S W.ψ W.K W.μ_body W.μ_other
    W.hamp_meas W.hspectral_heat W.hwilcox_density)

/-! ### Step 4: Cone Radial Neumann Fundamental Solution, Apex Calculation & Blow-Up Rescaling -/

/-- Exact radial Neumann heat kernel on an infinite cone of solid angle `Θ_loc` anchored at the
apex `0`, with constant density `ρ_x` and wave speed `c_x`. -/
noncomputable def coneRadialKernel (d : ℕ) (Θ_loc ρ_x c_x t : ℝ) (x : Euc d) : ℝ :=
  coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * t))

/-- At the apex `x = 0`, `coneRadialKernel` equals `coneHeatKernel`. -/
theorem coneRadialKernel_apex (d : ℕ) (Θ_loc ρ_x c_x t : ℝ) :
    coneRadialKernel d Θ_loc ρ_x c_x t 0 = coneHeatKernel d Θ_loc ρ_x c_x t := by
  simp [coneRadialKernel]

/-- **Cone Neumann boundary condition:** at every point `x` and normal `n` with `⟪x, n⟫ = 0`
(which holds on every cone boundary `∂C \ {0}`), the directional derivative of `coneRadialKernel`
along `n` vanishes identically. -/
theorem coneRadialKernel_neumann_orthog {d : ℕ} (Θ_loc ρ_x c_x t : ℝ) (x n : Euc d)
    (horth : @inner ℝ (Euc d) _ x n = 0) :
    HasFDerivAt (coneRadialKernel d Θ_loc ρ_x c_x t)
      ((-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) •
        (innerSL ℝ x)) x ∧
    ((-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) •
      (innerSL ℝ x)) n = 0 := by
  have hsq : HasFDerivAt (fun y : Euc d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := (hasFDerivAt_id x).norm_sq
    refine h0.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hdiv : HasFDerivAt (fun y : Euc d => -(‖y‖ ^ 2) / (4 * c_x ^ 2 * t))
      ((-(1 / (4 * c_x ^ 2 * t))) • ((2 : ℝ) • innerSL ℝ x)) x := by
    have h1 : (fun y : Euc d => -(‖y‖ ^ 2) / (4 * c_x ^ 2 * t)) =
        fun y : Euc d => (-(1 / (4 * c_x ^ 2 * t))) * (‖y‖ ^ 2) := by
      ext y; ring
    rw [h1]
    exact hsq.const_mul (-(1 / (4 * c_x ^ 2 * t)))
  have hexp : HasFDerivAt (fun y : Euc d => Real.exp (-(‖y‖ ^ 2) / (4 * c_x ^ 2 * t)))
      (Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * t)) •
        ((-(1 / (4 * c_x ^ 2 * t))) • ((2 : ℝ) • innerSL ℝ x))) x :=
    hdiv.exp
  have hfull := hexp.const_mul (coneHeatKernel d Θ_loc ρ_x c_x t)
  refine ⟨?_, ?_⟩
  · have hfun : coneRadialKernel d Θ_loc ρ_x c_x t =
        fun y : Euc d => coneHeatKernel d Θ_loc ρ_x c_x t *
          Real.exp (-(‖y‖ ^ 2) / (4 * c_x ^ 2 * t)) := rfl
    rw [hfun]
    convert hfull using 1
    ext v
    change (-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) * @inner ℝ (Euc d) _ x v =
      coneHeatKernel d Θ_loc ρ_x c_x t *
        (Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * t)) *
          ((-(1 / (4 * c_x ^ 2 * t))) * (2 * @inner ℝ (Euc d) _ x v)))
    unfold coneRadialKernel
    ring
  · change (-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) * @inner ℝ (Euc d) _ x n = 0
    rw [horth, mul_zero]

/-- **Exact unit total mass on the cone:** for `d ∈ {1, 2, 3}` and `Θ_loc, ρ_x, c_x, t > 0`,
integrating `coneRadialKernel` in polar coordinates over the cone `C` of solid angle `Θ_loc`
against density `ρ_x` gives `1`. -/
theorem coneRadialKernel_unit_mass {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x t : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) (ht : 0 < t) :
    ρ_x * Θ_loc *
      (∫ r in Ioi (0 : ℝ),
        r ^ (d - 1) * (coneHeatKernel d Θ_loc ρ_x c_x t *
          Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)))) = 1 := by
  set a : ℝ := (4 * c_x ^ 2 * t)⁻¹
  have ha : 0 < a := inv_pos.2 (by positivity)
  have hrew : (∫ r in Ioi (0 : ℝ),
        r ^ (d - 1) * (coneHeatKernel d Θ_loc ρ_x c_x t *
          Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)))) =
      coneHeatKernel d Θ_loc ρ_x c_x t *
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-a * r ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hexp : -(r ^ 2) / (4 * c_x ^ 2 * t) = -a * r ^ 2 := by
      simp only [a]; ring
    rw [hexp]; ring
  rw [hrew]
  have hgauss := flatHeatKernel_eq_gaussian_integral hd one_pos one_pos ha
  have hflat : flatHeatKernel d 1 1 a = 2 / (4 * Real.pi * a) ^ ((d : ℝ) / 2) := by
    simp [flatHeatKernel]
  rw [hflat] at hgauss
  have hI : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-a * r ^ 2) =
      ((2 * Real.pi) ^ d / (4 * hemisphereArea d)) *
        (2 / (4 * Real.pi * a) ^ ((d : ℝ) / 2)) := by
    have hhem : 0 < hemisphereArea d := by
      rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]
    have h2 : ((2 * Real.pi) ^ d / (4 * hemisphereArea d)) *
        (4 * hemisphereArea d / ((2 * Real.pi) ^ d * 1 * 1 ^ d)) = 1 := by
      have hhem0 : hemisphereArea d ≠ 0 := hhem.ne'
      have hpi0 : (2 * Real.pi) ^ d ≠ 0 := by positivity
      simp only [mul_one, one_pow]
      field_simp
    calc ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-a * r ^ 2)
        = 1 * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-a * r ^ 2) := (one_mul _).symm
      _ = ((2 * Real.pi) ^ d / (4 * hemisphereArea d)) *
            ((4 * hemisphereArea d / ((2 * Real.pi) ^ d * 1 * 1 ^ d)) *
              ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-a * r ^ 2)) := by
            rw [← mul_assoc, h2]
      _ = ((2 * Real.pi) ^ d / (4 * hemisphereArea d)) *
            (2 / (4 * Real.pi * a) ^ ((d : ℝ) / 2)) := by rw [hgauss]
  rw [hI]
  unfold coneHeatKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : 0 < 4 * Real.pi * c_x ^ 2 * t := by positivity
  have hba : 0 < 4 * Real.pi * a := by positivity
  have hprod_base : (4 * Real.pi * c_x ^ 2 * t) * (4 * Real.pi * a) = (2 * Real.pi) ^ 2 := by
    simp only [a]
    have hc0 : c_x ≠ 0 := hc.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp; ring
  have hpow : (4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2) *
      (4 * Real.pi * a) ^ ((d : ℝ) / 2) = (2 * Real.pi) ^ d := by
    rw [← Real.mul_rpow hb.le hba.le, hprod_base]
    have hsq : ((2 * Real.pi) ^ 2) ^ ((d : ℝ) / 2) =
        ((2 * Real.pi) ^ (2 : ℝ)) ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_two]
    rw [hsq, ← Real.rpow_mul (by positivity)]
    have h2 : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
    rw [h2, Real.rpow_natCast]
  have hhem : hemisphereArea d ≠ 0 := by
    rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos.ne']
  have hp1 : (4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hb _).ne'
  have hp2 : (4 * Real.pi * a) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hba _).ne'
  have hΘ0 : Θ_loc ≠ 0 := hΘ.ne'
  have hρ0 : ρ_x ≠ 0 := hρ.ne'
  have hpi0 : (2 * Real.pi) ^ d ≠ 0 := by positivity
  calc ρ_x * Θ_loc *
        ((hemisphereArea d / Θ_loc) *
          (2 / (ρ_x * (4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2))) *
          (((2 * Real.pi) ^ d / (4 * hemisphereArea d)) *
            (2 / (4 * Real.pi * a) ^ ((d : ℝ) / 2))))
      = (2 * Real.pi) ^ d /
          ((4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2) *
            (4 * Real.pi * a) ^ ((d : ℝ) / 2)) := by
          field_simp; ring
    _ = (2 * Real.pi) ^ d / (2 * Real.pi) ^ d := by rw [hpow]
    _ = 1 := div_self hpi0

/-- **Step 4 (Paper p. 16 Step 2):** Derives `ConeBlowupData.hblowup` from the printed
Mosco (1994) / Kuwae–Shioya (2003) / Davies (1989) rescaled unit-time convergence
`t^{d/2} K_t(x₀, x₀) → K_1^{C}(0, 0)` using our exact apex value `coneRadialKernel d Θ_loc ρ_x c_x 1 0`. -/
noncomputable def hblowup_of_mosco_davies {d : ℕ} (S : HeatKernelSpectralData d)
    {Θ_loc ρ_x c_x : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x)
    (hmosco : Tendsto (fun t : ℝ => t ^ ((d : ℝ) / 2) * S.K t)
      (𝓝[>] (0 : ℝ)) (𝓝 (coneRadialKernel d Θ_loc ρ_x c_x 1 0))) :
    ConeBlowupData d S := by
  have hhem : 0 < hemisphereArea d := by
    rcases S.hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]
  have hK1_pos : 0 < coneHeatKernel d Θ_loc ρ_x c_x 1 := by
    unfold coneHeatKernel
    have hbase : 0 < 4 * Real.pi * c_x ^ 2 * 1 := by positivity
    exact mul_pos (div_pos hhem hΘ) (div_pos two_pos (mul_pos hρ (Real.rpow_pos_of_pos hbase _)))
  have hdiv : Tendsto (fun t : ℝ => (t ^ ((d : ℝ) / 2) * S.K t) / coneHeatKernel d Θ_loc ρ_x c_x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [coneRadialKernel_apex] at hmosco
    simpa [div_self hK1_pos.ne'] using hmosco.div_const (coneHeatKernel d Θ_loc ρ_x c_x 1)
  have hscale : ∀ t : ℝ, 0 < t →
      S.K t / coneHeatKernel d Θ_loc ρ_x c_x t =
      (t ^ ((d : ℝ) / 2) * S.K t) / coneHeatKernel d Θ_loc ρ_x c_x 1 := by
    intro t ht
    unfold coneHeatKernel
    have hb1 : 0 < 4 * Real.pi * c_x ^ 2 := by positivity
    have hrpow : (4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2) =
        (4 * Real.pi * c_x ^ 2 * 1) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
      rw [mul_one, Real.mul_rpow hb1.le ht.le]
    rw [hrpow]
    have h1 : (4 * Real.pi * c_x ^ 2 * 1) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    have h2 : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have h3 : hemisphereArea d ≠ 0 := hhem.ne'
    have h4 : Θ_loc ≠ 0 := hΘ.ne'
    have h5 : ρ_x ≠ 0 := hρ.ne'
    field_simp
  refine ⟨Θ_loc, hΘ, ρ_x, c_x, hρ, hc, ?_⟩
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hscale t ht).symm

/-- Normalized power-series part of the modified Bessel function of the first kind:
`besselISeries ν z = ∑_{k=0}^∞ ((z / 2)^2)^k / (k! Γ(k + ν + 1))`. -/
noncomputable def besselISeries (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, ((z / 2) ^ 2) ^ k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

/-- Modified Bessel function of the first kind `I_ν(z) = (z / 2)^ν · besselISeries ν z`. -/
noncomputable def besselI (ν z : ℝ) : ℝ :=
  (z / 2) ^ ν * besselISeries ν z

/-- Bessel order `ν_m` of the `m`-th Neumann angular mode on an infinite `d`-dimensional cone:
ground mode `m = 0` (`μ_0 = 0`) takes the Neumann radial index `(d - 2) / 2` (`-1/2` in `d = 1`),
while every higher mode `m ≥ 1` takes the nonnegative square root `ν_m = √(μ_m + ((d - 2) / 2)^2)`.
In `d = 1`, `μ_m ≥ 0` is permitted (in particular `μ_1 = 0` gives `ν_1 = +1/2` for the odd mode
on the two-point whole-line link `Σ = {±1}`), retaining `2 ν_m - (d - 2) ≥ 2 > 0`; in `d ≥ 2`,
`μ_m > 0` strictly, retaining `2 ν_m - (d - 2) > 0`. -/
noncomputable def coneBesselIndex (d m : ℕ) (μ_val : ℝ) : ℝ :=
  if m = 0 then ((d : ℝ) - 2) / 2
  else Real.sqrt (μ_val + (((d : ℝ) - 2) / 2) ^ 2)

/-- Unit-time on-diagonal radial Bessel mode kernel for a cone Neumann angular mode of order `ν`
at radius `r > 0` (Cheeger 1983, §3; Carslaw–Jaeger 1959). -/
noncomputable def coneModeKernel (d : ℕ) (ρ_x c_x ν r : ℝ) : ℝ :=
  (1 / ρ_x) * (r ^ (2 - (d : ℝ)) / (2 * c_x ^ 2)) *
    Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) *
    besselI ν (r ^ 2 / (2 * c_x ^ 2))

private lemma gamma_nat_add_lower {ν : ℝ} (hν : -1 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ Real.Gamma ((k : ℝ) + ν + 1) := by
  have hx0 : 0 < ν + 1 := by linarith
  have hx1 : 0 < 1 + ν + 1 := by linarith
  refine ⟨min (Real.Gamma (ν + 1)) (Real.Gamma (1 + ν + 1)),
    lt_min (Real.Gamma_pos_of_pos hx0) (Real.Gamma_pos_of_pos hx1), ?_⟩
  have hge1 : ∀ n : ℕ, Real.Gamma (1 + ν + 1) ≤ Real.Gamma ((n + 1 : ℕ) + ν + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have harg : (((n + 1 + 1 : ℕ) : ℝ) + ν + 1) = (((n + 1 : ℕ) : ℝ) + ν + 1) + 1 := by
        push_cast; ring
      have hpos : 0 < ((n + 1 : ℕ) : ℝ) + ν + 1 := by push_cast; linarith
      have hgt1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + ν + 1 := by
        push_cast; linarith
      rw [harg, Real.Gamma_add_one hpos.ne']
      calc Real.Gamma (1 + ν + 1)
          ≤ Real.Gamma (((n + 1 : ℕ) : ℝ) + ν + 1) := ih
        _ = 1 * Real.Gamma (((n + 1 : ℕ) : ℝ) + ν + 1) := (one_mul _).symm
        _ ≤ (((n + 1 : ℕ) : ℝ) + ν + 1) * Real.Gamma (((n + 1 : ℕ) : ℝ) + ν + 1) :=
          mul_le_mul_of_nonneg_right hgt1 (Real.Gamma_pos_of_pos hpos).le
  intro k
  cases k with
  | zero =>
    simp
  | succ n =>
    exact (min_le_right _ _).trans (hge1 n)

private lemma besselISeries_summable {ν : ℝ} (hν : -1 < ν) (z : ℝ) :
    Summable (fun k : ℕ => ((z / 2) ^ 2) ^ k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))) := by
  obtain ⟨c, hc, hcg⟩ := gamma_nat_add_lower hν
  have hdom : Summable (fun k : ℕ => c⁻¹ * (((z / 2) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((z / 2) ^ 2)).mul_left c⁻¹
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
  · have hg : 0 < Real.Gamma ((k : ℝ) + ν + 1) := hc.trans_le (hcg k)
    positivity
  · have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hmul : (k.factorial : ℝ) * c ≤ (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1) :=
      mul_le_mul_of_nonneg_left (hcg k) hkf.le
    have hdiv := div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg (z / 2)) k)
      (mul_pos hkf hc) hmul
    calc ((z / 2) ^ 2) ^ k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))
        ≤ ((z / 2) ^ 2) ^ k / ((k.factorial : ℝ) * c) := hdiv
      _ = c⁻¹ * (((z / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by field_simp

private lemma besselISeries_continuous {ν : ℝ} (hν : -1 < ν) : Continuous (besselISeries ν) := by
  obtain ⟨c, hc, hcg⟩ := gamma_nat_add_lower hν
  rw [continuous_iff_continuousAt]
  intro z₀
  set R : ℝ := |z₀| + 1
  have hR : 0 < R := by positivity
  have hdom : Summable (fun k : ℕ => c⁻¹ * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left c⁻¹
  have hcontOn : ContinuousOn (besselISeries ν) (Metric.closedBall (0 : ℝ) R) := by
    refine continuousOn_tsum (fun k => ?_) hdom (fun k z hz => ?_)
    · exact ((continuous_id.div_const 2).pow 2 |>.pow k).div_const _ |>.continuousOn
    · have hzR : |z| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hz
      have hsq : (z / 2) ^ 2 ≤ (R / 2) ^ 2 := by
        have h1 : |z / 2| ≤ |R / 2| := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hR]
          exact div_le_div_of_nonneg_right hzR (by norm_num)
        exact sq_le_sq.2 h1
      have hg : 0 < Real.Gamma ((k : ℝ) + ν + 1) := hc.trans_le (hcg k)
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ((z / 2) ^ 2) ^ k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))
          ≤ ((R / 2) ^ 2) ^ k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1)) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq k) (by positivity)
        _ ≤ ((R / 2) ^ 2) ^ k / ((k.factorial : ℝ) * c) :=
            div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) k) (mul_pos hkf hc)
              (mul_le_mul_of_nonneg_left (hcg k) hkf.le)
        _ = c⁻¹ * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by field_simp
  have hmem : Metric.closedBall (0 : ℝ) R ∈ 𝓝 z₀ := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z₀ zero_lt_one) fun z hz => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have : |z| ≤ |z - z₀| + |z₀| := by
      calc |z| = |(z - z₀) + z₀| := by ring_nf
        _ ≤ |z - z₀| + |z₀| := abs_add_le _ _
    linarith
  exact hcontOn.continuousAt hmem

private lemma besselISeries_zero (ν : ℝ) : besselISeries ν 0 = 1 / Real.Gamma (ν + 1) := by
  unfold besselISeries
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    have h0 : ((0 : ℝ) / 2) ^ 2 = 0 := by norm_num
    rw [h0, zero_pow hk, zero_div]

private lemma besselISeries_nonneg {ν : ℝ} (hν : -1 < ν) (z : ℝ) : 0 ≤ besselISeries ν z := by
  refine tsum_nonneg fun k => ?_
  have hpos : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG : 0 < Real.Gamma ((k : ℝ) + ν + 1) := Real.Gamma_pos_of_pos hpos
  positivity

private lemma besselISeries_mono_nonneg {ν z₁ z₂ : ℝ} (hν : -1 < ν)
    (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) : besselISeries ν z₁ ≤ besselISeries ν z₂ := by
  refine (besselISeries_summable hν z₁).tsum_le_tsum (fun k => ?_) (besselISeries_summable hν z₂)
  have hpos : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG : 0 < Real.Gamma ((k : ℝ) + ν + 1) := Real.Gamma_pos_of_pos hpos
  have hsq : (z₁ / 2) ^ 2 ≤ (z₂ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz (by norm_num)) 2
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq k) (by positivity)

private lemma coneModeKernel_eq_factor {d : ℕ} {ρ_x c_x ν s : ℝ}
    (hc : 0 < c_x) (hs : 0 < s) :
    coneModeKernel d ρ_x c_x ν s =
      ((1 / ρ_x) * (1 / (2 * c_x ^ 2)) * (4 * c_x ^ 2) ^ (-ν)) *
      (Real.exp (-(s ^ 2) / (2 * c_x ^ 2)) * s ^ (2 * ν - ((d : ℝ) - 2)) *
        besselISeries ν (s ^ 2 / (2 * c_x ^ 2))) := by
  unfold coneModeKernel besselI
  have harg : s ^ 2 / (2 * c_x ^ 2) / 2 = s ^ 2 / (4 * c_x ^ 2) := by ring
  have hspow2 : (s ^ 2) ^ ν = s ^ (2 * ν) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, Nat.cast_ofNat]
  rw [harg, Real.div_rpow (sq_nonneg s) (by positivity : (0 : ℝ) ≤ 4 * c_x ^ 2), hspow2]
  have h4 : (4 * c_x ^ 2) ^ (-ν) = ((4 * c_x ^ 2) ^ ν)⁻¹ := Real.rpow_neg (by positivity) ν
  rw [h4]
  have hs_comb : s ^ (2 - (d : ℝ)) * s ^ (2 * ν) = s ^ (2 * ν - ((d : ℝ) - 2)) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  calc (1 / ρ_x) * (s ^ (2 - (d : ℝ)) / (2 * c_x ^ 2)) * Real.exp (-(s ^ 2) / (2 * c_x ^ 2)) *
        (s ^ (2 * ν) / (4 * c_x ^ 2) ^ ν * besselISeries ν (s ^ 2 / (2 * c_x ^ 2)))
      = ((1 / ρ_x) * (1 / (2 * c_x ^ 2)) * ((4 * c_x ^ 2) ^ ν)⁻¹) *
        (Real.exp (-(s ^ 2) / (2 * c_x ^ 2)) * (s ^ (2 - (d : ℝ)) * s ^ (2 * ν)) *
          besselISeries ν (s ^ 2 / (2 * c_x ^ 2))) := by ring
    _ = _ := by rw [hs_comb]

private lemma coneModeKernel_nonneg {d : ℕ} {ρ_x c_x ν r : ℝ}
    (hρ : 0 < ρ_x) (hc : 0 < c_x) (hν : -1 < ν) (hr : 0 < r) :
    0 ≤ coneModeKernel d ρ_x c_x ν r := by
  rw [coneModeKernel_eq_factor hc hr]
  have hb := besselISeries_nonneg hν (r ^ 2 / (2 * c_x ^ 2))
  positivity

/-- Uniform comparison envelope for every radial Bessel mode kernel on `(0, r₀]`:
because `2 ν - (d - 2) ≥ 0`, `exp(-r² / (2 c_x²)) ≤ 1 = exp(r₀² / (2 c_x²)) exp(-r₀² / (2 c_x²))`,
and `besselISeries ν` is nonnegative and nondecreasing on `[0, ∞)`, every mode term at `r ∈ (0, r₀]`
is bounded by `exp(r₀² / (2 c_x²))` times its nonnegative value at the fixed radius `r₀`. -/
private lemma coneModeKernel_le_at_fixed_radius {d : ℕ} {ρ_x c_x ν r r₀ : ℝ}
    (hρ : 0 < ρ_x) (hc : 0 < c_x) (hν_neg1 : -1 < ν) (hν_ge : ((d : ℝ) - 2) / 2 ≤ ν)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) :
    coneModeKernel d ρ_x c_x ν r ≤
      Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) * coneModeKernel d ρ_x c_x ν r₀ := by
  have hr₀ : 0 < r₀ := hr.trans_le hrr₀
  rw [coneModeKernel_eq_factor hc hr, coneModeKernel_eq_factor hc hr₀]
  have hA : 0 ≤ (1 / ρ_x) * (1 / (2 * c_x ^ 2)) * (4 * c_x ^ 2) ^ (-ν) := by positivity
  have hexp_le : Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) ≤
      Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) * Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2)) := by
    rw [← Real.exp_add, show r₀ ^ 2 / (2 * c_x ^ 2) + -(r₀ ^ 2) / (2 * c_x ^ 2) = 0 by ring,
      Real.exp_zero]
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  have hrpow_le : r ^ (2 * ν - ((d : ℝ) - 2)) ≤ r₀ ^ (2 * ν - ((d : ℝ) - 2)) :=
    Real.rpow_le_rpow hr.le hrr₀ (by linarith)
  have hbess_le : besselISeries ν (r ^ 2 / (2 * c_x ^ 2)) ≤
      besselISeries ν (r₀ ^ 2 / (2 * c_x ^ 2)) :=
    besselISeries_mono_nonneg hν_neg1 (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrr₀ 2) (by positivity))
  have hprod1 : Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) * r ^ (2 * ν - ((d : ℝ) - 2)) ≤
      (Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) * Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2))) *
        r₀ ^ (2 * ν - ((d : ℝ) - 2)) :=
    mul_le_mul hexp_le hrpow_le (by positivity) (by positivity)
  have hprod2 : Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) * r ^ (2 * ν - ((d : ℝ) - 2)) *
        besselISeries ν (r ^ 2 / (2 * c_x ^ 2)) ≤
      Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) *
        (Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2)) * r₀ ^ (2 * ν - ((d : ℝ) - 2)) *
          besselISeries ν (r₀ ^ 2 / (2 * c_x ^ 2))) := by
    have h := mul_le_mul hprod1 hbess_le (besselISeries_nonneg hν_neg1 _) (by positivity)
    linarith [show (Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) * Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2))) *
        r₀ ^ (2 * ν - ((d : ℝ) - 2)) * besselISeries ν (r₀ ^ 2 / (2 * c_x ^ 2)) =
      Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) *
        (Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2)) * r₀ ^ (2 * ν - ((d : ℝ) - 2)) *
          besselISeries ν (r₀ ^ 2 / (2 * c_x ^ 2))) by ring]
  have hmul := mul_le_mul_of_nonneg_left hprod2 hA
  linarith [show ((1 / ρ_x) * (1 / (2 * c_x ^ 2)) * (4 * c_x ^ 2) ^ (-ν)) *
      (Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) *
        (Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2)) * r₀ ^ (2 * ν - ((d : ℝ) - 2)) *
          besselISeries ν (r₀ ^ 2 / (2 * c_x ^ 2)))) =
    Real.exp (r₀ ^ 2 / (2 * c_x ^ 2)) *
      (((1 / ρ_x) * (1 / (2 * c_x ^ 2)) * (4 * c_x ^ 2) ^ (-ν)) *
        (Real.exp (-(r₀ ^ 2) / (2 * c_x ^ 2)) * r₀ ^ (2 * ν - ((d : ℝ) - 2)) *
          besselISeries ν (r₀ ^ 2 / (2 * c_x ^ 2)))) by ring]

private lemma besselISeries_sub_zero_bound {ν R : ℝ} (hν : -1 < ν) (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ℝ, |z| ≤ R → |besselISeries ν z - besselISeries ν 0| ≤ L * z ^ 2 := by
  obtain ⟨c, hc, hcg⟩ := gamma_nat_add_lower hν
  refine ⟨(4 * c)⁻¹ * Real.exp ((R / 2) ^ 2), by positivity, fun z hzR => ?_⟩
  let f : ℕ → ℝ := fun k => ((z / 2) ^ 2) ^ k / ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))
  have hf_sum : Summable f := besselISeries_summable hν z
  have hf0 : f 0 = besselISeries ν 0 := by simp [f, besselISeries_zero]
  have hsplit : besselISeries ν z - besselISeries ν 0 = ∑' k : ℕ, f (k + 1) := by
    change (∑' k, f k) - besselISeries ν 0 = ∑' k, f (k + 1)
    rw [hf_sum.tsum_eq_zero_add, hf0, add_sub_cancel_left]
  have hf_nn : ∀ k : ℕ, 0 ≤ f (k + 1) := fun k => by
    have hg : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) := hc.trans_le (hcg (k + 1))
    dsimp only [f]; positivity
  have hsq : (z / 2) ^ 2 ≤ (R / 2) ^ 2 := by
    have h1 : |z / 2| ≤ |R / 2| := by
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hR]
      exact div_le_div_of_nonneg_right hzR (by norm_num)
    exact sq_le_sq.2 h1
  have hdom_sum : Summable (fun k : ℕ => ((z / 2) ^ 2 * c⁻¹) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left _
  have hle : ∀ k : ℕ, f (k + 1) ≤ ((z / 2) ^ 2 * c⁻¹) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    dsimp only [f]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hkf1 : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hpow : ((z / 2) ^ 2) ^ (k + 1) = (z / 2) ^ 2 * ((z / 2) ^ 2) ^ k := by
      rw [pow_succ, mul_comm]
    have hpow_le : ((z / 2) ^ 2) ^ (k + 1) ≤ (z / 2) ^ 2 * ((R / 2) ^ 2) ^ k := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq k) (sq_nonneg _)
    have hden_le : (k.factorial : ℝ) * c ≤ ((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) :=
      mul_le_mul hkf1 (hcg (k + 1)) hc.le (by positivity)
    have hden_pos : 0 < ((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) :=
      (mul_pos hkf hc).trans_le hden_le
    calc ((z / 2) ^ 2) ^ (k + 1) / (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1))
        ≤ ((z / 2) ^ 2 * ((R / 2) ^ 2) ^ k) / (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + ν + 1)) :=
          div_le_div_of_nonneg_right hpow_le hden_pos.le
      _ ≤ ((z / 2) ^ 2 * ((R / 2) ^ 2) ^ k) / ((k.factorial : ℝ) * c) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hkf hc) hden_le
      _ = ((z / 2) ^ 2 * c⁻¹) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by field_simp
  have hsum_nn : 0 ≤ ∑' k : ℕ, f (k + 1) := tsum_nonneg hf_nn
  have hsum_le : ∑' k : ℕ, f (k + 1) ≤
      ∑' k : ℕ, ((z / 2) ^ 2 * c⁻¹) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
    (hf_sum.comp_injective (add_left_injective 1)).tsum_le_tsum hle hdom_sum
  rw [hsplit, abs_of_nonneg hsum_nn]
  refine hsum_le.trans ?_
  have htsum_exp : (∑' k : ℕ, ((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) = Real.exp ((R / 2) ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, htsum_exp]
  have heq : ((z / 2) ^ 2 * c⁻¹) * Real.exp ((R / 2) ^ 2) =
      ((4 * c)⁻¹ * Real.exp ((R / 2) ^ 2)) * z ^ 2 := by
    field_simp; ring
  exact le_of_eq heq

/-- Classical smooth nonnegative radial Neumann fundamental solution of the constant-coefficient
heat equation `ρ_x ∂_t u = (ρ_x c_x²) Δ u` on an infinite cone of solid angle `Θ_loc` anchored at
the apex `0` (used by `thm_5b_cone_fundamental_solution`). -/
def IsConeHeatFundamentalSol (d : ℕ) (Θ_loc ρ_x c_x : ℝ) (u : ℝ → Euc d → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → ∀ x : Euc d, 0 ≤ u t x) ∧
  (∀ t : ℝ, 0 < t → ContDiff ℝ (⊤ : ℕ∞) (u t)) ∧
  (∀ x : Euc d, ContDiffOn ℝ (⊤ : ℕ∞) (fun t => u t x) (Ioi (0 : ℝ))) ∧
  (∀ t : ℝ, 0 < t → ∀ x : Euc d,
    ρ_x * deriv (fun s => u s x) t =
      (ρ_x * c_x ^ 2) * ∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (u t) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) ∧
  (∀ t : ℝ, 0 < t → ∀ x n : Euc d, @inner ℝ (Euc d) _ x n = 0 →
    fderiv ℝ (u t) x n = 0) ∧
  (∀ t : ℝ, 0 < t → ∀ x y : Euc d, ‖x‖ = ‖y‖ → u t x = u t y) ∧
  (∀ t : ℝ, 0 < t → ∀ e : Euc d, ‖e‖ = 1 →
    ρ_x * Θ_loc * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * u t (r • e)) = 1) ∧
  (∀ r₀ : ℝ, 0 < r₀ → ∀ e : Euc d, ‖e‖ = 1 →
    Tendsto (fun t : ℝ => ρ_x * Θ_loc * ∫ r in Ioi r₀, r ^ (d - 1) * u t (r • e))
      (𝓝[>] (0 : ℝ)) (𝓝 0))

/-- **Printed-theorem input for Theorem 5(b) Step 2 (Mosco 1994; Kuwae–Shioya 2003; Davies 1989;
Cheeger 1983 §3 / Carslaw–Jaeger 1959):**
Supplies the printed literature inputs on the limiting infinite tangent cone `C`:
1. Strong convergence of the rescaled unit-time semigroups on compact subsets `U ⊆ C`
   (Mosco 1994; Kuwae–Shioya 2003);
2. Uniform De Giorgi–Nash–Moser Hölder equicontinuity of the rescaled and limiting two-point
   kernels near `(0, 0)` (Davies 1989);
3. Polar separation-of-variables expansion of the infinite-cone Neumann heat kernel `K_cone_2`
   in Neumann angular eigenmodes `(μ_m, φ_m)` of `-Δ_Σ` with Bessel radial kernels `coneModeKernel`
   (Cheeger 1983, §3; Carslaw–Jaeger 1959).
Does NOT assume pointwise blow-up convergence (`hmosco`), radiality of `K_cone_2`, or the closed-form
apex value `coneHeatKernel` — `toConeBlowupData` **PROVES** both the pointwise limit
`t^{d/2} K(t) → K_cone_2 0 0` and the angular-mode elimination `K_cone_2 0 0 = coneHeatKernel ... 1`! -/
structure MoscoDaviesBlowupData (d : ℕ) (K : ℝ → ℝ) where
  Θ_loc : ℝ
  hΘ_loc : 0 < Θ_loc
  ρ_x : ℝ
  c_x : ℝ
  hρ_x : 0 < ρ_x
  hc_x : 0 < c_x
  /-- Open limiting tangent cone `C_{x_0} ⊆ ℝ^d` with apex `0 ∈ closure C_{x_0}`. -/
  C : Opens (Euc d)
  hC_apex : ∀ r : ℝ, 0 < r → ∃ x ∈ (C : Set (Euc d)), ‖x‖ < r
  /-- Unit direction `ω₀ ∈ C ∩ S^{d-1}` along which the polar angular-mode expansion is evaluated. -/
  ω₀ : Euc d
  hω₀_norm : ‖ω₀‖ = 1
  hω₀_ray : ∀ r : ℝ, 0 < r → r • ω₀ ∈ (C : Set (Euc d))
  /-- Rescaled unit-time Neumann heat kernel `K_rescaled t y z = t^{d/2} K_t(x₀ + √t y, x₀ + √t z)`. -/
  K_rescaled : ℝ → Euc d → Euc d → ℝ
  hK_diag : ∀ t : ℝ, 0 < t → K_rescaled t 0 0 = t ^ ((d : ℝ) / 2) * K t
  hK_rescaled_cont : ∀ U : Set (Euc d), IsCompact U → U ⊆ (C : Set (Euc d)) →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (fun p : Euc d × Euc d => K_rescaled t p.1 p.2) (U ×ˢ U)
  /-- Limiting unit-time two-point Neumann heat kernel `K_1^{C_{x_0}}(y, z)` (NOT assumed radial). -/
  K_cone_2 : Euc d → Euc d → ℝ
  hK_cone_cont : ContinuousOn (fun p : Euc d × Euc d => K_cone_2 p.1 p.2)
    ((C : Set (Euc d)) ×ˢ (C : Set (Euc d)))
  /-- Printed Mosco (1994) / Kuwae–Shioya (2003) strong convergence of unit-time semigroups
  (quadratic form `⟨T_t 1_U, 1_U⟩ → ⟨T_cone 1_U, 1_U⟩` on compact subsets `U ⊆ C`). -/
  hsemigroup : ∀ U : Set (Euc d), IsCompact U → U ⊆ (C : Set (Euc d)) →
    Tendsto (fun t : ℝ => ∫ y in U, ∫ z in U, K_rescaled t y z)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y in U, ∫ z in U, K_cone_2 y z))
  /-- Printed Davies (1989) / De Giorgi–Nash–Moser uniform Hölder equicontinuity near `(0, 0)`. -/
  C_H : ℝ
  α_H : ℝ
  r_H : ℝ
  hC_H : 0 ≤ C_H
  hα_H : 0 < α_H
  hr_H : 0 < r_H
  hholder_rescaled : ∀ U : Set (Euc d), IsCompact U →
    U ⊆ (C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) r_H →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ U, ∀ z ∈ U,
      |K_rescaled t y z - K_rescaled t 0 0| ≤ C_H * (‖y‖ ^ α_H + ‖z‖ ^ α_H)
  hholder_cone : ∀ y ∈ (C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) r_H,
    ∀ z ∈ (C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) r_H,
      |K_cone_2 y z - K_cone_2 0 0| ≤ C_H * (‖y‖ ^ α_H + ‖z‖ ^ α_H)
  /-- Printed Cheeger (1983, §3) / Carslaw–Jaeger (1959) polar separation-of-variables expansion of
  `K_cone_2` along `r • ω₀` in Neumann eigenfunctions `(μ_m, φ_m)` of `-Δ_Σ` on `Σ = C ∩ S^{d-1}`:
  - `m = 0`: constant ground mode `μ_0 = 0`, `φ_0(ω₀)^2 = Θ_loc⁻¹`, radial order `ν_0 = (d - 2)/2`.
  - `m > 0`: higher modes with `ν_m = +√(μ_m + ((d - 2)/2)^2)`; in `d = 1`, `μ_m ≥ 0` is allowed
    (with `ν_m = +1/2` when `μ_m = 0`, covering the second zero eigenvalue / odd mode on the
    two-point whole-line link `Σ = {±1}`), while for `d ≥ 2`, `μ_m > 0` strictly. In both cases
    the radial exponent `2 ν_m - (d - 2)` is strictly positive.
  - Convergence (`hcone_summable`) is asked only at a single fixed radius `r₀ > 0`; Lean proves
    the uniform summable dominating envelope on `(0, r₀]` by comparison with the nonnegative series
    at `r₀` (`coneModeKernel_le_at_fixed_radius`). -/
  μ_ang : ℕ → ℝ
  hμ_zero : μ_ang 0 = 0
  hμ_nonneg : ∀ m : ℕ, 0 < m → 0 ≤ μ_ang m
  hμ_pos : 2 ≤ d → ∀ m : ℕ, 0 < m → 0 < μ_ang m
  φ_sq : ℕ → ℝ
  hφ_zero : φ_sq 0 = Θ_loc⁻¹
  hφ_nonneg : ∀ m : ℕ, 0 ≤ φ_sq m
  hcone_expansion : ∀ r : ℝ, 0 < r →
    K_cone_2 (r • ω₀) (r • ω₀) =
      ∑' m : ℕ, φ_sq m * coneModeKernel d ρ_x c_x (coneBesselIndex d m (μ_ang m)) r
  hcone_summable : ∃ r₀ : ℝ, 0 < r₀ ∧
    Summable (fun m : ℕ => φ_sq m * coneModeKernel d ρ_x c_x (coneBesselIndex d m (μ_ang m)) r₀)

/-! ### Step 6: Footprint Mobility Continuity & Fatou's Lemma Body-Wave Lower Bound -/

/-- **Step 6a (Lax–Milgram continuity of `Y_φ(η)` in `φ`):**
For any `FootprintResolventSpace V B` and `η > 0`, if `φ_n → φ` in `B`, then `Y_{φ_n}(η) → Y_φ(η)`. -/
theorem footprint_real_mobility_tendsto {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) {η : ℝ} (hη : 0 < η)
    {φ : B} {φ_n : ℕ → B} (hφ_tend : Tendsto φ_n atTop (𝓝 φ))
    {v : V} (hv : IsRealFootprintSol F φ η v)
    {v_n : ℕ → V} (hv_n : ∀ n, IsRealFootprintSol F (φ_n n) η (v_n n)) :
    Tendsto (fun n => @inner ℝ B _ (φ_n n) (F.trace (v_n n))) atTop
      (𝓝 (@inner ℝ B _ φ (F.trace v))) := by
  set c : ℝ := min (1 / η) η
  have hc : 0 < c := lt_min (one_div_pos.2 hη) hη
  have hck : 0 < c * F.κ_min := mul_pos hc F.hκ_min
  have hcoerc_eta : ∀ u : V, c * F.κ_min * ‖u‖ ^ 2 ≤
      (1 / η) * F.aForm u u + η * F.mForm u u := by
    intro u
    have h1 : c * F.aForm u u ≤ (1 / η) * F.aForm u u :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (F.ha_nonneg u)
    have h2 : c * F.mForm u u ≤ η * F.mForm u u :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (F.hm_nonneg u)
    have h3 := mul_le_mul_of_nonneg_left (F.hcoerc u) hc.le
    linarith
  have hlip : ∀ n : ℕ, ‖v_n n - v‖ ≤ (‖F.trace‖ / (c * F.κ_min)) * ‖φ_n n - φ‖ := by
    intro n
    have hdiff : (1 / η) * F.aForm (v_n n - v) (v_n n - v) +
        η * F.mForm (v_n n - v) (v_n n - v) =
        @inner ℝ B _ (φ_n n - φ) (F.trace (v_n n - v)) := by
      have h1 := hv_n n (v_n n - v)
      have h2 := hv (v_n n - v)
      have ha : F.aForm (v_n n - v) (v_n n - v) =
          F.aForm (v_n n) (v_n n - v) - F.aForm v (v_n n - v) := by
        rw [map_sub F.aForm (v_n n) v]; rfl
      have hm : F.mForm (v_n n - v) (v_n n - v) =
          F.mForm (v_n n) (v_n n - v) - F.mForm v (v_n n - v) := by
        rw [map_sub F.mForm (v_n n) v]; rfl
      rw [ha, hm, inner_sub_left]
      linarith
    have hcs : @inner ℝ B _ (φ_n n - φ) (F.trace (v_n n - v)) ≤
        ‖φ_n n - φ‖ * (‖F.trace‖ * ‖v_n n - v‖) := by
      calc @inner ℝ B _ (φ_n n - φ) (F.trace (v_n n - v))
          ≤ ‖φ_n n - φ‖ * ‖F.trace (v_n n - v)‖ := real_inner_le_norm _ _
        _ ≤ ‖φ_n n - φ‖ * (‖F.trace‖ * ‖v_n n - v‖) :=
          mul_le_mul_of_nonneg_left (F.trace.le_opNorm _) (norm_nonneg _)
    have hle : c * F.κ_min * ‖v_n n - v‖ ^ 2 ≤ ‖φ_n n - φ‖ * ‖F.trace‖ * ‖v_n n - v‖ := by
      linarith [hcoerc_eta (v_n n - v)]
    by_cases h0 : ‖v_n n - v‖ = 0
    · rw [h0]
      exact mul_nonneg (div_nonneg (norm_nonneg _) hck.le) (norm_nonneg _)
    · have hpos : 0 < ‖v_n n - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : c * F.κ_min * ‖v_n n - v‖ ≤ ‖φ_n n - φ‖ * ‖F.trace‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀' hck]
      linarith
  have hv_tend : Tendsto v_n atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop] at hφ_tend ⊢
    intro ε hε
    set K : ℝ := ‖F.trace‖ / (c * F.κ_min) + 1
    have hK : 0 < K := add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) hck.le) one_pos
    obtain ⟨N, hN⟩ := hφ_tend (ε / K) (div_pos hε hK)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hlip n
    have h2 : ‖φ_n n - φ‖ < ε / K := by simpa [dist_eq_norm] using hN n hn
    have h3 : (‖F.trace‖ / (c * F.κ_min)) * ‖φ_n n - φ‖ ≤ K * ‖φ_n n - φ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 : K * ‖φ_n n - φ‖ < ε := (lt_div_iff₀' hK).1 h2
    linarith
  exact hφ_tend.inner (F.trace.continuous.tendsto v |>.comp hv_tend)

/-- **Step 6b (Paper p. 16 Step 3 — Fatou truncation to all `φ ∈ L² ∩ L¹`):**
Given the printed Wilcox/Yafaev Plancherel body-wave lower bound on compactly supported
truncations `φ_n → φ`, if the boundary pairings converge pointwise `f_n ω → f ω` for `ω > 0`
and `Y_{φ_n}(η) → Y_φ(η)` (proved in `footprint_real_mobility_tendsto` above), then by Fatou's
lemma (`MeasureTheory.lintegral_liminf_le`) the Theorem 5(c) body-wave lower bound (2.33) holds. -/
theorem footprint_body_lower_of_compact_fatou
    {η C_norm Y_phi : ℝ} (hη : 0 < η) (hC : 0 ≤ C_norm)
    {Y_n : ℕ → ℝ} (hY_tend : Tendsto Y_n atTop (𝓝 Y_phi))
    {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfn_meas : ∀ n, Measurable (f_n n))
    (hfn_nonneg : ∀ n, ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ f_n n ω)
    (hf_nonneg : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ f ω)
    (hf_int : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f ω) (Ioi (0 : ℝ)) volume)
    (hfn_int : ∀ n, IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f_n n ω) (Ioi (0 : ℝ)) volume)
    (hfn_tend : ∀ ω ∈ Ioi (0 : ℝ), Tendsto (fun n => f_n n ω) atTop (𝓝 (f ω)))
    (hbound_n : ∀ n, C_norm * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_n n ω) ≤ Y_n n) :
    C_norm * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f ω) ≤ Y_phi := by
  by_cases hC0 : C_norm = 0
  · subst hC0
    simp only [zero_mul] at hbound_n ⊢
    exact ge_of_tendsto hY_tend (Filter.Eventually.of_forall hbound_n)
  have hCpos : 0 < C_norm := lt_of_le_of_ne hC (Ne.symm hC0)
  have hker_nonneg : ∀ ω : ℝ, 0 ≤ η / (η ^ 2 + ω ^ 2) := fun ω => by positivity
  let g_n : ℕ → ℝ → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f_n n ω)
  let g : ℝ → ℝ≥0∞ := fun ω => ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f ω)
  have hker_meas : Measurable (fun ω : ℝ => η / (η ^ 2 + ω ^ 2)) :=
    measurable_const.div (measurable_const.add (measurable_id.pow_const 2))
  have hg_meas : ∀ n, Measurable (g_n n) := fun n =>
    ENNReal.continuous_ofReal.measurable.comp (hker_meas.mul (hfn_meas n))
  have hfatou := lintegral_liminf_le (μ := volume.restrict (Ioi (0 : ℝ))) (u := atTop) hg_meas
  have hliminf_eq : ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)),
      g ω = liminf (fun n => g_n n ω) atTop := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => ?_
    have ht : Tendsto (fun n => g_n n ω) atTop (𝓝 (g ω)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hfn_tend ω hω).const_mul _)
    exact ht.liminf_eq.symm
  have hI_eq : ∫⁻ ω in Ioi (0 : ℝ), g ω =
      ENNReal.ofReal (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f ω) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
        mul_nonneg (hker_nonneg ω) (hf_nonneg ω hω))).symm
  have hIn_eq : ∀ n, ∫⁻ ω in Ioi (0 : ℝ), g_n n ω =
      ENNReal.ofReal (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_n n ω) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (hfn_int n)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
        mul_nonneg (hker_nonneg ω) (hfn_nonneg n ω hω))).symm
  have hlim_le : liminf (fun n => ∫⁻ ω in Ioi (0 : ℝ), g_n n ω) atTop ≤
      ENNReal.ofReal (Y_phi / C_norm) := by
    have hYdiv : Tendsto (fun n => ENNReal.ofReal (Y_n n / C_norm)) atTop
        (𝓝 (ENNReal.ofReal (Y_phi / C_norm))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hY_tend.div_const C_norm)
    rw [← hYdiv.liminf_eq]
    refine liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    rw [hIn_eq n]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hCpos).2 (hbound_n n))
  have hle_enn : ENNReal.ofReal (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f ω) ≤
      ENNReal.ofReal (Y_phi / C_norm) := by
    calc ENNReal.ofReal (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f ω)
        = ∫⁻ ω in Ioi (0 : ℝ), g ω := hI_eq.symm
      _ = ∫⁻ ω in Ioi (0 : ℝ), liminf (fun n => g_n n ω) atTop := lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun n => ∫⁻ ω in Ioi (0 : ℝ), g_n n ω) atTop := hfatou
      _ ≤ ENNReal.ofReal (Y_phi / C_norm) := hlim_le
  have hY_nonneg : 0 ≤ Y_phi / C_norm := by
    refine div_nonneg ?_ hCpos.le
    refine ge_of_tendsto hY_tend (Filter.Eventually.of_forall fun n => ?_)
    exact le_trans (mul_nonneg hC (setIntegral_nonneg measurableSet_Ioi fun ω hω =>
      mul_nonneg (hker_nonneg ω) (hfn_nonneg n ω hω))) (hbound_n n)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hY_nonneg).1 hle_enn
  exact (le_div_iff₀' hCpos).1 hreal

/-! ### Steps 2 & 3: Infinite Volume, `λ = 0` Vanishing, Weak Helmholtz Face-Crossing, and `μ_other = 0` -/

/-- **Step 3a (Paper p. 16 Step 1):** Every compactly supported perturbation `D` of the flat
half-space `ℝ^{k+1}_+` has infinite Lebesgue measure (`volume D = ⊤`), so no nonzero constant
function lies in `L²(D)`. -/
theorem volume_halfSpace_perturbation_eq_top {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R) :
    volume (D : Set (Euc (k + 1))) = ⊤ := by
  have hball_pos : 0 < volume (Metric.ball (0 : Euc (k + 1)) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hball_ne0 : volume (Metric.ball (0 : Euc (k + 1)) 1) ≠ 0 := hball_pos.ne'
  have hball_lt_top : volume (Metric.ball (0 : Euc (k + 1)) 1) < ⊤ :=
    measure_ball_lt_top
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set v0 : ℝ := (volume (Metric.ball (0 : Euc (k + 1)) 1)).toReal
  have hv0_pos : 0 < v0 := ENNReal.toReal_pos hball_ne0 hball_lt_top.ne
  set r : ℝ := max ((M : ℝ) / v0) 1
  have hr_ge1 : 1 ≤ r := le_max_right _ _
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr_ge1
  let c : Euc (k + 1) := (R + 2 * r) • EuclideanSpace.single (Fin.last k) (1 : ℝ)
  have hsub : Metric.ball c r ⊆ (D : Set (Euc (k + 1))) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : |x (Fin.last k) - c (Fin.last k)| < r :=
      lt_of_le_of_lt (PiLp.norm_apply_le (x - c) (Fin.last k)) hx
    have hc_last : c (Fin.last k) = R + 2 * r := by
      simp [c]
    rw [hc_last, abs_lt] at hcoord
    have hx_last : R + r < x (Fin.last k) := by linarith
    have hx_pos : 0 < x (Fin.last k) := by linarith [hD.hR]
    have hx_norm : R < ‖x‖ := by
      have h1 : |x (Fin.last k)| ≤ ‖x‖ := PiLp.norm_apply_le x (Fin.last k)
      rw [abs_of_pos hx_pos] at h1
      linarith
    exact (hD.hext x hx_norm).2 hx_pos
  have hvol_ball : volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ (k + 1)) * volume (Metric.ball (0 : Euc (k + 1)) 1) := by
    rw [Measure.addHaar_ball volume c hr_pos.le]
    simp
  have hM_le : (M : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (k + 1)) * volume (Metric.ball (0 : Euc (k + 1)) 1) := by
    rw [← ENNReal.ofReal_toReal hball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : (M : ℝ) / v0 ≤ r := le_max_left _ _
    have hr2 : r ≤ r ^ (k + 1) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (k + 1) := pow_le_pow_right₀ hr_ge1 (Nat.succ_le_succ (Nat.zero_le k))
    have hmul : (M : ℝ) ≤ r * v0 := (div_le_iff₀ hv0_pos).1 hr1
    nlinarith
  exact hM_le.trans (hvol_ball ▸ measure_mono hsub)

/-- No nonzero constant function lies in `L²(D)` on an infinite-volume half-space perturbation `D`. -/
theorem const_eq_zero_of_memLp_halfSpace_perturbation {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R) {c : ℝ}
    (hmem : MemLp (fun _ : Euc (k + 1) => c) 2 (volume.restrict (D : Set (Euc (k + 1))))) :
    c = 0 := by
  by_contra hc
  have hfin : (volume.restrict (D : Set (Euc (k + 1)))) Set.univ < ⊤ := by
    have h := (memLp_const_iff (p := (2 : ℝ≥0∞)) (by norm_num)).1 hmem
    exact h.resolve_left hc
  rw [Measure.restrict_apply_univ, volume_halfSpace_perturbation_eq_top hD] at hfin
  exact lt_irrefl ⊤ hfin

/-- Weak Helmholtz equation `Δ u + lam • u = 0` on an open set `U ⊆ ℝ^d` against `C_c^∞(U)`. -/
def IsWeakHelmholtzOn {d : ℕ} (U : Opens (Euc d)) (lam : ℝ) (u : Euc d → ℝ) : Prop :=
  LocallyIntegrableOn u (U : Set (Euc d)) volume ∧
  ∀ (φ : Euc d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ (U : Set (Euc d)) →
    ∫ x in (U : Set (Euc d)),
      u x * (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) +
        lam * φ x) = 0

/-- Helper: multiplying a locally integrable function on an open set `B` by a continuous function
with compact support inside `B` is integrable on `B`. -/
private lemma integrableOn_mul_of_locallyIntegrableOn_compactSupport {d : ℕ} {B : Opens (Euc d)}
    {u ψ : Euc d → ℝ}
    (hu : LocallyIntegrableOn u (B : Set (Euc d)) volume)
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ (B : Set (Euc d))) :
    IntegrableOn (fun x => u x * ψ x) (B : Set (Euc d)) volume := by
  have huK : IntegrableOn u (tsupport ψ) volume :=
    (hu.mono_set hψ_sub).integrableOn_isCompact hψ_cs
  have hmulK : IntegrableOn (fun x => u x * ψ x) (tsupport ψ) volume := by
    obtain ⟨M, hM⟩ := hψ_cont.norm.bounded_above_of_compact_support hψ_cs.norm
    have hM' : ∀ x, ‖ψ x‖ ≤ max M 0 := fun x => le_trans (by simpa using hM x) (le_max_left M 0)
    exact (huK.norm.const_mul (max M 0)).mono'
      (huK.aestronglyMeasurable.mul hψ_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM' x) (norm_nonneg _))
  have hsupp_sub : Function.support (fun x => u x * ψ x) ⊆ tsupport ψ :=
    fun x hx => subset_tsupport ψ fun h0 => hx (by simp [h0])
  have hint_all : Integrable (fun x => u x * ψ x) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp_sub).1 hmulK
  exact hint_all.integrableOn

/-- Helper: `tsupport` of directional derivative `x ↦ fderiv ℝ φ x (e_i)` is contained in
`tsupport φ`. -/
private lemma tsupport_fderiv_apply_subset {d : ℕ} {φ : Euc d → ℝ} (i : Fin d) :
    tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆ tsupport φ := by
  let L : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have h1 : tsupport (L ∘ fderiv ℝ φ) ⊆ tsupport (fderiv ℝ φ) :=
    tsupport_comp_subset (map_zero L) (fderiv ℝ φ)
  exact h1.trans (tsupport_fderiv_subset ℝ)

/-- Helper: finite sum of `IntegrableOn` functions is `IntegrableOn`. -/
private lemma integrableOn_finset_sum_aux {d : ℕ} {ι : Type*} (s : Finset ι)
    {B : Set (Euc d)} {f : ι → Euc d → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) B volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) B volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact hfa.add hft

/-- Helper: integral of a finite sum equals sum of integrals. -/
private lemma setIntegral_finset_sum_aux {d : ℕ} {ι : Type*} (s : Finset ι)
    {B : Set (Euc d)} {f : ι → Euc d → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) B volume) :
    ∫ x in B, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in B, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft_each : ∀ i ∈ t, IntegrableOn (f i) B volume :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hft := integrableOn_finset_sum_aux t hft_each
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add hfa hft, ih hft_each, Finset.sum_insert ha]

/-- **Step 2 (Paper p. 16 Step 1 — face-crossing lemma):**
On a piecewise-constant subdomain partition `(Ω_i, ρ_i, κ_i)` (`κ_i > 0`), if `u ∈ H¹(D)` is a
weak eigenfunction with weak gradient `g`, `u = 0` and `g = 0` a.e. on subdomain `Ω_i`, and
`B ⊆ D` is an open ball straddling the shared `(d-1)`-face (`volume (B \ (Ω_i ∪ Ω_j)) = 0`),
then `u` satisfies the constant-coefficient weak Helmholtz equation
`IsWeakHelmholtzOn B (lam * ρ_j / κ_j) u` on ALL of `B`. -/
theorem face_crossing_weak_helmholtz_on_ball {d : ℕ} {D B Ω_i Ω_j : Opens (Euc d)}
    (hBD : B ≤ D)
    {ρ κ : Euc d → ℝ} {ρ_j κ_j lam : ℝ} (hκ_j : 0 < κ_j)
    (hρ_j : ∀ᵐ x ∂volume.restrict (Ω_j : Set (Euc d)), ρ x = ρ_j)
    (hκ_eq : ∀ᵐ x ∂volume.restrict (Ω_j : Set (Euc d)), κ x = κ_j)
    (hB_cover : volume ((B : Set (Euc d)) \ ((Ω_i : Set (Euc d)) ∪ (Ω_j : Set (Euc d)))) = 0)
    {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu_loc : LocallyIntegrableOn u (B : Set (Euc d)) volume)
    (hg_loc : LocallyIntegrableOn g (B : Set (Euc d)) volume)
    (hwg : IsWeakGrad D u g)
    (heig : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (D : Set (Euc d)) →
      ∫ x in (D : Set (Euc d)),
        κ x * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      lam * ∫ x in (D : Set (Euc d)), ρ x * u x * φ x)
    (hu_i : u =ᵐ[volume.restrict (Ω_i : Set (Euc d))] 0)
    (hg_i : g =ᵐ[volume.restrict (Ω_i : Set (Euc d))] 0) :
    IsWeakHelmholtzOn B (lam * ρ_j / κ_j) u := by
  refine ⟨hu_loc, fun φ hφ hcs hsubB => ?_⟩
  have hsubD : tsupport φ ⊆ (D : Set (Euc d)) := hsubB.trans hBD
  have hB_ae_in : ∀ᵐ x ∂volume.restrict (B : Set (Euc d)),
      x ∈ (Ω_i : Set (Euc d)) ∨ x ∈ (Ω_j : Set (Euc d)) := by
    rw [ae_restrict_iff' B.isOpen.measurableSet]
    have hnull : ∀ᵐ x ∂volume, x ∉ (B : Set (Euc d)) \ ((Ω_i : Set (Euc d)) ∪ (Ω_j : Set (Euc d))) :=
      ae_iff.2 (by convert hB_cover using 2; ext a; simp [Set.mem_union, not_or])
    filter_upwards [hnull] with x hx hxB
    by_contra hnot
    exact hx ⟨hxB, hnot⟩
  have hκ_B : ∀ᵐ x ∂volume.restrict (B : Set (Euc d)),
      κ x * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      κ_j * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_right : (B : Set (Euc d)) ∩ (Ω_i : Set (Euc d)) ⊆ (Ω_i : Set (Euc d))) hg_i
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_right : (B : Set (Euc d)) ∩ (Ω_j : Set (Euc d)) ⊆ (Ω_j : Set (Euc d))) hκ_eq
    rw [ae_restrict_iff' B.isOpen.measurableSet] at hB_ae_in ⊢
    rw [ae_restrict_iff' (B.isOpen.inter Ω_i.isOpen).measurableSet] at h1
    rw [ae_restrict_iff' (B.isOpen.inter Ω_j.isOpen).measurableSet] at h2
    filter_upwards [hB_ae_in, h1, h2] with x hx hxi hxj hxB
    rcases hx hxB with hi | hj
    · have hgx : g x = 0 := hxi ⟨hxB, hi⟩
      simp [hgx]
    · rw [hxj ⟨hxB, hj⟩]
  have hρ_B : ∀ᵐ x ∂volume.restrict (B : Set (Euc d)),
      ρ x * u x * φ x = ρ_j * u x * φ x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_right : (B : Set (Euc d)) ∩ (Ω_i : Set (Euc d)) ⊆ (Ω_i : Set (Euc d))) hu_i
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_right : (B : Set (Euc d)) ∩ (Ω_j : Set (Euc d)) ⊆ (Ω_j : Set (Euc d))) hρ_j
    rw [ae_restrict_iff' B.isOpen.measurableSet] at hB_ae_in ⊢
    rw [ae_restrict_iff' (B.isOpen.inter Ω_i.isOpen).measurableSet] at h1
    rw [ae_restrict_iff' (B.isOpen.inter Ω_j.isOpen).measurableSet] at h2
    filter_upwards [hB_ae_in, h1, h2] with x hx hxi hxj hxB
    rcases hx hxB with hi | hj
    · have hux : u x = 0 := hxi ⟨hxB, hi⟩
      simp [hux]
    · rw [hxj ⟨hxB, hj⟩]
  have hD_to_B_left : ∫ x in (D : Set (Euc d)),
        κ x * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in (B : Set (Euc d)),
        κ x * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hBD ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun hm => hx.2 (hsubB hm)
    have hfd : fderiv ℝ φ x = 0 := by
      have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      simpa using h0.fderiv_eq
    simp [hfd]
  have hD_to_B_right : ∫ x in (D : Set (Euc d)), ρ x * u x * φ x =
      ∫ x in (B : Set (Euc d)), ρ x * u x * φ x := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hBD ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun hm => hx.2 (hsubB hm)
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [h0]
  have hweak_B : κ_j * (∫ x in (B : Set (Euc d)),
        ∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      lam * ρ_j * (∫ x in (B : Set (Euc d)), u x * φ x) := by
    have h0 := heig φ hφ hcs hsubD
    rw [hD_to_B_left, hD_to_B_right, integral_congr_ae hκ_B, integral_congr_ae hρ_B,
      integral_const_mul] at h0
    have hmul : ∫ x in (B : Set (Euc d)), ρ_j * u x * φ x =
        ρ_j * ∫ x in (B : Set (Euc d)), u x * φ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun B.is_open'.measurableSet fun x _ => by ring
    rw [hmul] at h0
    linarith
  have hterm : ∀ i : Fin d,
      ∫ x in (B : Set (Euc d)),
        u x * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) =
      - ∫ x in (B : Set (Euc d)), g x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro i
    let ψ : Euc d → ℝ := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        (hφ.fderiv_right (by simp))
    have hψ_cs : HasCompactSupport ψ := by
      have h0 : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) 0 = 0 := map_zero _
      exact (hcs.fderiv ℝ).comp_left h0
    have hψ_subB : tsupport ψ ⊆ (B : Set (Euc d)) :=
      (tsupport_fderiv_apply_subset i).trans hsubB
    have hwg_i := hwg ψ hψ_cd hψ_cs (hψ_subB.trans hBD) i
    have hL : ∫ x in (D : Set (Euc d)), u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        ∫ x in (B : Set (Euc d)), u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hBD ?_
      refine Filter.Eventually.of_forall fun x hx => ?_
      have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hm => hx.2 (hψ_subB hm))
      have hfd : fderiv ℝ ψ x = 0 := by simpa using h0.fderiv_eq
      simp [hfd]
    have hR : ∫ x in (D : Set (Euc d)), g x i * ψ x =
        ∫ x in (B : Set (Euc d)), g x i * ψ x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hBD ?_
      refine Filter.Eventually.of_forall fun x hx => ?_
      have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hψ_subB hm))
      simp [h0]
    rw [hL, hR] at hwg_i
    exact hwg_i
  have hint_u2 : ∀ i : Fin d, IntegrableOn (fun x =>
      u x * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) (B : Set (Euc d)) volume := by
    intro i
    let ψ : Euc d → ℝ := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
        (hφ.fderiv_right (by simp))
    have hψ_cs : HasCompactSupport ψ := by
      have h0 : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) 0 = 0 := map_zero _
      exact (hcs.fderiv ℝ).comp_left h0
    have hψ_subB : tsupport ψ ⊆ (B : Set (Euc d)) :=
      (tsupport_fderiv_apply_subset i).trans hsubB
    have h2_cont : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
      (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have h2_cs : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) := by
      have h0 : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) 0 = 0 := map_zero _
      exact (hψ_cs.fderiv ℝ).comp_left h0
    have h2_subB : tsupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) ⊆ (B : Set (Euc d)) :=
      (tsupport_fderiv_apply_subset i).trans hψ_subB
    exact integrableOn_mul_of_locallyIntegrableOn_compactSupport hu_loc h2_cont h2_cs h2_subB
  have hint_uφ : IntegrableOn (fun x => u x * (lam * ρ_j / κ_j * φ x)) (B : Set (Euc d)) volume := by
    have hcont : Continuous (fun x => lam * ρ_j / κ_j * φ x) := continuous_const.mul hφ.continuous
    have hcs' : HasCompactSupport (fun x => lam * ρ_j / κ_j * φ x) := hcs.mul_left
    have hsub' : tsupport (fun x => lam * ρ_j / κ_j * φ x) ⊆ (B : Set (Euc d)) :=
      (tsupport_mul_subset_right (f := fun _ => lam * ρ_j / κ_j) (g := φ)).trans hsubB
    exact integrableOn_mul_of_locallyIntegrableOn_compactSupport hu_loc hcont hcs' hsub'
  have hint_g : ∀ i : Fin d, IntegrableOn (fun x =>
      g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) (B : Set (Euc d)) volume := by
    intro i
    have hgi : LocallyIntegrableOn (fun x => g x i) (B : Set (Euc d)) volume := by
      intro x hx
      obtain ⟨s, hs, hints⟩ := hg_loc x hx
      exact ⟨s, hs, (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hints⟩
    have hfd_cont : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfd_cs : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      have h0 : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) 0 = 0 := map_zero _
      exact (hcs.fderiv ℝ).comp_left h0
    have hfd_subB : tsupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) ⊆ (B : Set (Euc d)) :=
      (tsupport_fderiv_apply_subset i).trans hsubB
    exact integrableOn_mul_of_locallyIntegrableOn_compactSupport hgi hfd_cont hfd_cs hfd_subB
  have hsum_u : ∫ x in (B : Set (Euc d)),
        u x * (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) =
      - ∫ x in (B : Set (Euc d)),
          ∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have h1 : (fun x => u x * ∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) =
        fun x => ∑ i : Fin d, u x *
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) := by
      ext x; rw [Finset.mul_sum]
    rw [h1, setIntegral_finset_sum_aux Finset.univ (fun i _ => hint_u2 i),
      setIntegral_finset_sum_aux Finset.univ (fun i _ => hint_g i), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hsplit_int : ∫ x in (B : Set (Euc d)),
        u x * (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) +
          lam * ρ_j / κ_j * φ x) =
      (∫ x in (B : Set (Euc d)),
        u x * (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1))) +
      (lam * ρ_j / κ_j) * ∫ x in (B : Set (Euc d)), u x * φ x := by
    have hmul : (fun x => u x * (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) +
          lam * ρ_j / κ_j * φ x)) =
        fun x => u x * (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) +
          u x * (lam * ρ_j / κ_j * φ x) := by
      ext x; ring
    have hint_sum : IntegrableOn (fun x => u x * ∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) (B : Set (Euc d)) volume := by
      have h1 : (fun x => u x * ∑ i : Fin d,
            fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)) =
          fun x => ∑ i : Fin d, u x *
            fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1) := by ext x; rw [Finset.mul_sum]
      rw [h1]
      exact integrableOn_finset_sum_aux Finset.univ fun i _ => hint_u2 i
    rw [hmul, integral_add hint_sum hint_uφ]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun B.is_open'.measurableSet fun x _ => by ring
  rw [hsplit_int, hsum_u]
  have hκ0 : κ_j ≠ 0 := hκ_j.ne'
  have hdiv : ∫ x in (B : Set (Euc d)),
        ∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      (lam * ρ_j / κ_j) * ∫ x in (B : Set (Euc d)), u x * φ x := by
    field_simp
    linarith
  linarith

/-! ### Step 4 Bonus: Exact Heat Equation `ρ_x ∂_t u = (ρ_x c_x²) Δ u` for `coneRadialKernel` -/

/-- **Exact radial cone heat equation:** for `d ∈ {1, 2, 3}`, `Θ_loc, ρ_x, c_x, t > 0`, and every
`x ∈ ℝ^d`, `coneRadialKernel` solves `ρ_x ∂_t u(t, x) = (ρ_x c_x²) Δ u(t, x)` identically. -/
theorem coneRadialKernel_solves_heat_eq {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x t : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) (ht : 0 < t)
    (x : Euc d) :
    ρ_x * deriv (fun s => coneRadialKernel d Θ_loc ρ_x c_x s x) t =
      (ρ_x * c_x ^ 2) * ∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (coneRadialKernel d Θ_loc ρ_x c_x t) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
  have hc0 : c_x ≠ 0 := hc.ne'
  have ht0 : t ≠ 0 := ht.ne'
  set A : ℝ := coneHeatKernel d Θ_loc ρ_x c_x t
  set E : ℝ := Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * t))
  set u0 : ℝ := coneRadialKernel d Θ_loc ρ_x c_x t x
  -- Time derivative of coneRadialKernel at t > 0
  have ht_deriv : HasDerivAt (fun s => coneRadialKernel d Θ_loc ρ_x c_x s x)
      ((-(d : ℝ) / (2 * t) + ‖x‖ ^ 2 / (4 * c_x ^ 2 * t ^ 2)) * u0) t := by
    set C0 : ℝ := (hemisphereArea d / Θ_loc) * (2 / (ρ_x * (4 * Real.pi * c_x ^ 2) ^ ((d : ℝ) / 2)))
    have hK_eq : ∀ s : ℝ, 0 < s → coneHeatKernel d Θ_loc ρ_x c_x s = C0 * s ^ (-((d : ℝ) / 2)) := by
      intro s hs
      unfold coneHeatKernel
      have hb : 0 < 4 * Real.pi * c_x ^ 2 := by positivity
      rw [Real.mul_rpow hb.le hs.le, Real.rpow_neg hs.le]
      simp only [C0]
      have h1 : (4 * Real.pi * c_x ^ 2) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      have h2 : s ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp
    have hK_deriv : HasDerivAt (fun s => coneHeatKernel d Θ_loc ρ_x c_x s)
        ((-(d : ℝ) / (2 * t)) * A) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ (-((d : ℝ) / 2)))
          ((-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0)
      have hmul := hpow.const_mul C0
      have hev : (fun s => coneHeatKernel d Θ_loc ρ_x c_x s) =ᶠ[𝓝 t]
          fun s => C0 * s ^ (-((d : ℝ) / 2)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hK_eq s hs
      have hderiv_val : C0 * ((-((d : ℝ) / 2)) * t ^ (-((d : ℝ) / 2) - 1)) =
          (-(d : ℝ) / (2 * t)) * A := by
        have hAt : A = C0 * t ^ (-((d : ℝ) / 2)) := hK_eq t ht
        rw [hAt, Real.rpow_sub ht, Real.rpow_one]
        field_simp
      rw [hderiv_val] at hmul
      exact hmul.congr_of_eventuallyEq hev
    have hexp_deriv : HasDerivAt (fun s : ℝ => Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * s)))
        ((‖x‖ ^ 2 / (4 * c_x ^ 2 * t ^ 2)) * E) t := by
      have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
      have harg : HasDerivAt (fun s : ℝ => (-(‖x‖ ^ 2) / (4 * c_x ^ 2)) * s⁻¹)
          ((-(‖x‖ ^ 2) / (4 * c_x ^ 2)) * (-(t ^ 2)⁻¹)) t := hinv.const_mul _
      have harg' : HasDerivAt (fun s : ℝ => -(‖x‖ ^ 2) / (4 * c_x ^ 2 * s))
          (‖x‖ ^ 2 / (4 * c_x ^ 2 * t ^ 2)) t := by
        have hfun : (fun s : ℝ => -(‖x‖ ^ 2) / (4 * c_x ^ 2 * s)) =
            fun s => (-(‖x‖ ^ 2) / (4 * c_x ^ 2)) * s⁻¹ := by
          ext s; ring
        rw [hfun]
        convert harg using 1
        field_simp
      have hex := harg'.exp
      convert hex using 1
      dsimp only [E]; ring
    have hprod := hK_deriv.mul hexp_deriv
    have hfun : (fun s => coneRadialKernel d Θ_loc ρ_x c_x s x) =
        (fun s => coneHeatKernel d Θ_loc ρ_x c_x s) *
        (fun s => Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * s))) := rfl
    rw [hfun]
    convert hprod using 1
    dsimp only [u0, coneRadialKernel, A, E]
    ring
  -- Spatial second partial derivatives of coneRadialKernel at x
  have hfirst : ∀ (i : Fin d) (y : Euc d),
      fderiv ℝ (coneRadialKernel d Θ_loc ρ_x c_x t) y (EuclideanSpace.single i 1) =
      (-(1 / (2 * c_x ^ 2 * t))) * (coneRadialKernel d Θ_loc ρ_x c_x t y * y i) := by
    intro i y
    have hfd := (coneRadialKernel_neumann_orthog Θ_loc ρ_x c_x t y 0 (inner_zero_right y)).1
    rw [hfd.fderiv]
    change (-(coneRadialKernel d Θ_loc ρ_x c_x t y / (2 * c_x ^ 2 * t))) *
        @inner ℝ (Euc d) _ y (EuclideanSpace.single i 1) = _
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    ring
  have hsecond : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ (coneRadialKernel d Θ_loc ρ_x c_x t) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      (-(1 / (2 * c_x ^ 2 * t)) + (x i) ^ 2 / (4 * c_x ^ 4 * t ^ 2)) * u0 := by
    intro i
    have hfun : (fun y => fderiv ℝ (coneRadialKernel d Θ_loc ρ_x c_x t) y
        (EuclideanSpace.single i 1)) =
        fun y => (-(1 / (2 * c_x ^ 2 * t))) * (coneRadialKernel d Θ_loc ρ_x c_x t y * y i) :=
      funext (hfirst i)
    rw [hfun]
    have hu_fd := (coneRadialKernel_neumann_orthog Θ_loc ρ_x c_x t x 0 (inner_zero_right x)).1
    have hcoord_fd : HasFDerivAt (fun y : Euc d => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hmul_fd : HasFDerivAt
        (fun y => (-(1 / (2 * c_x ^ 2 * t))) * (coneRadialKernel d Θ_loc ρ_x c_x t y * y i))
        ((-(1 / (2 * c_x ^ 2 * t))) •
          (coneRadialKernel d Θ_loc ρ_x c_x t x • EuclideanSpace.proj (𝕜 := ℝ) i +
            x i • (-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t)) •
              innerSL ℝ x))) x :=
      (hu_fd.mul hcoord_fd).const_mul (-(1 / (2 * c_x ^ 2 * t)))
    rw [hmul_fd.fderiv]
    change (-(1 / (2 * c_x ^ 2 * t))) *
        ((coneRadialKernel d Θ_loc ρ_x c_x t x) * ((EuclideanSpace.single i (1 : ℝ)) i) +
          (x i) * ((-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) *
            @inner ℝ (Euc d) _ x (EuclideanSpace.single i 1))) = _
    have hsingle : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
      simp [EuclideanSpace.single]
    rw [hsingle, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    dsimp only [u0]
    field_simp
    ring
  have hsum_sq : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hlap : ∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (coneRadialKernel d Θ_loc ρ_x c_x t) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      ((-(d : ℝ) / (2 * c_x ^ 2 * t)) + ‖x‖ ^ 2 / (4 * c_x ^ 4 * t ^ 2)) * u0 := by
    simp_rw [hsecond, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsum_sq]
    ring
  rw [ht_deriv.deriv, hlap]
  have _ := hd; have _ := hΘ; have _ := hρ
  field_simp

/-- **Dirac-delta initial concentration of `coneRadialKernel` at the apex `0` as `t → 0+`:**
for every `r₀ > 0` and unit vector `e : Euc d`, the cone tail mass outside radius `r₀` vanishes as
`t → 0+`. -/
theorem coneRadialKernel_delta_concentration {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x r₀ : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) (hr₀ : 0 < r₀)
    (e : Euc d) (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => ρ_x * Θ_loc *
      ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hhem : 0 < hemisphereArea d := by
    rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]
  set a : ℝ := r₀ ^ 2 / (8 * c_x ^ 2)
  have ha : 0 < a := by positivity
  set b : ℝ := 1 / (8 * c_x ^ 2)
  have hb : 0 < b := by positivity
  have hint_dom : IntegrableOn (fun r : ℝ => r ^ (d - 1) * Real.exp (-(b * r ^ 2)))
      (Ioi (0 : ℝ)) volume := by
    rcases hd with rfl | rfl | rfl
    · simpa [neg_mul] using (integrable_exp_neg_mul_sq hb).integrableOn
    · have h2 := integrable_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num : (-1 : ℝ) < 1)
      exact h2.integrableOn.congr_fun (fun r _ => by
        dsimp only; rw [Real.rpow_one]; ring_nf) measurableSet_Ioi
    · have h2 := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num : (-1 : ℝ) < 2)
      exact h2.integrableOn.congr_fun (fun r _ => by
        dsimp only; rw [Real.rpow_two]; ring_nf) measurableSet_Ioi
  set I_dom : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(b * r ^ 2))
  have hI_nn : 0 ≤ I_dom := setIntegral_nonneg measurableSet_Ioi fun r hr =>
    mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_nonneg _)
  set C0 : ℝ := (hemisphereArea d / Θ_loc) * (2 / (ρ_x * (4 * Real.pi * c_x ^ 2) ^ ((d : ℝ) / 2)))
  have hC0_pos : 0 < C0 := by
    have hbase : 0 < 4 * Real.pi * c_x ^ 2 := by positivity
    exact mul_pos (div_pos hhem hΘ) (div_pos two_pos (mul_pos hρ (Real.rpow_pos_of_pos hbase _)))
  set M_lin : ℝ := ρ_x * Θ_loc * C0 * (6 / a ^ 3) * I_dom
  have hzero_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ ρ_x * Θ_loc * ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    refine mul_nonneg (mul_nonneg hρ.le hΘ.le) (setIntegral_nonneg measurableSet_Ioi fun r hr => ?_)
    have hK_nn : 0 ≤ coneHeatKernel d Θ_loc ρ_x c_x t := by
      unfold coneHeatKernel
      have hbase : 0 < 4 * Real.pi * c_x ^ 2 * t := by positivity
      exact (mul_pos (div_pos hhem hΘ) (div_pos two_pos (mul_pos hρ (Real.rpow_pos_of_pos hbase _)))).le
    exact mul_nonneg (pow_nonneg (lt_trans hr₀ hr).le _)
      (mul_nonneg hK_nn (Real.exp_nonneg _))
  have hle_lin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ρ_x * Θ_loc * ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e) ≤ M_lin * t := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    have hK_eq : coneHeatKernel d Θ_loc ρ_x c_x t = C0 * t ^ (-((d : ℝ) / 2)) := by
      unfold coneHeatKernel
      have hbase : 0 < 4 * Real.pi * c_x ^ 2 := by positivity
      rw [Real.mul_rpow hbase.le ht0.le, Real.rpow_neg ht0.le]
      simp only [C0]
      have h1 : (4 * Real.pi * c_x ^ 2) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
      have h2 : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
      field_simp
    have hpow_le : t ^ (-((d : ℝ) / 2)) ≤ (t⁻¹) ^ (2 : ℕ) := by
      rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
      have hinv1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht1.le
      have hd2 : ((d : ℝ) / 2) ≤ (2 : ℝ) := by
        rcases hd with rfl | rfl | rfl <;> norm_num
      calc (t⁻¹) ^ ((d : ℝ) / 2) ≤ (t⁻¹) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hinv1 hd2
        _ = (t⁻¹) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    have hexp_le : Real.exp (-(a / t)) ≤ (6 / a ^ 3) * t ^ (3 : ℕ) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ a / t by positivity) 4
      have hterm : (a / t) ^ 3 / 6 ≤ Real.exp (a / t) := by
        have h4 : ∑ i ∈ Finset.range 4, (a / t) ^ i / (Nat.factorial i) =
            1 + (a / t) + (a / t) ^ 2 / 2 + (a / t) ^ 3 / 6 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        rw [h4] at hsum
        have h1 : 0 ≤ a / t := by positivity
        nlinarith [sq_nonneg (a / t)]
      rw [Real.exp_neg]
      have hpos : 0 < (a / t) ^ 3 / 6 := by positivity
      calc (Real.exp (a / t))⁻¹ ≤ ((a / t) ^ 3 / 6)⁻¹ := inv_anti₀ hpos hterm
        _ = (6 / a ^ 3) * t ^ (3 : ℕ) := by field_simp
    have hfac_le : coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t)) ≤ C0 * (6 / a ^ 3) * t := by
      rw [hK_eq]
      have hmul : t ^ (-((d : ℝ) / 2)) * Real.exp (-(a / t)) ≤
          (t⁻¹) ^ (2 : ℕ) * ((6 / a ^ 3) * t ^ (3 : ℕ)) :=
        mul_le_mul hpow_le hexp_le (Real.exp_nonneg _) (by positivity)
      have hsimp : (t⁻¹) ^ (2 : ℕ) * ((6 / a ^ 3) * t ^ (3 : ℕ)) = (6 / a ^ 3) * t := by
        have htne : t ≠ 0 := ht0.ne'
        field_simp
      rw [hsimp] at hmul
      calc C0 * t ^ (-((d : ℝ) / 2)) * Real.exp (-(a / t))
          = C0 * (t ^ (-((d : ℝ) / 2)) * Real.exp (-(a / t))) := by ring
        _ ≤ C0 * ((6 / a ^ 3) * t) := mul_le_mul_of_nonneg_left hmul hC0_pos.le
        _ = C0 * (6 / a ^ 3) * t := by ring
    have hint_t : IntegrableOn (fun r : ℝ => r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e))
        (Ioi r₀) volume := by
      have hdom_r0 : IntegrableOn (fun r : ℝ => (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t))) *
          (r ^ (d - 1) * Real.exp (-(b * r ^ 2)))) (Ioi r₀) volume :=
        (hint_dom.mono_set (Ioi_subset_Ioi hr₀.le)).const_mul _
      refine hdom_r0.mono' ?_ ?_
      · have hcont : Continuous (fun r : ℝ => r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e)) := by
          unfold coneRadialKernel
          fun_prop
        exact hcont.aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
        have hr0' : 0 < r := lt_trans hr₀ hr
        have hnorm_re : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0'.le, he, mul_one]
        have hval_nn : 0 ≤ r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e) := by
          unfold coneRadialKernel
          have hK_nn : 0 ≤ coneHeatKernel d Θ_loc ρ_x c_x t := by rw [hK_eq]; positivity
          exact mul_nonneg (pow_nonneg hr0'.le _) (mul_nonneg hK_nn (Real.exp_nonneg _))
        rw [Real.norm_of_nonneg hval_nn]
        unfold coneRadialKernel
        rw [hnorm_re]
        have hexp_split : Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)) ≤
            Real.exp (-(a / t)) * Real.exp (-(b * r ^ 2)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have hr_sq : r₀ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hr.le
          have h1 : -(r ^ 2) / (8 * c_x ^ 2 * t) ≤ -(r₀ ^ 2) / (8 * c_x ^ 2 * t) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h2 : -(r ^ 2) / (8 * c_x ^ 2 * t) ≤ -(r ^ 2) / (8 * c_x ^ 2) := by
            have hle : r ^ 2 / (8 * c_x ^ 2) ≤ r ^ 2 / (8 * c_x ^ 2 * t) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hrc : 0 ≤ r ^ 2 * (8 * c_x ^ 2) := by positivity
              nlinarith
            rw [neg_div, neg_div]; linarith
          have hsum_eq : -(r ^ 2) / (4 * c_x ^ 2 * t) =
              -(r ^ 2) / (8 * c_x ^ 2 * t) + -(r ^ 2) / (8 * c_x ^ 2 * t) := by ring
          have ha_eq : -(a / t) = -(r₀ ^ 2) / (8 * c_x ^ 2 * t) := by dsimp only [a]; ring
          have hb_eq : -(b * r ^ 2) = -(r ^ 2) / (8 * c_x ^ 2) := by dsimp only [b]; ring
          linarith
        have hK_nn : 0 ≤ coneHeatKernel d Θ_loc ρ_x c_x t := by rw [hK_eq]; positivity
        calc r ^ (d - 1) * (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)))
            ≤ r ^ (d - 1) * (coneHeatKernel d Θ_loc ρ_x c_x t * (Real.exp (-(a / t)) * Real.exp (-(b * r ^ 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hK_nn) (pow_nonneg hr0'.le _)
          _ = coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t)) * (r ^ (d - 1) * Real.exp (-(b * r ^ 2))) := by
              ring
    have hint_le : ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e) ≤
        (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t))) * I_dom := by
      have h1 : ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e) ≤
          ∫ r in Ioi r₀, (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t))) *
            (r ^ (d - 1) * Real.exp (-(b * r ^ 2))) := by
        refine setIntegral_mono_on hint_t ((hint_dom.mono_set (Ioi_subset_Ioi hr₀.le)).const_mul _)
          measurableSet_Ioi fun r hr => ?_
        have hr0' : 0 < r := lt_trans hr₀ hr
        have hnorm_re : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0'.le, he, mul_one]
        unfold coneRadialKernel
        rw [hnorm_re]
        have hexp_split : Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)) ≤
            Real.exp (-(a / t)) * Real.exp (-(b * r ^ 2)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have hr_sq : r₀ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hr.le
          have h1 : -(r ^ 2) / (8 * c_x ^ 2 * t) ≤ -(r₀ ^ 2) / (8 * c_x ^ 2 * t) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h2 : -(r ^ 2) / (8 * c_x ^ 2 * t) ≤ -(r ^ 2) / (8 * c_x ^ 2) := by
            have hle : r ^ 2 / (8 * c_x ^ 2) ≤ r ^ 2 / (8 * c_x ^ 2 * t) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hrc : 0 ≤ r ^ 2 * (8 * c_x ^ 2) := by positivity
              nlinarith
            rw [neg_div, neg_div]; linarith
          have hsum_eq : -(r ^ 2) / (4 * c_x ^ 2 * t) =
              -(r ^ 2) / (8 * c_x ^ 2 * t) + -(r ^ 2) / (8 * c_x ^ 2 * t) := by ring
          have ha_eq : -(a / t) = -(r₀ ^ 2) / (8 * c_x ^ 2 * t) := by dsimp only [a]; ring
          have hb_eq : -(b * r ^ 2) = -(r ^ 2) / (8 * c_x ^ 2) := by dsimp only [b]; ring
          linarith
        have hK_nn : 0 ≤ coneHeatKernel d Θ_loc ρ_x c_x t := by rw [hK_eq]; positivity
        calc r ^ (d - 1) * (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)))
            ≤ r ^ (d - 1) * (coneHeatKernel d Θ_loc ρ_x c_x t * (Real.exp (-(a / t)) * Real.exp (-(b * r ^ 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_split hK_nn) (pow_nonneg hr0'.le _)
          _ = coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t)) * (r ^ (d - 1) * Real.exp (-(b * r ^ 2))) := by
              ring
      rw [integral_const_mul] at h1
      have hsub : ∫ r in Ioi r₀, r ^ (d - 1) * Real.exp (-(b * r ^ 2)) ≤ I_dom :=
        setIntegral_mono_set hint_dom
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
            mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_nonneg _))
          (Filter.Eventually.of_forall (Ioi_subset_Ioi hr₀.le))
      have hK_nn : 0 ≤ coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t)) := by
        rw [hK_eq]; positivity
      exact h1.trans (mul_le_mul_of_nonneg_left hsub hK_nn)
    calc ρ_x * Θ_loc * ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x t (r • e)
        ≤ ρ_x * Θ_loc * ((coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(a / t))) * I_dom) :=
          mul_le_mul_of_nonneg_left hint_le (mul_nonneg hρ.le hΘ.le)
      _ ≤ ρ_x * Θ_loc * ((C0 * (6 / a ^ 3) * t) * I_dom) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac_le hI_nn) (mul_nonneg hρ.le hΘ.le)
      _ = M_lin * t := by dsimp only [M_lin]; ring
  have htend_rhs : Tendsto (fun t : ℝ => M_lin * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [mul_zero] using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul M_lin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hzero_le hle_lin

/-- **All 8 Widder/Davies fundamental-solution criteria proved for `coneRadialKernel`:**
nonnegativity, spatial `C^∞`, temporal `C^∞` on `(0, ∞)`, exact heat PDE, cone Neumann boundary
orthogonality, radial symmetry, unit radial mass, and Dirac-delta apex concentration as `t → 0+`. -/
theorem coneRadialKernel_isConeHeatFundamentalSol {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) :
    IsConeHeatFundamentalSol d Θ_loc ρ_x c_x (coneRadialKernel d Θ_loc ρ_x c_x) := by
  have hhem : 0 < hemisphereArea d := by
    rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    unfold coneRadialKernel coneHeatKernel
    have hbase : 0 < 4 * Real.pi * c_x ^ 2 * t := by positivity
    exact mul_nonneg
      (mul_nonneg (div_pos hhem hΘ).le (div_pos two_pos (mul_pos hρ (Real.rpow_pos_of_pos hbase _))).le)
      (Real.exp_nonneg _)
  · intro t _
    unfold coneRadialKernel
    have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc d => ‖x‖ ^ 2) := by
      have heq : (fun x : Euc d => ‖x‖ ^ 2) = fun x => ∑ i : Fin d, (x i) ^ 2 := by
        ext x
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
    exact contDiff_const.mul ((hsq.neg.div_const (4 * c_x ^ 2 * t)).exp)
  · intro x
    unfold coneRadialKernel coneHeatKernel
    have hlog_eq : Set.EqOn
        (fun s : ℝ => (4 * Real.pi * c_x ^ 2 * s) ^ ((d : ℝ) / 2))
        (fun s : ℝ => Real.exp (Real.log (4 * Real.pi * c_x ^ 2 * s) * ((d : ℝ) / 2)))
        (Ioi (0 : ℝ)) := fun s hs => by
      have hs' : 0 < s := hs
      exact Real.rpow_def_of_pos (by positivity) _
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s : ℝ => (4 * Real.pi * c_x ^ 2 * s) ^ ((d : ℝ) / 2)) (Ioi (0 : ℝ)) := by
      refine ContDiffOn.congr ?_ hlog_eq
      exact (((contDiffOn_const.mul contDiffOn_id).log (fun s hs => by
        have hs' : 0 < s := hs
        exact (show 0 < 4 * Real.pi * c_x ^ 2 * s by positivity).ne')).mul contDiffOn_const).exp
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s : ℝ => (hemisphereArea d / Θ_loc) * (2 / (ρ_x * (4 * Real.pi * c_x ^ 2 * s) ^ ((d : ℝ) / 2))))
        (Ioi (0 : ℝ)) :=
      contDiffOn_const.mul (contDiffOn_const.div (contDiffOn_const.mul h1) fun s hs => by
        have hs' : 0 < s := hs
        have hb : 0 < 4 * Real.pi * c_x ^ 2 * s := by positivity
        exact (mul_pos hρ (Real.rpow_pos_of_pos hb _)).ne')
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s : ℝ => Real.exp (-(‖x‖ ^ 2) / (4 * c_x ^ 2 * s))) (Ioi (0 : ℝ)) :=
      (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) fun s hs => by
        have hs' : 0 < s := hs; positivity).exp
    exact h2.mul h3
  · exact fun t ht x => coneRadialKernel_solves_heat_eq hd hΘ hρ hc ht x
  · exact fun t _ x n horth => by
      obtain ⟨hfd, hzero⟩ := coneRadialKernel_neumann_orthog Θ_loc ρ_x c_x t x n horth
      rw [hfd.fderiv]; exact hzero
  · exact fun t _ x y hxy => by simp [coneRadialKernel, hxy]
  · exact fun t ht e he => by
      have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
            coneRadialKernel d Θ_loc ρ_x c_x t (r • e) =
          ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
            (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        unfold coneRadialKernel
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr), he, mul_one]
      rw [hcongr]
      exact coneRadialKernel_unit_mass hd hΘ hρ hc ht
  · exact fun r₀ hr₀ e he => coneRadialKernel_delta_concentration hd hΘ hρ hc hr₀ e he

/-- **Averaging lemma on a compact positive-measure set `U`:** if `f` is continuous on `U × U`
and uniformly within `B` of `c` on `U × U`, then its double average over `U × U` is within `B` of `c`. -/
private lemma avg_double_integral_sub_le {d : ℕ} {U : Set (Euc d)}
    (hU_comp : IsCompact U) (hU_pos : 0 < volume U)
    {f : Euc d → Euc d → ℝ}
    (hf_cont : ContinuousOn (fun p : Euc d × Euc d => f p.1 p.2) (U ×ˢ U))
    {c B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ y ∈ U, ∀ z ∈ U, |f y z - c| ≤ B) :
    |((volume U).toReal ^ 2)⁻¹ * (∫ y in U, ∫ z in U, f y z) - c| ≤ B := by
  have hU_meas : MeasurableSet U := hU_comp.isClosed.measurableSet
  have hU_lt : volume U < ⊤ := hU_comp.measure_lt_top
  set m : ℝ := (volume U).toReal
  have hm : 0 < m := ENNReal.toReal_pos hU_pos.ne' hU_lt.ne
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hprod_int : IntegrableOn (fun p : Euc d × Euc d => f p.1 p.2) (U ×ˢ U)
      (volume.prod volume) :=
    hf_cont.integrableOn_compact (hU_comp.prod hU_comp)
  have hprod_int' : Integrable (fun p : Euc d × Euc d => f p.1 p.2)
      ((volume.restrict U).prod (volume.restrict U)) := by
    rwa [Measure.prod_restrict]
  have houter_int : IntegrableOn (fun y => ∫ z in U, f y z) U volume :=
    hprod_int'.integral_prod_left
  have hinner_int : ∀ y ∈ U, IntegrableOn (fun z => f y z) U volume := fun y hy =>
    (hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hy, hz⟩)).integrableOn_compact hU_comp
  have hinner_bd : ∀ y ∈ U, |(∫ z in U, f y z) - c * m| ≤ B * m := by
    intro y hy
    have hconst : ∫ _ in U, c = c * m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    have hsub : (∫ z in U, f y z) - c * m = ∫ z in U, (f y z - c) := by
      rw [← hconst, ← integral_sub (hinner_int y hy) (integrableOn_const hU_lt.ne)]
    rw [hsub]
    calc |∫ z in U, (f y z - c)|
        ≤ ∫ z in U, |f y z - c| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in U, B :=
          setIntegral_mono_on ((hinner_int y hy).sub (integrableOn_const hU_lt.ne)).abs
            (integrableOn_const hU_lt.ne) hU_meas (fun z hz => hbd y hy z hz)
      _ = B * m := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hconst2 : ∫ _ in U, c * m = c * m ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
  have houter_sub : (∫ y in U, ∫ z in U, f y z) - c * m ^ 2 =
      ∫ y in U, ((∫ z in U, f y z) - c * m) := by
    rw [← hconst2, ← integral_sub houter_int (integrableOn_const hU_lt.ne)]
  have houter_bd : |(∫ y in U, ∫ z in U, f y z) - c * m ^ 2| ≤ B * m ^ 2 := by
    rw [houter_sub]
    calc |∫ y in U, ((∫ z in U, f y z) - c * m)|
        ≤ ∫ y in U, |(∫ z in U, f y z) - c * m| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in U, B * m :=
          setIntegral_mono_on (houter_int.sub (integrableOn_const hU_lt.ne)).abs
            (integrableOn_const hU_lt.ne) hU_meas hinner_bd
      _ = B * m ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
  have hrew : (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, f y z) - c =
      (m ^ 2)⁻¹ * ((∫ y in U, ∫ z in U, f y z) - c * m ^ 2) := by
    field_simp
  rw [hrew, abs_mul, abs_of_pos (inv_pos.2 hm2)]
  calc (m ^ 2)⁻¹ * |(∫ y in U, ∫ z in U, f y z) - c * m ^ 2|
      ≤ (m ^ 2)⁻¹ * (B * m ^ 2) := mul_le_mul_of_nonneg_left houter_bd (inv_nonneg.2 hm2.le)
    _ = B := by field_simp

/-- **Step 2a PROVED (Pointwise blow-up limit from Mosco/Kuwae–Shioya + Davies):**
Derives `t^{d/2} K(t) → K_cone_2 0 0` as `t → 0+` from strong semigroup convergence on compact
subsets of `C` and uniform De Giorgi–Nash–Moser Hölder equicontinuity near `(0, 0)`. -/
theorem MoscoDaviesBlowupData.tendsto_apex {d : ℕ} {K : ℝ → ℝ}
    (M : MoscoDaviesBlowupData d K) :
    Tendsto (fun t : ℝ => t ^ ((d : ℝ) / 2) * K t) (𝓝[>] (0 : ℝ)) (𝓝 (M.K_cone_2 0 0)) := by
  have ht_rescaled : Tendsto (fun t : ℝ => M.K_rescaled t 0 0) (𝓝[>] (0 : ℝ)) (𝓝 (M.K_cone_2 0 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Choose `r ∈ (0, M.r_H)` with `2 * M.C_H * r ^ M.α_H < ε / 3`
    have hr_ex : ∃ r : ℝ, 0 < r ∧ r ≤ M.r_H ∧ 2 * M.C_H * r ^ M.α_H < ε / 3 := by
      by_cases hC0 : M.C_H = 0
      · refine ⟨M.r_H, M.hr_H, le_rfl, ?_⟩; rw [hC0]; linarith
      · have hCpos : 0 < M.C_H := lt_of_le_of_ne M.hC_H (Ne.symm hC0)
        set target : ℝ := ε / (8 * M.C_H)
        have htarg : 0 < target := by positivity
        set r : ℝ := min M.r_H (target ^ (M.α_H⁻¹))
        have hr_pos : 0 < r := lt_min M.hr_H (Real.rpow_pos_of_pos htarg _)
        refine ⟨r, hr_pos, min_le_left _ _, ?_⟩
        have hr_le : r ^ M.α_H ≤ (target ^ M.α_H⁻¹) ^ M.α_H :=
          Real.rpow_le_rpow hr_pos.le (min_le_right _ _) M.hα_H.le
        rw [← Real.rpow_mul htarg.le, inv_mul_cancel₀ M.hα_H.ne', Real.rpow_one] at hr_le
        have hmul : 2 * M.C_H * r ^ M.α_H ≤ 2 * M.C_H * target :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
        have hval : 2 * M.C_H * target = ε / 4 := by
          dsimp only [target]; field_simp; ring
        linarith
    obtain ⟨r, hr_pos, hr_le, hB_lt⟩ := hr_ex
    -- Pick a positive-measure closed ball `U ⊆ C ∩ ball 0 r`
    obtain ⟨x₀, hx₀C, hx₀r⟩ := M.hC_apex r hr_pos
    have hopen : IsOpen ((M.C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) r) :=
      M.C.isOpen.inter Metric.isOpen_ball
    have hx₀mem : x₀ ∈ (M.C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) r :=
      ⟨hx₀C, by simpa [Metric.mem_ball] using hx₀r⟩
    obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.1 hopen x₀ hx₀mem
    set δ : ℝ := ρ / 2
    have hδ_pos : 0 < δ := half_pos hρ_pos
    set U : Set (Euc d) := Metric.closedBall x₀ δ
    have hU_comp : IsCompact U := isCompact_closedBall x₀ δ
    have hU_pos : 0 < volume U :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hδ_pos)).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hU_sub : U ⊆ (M.C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) r :=
      (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hball_sub
    have hU_subC : U ⊆ (M.C : Set (Euc d)) := hU_sub.trans Set.inter_subset_left
    have hU_subH : U ⊆ (M.C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) M.r_H :=
      hU_sub.trans (Set.inter_subset_inter_right _ (Metric.ball_subset_ball hr_le))
    set m : ℝ := (volume U).toReal
    have hm_pos : 0 < m := ENNReal.toReal_pos hU_pos.ne' hU_comp.measure_lt_top.ne
    set B : ℝ := 2 * M.C_H * r ^ M.α_H
    have hB_nn : 0 ≤ B := by have := M.hC_H; positivity
    have hcone_avg : |(m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z) - M.K_cone_2 0 0| ≤ B := by
      refine avg_double_integral_sub_le hU_comp hU_pos
        (M.hK_cone_cont.mono (Set.prod_mono hU_subC hU_subC)) hB_nn fun y hy z hz => ?_
      have hyr : ‖y‖ < r := by simpa [Metric.mem_ball] using (hU_sub hy).2
      have hzr : ‖z‖ < r := by simpa [Metric.mem_ball] using (hU_sub hz).2
      calc |M.K_cone_2 y z - M.K_cone_2 0 0|
          ≤ M.C_H * (‖y‖ ^ M.α_H + ‖z‖ ^ M.α_H) := M.hholder_cone y (hU_subH hy) z (hU_subH hz)
        _ ≤ M.C_H * (r ^ M.α_H + r ^ M.α_H) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hyr.le M.hα_H.le)
                (Real.rpow_le_rpow (norm_nonneg _) hzr.le M.hα_H.le)) M.hC_H
        _ = B := by dsimp only [B]; ring
    have hsemi_scaled : Tendsto (fun t : ℝ => (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z))
        (𝓝[>] (0 : ℝ)) (𝓝 ((m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z))) :=
      (M.hsemigroup U hU_comp hU_subC).const_mul (m ^ 2)⁻¹
    have hsemi_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |(m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z) -
          (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z)| < ε / 3 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hsemi_scaled) (ε / 3) (by linarith)
    filter_upwards [M.hK_rescaled_cont U hU_comp hU_subC, M.hholder_rescaled U hU_comp hU_subH,
      hsemi_ev] with t hcont_t hhold_t hsemi_t
    have hres_avg : |(m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z) - M.K_rescaled t 0 0| ≤ B := by
      refine avg_double_integral_sub_le hU_comp hU_pos hcont_t hB_nn fun y hy z hz => ?_
      have hyr : ‖y‖ < r := by simpa [Metric.mem_ball] using (hU_sub hy).2
      have hzr : ‖z‖ < r := by simpa [Metric.mem_ball] using (hU_sub hz).2
      calc |M.K_rescaled t y z - M.K_rescaled t 0 0|
          ≤ M.C_H * (‖y‖ ^ M.α_H + ‖z‖ ^ M.α_H) := hhold_t y hy z hz
        _ ≤ M.C_H * (r ^ M.α_H + r ^ M.α_H) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hyr.le M.hα_H.le)
                (Real.rpow_le_rpow (norm_nonneg _) hzr.le M.hα_H.le)) M.hC_H
        _ = B := by dsimp only [B]; ring
    rw [Real.dist_eq]
    have htri : |M.K_rescaled t 0 0 - M.K_cone_2 0 0| ≤
        |M.K_rescaled t 0 0 - (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z)| +
        |(m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z) -
          (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z)| +
        |(m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z) - M.K_cone_2 0 0| := by
      calc |M.K_rescaled t 0 0 - M.K_cone_2 0 0|
          = |(M.K_rescaled t 0 0 - (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z)) +
              (((m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z) -
                (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z)) +
               ((m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z) - M.K_cone_2 0 0))| := by ring_nf
        _ ≤ _ := by
          refine (abs_add_le _ _).trans ?_
          linarith [abs_add_le
            ((m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_rescaled t y z) -
              (m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z))
            ((m ^ 2)⁻¹ * (∫ y in U, ∫ z in U, M.K_cone_2 y z) - M.K_cone_2 0 0)]
    rw [abs_sub_comm] at hres_avg
    linarith
  refine ht_rescaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact M.hK_diag t ht

/-- Every non-constant angular mode (`ν > (d - 2) / 2`) vanishes at the cone apex `r → 0+`. -/
private lemma coneModeKernel_tendsto_zero_of_gt {d : ℕ} {ρ_x c_x ν : ℝ}
    (_hρ : 0 < ρ_x) (hc : 0 < c_x) (hν_gt : ((d : ℝ) - 2) / 2 < ν) (hν_neg1 : -1 < ν) :
    Tendsto (fun r : ℝ => coneModeKernel d ρ_x c_x ν r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hexp_pos : 0 < 2 * ν - ((d : ℝ) - 2) := by linarith
  have hrpow_tend : Tendsto (fun r : ℝ => r ^ (2 * ν - ((d : ℝ) - 2))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc0 : Tendsto (fun r : ℝ => r ^ (2 * ν - ((d : ℝ) - 2))) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ (2 * ν - ((d : ℝ) - 2)))) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (2 * ν - ((d : ℝ) - 2))
        (Or.inr hexp_pos.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hexp_pos.ne'] at hc0
  have hfac_cont : Continuous (fun r : ℝ =>
      (1 / ρ_x) * (1 / (2 * c_x ^ 2)) * (4 * c_x ^ 2) ^ (-ν) *
        Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) * besselISeries ν (r ^ 2 / (2 * c_x ^ 2))) := by
    have hb : Continuous (fun r : ℝ => besselISeries ν (r ^ 2 / (2 * c_x ^ 2))) :=
      (besselISeries_continuous hν_neg1).comp ((continuous_pow 2).div_const _)
    exact (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const _))).mul hb
  have hfac_tend := (hfac_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hprod := hrpow_tend.mul hfac_tend
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  unfold coneModeKernel besselI
  have harg : r ^ 2 / (2 * c_x ^ 2) / 2 = r ^ 2 / (4 * c_x ^ 2) := by ring
  have hrpow2 : (r ^ 2) ^ ν = r ^ (2 * ν) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
  rw [harg, Real.div_rpow (sq_nonneg r) (by positivity : (0 : ℝ) ≤ 4 * c_x ^ 2), hrpow2]
  have h4 : (4 * c_x ^ 2) ^ (-ν) = ((4 * c_x ^ 2) ^ ν)⁻¹ := Real.rpow_neg (by positivity) ν
  rw [h4]
  have hr_comb : r ^ (2 - (d : ℝ)) * r ^ (2 * ν) = r ^ (2 * ν - ((d : ℝ) - 2)) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hcalc : (1 / ρ_x) * (r ^ (2 - (d : ℝ)) / (2 * c_x ^ 2)) * Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) *
      (r ^ (2 * ν) / (4 * c_x ^ 2) ^ ν * besselISeries ν (r ^ 2 / (2 * c_x ^ 2))) =
      (r ^ (2 - (d : ℝ)) * r ^ (2 * ν)) *
      ((1 / ρ_x) * (1 / (2 * c_x ^ 2)) * ((4 * c_x ^ 2) ^ ν)⁻¹ *
        Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) * besselISeries ν (r ^ 2 / (2 * c_x ^ 2))) := by
    ring
  rw [hcalc, hr_comb]

/-- Constant ground angular mode (`m = 0`, `ν_0 = (d - 2)/2`, `φ_0^2 = Θ_loc⁻¹`) converges at the
apex `r → 0+` to `coneHeatKernel d Θ_loc ρ_x c_x 1` for `d ∈ {1, 2, 3}`. -/
private lemma coneModeKernel_zero_mode_tendsto {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) :
    Tendsto (fun r : ℝ => Θ_loc⁻¹ * coneModeKernel d ρ_x c_x (((d : ℝ) - 2) / 2) r)
      (𝓝[>] (0 : ℝ)) (𝓝 (coneHeatKernel d Θ_loc ρ_x c_x 1)) := by
  have hν_neg1 : -1 < ((d : ℝ) - 2) / 2 := by
    rcases hd with rfl | rfl | rfl <;> norm_num
  have hfac_cont : Continuous (fun r : ℝ =>
      Θ_loc⁻¹ * (1 / ρ_x) * (1 / (2 * c_x ^ 2)) * (4 * c_x ^ 2) ^ (-(((d : ℝ) - 2) / 2)) *
        Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) *
        besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c_x ^ 2))) := by
    have hb : Continuous (fun r : ℝ =>
        besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c_x ^ 2))) :=
      (besselISeries_continuous hν_neg1).comp ((continuous_pow 2).div_const _)
    exact (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const _))).mul hb
  have hval : Θ_loc⁻¹ * (1 / ρ_x) * (1 / (2 * c_x ^ 2)) *
      (4 * c_x ^ 2) ^ (-(((d : ℝ) - 2) / 2)) *
      Real.exp (-((0 : ℝ) ^ 2) / (2 * c_x ^ 2)) *
      besselISeries (((d : ℝ) - 2) / 2) ((0 : ℝ) ^ 2 / (2 * c_x ^ 2)) =
      coneHeatKernel d Θ_loc ρ_x c_x 1 := by
    have h0 : (0 : ℝ) ^ 2 / (2 * c_x ^ 2) = 0 := by simp
    have h0n : -((0 : ℝ) ^ 2) / (2 * c_x ^ 2) = 0 := by simp
    rw [h0, h0n, Real.exp_zero, mul_one, besselISeries_zero]
    have harg : ((d : ℝ) - 2) / 2 + 1 = (d : ℝ) / 2 := by ring
    rw [harg]
    unfold coneHeatKernel
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases hd with rfl | rfl | rfl
    · -- d = 1
      have hhem : hemisphereArea 1 = 1 := rfl
      rw [hhem, Nat.cast_one]
      have hG : Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
      rw [hG]
      have h1 : (4 * c_x ^ 2) ^ (-(((1 : ℝ) - 2) / 2)) = 2 * c_x := by
        rw [show -(((1 : ℝ) - 2) / 2) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
          show 4 * c_x ^ 2 = (2 * c_x) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h2 : (4 * Real.pi * c_x ^ 2 * 1) ^ ((1 : ℝ) / 2) = 2 * c_x * Real.sqrt Real.pi := by
        rw [mul_one, ← Real.sqrt_eq_rpow, show 4 * Real.pi * c_x ^ 2 = (2 * c_x) ^ 2 * Real.pi by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [h1, h2]; field_simp
    · -- d = 2
      have hhem : hemisphereArea 2 = Real.pi := rfl
      rw [hhem, Nat.cast_ofNat]
      have hG : Real.Gamma ((2 : ℝ) / 2) = 1 := by
        rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
      rw [hG]
      have h1 : (4 * c_x ^ 2) ^ (-(((2 : ℝ) - 2) / 2)) = 1 := by
        rw [show -(((2 : ℝ) - 2) / 2) = (0 : ℝ) by norm_num, Real.rpow_zero]
      have h2 : (4 * Real.pi * c_x ^ 2 * 1) ^ ((2 : ℝ) / 2) = 4 * Real.pi * c_x ^ 2 := by
        rw [mul_one, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      rw [h1, h2]; field_simp; ring
    · -- d = 3
      have hhem : hemisphereArea 3 = 2 * Real.pi := rfl
      rw [hhem, Nat.cast_ofNat]
      have hG : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
        rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]; ring
      rw [hG]
      have h1 : (4 * c_x ^ 2) ^ (-(((3 : ℝ) - 2) / 2)) = (2 * c_x)⁻¹ := by
        rw [show -(((3 : ℝ) - 2) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow, show 4 * c_x ^ 2 = (2 * c_x) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h2 : (4 * Real.pi * c_x ^ 2 * 1) ^ ((3 : ℝ) / 2) =
          8 * Real.pi * Real.sqrt Real.pi * c_x ^ 3 := by
        rw [mul_one, show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num,
          Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
          show 4 * Real.pi * c_x ^ 2 = (2 * c_x) ^ 2 * Real.pi by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
      rw [h1, h2]; field_simp; ring
  have htend := (hfac_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hval] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  unfold coneModeKernel besselI
  have harg : r ^ 2 / (2 * c_x ^ 2) / 2 = r ^ 2 / (4 * c_x ^ 2) := by ring
  have hrpow2 : (r ^ 2) ^ (((d : ℝ) - 2) / 2) = r ^ (2 * (((d : ℝ) - 2) / 2)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
  rw [harg, Real.div_rpow (sq_nonneg r) (by positivity : (0 : ℝ) ≤ 4 * c_x ^ 2), hrpow2]
  have h4 : (4 * c_x ^ 2) ^ (-(((d : ℝ) - 2) / 2)) = ((4 * c_x ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ :=
    Real.rpow_neg (by positivity) _
  rw [h4]
  have hr_cancel : r ^ (2 - (d : ℝ)) * r ^ (2 * (((d : ℝ) - 2) / 2)) = 1 := by
    rw [← Real.rpow_add hr_pos, show (2 - (d : ℝ)) + 2 * (((d : ℝ) - 2) / 2) = 0 by ring,
      Real.rpow_zero]
  calc Θ_loc⁻¹ * (1 / ρ_x) * (1 / (2 * c_x ^ 2)) * ((4 * c_x ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ *
        Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) *
        besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c_x ^ 2))
      = (r ^ (2 - (d : ℝ)) * r ^ (2 * (((d : ℝ) - 2) / 2))) *
        (Θ_loc⁻¹ * (1 / ρ_x) * (1 / (2 * c_x ^ 2)) * ((4 * c_x ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ *
          Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) *
          besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c_x ^ 2))) := by
        rw [hr_cancel, one_mul]
    _ = Θ_loc⁻¹ * ((1 / ρ_x) * (r ^ (2 - (d : ℝ)) / (2 * c_x ^ 2)) *
          Real.exp (-(r ^ 2) / (2 * c_x ^ 2)) *
          (r ^ (2 * (((d : ℝ) - 2) / 2)) / (4 * c_x ^ 2) ^ (((d : ℝ) - 2) / 2) *
            besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c_x ^ 2)))) := by
        ring

/-- **Step 2b PROVED (Angular-mode elimination at the cone apex — NO radiality or uniform mode bound assumed):**
From the polar separation-of-variables expansion of `K_cone_2` along `r • ω₀`, proves that every
higher angular mode `m ≥ 1` (`μ_ang m ≥ 0` in `d = 1` with `ν_m = +1/2` when `μ_m = 0`; `μ_ang m > 0`
in `d ≥ 2`) has strictly positive exponent `2 ν_m - (d - 2) > 0` and vanishes as `r → 0+`,
derives the uniform summable dominating envelope on `(0, r₀]` by comparison with the nonnegative
series at a fixed radius `r₀ > 0` (`coneModeKernel_le_at_fixed_radius`), leaves only the constant
ground mode `m = 0`, and concludes `M.K_cone_2 0 0 = coneHeatKernel d M.Θ_loc M.ρ_x M.c_x 1`. -/
theorem MoscoDaviesBlowupData.apex_eq_coneHeatKernel {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {K : ℝ → ℝ} (M : MoscoDaviesBlowupData d K) :
    M.K_cone_2 0 0 = coneHeatKernel d M.Θ_loc M.ρ_x M.c_x 1 := by
  -- 1. Along `r • ω₀`, `K_cone_2 (r • ω₀) (r • ω₀) → K_cone_2 0 0` by `hholder_cone`
  have hlim_left : Tendsto (fun r : ℝ => M.K_cone_2 (r • M.ω₀) (r • M.ω₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (M.K_cone_2 0 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbd_tend : Tendsto (fun r : ℝ => 2 * M.C_H * r ^ M.α_H) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc0 : Tendsto (fun r : ℝ => r ^ M.α_H) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ M.α_H)) :=
        (Real.continuousAt_rpow_const (0 : ℝ) M.α_H
          (Or.inr M.hα_H.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [Real.zero_rpow M.hα_H.ne'] at hc0
      simpa using hc0.const_mul (2 * M.C_H)
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * M.C_H * r ^ M.α_H < ε :=
      hbd_tend.eventually (gt_mem_nhds hε)
    have hltH : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < M.r_H :=
      tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds M.hr_H)
    filter_upwards [self_mem_nhdsWithin, hltH, hsmall] with r hr hlt hsm
    have hmem : r • M.ω₀ ∈ (M.C : Set (Euc d)) ∩ Metric.ball (0 : Euc d) M.r_H := by
      refine ⟨M.hω₀_ray r hr, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, M.hω₀_norm, mul_one]
      exact hlt
    rw [Real.dist_eq]
    calc |M.K_cone_2 (r • M.ω₀) (r • M.ω₀) - M.K_cone_2 0 0|
        ≤ M.C_H * (‖r • M.ω₀‖ ^ M.α_H + ‖r • M.ω₀‖ ^ M.α_H) := M.hholder_cone _ hmem _ hmem
      _ = 2 * M.C_H * r ^ M.α_H := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, M.hω₀_norm, mul_one]; ring
      _ < ε := hsm
  -- 2. Bessel index bounds for every mode `m` (handling `d = 1` with `μ_m ≥ 0` and `d ≥ 2` with `μ_m > 0`)
  have hν_neg1 : ∀ m : ℕ, -1 < coneBesselIndex d m (M.μ_ang m) := by
    intro m
    cases m with
    | zero =>
      simp only [coneBesselIndex, ite_true]
      rcases hd with rfl | rfl | rfl <;> norm_num
    | succ k =>
      simp only [coneBesselIndex, Nat.succ_ne_zero, ite_false]
      have : (0 : ℝ) ≤ Real.sqrt (M.μ_ang (k + 1) + (((d : ℝ) - 2) / 2) ^ 2) := Real.sqrt_nonneg _
      linarith
  have hν_gt_succ : ∀ k : ℕ, ((d : ℝ) - 2) / 2 < coneBesselIndex d (k + 1) (M.μ_ang (k + 1)) := by
    intro k
    simp only [coneBesselIndex, Nat.succ_ne_zero, ite_false]
    rcases hd with rfl | rfl | rfl
    · -- d = 1: μ ≥ 0 gives ν = √(μ + 1/4) ≥ +1/2 > -1/2 = (1 - 2)/2
      have hμ_nn : 0 ≤ M.μ_ang (k + 1) := M.hμ_nonneg (k + 1) (Nat.succ_pos k)
      have hsq_ge : (1 / 4 : ℝ) ≤ M.μ_ang (k + 1) + ((((1 : ℕ) : ℝ) - 2) / 2) ^ 2 := by
        norm_num; linarith
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (M.μ_ang (k + 1) + ((((1 : ℕ) : ℝ) - 2) / 2) ^ 2) := by
        have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h12]
        exact Real.sqrt_le_sqrt hsq_ge
      norm_num at hsqrt_ge ⊢
      linarith
    · -- d = 2: μ > 0 gives ν = √μ > 0 = (2 - 2)/2
      have hμ_pos : 0 < M.μ_ang (k + 1) := M.hμ_pos (by omega) (k + 1) (Nat.succ_pos k)
      have hsq : ((((2 : ℕ) : ℝ) - 2) / 2) ^ 2 < M.μ_ang (k + 1) + ((((2 : ℕ) : ℝ) - 2) / 2) ^ 2 := by
        linarith
      calc (((2 : ℕ) : ℝ) - 2) / 2
          ≤ |(((2 : ℕ) : ℝ) - 2) / 2| := le_abs_self _
        _ = Real.sqrt (((((2 : ℕ) : ℝ) - 2) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (M.μ_ang (k + 1) + ((((2 : ℕ) : ℝ) - 2) / 2) ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    · -- d = 3: μ > 0 gives ν = √(μ + 1/4) > 1/2 = (3 - 2)/2
      have hμ_pos : 0 < M.μ_ang (k + 1) := M.hμ_pos (by omega) (k + 1) (Nat.succ_pos k)
      have hsq : ((((3 : ℕ) : ℝ) - 2) / 2) ^ 2 < M.μ_ang (k + 1) + ((((3 : ℕ) : ℝ) - 2) / 2) ^ 2 := by
        linarith
      calc (((3 : ℕ) : ℝ) - 2) / 2
          ≤ |(((3 : ℕ) : ℝ) - 2) / 2| := le_abs_self _
        _ = Real.sqrt (((((3 : ℕ) : ℝ) - 2) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (M.μ_ang (k + 1) + ((((3 : ℕ) : ℝ) - 2) / 2) ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hν_ge : ∀ m : ℕ, ((d : ℝ) - 2) / 2 ≤ coneBesselIndex d m (M.μ_ang m) := fun m => by
    cases m with
    | zero => simp [coneBesselIndex]
    | succ k => exact (hν_gt_succ k).le
  -- 3. Mode-by-mode limit as `r → 0+` via `tendsto_tsum_of_dominated_convergence`
  --    with summable envelope derived by comparison at fixed radius `r₀ > 0`
  let lim_m : ℕ → ℝ := fun m => if m = 0 then coneHeatKernel d M.Θ_loc M.ρ_x M.c_x 1 else 0
  have hmode_tend : ∀ m : ℕ,
      Tendsto (fun r : ℝ => M.φ_sq m * coneModeKernel d M.ρ_x M.c_x (coneBesselIndex d m (M.μ_ang m)) r)
        (𝓝[>] (0 : ℝ)) (𝓝 (lim_m m)) := by
    intro m
    cases m with
    | zero =>
      simp only [lim_m, coneBesselIndex, ite_true, M.hφ_zero]
      exact coneModeKernel_zero_mode_tendsto hd M.hΘ_loc M.hρ_x M.hc_x
    | succ k =>
      simp only [lim_m, Nat.succ_ne_zero, ite_false]
      simpa using (coneModeKernel_tendsto_zero_of_gt M.hρ_x M.hc_x
        (hν_gt_succ k) (hν_neg1 (k + 1))).const_mul (M.φ_sq (k + 1))
  obtain ⟨r₀, hr₀, hsum_r₀⟩ := M.hcone_summable
  let env : ℕ → ℝ := fun m =>
    Real.exp (r₀ ^ 2 / (2 * M.c_x ^ 2)) *
      (M.φ_sq m * coneModeKernel d M.ρ_x M.c_x (coneBesselIndex d m (M.μ_ang m)) r₀)
  have henv_sum : Summable env := hsum_r₀.mul_left _
  have htsum_tend : Tendsto (fun r : ℝ =>
      ∑' m : ℕ, M.φ_sq m * coneModeKernel d M.ρ_x M.c_x (coneBesselIndex d m (M.μ_ang m)) r)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' m : ℕ, lim_m m)) := by
    refine tendsto_tsum_of_dominated_convergence henv_sum hmode_tend ?_
    have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r₀ :=
      tendsto_id.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hr₀)
    filter_upwards [self_mem_nhdsWithin, hlt] with r hr hlt m
    have hnn : 0 ≤ M.φ_sq m * coneModeKernel d M.ρ_x M.c_x (coneBesselIndex d m (M.μ_ang m)) r :=
      mul_nonneg (M.hφ_nonneg m) (coneModeKernel_nonneg M.hρ_x M.hc_x (hν_neg1 m) hr)
    rw [Real.norm_of_nonneg hnn]
    have hcmp := coneModeKernel_le_at_fixed_radius M.hρ_x M.hc_x (hν_neg1 m) (hν_ge m) hr hlt.le
    calc M.φ_sq m * coneModeKernel d M.ρ_x M.c_x (coneBesselIndex d m (M.μ_ang m)) r
        ≤ M.φ_sq m * (Real.exp (r₀ ^ 2 / (2 * M.c_x ^ 2)) *
            coneModeKernel d M.ρ_x M.c_x (coneBesselIndex d m (M.μ_ang m)) r₀) :=
          mul_le_mul_of_nonneg_left hcmp (M.hφ_nonneg m)
      _ = env m := by dsimp only [env]; ring
  have hsum_lim : (∑' m : ℕ, lim_m m) = coneHeatKernel d M.Θ_loc M.ρ_x M.c_x 1 := by
    rw [tsum_eq_single 0]
    · simp [lim_m]
    · intro m hm; simp [lim_m, hm]
  rw [hsum_lim] at htsum_tend
  have hlim_right : Tendsto (fun r : ℝ => M.K_cone_2 (r • M.ω₀) (r • M.ω₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (coneHeatKernel d M.Θ_loc M.ρ_x M.c_x 1)) := by
    refine htsum_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (M.hcone_expansion r hr).symm
  exact tendsto_nhds_unique hlim_left hlim_right

/-- **Step 4 COMPLETE:** Derives the pointwise limit `t^{d/2} K(t) → K_cone_2 0 0` from
Mosco/Kuwae–Shioya semigroup convergence + Davies Hölder equicontinuity, proves
`K_cone_2 0 0 = coneHeatKernel d M.Θ_loc M.ρ_x M.c_x 1` by polar angular-mode elimination
(NO radiality or `ConeHeatKernelUniqueness` assumed), and constructs `ConeBlowupData d S`. -/
noncomputable def MoscoDaviesBlowupData.toConeBlowupData {d : ℕ} (S : HeatKernelSpectralData d)
    (M : MoscoDaviesBlowupData d S.K) :
    ConeBlowupData d S := by
  have hpt := M.tendsto_apex
  have hapex := M.apex_eq_coneHeatKernel S.hd
  rw [hapex, ← coneRadialKernel_apex d M.Θ_loc M.ρ_x M.c_x 1] at hpt
  exact hblowup_of_mosco_davies S M.hΘ_loc M.hρ_x M.hc_x hpt

/-! ### Step 2 Complete: du Bois–Reymond, Weak-Gradient Vanishing, and Face-Crossing UCP -/

/-- **du Bois–Reymond lemma on an open set `V ⊆ ℝ^d`:** if `f` is locally integrable on `V` and
`∫_V f φ = 0` for every `φ ∈ C_c^∞(V)`, then `f = 0` a.e. on `V`. -/
theorem ae_eq_zero_of_integral_contDiff_eq_zero {d : ℕ} {V : Opens (Euc d)}
    {f : Euc d → ℝ} (hf : LocallyIntegrableOn f (V : Set (Euc d)) volume)
    (horth : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (V : Set (Euc d)) → ∫ x in (V : Set (Euc d)), f x * φ x = 0) :
    f =ᵐ[volume.restrict (V : Set (Euc d))] 0 := by
  -- Step 1: ∫_{closedBall c r} f = 0 for every closedBall c (2*r) ⊆ V (outer bump approximation)
  have hball_zero : ∀ (c : Euc d) (r : ℝ), 0 < r →
      Metric.closedBall c (2 * r) ⊆ (V : Set (Euc d)) →
      ∫ x in Metric.closedBall c r, f x = 0 := by
    intro c r hr hsub
    let ψ : ℕ → ContDiffBump c := fun n =>
      ⟨r, r * (1 + 1 / ((n : ℝ) + 1)), hr,
        by
          have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          nlinarith⟩
    have hf_int : IntegrableOn f (Metric.closedBall c (2 * r)) volume :=
      (hf.mono_set hsub).integrableOn_isCompact (isCompact_closedBall c (2 * r))
    have hzero_n : ∀ n : ℕ, ∫ x in Metric.closedBall c (2 * r), f x * (ψ n : Euc d → ℝ) x = 0 := by
      intro n
      have hrn : r * (1 + 1 / ((n : ℝ) + 1)) ≤ 2 * r := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      have hts : tsupport (ψ n : Euc d → ℝ) ⊆ Metric.closedBall c (2 * r) := by
        rw [(ψ n).tsupport_eq]
        exact Metric.closedBall_subset_closedBall hrn
      have hV := horth (ψ n) ((ψ n).contDiff (n := (⊤ : ℕ∞))) (ψ n).hasCompactSupport (hts.trans hsub)
      have heq : ∫ x in (V : Set (Euc d)), f x * (ψ n : Euc d → ℝ) x =
          ∫ x in Metric.closedBall c (2 * r), f x * (ψ n : Euc d → ℝ) x := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero V.isOpen.measurableSet.nullMeasurableSet hsub ?_
        refine Filter.Eventually.of_forall fun x hx => ?_
        have hnot : x ∉ tsupport (ψ n : Euc d → ℝ) := fun hm => hx.2 (hts hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      linarith
    have htend : Tendsto (fun n => ∫ x in Metric.closedBall c (2 * r), f x * (ψ n : Euc d → ℝ) x)
        atTop (𝓝 (∫ x in Metric.closedBall c (2 * r),
          f x * (Metric.closedBall c r).indicator (fun _ => (1 : ℝ)) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => hf_int.aestronglyMeasurable.mul ((ψ n).continuous.aestronglyMeasurable))
        hf_int.norm
        (fun n => Filter.Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_of_nonneg (ψ n).nonneg]
          exact mul_le_of_le_one_right (norm_nonneg _) (ψ n).le_one)
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.closedBall c r
      · rw [Set.indicator_of_mem hx, mul_one]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
        dsimp only
        rw [(ψ n).one_of_mem_closedBall hx, mul_one]
      · rw [Set.indicator_of_notMem hx, mul_zero]
        have hdist : r < dist x c := not_le.1 (by simpa [Metric.mem_closedBall] using hx)
        have hgap : 0 < dist x c - r := sub_pos.2 hdist
        obtain ⟨N, hN⟩ := exists_nat_gt (r / (dist x c - r))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hge : r * (1 + 1 / ((n : ℝ) + 1)) ≤ dist x c := by
          have h1 : r / (dist x c - r) < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
            linarith
          have h2 : r < ((n : ℝ) + 1) * (dist x c - r) := (div_lt_iff₀ hgap).1 h1
          have h3 : r / ((n : ℝ) + 1) ≤ dist x c - r := (div_le_iff₀ hn_pos).2 (by linarith)
          have h4 : r * (1 + 1 / ((n : ℝ) + 1)) = r + r / ((n : ℝ) + 1) := by ring
          linarith
        rw [(ψ n).zero_of_le_dist hge, mul_zero]
    have hlim0 : ∫ x in Metric.closedBall c (2 * r),
        f x * (Metric.closedBall c r).indicator (fun _ => (1 : ℝ)) x = 0 :=
      tendsto_nhds_unique htend (by simp [hzero_n])
    have hcl_eq : ∫ x in Metric.closedBall c (2 * r),
        f x * (Metric.closedBall c r).indicator (fun _ => (1 : ℝ)) x =
        ∫ x in Metric.closedBall c r, f x := by
      have hrew : (fun x => f x * (Metric.closedBall c r).indicator (fun _ => (1 : ℝ)) x) =
          (Metric.closedBall c r).indicator f := by
        ext x; by_cases hx : x ∈ Metric.closedBall c r <;> simp [hx]
      rw [hrew, setIntegral_indicator measurableSet_closedBall,
        Set.inter_eq_right.2 (Metric.closedBall_subset_closedBall (by linarith))]
    linarith
  -- Step 2: on every open ball B = ball c r with closedBall c r ⊆ V, f = 0 a.e. by Besicovitch
  have hae_ball : ∀ (c : Euc d) (r : ℝ), 0 < r →
      Metric.closedBall c r ⊆ (V : Set (Euc d)) →
      f =ᵐ[volume.restrict (Metric.ball c r)] 0 := by
    intro c r hr hsub
    let g : Euc d → ℝ := (Metric.ball c r).indicator f
    have hg_int : Integrable g volume :=
      ((hf.mono_set hsub).integrableOn_isCompact (isCompact_closedBall c r) |>.mono_set
        Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
    have hleb := (Besicovitch.vitaliFamily (volume : Measure (Euc d))).ae_tendsto_average
      hg_int.locallyIntegrable
    change ∀ᵐ x ∂volume.restrict (Metric.ball c r), f x = 0
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hleb] with x hx hxb
    have hcomp := hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (Euc d)) x)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_ball.mem_nhds hxb |> Metric.mem_nhds_iff.1
    have hev0 : (fun ρ : ℝ => ⨍ y in Metric.closedBall x ρ, g y ∂volume) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / 3 by positivity)] with ρ hρ
      have hcl2_sub : Metric.closedBall x (2 * ρ) ⊆ Metric.ball c r :=
        (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans hδ_sub
      have hcl_sub : Metric.closedBall x ρ ⊆ Metric.ball c r :=
        (Metric.closedBall_subset_closedBall (by linarith [hρ.1])).trans hcl2_sub
      have hcl2_V : Metric.closedBall x (2 * ρ) ⊆ (V : Set (Euc d)) :=
        hcl2_sub.trans (Metric.ball_subset_closedBall.trans hsub)
      have hint_eq : ∫ y in Metric.closedBall x ρ, g y = ∫ y in Metric.closedBall x ρ, f y := by
        refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
        exact Set.indicator_of_mem (hcl_sub hy) f
      simp only [setAverage_eq, hint_eq, hball_zero x ρ hρ.1 hcl2_V, smul_zero, Pi.zero_apply]
    have hg0 : g x = 0 := tendsto_nhds_unique hcomp (tendsto_const_nhds.congr' hev0.symm)
    simpa [g, hxb] using hg0
  -- Step 3: cover V by countably many balls with closedBall ⊆ V (Lindelöf / second-countable)
  have hcover : ∃ (S : Set (Euc d × ℝ)), S.Countable ∧
      (∀ p ∈ S, 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ (V : Set (Euc d))) ∧
      (V : Set (Euc d)) = ⋃ p ∈ S, Metric.ball p.1 p.2 := by
    let U : Set (Euc d × ℝ) := {p | 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ (V : Set (Euc d))}
    have hV_eq : (V : Set (Euc d)) = ⋃ p ∈ U, Metric.ball p.1 p.2 := by
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen x hx
        refine ⟨(x, ε / 2), ⟨half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩,
          Metric.mem_ball_self (half_pos hε)⟩
      · rintro ⟨⟨c, r⟩, ⟨_, hcl⟩, hxb⟩
        exact hcl (Metric.ball_subset_closedBall hxb)
    obtain ⟨S, hSc, hSeq⟩ := isOpen_iUnion_countable (fun p : U => Metric.ball p.1.1 p.1.2)
      (fun _ => Metric.isOpen_ball)
    refine ⟨Subtype.val '' S, hSc.image _, ?_, ?_⟩
    · rintro _ ⟨p, _, rfl⟩; exact p.2
    · rw [hV_eq]
      ext x
      constructor
      · intro hx
        have hx' : x ∈ ⋃ p : U, Metric.ball p.1.1 p.1.2 := by
          simpa using hx
        rw [← hSeq] at hx'
        simpa using hx'
      · intro hx
        have hx' : x ∈ ⋃ p ∈ S, Metric.ball p.1.1 p.1.2 := by
          simpa using hx
        rw [hSeq] at hx'
        simpa using hx'
  obtain ⟨S, hSc, hSsub, hVeq⟩ := hcover
  change ∀ᵐ x ∂volume.restrict (V : Set (Euc d)), f x = 0
  rw [hVeq, ae_restrict_iff' (by rw [← hVeq]; exact V.isOpen.measurableSet)]
  have hall : ∀ᵐ x ∂volume, ∀ p ∈ S, x ∈ Metric.ball p.1 p.2 → f x = 0 := by
    rw [ae_ball_iff hSc]
    intro p hp
    have h := hae_ball p.1 p.2 (hSsub p hp).1 (hSsub p hp).2
    change ∀ᵐ x ∂volume.restrict (Metric.ball p.1 p.2), f x = 0 at h
    rw [ae_restrict_iff' measurableSet_ball] at h
    exact h
  filter_upwards [hall] with x hx hxU
  rw [Set.mem_iUnion₂] at hxU
  obtain ⟨p, hp, hxp⟩ := hxU
  exact hx p hp hxp

/-- **Weak gradient vanishes where function vanishes on an open subset:**
if `IsWeakGrad D u g`, `V ≤ D`, `g` is locally integrable on `V`, and `u = 0` a.e. on `V`,
then `g = 0` a.e. on `V`. -/
theorem weak_grad_ae_zero_of_ae_zero_open {d : ℕ} {D V : Opens (Euc d)} (hVD : V ≤ D)
    {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hg_loc : LocallyIntegrableOn g (V : Set (Euc d)) volume)
    (hwg : IsWeakGrad D u g)
    (hu_zero : u =ᵐ[volume.restrict (V : Set (Euc d))] 0) :
    g =ᵐ[volume.restrict (V : Set (Euc d))] 0 := by
  have hcoord : ∀ i : Fin d, (fun x => g x i) =ᵐ[volume.restrict (V : Set (Euc d))] 0 := by
    intro i
    have hgi : LocallyIntegrableOn (fun x => g x i) (V : Set (Euc d)) volume := by
      intro x hx
      obtain ⟨s, hs, hints⟩ := hg_loc x hx
      exact ⟨s, hs, (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hints⟩
    refine ae_eq_zero_of_integral_contDiff_eq_zero hgi fun φ hφ hcs hsubV => ?_
    have hwg_i := hwg φ hφ hcs (hsubV.trans hVD) i
    have hL : ∫ x in (D : Set (Euc d)), u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in (V : Set (Euc d)), u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hVD ?_
      refine Filter.Eventually.of_forall fun x hx => ?_
      have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hm => hx.2 (hsubV hm))
      have hfd : fderiv ℝ φ x = 0 := by simpa using h0.fderiv_eq
      simp [hfd]
    have hR : ∫ x in (D : Set (Euc d)), g x i * φ x =
        ∫ x in (V : Set (Euc d)), g x i * φ x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hVD ?_
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hsubV hm)), mul_zero]
    have hL0 : ∫ x in (V : Set (Euc d)), u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
      have hcongr : (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[
          volume.restrict (V : Set (Euc d))] 0 := by
        filter_upwards [hu_zero] with x hx
        simp [hx]
      rw [integral_congr_ae hcongr]; simp
    rw [hL, hR, hL0] at hwg_i
    linarith
  have hall : ∀ᵐ x ∂volume.restrict (V : Set (Euc d)), ∀ i : Fin d, g x i = 0 :=
    ae_all_iff.2 hcoord
  filter_upwards [hall] with x hx
  ext i
  exact hx i

/-- **Printed theorem (Weyl's lemma 1940 + real-analytic unique continuation, Colton–Kress 2019 §2.1):**
A weak solution of the constant-coefficient Helmholtz equation `Δ u + lam u = 0` on a connected
open set `U ⊆ ℝ^d` that vanishes a.e. on a nonempty open subset `V ⊆ U` vanishes a.e. on `U`. -/
def WeakHelmholtzUCP (d : ℕ) : Prop :=
  ∀ (U V : Opens (Euc d)) (lam : ℝ) (u : Euc d → ℝ),
    IsPreconnected (U : Set (Euc d)) → V ≤ U → (V : Set (Euc d)).Nonempty →
    IsWeakHelmholtzOn U lam u →
    u =ᵐ[volume.restrict (V : Set (Euc d))] 0 →
    u =ᵐ[volume.restrict (U : Set (Euc d))] 0

/-- **Step 2 PROVED (`hstep` eliminated!):** On a piecewise-constant subdomain partition, if
`u` is a weak eigenfunction on `D` vanishing a.e. on `Ω_i`, and a connected open ball `B ⊆ D`
straddles the shared `(d-1)`-face between `Ω_i` and `Ω_j`, then `u = 0` a.e. on `Ω_j` (proved from
`weak_grad_ae_zero_of_ae_zero_open`, `face_crossing_weak_helmholtz_on_ball`, and printed
`WeakHelmholtzUCP`). -/
theorem face_step_of_weak_helmholtz_ucp {d : ℕ} (hucp : WeakHelmholtzUCP d)
    {D B Ω_i Ω_j : Opens (Euc d)}
    (hBD : B ≤ D) (hΩiD : Ω_i ≤ D) (hΩjD : Ω_j ≤ D)
    (hB_conn : IsPreconnected (B : Set (Euc d)))
    (hΩj_conn : IsPreconnected (Ω_j : Set (Euc d)))
    (hBi_ne : ((B ⊓ Ω_i : Opens (Euc d)) : Set (Euc d)).Nonempty)
    (hBj_ne : ((B ⊓ Ω_j : Opens (Euc d)) : Set (Euc d)).Nonempty)
    {ρ κ : Euc d → ℝ} {ρ_j κ_j lam : ℝ} (hκ_j : 0 < κ_j)
    (hρ_j : ∀ᵐ x ∂volume.restrict (Ω_j : Set (Euc d)), ρ x = ρ_j)
    (hκ_eq : ∀ᵐ x ∂volume.restrict (Ω_j : Set (Euc d)), κ x = κ_j)
    (hB_cover : volume ((B : Set (Euc d)) \ ((Ω_i : Set (Euc d)) ∪ (Ω_j : Set (Euc d)))) = 0)
    {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu_loc : LocallyIntegrableOn u (D : Set (Euc d)) volume)
    (hg_loc : LocallyIntegrableOn g (D : Set (Euc d)) volume)
    (hwg : IsWeakGrad D u g)
    (heig : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (D : Set (Euc d)) →
      ∫ x in (D : Set (Euc d)),
        κ x * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      lam * ∫ x in (D : Set (Euc d)), ρ x * u x * φ x)
    (hu_i : u =ᵐ[volume.restrict (Ω_i : Set (Euc d))] 0) :
    u =ᵐ[volume.restrict (Ω_j : Set (Euc d))] 0 := by
  have hg_i : g =ᵐ[volume.restrict (Ω_i : Set (Euc d))] 0 :=
    weak_grad_ae_zero_of_ae_zero_open hΩiD (hg_loc.mono_set hΩiD) hwg hu_i
  have hhelm_B : IsWeakHelmholtzOn B (lam * ρ_j / κ_j) u :=
    face_crossing_weak_helmholtz_on_ball hBD hκ_j hρ_j hκ_eq hB_cover
      (hu_loc.mono_set hBD) (hg_loc.mono_set hBD) hwg heig hu_i hg_i
  have hu_Bi : u =ᵐ[volume.restrict ((B ⊓ Ω_i : Opens (Euc d)) : Set (Euc d))] 0 :=
    ae_restrict_of_ae_restrict_of_subset inf_le_right hu_i
  have hu_B : u =ᵐ[volume.restrict (B : Set (Euc d))] 0 :=
    hucp B (B ⊓ Ω_i) (lam * ρ_j / κ_j) u hB_conn inf_le_left hBi_ne hhelm_B hu_Bi
  have hu_Bj : u =ᵐ[volume.restrict ((B ⊓ Ω_j : Opens (Euc d)) : Set (Euc d))] 0 :=
    ae_restrict_of_ae_restrict_of_subset inf_le_left hu_B
  have hhelm_j : IsWeakHelmholtzOn Ω_j (lam * ρ_j / κ_j) u := by
    refine face_crossing_weak_helmholtz_on_ball (Ω_i := ⊥) hΩjD hκ_j hρ_j hκ_eq ?_
      (hu_loc.mono_set hΩjD) (hg_loc.mono_set hΩjD) hwg heig ?_ ?_
    · simp
    · change u =ᵐ[volume.restrict (∅ : Set (Euc d))] 0
      rw [Measure.restrict_empty, Filter.EventuallyEq, MeasureTheory.ae_zero]; exact Filter.eventually_bot
    · change g =ᵐ[volume.restrict (∅ : Set (Euc d))] 0
      rw [Measure.restrict_empty, Filter.EventuallyEq, MeasureTheory.ae_zero]; exact Filter.eventually_bot
  exact hucp Ω_j (B ⊓ Ω_j) (lam * ρ_j / κ_j) u hΩj_conn inf_le_right hBj_ne hhelm_j hu_Bj

/-! ### Step 3 Parts 1 & 2: `λ < 0` and `λ = 0` Weak Neumann Eigenfunction Vanishing -/

/-- Weak Neumann eigenfunction predicate on `H¹(D)` with uniformly elliptic `(ρ, κ)`. -/
def IsWeakNeumannEigenfunction {d : ℕ} (D : Opens (Euc d))
    (ρ κ : Euc d → ℝ) {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (lam : ℝ) (u : H1Space D) : Prop :=
  ∀ w : H1Space D,
    weightedAForm D κ hκ_min hκ_meas hκ_bd u w =
      lam * weightedMForm D ρ hρ_min hρ_meas hρ_bd u w

/-- **Step 3 (`λ < 0`):** Every weak Neumann eigenfunction with `λ < 0` vanishes identically. -/
theorem weak_neumann_eigenfunction_neg_eq_zero {d : ℕ} (D : Opens (Euc d))
    (ρ κ : Euc d → ℝ) {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    {lam : ℝ} (hlam : lam < 0) {u : H1Space D}
    (hu : IsWeakNeumannEigenfunction D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd lam u) :
    u = 0 := by
  set a : ℝ := weightedAForm D κ hκ_min hκ_meas hκ_bd u u
  set m : ℝ := weightedMForm D ρ hρ_min hρ_meas hρ_bd u u
  have heq : a = lam * m := hu u
  have ha : 0 ≤ a :=
    le_trans (mul_nonneg hκ_min.le (sq_nonneg _)) (weightedAForm_lower D κ hκ_min hκ_meas hκ_bd u)
  have hm : 0 ≤ m :=
    le_trans (mul_nonneg hρ_min.le (sq_nonneg _)) (weightedMForm_lower D ρ hρ_min hρ_meas hρ_bd u)
  have hm0 : m = 0 := by nlinarith
  have ha0 : a = 0 := by nlinarith
  have hv0 : ‖H1Space.valCLM D u‖ = 0 := by
    have h : ρ_min * ‖H1Space.valCLM D u‖ ^ 2 ≤ m := weightedMForm_lower D ρ hρ_min hρ_meas hρ_bd u
    rw [hm0] at h
    by_contra hne
    have hpos : 0 < ‖H1Space.valCLM D u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < ρ_min * ‖H1Space.valCLM D u‖ ^ 2 := by positivity
    linarith
  have hg0 : ‖H1Space.gradCLM D u‖ = 0 := by
    have h : κ_min * ‖H1Space.gradCLM D u‖ ^ 2 ≤ a := weightedAForm_lower D κ hκ_min hκ_meas hκ_bd u
    rw [ha0] at h
    by_contra hne
    have hpos : 0 < ‖H1Space.gradCLM D u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < κ_min * ‖H1Space.gradCLM D u‖ ^ 2 := by positivity
    linarith
  rw [← norm_eq_zero]
  have hn := H1Space.norm_sq_eq D u
  rw [hv0, hg0] at hn
  nlinarith [norm_nonneg u]

/-! ### Step 6: From localized bulk spectral coordinates to the boundary pairing in (2.33) -/

private lemma dual_pair_real {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : V →L[ℝ] ℝ) (q : V) :
    (l q : ℂ) + Complex.I * (l 0 : ℂ) = (l q : ℂ) := by
  rw [map_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- The truncated boundary load as a real form-dual vector. -/
noncomputable def traceLoad {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) (b : B) : V →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ B b).comp F.trace

/-- Boundary loads lie in the norm closure of the bulk loads. In fact, any vector
orthogonal to the Riesz representatives of the latter has zero mass, so the
multiplicative estimate as ε decreases to zero forces its trace to vanish. -/
private lemma traceLoad_bulk_limit {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) (b : B) :
    ∃ f : ℕ → V, Tendsto (fun j => F.mForm (f j)) atTop (𝓝 (traceLoad F b)) := by
  let R := InnerProductSpace.toDual ℝ V
  let T : V →ₗ[ℝ] V :=
    { toFun := fun f => R.symm (F.mForm f)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  let S := LinearMap.range T
  have hm : R.symm (traceLoad F b) ∈ closure (S : Set V) := by
    rw [← S.topologicalClosure_coe, ← S.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal _ _).2
    intro u hu
    have hmass : F.mForm u u = 0 := by
      have hz := (S.mem_orthogonal u).1 hu (T u) ⟨u, rfl⟩
      exact InnerProductSpace.toDual_symm_apply.symm.trans hz
    have hzero : F.trace u = 0 := by
      have hlim : Tendsto (fun ε : ℝ => F.C_D * (ε * F.aForm u u)) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using (ht.mul_const (F.aForm u u)).const_mul F.C_D
      have hsq : ‖F.trace u‖ ^ 2 ≤ 0 := by
        apply ge_of_tendsto hlim
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε1
        simpa only [hmass, mul_zero, add_zero] using F.htrace_mult ε u hε (le_of_lt hε1)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F.trace u)])
    rw [real_inner_comm]
    change ⟪(InnerProductSpace.toDual ℝ V).symm (traceLoad F b), u⟫_ℝ = 0
    rw [InnerProductSpace.toDual_symm_apply]
    simp [traceLoad, hzero]
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hm
  choose f hf using (show ∀ j, ∃ f, T f = v j from hv)
  refine ⟨f, ?_⟩
  have h := (R.continuous.tendsto _).comp ht
  simpa only [Function.comp_def, ← hf, T, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.apply_symm_apply] using h

/-- Pair the truncated load with the real and imaginary parts of a local scattering
state. Only the traces on the truncation enter the boundary integral. -/
private lemma traceLoad_pair {V Γ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace Γ] {σ : Measure Γ} (F : FootprintResolventSpace V (Lp ℝ 2 σ))
    {φ : Γ → ℝ} (hφ : MemLp φ 2 σ) {K : Set Γ} (hK : MeasurableSet K)
    {ψ : Γ → ℂ} {u v : V}
    (hψ : ∀ᵐ y ∂σ, y ∈ K → ψ y = (F.trace u y : ℂ) + Complex.I * (F.trace v y : ℂ)) :
    let b := (hφ.indicator hK.nullMeasurableSet).toLp (K.indicator φ)
    (traceLoad F b u : ℂ) + Complex.I * (traceLoad F b v : ℂ) = ∫ y in K, (φ y : ℂ) * ψ y ∂σ := by
  intro b
  have hm := hφ.indicator hK.nullMeasurableSet
  have hreal (w : V) : traceLoad F b w = ∫ y, K.indicator φ y * F.trace w y ∂σ := by
    change ⟪b, F.trace w⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [Real.inner_apply, show b y = K.indicator φ y from hy]
  have hi (w : V) : Integrable (fun y => ((K.indicator φ y * F.trace w y : ℝ) : ℂ)) σ :=
    (hm.integrable_mul (Lp.memLp (F.trace w))).ofReal
  rw [hreal, hreal, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_const_mul, ← integral_add (hi u) ((hi v).const_mul Complex.I), ← integral_indicator hK]
  refine integral_congr_ae ?_
  filter_upwards [hψ] with y hy
  by_cases h : y ∈ K
  · simp only [indicator_of_mem h, hy h, Complex.ofReal_mul]
    ring
  · simp [h]

/-- **Spectral and local regularity inputs for Step 6 (Kato Ch. VI Thm 2.1 / Reed–Simon I Thm VIII.6;
Wilcox 1975; Yafaev 2010; Colton–Kress 2019):**
Given boundary measure space `(Γ, σ)`, `F : FootprintResolventSpace V (Lp ℝ 2 σ)`, hemisphere
space `(α, μ_S)`, and footprint `φ ∈ L²(Γ, σ) ∩ L¹(Γ, σ)`, supplies:
1. Exhausting measurable truncations `K_n ↗ Γ` (in the paper: `∂D ∩ B_n`) and core subset
   `Γ_core ⊆ Γ` (in the paper: `∂D ∩ B_{2R}`);
2. Local `H^1` regularity on `Γ_core`: `ψ ω k` agrees a.e. on `Γ_core` with the boundary trace
   `F.trace ψ_re + i F.trace ψ_im` of elements `ψ_re, ψ_im : V` (Wilcox 1975; Grisvard 1985);
3. Exterior scattering decomposition on `Γ_coreᶜ`: `ψ ω k` splits into incident + flat-reflected
   plane waves `e^{i θ₁} + e^{i θ₂}` plus a radiating exterior Helmholtz wave `ψ_scat` obeying the
   Sommerfeld decay bound `‖ψ_scat y‖ ≤ C_scat · (r_ext y)^(-(d-1)/2)` with `R_ext ≤ r_ext y`
   (Wilcox 1975; Colton–Kress 2019);
4. Friedrichs resolvent spectral formula, abstract Plancherel coordinates with a subsequence
   continuity property, cutoff and local wave traces on each truncation, and the generalized
   eigenfunction expansion on localized volume sources. Lean derives the boundary pairing.
Lean proves the `L² + L^∞`
core/exterior decomposition of `ψ ω k`, `φ_n → φ` in `L²(σ)`, integrability of `φ · ψ ω k`,
boundary-integral convergence `∫_{K_n} φ ψ → ∫_Γ φ ψ` by DCT, limiting integrability `IntegrableOn`,
and Theorem 5(c)'s body-wave lower bound (2.33) via `A = ψ / 2`, Lax–Milgram continuity, and
Double Fatou's lemma! -/
structure WilcoxYafaevFootprintData {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {Γ : Type*} [MeasurableSpace Γ] (σ : Measure Γ)
    (F : FootprintResolventSpace V (Lp ℝ 2 σ)) (d : ℕ) (α : Type*) [MeasurableSpace α]
    (φ : Γ → ℝ) where
  hd : d = 1 ∨ d = 2 ∨ d = 3
  ρ₀ : ℝ
  c₀ : ℝ
  hρ₀ : 0 < ρ₀
  hc₀ : 0 < c₀
  μ_S : Measure α
  hφ_L2 : MemLp φ 2 σ
  hφ_L1 : Integrable φ σ
  K_n : ℕ → Set Γ
  hKn_meas : ∀ n, MeasurableSet (K_n n)
  hKn_union : ∀ y : Γ, ∀ᶠ n in atTop, y ∈ K_n n
  /-- Core boundary region `Γ_core ⊆ Γ` (representing `∂D ∩ B_{2R}`) and exterior radius `R_ext > 0`. -/
  Γ_core : Set Γ
  hΓ_core_meas : MeasurableSet Γ_core
  R_ext : ℝ
  hR_ext : 0 < R_ext
  r_ext : Γ → ℝ
  hr_ext_ge : ∀ y ∈ Γ_coreᶜ, R_ext ≤ r_ext y
  /-- Unnormalized incoming scattering state trace `ψ ω k` on `Γ`. -/
  ψ : ℝ → α → Γ → ℂ
  /-- Printed local `H^1` regularity + trace on `Γ_core` (Wilcox 1975; Grisvard 1985):
  `ψ ω k` agrees a.e. on `Γ_core` with `F.trace ψ_re + i F.trace ψ_im` for `ψ_re, ψ_im : V`. -/
  hψ_local_H1 : ∀ ω ∈ Ioi (0 : ℝ), ∀ k : α,
    ∃ ψ_re ψ_im : V,
      ∀ᵐ y ∂σ, y ∈ Γ_core →
        ψ ω k y = ((F.trace ψ_re y : ℝ) : ℂ) + Complex.I * ((F.trace ψ_im y : ℝ) : ℂ)
  /-- Printed exterior scattering decomposition on `Γ_coreᶜ` (Wilcox 1975; Colton–Kress 2019):
  incident + flat-reflected plane wave `e^{i θ₁} + e^{i θ₂}` plus Sommerfeld-decaying `ψ_scat`. -/
  hψ_exterior : ∀ ω ∈ Ioi (0 : ℝ), ∀ k : α,
    ∃ (θ₁ θ₂ : Γ → ℝ) (ψ_scat : Γ → ℂ) (C_scat : ℝ),
      0 ≤ C_scat ∧
      AEStronglyMeasurable (fun y => Complex.exp (Complex.I * (θ₁ y : ℂ)) +
        Complex.exp (Complex.I * (θ₂ y : ℂ)) + ψ_scat y) σ ∧
      (∀ᵐ y ∂σ, y ∈ Γ_coreᶜ →
        ψ ω k y = Complex.exp (Complex.I * (θ₁ y : ℂ)) +
          Complex.exp (Complex.I * (θ₂ y : ℂ)) + ψ_scat y ∧
        ‖ψ_scat y‖ ≤ C_scat * (r_ext y) ^ (-(((d : ℝ) - 1) / 2)))
  hpair_meas_n : ∀ n, Measurable (fun ω : ℝ =>
    ∫ k : α, ‖(∫ y in K_n n, (φ y : ℂ) * ψ ω k y ∂σ) / 2‖ ^ 2 ∂μ_S)
  hpair_meas_k : ∀ ω ∈ Ioi (0 : ℝ), ∀ n,
    Measurable (fun k : α => ‖(∫ y in K_n n, (φ y : ℂ) * ψ ω k y ∂σ) / 2‖ ^ 2)
  hpair_meas_k_lim : ∀ ω ∈ Ioi (0 : ℝ),
    Measurable (fun k : α => ‖(∫ y, (φ y : ℂ) * ψ ω k y ∂σ) / 2‖ ^ 2)
  hpair_meas : Measurable (fun ω : ℝ =>
    ∫ k : α, ‖(∫ y, (φ y : ℂ) * ψ ω k y ∂σ) / 2‖ ^ 2 ∂μ_S)
  hpair_int_k : ∀ ω ∈ Ioi (0 : ℝ), ∀ n,
    Integrable (fun k : α => ‖(∫ y in K_n n, (φ y : ℂ) * ψ ω k y ∂σ) / 2‖ ^ 2) μ_S
  μ_body_n : ℕ → Measure ℝ
  μ_other_n : ℕ → Measure ℝ
  /-- Resolvent spectral formula (Kato Ch. VI Thm 2.1 and Reed–Simon I Thm VIII.6).
  The premise is equality in the form dual, evaluated on every test vector. The form
  operator sends u to a(u, ·) + η² m(u, ·). The conclusion gives integrability and its
  spectral energy formula. The proof below establishes the premise for u = v / η from
  the weak mobility equation and derives the factor η in the scalar response. -/
  hspectral_resolvent : ∀ (n : ℕ) (η : ℝ), 0 < η → ∀ u_n : V,
    (∀ w : V, F.aForm u_n w + η ^ 2 * F.mForm u_n w =
      @inner ℝ (Lp ℝ 2 σ) _
        ((hφ_L2.indicator (hKn_meas n).nullMeasurableSet).toLp (Set.indicator (K_n n) φ)) (F.trace w)) →
    IntegrableOn (fun lam : ℝ => (η ^ 2 + lam)⁻¹) (Ici (0 : ℝ)) (μ_body_n n) ∧
    IntegrableOn (fun lam : ℝ => (η ^ 2 + lam)⁻¹) (Ici (0 : ℝ)) (μ_other_n n) ∧
    F.aForm u_n u_n + η ^ 2 * F.mForm u_n u_n =
      (∫ lam in Ici (0 : ℝ), (η ^ 2 + lam)⁻¹ ∂(μ_body_n n)) +
      (∫ lam in Ici (0 : ℝ), (η ^ 2 + lam)⁻¹ ∂(μ_other_n n))
  /-- The body component of the spectral transform on the form dual. Its normalization
  is the one in Step 1, with the conjugation convention chosen for real loads. -/
  U : (V →L[ℝ] ℝ) → ℝ → α → ℂ
  /-- Weak consequence of continuity into weighted spectral L². Only a subsequence
  converging almost everywhere is needed, for general loads, independently of φ. -/
  hU_subseq : ∀ (L : ℕ → V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ), Tendsto L atTop (𝓝 l) →
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ k ∂μ_S,
      Tendsto (fun j => U (L (p j)) ω k) atTop (𝓝 (U l ω k))
  /-- Localization by a cutoff equal to one on the truncation. -/
  cut : ℕ → V →L[ℝ] V
  hcut : ∀ n w, ∀ᵐ y ∂σ, y ∈ K_n n → F.trace (cut n w) y = F.trace w y
  /-- Localized real and imaginary parts of the incident scattering solution. -/
  locRe : ℕ → ℝ → α → V
  locIm : ℕ → ℝ → α → V
  hloc : ∀ n ω, 0 < ω → ∀ k, ∀ᵐ y ∂σ, y ∈ K_n n →
    ψ ω k y = (F.trace (locRe n ω k) y : ℂ) + Complex.I * (F.trace (locIm n ω k) y : ℂ)
  /-- Generalized eigenfunction expansion for localized *bulk* sources only. -/
  hbulk : ∀ n (f : V), ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ k ∂μ_S,
    U ((F.mForm f).comp (cut n)) ω k =
      (F.mForm f (locRe n ω k) : ℂ) + Complex.I * (F.mForm f (locIm n ω k) : ℂ)
  /-- Spectral measure in the abstract transform coordinates. The identification of
  these coordinates with boundary integrals is proved below. -/
  hplancherel : ∀ (n : ℕ) (g : ℝ → ℝ≥0∞), Measurable g →
    let b := (hφ_L2.indicator (hKn_meas n).nullMeasurableSet).toLp (Set.indicator (K_n n) φ)
    ∫⁻ lam in Ici (0 : ℝ), g lam ∂(μ_body_n n) =
      ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) *
        ENNReal.ofReal ((1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
          ω ^ (d - 1) * (∫ k : α, ‖U (traceLoad F b) ω k‖ ^ 2 ∂μ_S))

/-- On each truncation, identify the spectral coefficient of the adjoint trace by
approximating the load by volume sources, localizing them, and comparing the two limits. -/
theorem WilcoxYafaevFootprintData.boundary_coefficient {V Γ α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace Γ] {σ : Measure Γ} [MeasurableSpace α]
    {F : FootprintResolventSpace V (Lp ℝ 2 σ)} {d : ℕ} {φ : Γ → ℝ}
    (W : WilcoxYafaevFootprintData σ F d α φ) (n : ℕ) :
    let b := (W.hφ_L2.indicator (W.hKn_meas n).nullMeasurableSet).toLp (Set.indicator (W.K_n n) φ)
    ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ k ∂W.μ_S,
      W.U (traceLoad F b) ω k = ∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ := by
  intro b
  have hfix : (traceLoad F b).comp (W.cut n) = traceLoad F b := by
    apply ContinuousLinearMap.ext
    intro w
    change ⟪b, F.trace (W.cut n w)⟫_ℝ = ⟪b, F.trace w⟫_ℝ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W.hcut n w, (W.hφ_L2.indicator (W.hKn_meas n).nullMeasurableSet).coeFn_toLp]
      with y hy hb
    by_cases h : y ∈ W.K_n n
    · rw [hy h]
    · rw [show b y = Set.indicator (W.K_n n) φ y from hb, indicator_of_notMem h]
      simp
  obtain ⟨f, hf⟩ := traceLoad_bulk_limit F b
  have hlim : Tendsto (fun j => (F.mForm (f j)).comp (W.cut n)) atTop (𝓝 (traceLoad F b)) := by
    have ht := (((ContinuousLinearMap.compL ℝ V V ℝ).flip (W.cut n)).continuous.tendsto _).comp hf
    rw [← hfix]
    exact ht
  obtain ⟨p, hp, hU⟩ := W.hU_subseq _ _ hlim
  have hall : ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ k ∂W.μ_S, ∀ j : ℕ,
      W.U ((F.mForm (f j)).comp (W.cut n)) ω k =
        (F.mForm (f j) (W.locRe n ω k) : ℂ) + Complex.I * (F.mForm (f j) (W.locIm n ω k) : ℂ) := by
    have h := ae_all_iff.mpr (fun j => W.hbulk n (f j))
    exact h.mono fun _ hω => ae_all_iff.mpr hω
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hU, hall] with ω hω hu he
  filter_upwards [hu, he] with k huk hek
  have ht (w : V) : Tendsto (fun j => F.mForm (f (p j)) w) atTop (𝓝 (traceLoad F b w)) :=
    (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp hf).comp hp.tendsto_atTop
  have ht' := (ht (W.locRe n ω k)).ofReal.add
    ((ht (W.locIm n ω k)).ofReal.const_mul Complex.I)
  refine (tendsto_nhds_unique (huk.congr' (Eventually.of_forall fun j => hek (p j))) ht').trans ?_
  exact traceLoad_pair F W.hφ_L2 (W.hKn_meas n) (W.hloc n ω hω k)

/-- The squared-frequency density with the boundary integral is a consequence
of the bulk expansion and the spectral theorem in abstract coordinates. -/
theorem WilcoxYafaevFootprintData.boundary_density {V Γ α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace Γ] {σ : Measure Γ} [MeasurableSpace α]
    {F : FootprintResolventSpace V (Lp ℝ 2 σ)} {d : ℕ} {φ : Γ → ℝ}
    (W : WilcoxYafaevFootprintData σ F d α φ) (n : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ lam in Ici (0 : ℝ), g lam ∂(W.μ_body_n n) =
      ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) *
        ENNReal.ofReal ((1 / ((2 * Real.pi) ^ d * W.ρ₀ * W.c₀ ^ d)) *
          ω ^ (d - 1) * (∫ k : α, ‖∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ‖ ^ 2 ∂W.μ_S)) := by
  refine (W.hplancherel n g hg).trans (lintegral_congr_ae ?_)
  filter_upwards [W.boundary_coefficient n] with ω hω
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [hω] with k hk
  rw [hk]

/-- **Step 3 PROVED (Core/exterior `L² + L^∞` boundary-trace decomposition of `ψ ω k`):**
Derives `ψ ω k = ψ_core + ψ_ext` with `ψ_core ∈ L²(Γ, σ)` and `ψ_ext ∈ L^∞(Γ, σ)` directly from
`hψ_local_H1` (trace of `H^1` elements on `Γ_core`) and `hψ_exterior` (`‖e^{iθ₁} + e^{iθ₂}‖ ≤ 2`
plus Sommerfeld decay on `Γ_coreᶜ`). -/
theorem WilcoxYafaevFootprintData.core_ext_decomp {V Γ α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace Γ] {σ : Measure Γ} [MeasurableSpace α]
    {F : FootprintResolventSpace V (Lp ℝ 2 σ)} {d : ℕ} {φ : Γ → ℝ}
    (W : WilcoxYafaevFootprintData σ F d α φ)
    {ω : ℝ} (hω : ω ∈ Ioi (0 : ℝ)) (k : α) :
    ∃ (ψ_core ψ_ext : Γ → ℂ) (M : ℝ),
      (∀ y, W.ψ ω k y = ψ_core y + ψ_ext y) ∧
      MemLp ψ_core 2 σ ∧
      AEStronglyMeasurable ψ_ext σ ∧
      ∀ᵐ y ∂σ, ‖ψ_ext y‖ ≤ M := by
  obtain ⟨ψ_re, ψ_im, hloc⟩ := W.hψ_local_H1 ω hω k
  obtain ⟨θ₁, θ₂, ψ_scat, C_scat, hC_nn, hext_meas, hext⟩ := W.hψ_exterior ω hω k
  let ψ_core : Γ → ℂ := Set.indicator W.Γ_core (W.ψ ω k)
  let ψ_ext : Γ → ℂ := Set.indicator W.Γ_coreᶜ (W.ψ ω k)
  let M : ℝ := 2 + C_scat * W.R_ext ^ (-(((d : ℝ) - 1) / 2))
  refine ⟨ψ_core, ψ_ext, M, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ W.Γ_core
    · simp [ψ_core, ψ_ext, hy]
    · simp [ψ_core, ψ_ext, hy]
  · have hre : MemLp (fun y => ((F.trace ψ_re y : ℝ) : ℂ)) 2 σ :=
      Complex.ofRealCLM.comp_memLp' (Lp.memLp (F.trace ψ_re))
    have him : MemLp (fun y => Complex.I * ((F.trace ψ_im y : ℝ) : ℂ)) 2 σ :=
      (Complex.ofRealCLM.comp_memLp' (Lp.memLp (F.trace ψ_im))).const_mul Complex.I
    have hsum : MemLp (Set.indicator W.Γ_core
        (fun y => ((F.trace ψ_re y : ℝ) : ℂ) + Complex.I * ((F.trace ψ_im y : ℝ) : ℂ))) 2 σ :=
      (hre.add him).indicator W.hΓ_core_meas.nullMeasurableSet
    refine hsum.ae_eq ?_
    filter_upwards [hloc] with y hy
    by_cases hmem : y ∈ W.Γ_core
    · simp [ψ_core, hmem, hy hmem]
    · simp [ψ_core, hmem]
  · have hmeas_ind : AEStronglyMeasurable (Set.indicator W.Γ_coreᶜ
        (fun y => Complex.exp (Complex.I * (θ₁ y : ℂ)) +
          Complex.exp (Complex.I * (θ₂ y : ℂ)) + ψ_scat y)) σ :=
      hext_meas.indicator W.hΓ_core_meas.compl
    refine hmeas_ind.congr ?_
    filter_upwards [hext] with y hy
    by_cases hmem : y ∈ W.Γ_coreᶜ
    · simp [ψ_ext, hmem, (hy hmem).1]
    · simp [ψ_ext, hmem]
  · have hexp_nonpos : -(((d : ℝ) - 1) / 2) ≤ 0 := by
      rcases W.hd with rfl | rfl | rfl <;> norm_num
    have hM_nn : 0 ≤ M := by
      dsimp only [M]
      have hpow : 0 ≤ W.R_ext ^ (-(((d : ℝ) - 1) / 2)) := Real.rpow_nonneg W.hR_ext.le _
      linarith [mul_nonneg hC_nn hpow]
    filter_upwards [hext] with y hy
    by_cases hmem : y ∈ W.Γ_coreᶜ
    · obtain ⟨heq, hscat⟩ := hy hmem
      simp only [ψ_ext, Set.indicator_of_mem hmem, heq]
      have h1 : ‖Complex.exp (Complex.I * (θ₁ y : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * (θ₂ y : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hrad : (W.r_ext y) ^ (-(((d : ℝ) - 1) / 2)) ≤ W.R_ext ^ (-(((d : ℝ) - 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos W.hR_ext (W.hr_ext_ge y hmem) hexp_nonpos
      have hscat' : ‖ψ_scat y‖ ≤ C_scat * W.R_ext ^ (-(((d : ℝ) - 1) / 2)) :=
        hscat.trans (mul_le_mul_of_nonneg_left hrad hC_nn)
      calc ‖Complex.exp (Complex.I * (θ₁ y : ℂ)) + Complex.exp (Complex.I * (θ₂ y : ℂ)) + ψ_scat y‖
          ≤ ‖Complex.exp (Complex.I * (θ₁ y : ℂ)) + Complex.exp (Complex.I * (θ₂ y : ℂ))‖ + ‖ψ_scat y‖ :=
            norm_add_le _ _
        _ ≤ (‖Complex.exp (Complex.I * (θ₁ y : ℂ))‖ + ‖Complex.exp (Complex.I * (θ₂ y : ℂ))‖) + ‖ψ_scat y‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (1 + 1) + C_scat * W.R_ext ^ (-(((d : ℝ) - 1) / 2)) := by rw [h1, h2]; linarith
        _ = M := by dsimp only [M]; ring
    · simp only [ψ_ext, Set.indicator_of_notMem hmem, norm_zero]
      exact hM_nn

/-- **Step 6 PROVED (Paper p. 16 Step 3, eq. (2.33)):**
Proves `1_{K_n} φ → φ` in `L²(Γ, σ)`, boundary-integral convergence `∫_{K_n} φ ψ → ∫_Γ φ ψ` by
DCT, limiting integrability `IntegrableOn`, AND Theorem 5(c)'s exact body-wave lower bound (2.33)
for the actual Lax–Milgram mobility `Y_φ(η) = ⟨φ, γ v_η⟩` from the boundary pairing proved for
the truncations `φ_n = 1_{K_n} φ`, using `A = ψ / 2` (factor `4`),
Lax–Milgram continuity (`footprint_real_mobility_tendsto`), and Double Fatou's lemma! -/
theorem thm_5c_body_lower_of_wilcox_yafaev {V Γ α : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace Γ] {σ : Measure Γ}
    [MeasurableSpace α]
    (F : FootprintResolventSpace V (Lp ℝ 2 σ)) {d : ℕ} {φ : Γ → ℝ}
    (W : WilcoxYafaevFootprintData σ F d α φ)
    {η : ℝ} (hη : 0 < η) {v : V}
    (hv : IsRealFootprintSol F (W.hφ_L2.toLp φ) η v) :
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
      (ω ^ (d - 1) * (∫ k : α, ‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2 ∂W.μ_S)))
      (Ioi (0 : ℝ)) volume ∧
    (4 / ((2 * Real.pi) ^ d * W.ρ₀ * W.c₀ ^ d)) *
      (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) *
        (ω ^ (d - 1) * (∫ k : α, ‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2 ∂W.μ_S))) ≤
      @inner ℝ (Lp ℝ 2 σ) _ (W.hφ_L2.toLp φ) (F.trace v) := by
  let φ_Lp : Lp ℝ 2 σ := W.hφ_L2.toLp φ
  let φ_n : ℕ → Lp ℝ 2 σ := fun n =>
    (W.hφ_L2.indicator (W.hKn_meas n).nullMeasurableSet).toLp (Set.indicator (W.K_n n) φ)
  -- Step 6.1: Prove `φ_n → φ_Lp` in `L²(Γ, σ)` by Dominated Convergence
  have hφ_tend : Tendsto φ_n atTop (𝓝 φ_Lp) := by
    have hnorm_sq : ∀ n, ‖φ_n n - φ_Lp‖ ^ 2 =
        ∫ y, ‖Set.indicator (W.K_n n) φ y - φ y‖ ^ 2 ∂σ := fun n => by
      rw [l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (φ_n n) φ_Lp, (W.hφ_L2.indicator (W.hKn_meas n).nullMeasurableSet).coeFn_toLp,
        W.hφ_L2.coeFn_toLp] with y hy1 hy2 hy3
      have h1 : (φ_n n - φ_Lp) y = φ_n n y - φ_Lp y := hy1
      have h2 : φ_n n y = Set.indicator (W.K_n n) φ y := hy2
      have h3 : φ_Lp y = φ y := hy3
      rw [h1, h2, h3]
    have hsq_tend : Tendsto (fun n => ∫ y, ‖Set.indicator (W.K_n n) φ y - φ y‖ ^ 2 ∂σ) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Γ, (0 : ℝ) ∂σ by simp]
      refine tendsto_integral_of_dominated_convergence (fun y => φ y ^ 2) ?_
        W.hφ_L2.integrable_sq ?_ ?_
      · intro n
        exact (((W.hφ_L2.aestronglyMeasurable.indicator (W.hKn_meas n)).sub
          W.hφ_L2.aestronglyMeasurable).norm).pow 2
      · intro n
        refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hy : y ∈ W.K_n n
        · simp [Set.indicator_of_mem hy, sq_nonneg]
        · simp [Set.indicator_of_notMem hy, Real.norm_eq_abs]
      · refine Filter.Eventually.of_forall fun y => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [W.hKn_union y] with n hn
        simp [Set.indicator_of_mem hn]
    have hnsq_tend : Tendsto (fun n => ‖φ_n n - φ_Lp‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hnorm_sq] using hsq_tend
    have hn_tend : Tendsto (fun n => ‖φ_n n - φ_Lp‖) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hnsq_tend
      rw [Real.sqrt_zero] at h
      exact h.congr fun n => Real.sqrt_sq (norm_nonneg _)
    exact tendsto_iff_norm_sub_tendsto_zero.2 hn_tend
  -- Step 6.2: Lax–Milgram solutions `v_seq n` and continuity `Y_{φ_n}(η) → Y_φ(η)`
  have hv_n : ∀ n, ∃ v_n : V, IsRealFootprintSol F (φ_n n) η v_n := by
    intro n
    by_cases h0 : φ_n n = 0
    · refine ⟨0, fun w => ?_⟩; simp [h0]
    · obtain ⟨_, _, _, _, _, _, _, hvar⟩ := theorem_3d_part_c F h0
      obtain ⟨_, v_n, hv_n_sol, _⟩ := hvar η hη
      exact ⟨v_n, hv_n_sol⟩
  choose v_seq hv_seq using hv_n
  have hY_tend : Tendsto (fun n => @inner ℝ (Lp ℝ 2 σ) _ (φ_n n) (F.trace (v_seq n))) atTop
      (𝓝 (@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v))) :=
    footprint_real_mobility_tendsto F hη hφ_tend hv hv_seq
  -- Step 6.3: Prove `∫_{K_n} φ ψ ω k dσ → ∫_Γ φ ψ ω k dσ` for every `ω > 0, k : α` by DCT
  have hpair_tend : ∀ ω ∈ Ioi (0 : ℝ), ∀ k : α,
      Tendsto (fun n => ∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ) atTop
        (𝓝 (∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ)) := by
    intro ω hω k
    obtain ⟨ψ_core, ψ_ext, M, hdecomp, hcore_L2, hext_meas, hext_bd⟩ := W.core_ext_decomp hω k
    have hφc_L2 : MemLp (fun y => (φ y : ℂ)) 2 σ := Complex.ofRealCLM.comp_memLp' W.hφ_L2
    have hφc_L1 : Integrable (fun y => (φ y : ℂ)) σ := Complex.ofRealCLM.integrable_comp W.hφ_L1
    have hprod_core : Integrable (fun y => (φ y : ℂ) * ψ_core y) σ :=
      hφc_L2.integrable_mul hcore_L2
    have hprod_ext : Integrable (fun y => (φ y : ℂ) * ψ_ext y) σ := by
      refine (hφc_L1.norm.const_mul (max M 0)).mono'
        (hφc_L1.aestronglyMeasurable.mul hext_meas) ?_
      filter_upwards [hext_bd] with y hy
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy.trans (le_max_left _ _)) (norm_nonneg _)
    have hprod_int : Integrable (fun y => (φ y : ℂ) * W.ψ ω k y) σ :=
      (hprod_core.add hprod_ext).congr (Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply, hdecomp y]; ring)
    have hind_eq : ∀ n, ∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ =
        ∫ y, Set.indicator (W.K_n n) (fun y => (φ y : ℂ) * W.ψ ω k y) y ∂σ := fun n =>
      (integral_indicator (W.hKn_meas n)).symm
    simp_rw [hind_eq]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖(φ y : ℂ) * W.ψ ω k y‖) ?_
      hprod_int.norm ?_ ?_
    · intro n; exact hprod_int.aestronglyMeasurable.indicator (W.hKn_meas n)
    · intro n; exact Filter.Eventually.of_forall fun y => norm_indicator_le_norm_self _ _
    · refine Filter.Eventually.of_forall fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [W.hKn_union y] with n hn
      simp [Set.indicator_of_mem hn]
  -- Step 6.4: Double Fatou (over `k : α` and `ω ∈ Ioi 0`) proving BOTH `IntegrableOn` and (2.33)
  set C_norm : ℝ := 4 / ((2 * Real.pi) ^ d * W.ρ₀ * W.c₀ ^ d)
  have hCpos : 0 < C_norm := by
    have hpi := Real.pi_pos; have hρ := W.hρ₀; have hc := W.hc₀; positivity
  let f_n : ℕ → ℝ → ℝ := fun n ω =>
    ω ^ (d - 1) * (∫ k : α, ‖(∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2 ∂W.μ_S)
  let f : ℝ → ℝ := fun ω =>
    ω ^ (d - 1) * (∫ k : α, ‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2 ∂W.μ_S)
  have hnorm4 : ∀ (z : ℂ), ‖z / 2‖ ^ 2 = (1 / 4 : ℝ) * ‖z‖ ^ 2 := fun z => by
    rw [norm_div, Complex.norm_ofNat, div_pow]; ring
  have hpair_scale : ∀ (n : ℕ) (ω : ℝ),
      ∫ k : α, ‖∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ‖ ^ 2 ∂W.μ_S =
      4 * ∫ k : α, ‖(∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2 ∂W.μ_S := fun n ω => by
    simp_rw [hnorm4, integral_const_mul]; ring
  -- Step 6.3b: Derive Step 3's adjoint-trace resolvent reduction `Y_{φ_n}(η) = η ⟨γ^* φ_n, (L + η²)^{-1} γ^* φ_n⟩`
  -- and apply the resolvent spectral formula and the derived boundary density.
  have hfn_and_bound : ∀ n,
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f_n n ω) (Ioi (0 : ℝ)) volume ∧
      C_norm * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_n n ω) ≤
        @inner ℝ (Lp ℝ 2 σ) _ (φ_n n) (F.trace (v_seq n)) := fun n => by
    let u_n : V := η⁻¹ • v_seq n
    have hu_n_sol : ∀ w : V, F.aForm u_n w + η ^ 2 * F.mForm u_n w =
        @inner ℝ (Lp ℝ 2 σ) _ (φ_n n) (F.trace w) := fun w => by
      have hv0 := hv_seq n w
      have ha_s : F.aForm u_n w = η⁻¹ * F.aForm (v_seq n) w := by
        change F.aForm (η⁻¹ • v_seq n) w = _
        rw [map_smul]; simp [smul_eq_mul]
      have hm_s : F.mForm u_n w = η⁻¹ * F.mForm (v_seq n) w := by
        change F.mForm (η⁻¹ • v_seq n) w = _
        rw [map_smul]; simp [smul_eq_mul]
      rw [ha_s, hm_s]
      have hη0 : η ≠ 0 := hη.ne'
      have hlin : η⁻¹ * F.aForm (v_seq n) w + η ^ 2 * (η⁻¹ * F.mForm (v_seq n) w) =
          (1 / η) * F.aForm (v_seq n) w + η * F.mForm (v_seq n) w := by
        field_simp
      rw [hlin, hv0]
    have hY_eq_quad : @inner ℝ (Lp ℝ 2 σ) _ (φ_n n) (F.trace (v_seq n)) =
        η * (F.aForm u_n u_n + η ^ 2 * F.mForm u_n u_n) := by
      have hv_self := hv_seq n (v_seq n)
      have ha_uu : F.aForm u_n u_n = η⁻¹ * (η⁻¹ * F.aForm (v_seq n) (v_seq n)) := by
        change F.aForm (η⁻¹ • v_seq n) (η⁻¹ • v_seq n) = _
        rw [map_smul]; simp [map_smul, smul_eq_mul]
      have hm_uu : F.mForm u_n u_n = η⁻¹ * (η⁻¹ * F.mForm (v_seq n) (v_seq n)) := by
        change F.mForm (η⁻¹ • v_seq n) (η⁻¹ • v_seq n) = _
        rw [map_smul]; simp [map_smul, smul_eq_mul]
      rw [← hv_self, ha_uu, hm_uu]
      have hη0 : η ≠ 0 := hη.ne'
      field_simp
    obtain ⟨hbody_int, hother_int, hquad_eq⟩ := W.hspectral_resolvent n η hη u_n hu_n_sol
    let C_raw : ℝ := 1 / ((2 * Real.pi) ^ d * W.ρ₀ * W.c₀ ^ d)
    have hCraw_pos : 0 < C_raw := by
      have hpi := Real.pi_pos; have hρ := W.hρ₀; have hc := W.hc₀; positivity
    let dens_n : ℝ → ℝ := fun ω =>
      C_raw * ω ^ (d - 1) * (∫ k : α, ‖∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ‖ ^ 2 ∂W.μ_S)
    have hdens_meas : Measurable dens_n := by
      have hp_meas : Measurable (fun ω : ℝ =>
          ∫ k : α, ‖∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ‖ ^ 2 ∂W.μ_S) := by
        have : (fun ω : ℝ => ∫ k : α, ‖∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ‖ ^ 2 ∂W.μ_S) =
            fun ω => 4 * ∫ k : α, ‖(∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2 ∂W.μ_S :=
          funext (hpair_scale n)
        rw [this]; exact measurable_const.mul (W.hpair_meas_n n)
      exact (measurable_const.mul (measurable_id.pow_const (d - 1))).mul hp_meas
    have hdens_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ dens_n ω := fun ω hω =>
      mul_nonneg (mul_nonneg hCraw_pos.le (pow_nonneg (le_of_lt hω) _))
        (integral_nonneg fun _ => sq_nonneg _)
    have hres_meas : Measurable (fun lam : ℝ => (η ^ 2 + lam)⁻¹) :=
      (measurable_const.add measurable_id).inv
    have hres_nn : ∀ lam ∈ Ici (0 : ℝ), 0 ≤ (η ^ 2 + lam)⁻¹ := fun lam hlam =>
      inv_nonneg.2 (add_nonneg (sq_nonneg η) hlam)
    have hcov := integral_of_wilcox_density hdens_meas hdens_nn hres_meas hres_nn
      (W.boundary_density n)
    have hint_dens : IntegrableOn (fun ω : ℝ => (η ^ 2 + ω ^ 2)⁻¹ * dens_n ω)
        (Ioi (0 : ℝ)) volume := hcov.1.1 hbody_int
    have hbody_eq : ∫ lam in Ici (0 : ℝ), (η ^ 2 + lam)⁻¹ ∂(W.μ_body_n n) =
        ∫ ω in Ioi (0 : ℝ), (η ^ 2 + ω ^ 2)⁻¹ * dens_n ω := hcov.2 hbody_int
    have hfn_int_n : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f_n n ω)
        (Ioi (0 : ℝ)) volume := by
      have hscaled : IntegrableOn (fun ω : ℝ => (η / C_norm) * ((η ^ 2 + ω ^ 2)⁻¹ * dens_n ω))
          (Ioi (0 : ℝ)) volume := hint_dens.const_mul (η / C_norm)
      refine IntegrableOn.congr_fun hscaled (fun ω _ => ?_) measurableSet_Ioi
      dsimp only [dens_n, f_n, C_raw, C_norm]
      rw [hpair_scale n ω]
      have hpi0 : (2 * Real.pi) ^ d ≠ 0 := by positivity
      have hρ0 : W.ρ₀ ≠ 0 := W.hρ₀.ne'
      have hc0 : W.c₀ ^ d ≠ 0 := pow_ne_zero d W.hc₀.ne'
      field_simp
    refine ⟨hfn_int_n, ?_⟩
    have hother_nn : 0 ≤ ∫ lam in Ici (0 : ℝ), (η ^ 2 + lam)⁻¹ ∂(W.μ_other_n n) :=
      setIntegral_nonneg measurableSet_Ici hres_nn
    have hscale_body : η * (∫ ω in Ioi (0 : ℝ), (η ^ 2 + ω ^ 2)⁻¹ * dens_n ω) =
        C_norm * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_n n ω) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => ?_
      dsimp only [dens_n, f_n, C_raw, C_norm]
      rw [hpair_scale n ω]; ring
    rw [hY_eq_quad, hquad_eq, hbody_eq, mul_add, hscale_body]
    linarith [mul_nonneg hη.le hother_nn]
  have hfn_int : ∀ n, IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f_n n ω)
      (Ioi (0 : ℝ)) volume := fun n => (hfn_and_bound n).1
  have hbound_n : ∀ n, C_norm * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_n n ω) ≤
      @inner ℝ (Lp ℝ 2 σ) _ (φ_n n) (F.trace (v_seq n)) := fun n => (hfn_and_bound n).2
  -- Inner Fatou on `(α, W.μ_S)` for each `ω > 0`
  have hker_meas : Measurable (fun ω : ℝ => η / (η ^ 2 + ω ^ 2)) :=
    measurable_const.div (measurable_const.add (measurable_id.pow_const 2))
  have hpow_meas : Measurable (fun ω : ℝ => ω ^ (d - 1)) := measurable_id.pow_const (d - 1)
  let g_n : ℕ → ℝ → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f_n n ω)
  let g_lim : ℝ → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * ω ^ (d - 1)) *
      ∫⁻ k : α, ENNReal.ofReal (‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2) ∂W.μ_S
  have hgn_meas : ∀ n, Measurable (g_n n) := fun n =>
    ENNReal.continuous_ofReal.measurable.comp (hker_meas.mul (hpow_meas.mul (W.hpair_meas_n n)))
  have hinner_fatou : ∀ ω ∈ Ioi (0 : ℝ),
      g_lim ω ≤ liminf (fun n => g_n n ω) atTop := by
    intro ω hω
    set c : ℝ := (η / (η ^ 2 + ω ^ 2)) * ω ^ (d - 1)
    have hc_nn : 0 ≤ c := mul_nonneg (by positivity) (pow_nonneg (le_of_lt hω) _)
    let h_n : ℕ → α → ℝ≥0∞ := fun n k =>
      ENNReal.ofReal (c * ‖(∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2)
    have hh_meas : ∀ n, Measurable (h_n n) := fun n =>
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (W.hpair_meas_k ω hω n))
    have hfat_k := lintegral_liminf_le (μ := W.μ_S) (u := atTop) hh_meas
    have hlim_k : ∀ k : α,
        ENNReal.ofReal c * ENNReal.ofReal (‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2) =
        liminf (fun n => h_n n k) atTop := fun k => by
      have ht : Tendsto (fun n => h_n n k) atTop
          (𝓝 (ENNReal.ofReal (c * ‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2))) := by
        have h1 := ((hpair_tend ω hω k).div_const (2 : ℂ)).norm.pow 2
        exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_mul c)
      rw [← ENNReal.ofReal_mul hc_nn]
      exact ht.liminf_eq.symm
    have hkn_eq : ∀ n, ∫⁻ k : α, h_n n k ∂W.μ_S = g_n n ω := fun n => by
      have hint_c : Integrable (fun k : α =>
          c * ‖(∫ y in W.K_n n, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2) W.μ_S :=
        (W.hpair_int_k ω hω n).const_mul c
      have h1 := (ofReal_integral_eq_lintegral_ofReal hint_c
        (Filter.Eventually.of_forall fun k => mul_nonneg hc_nn (sq_nonneg _))).symm
      rw [h1, integral_const_mul]
      dsimp only [g_n, f_n, c]
      congr 1; ring
    calc g_lim ω
        = ∫⁻ k : α, ENNReal.ofReal c *
            ENNReal.ofReal (‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2) ∂W.μ_S := by
          dsimp only [g_lim, c]
          exact (lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp (W.hpair_meas_k_lim ω hω))).symm
      _ = ∫⁻ k : α, liminf (fun n => h_n n k) atTop ∂W.μ_S := by
          refine lintegral_congr fun k => hlim_k k
      _ ≤ liminf (fun n => ∫⁻ k : α, h_n n k ∂W.μ_S) atTop := hfat_k
      _ = liminf (fun n => g_n n ω) atTop := by simp_rw [hkn_eq]
  -- Outer Fatou on `(Ioi 0, volume)`
  have hIn_eq : ∀ n, ∫⁻ ω in Ioi (0 : ℝ), g_n n ω =
      ENNReal.ofReal (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_n n ω) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (hfn_int n)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
        mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (le_of_lt hω) _)
          (integral_nonneg fun _ => sq_nonneg _)))).symm
  have hlim_le : liminf (fun n => ∫⁻ ω in Ioi (0 : ℝ), g_n n ω) atTop ≤
      ENNReal.ofReal ((@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v)) / C_norm) := by
    have hYdiv : Tendsto (fun n => ENNReal.ofReal ((@inner ℝ (Lp ℝ 2 σ) _ (φ_n n) (F.trace (v_seq n))) / C_norm))
        atTop (𝓝 (ENNReal.ofReal ((@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v)) / C_norm))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hY_tend.div_const C_norm)
    rw [← hYdiv.liminf_eq]
    refine liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    rw [hIn_eq n]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hCpos).2 (hbound_n n))
  have hglim_le : ∫⁻ ω in Ioi (0 : ℝ), g_lim ω ≤
      ENNReal.ofReal ((@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v)) / C_norm) := by
    calc ∫⁻ ω in Ioi (0 : ℝ), g_lim ω
        ≤ ∫⁻ ω in Ioi (0 : ℝ), liminf (fun n => g_n n ω) atTop :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hinner_fatou)
      _ ≤ liminf (fun n => ∫⁻ ω in Ioi (0 : ℝ), g_n n ω) atTop :=
          lintegral_liminf_le (μ := volume.restrict (Ioi (0 : ℝ))) (u := atTop) hgn_meas
      _ ≤ ENNReal.ofReal ((@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v)) / C_norm) := hlim_le
  -- Direct bound on `ofReal ((η/(η²+ω²)) * f ω)` (avoiding `aemeasurable g_lim` altogether!)
  have hofReal_le_glim : ∀ ω ∈ Ioi (0 : ℝ),
      ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f ω) ≤ g_lim ω := fun ω hω => by
    dsimp only [g_lim, f]
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg (le_of_lt hω) _))]
    gcongr
    by_cases hint_k : Integrable (fun k : α => ‖(∫ y, (φ y : ℂ) * W.ψ ω k y ∂σ) / 2‖ ^ 2) W.μ_S
    · rw [ofReal_integral_eq_lintegral_ofReal hint_k (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    · rw [integral_undef hint_k, ENNReal.ofReal_zero]; exact zero_le
  have hlint_f_le : ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f ω) ≤
      ENNReal.ofReal ((@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v)) / C_norm) :=
    (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hofReal_le_glim)).trans hglim_le
  have hf_int : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f ω) (Ioi (0 : ℝ)) volume := by
    refine ⟨(hker_meas.mul (hpow_meas.mul W.hpair_meas)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ ω in Ioi (0 : ℝ), ‖(η / (η ^ 2 + ω ^ 2)) * f ω‖ₑ =
        ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f ω) := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω => ?_)
      have hnn : 0 ≤ (η / (η ^ 2 + ω ^ 2)) * f ω :=
        mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (le_of_lt hω) _)
          (integral_nonneg fun _ => sq_nonneg _))
      dsimp only
      rw [Real.eNorm_eq_ofReal hnn]
    rw [hcongr]
    exact lt_of_le_of_lt hlint_f_le ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  have hI_eq : ENNReal.ofReal (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f ω) =
      ∫⁻ ω in Ioi (0 : ℝ), ENNReal.ofReal ((η / (η ^ 2 + ω ^ 2)) * f ω) :=
    ofReal_integral_eq_lintegral_ofReal hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ω hω =>
        mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (le_of_lt hω) _)
          (integral_nonneg fun _ => sq_nonneg _)))
  have hY_nn : 0 ≤ (@inner ℝ (Lp ℝ 2 σ) _ φ_Lp (F.trace v)) / C_norm := by
    refine div_nonneg ?_ hCpos.le
    refine ge_of_tendsto hY_tend (Filter.Eventually.of_forall fun n => ?_)
    exact le_trans (mul_nonneg hCpos.le (setIntegral_nonneg measurableSet_Ioi fun ω hω =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (le_of_lt hω) _)
        (integral_nonneg fun _ => sq_nonneg _)))) (hbound_n n)
  rw [← hI_eq, ENNReal.ofReal_le_ofReal_iff hY_nn] at hlint_f_le
  exact (le_div_iff₀' hCpos).1 hlint_f_le

/-! ### Step 3 Complete: `λ = 0` Constant Vanishing, `λ > 0` Even Reflection + Rellich, and `μ_other = 0` -/

/-- **Divergence-free integral of a smooth compactly supported function:**
for any `h ∈ C_c^∞(ℝ^d)` and coordinate `i : Fin d`, `∫_{ℝ^d} ∂_i h = 0`
(proved via translation invariance + Mean Value Theorem + Dominated Convergence). -/
theorem integral_fderiv_single_eq_zero_of_compactSupport {d : ℕ}
    {h : Euc d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hcs : HasCompactSupport h) (i : Fin d) :
    ∫ x : Euc d, fderiv ℝ h x (EuclideanSpace.single i 1) = 0 := by
  let e : Euc d := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  have hfd_cont : Continuous (fun x => ‖fderiv ℝ h x‖) :=
    (hh.continuous_fderiv (by simp)).norm
  obtain ⟨M0, hM0⟩ := hfd_cont.bounded_above_of_compact_support (hcs.fderiv ℝ).norm
  set M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ x, ‖fderiv ℝ h x‖ ≤ M := fun x =>
    le_trans (by simpa using hM0 x) (le_max_left _ _)
  obtain ⟨R0, hR0⟩ := hcs.isBounded.subset_closedBall (0 : Euc d)
  set R : ℝ := max R0 0 + 2
  have hR_pos : 0 < R := by positivity
  let bound : Euc d → ℝ := (Metric.closedBall (0 : Euc d) R).indicator (fun _ => M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  let seq : ℕ → Euc d → ℝ := fun n x =>
    ((n : ℝ) + 1) * (h (x + (((n : ℝ) + 1)⁻¹) • e) - h x)
  have hseq_zero : ∀ n : ℕ, ∫ x : Euc d, seq n x = 0 := by
    intro n
    have hint : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hcs
    have hint_shift : Integrable (fun x => h (x + (((n : ℝ) + 1)⁻¹) • e)) volume :=
      hint.comp_add_right _
    have hsub : ∫ x : Euc d, (h (x + (((n : ℝ) + 1)⁻¹) • e) - h x) = 0 := by
      rw [integral_sub hint_shift hint, integral_add_right_eq_self h (((n : ℝ) + 1)⁻¹ • e), sub_self]
    simp only [seq, integral_const_mul, hsub, mul_zero]
  have htend : Tendsto (fun n => ∫ x : Euc d, seq n x) atTop
      (𝓝 (∫ x : Euc d, fderiv ℝ h x e)) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => ((hh.continuous.comp (continuous_id.add continuous_const)).sub
        hh.continuous).const_mul _ |>.aestronglyMeasurable)
      hbound_int
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · set t : ℝ := ((n : ℝ) + 1)⁻¹
      have ht_pos : 0 < t := by positivity
      have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      by_cases hx : x ∈ Metric.closedBall (0 : Euc d) R
      · dsimp only [bound]; rw [Set.indicator_of_mem hx]
        have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
          (s := Set.univ) (f := h) (fun y _ => hh.differentiable (by simp) y)
          (fun y _ => hM_bd y) convex_univ (Set.mem_univ x) (Set.mem_univ (x + t • e))
        have hstep : ‖(x + t • e) - x‖ = t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
        rw [hstep] at hlip
        simp only [seq, norm_mul, Real.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
        have hinv : ((n : ℝ) + 1) * t = 1 := mul_inv_cancel₀ (by positivity)
        calc ((n : ℝ) + 1) * ‖h (x + t • e) - h x‖
            ≤ ((n : ℝ) + 1) * (M * t) := mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = M * (((n : ℝ) + 1) * t) := by ring
          _ = M := by rw [hinv, mul_one]
      · dsimp only [bound]; rw [Set.indicator_of_notMem hx]
        have hx_gt : R < ‖x‖ := by
          have := not_le.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
          exact this
        have hx_out : x ∉ tsupport h := fun hm => by
          have h1 : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hm
          have h2 : R0 ≤ max R0 0 := le_max_left _ _
          linarith
        have hxs_out : x + t • e ∉ tsupport h := fun hm => by
          have h1 : ‖x + t • e‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hm
          have htri : ‖x‖ ≤ ‖x + t • e‖ + ‖t • e‖ := by
            have := norm_sub_le (x + t • e) (t • e)
            simpa using this
          have hte : ‖t • e‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
          have h2 : R0 ≤ max R0 0 := le_max_left _ _
          linarith
        dsimp only [seq]
        rw [image_eq_zero_of_notMem_tsupport hx_out, image_eq_zero_of_notMem_tsupport hxs_out]
        simp
    · have hderiv : HasDerivAt (fun t : ℝ => h (x + t • e)) (fderiv ℝ h x e) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
        have h2 := (hh.differentiable (by simp) (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 h1
        simpa [Function.comp_def] using h2
      have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
      have htend0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.Eventually.of_forall fun n => inv_ne_zero (by positivity))
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := hslope.comp htend0
      refine hcomp.congr' (Filter.Eventually.of_forall fun n => ?_)
      dsimp only [Function.comp_def, seq]
      simp [smul_eq_mul]
  exact tendsto_nhds_unique htend (by simp [hseq_zero])

/-- Any smooth compactly supported function `φ ∈ C_c^∞(ℝ^d)` belongs to `H¹(D)` on every open
set `D ⊆ ℝ^d`, with weak value `φ` and weak gradient `gradVec φ`. -/
noncomputable def H1Space.ofSmoothCompact {d : ℕ} (D : Opens (Euc d))
    (φ : Euc d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    H1Space D := by
  let μ := volume.restrict (D : Set (Euc d))
  have hu_mem : MemLp φ 2 μ := memLp_of_compactSupport_continuous D hφ.continuous hcs
  have hg_cont : Continuous (gradVec φ) := continuous_gradVec hφ
  have hg_cs : HasCompactSupport (gradVec φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs ?_
    intro x hx
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hfd : fderiv ℝ φ x = 0 := by simpa using h0.fderiv_eq
    apply hx
    ext i
    simp [gradVec_apply, hfd]
  have hg_mem : MemLp (gradVec φ) 2 μ :=
    (hg_cont.memLp_of_hasCompactSupport hg_cs).restrict (D : Set (Euc d))
  refine ⟨WithLp.toLp 2 (hu_mem.toLp φ, hg_mem.toLp (gradVec φ)), ?_⟩
  intro ψ hψ hψ_cs hψ_sub i
  have hL : ∫ x in (D : Set (Euc d)), (hu_mem.toLp φ x) * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      ∫ x in (D : Set (Euc d)), φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp] with x hx
    rw [hx]
  have hR : ∫ x in (D : Set (Euc d)), (hg_mem.toLp (gradVec φ) x) i * ψ x =
      ∫ x in (D : Set (Euc d)), fderiv ℝ φ x (EuclideanSpace.single i 1) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx, gradVec_apply]
  change ∫ x in (D : Set (Euc d)), (hu_mem.toLp φ x) * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
    - ∫ x in (D : Set (Euc d)), (hg_mem.toLp (gradVec φ) x) i * ψ x
  rw [hL, hR]
  have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x * ψ x) := hφ.mul hψ
  have hprod_cs : HasCompactSupport (fun x => φ x * ψ x) := hψ_cs.mul_left
  have h0 := integral_fderiv_single_eq_zero_of_compactSupport hprod_cd hprod_cs i
  have hderiv : ∀ x, fderiv ℝ (fun y => φ y * ψ y) x (EuclideanSpace.single i 1) =
      φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
      fderiv ℝ φ x (EuclideanSpace.single i 1) * ψ x := by
    intro x
    have h1 : HasFDerivAt (fun y => φ y * ψ y) (φ x • fderiv ℝ ψ x + ψ x • fderiv ℝ φ x) x :=
      ((hφ.differentiable (by simp) x).hasFDerivAt).mul ((hψ.differentiable (by simp) x).hasFDerivAt)
    rw [h1.fderiv]
    change φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
      ψ x * fderiv ℝ φ x (EuclideanSpace.single i 1) = _
    ring
  have hD_eq : ∫ x in (D : Set (Euc d)),
        (φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
          fderiv ℝ φ x (EuclideanSpace.single i 1) * ψ x) =
      ∫ x : Euc d, fderiv ℝ (fun y => φ y * ψ y) x (EuclideanSpace.single i 1) := by
    simp_rw [← hderiv]
    rw [← setIntegral_univ (μ := (volume : Measure (Euc d)))
      (f := fun x => fderiv ℝ (fun y => φ y * ψ y) x (EuclideanSpace.single i 1))]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (Set.subset_univ _) ?_).symm
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hnot : x ∉ tsupport (fun y => φ y * ψ y) := fun hm =>
      hx.2 (hψ_sub (tsupport_mul_subset_right (f := φ) (g := ψ) hm))
    have hloc : (fun y => φ y * ψ y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hfd : fderiv ℝ (fun y => φ y * ψ y) x = 0 := by simpa using hloc.fderiv_eq
    simp [hfd]
  have hint1 : IntegrableOn (fun x => φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1))
      (D : Set (Euc d)) volume :=
    (hφ.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hψ_cs i).mul_left |>.integrableOn
  have hint2 : IntegrableOn (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * ψ x)
      (D : Set (Euc d)) volume :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hψ.continuous).integrable_of_hasCompactSupport
      hψ_cs.mul_left |>.integrableOn
  rw [integral_add hint1 hint2, h0] at hD_eq
  linarith

lemma H1Space.ofSmoothCompact_val_ae {d : ℕ} (D : Opens (Euc d))
    (φ : Euc d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    (H1Space.valCLM D (H1Space.ofSmoothCompact D φ hφ hcs) : Euc d → ℝ) =ᵐ[
      volume.restrict (D : Set (Euc d))] φ :=
  (memLp_of_compactSupport_continuous D hφ.continuous hcs).coeFn_toLp

lemma H1Space.ofSmoothCompact_grad_ae {d : ℕ} (D : Opens (Euc d))
    (φ : Euc d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ) :
    (H1Space.gradCLM D (H1Space.ofSmoothCompact D φ hφ hcs) : Euc d → Euc d) =ᵐ[
      volume.restrict (D : Set (Euc d))] gradVec φ := by
  have hg_cs : HasCompactSupport (gradVec φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hfd : fderiv ℝ φ x = 0 := by simpa using h0.fderiv_eq
    apply hx; ext i; simp [gradVec_apply, hfd]
  exact ((continuous_gradVec hφ).memLp_of_hasCompactSupport hg_cs |>.restrict (D : Set (Euc d))).coeFn_toLp

/-- Helper: any `L²(D)` function is locally integrable on `D`. -/
lemma memLp_two_locallyIntegrableOn {d : ℕ} {D : Opens (Euc d)} {u : Euc d → ℝ}
    (hu : MemLp u 2 (volume.restrict (D : Set (Euc d)))) :
    LocallyIntegrableOn u (D : Set (Euc d)) volume := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 D.isOpen x hx
  refine ⟨Metric.closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
  have hsub : Metric.closedBall x (r / 2) ⊆ (D : Set (Euc d)) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hmem : MemLp u 2 (volume.restrict (Metric.closedBall x (r / 2))) :=
    hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact hmem.integrable one_le_two

/-- Local constancy on an open ball `ball x₀ r` with `closedBall x₀ (3*r) ⊆ D` for `IsWeakGrad D u 0`. -/
lemma ae_const_on_ball_of_isWeakGrad_zero {d : ℕ} {D : Opens (Euc d)}
    {u : Euc d → ℝ} (hu_loc : LocallyIntegrableOn u (D : Set (Euc d)) volume)
    (hwg : IsWeakGrad D u 0)
    (x₀ : Euc d) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall x₀ (3 * r) ⊆ (D : Set (Euc d))) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (Metric.ball x₀ r)] fun _ => c := by
    -- Build normalized smooth mollifier η with supp η ⊆ closedBall 0 1 and ∫ η = 1
    let b0 : ContDiffBump (0 : Euc d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    have hb0_int_pos : 0 < ∫ z : Euc d, (b0 : Euc d → ℝ) z := by
      have hge : ∫ z in Metric.closedBall (0 : Euc d) (1 / 2), (1 : ℝ) ≤
          ∫ z : Euc d, (b0 : Euc d → ℝ) z := by
        have h1 : ∫ z in Metric.closedBall (0 : Euc d) (1 / 2), (1 : ℝ) ≤
            ∫ z in Metric.closedBall (0 : Euc d) (1 / 2), (b0 : Euc d → ℝ) z := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            (b0.continuous.integrable_of_hasCompactSupport b0.hasCompactSupport).integrableOn
            measurableSet_closedBall fun z hz => ?_
          rw [b0.one_of_mem_closedBall hz]
        have h2 : ∫ z in Metric.closedBall (0 : Euc d) (1 / 2), (b0 : Euc d → ℝ) z ≤
            ∫ z : Euc d, (b0 : Euc d → ℝ) z :=
          setIntegral_le_integral (b0.continuous.integrable_of_hasCompactSupport b0.hasCompactSupport)
            (Filter.Eventually.of_forall fun _ => b0.nonneg)
        exact h1.trans h2
      have hpos : 0 < ∫ z in Metric.closedBall (0 : Euc d) (1 / 2), (1 : ℝ) := by
        simp only [setIntegral_const, smul_eq_mul, mul_one]
        exact ENNReal.toReal_pos
          (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num))
            (measure_mono Metric.ball_subset_closedBall)).ne'
          measure_closedBall_lt_top.ne
      linarith
    let I0 : ℝ := ∫ z : Euc d, (b0 : Euc d → ℝ) z
    let η : Euc d → ℝ := fun z => I0⁻¹ * (b0 : Euc d → ℝ) z
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.mul (b0.contDiff (n := (⊤ : ℕ∞)))
    have hη_cs : HasCompactSupport η := b0.hasCompactSupport.mul_left
    have hη_nn : ∀ z, 0 ≤ η z := fun z => mul_nonneg (inv_nonneg.2 hb0_int_pos.le) b0.nonneg
    have hη_int1 : ∫ z : Euc d, η z = 1 := by
      simp only [η, integral_const_mul, I0]
      exact inv_mul_cancel₀ hb0_int_pos.ne'
    have hη_supp : tsupport η ⊆ Metric.closedBall (0 : Euc d) 1 :=
      (tsupport_mul_subset_right (f := fun _ => I0⁻¹) (g := (b0 : Euc d → ℝ))).trans
        (by rw [b0.tsupport_eq])
    -- For every ψ ∈ C_c^∞(ball x₀ r) with ∫ ψ = 0, show ∫_{ball x₀ r} u ψ = 0 via mollification
    have horth_mean0 : ∀ ψ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball x₀ r → (∫ x : Euc d, ψ x = 0) →
        ∫ x in Metric.ball x₀ r, u x * ψ x = 0 := by
      intro ψ hψ hψ_cs hψ_sub hψ_mean0
      have huK : IntegrableOn u (Metric.closedBall x₀ (3 * r)) volume :=
        (hu_loc.mono_set hsub).integrableOn_isCompact (isCompact_closedBall x₀ (3 * r))
      let ε_seq : ℕ → ℝ := fun n => r / ((n : ℝ) + 2)
      have hε_pos : ∀ n, 0 < ε_seq n := fun n => by positivity
      have hε_lt : ∀ n, ε_seq n < r := fun n => by
        dsimp only [ε_seq]
        exact div_lt_self hr (by linarith)
      have hu_moll_const : ∀ n : ℕ, ∃ c_n : ℝ, ∀ x ∈ Metric.ball x₀ r,
          (∫ y in Metric.closedBall x₀ (3 * r),
            u y * ((ε_seq n)⁻¹ ^ d * η ((ε_seq n)⁻¹ • (x - y)))) = c_n := by
        intro n
        set ε := ε_seq n
        have hε : 0 < ε := hε_pos n
        have hεr : ε < r := hε_lt n
        let η_ε : Euc d → ℝ := fun z => ε⁻¹ ^ d * η (ε⁻¹ • z)
        have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun z : Euc d => ε⁻¹ • z) :=
          (ε⁻¹ • ContinuousLinearMap.id ℝ (Euc d)).contDiff
        have hc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc d => ε⁻¹ ^ d) := contDiff_const
        have hηε_cd : ContDiff ℝ (⊤ : ℕ∞) η_ε := hc_cd.mul (hη_cd.comp hscale)
        have hηε_cs : HasCompactSupport η_ε := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) ?_
          intro z hz
          have hnz : η (ε⁻¹ • z) ≠ 0 := by
            intro h0; exact hz (by simp [η_ε, h0])
          have hmem : ε⁻¹ • z ∈ Metric.closedBall (0 : Euc d) 1 := hη_supp (subset_tsupport η hnz)
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)] at hmem
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖z‖ ≤ ε * 1 := by
            rwa [inv_mul_le_iff₀ hε] at hmem
          linarith
        let F : Euc d → Euc d → ℝ := fun x y => u y * η_ε (x - y)
        let F' : Euc d → Euc d → (Euc d →L[ℝ] ℝ) := fun x y => u y • fderiv ℝ η_ε (x - y)
        obtain ⟨Mη0, hMη0⟩ := ((hηε_cd.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
          (hηε_cs.fderiv ℝ).norm
        set Mη : ℝ := max Mη0 0
        have hMη_bd : ∀ z, ‖fderiv ℝ η_ε z‖ ≤ Mη := fun z =>
          le_trans (by simpa using hMη0 z) (le_max_left _ _)
        obtain ⟨Mηv0, hMηv0⟩ := hηε_cd.continuous.norm.bounded_above_of_compact_support hηε_cs.norm
        set Mηv : ℝ := max Mηv0 0
        have hMηv_bd : ∀ z, ‖η_ε z‖ ≤ Mηv := fun z =>
          le_trans (by simpa using hMηv0 z) (le_max_left _ _)
        have hderiv_ball : ∀ x ∈ Metric.ball x₀ r,
            HasFDerivAt (fun x' => ∫ y in Metric.closedBall x₀ (3 * r), F x' y) (0 : Euc d →L[ℝ] ℝ) x := by
          intro x hx
          have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Metric.closedBall x₀ (3 * r))) :=
            huK.aestronglyMeasurable.smul
              ((hηε_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          have hF'_int : Integrable (F' x) (volume.restrict (Metric.closedBall x₀ (3 * r))) :=
            (huK.norm.const_mul Mη).mono' hF'_meas (Filter.Eventually.of_forall fun y => by
              dsimp only [F']; rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hMη_bd _) (norm_nonneg _))
          have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
            (μ := volume.restrict (Metric.closedBall x₀ (3 * r)))
            (s := Metric.ball x₀ r) (F := F) (F' := F') (bound := fun y => Mη * ‖u y‖)
            (Metric.isOpen_ball.mem_nhds hx)
            (Filter.Eventually.of_forall fun x' =>
              huK.aestronglyMeasurable.mul
                (hηε_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            ((huK.norm.const_mul Mηv).mono'
              (huK.aestronglyMeasurable.mul
                (hηε_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun y => by
                dsimp only [F]; rw [norm_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hMηv_bd _) (norm_nonneg _)))
            hF'_meas
            (Filter.Eventually.of_forall fun y x' _ => by
              dsimp only [F']; rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hMη_bd _) (norm_nonneg _))
            (huK.norm.const_mul Mη)
            (Filter.Eventually.of_forall fun y x' _ => by
              have h1 : HasFDerivAt (fun z => z - y) (ContinuousLinearMap.id ℝ (Euc d)) x' :=
                (hasFDerivAt_id x').sub_const y
              have h2 := ((hηε_cd.differentiable (by simp) (x' - y)).hasFDerivAt).comp x' h1
              simpa [F, F'] using h2.const_mul (u y))
          have hzero : ∫ y in Metric.closedBall x₀ (3 * r), F' x y = 0 := by
            ext v
            have hsum_v : ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ) = v := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
            have h_eval : (∫ y in Metric.closedBall x₀ (3 * r), F' x y) v =
                ∫ y in Metric.closedBall x₀ (3 * r), F' x y v := by
              exact ContinuousLinearMap.integral_apply hF'_int v
            rw [h_eval]
            change ∫ y in Metric.closedBall x₀ (3 * r), F' x y v = 0
            have hcoord0 : ∀ i : Fin d,
                ∫ y in Metric.closedBall x₀ (3 * r), F' x y (EuclideanSpace.single i 1) = 0 := by
              intro i
              let φ : Euc d → ℝ := fun y => η_ε (x - y)
              have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hηε_cd.comp (contDiff_const.sub contDiff_id)
              have hφ_cs : HasCompactSupport φ := by
                refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) ?_
                intro y hy
                have hmem : x - y ∈ Metric.closedBall (0 : Euc d) ε := by
                  have hnz : η (ε⁻¹ • (x - y)) ≠ 0 := by
                    intro h0; exact hy (by simp [φ, η_ε, h0])
                  have hm := hη_supp (subset_tsupport η hnz)
                  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.2 hε.le)] at hm
                  rw [Metric.mem_closedBall, dist_zero_right]
                  have : ‖x - y‖ ≤ ε * 1 := by rwa [inv_mul_le_iff₀ hε] at hm
                  linarith
                simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem
              have hφ_subK : tsupport φ ⊆ Metric.closedBall x₀ (3 * r) := by
                intro y hy
                have hball : tsupport φ ⊆ Metric.closedBall x ε :=
                  closure_minimal (fun z hz => by
                    have hnz : η (ε⁻¹ • (x - z)) ≠ 0 := by
                      intro h0; exact hz (by simp [φ, η_ε, h0])
                    have hm := hη_supp (subset_tsupport η hnz)
                    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                      Real.norm_of_nonneg (inv_nonneg.2 hε.le)] at hm
                    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
                    have : ‖x - z‖ ≤ ε * 1 := by rwa [inv_mul_le_iff₀ hε] at hm
                    linarith) Metric.isClosed_closedBall
                have hyx : dist y x ≤ ε := hball hy
                have hxx0 : dist x x₀ < r := Metric.mem_ball.1 hx
                rw [Metric.mem_closedBall]
                linarith [dist_triangle y x x₀]
              have hwg_i := hwg φ hφ_cd hφ_cs (hφ_subK.trans hsub) i
              have hR0 : ∫ y in (D : Set (Euc d)), ((0 : Euc d → Euc d) y) i * φ y = 0 := by simp
              rw [hR0, neg_zero] at hwg_i
              have hD_to_K : ∫ y in (D : Set (Euc d)), u y * fderiv ℝ φ y (EuclideanSpace.single i 1) =
                  ∫ y in Metric.closedBall x₀ (3 * r), u y * fderiv ℝ φ y (EuclideanSpace.single i 1) := by
                refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet hsub ?_
                refine Filter.Eventually.of_forall fun y hy => ?_
                have h0 : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hm => hy.2 (hφ_subK hm))
                have hfd : fderiv ℝ φ y = 0 := by simpa using h0.fderiv_eq
                simp [hfd]
              have hneg : ∀ y, F' x y (EuclideanSpace.single i 1) =
                  -(u y * fderiv ℝ φ y (EuclideanSpace.single i 1)) := by
                intro y
                have hchain : HasFDerivAt φ (-(fderiv ℝ η_ε (x - y))) y := by
                  have h1 : HasFDerivAt (fun z : Euc d => x - z) (-(ContinuousLinearMap.id ℝ (Euc d))) y :=
                    (hasFDerivAt_id y).const_sub x
                  have h2 := ((hηε_cd.differentiable (by simp) (x - y)).hasFDerivAt).comp y h1
                  simpa [Function.comp_def, φ] using h2
                rw [hchain.fderiv]
                change u y * fderiv ℝ η_ε (x - y) (EuclideanSpace.single i 1) =
                  -(u y * (-(fderiv ℝ η_ε (x - y) (EuclideanSpace.single i 1))))
                ring
              simp_rw [hneg, integral_neg]
              rw [← hD_to_K, hwg_i, neg_zero]
            have hlin : ∀ y, F' x y v = ∑ i : Fin d, v i * F' x y (EuclideanSpace.single i 1) := by
              intro y
              conv_lhs => rw [← hsum_v]
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
            simp_rw [hlin]
            have hint_coord : ∀ i : Fin d, IntegrableOn (fun y => v i * F' x y (EuclideanSpace.single i 1))
                (Metric.closedBall x₀ (3 * r)) volume := fun i =>
              ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
                hF'_int).const_mul (v i)
            rw [setIntegral_finset_sum_aux Finset.univ (fun i _ => hint_coord i)]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [integral_const_mul, hcoord0 i, mul_zero]
          simpa [hzero] using hparam
        refine ⟨∫ y in Metric.closedBall x₀ (3 * r), F x₀ y, fun x hx =>
          (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero
            (fun z hz => (hderiv_ball z hz).differentiableAt.differentiableWithinAt)
            (fun z hz => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
              exact (hderiv_ball z hz).fderiv)
            (Metric.mem_ball_self hr) hx |>.symm⟩
      -- By Fubini, ∫_{closedBall x₀ (3r)} u(y) ψ_n(y) dy = 0 for every n
      let ψ_n : ℕ → Euc d → ℝ := fun n y => ∫ z : Euc d, η z * ψ (y + (ε_seq n) • z)
      have hfn_zero : ∀ n : ℕ, ∫ y in Metric.closedBall x₀ (3 * r), u y * ψ_n n y = 0 := by
        intro n
        set ε := ε_seq n
        have hε : 0 < ε := hε_pos n
        obtain ⟨c_n, hc_n⟩ := hu_moll_const n
        have hchange : ∀ y : Euc d,
            ψ_n n y = ∫ x : Euc d, (ε⁻¹ ^ d * η (ε⁻¹ • (x - y))) * ψ x := by
          intro y
          have h1 : ∫ x : Euc d, (ε⁻¹ ^ d * η (ε⁻¹ • (x - y))) * ψ x =
              ∫ w : Euc d, (ε⁻¹ ^ d * η (ε⁻¹ • w)) * ψ (y + w) := by
            have := integral_add_left_eq_self (μ := (volume : Measure (Euc d)))
              (fun w : Euc d => (ε⁻¹ ^ d * η (ε⁻¹ • w)) * ψ (y + w)) (-y)
            simpa [add_assoc, sub_eq_add_neg, add_comm] using this
          rw [h1]
          have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc d)))
            (fun w : Euc d => (ε⁻¹ ^ d * η (ε⁻¹ • w)) * ψ (y + w)) ε (hR := hε.le)
          have hfin : Module.finrank ℝ (Euc d) = d := by simp
          rw [hfin, smul_eq_mul] at hsmul
          have hrew : (fun z : Euc d => (ε⁻¹ ^ d * η (ε⁻¹ • (ε • z))) * ψ (y + ε • z)) =
              fun z => ε⁻¹ ^ d * (η z * ψ (y + ε • z)) := by
            ext z
            rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
            ring
          rw [hrew, integral_const_mul] at hsmul
          have hεd : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'
          have hcancel : (ε ^ d)⁻¹ * (∫ z : Euc d, η z * ψ (y + ε • z)) =
              (ε ^ d)⁻¹ * (∫ w : Euc d, (ε⁻¹ ^ d * η (ε⁻¹ • w)) * ψ (y + w)) := by
            simpa [inv_pow] using hsmul
          exact mul_left_cancel₀ (inv_ne_zero hεd) hcancel
        have hswap : ∫ y in Metric.closedBall x₀ (3 * r), u y * ψ_n n y =
            ∫ x : Euc d, (∫ y in Metric.closedBall x₀ (3 * r),
              u y * (ε⁻¹ ^ d * η (ε⁻¹ • (x - y)))) * ψ x := by
          simp_rw [hchange, ← integral_const_mul]
          have hfub_int : Integrable (Function.uncurry fun (y x : Euc d) =>
              u y * ((ε⁻¹ ^ d * η (ε⁻¹ • (x - y))) * ψ x))
              ((volume.restrict (Metric.closedBall x₀ (3 * r))).prod volume) := by
            obtain ⟨Mη0, hMη0⟩ := hη_cd.continuous.norm.bounded_above_of_compact_support hη_cs.norm
            set Mη : ℝ := max Mη0 0
            have hMη_bd : ∀ z, ‖η z‖ ≤ Mη := fun z =>
              le_trans (by simpa using hMη0 z) (le_max_left _ _)
            have hψ_int : Integrable (fun x : Euc d => ‖ψ x‖) volume :=
              hψ.continuous.norm.integrable_of_hasCompactSupport hψ_cs.norm
            have hprod_int : Integrable (fun p : Euc d × Euc d => (ε⁻¹ ^ d * Mη) * (‖u p.1‖ * ‖ψ p.2‖))
                ((volume.restrict (Metric.closedBall x₀ (3 * r))).prod volume) :=
              (huK.norm.mul_prod hψ_int).const_mul (ε⁻¹ ^ d * Mη)
            have hcont2 : Continuous (fun p : Euc d × Euc d =>
                (ε⁻¹ ^ d * η (ε⁻¹ • (p.2 - p.1))) * ψ p.2) := by
              have hc1 : Continuous (fun p : Euc d × Euc d => ε⁻¹ • (p.2 - p.1)) :=
                (continuous_const_smul ε⁻¹).comp (continuous_snd.sub continuous_fst)
              exact (continuous_const.mul (hη_cd.continuous.comp hc1)).mul
                (hψ.continuous.comp continuous_snd)
            refine hprod_int.mono'
              ((huK.aestronglyMeasurable.comp_fst).mul hcont2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun p => ?_)
            · dsimp only [Function.uncurry]
              rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ε⁻¹ ^ d)]
              have h1 := hMη_bd (ε⁻¹ • (p.2 - p.1))
              have hM0 : 0 ≤ Mη := le_max_right _ _
              have hpos_e : (0 : ℝ) ≤ ε⁻¹ ^ d := by positivity
              have hpos_u : 0 ≤ ‖u p.1‖ := norm_nonneg _
              have hpos_ψ : 0 ≤ ‖ψ p.2‖ := norm_nonneg _
              calc ‖u p.1‖ * (ε⁻¹ ^ d * ‖η (ε⁻¹ • (p.2 - p.1))‖ * ‖ψ p.2‖)
                  ≤ ‖u p.1‖ * (ε⁻¹ ^ d * Mη * ‖ψ p.2‖) := by gcongr
                _ = ε⁻¹ ^ d * Mη * (‖u p.1‖ * ‖ψ p.2‖) := by ring
          rw [integral_integral_swap hfub_int]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_closedBall fun y _ => by ring
        rw [hswap]
        have hconst_int : ∫ x : Euc d, (∫ y in Metric.closedBall x₀ (3 * r),
              u y * (ε⁻¹ ^ d * η (ε⁻¹ • (x - y)))) * ψ x =
            ∫ x : Euc d, c_n * ψ x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          by_cases hx : x ∈ Metric.ball x₀ r
          · rw [hc_n x hx]
          · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hψ_sub hm))
            simp [h0]
        rw [hconst_int, integral_const_mul, hψ_mean0, mul_zero]
      -- Pass to the limit n → ∞ by Dominated Convergence
      obtain ⟨Mψ0, hMψ0⟩ := hψ.continuous.norm.bounded_above_of_compact_support hψ_cs.norm
      set Mψ : ℝ := max Mψ0 0
      have hMψ_bd : ∀ z, ‖ψ z‖ ≤ Mψ := fun z => le_trans (by simpa using hMψ0 z) (le_max_left _ _)
      have hcont_shift : ∀ (n : ℕ) (y : Euc d),
          Continuous (fun z : Euc d => η z * ψ (y + (ε_seq n) • z)) := fun n y =>
        hη_cd.continuous.mul (hψ.continuous.comp ((continuous_const (y := y)).add (continuous_const_smul (ε_seq n))))
      have hψn_bd : ∀ n y, ‖ψ_n n y‖ ≤ Mψ := by
        intro n y
        calc ‖ψ_n n y‖ ≤ ∫ z : Euc d, ‖η z * ψ (y + (ε_seq n) • z)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z : Euc d, η z * Mψ := by
              refine integral_mono
                ((hcont_shift n y).norm.integrable_of_hasCompactSupport hη_cs.mul_right.norm)
                ((hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).mul_const Mψ)
                (fun z => ?_)
              rw [norm_mul, Real.norm_of_nonneg (hη_nn z)]
              exact mul_le_mul_of_nonneg_left (hMψ_bd _) (hη_nn z)
          _ = Mψ := by rw [integral_mul_const, hη_int1, one_mul]
      have hψn_tend : ∀ y : Euc d, Tendsto (fun n => ψ_n n y) atTop (𝓝 (ψ y)) := by
        intro y
        have hlim : Tendsto (fun n => ∫ z : Euc d, η z * ψ (y + (ε_seq n) • z)) atTop
            (𝓝 (∫ z : Euc d, η z * ψ y)) := by
          refine tendsto_integral_of_dominated_convergence (fun z => η z * Mψ)
            (fun n => (hcont_shift n y).aestronglyMeasurable)
            ((hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).mul_const Mψ)
            (fun n => Filter.Eventually.of_forall fun z => by
              rw [norm_mul, Real.norm_of_nonneg (hη_nn z)]
              exact mul_le_mul_of_nonneg_left (hMψ_bd _) (hη_nn z))
            (Filter.Eventually.of_forall fun z => ?_)
          have hε0 : Tendsto ε_seq atTop (𝓝 0) := by
            have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            simpa [ε_seq, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul r
          have harg : Tendsto (fun n => y + (ε_seq n) • z) atTop (𝓝 y) := by
            simpa using tendsto_const_nhds.add (hε0.smul_const z)
          exact tendsto_const_nhds.mul (hψ.continuous.tendsto y |>.comp harg)
        simpa [ψ_n, integral_mul_const, hη_int1] using hlim
      have hψn_cont : ∀ n, Continuous (ψ_n n) := fun n => by
        refine continuous_of_dominated
          (fun y => (hcont_shift n y).aestronglyMeasurable)
          (fun y => Filter.Eventually.of_forall fun z => by
            rw [norm_mul, Real.norm_of_nonneg (hη_nn z)]
            exact mul_le_mul_of_nonneg_left (hMψ_bd _) (hη_nn z))
          ((hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).mul_const Mψ)
          (Filter.Eventually.of_forall fun z =>
            continuous_const.mul (hψ.continuous.comp (continuous_id.add continuous_const)))
      have htend_u : Tendsto (fun n => ∫ y in Metric.closedBall x₀ (3 * r), u y * ψ_n n y) atTop
          (𝓝 (∫ y in Metric.closedBall x₀ (3 * r), u y * ψ y)) :=
        tendsto_integral_of_dominated_convergence (fun y => ‖u y‖ * Mψ)
          (fun n => huK.aestronglyMeasurable.mul (hψn_cont n).aestronglyMeasurable)
          (huK.norm.mul_const Mψ)
          (fun n => Filter.Eventually.of_forall fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hψn_bd n y) (norm_nonneg _))
          (Filter.Eventually.of_forall fun y => tendsto_const_nhds.mul (hψn_tend y))
      have hK0 : ∫ y in Metric.closedBall x₀ (3 * r), u y * ψ y = 0 :=
        tendsto_nhds_unique htend_u (by simp [hfn_zero])
      have hB_eq : ∫ y in Metric.closedBall x₀ (3 * r), u y * ψ y =
          ∫ y in Metric.ball x₀ r, u y * ψ y := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_closedBall.nullMeasurableSet
          (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) ?_
        refine Filter.Eventually.of_forall fun y hy => ?_
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hy.2 (hψ_sub hm)), mul_zero]
      linarith
    -- Pick a fixed normalized bump θ supported in ball x₀ r, define c := ∫ u θ, apply du Bois-Reymond
    let b1 : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hb1_pos : 0 < ∫ z : Euc d, (b1 : Euc d → ℝ) z := by
      have hge : ∫ z in Metric.closedBall x₀ (r / 4), (1 : ℝ) ≤ ∫ z : Euc d, (b1 : Euc d → ℝ) z :=
        (setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          (b1.continuous.integrable_of_hasCompactSupport b1.hasCompactSupport).integrableOn
          measurableSet_closedBall fun z hz => by rw [b1.one_of_mem_closedBall hz]).trans
          (setIntegral_le_integral (b1.continuous.integrable_of_hasCompactSupport b1.hasCompactSupport)
            (Filter.Eventually.of_forall fun _ => b1.nonneg))
      have hpos : 0 < ∫ z in Metric.closedBall x₀ (r / 4), (1 : ℝ) := by
        simp only [setIntegral_const, smul_eq_mul, mul_one]
        exact ENNReal.toReal_pos
          (lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by positivity))
            (measure_mono Metric.ball_subset_closedBall)).ne'
          measure_closedBall_lt_top.ne
      linarith
    let I1 : ℝ := ∫ z : Euc d, (b1 : Euc d → ℝ) z
    let θ : Euc d → ℝ := fun z => I1⁻¹ * (b1 : Euc d → ℝ) z
    have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_const.mul (b1.contDiff (n := (⊤ : ℕ∞)))
    have hθ_cs : HasCompactSupport θ := b1.hasCompactSupport.mul_left
    have hθ_sub : tsupport θ ⊆ Metric.ball x₀ r :=
      (tsupport_mul_subset_right (f := fun _ => I1⁻¹) (g := (b1 : Euc d → ℝ))).trans
        (by rw [b1.tsupport_eq]; exact Metric.closedBall_subset_ball (by dsimp [b1]; linarith))
    have hθ_int1 : ∫ z : Euc d, θ z = 1 := by
      simp only [θ, integral_const_mul, I1]; exact inv_mul_cancel₀ hb1_pos.ne'
    set c : ℝ := ∫ y in Metric.ball x₀ r, u y * θ y
    have hdiff_zero : (fun x => u x - c) =ᵐ[volume.restrict (Metric.ball x₀ r)] 0 := by
      let Bopen : Opens (Euc d) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
      have hloc_sub : LocallyIntegrableOn (fun x => u x - c) (Bopen : Set (Euc d)) volume :=
        (hu_loc.mono_set (Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub))).sub
          (locallyIntegrableOn_const c)
      refine ae_eq_zero_of_integral_contDiff_eq_zero (V := Bopen) hloc_sub fun φ hφ hφ_cs hφ_sub => ?_
      set A : ℝ := ∫ z : Euc d, φ z
      let ψ : Euc d → ℝ := fun z => φ z - A * θ z
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.sub (contDiff_const.mul hθ_cd)
      have hψ_cs : HasCompactSupport ψ := hφ_cs.sub hθ_cs.mul_left
      have hψ_sub : tsupport ψ ⊆ Metric.ball x₀ r :=
        (tsupport_sub φ (fun z => A * θ z)).trans (Set.union_subset hφ_sub
          ((tsupport_mul_subset_right (f := fun _ => A) (g := θ)).trans hθ_sub))
      have hψ_mean0 : ∫ z : Euc d, ψ z = 0 := by
        rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφ_cs)
          ((hθ_cd.continuous.integrable_of_hasCompactSupport hθ_cs).const_mul A),
          integral_const_mul, hθ_int1, mul_one, sub_self]
      have h0 := horth_mean0 ψ hψ_cd hψ_cs hψ_sub hψ_mean0
      have hint_uφ : IntegrableOn (fun x => u x * φ x) (Metric.ball x₀ r) volume :=
        integrableOn_mul_of_locallyIntegrableOn_compactSupport (B := Bopen)
          (hu_loc.mono_set (Metric.ball_subset_closedBall.trans
            ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub)))
          hφ.continuous hφ_cs hφ_sub
      have hint_uθ : IntegrableOn (fun x => u x * (A * θ x)) (Metric.ball x₀ r) volume :=
        integrableOn_mul_of_locallyIntegrableOn_compactSupport (B := Bopen)
          (hu_loc.mono_set (Metric.ball_subset_closedBall.trans
            ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub)))
          (continuous_const.mul hθ_cd.continuous) hθ_cs.mul_left
          ((tsupport_mul_subset_right (f := fun _ => A) (g := θ)).trans hθ_sub)
      have hφ_B : ∫ x in Metric.ball x₀ r, φ x = A := by
        rw [show A = ∫ x in Set.univ, φ x by simp [A]]
        refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
          (Set.subset_univ _) ?_).symm
        exact Filter.Eventually.of_forall fun x hx =>
          image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hφ_sub hm))
      have hint_cφ : IntegrableOn (fun x => c * φ x) (Metric.ball x₀ r) volume :=
        (hφ.continuous.integrable_of_hasCompactSupport hφ_cs).integrableOn.const_mul c
      have hrew1 : (fun x => (u x - c) * φ x) = fun x => u x * φ x - c * φ x := by ext x; ring
      have hrew2 : (fun x => u x * ψ x) = fun x => u x * φ x - u x * (A * θ x) := by ext x; simp [ψ]; ring
      rw [hrew2, integral_sub hint_uφ hint_uθ] at h0
      have hAθ : ∫ x in Metric.ball x₀ r, u x * (A * θ x) = A * c := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x _ => by ring
      rw [hAθ] at h0
      change ∫ x in Metric.ball x₀ r, (u x - c) * φ x = 0
      rw [hrew1, integral_sub hint_uφ hint_cφ, integral_const_mul, hφ_B]
      linarith
    refine ⟨c, ?_⟩
    filter_upwards [hdiff_zero] with x hx
    exact sub_eq_zero.1 hx

/-- **Zero weak gradient on a connected open set implies a.e. constant:**
if `D ⊆ ℝ^d` is preconnected and open, `u` is locally integrable on `D`, and `IsWeakGrad D u 0`,
then `∃ c : ℝ, u =ᵐ[volume.restrict D] fun _ => c` (proved via mollification + Fubini duality +
du Bois–Reymond `ae_eq_zero_of_integral_contDiff_eq_zero` + connectedness). -/
theorem ae_const_of_isWeakGrad_zero {d : ℕ} {D : Opens (Euc d)}
    (hconn : IsPreconnected (D : Set (Euc d)))
    {u : Euc d → ℝ} (hu_loc : LocallyIntegrableOn u (D : Set (Euc d)) volume)
    (hwg : IsWeakGrad D u 0) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (D : Set (Euc d))] fun _ => c := by
  have hlocal : ∀ (x₀ : Euc d) (r : ℝ), 0 < r →
      Metric.closedBall x₀ (3 * r) ⊆ (D : Set (Euc d)) →
      ∃ c : ℝ, u =ᵐ[volume.restrict (Metric.ball x₀ r)] fun _ => c :=
    fun x₀ r hr hsub => ae_const_on_ball_of_isWeakGrad_zero hu_loc hwg x₀ hr hsub
  -- Step 2: patch local constants across the preconnected open set D
  by_cases hne : (D : Set (Euc d)).Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 D.isOpen x₁ hx₁
    obtain ⟨c₀, hc₀⟩ := hlocal x₁ (ε₁ / 4) (by positivity)
      ((Metric.closedBall_subset_ball (by linarith)).trans hball₁)
    let U₁ : Set (Euc d) := {x | x ∈ (D : Set (Euc d)) ∧
      ∃ r > 0, Metric.closedBall x r ⊆ (D : Set (Euc d)) ∧
        u =ᵐ[volume.restrict (Metric.ball x r)] fun _ => c₀}
    let U₂ : Set (Euc d) := {x | x ∈ (D : Set (Euc d)) ∧
      ∃ c ≠ c₀, ∃ r > 0, Metric.closedBall x r ⊆ (D : Set (Euc d)) ∧
        u =ᵐ[volume.restrict (Metric.ball x r)] fun _ => c}
    have hU₁_open : IsOpen U₁ := by
      rw [Metric.isOpen_iff]
      rintro x ⟨_, r, hr, hcl, hae⟩
      refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
      have hsub_ball : Metric.ball y (r / 2) ⊆ Metric.ball x r := fun z hz => by
        rw [Metric.mem_ball] at hy hz ⊢
        linarith [dist_triangle z y x]
      have hsub_cl : Metric.closedBall y (r / 2) ⊆ Metric.closedBall x r := fun z hz => by
        rw [Metric.mem_closedBall] at hz ⊢
        rw [Metric.mem_ball] at hy
        linarith [dist_triangle z y x]
      exact ⟨hcl (Metric.ball_subset_closedBall (hsub_ball (Metric.mem_ball_self (half_pos hr)))),
        r / 2, half_pos hr, hsub_cl.trans hcl, ae_restrict_of_ae_restrict_of_subset hsub_ball hae⟩
    have hU₂_open : IsOpen U₂ := by
      rw [Metric.isOpen_iff]
      rintro x ⟨_, c, hne_c, r, hr, hcl, hae⟩
      refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
      have hsub_ball : Metric.ball y (r / 2) ⊆ Metric.ball x r := fun z hz => by
        rw [Metric.mem_ball] at hy hz ⊢
        linarith [dist_triangle z y x]
      have hsub_cl : Metric.closedBall y (r / 2) ⊆ Metric.closedBall x r := fun z hz => by
        rw [Metric.mem_closedBall] at hz ⊢
        rw [Metric.mem_ball] at hy
        linarith [dist_triangle z y x]
      exact ⟨hcl (Metric.ball_subset_closedBall (hsub_ball (Metric.mem_ball_self (half_pos hr)))),
        c, hne_c, r / 2, half_pos hr, hsub_cl.trans hcl, ae_restrict_of_ae_restrict_of_subset hsub_ball hae⟩
    have hcover_D : (D : Set (Euc d)) ⊆ U₁ ∪ U₂ := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 D.isOpen x hx
      obtain ⟨c, hc⟩ := hlocal x (ε / 4) (by positivity)
        ((Metric.closedBall_subset_ball (by linarith)).trans hball)
      have hcl : Metric.closedBall x (ε / 4) ⊆ (D : Set (Euc d)) :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      by_cases hceq : c = c₀
      · exact Or.inl ⟨hx, ε / 4, by positivity, hcl, hceq ▸ hc⟩
      · exact Or.inr ⟨hx, c, hceq, ε / 4, by positivity, hcl, hc⟩
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨_, r₁, hr₁, _, hae₁⟩ ⟨_, c, hne_c, r₂, hr₂, _, hae₂⟩
      set r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have h1 : u =ᵐ[volume.restrict (Metric.ball x r)] fun _ => c₀ :=
        ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_left _ _)) hae₁
      have h2 : u =ᵐ[volume.restrict (Metric.ball x r)] fun _ => c :=
        ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (min_le_right _ _)) hae₂
      have h3 : ∀ᵐ y ∂volume.restrict (Metric.ball x r), c₀ = c := by
        filter_upwards [h1, h2] with y hy1 hy2
        exact hy1.symm.trans hy2
      have hpos : volume.restrict (Metric.ball x r) Set.univ ≠ 0 := by
        rw [Measure.restrict_apply_univ]
        exact (Metric.measure_ball_pos volume x hr).ne'
      have hne_ae : (ae (volume.restrict (Metric.ball x r))).NeBot :=
        MeasureTheory.ae_neBot.2 (fun h => hpos (by simp [h]))
      obtain ⟨_, heq⟩ := h3.exists
      exact hne_c heq.symm
    have hDU₁ : (D : Set (Euc d)) ⊆ U₁ := by
      have hnotU₂ : ((D : Set (Euc d)) ∩ U₂).Nonempty → False := by
        intro h2
        have h1 : ((D : Set (Euc d)) ∩ U₁).Nonempty :=
          ⟨x₁, hx₁, hx₁, ε₁ / 4, by positivity,
            (Metric.closedBall_subset_ball (by linarith)).trans hball₁, hc₀⟩
        obtain ⟨y, _, hy1, hy2⟩ := hconn U₁ U₂ hU₁_open hU₂_open hcover_D h1 h2
        exact Set.disjoint_left.1 hdisj hy1 hy2
      intro x hx
      rcases hcover_D hx with h1 | h2
      · exact h1
      · exact (hnotU₂ ⟨x, hx, h2⟩).elim
    -- Cover D by countably many balls where u =ᵐ c₀
    let W : Set (Euc d × ℝ) := {p | 0 < p.2 ∧ Metric.closedBall p.1 p.2 ⊆ (D : Set (Euc d)) ∧
      u =ᵐ[volume.restrict (Metric.ball p.1 p.2)] fun _ => c₀}
    have hD_eq : (D : Set (Euc d)) = ⋃ p : W, Metric.ball p.1.1 p.1.2 := by
      ext x
      constructor
      · intro hx
        obtain ⟨_, r, hr, hcl, hae⟩ := hDU₁ hx
        exact Set.mem_iUnion.2 ⟨⟨(x, r), ⟨hr, hcl, hae⟩⟩, Metric.mem_ball_self hr⟩
      · intro hx
        obtain ⟨⟨⟨c, r⟩, ⟨_, hcl, _⟩⟩, hxb⟩ := Set.mem_iUnion.1 hx
        exact hcl (Metric.ball_subset_closedBall hxb)
    obtain ⟨S, hSc, hSeq⟩ := isOpen_iUnion_countable (fun p : W => Metric.ball p.1.1 p.1.2)
      (fun _ => Metric.isOpen_ball)
    refine ⟨c₀, ?_⟩
    change ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), u x = c₀
    rw [ae_restrict_iff' D.isOpen.measurableSet]
    have hall : ∀ᵐ x ∂volume, ∀ p ∈ S, x ∈ Metric.ball p.1.1 p.1.2 → u x = c₀ := by
      rw [ae_ball_iff hSc]
      intro p _
      have h := p.2.2.2
      change ∀ᵐ x ∂volume.restrict (Metric.ball p.1.1 p.1.2), u x = c₀ at h
      rwa [ae_restrict_iff' measurableSet_ball] at h
    filter_upwards [hall] with x hx hxD
    rw [hD_eq, ← hSeq, Set.mem_iUnion₂] at hxD
    obtain ⟨p, hp, hxp⟩ := hxD
    exact hx p hp hxp
  · refine ⟨0, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty,
      Filter.EventuallyEq, MeasureTheory.ae_zero]
    exact Filter.eventually_bot

/-- **Step 3 (`λ = 0` PROVED):** On any half-space perturbation `D` of `ℝ^{k+1}_+`, every weak
Neumann eigenfunction with eigenvalue `λ = 0` vanishes identically (proved via `ae_const_of_isWeakGrad_zero`
+ `const_eq_zero_of_memLp_halfSpace_perturbation`). -/
theorem weak_neumann_eigenfunction_zero_eq_zero {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R)
    (ρ κ : Euc (k + 1) → ℝ) {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    {u : H1Space D}
    (hu : IsWeakNeumannEigenfunction D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd 0 u) :
    u = 0 := by
  have ha0 : weightedAForm D κ hκ_min hκ_meas hκ_bd u u = 0 := by
    simpa using hu u
  have hg_norm0 : ‖H1Space.gradCLM D u‖ = 0 := by
    have h : κ_min * ‖H1Space.gradCLM D u‖ ^ 2 ≤ 0 := by
      rw [← ha0]; exact weightedAForm_lower D κ hκ_min hκ_meas hκ_bd u
    by_contra hne
    have hpos : 0 < ‖H1Space.gradCLM D u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < κ_min * ‖H1Space.gradCLM D u‖ ^ 2 := by positivity
    linarith
  have hg_zero : H1Space.gradCLM D u = 0 := norm_eq_zero.1 hg_norm0
  have hwg0 : IsWeakGrad D (H1Space.valCLM D u) 0 := by
    intro φ hφ hcs hsub i
    have h1 := u.2 φ hφ hcs hsub i
    have hR0 : ∫ x in (D : Set (Euc (k + 1))), ((H1Space.gradCLM D u) x) i * φ x = 0 := by
      have hcongr : (fun x => ((H1Space.gradCLM D u) x) i * φ x) =ᵐ[
          volume.restrict (D : Set (Euc (k + 1)))] 0 := by
        rw [hg_zero]
        filter_upwards [Lp.coeFn_zero (Euc (k + 1)) 2 (volume.restrict (D : Set (Euc (k + 1))))] with x hx
        change ((0 : Lp (Euc (k + 1)) 2 (volume.restrict (D : Set (Euc (k + 1))))) x) i * φ x = 0
        rw [hx, Pi.zero_apply, PiLp.zero_apply, zero_mul]
      rw [integral_congr_ae hcongr]; simp
    have hR0' : ∫ x in (D : Set (Euc (k + 1))), ((0 : Euc (k + 1) → Euc (k + 1)) x) i * φ x = 0 := by simp
    change ∫ x in (D : Set (Euc (k + 1))), H1Space.valCLM D u x *
        fderiv ℝ φ x (EuclideanSpace.single i 1) = - ∫ x in (D : Set (Euc (k + 1))), ((0 : Euc (k + 1) → Euc (k + 1)) x) i * φ x
    have h1' : ∫ x in (D : Set (Euc (k + 1))), H1Space.valCLM D u x *
        fderiv ℝ φ x (EuclideanSpace.single i 1) =
        - ∫ x in (D : Set (Euc (k + 1))), ((H1Space.gradCLM D u) x) i * φ x := h1
    rw [h1', hR0, hR0']
  have hu_loc : LocallyIntegrableOn (H1Space.valCLM D u) (D : Set (Euc (k + 1))) volume :=
    memLp_two_locallyIntegrableOn (Lp.memLp (H1Space.valCLM D u))
  obtain ⟨c, hc⟩ := ae_const_of_isWeakGrad_zero hD.hconn hu_loc hwg0
  have hcmem : MemLp (fun _ : Euc (k + 1) => c) 2 (volume.restrict (D : Set (Euc (k + 1)))) :=
    (Lp.memLp (H1Space.valCLM D u)).ae_eq hc
  have hc0 : c = 0 := const_eq_zero_of_memLp_halfSpace_perturbation hD hcmem
  have hv_zero : H1Space.valCLM D u = 0 := by
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (Euc (k + 1))))] with x hx hz
    rw [hx, hc0, hz]; rfl
  have hn := H1Space.norm_sq_eq D u
  rw [hv_zero, hg_zero] at hn
  simp at hn
  exact hn

/-- Exterior open region `{x ∈ ℝ^d | R < ‖x‖}`. -/
def exteriorBall (d : ℕ) (R : ℝ) : Opens (Euc d) where
  carrier := {x : Euc d | R < ‖x‖}
  is_open' := isOpen_lt continuous_const continuous_norm

/-- Reflection linear isometry equivalence across the hyperplane `x_{k} = 0`. -/
def reflectLastCLE {k : ℕ} : Euc (k + 1) ≃ₗᵢ[ℝ] Euc (k + 1) where
  toFun x := WithLp.toLp 2 (fun i : Fin (k + 1) => if i = Fin.last k then -(x i) else x i)
  invFun x := WithLp.toLp 2 (fun i : Fin (k + 1) => if i = Fin.last k then -(x i) else x i)
  map_add' x y := by
    ext i; by_cases hi : i = Fin.last k <;> simp [hi]; ring
  map_smul' c x := by
    ext i; by_cases hi : i = Fin.last k <;> simp [hi]
  left_inv x := by
    ext i; by_cases hi : i = Fin.last k <;> simp [hi]
  right_inv x := by
    ext i; by_cases hi : i = Fin.last k <;> simp [hi]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = Fin.last k <;> simp [hi]

/-- Even-reflection coordinate fold `x ↦ (x', |x_d|)`. -/
noncomputable def reflectPos {k : ℕ} (x : Euc (k + 1)) : Euc (k + 1) :=
  if 0 ≤ x (Fin.last k) then x else reflectLastCLE x

lemma reflectPos_reflectLast {k : ℕ} (x : Euc (k + 1)) :
    reflectPos (reflectLastCLE x) = reflectPos x := by
  unfold reflectPos
  have hlast : (reflectLastCLE x) (Fin.last k) = -(x (Fin.last k)) := by
    simp [reflectLastCLE]
  rw [hlast]
  by_cases h0 : x (Fin.last k) = 0
  · have hfix : reflectLastCLE x = x := by
      ext i; by_cases hi : i = Fin.last k <;> simp [reflectLastCLE, hi, h0]
    simp [h0, hfix]
  · by_cases hpos : 0 ≤ x (Fin.last k)
    · have hneg : ¬ 0 ≤ -(x (Fin.last k)) := by
        have : 0 < x (Fin.last k) := lt_of_le_of_ne hpos (Ne.symm h0)
        linarith
      simp only [hpos, hneg, ↓reduceIte]
      exact reflectLastCLE.left_inv x
    · have hneg : 0 ≤ -(x (Fin.last k)) := by linarith
      simp [hpos, hneg]

/-- **Printed theorem (Rellich's theorem — Wilcox 1975 Thm 3.5; Colton–Kress 2019 Thm 2.14):**
An `L²` weak solution of the constant-coefficient Helmholtz equation `Δ u + lam u = 0` with
`lam > 0` on the exterior domain `{x ∈ ℝ^d | R < ‖x‖}` vanishes a.e. on `{R < ‖x‖}`. -/
def RellichExteriorTheorem (d : ℕ) : Prop :=
  ∀ (R lam : ℝ) (u : Euc d → ℝ), 0 < R → 0 < lam →
    MemLp u 2 (volume.restrict (exteriorBall d R : Set (Euc d))) →
    IsWeakHelmholtzOn (exteriorBall d R) lam u →
    u =ᵐ[volume.restrict (exteriorBall d R : Set (Euc d))] 0

/-- **Printed theorem (Smooth elliptic unique continuation — Colton–Kress 2019; Aronszajn 1957):**
A weak Neumann eigenfunction on a connected open domain `D` with smooth uniformly elliptic
coefficients `(ρ, κ)` on `D` that vanishes a.e. on a nonempty open subset `V ⊆ D` vanishes a.e. on `D`. -/
def SmoothEllipticUCP (d : ℕ) : Prop :=
  ∀ (D V : Opens (Euc d)) (ρ κ : Euc d → ℝ) (ρ_min ρ_max κ_min κ_max lam : ℝ)
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (_hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D : Set (Euc d)))
    (_hκ_cd : ContDiffOn ℝ (⊤ : ℕ∞) κ (D : Set (Euc d)))
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (u : H1Space D),
    IsPreconnected (D : Set (Euc d)) → V ≤ D → (V : Set (Euc d)).Nonempty →
    IsWeakNeumannEigenfunction D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd lam u →
    (H1Space.valCLM D u : Euc d → ℝ) =ᵐ[volume.restrict (V : Set (Euc d))] 0 →
    (H1Space.valCLM D u : Euc d → ℝ) =ᵐ[volume.restrict (D : Set (Euc d))] 0

/-- **Printed theorem (Wilcox 1975 / Yafaev 2010 limiting absorption principle):**
For a compactly supported perturbation of the flat half-space, singular continuous spectrum is
absent (`σ_sc = ∅`), so `μ_other([0, ∞)) = 0` whenever no `λ ≥ 0` admits a nonzero weak Neumann
eigenfunction in `H¹(D)`. -/
def WilcoxYafaevNoSingCont {k : ℕ} (D : Opens (Euc (k + 1)))
    (ρ κ : Euc (k + 1) → ℝ) {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (μ_other : Measure ℝ) : Prop :=
  (∀ lam : ℝ, 0 ≤ lam → ∀ u : H1Space D,
    IsWeakNeumannEigenfunction D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd lam u → u = 0) →
  μ_other (Ici (0 : ℝ)) = 0

/-! ### Step 3 Part 3 (`λ > 0`): Even Reflection Across `x_d = 0`, Rellich, and `μ_other = 0` -/

/-- The hyperplane `{x : Euc (k + 1) | x (Fin.last k) = 0}` has Lebesgue measure zero. -/
lemma volume_hyperplane_last_eq_zero (k : ℕ) :
    volume {x : Euc (k + 1) | x (Fin.last k) = 0} = 0 := by
  let S : Submodule ℝ (Euc (k + 1)) := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (Fin.last k) (1 : ℝ) ∈ S := by rw [htop]; trivial
    have h0 : (EuclideanSpace.single (Fin.last k) (1 : ℝ)) (Fin.last k) = 0 := hmem
    simp [EuclideanSpace.single] at h0
  have hvol := Measure.addHaar_submodule (volume : Measure (Euc (k + 1))) S hS_ne
  exact hvol

/-- Helper: `reflectLastCLE` preserves the exterior ball `{R < ‖x‖}` and swaps `{x_d > 0}` with `{x_d < 0}`. -/
lemma reflectLastCLE_mem_exteriorBall {k : ℕ} {R : ℝ} (x : Euc (k + 1)) :
    reflectLastCLE x ∈ (exteriorBall (k + 1) R : Set (Euc (k + 1))) ↔
    x ∈ (exteriorBall (k + 1) R : Set (Euc (k + 1))) := by
  show R < ‖reflectLastCLE x‖ ↔ R < ‖x‖
  rw [reflectLastCLE.norm_map]

lemma reflectLastCLE_invol {k : ℕ} (x : Euc (k + 1)) :
    reflectLastCLE (reflectLastCLE x) = x := reflectLastCLE.left_inv x

lemma reflectLastCLE_single {k : ℕ} (i : Fin (k + 1)) :
    reflectLastCLE (EuclideanSpace.single i (1 : ℝ)) =
      if i = Fin.last k then -(EuclideanSpace.single i (1 : ℝ))
      else EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hi : i = Fin.last k
  · subst hi
    by_cases hj : j = Fin.last k
    · subst hj; simp [reflectLastCLE, EuclideanSpace.single]
    · simp [reflectLastCLE, EuclideanSpace.single, hj]
  · by_cases hj : j = Fin.last k
    · subst hj; simp [reflectLastCLE, EuclideanSpace.single, hi, Ne.symm hi]
    · simp [reflectLastCLE, EuclideanSpace.single, hi, hj]

/-- **Step 3 (`λ > 0` even reflection `L²` membership):**
For any `IsHalfSpacePerturbation k D R` and `u ∈ H¹(D)`, the even reflection
`u_refl x := valCLM D u (reflectPos x)` lies in `L²({R < ‖x‖})`. -/
theorem even_reflection_memLp_exterior {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R) (u : H1Space D) :
    MemLp (fun x => H1Space.valCLM D u (reflectPos x)) 2
      (volume.restrict (exteriorBall (k + 1) R : Set (Euc (k + 1)))) := by
  let E : Set (Euc (k + 1)) := (exteriorBall (k + 1) R : Set (Euc (k + 1)))
  let E_pos : Set (Euc (k + 1)) := E ∩ {x | 0 < x (Fin.last k)}
  let E_neg : Set (Euc (k + 1)) := E ∩ {x | x (Fin.last k) < 0}
  have hEpos_subD : E_pos ⊆ (D : Set (Euc (k + 1))) := fun x hx => (hD.hext x hx.1).2 hx.2
  have hEpos_meas : MeasurableSet E_pos :=
    (exteriorBall (k + 1) R).isOpen.measurableSet.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last k)).continuous).measurableSet
  have hEneg_meas : MeasurableSet E_neg :=
    (exteriorBall (k + 1) R).isOpen.measurableSet.inter
      (isOpen_lt (EuclideanSpace.proj (Fin.last k)).continuous continuous_const).measurableSet
  have hpos_mem : MemLp (fun x => H1Space.valCLM D u (reflectPos x)) 2 (volume.restrict E_pos) := by
    have h1 : MemLp (fun x => H1Space.valCLM D u x) 2 (volume.restrict E_pos) :=
      (Lp.memLp (H1Space.valCLM D u)).mono_measure (Measure.restrict_mono hEpos_subD le_rfl)
    refine h1.ae_eq ?_
    change ∀ᵐ x ∂volume.restrict E_pos, H1Space.valCLM D u x = H1Space.valCLM D u (reflectPos x)
    rw [ae_restrict_iff' hEpos_meas]
    exact Filter.Eventually.of_forall fun x hx => by
      have hx2 : 0 < x (Fin.last k) := hx.2
      simp [reflectPos, hx2.le]
  have hneg_mem : MemLp (fun x => H1Space.valCLM D u (reflectPos x)) 2 (volume.restrict E_neg) := by
    have hmp : MeasurePreserving (reflectLastCLE (k := k)) volume volume :=
      LinearIsometryEquiv.measurePreserving _
    have hpre : reflectLastCLE ⁻¹' E_pos = E_neg := by
      ext x
      simp only [Set.mem_preimage, E_pos, E_neg, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hlast : (reflectLastCLE x) (Fin.last k) = -(x (Fin.last k)) := by simp [reflectLastCLE]
      have hmemE : reflectLastCLE x ∈ E ↔ x ∈ E := reflectLastCLE_mem_exteriorBall x
      rw [hlast, hmemE]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
    have hmp_res : MeasurePreserving (reflectLastCLE (k := k))
        (volume.restrict E_neg) (volume.restrict E_pos) := by
      rw [← hpre]
      exact hmp.restrict_preimage hEpos_meas
    have h1 : MemLp (fun x => H1Space.valCLM D u x) 2 (volume.restrict E_pos) :=
      (Lp.memLp (H1Space.valCLM D u)).mono_measure (Measure.restrict_mono hEpos_subD le_rfl)
    have hcomp : MemLp (fun x => H1Space.valCLM D u (reflectLastCLE x)) 2 (volume.restrict E_neg) :=
      h1.comp_measurePreserving hmp_res
    refine hcomp.ae_eq ?_
    change ∀ᵐ x ∂volume.restrict E_neg,
      H1Space.valCLM D u (reflectLastCLE x) = H1Space.valCLM D u (reflectPos x)
    rw [ae_restrict_iff' hEneg_meas]
    exact Filter.Eventually.of_forall fun x hx => by
      have hnot : ¬ 0 ≤ x (Fin.last k) := not_le.2 hx.2
      simp [reflectPos, hnot]
  have hvol_diff : volume (E \ (E_pos ∪ E_neg)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (volume_hyperplane_last_eq_zero k)
    rcases lt_trichotomy (x (Fin.last k)) 0 with hlt | heq | hgt
    · exact (hx.2 (Or.inr ⟨hx.1, hlt⟩)).elim
    · exact heq
    · exact (hx.2 (Or.inl ⟨hx.1, hgt⟩)).elim
  have hdisj : Disjoint E_pos E_neg := Set.disjoint_left.2 fun x h1 h2 => by
    have h1' : 0 < x (Fin.last k) := h1.2
    have h2' : x (Fin.last k) < 0 := h2.2
    linarith
  have hres_eq : volume.restrict E = volume.restrict E_pos + volume.restrict E_neg := by
    rw [← Measure.restrict_union hdisj hEneg_meas]
    refine Measure.restrict_congr_set ?_
    rw [ae_eq_set]
    refine ⟨hvol_diff, measure_mono_null (fun x hx => ?_) (by simp : volume (∅ : Set (Euc (k + 1))) = 0)⟩
    rcases hx.1 with h1 | h2
    · exact (hx.2 h1.1).elim
    · exact (hx.2 h2.1).elim
  rw [show (exteriorBall (k + 1) R : Set (Euc (k + 1))) = E from rfl, hres_eq]
  exact hpos_mem.add_measure hneg_mem

set_option maxHeartbeats 800000 in
/-- **Step 3 (`λ > 0` even reflection solves weak Helmholtz on `{R < ‖x‖}` — PROVED IN LEAN!):**
For a half-space perturbation `D` of `ℝ^{k+1}_+` outside `B_R`, if `u ∈ H¹(D)` is a weak Neumann
eigenfunction with constant exterior coefficients `ρ = ρ₀, κ = κ₀ > 0` on `D ∩ {R < ‖x‖}`, then
the even reflection `u_refl x := valCLM D u (reflectPos x)` satisfies
`IsWeakHelmholtzOn (exteriorBall (k + 1) R) (lam * ρ₀ / κ₀) u_refl`. -/
theorem even_reflection_isWeakHelmholtzOn_exterior {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max ρ₀ κ₀ lam : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min) (hκ₀ : 0 < κ₀)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = κ₀)
    {u : H1Space D}
    (hu : IsWeakNeumannEigenfunction D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd lam u) :
    IsWeakHelmholtzOn (exteriorBall (k + 1) R) (lam * ρ₀ / κ₀)
      (fun x => H1Space.valCLM D u (reflectPos x)) := by
  let u_refl : Euc (k + 1) → ℝ := fun x => H1Space.valCLM D u (reflectPos x)
  have hu_mem : MemLp u_refl 2 (volume.restrict (exteriorBall (k + 1) R : Set (Euc (k + 1)))) :=
    even_reflection_memLp_exterior hD u
  have hu_loc : LocallyIntegrableOn u_refl (exteriorBall (k + 1) R : Set (Euc (k + 1))) volume :=
    memLp_two_locallyIntegrableOn hu_mem
  refine ⟨hu_loc, fun φ hφ hcs hsubE => ?_⟩
  let E : Set (Euc (k + 1)) := (exteriorBall (k + 1) R : Set (Euc (k + 1)))
  let E_pos : Set (Euc (k + 1)) := E ∩ {x | 0 < x (Fin.last k)}
  let E_neg : Set (Euc (k + 1)) := E ∩ {x | x (Fin.last k) < 0}
  have hEpos_subD : E_pos ⊆ (D : Set (Euc (k + 1))) := fun x hx => (hD.hext x hx.1).2 hx.2
  have hEpos_meas : MeasurableSet E_pos :=
    (exteriorBall (k + 1) R).isOpen.measurableSet.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last k)).continuous).measurableSet
  have hEneg_meas : MeasurableSet E_neg :=
    (exteriorBall (k + 1) R).isOpen.measurableSet.inter
      (isOpen_lt (EuclideanSpace.proj (Fin.last k)).continuous continuous_const).measurableSet
  -- Define Laplacian operator for smooth functions
  let lap : (Euc (k + 1) → ℝ) → Euc (k + 1) → ℝ := fun f x =>
    ∑ i : Fin (k + 1),
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
  -- Helper: Laplacian commutes with reflection across x_last = 0
  have hlap_refl : ∀ (f : Euc (k + 1) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ x,
      lap (fun y => f (reflectLastCLE y)) x = lap f (reflectLastCLE x) := by
    intro f hf x
    dsimp only [lap]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfirst : ∀ y, fderiv ℝ (fun z => f (reflectLastCLE z)) y (EuclideanSpace.single i 1) =
        fderiv ℝ f (reflectLastCLE y) (reflectLastCLE (EuclideanSpace.single i 1)) := by
      intro y
      have hc := ((hf.differentiable (by simp) (reflectLastCLE y)).hasFDerivAt).comp y
        reflectLastCLE.toContinuousLinearMap.hasFDerivAt
      change fderiv ℝ (f ∘ reflectLastCLE) y (EuclideanSpace.single i 1) = _
      rw [hc.fderiv]
      rfl
    have hfun : (fun y => fderiv ℝ (fun z => f (reflectLastCLE z)) y (EuclideanSpace.single i 1)) =
        fun y => fderiv ℝ f (reflectLastCLE y) (reflectLastCLE (EuclideanSpace.single i 1)) :=
      funext hfirst
    rw [hfun]
    let g1 : Euc (k + 1) → ℝ := fun z => fderiv ℝ f z (reflectLastCLE (EuclideanSpace.single i 1))
    have hg1_cd : ContDiff ℝ (⊤ : ℕ∞) g1 :=
      (ContinuousLinearMap.apply ℝ ℝ (reflectLastCLE (EuclideanSpace.single i 1))).contDiff.comp
        (hf.fderiv_right (by simp))
    have hc2 := ((hg1_cd.differentiable (by simp) (reflectLastCLE x)).hasFDerivAt).comp x
      reflectLastCLE.toContinuousLinearMap.hasFDerivAt
    change fderiv ℝ (g1 ∘ reflectLastCLE) x (EuclideanSpace.single i 1) = _
    rw [hc2.fderiv]
    change fderiv ℝ g1 (reflectLastCLE x) (reflectLastCLE (EuclideanSpace.single i 1)) = _
    rw [reflectLastCLE_single i]
    by_cases hi : i = Fin.last k
    · simp only [hi, ↓reduceIte]
      have hg1_neg : g1 = fun z => -(fderiv ℝ f z (EuclideanSpace.single (Fin.last k) 1)) := by
        ext z; dsimp only [g1]; rw [hi, reflectLastCLE_single (Fin.last k), ite_eq_left rfl, map_neg]
      rw [hg1_neg]
      have hfd_neg : fderiv ℝ (fun z => -(fderiv ℝ f z (EuclideanSpace.single (Fin.last k) 1)))
          (reflectLastCLE x) =
          -(fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single (Fin.last k) 1))
            (reflectLastCLE x)) := by
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ f z (EuclideanSpace.single (Fin.last k) 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (Fin.last k) 1)).contDiff.comp
            (hf.fderiv_right (by simp))
        have hn : HasFDerivAt (fun z => -(fderiv ℝ f z (EuclideanSpace.single (Fin.last k) 1)))
            (-(fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single (Fin.last k) 1))
              (reflectLastCLE x))) (reflectLastCLE x) :=
          (hcd.differentiable (by simp) (reflectLastCLE x)).hasFDerivAt.neg
        exact hn.fderiv
      rw [hfd_neg]
      change -((fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single (Fin.last k) 1))
          (reflectLastCLE x)) (-(EuclideanSpace.single (Fin.last k) 1))) = _
      rw [map_neg, neg_neg]
    · simp only [hi, ↓reduceIte]
      have hg1_pos : g1 = fun z => fderiv ℝ f z (EuclideanSpace.single i 1) := by
        ext z; dsimp only [g1]; rw [reflectLastCLE_single i, ite_eq_right hi]
      rw [hg1_pos]
  -- Split φ = φ_even + φ_odd
  let φ_r : Euc (k + 1) → ℝ := fun x => φ (reflectLastCLE x)
  have hφr_cd : ContDiff ℝ (⊤ : ℕ∞) φ_r := hφ.comp reflectLastCLE.toContinuousLinearMap.contDiff
  have hφr_cs : HasCompactSupport φ_r := hcs.comp_homeomorph reflectLastCLE.toHomeomorph
  have hφr_subE : tsupport φ_r ⊆ E := by
    intro x hx
    have hpre : tsupport φ_r = reflectLastCLE ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ reflectLastCLE.toHomeomorph
    rw [hpre] at hx
    exact (reflectLastCLE_mem_exteriorBall x).1 (hsubE hx)
  let φ_e : Euc (k + 1) → ℝ := fun x => (φ x + φ_r x) / 2
  let φ_o : Euc (k + 1) → ℝ := fun x => (φ x - φ_r x) / 2
  have hφe_cd : ContDiff ℝ (⊤ : ℕ∞) φ_e := (hφ.add hφr_cd).div_const 2
  have hφo_cd : ContDiff ℝ (⊤ : ℕ∞) φ_o := (hφ.sub hφr_cd).div_const 2
  have hφe_cs : HasCompactSupport φ_e :=
    (hcs.add hφr_cs).comp_left (g := fun t : ℝ => t / 2) (by norm_num)
  have hφo_cs : HasCompactSupport φ_o :=
    (hcs.sub hφr_cs).comp_left (g := fun t : ℝ => t / 2) (by norm_num)
  have hφe_subE : tsupport φ_e ⊆ E := by
    have h1 : tsupport φ_e ⊆ tsupport (fun x => φ x + φ_r x) := by
      refine closure_minimal (fun x hx => subset_tsupport _ (fun h0 => hx (by simp [φ_e, h0]))) isClosed_closure
    exact h1.trans ((tsupport_add φ φ_r).trans (Set.union_subset hsubE hφr_subE))
  have hφo_subE : tsupport φ_o ⊆ E := by
    have h1 : tsupport φ_o ⊆ tsupport (fun x => φ x - φ_r x) := by
      refine closure_minimal (fun x hx => subset_tsupport _ (fun h0 => hx (by simp [φ_o, h0]))) isClosed_closure
    exact h1.trans ((tsupport_sub φ φ_r).trans (Set.union_subset hsubE hφr_subE))
  -- Odd part integral vanishes by reflection symmetry
  have hodd_zero : ∫ x in E, u_refl x * (lap φ_o x + lam * ρ₀ / κ₀ * φ_o x) = 0 := by
    let eR : Euc (k + 1) ≃ᵐ Euc (k + 1) := reflectLastCLE.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving eR (volume.restrict E) (volume.restrict E) := by
      have hpre : reflectLastCLE ⁻¹' E = E := by
        ext x; exact reflectLastCLE_mem_exteriorBall x
      change MeasurePreserving (reflectLastCLE (k := k)) (volume.restrict E) (volume.restrict E)
      conv_lhs => rw [← hpre]
      exact (LinearIsometryEquiv.measurePreserving reflectLastCLE).restrict_preimage
        (exteriorBall (k + 1) R).isOpen.measurableSet
    have hsym : ∀ x, u_refl (eR x) *
        (lap φ_o (eR x) + lam * ρ₀ / κ₀ * φ_o (eR x)) =
        -(u_refl x * (lap φ_o x + lam * ρ₀ / κ₀ * φ_o x)) := by
      intro x
      change u_refl (reflectLastCLE x) *
        (lap φ_o (reflectLastCLE x) + lam * ρ₀ / κ₀ * φ_o (reflectLastCLE x)) = _
      have hu_ev : u_refl (reflectLastCLE x) = u_refl x := by
        dsimp only [u_refl]; rw [reflectPos_reflectLast]
      have hφo_odd : φ_o (reflectLastCLE x) = -(φ_o x) := by
        dsimp only [φ_o, φ_r]; rw [reflectLastCLE_invol]; ring
      have hlap_odd : lap φ_o (reflectLastCLE x) = -(lap φ_o x) := by
        rw [← hlap_refl φ_o hφo_cd x]
        have hfun : (fun y => φ_o (reflectLastCLE y)) = fun y => -(φ_o y) := by
          ext y; dsimp only [φ_o, φ_r]; rw [reflectLastCLE_invol]; ring
        rw [hfun]
        dsimp only [lap]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∀ y, fderiv ℝ (fun z => -(φ_o z)) y (EuclideanSpace.single i 1) =
            -(fderiv ℝ φ_o y (EuclideanSpace.single i 1)) := fun y => by
          have hn : HasFDerivAt (fun z => -(φ_o z)) (-(fderiv ℝ φ_o y)) y :=
            (hφo_cd.differentiable (by simp) y).hasFDerivAt.neg
          rw [hn.fderiv]; rfl
        simp_rw [h1]
        have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ_o y (EuclideanSpace.single i 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
            (hφo_cd.fderiv_right (by simp))
        have hn2 : HasFDerivAt (fun y => -(fderiv ℝ φ_o y (EuclideanSpace.single i 1)))
            (-(fderiv ℝ (fun y => fderiv ℝ φ_o y (EuclideanSpace.single i 1)) x)) x :=
          (hcd1.differentiable (by simp) x).hasFDerivAt.neg
        rw [hn2.fderiv]; rfl
      rw [hu_ev, hφo_odd, hlap_odd]; ring
    have heq := hmp.integral_comp' (g := fun x => u_refl x * (lap φ_o x + lam * ρ₀ / κ₀ * φ_o x))
    simp_rw [hsym, integral_neg] at heq
    linarith
  -- Even part: reduce integral over E to 2 * integral over E_pos, then integrate by parts on D
  have heven_zero : ∫ x in E, u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) = 0 := by
    have hEpos_eq : ∫ x in E_pos, H1Space.valCLM D u x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) = 0 := by
      -- Step A: Neumann weak equation tested against H1Space.ofSmoothCompact D φ_e
      let w_e : H1Space D := H1Space.ofSmoothCompact D φ_e hφe_cd hφe_cs
      have hweak := hu w_e
      have ha_eq : weightedAForm D κ hκ_min hκ_meas hκ_bd u w_e =
          κ₀ * ∫ x in E_pos, ∑ i : Fin (k + 1),
            H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) := by
        rw [weightedAForm_apply]
        have hcongr1 : (fun x => κ x * @inner ℝ (Euc (k + 1)) _ (H1Space.gradCLM D u x)
            (H1Space.gradCLM D w_e x)) =ᵐ[volume.restrict (D : Set (Euc (k + 1)))]
            fun x => κ x * ∑ i : Fin (k + 1),
              H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) := by
          filter_upwards [H1Space.ofSmoothCompact_grad_ae D φ_e hφe_cd hφe_cs] with x hx
          rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, gradVec_apply, mul_comm]
        rw [integral_congr_ae hcongr1]
        have hDtoE : ∫ x in (D : Set (Euc (k + 1))),
              κ x * ∑ i : Fin (k + 1), H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) =
            ∫ x in E_pos,
              κ x * ∑ i : Fin (k + 1), H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet
            hEpos_subD ?_
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hnotE : x ∉ E := fun hxE => hx.2 ⟨hxE, (hD.hext x hxE).1 hx.1⟩
          have hnot : x ∉ tsupport φ_e := fun hm => hnotE (hφe_subE hm)
          have h0 : φ_e =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
          have hfd : fderiv ℝ φ_e x = 0 := by simpa using h0.fderiv_eq
          simp [hfd]
        rw [hDtoE, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsubDE : E_pos ⊆ (D : Set (Euc (k + 1))) ∩ E := fun x hx => ⟨hEpos_subD hx, hx.1⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubDE hκ_ext] with x hx
        rw [hx]
      have hm_eq : weightedMForm D ρ hρ_min hρ_meas hρ_bd u w_e =
          ρ₀ * ∫ x in E_pos, H1Space.valCLM D u x * φ_e x := by
        rw [weightedMForm_apply]
        have hcongr1 : (fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D w_e x)) =ᵐ[
            volume.restrict (D : Set (Euc (k + 1)))]
            fun x => ρ x * (H1Space.valCLM D u x * φ_e x) := by
          filter_upwards [H1Space.ofSmoothCompact_val_ae D φ_e hφe_cd hφe_cs] with x hx
          rw [hx]
        rw [integral_congr_ae hcongr1]
        have hDtoE : ∫ x in (D : Set (Euc (k + 1))), ρ x * (H1Space.valCLM D u x * φ_e x) =
            ∫ x in E_pos, ρ x * (H1Space.valCLM D u x * φ_e x) := by
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet
            hEpos_subD ?_
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hnotE : x ∉ E := fun hxE => hx.2 ⟨hxE, (hD.hext x hxE).1 hx.1⟩
          have h0 : φ_e x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnotE (hφe_subE hm))
          simp [h0]
        rw [hDtoE, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsubDE : E_pos ⊆ (D : Set (Euc (k + 1))) ∩ E := fun x hx => ⟨hEpos_subD hx, hx.1⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubDE hρ_ext] with x hx
        rw [hx]
      -- Step B: Integration by parts on E_pos for every coordinate i via 1D cutoff χ_n(x_last)
      let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
      obtain ⟨Mb0, hMb0⟩ := ((b0.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).norm.bounded_above_of_compact_support
        (b0.hasCompactSupport.deriv).norm
      set Mb : ℝ := max Mb0 0
      have hMb_bd : ∀ t : ℝ, ‖deriv (b0 : ℝ → ℝ) t‖ ≤ Mb := fun t =>
        le_trans (by simpa using hMb0 t) (le_max_left _ _)
      have hibp : ∀ i : Fin (k + 1),
          ∫ x in E_pos, H1Space.valCLM D u x *
            fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
          - ∫ x in E_pos, H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) := by
        intro i
        let ψ : Euc (k + 1) → ℝ := fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)
        have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
            (hφe_cd.fderiv_right (by simp))
        have hψ_cs : HasCompactSupport ψ := hasCompactSupport_fderiv_apply hφe_cs i
        have hψ_subE : tsupport ψ ⊆ E := (tsupport_fderiv_apply_subset i).trans hφe_subE
        -- Cutoff sequence χ_n(t) = 1 - b0((n+1)*t) on t > 0, extended by 0 on t ≤ 0
        let χ : ℕ → ℝ → ℝ := fun n t => if 0 < t then 1 - (b0 : ℝ → ℝ) (((n : ℝ) + 1) * t) else 0
        have hχ_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := by
          intro n
          rw [contDiff_iff_contDiffAt]
          intro t
          by_cases ht : t < 1 / (2 * ((n : ℝ) + 1))
          · have hev : χ n =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds ht] with s hs
              dsimp only [χ]
              split_ifs with hs0
              · have hmem : ((n : ℝ) + 1) * s ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
                  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
                  have h1 : s * (2 * ((n : ℝ) + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 hs
                  linarith
                rw [b0.one_of_mem_closedBall hmem, sub_self]
              · rfl
            exact contDiffAt_const.congr_of_eventuallyEq hev
          · have ht0 : 0 < t := lt_of_lt_of_le (by positivity) (not_lt.1 ht)
            have hev : χ n =ᶠ[𝓝 t] fun s => 1 - (b0 : ℝ → ℝ) (((n : ℝ) + 1) * s) := by
              filter_upwards [Ioi_mem_nhds ht0] with s hs
              have hs0 : 0 < s := hs
              simp only [χ, ite_eq_left hs0]
            have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 1 - (b0 : ℝ → ℝ) (((n : ℝ) + 1) * s)) :=
              contDiff_const.sub ((b0.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul contDiff_id))
            exact (hsmooth.contDiffAt).congr_of_eventuallyEq hev
        let ψ_n : ℕ → Euc (k + 1) → ℝ := fun n x => χ n (x (Fin.last k)) * ψ x
        have hψn_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ_n n) := fun n =>
          ((hχ_cd n).comp (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).contDiff).mul hψ_cd
        have hψn_cs : ∀ n, HasCompactSupport (ψ_n n) := fun n => hψ_cs.mul_left
        have hψn_subEpos : ∀ n, tsupport (ψ_n n) ⊆ E_pos := by
          intro n x hx
          have h1 : x ∈ tsupport ψ := tsupport_mul_subset_right (f := fun y => χ n (y (Fin.last k))) (g := ψ) hx
          have hxE : x ∈ E := hψ_subE h1
          have hxpos : 0 < x (Fin.last k) := by
            by_contra hle
            have hlt : x (Fin.last k) < 1 / (2 * ((n : ℝ) + 1)) :=
              lt_of_le_of_lt (not_lt.1 hle) (by positivity)
            have h0 : ψ_n n =ᶠ[𝓝 x] 0 := by
              have hopen : IsOpen {y : Euc (k + 1) | y (Fin.last k) < 1 / (2 * ((n : ℝ) + 1))} :=
                isOpen_lt (EuclideanSpace.proj (Fin.last k)).continuous continuous_const
              filter_upwards [hopen.mem_nhds hlt] with y hy
              change χ n (y (Fin.last k)) * ψ y = 0
              dsimp only [χ]
              split_ifs with hy0
              · have hmem : ((n : ℝ) + 1) * y (Fin.last k) ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
                  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
                  have h2 : y (Fin.last k) * (2 * ((n : ℝ) + 1)) < 1 :=
                    (lt_div_iff₀ (by positivity)).1 hy
                  linarith
                rw [b0.one_of_mem_closedBall hmem, sub_self, zero_mul]
              · simp
            exact (notMem_tsupport_iff_eventuallyEq.2 h0) hx
          exact ⟨hxE, hxpos⟩
        -- Apply IsWeakGrad D u g to ψ_n n
        have hwg_n : ∀ n, ∫ x in E_pos, H1Space.valCLM D u x *
              fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1) =
            - ∫ x in E_pos, H1Space.gradCLM D u x i * ψ_n n x := by
          intro n
          have hw := u.2 (ψ_n n) (hψn_cd n) (hψn_cs n) ((hψn_subEpos n).trans hEpos_subD) i
          have hL : ∫ x in (D : Set (Euc (k + 1))), H1Space.valCLM D u x *
                fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1) =
              ∫ x in E_pos, H1Space.valCLM D u x *
                fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1) := by
            refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet
              hEpos_subD ?_
            refine Filter.Eventually.of_forall fun x hx => ?_
            have h0 : ψ_n n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hm => hx.2 (hψn_subEpos n hm))
            have hfd : fderiv ℝ (ψ_n n) x = 0 := by simpa using h0.fderiv_eq
            simp [hfd]
          have hR : ∫ x in (D : Set (Euc (k + 1))), H1Space.gradCLM D u x i * ψ_n n x =
              ∫ x in E_pos, H1Space.gradCLM D u x i * ψ_n n x := by
            refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen.measurableSet.nullMeasurableSet
              hEpos_subD ?_
            refine Filter.Eventually.of_forall fun x hx => ?_
            rw [image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (hψn_subEpos n hm)), mul_zero]
          have hw' : ∫ x in (D : Set (Euc (k + 1))), H1Space.valCLM D u x *
                fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1) =
              - ∫ x in (D : Set (Euc (k + 1))), H1Space.gradCLM D u x i * ψ_n n x := hw
          rw [hL, hR] at hw'
          exact hw'
        -- Right-hand side tends to -∫_{E_pos} g_i ψ by Dominated Convergence
        have hχ_01 : ∀ n t, 0 ≤ χ n t ∧ χ n t ≤ 1 := fun n t => by
          dsimp only [χ]; split_ifs
          · exact ⟨by linarith [b0.le_one (x := ((n : ℝ) + 1) * t)],
              by linarith [b0.nonneg (x := ((n : ℝ) + 1) * t)]⟩
          · exact ⟨le_rfl, zero_le_one⟩
        have hχ_tend : ∀ t : ℝ, 0 < t → Tendsto (fun n => χ n t) atTop (𝓝 1) := by
          intro t ht
          obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          dsimp only [χ]
          rw [ite_eq_left ht]
          have hge : 1 ≤ dist (((n : ℝ) + 1) * t) 0 := by
            rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
            have h1 : t⁻¹ < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
              linarith
            have h2 := mul_lt_mul_of_pos_right h1 ht
            rw [inv_mul_cancel₀ ht.ne'] at h2
            exact h2.le
          rw [b0.zero_of_le_dist hge, sub_zero]
        have hR_tend : Tendsto (fun n => ∫ x in E_pos, H1Space.gradCLM D u x i * ψ_n n x) atTop
            (𝓝 (∫ x in E_pos, H1Space.gradCLM D u x i * ψ x)) := by
          have hg_int : IntegrableOn (fun x => ‖H1Space.gradCLM D u x i * ψ x‖) E_pos volume := by
            have hcoord : MemLp (fun x => H1Space.gradCLM D u x i) 2 (volume.restrict E_pos) :=
              ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp (H1Space.gradCLM D u))).mono_measure
                (Measure.restrict_mono hEpos_subD le_rfl)
            have hψ_mem : MemLp ψ 2 (volume.restrict E_pos) :=
              (hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cs).restrict E_pos
            exact (hcoord.integrable_mul hψ_mem).norm
          refine tendsto_integral_of_dominated_convergence (fun x => ‖H1Space.gradCLM D u x i * ψ x‖)
            (fun n => (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp (H1Space.gradCLM D u))).mono_measure
              (Measure.restrict_mono hEpos_subD le_rfl)).aestronglyMeasurable.mul
              (hψn_cd n).continuous.aestronglyMeasurable)
            hg_int
            (fun n => Filter.Eventually.of_forall fun x => by
              dsimp only [ψ_n]
              rw [show H1Space.gradCLM D u x i * (χ n (x (Fin.last k)) * ψ x) =
                χ n (x (Fin.last k)) * (H1Space.gradCLM D u x i * ψ x) by ring,
                norm_mul, Real.norm_of_nonneg (hχ_01 n _).1]
              exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 n _).2)
            ?_
          rw [ae_restrict_iff' hEpos_meas]
          refine Filter.Eventually.of_forall fun x hx => ?_
          simpa [ψ_n] using (hχ_tend (x (Fin.last k)) hx.2).mul_const (ψ x) |>.const_mul (H1Space.gradCLM D u x i)
        -- Left-hand side tends to ∫_{E_pos} u ∂_i ψ by Dominated Convergence
        have hψ_deriv_bd : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ ψ x‖ ≤ L := by
          obtain ⟨L0, hL0⟩ := ((hψ_cd.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
            (hψ_cs.fderiv ℝ).norm
          exact ⟨max L0 0, le_max_right _ _, fun x => le_trans (by simpa using hL0 x) (le_max_left _ _)⟩
        obtain ⟨L, hL_nn, hL_bd⟩ := hψ_deriv_bd
        -- On E_pos, compute fderiv (ψ_n n) x (e_i)
        have hderiv_ψn : ∀ n, ∀ x ∈ E_pos,
            fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1) =
            χ n (x (Fin.last k)) * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
            (if i = Fin.last k then
              (-(((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)))) * ψ x
            else 0) := by
          intro n x hx
          have hcomp_fd : HasFDerivAt (fun y : Euc (k + 1) => χ n (y (Fin.last k)))
              ((-(((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)))) •
                EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)) x := by
            have h1 : HasDerivAt (fun s : ℝ => 1 - (b0 : ℝ → ℝ) (((n : ℝ) + 1) * s))
                (-(((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k))))
                (x (Fin.last k)) := by
              have ha : HasDerivAt (fun s : ℝ => ((n : ℝ) + 1) * s) ((n : ℝ) + 1) (x (Fin.last k)) := by
                simpa using (hasDerivAt_id (x (Fin.last k))).const_mul ((n : ℝ) + 1)
              have hb : HasDerivAt (fun s : ℝ => (b0 : ℝ → ℝ) (((n : ℝ) + 1) * s))
                  (deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)) * ((n : ℝ) + 1))
                  (x (Fin.last k)) :=
                (((b0.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt).comp
                  (x (Fin.last k)) ha
              have hc : HasDerivAt (fun s : ℝ => 1 - (b0 : ℝ → ℝ) (((n : ℝ) + 1) * s))
                  (0 - deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)) * ((n : ℝ) + 1))
                  (x (Fin.last k)) :=
                (hasDerivAt_const (x (Fin.last k)) (1 : ℝ)).sub hb
              convert hc using 1; ring
            have h1' : HasDerivAt (χ n)
                (-(((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k))))
                (x (Fin.last k)) :=
              h1.congr_of_eventuallyEq (by
                filter_upwards [Ioi_mem_nhds hx.2] with s hs
                have hs0 : 0 < s := hs
                simp only [χ, ite_eq_left hs0])
            have h2 := h1'.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).hasFDerivAt
            change HasFDerivAt (fun y : Euc (k + 1) => χ n (y (Fin.last k))) _ x at h2
            convert h2 using 1
            ext v; simp [mul_comm]
          have hprod_fd : HasFDerivAt (ψ_n n)
              (χ n (x (Fin.last k)) • fderiv ℝ ψ x +
                ψ x • ((-(((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)))) •
                  EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k))) x :=
            hcomp_fd.mul ((hψ_cd.differentiable (by simp) x).hasFDerivAt)
          rw [hprod_fd.fderiv]
          change χ n (x (Fin.last k)) * fderiv ℝ ψ x (EuclideanSpace.single i 1) +
            ψ x * ((-(((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)))) *
              (EuclideanSpace.single i (1 : ℝ)) (Fin.last k)) = _
          by_cases hi : i = Fin.last k
          · subst hi
            have hs : (EuclideanSpace.single (Fin.last k) (1 : ℝ)) (Fin.last k) = 1 := by
              simp [EuclideanSpace.single]
            rw [hs, ite_eq_left rfl]; ring
          · have hs : (EuclideanSpace.single i (1 : ℝ)) (Fin.last k) = 0 := by
              simp [EuclideanSpace.single, Ne.symm hi]
            rw [hs, ite_eq_right hi]; ring
        -- If i = Fin.last k, then ψ(x', 0) = 0 (evenness of φ_e!), hence |ψ(x)| ≤ L * x_last on E_pos
        have hψ_vanish_bd : i = Fin.last k → ∀ x ∈ E_pos, ‖ψ x‖ ≤ L * x (Fin.last k) := by
          intro hi x hx
          subst hi
          let x0 : Euc (k + 1) := WithLp.toLp 2 (fun j : Fin (k + 1) =>
            if j = Fin.last k then 0 else x j)
          have hx0_fix : reflectLastCLE x0 = x0 := by
            ext j; by_cases hj : j = Fin.last k <;> simp [reflectLastCLE, x0, hj]
          have hψ_x0 : ψ x0 = 0 := by
            have hev_φe : φ_e ∘ reflectLastCLE = φ_e := funext fun y => by
              dsimp only [Function.comp_def, φ_e, φ_r]; rw [reflectLastCLE_invol]; ring
            have hchain := ((hφe_cd.differentiable (by simp) (reflectLastCLE x0)).hasFDerivAt).comp x0
              reflectLastCLE.toContinuousLinearMap.hasFDerivAt
            have heq_fd : fderiv ℝ φ_e x0 = (fderiv ℝ φ_e (reflectLastCLE x0)).comp
                reflectLastCLE.toContinuousLinearMap := by
              conv_lhs => rw [← hev_φe]
              exact hchain.fderiv
            have happ := congrArg (fun f => f (EuclideanSpace.single (Fin.last k) 1)) heq_fd
            change fderiv ℝ φ_e x0 (EuclideanSpace.single (Fin.last k) 1) =
              fderiv ℝ φ_e (reflectLastCLE x0) (reflectLastCLE (EuclideanSpace.single (Fin.last k) 1)) at happ
            rw [hx0_fix, reflectLastCLE_single (Fin.last k), ite_eq_left rfl, map_neg] at happ
            dsimp only [ψ]
            linarith
          have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
            (s := Set.univ) (f := ψ) (fun y _ => hψ_cd.differentiable (by simp) y)
            (fun y _ => hL_bd y) convex_univ (Set.mem_univ x0) (Set.mem_univ x)
          rw [hψ_x0, sub_zero] at hlip
          have hdist : ‖x - x0‖ = x (Fin.last k) := by
            have hsq : ‖x - x0‖ ^ 2 = (x (Fin.last k)) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hterm : ∀ j : Fin (k + 1), ‖(x - x0) j‖ ^ 2 =
                  if j = Fin.last k then (x (Fin.last k)) ^ 2 else 0 := fun j => by
                by_cases hj : j = Fin.last k
                · subst hj; simp [x0, Real.norm_eq_abs, sq_abs]
                · simp [x0, hj]
              simp_rw [hterm]
              simp
            have hxpos : 0 < x (Fin.last k) := hx.2
            nlinarith [norm_nonneg (x - x0)]
          rwa [hdist] at hlip
        -- Dominated bound on E_pos for u * ∂_i(ψ_n n)
        have hdom_bd : IntegrableOn (fun x =>
            ‖H1Space.valCLM D u x‖ *
              (‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖ +
                (tsupport ψ).indicator (fun _ => L * Mb) x)) E_pos volume := by
          have hu_E : MemLp (H1Space.valCLM D u) 2 (volume.restrict E_pos) :=
            (Lp.memLp (H1Space.valCLM D u)).mono_measure (Measure.restrict_mono hEpos_subD le_rfl)
          have hfd_mem : MemLp (fun x => ‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖) 2 (volume.restrict E_pos) :=
            (((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.memLp_of_hasCompactSupport
              (hasCompactSupport_fderiv_apply hψ_cs i).norm).restrict E_pos
          have hind_mem : MemLp ((tsupport ψ).indicator (fun _ : Euc (k + 1) => L * Mb)) 2 (volume.restrict E_pos) := by
            have hfin : volume (tsupport ψ) < ⊤ := hψ_cs.measure_lt_top
            have hms : MeasurableSet (tsupport ψ) := (isClosed_tsupport ψ).measurableSet
            exact (memLp_indicator_const (p := 2) (μ := volume) hms.nullMeasurableSet (L * Mb)
              (Or.inr hfin.ne)).mono_measure Measure.restrict_le_self
          have hsum_mem : MemLp (fun x => ‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖ +
              (tsupport ψ).indicator (fun _ => L * Mb) x) 2 (volume.restrict E_pos) :=
            hfd_mem.add hind_mem
          exact hu_E.norm.integrable_mul hsum_mem
        have hL_tend : Tendsto (fun n => ∫ x in E_pos, H1Space.valCLM D u x *
              fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1)) atTop
            (𝓝 (∫ x in E_pos, H1Space.valCLM D u x *
              fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
          refine tendsto_integral_of_dominated_convergence
            (fun x => ‖H1Space.valCLM D u x‖ *
              (‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖ +
                (tsupport ψ).indicator (fun _ => L * Mb) x))
            (fun n => ((Lp.memLp (H1Space.valCLM D u)).mono_measure
              (Measure.restrict_mono hEpos_subD le_rfl)).aestronglyMeasurable.mul
              (((hψn_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
            hdom_bd ?_ ?_
          · intro n
            rw [ae_restrict_iff' hEpos_meas]
            refine Filter.Eventually.of_forall fun x hx => ?_
            rw [hderiv_ψn n x hx, norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, Real.norm_of_nonneg (hχ_01 n _).1]
              exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 n _).2
            · by_cases hi : i = Fin.last k
              · rw [ite_eq_left hi]
                by_cases hxs : x ∈ tsupport ψ
                · rw [Set.indicator_of_mem hxs]
                  by_cases hsmall : ((n : ℝ) + 1) * x (Fin.last k) ≤ 1
                  · rw [norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
                    have hψb := hψ_vanish_bd hi x hx
                    have hdb := hMb_bd (((n : ℝ) + 1) * x (Fin.last k))
                    have hMb_nn : 0 ≤ Mb := le_max_right _ _
                    calc ((n : ℝ) + 1) * ‖deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k))‖ * ‖ψ x‖
                        ≤ ((n : ℝ) + 1) * Mb * (L * x (Fin.last k)) := by gcongr
                      _ = (((n : ℝ) + 1) * x (Fin.last k)) * (L * Mb) := by ring
                      _ ≤ 1 * (L * Mb) := mul_le_mul_of_nonneg_right hsmall (by positivity)
                      _ = L * Mb := one_mul _
                  · have hge : 1 < ((n : ℝ) + 1) * x (Fin.last k) := not_le.1 hsmall
                    have h0 : (b0 : ℝ → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1) * x (Fin.last k))] 0 := by
                      filter_upwards [Ioi_mem_nhds hge] with s hs
                      have hs1 : 1 < s := hs
                      exact b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hs1.le)
                    have hd0 : deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)) = 0 := by
                      simpa using h0.deriv_eq
                    rw [hd0, mul_zero, neg_zero, zero_mul, norm_zero]
                    have hMb_nn : 0 ≤ Mb := le_max_right _ _
                    positivity
                · rw [Set.indicator_of_notMem hxs, image_eq_zero_of_notMem_tsupport hxs, mul_zero, norm_zero]
              · rw [ite_eq_right hi, norm_zero]
                have hMb_nn : 0 ≤ Mb := le_max_right _ _
                exact Set.indicator_nonneg (fun _ _ => by positivity) x
          · rw [ae_restrict_iff' hEpos_meas]
            refine Filter.Eventually.of_forall fun x hx => ?_
            have hx2 : 0 < x (Fin.last k) := hx.2
            obtain ⟨N, hN⟩ := exists_nat_gt (x (Fin.last k))⁻¹
            have hev : (fun n => H1Space.valCLM D u x * fderiv ℝ (ψ_n n) x (EuclideanSpace.single i 1)) =ᶠ[atTop]
                fun _ => H1Space.valCLM D u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
              filter_upwards [eventually_ge_atTop N] with n hn
              rw [hderiv_ψn n x hx]
              have hgt1 : 1 < ((n : ℝ) + 1) * x (Fin.last k) := by
                have h1 : (x (Fin.last k))⁻¹ < (n : ℝ) + 1 := by
                  have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
                  linarith
                have h2 := mul_lt_mul_of_pos_right h1 hx2
                rwa [inv_mul_cancel₀ hx2.ne'] at h2
              have hχ1 : χ n (x (Fin.last k)) = 1 := by
                dsimp only [χ]; rw [ite_eq_left hx2]
                rw [b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hgt1.le),
                  sub_zero]
              have hd0 : deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x (Fin.last k)) = 0 := by
                have h0 : (b0 : ℝ → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1) * x (Fin.last k))] 0 := by
                  filter_upwards [Ioi_mem_nhds hgt1] with s hs
                  have hs1 : 1 < s := hs
                  exact b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hs1.le)
                simpa using h0.deriv_eq
              rw [hχ1, one_mul, hd0]
              split_ifs <;> ring
            exact tendsto_const_nhds.congr' hev.symm
        have hneg_R : Tendsto (fun n => - ∫ x in E_pos, H1Space.gradCLM D u x i * ψ_n n x) atTop
            (𝓝 (- ∫ x in E_pos, H1Space.gradCLM D u x i * ψ x)) := hR_tend.neg
        exact tendsto_nhds_unique (hL_tend.congr fun n => hwg_n n) hneg_R
      -- Combine Step A and Step B
      have hint_u2 : ∀ i : Fin (k + 1), IntegrableOn (fun x =>
          H1Space.valCLM D u x * fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) E_pos volume := fun i => by
        have h1 : MemLp (H1Space.valCLM D u) 2 (volume.restrict E_pos) :=
          (Lp.memLp (H1Space.valCLM D u)).mono_measure (Measure.restrict_mono hEpos_subD le_rfl)
        have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp (hφe_cd.fderiv_right (by simp))
        have h2 : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) 2 (volume.restrict E_pos) :=
          (((hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
            (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hφe_cs i) i)).restrict E_pos
        exact h1.integrable_mul h2
      have hint_g : ∀ i : Fin (k + 1), IntegrableOn (fun x =>
          H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1)) E_pos volume := fun i => by
        have h1 : MemLp (fun x => H1Space.gradCLM D u x i) 2 (volume.restrict E_pos) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp (H1Space.gradCLM D u))).mono_measure
            (Measure.restrict_mono hEpos_subD le_rfl)
        have h2 : MemLp (fun x => fderiv ℝ φ_e x (EuclideanSpace.single i 1)) 2 (volume.restrict E_pos) :=
          (((hφe_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
            (hasCompactSupport_fderiv_apply hφe_cs i)).restrict E_pos
        exact h1.integrable_mul h2
      have hsum_u : ∫ x in E_pos, H1Space.valCLM D u x * lap φ_e x =
          - ∫ x in E_pos, ∑ i : Fin (k + 1),
            H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) := by
        have hrew : (fun x => H1Space.valCLM D u x * lap φ_e x) =
            fun x => ∑ i : Fin (k + 1), H1Space.valCLM D u x *
              fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
          ext x; dsimp only [lap]; rw [Finset.mul_sum]
        rw [hrew, setIntegral_finset_sum_aux Finset.univ (fun i _ => hint_u2 i),
          setIntegral_finset_sum_aux Finset.univ (fun i _ => hint_g i), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hibp i
      have hint_lap : IntegrableOn (fun x => H1Space.valCLM D u x * lap φ_e x) E_pos volume := by
        have hrew : (fun x => H1Space.valCLM D u x * lap φ_e x) =
            fun x => ∑ i : Fin (k + 1), H1Space.valCLM D u x *
              fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
          ext x; dsimp only [lap]; rw [Finset.mul_sum]
        rw [hrew]
        exact integrableOn_finset_sum_aux Finset.univ fun i _ => hint_u2 i
      have hint_uφe : IntegrableOn (fun x => H1Space.valCLM D u x * (lam * ρ₀ / κ₀ * φ_e x)) E_pos volume := by
        have h1 : MemLp (H1Space.valCLM D u) 2 (volume.restrict E_pos) :=
          (Lp.memLp (H1Space.valCLM D u)).mono_measure (Measure.restrict_mono hEpos_subD le_rfl)
        have h2 : MemLp (fun x => lam * ρ₀ / κ₀ * φ_e x) 2 (volume.restrict E_pos) :=
          ((continuous_const.mul hφe_cd.continuous).memLp_of_hasCompactSupport hφe_cs.mul_left).restrict E_pos
        exact h1.integrable_mul h2
      have hsplit : ∫ x in E_pos, H1Space.valCLM D u x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) =
          (∫ x in E_pos, H1Space.valCLM D u x * lap φ_e x) +
          (lam * ρ₀ / κ₀) * ∫ x in E_pos, H1Space.valCLM D u x * φ_e x := by
        have hrew : (fun x => H1Space.valCLM D u x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x)) =
            fun x => H1Space.valCLM D u x * lap φ_e x + H1Space.valCLM D u x * (lam * ρ₀ / κ₀ * φ_e x) := by
          ext x; ring
        rw [hrew, integral_add hint_lap hint_uφe]
        congr 1
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hEpos_meas fun x _ => by ring
      rw [hsplit, hsum_u]
      rw [ha_eq, hm_eq] at hweak
      have hκ0 : κ₀ ≠ 0 := hκ₀.ne'
      have hdiv : ∫ x in E_pos, ∑ i : Fin (k + 1),
            H1Space.gradCLM D u x i * fderiv ℝ φ_e x (EuclideanSpace.single i 1) =
          (lam * ρ₀ / κ₀) * ∫ x in E_pos, H1Space.valCLM D u x * φ_e x := by
        field_simp; linarith
      linarith
    -- Now relate ∫_E to ∫_{E_pos} + ∫_{E_neg} = 2 * ∫_{E_pos} = 0
    have hvol_diff : volume (E \ (E_pos ∪ E_neg)) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (volume_hyperplane_last_eq_zero k)
      rcases lt_trichotomy (x (Fin.last k)) 0 with hlt | heq | hgt
      · exact (hx.2 (Or.inr ⟨hx.1, hlt⟩)).elim
      · exact heq
      · exact (hx.2 (Or.inl ⟨hx.1, hgt⟩)).elim
    have hres_eq : volume.restrict E = volume.restrict (E_pos ∪ E_neg) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      refine ⟨hvol_diff, measure_mono_null (fun x hx => ?_) (by simp : volume (∅ : Set (Euc (k + 1))) = 0)⟩
      rcases hx.1 with h1 | h2
      · exact (hx.2 h1.1).elim
      · exact (hx.2 h2.1).elim
    have hdisj : Disjoint E_pos E_neg := Set.disjoint_left.2 fun x h1 h2 => by
      have h1' : 0 < x (Fin.last k) := h1.2
      have h2' : x (Fin.last k) < 0 := h2.2
      linarith
    have hpos_int_eq : ∫ x in E_pos, u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) = 0 := by
      rw [← hEpos_eq]
      refine setIntegral_congr_fun hEpos_meas fun x hx => ?_
      have hx2 : 0 < x (Fin.last k) := hx.2
      simp [u_refl, reflectPos, hx2.le]
    have hneg_int_eq : ∫ x in E_neg, u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) = 0 := by
      let eR : Euc (k + 1) ≃ᵐ Euc (k + 1) := reflectLastCLE.toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving eR (volume.restrict E_neg) (volume.restrict E_pos) := by
        have hpre : reflectLastCLE ⁻¹' E_pos = E_neg := by
          ext x
          simp only [Set.mem_preimage, E_pos, E_neg, Set.mem_inter_iff, Set.mem_ofPred_eq]
          have hlast : (reflectLastCLE x) (Fin.last k) = -(x (Fin.last k)) := by simp [reflectLastCLE]
          have hmemE : reflectLastCLE x ∈ E ↔ x ∈ E := reflectLastCLE_mem_exteriorBall x
          rw [hlast, hmemE]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
        change MeasurePreserving (reflectLastCLE (k := k)) (volume.restrict E_neg) (volume.restrict E_pos)
        rw [← hpre]
        exact (LinearIsometryEquiv.measurePreserving reflectLastCLE).restrict_preimage hEpos_meas
      have hev_fn : ∀ x, u_refl (eR x) *
          (lap φ_e (eR x) + lam * ρ₀ / κ₀ * φ_e (eR x)) =
          u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) := fun x => by
        change u_refl (reflectLastCLE x) *
          (lap φ_e (reflectLastCLE x) + lam * ρ₀ / κ₀ * φ_e (reflectLastCLE x)) = _
        have hu_ev : u_refl (reflectLastCLE x) = u_refl x := by dsimp only [u_refl]; rw [reflectPos_reflectLast]
        have hφe_ev : φ_e (reflectLastCLE x) = φ_e x := by
          dsimp only [φ_e, φ_r]; rw [reflectLastCLE_invol]; ring
        have hlap_ev : lap φ_e (reflectLastCLE x) = lap φ_e x := by
          rw [← hlap_refl φ_e hφe_cd x]
          have hfun : (fun y => φ_e (reflectLastCLE y)) = φ_e := funext fun y => by
            dsimp only [φ_e, φ_r]; rw [reflectLastCLE_invol]; ring
          rw [hfun]
        rw [hu_ev, hφe_ev, hlap_ev]
      have heq := hmp.integral_comp' (g := fun x => u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x))
      simp_rw [hev_fn] at heq
      rw [heq, hpos_int_eq]
    have hint_E_e : IntegrableOn (fun x => u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x)) E volume := by
      have hcont : Continuous (fun x => lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) := by
        have hlap_cont : Continuous (lap φ_e) := by
          dsimp only [lap]
          have hterm : ∀ i : Fin (k + 1), Continuous (fun x =>
              fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := fun i =>
            (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
              (hφe_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous_fderiv (by simp)).clm_apply continuous_const
          exact Finset.induction_on (Finset.univ : Finset (Fin (k + 1)))
            (by simp [continuous_const])
            (fun a s ha ih => by
              have hrew : (fun x => ∑ i ∈ insert a s,
                  fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) =
                  fun x => fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single a 1)) x (EuclideanSpace.single a 1) +
                    ∑ i ∈ s, fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
                ext x; exact Finset.sum_insert ha
              rw [hrew]; exact (hterm a).add ih)
        exact hlap_cont.add (continuous_const.mul hφe_cd.continuous)
      have hcs' : HasCompactSupport (fun x => lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) := by
        refine HasCompactSupport.of_support_subset_isCompact hφe_cs fun x hx => ?_
        by_contra hnot
        have h0 : φ_e =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        have hval : φ_e x = 0 := h0.self_of_nhds
        have hlap0 : lap φ_e x = 0 := by
          dsimp only [lap]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hfd1 : (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy; simp [hy]
          have hfd2 : fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x = 0 := by
            simpa using hfd1.fderiv_eq
          simp [hfd2]
        exact hx (by simp [hlap0, hval])
      have hsub' : tsupport (fun x => lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) ⊆ E := by
        refine (closure_minimal (fun x hx => ?_) isClosed_closure).trans hφe_subE
        by_contra hnot
        have h0 : φ_e =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        have hval : φ_e x = 0 := h0.self_of_nhds
        have hlap0 : lap φ_e x = 0 := by
          dsimp only [lap]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hfd1 : (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy; simp [hy]
          have hfd2 : fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x = 0 := by
            simpa using hfd1.fderiv_eq
          simp [hfd2]
        exact hx (by simp [hlap0, hval])
      exact integrableOn_mul_of_locallyIntegrableOn_compactSupport hu_loc hcont hcs' hsub'
    have hsplit_union : ∫ x in E, u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) =
        (∫ x in E_pos, u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x)) +
        (∫ x in E_neg, u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x)) := by
      rw [hres_eq]
      exact setIntegral_union hdisj hEneg_meas
        (hint_E_e.mono_set Set.inter_subset_left) (hint_E_e.mono_set Set.inter_subset_left)
    rw [hsplit_union, hpos_int_eq, hneg_int_eq, add_zero]
  -- Combine even and odd parts since φ = φ_e + φ_o
  have hφ_add : φ = fun x => φ_e x + φ_o x := by ext x; dsimp only [φ_e, φ_o]; ring
  have hlap_add : ∀ x, lap φ x = lap φ_e x + lap φ_o x := fun x => by
    dsimp only [lap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ y, fderiv ℝ φ y (EuclideanSpace.single i 1) =
        fderiv ℝ φ_e y (EuclideanSpace.single i 1) + fderiv ℝ φ_o y (EuclideanSpace.single i 1) := fun y => by
      have ha : HasFDerivAt φ (fderiv ℝ φ_e y + fderiv ℝ φ_o y) y := by
        rw [hφ_add]
        exact ((hφe_cd.differentiable (by simp) y).hasFDerivAt).add ((hφo_cd.differentiable (by simp) y).hasFDerivAt)
      rw [ha.fderiv]; rfl
    simp_rw [h1]
    have hcd_e : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp (hφe_cd.fderiv_right (by simp))
    have hcd_o : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ_o y (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp (hφo_cd.fderiv_right (by simp))
    have ha2 : HasFDerivAt (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1) +
        fderiv ℝ φ_o y (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y => fderiv ℝ φ_e y (EuclideanSpace.single i 1)) x +
          fderiv ℝ (fun y => fderiv ℝ φ_o y (EuclideanSpace.single i 1)) x) x :=
      ((hcd_e.differentiable (by simp) x).hasFDerivAt).add ((hcd_o.differentiable (by simp) x).hasFDerivAt)
    rw [ha2.fderiv]; rfl
  have hint_pair : ∀ (f : Euc (k + 1) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ E → IntegrableOn (fun x => u_refl x * (lap f x + lam * ρ₀ / κ₀ * f x)) E volume := by
    intro f hf hfcs hfsub
    have hcont : Continuous (fun x => lap f x + lam * ρ₀ / κ₀ * f x) := by
      have hlap_cont : Continuous (lap f) := by
        dsimp only [lap]
        have hterm : ∀ i : Fin (k + 1), Continuous (fun x =>
            fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := fun i =>
          (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
            (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous_fderiv (by simp)).clm_apply continuous_const
        exact Finset.induction_on (Finset.univ : Finset (Fin (k + 1)))
          (by simp [continuous_const])
          (fun a s ha ih => by
            have hrew : (fun x => ∑ i ∈ insert a s,
                fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) =
                fun x => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single a 1)) x (EuclideanSpace.single a 1) +
                  ∑ i ∈ s, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
              ext x; exact Finset.sum_insert ha
            rw [hrew]; exact (hterm a).add ih)
      exact hlap_cont.add (continuous_const.mul hf.continuous)
    have hcs' : HasCompactSupport (fun x => lap f x + lam * ρ₀ / κ₀ * f x) := by
      refine HasCompactSupport.of_support_subset_isCompact hfcs fun x hx => ?_
      by_contra hnot
      have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      have hval : f x = 0 := h0.self_of_nhds
      have hlap0 : lap f x = 0 := by
        dsimp only [lap]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hfd1 : (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy; simp [hy]
        have hfd2 : fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x = 0 := by
          simpa using hfd1.fderiv_eq
        simp [hfd2]
      exact hx (by simp [hlap0, hval])
    have hsub' : tsupport (fun x => lap f x + lam * ρ₀ / κ₀ * f x) ⊆ E := by
      refine (closure_minimal (fun x hx => ?_) isClosed_closure).trans hfsub
      by_contra hnot
      have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      have hval : f x = 0 := h0.self_of_nhds
      have hlap0 : lap f x = 0 := by
        dsimp only [lap]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hfd1 : (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [h0.fderiv (𝕜 := ℝ)] with y hy; simp [hy]
        have hfd2 : fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x = 0 := by
          simpa using hfd1.fderiv_eq
        simp [hfd2]
      exact hx (by simp [hlap0, hval])
    exact integrableOn_mul_of_locallyIntegrableOn_compactSupport hu_loc hcont hcs' hsub'
  have hrew : (fun x => u_refl x * (lap φ x + lam * ρ₀ / κ₀ * φ x)) =
      fun x => u_refl x * (lap φ_e x + lam * ρ₀ / κ₀ * φ_e x) +
               u_refl x * (lap φ_o x + lam * ρ₀ / κ₀ * φ_o x) := by
    ext x; rw [hlap_add x, show φ x = φ_e x + φ_o x by rw [hφ_add]]; ring
  change ∫ x in E, u_refl x * (lap φ x + lam * ρ₀ / κ₀ * φ x) = 0
  rw [hrew, integral_add (hint_pair φ_e hφe_cd hφe_cs hφe_subE) (hint_pair φ_o hφo_cd hφo_cs hφo_subE),
    heven_zero, hodd_zero, add_zero]

/-- **Step 3 PROVED (Piecewise-constant regime: `μ_other([0, ∞)) = 0`):**
On any half-space perturbation `D` partitioned into finitely many connected piecewise-constant
subdomains `(Ω_i, ρ_i, κ_i)` connected by shared `(d-1)`-faces with an exterior subdomain `i₀`
intersecting `D ∩ {R < ‖x‖}`, combining `λ = 0` vanishing, `λ > 0` even reflection + printed
Rellich (`RellichExteriorTheorem`), Step 2 face-crossing + printed `WeakHelmholtzUCP`, and
printed Wilcox/Yafaev limiting absorption (`WilcoxYafaevNoSingCont`) **PROVES `μ_other([0, ∞)) = 0`**! -/
theorem mu_other_eq_zero_piecewise_constant {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max ρ₀ κ₀ : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min) (hρ₀ : 0 < ρ₀) (hκ₀ : 0 < κ₀)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = κ₀)
    -- Piecewise-constant face-connected subdomain partition
    {ι : Type*} [Countable ι] (Ω : ι → Opens (Euc (k + 1)))
    (ρ_sub κ_sub : ι → ℝ) (hκ_sub : ∀ i, 0 < κ_sub i)
    (hΩD : ∀ i, Ω i ≤ D)
    (hΩ_conn : ∀ i, IsPreconnected (Ω i : Set (Euc (k + 1))))
    (hρ_sub : ∀ i, ∀ᵐ x ∂volume.restrict (Ω i : Set (Euc (k + 1))), ρ x = ρ_sub i)
    (hκ_sub_eq : ∀ i, ∀ᵐ x ∂volume.restrict (Ω i : Set (Euc (k + 1))), κ x = κ_sub i)
    (hcover : volume ((D : Set (Euc (k + 1))) \ ⋃ i : ι, (Ω i : Set (Euc (k + 1)))) = 0)
    (adj : ι → ι → Prop)
    (hface : ∀ i j, adj i j → ∃ B : Opens (Euc (k + 1)),
      B ≤ D ∧ IsPreconnected (B : Set (Euc (k + 1))) ∧
      ((B ⊓ Ω i : Opens (Euc (k + 1))) : Set (Euc (k + 1))).Nonempty ∧
      ((B ⊓ Ω j : Opens (Euc (k + 1))) : Set (Euc (k + 1))).Nonempty ∧
      volume ((B : Set (Euc (k + 1))) \ ((Ω i : Set (Euc (k + 1))) ∪ (Ω j : Set (Euc (k + 1))))) = 0)
    (hadj_conn : ∀ i j : ι, Relation.ReflTransGen adj i j)
    {i₀ : ι} (hi₀_ext : ((Ω i₀ ⊓ exteriorBall (k + 1) R : Opens (Euc (k + 1))) : Set (Euc (k + 1))).Nonempty)
    -- Printed literature inputs: Rellich, Weyl/UCP, Wilcox/Yafaev limiting absorption
    (hrellich : RellichExteriorTheorem (k + 1))
    (hucp : WeakHelmholtzUCP (k + 1))
    {μ_other : Measure ℝ}
    (hnosc : WilcoxYafaevNoSingCont D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd μ_other) :
    μ_other (Ici (0 : ℝ)) = 0 := by
  refine hnosc fun lam hlam u hu => ?_
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exact weak_neumann_eigenfunction_zero_eq_zero hD ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd hu
  · -- lam > 0: even reflection + Rellich gives u = 0 a.e. on D ∩ exteriorBall
    have hrefl_mem := even_reflection_memLp_exterior hD u
    have hrefl_helm := even_reflection_isWeakHelmholtzOn_exterior hD hρ_min hκ_min hκ₀
      hρ_meas hκ_meas hρ_bd hκ_bd hρ_ext hκ_ext hu
    have hrefl_zero := hrellich R (lam * ρ₀ / κ₀) (fun x => H1Space.valCLM D u (reflectPos x))
      hD.hR (by positivity) hrefl_mem hrefl_helm
    -- Restrict to Ω i₀ ∩ exteriorBall ⊆ D ∩ exteriorBall
    let V₀ : Opens (Euc (k + 1)) := Ω i₀ ⊓ exteriorBall (k + 1) R
    have hu_V0 : (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (V₀ : Set (Euc (k + 1)))] 0 := by
      have h1 : ∀ᵐ x ∂volume.restrict (V₀ : Set (Euc (k + 1))), H1Space.valCLM D u (reflectPos x) = 0 :=
        ae_restrict_of_ae_restrict_of_subset (inf_le_right : (V₀ : Set (Euc (k + 1))) ⊆ _) hrefl_zero
      change ∀ᵐ x ∂volume.restrict (V₀ : Set (Euc (k + 1))), H1Space.valCLM D u x = 0
      rw [ae_restrict_iff' V₀.isOpen.measurableSet] at h1 ⊢
      filter_upwards [h1] with x hx hxV
      have hxD : x ∈ (D : Set (Euc (k + 1))) := hΩD i₀ hxV.1
      have hxpos : 0 < x (Fin.last k) := (hD.hext x hxV.2).1 hxD
      have hrf : reflectPos x = x := by simp [reflectPos, le_of_lt hxpos]
      simpa [hrf] using hx hxV
    -- Weak eigenfunction equation against C_c^∞(D) test functions
    have heig_cc : ∀ φ : Euc (k + 1) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (D : Set (Euc (k + 1))) →
        ∫ x in (D : Set (Euc (k + 1))),
          κ x * (∑ i : Fin (k + 1), H1Space.gradCLM D u x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        lam * ∫ x in (D : Set (Euc (k + 1))), ρ x * H1Space.valCLM D u x * φ x := by
      intro φ hφ hcs _
      have hw := hu (H1Space.ofSmoothCompact D φ hφ hcs)
      rw [weightedAForm_apply, weightedMForm_apply] at hw
      have hL : ∫ x in (D : Set (Euc (k + 1))),
            κ x * @inner ℝ (Euc (k + 1)) _ (H1Space.gradCLM D u x)
              (H1Space.gradCLM D (H1Space.ofSmoothCompact D φ hφ hcs) x) =
          ∫ x in (D : Set (Euc (k + 1))),
            κ x * ∑ i : Fin (k + 1), H1Space.gradCLM D u x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        refine integral_congr_ae ?_
        filter_upwards [H1Space.ofSmoothCompact_grad_ae D φ hφ hcs] with x hx
        rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, gradVec_apply, mul_comm]
      have hR : ∫ x in (D : Set (Euc (k + 1))),
            ρ x * (H1Space.valCLM D u x * H1Space.valCLM D (H1Space.ofSmoothCompact D φ hφ hcs) x) =
          ∫ x in (D : Set (Euc (k + 1))), ρ x * H1Space.valCLM D u x * φ x := by
        refine integral_congr_ae ?_
        filter_upwards [H1Space.ofSmoothCompact_val_ae D φ hφ hcs] with x hx
        rw [hx]; ring
      rw [hL, hR] at hw
      exact hw
    have hu_loc : LocallyIntegrableOn (H1Space.valCLM D u) (D : Set (Euc (k + 1))) volume :=
      memLp_two_locallyIntegrableOn (Lp.memLp (H1Space.valCLM D u))
    have hg_loc : LocallyIntegrableOn (H1Space.gradCLM D u) (D : Set (Euc (k + 1))) volume := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 D.isOpen x hx
      refine ⟨Metric.closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
      have hsub : Metric.closedBall x (r / 2) ⊆ (D : Set (Euc (k + 1))) :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
      have hmem : MemLp (H1Space.gradCLM D u) 2 (volume.restrict (Metric.closedBall x (r / 2))) :=
        (Lp.memLp (H1Space.gradCLM D u)).mono_measure (Measure.restrict_mono hsub le_rfl)
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact hmem.integrable one_le_two
    -- UCP on Ω i₀ from V₀ ⊆ Ω i₀
    have hhelm_i0 : IsWeakHelmholtzOn (Ω i₀) (lam * ρ_sub i₀ / κ_sub i₀) (H1Space.valCLM D u) := by
      refine face_crossing_weak_helmholtz_on_ball (Ω_i := ⊥) (hΩD i₀) (hκ_sub i₀) (hρ_sub i₀) (hκ_sub_eq i₀)
        (by simp) (hu_loc.mono_set (hΩD i₀)) (hg_loc.mono_set (hΩD i₀)) u.2 heig_cc ?_ ?_
      · change (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (∅ : Set (Euc (k + 1)))] 0
        rw [Measure.restrict_empty, Filter.EventuallyEq, MeasureTheory.ae_zero]; exact Filter.eventually_bot
      · change (H1Space.gradCLM D u : Euc (k + 1) → Euc (k + 1)) =ᵐ[volume.restrict (∅ : Set (Euc (k + 1)))] 0
        rw [Measure.restrict_empty, Filter.EventuallyEq, MeasureTheory.ae_zero]; exact Filter.eventually_bot
    have hu_i0 : (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (Ω i₀ : Set (Euc (k + 1)))] 0 :=
      hucp (Ω i₀) V₀ (lam * ρ_sub i₀ / κ_sub i₀) (H1Space.valCLM D u) (hΩ_conn i₀) inf_le_left hi₀_ext hhelm_i0 hu_V0
    -- Propagate vanishing across ALL subdomains via Step 2 (`face_step_of_weak_helmholtz_ucp`)
    have hu_all_sub : ∀ i : ι, (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[
        volume.restrict (Ω i : Set (Euc (k + 1)))] 0 :=
      piecewise_constant_face_propagation adj hadj_conn
        (fun i => (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (Ω i : Set (Euc (k + 1)))] 0)
        hu_i0 fun i j hij hui => by
          obtain ⟨B, hBD, hBconn, hBi, hBj, hBcov⟩ := hface i j hij
          exact face_step_of_weak_helmholtz_ucp hucp hBD (hΩD i) (hΩD j) hBconn (hΩ_conn j)
            hBi hBj (hκ_sub j) (hρ_sub j) (hκ_sub_eq j) hBcov hu_loc hg_loc u.2 heig_cc hui
    -- Combine countable union of Ω i + null complement to get u = 0 a.e. on D, hence u = 0 in H¹(D)
    have hu_D : (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (D : Set (Euc (k + 1)))] 0 := by
      change ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), H1Space.valCLM D u x = 0
      rw [ae_restrict_iff' D.isOpen.measurableSet]
      have hall : ∀ᵐ x ∂volume, ∀ i : ι, x ∈ (Ω i : Set (Euc (k + 1))) → H1Space.valCLM D u x = 0 := by
        rw [ae_all_iff]
        intro i
        have h := hu_all_sub i
        change ∀ᵐ x ∂volume.restrict (Ω i : Set (Euc (k + 1))), H1Space.valCLM D u x = 0 at h
        rwa [ae_restrict_iff' (Ω i).isOpen.measurableSet] at h
      have hnull : ∀ᵐ x ∂volume, x ∉ (D : Set (Euc (k + 1))) \ ⋃ i : ι, (Ω i : Set (Euc (k + 1))) :=
        ae_iff.2 (by convert hcover using 2; ext a; simp)
      filter_upwards [hall, hnull] with x hx hcov hxD
      have hmem : x ∈ ⋃ i : ι, (Ω i : Set (Euc (k + 1))) := by
        by_contra hnot; exact hcov ⟨hxD, hnot⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
      exact hx i hi
    have hg_D : (H1Space.gradCLM D u : Euc (k + 1) → Euc (k + 1)) =ᵐ[
        volume.restrict (D : Set (Euc (k + 1)))] 0 :=
      weak_grad_ae_zero_of_ae_zero_open le_rfl hg_loc u.2 hu_D
    have hv0 : H1Space.valCLM D u = 0 := by
      apply Lp.ext
      filter_upwards [hu_D, Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (Euc (k + 1))))] with x hx hz
      rw [hx, hz]
    have hg0 : H1Space.gradCLM D u = 0 := by
      apply Lp.ext
      filter_upwards [hg_D, Lp.coeFn_zero (Euc (k + 1)) 2 (volume.restrict (D : Set (Euc (k + 1))))] with x hx hz
      rw [hx, hz]
    have hn := H1Space.norm_sq_eq D u
    rw [hv0, hg0] at hn
    simp at hn
    exact hn

/-- **Step 3 PROVED (Smooth regime: `μ_other([0, ∞)) = 0`):**
On any half-space perturbation `D` with smooth uniformly elliptic `(ρ, κ)` constant outside `B_R`,
combining `λ = 0` vanishing, `λ > 0` even reflection + printed Rellich (`RellichExteriorTheorem`),
printed smooth elliptic UCP (`SmoothEllipticUCP`), and printed Wilcox/Yafaev limiting absorption
(`WilcoxYafaevNoSingCont`) **PROVES `μ_other([0, ∞)) = 0`**! -/
theorem mu_other_eq_zero_smooth {k : ℕ} {D : Opens (Euc (k + 1))} {R : ℝ}
    (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max ρ₀ κ₀ : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min) (hρ₀ : 0 < ρ₀) (hκ₀ : 0 < κ₀)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D : Set (Euc (k + 1))))
    (hκ_cd : ContDiffOn ℝ (⊤ : ℕ∞) κ (D : Set (Euc (k + 1))))
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = κ₀)
    -- Printed literature inputs: Rellich, smooth elliptic UCP, Wilcox/Yafaev limiting absorption
    (hrellich : RellichExteriorTheorem (k + 1))
    (hsmooth_ucp : SmoothEllipticUCP (k + 1))
    {μ_other : Measure ℝ}
    (hnosc : WilcoxYafaevNoSingCont D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd μ_other) :
    μ_other (Ici (0 : ℝ)) = 0 := by
  refine hnosc fun lam hlam u hu => ?_
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exact weak_neumann_eigenfunction_zero_eq_zero hD ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd hu
  · have hrefl_mem := even_reflection_memLp_exterior hD u
    have hrefl_helm := even_reflection_isWeakHelmholtzOn_exterior hD hρ_min hκ_min hκ₀
      hρ_meas hκ_meas hρ_bd hκ_bd hρ_ext hκ_ext hu
    have hrefl_zero := hrellich R (lam * ρ₀ / κ₀) (fun x => H1Space.valCLM D u (reflectPos x))
      hD.hR (by positivity) hrefl_mem hrefl_helm
    let V₀ : Opens (Euc (k + 1)) := D ⊓ exteriorBall (k + 1) R
    have hV0_ne : (V₀ : Set (Euc (k + 1))).Nonempty := by
      let p : Euc (k + 1) := (R + 1) • EuclideanSpace.single (Fin.last k) (1 : ℝ)
      have hp_norm : R < ‖p‖ := by
        have hR : 0 < R := hD.hR
        simp [p, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R + 1)]
      have hp_pos : 0 < p (Fin.last k) := by
        have hR : 0 < R := hD.hR
        simp [p, EuclideanSpace.single]; linarith
      exact ⟨p, (hD.hext p hp_norm).2 hp_pos, hp_norm⟩
    have hu_V0 : (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (V₀ : Set (Euc (k + 1)))] 0 := by
      have h1 : ∀ᵐ x ∂volume.restrict (V₀ : Set (Euc (k + 1))), H1Space.valCLM D u (reflectPos x) = 0 :=
        ae_restrict_of_ae_restrict_of_subset (inf_le_right : (V₀ : Set (Euc (k + 1))) ⊆ _) hrefl_zero
      change ∀ᵐ x ∂volume.restrict (V₀ : Set (Euc (k + 1))), H1Space.valCLM D u x = 0
      rw [ae_restrict_iff' V₀.isOpen.measurableSet] at h1 ⊢
      filter_upwards [h1] with x hx hxV
      have hxpos : 0 < x (Fin.last k) := (hD.hext x hxV.2).1 hxV.1
      have hrf : reflectPos x = x := by simp [reflectPos, le_of_lt hxpos]
      simpa [hrf] using hx hxV
    have hu_D : (H1Space.valCLM D u : Euc (k + 1) → ℝ) =ᵐ[volume.restrict (D : Set (Euc (k + 1)))] 0 :=
      hsmooth_ucp D V₀ ρ κ ρ_min ρ_max κ_min κ_max lam hρ_min hκ_min hρ_meas hκ_meas hρ_cd hκ_cd
        hρ_bd hκ_bd u hD.hconn inf_le_left hV0_ne hu hu_V0
    have hg_loc : LocallyIntegrableOn (H1Space.gradCLM D u) (D : Set (Euc (k + 1))) volume := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 D.isOpen x hx
      refine ⟨Metric.closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
      have hsub : Metric.closedBall x (r / 2) ⊆ (D : Set (Euc (k + 1))) :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
      have hmem : MemLp (H1Space.gradCLM D u) 2 (volume.restrict (Metric.closedBall x (r / 2))) :=
        (Lp.memLp (H1Space.gradCLM D u)).mono_measure (Measure.restrict_mono hsub le_rfl)
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact hmem.integrable one_le_two
    have hg_D : (H1Space.gradCLM D u : Euc (k + 1) → Euc (k + 1)) =ᵐ[
        volume.restrict (D : Set (Euc (k + 1)))] 0 :=
      weak_grad_ae_zero_of_ae_zero_open le_rfl hg_loc u.2 hu_D
    have hv0 : H1Space.valCLM D u = 0 := by
      apply Lp.ext
      filter_upwards [hu_D, Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (Euc (k + 1))))] with x hx hz
      rw [hx, hz]
    have hg0 : H1Space.gradCLM D u = 0 := by
      apply Lp.ext
      filter_upwards [hg_D, Lp.coeFn_zero (Euc (k + 1)) 2 (volume.restrict (D : Set (Euc (k + 1))))] with x hx hz
      rw [hx, hz]
    have hn := H1Space.norm_sq_eq D u
    rw [hv0, hg0] at hn
    simp at hn
    exact hn

/-! ### Concrete Compiled Non-Vacuity Witnesses for All Printed-Theorem Structures -/

/-- **Concrete flat half-space witness** establishing joint consistency of
`WilcoxYafaevScatteringData d Unit` and `MoscoDaviesBlowupData d W.K` for `d ∈ {1, 2, 3}` and
`ρ₀, c₀ > 0` (`ψ ≡ 2`, `A ≡ 1`, `μ_other = 0`, `K(t) = flatHeatKernel d ρ₀ c₀ t`). -/
theorem witness_wilcox_mosco_flat_halfSpace {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) :
    ∃ (W : WilcoxYafaevScatteringData d Unit) (M : MoscoDaviesBlowupData d W.K),
      W.ρ₀ = ρ₀ ∧ W.c₀ = c₀ ∧ W.μ_other (Ici (0 : ℝ)) = 0 ∧
      (∀ ω : ℝ, W.ampSqDir ω = 1) ∧
      M.Θ_loc = hemisphereArea d ∧ M.ρ_x = ρ₀ ∧ M.c_x = c₀ := by
  have hhem : 0 < hemisphereArea d := by
    rcases hd with rfl | rfl | rfl <;> simp [hemisphereArea, Real.pi_pos]
  let μ_S : Measure Unit := ENNReal.ofReal (hemisphereArea d) • Measure.dirac ()
  have hμ_int : ∀ c : ℝ, ∫ _ : Unit, c ∂μ_S = hemisphereArea d * c := fun c => by
    simp [μ_S, ENNReal.toReal_ofReal hhem.le]
  let dens_flat : ℝ → ℝ := fun ω =>
    (1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) * ω ^ (d - 1) * (4 * hemisphereArea d)
  have hdens_flat_meas : Measurable dens_flat :=
    (measurable_const.mul (measurable_id.pow_const (d - 1))).mul measurable_const
  have hdens_flat_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ dens_flat ω := fun ω hω => by
    dsimp only [dens_flat]
    have hpi := Real.pi_pos
    have h1 : 0 ≤ ω ^ (d - 1) := pow_nonneg (le_of_lt hω) _
    positivity
  let μ_body : Measure ℝ :=
    Measure.map (fun ω : ℝ => ω ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ω => ENNReal.ofReal (dens_flat ω)))
  have hconst_psi : ∫ _ : Unit, ‖(2 : ℂ)‖ ^ 2 ∂μ_S = 4 * hemisphereArea d := by
    rw [hμ_int]; norm_num; ring
  have hμ_body_dens : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ lam in Ici (0 : ℝ), g lam ∂μ_body =
        ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) *
          ENNReal.ofReal ((1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
            ω ^ (d - 1) * (∫ _ : Unit, ‖(2 : ℂ)‖ ^ 2 ∂μ_S)) := by
    intro g hg
    simp_rw [hconst_psi]
    rw [← lintegral_indicator measurableSet_Ici]
    dsimp only [μ_body]
    rw [lintegral_map (hg.indicator measurableSet_Ici) (by fun_prop : Measurable (fun ω : ℝ => ω ^ 2))]
    have hm1 : Measurable (fun ω : ℝ => ENNReal.ofReal (dens_flat ω)) :=
      ENNReal.continuous_ofReal.measurable.comp hdens_flat_meas
    have hm2 : Measurable (fun ω : ℝ => (Ici (0 : ℝ)).indicator g (ω ^ 2)) :=
      (hg.indicator measurableSet_Ici).comp (by fun_prop)
    rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
    refine lintegral_congr fun ω => ?_
    have hmem : ω ^ 2 ∈ Ici (0 : ℝ) := sq_nonneg ω
    simp only [Pi.mul_apply, Set.indicator_of_mem hmem, dens_flat]
    rw [mul_comm]
  let W : WilcoxYafaevScatteringData d Unit := {
    hd := hd
    ρ₀ := ρ₀
    c₀ := c₀
    hρ₀ := hρ₀
    hc₀ := hc₀
    μ_S := μ_S
    ψ := fun _ _ => (2 : ℂ)
    K := fun t => flatHeatKernel d ρ₀ c₀ t
    μ_body := μ_body
    μ_other := 0
    hamp_meas := measurable_const
    hspectral_heat := fun t ht => by
      have hint_base : IntegrableOn (fun ω : ℝ => Real.exp (-t * ω ^ 2) * ω ^ (d - 1))
          (Ioi (0 : ℝ)) volume := by
        rcases hd with rfl | rfl | rfl
        · simpa using (integrable_exp_neg_mul_sq ht).integrableOn
        · have h2 := integrable_rpow_mul_exp_neg_mul_sq ht (s := 1) (by norm_num : (-1 : ℝ) < 1)
          exact h2.integrableOn.congr_fun (fun ω _ => by
            dsimp only; rw [Real.rpow_one]; simp [mul_comm]) measurableSet_Ioi
        · have h2 := integrable_rpow_mul_exp_neg_mul_sq ht (s := 2) (by norm_num : (-1 : ℝ) < 2)
          exact h2.integrableOn.congr_fun (fun ω _ => by
            dsimp only; rw [Real.rpow_two]; simp [mul_comm]) measurableSet_Ioi
      have hint_dens : IntegrableOn (fun ω : ℝ => Real.exp (-t * ω ^ 2) * dens_flat ω)
          (Ioi (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun ω : ℝ => ((1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) * (4 * hemisphereArea d)) *
            (Real.exp (-t * ω ^ 2) * ω ^ (d - 1))) (Ioi (0 : ℝ)) volume :=
          hint_base.const_mul ((1 / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) * (4 * hemisphereArea d))
        exact IntegrableOn.congr_fun h1 (fun ω _ => by dsimp only [dens_flat]; ring) measurableSet_Ioi
      have hdens_clean : ∀ g : ℝ → ℝ≥0∞, Measurable g →
          ∫⁻ lam in Ici (0 : ℝ), g lam ∂μ_body =
            ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) * ENNReal.ofReal (dens_flat ω) := by
        intro g hg
        simpa only [hconst_psi, dens_flat] using hμ_body_dens g hg
      have hexp_meas : Measurable (fun lam : ℝ => Real.exp (-t * lam)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
      have hcov := integral_of_wilcox_density hdens_flat_meas hdens_flat_nn hexp_meas
        (fun _ _ => Real.exp_nonneg _) hdens_clean
      have hbody_int : IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_body :=
        hcov.1.2 hint_dens
      have hother_w : IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) (0 : Measure ℝ) := by
        simp [IntegrableOn]
      refine ⟨hbody_int, hother_w, ?_⟩
      rw [hcov.2 hbody_int, Measure.restrict_zero, integral_zero_measure, add_zero]
      have hgauss := flatHeatKernel_eq_gaussian_integral hd hρ₀ hc₀ ht
      rw [← hgauss]
      have hrew : ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * dens_flat ω =
          ((4 * hemisphereArea d) / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
            ∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => by dsimp only [dens_flat]; ring
      rw [hrew]
    hwilcox_density := hμ_body_dens
  }
  -- Flat half-space blow-up witness for `MoscoDaviesBlowupData`
  have hd_pos : 0 < d := by rcases hd with rfl | rfl | rfl <;> omega
  let idx0 : Fin d := ⟨0, hd_pos⟩
  let C_half : Opens (Euc d) :=
    ⟨{x : Euc d | 0 < x idx0}, isOpen_lt continuous_const (EuclideanSpace.proj idx0).continuous⟩
  let ω₀ : Euc d := EuclideanSpace.single idx0 (1 : ℝ)
  have hω₀_norm : ‖ω₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ω₀, EuclideanSpace.single]
  have hω₀_ray : ∀ r : ℝ, 0 < r → r • ω₀ ∈ (C_half : Set (Euc d)) := fun r hr => by
    change 0 < (r • ω₀) idx0
    simp [ω₀, EuclideanSpace.single, hr]
  have hC_apex : ∀ r : ℝ, 0 < r → ∃ x ∈ (C_half : Set (Euc d)), ‖x‖ < r := fun r hr => by
    refine ⟨(r / 2) • ω₀, hω₀_ray (r / 2) (half_pos hr), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, hω₀_norm, mul_one]
    linarith
  have hν0_neg1 : -1 < ((d : ℝ) - 2) / 2 := by rcases hd with rfl | rfl | rfl <;> norm_num
  set K_const : ℝ := (hemisphereArea d)⁻¹ * (1 / ρ₀) * (1 / (2 * c₀ ^ 2)) *
    (4 * c₀ ^ 2) ^ (-(((d : ℝ) - 2) / 2))
  have hK_const_pos : 0 < K_const := by positivity
  let K_cone_w : Euc d → Euc d → ℝ := fun y z =>
    K_const * Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) *
      besselISeries (((d : ℝ) - 2) / 2) (‖y‖ * ‖z‖ / (2 * c₀ ^ 2))
  have hK_cone_00 : K_cone_w 0 0 = flatHeatKernel d ρ₀ c₀ 1 := by
    dsimp only [K_cone_w]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, besselISeries_zero]
    have harg : ((d : ℝ) - 2) / 2 + 1 = (d : ℝ) / 2 := by ring
    rw [harg]
    have hlim_cone : K_const * (1 / Real.Gamma ((d : ℝ) / 2)) =
        coneHeatKernel d (hemisphereArea d) ρ₀ c₀ 1 := by
      have ht := coneModeKernel_zero_mode_tendsto hd hhem hρ₀ hc₀
      have hfac_cont : Continuous (fun r : ℝ =>
          K_const * Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
            besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2))) := by
        have hb : Continuous (fun r : ℝ =>
            besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2))) :=
          (besselISeries_continuous hν0_neg1).comp ((continuous_pow 2).div_const (2 * c₀ ^ 2))
        exact (continuous_const.mul (Real.continuous_exp.comp
          (((continuous_pow 2).neg).div_const (2 * c₀ ^ 2)))).mul hb
      have ht2 := (hfac_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hEq : ∀ r ∈ Ioi (0 : ℝ),
          K_const * Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
            besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2)) =
          (hemisphereArea d)⁻¹ * coneModeKernel d ρ₀ c₀ (((d : ℝ) - 2) / 2) r := fun r hr => by
        have hr_pos : 0 < r := hr
        unfold coneModeKernel besselI
        have harg' : r ^ 2 / (2 * c₀ ^ 2) / 2 = r ^ 2 / (4 * c₀ ^ 2) := by ring
        have hrpow2 : (r ^ 2) ^ (((d : ℝ) - 2) / 2) = r ^ (2 * (((d : ℝ) - 2) / 2)) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
        rw [harg', Real.div_rpow (sq_nonneg r) (by positivity : (0 : ℝ) ≤ 4 * c₀ ^ 2), hrpow2]
        have h4 : (4 * c₀ ^ 2) ^ (-(((d : ℝ) - 2) / 2)) =
            ((4 * c₀ ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ := Real.rpow_neg (by positivity) _
        have hr_cancel : r ^ (2 - (d : ℝ)) * r ^ (2 * (((d : ℝ) - 2) / 2)) = 1 := by
          rw [← Real.rpow_add hr_pos, show (2 - (d : ℝ)) + 2 * (((d : ℝ) - 2) / 2) = 0 by ring,
            Real.rpow_zero]
        dsimp only [K_const]
        rw [h4]
        calc (hemisphereArea d)⁻¹ * (1 / ρ₀) * (1 / (2 * c₀ ^ 2)) *
              ((4 * c₀ ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ *
              Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
              besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2))
            = (r ^ (2 - (d : ℝ)) * r ^ (2 * (((d : ℝ) - 2) / 2))) *
              ((hemisphereArea d)⁻¹ * (1 / ρ₀) * (1 / (2 * c₀ ^ 2)) *
                ((4 * c₀ ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ *
                Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
                besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2))) := by
              rw [hr_cancel, one_mul]
          _ = _ := by ring
      have huniq := tendsto_nhds_unique (ht2.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr using hEq r hr)) ht
      simpa [besselISeries_zero, harg] using huniq
    rw [hlim_cone]
    unfold coneHeatKernel flatHeatKernel
    rw [div_self hhem.ne', one_mul]
  have hK_diag_w : ∀ t : ℝ, 0 < t → K_cone_w 0 0 = t ^ ((d : ℝ) / 2) * W.K t := fun t ht => by
    rw [hK_cone_00]
    change flatHeatKernel d ρ₀ c₀ 1 = t ^ ((d : ℝ) / 2) * flatHeatKernel d ρ₀ c₀ t
    unfold flatHeatKernel
    have hb : 0 < 4 * Real.pi * c₀ ^ 2 := by positivity
    have hr : (4 * Real.pi * c₀ ^ 2 * t) ^ ((d : ℝ) / 2) =
        (4 * Real.pi * c₀ ^ 2 * 1) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
      rw [mul_one, Real.mul_rpow hb.le ht.le]
    rw [hr]
    have h1 : (4 * Real.pi * c₀ ^ 2 * 1) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    have h2 : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have h3 : ρ₀ ≠ 0 := hρ₀.ne'
    field_simp
  have hK_cone_cont_all : Continuous (fun p : Euc d × Euc d => K_cone_w p.1 p.2) := by
    have hb : Continuous (fun p : Euc d × Euc d =>
        besselISeries (((d : ℝ) - 2) / 2) (‖p.1‖ * ‖p.2‖ / (2 * c₀ ^ 2))) :=
      (besselISeries_continuous hν0_neg1).comp
        (((continuous_fst.norm.mul continuous_snd.norm).div_const (2 * c₀ ^ 2)))
    have he : Continuous (fun p : Euc d × Euc d =>
        Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / (4 * c₀ ^ 2))) :=
      Real.continuous_exp.comp
        ((((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).neg).div_const (4 * c₀ ^ 2))
    exact (continuous_const.mul he).mul hb
  -- Elementary Lipschitz bound on `ball 0 1 × ball 0 1` (`α_H = 1`)
  obtain ⟨L_b, hL_b_nn, hL_b⟩ := besselISeries_sub_zero_bound hν0_neg1
    (by positivity : (0 : ℝ) ≤ 1 / (2 * c₀ ^ 2))
  set B0 : ℝ := besselISeries (((d : ℝ) - 2) / 2) 0
  have hB0_pos : 0 < B0 := by
    dsimp only [B0]; rw [besselISeries_zero]
    exact div_pos one_pos (Real.Gamma_pos_of_pos (by linarith))
  set C_Hw : ℝ := K_const * (B0 / (4 * c₀ ^ 2) + L_b / (4 * c₀ ^ 4))
  have hC_Hw_nn : 0 ≤ C_Hw := by positivity
  have hholder_w : ∀ y ∈ Metric.ball (0 : Euc d) 1, ∀ z ∈ Metric.ball (0 : Euc d) 1,
      |K_cone_w y z - K_cone_w 0 0| ≤ C_Hw * (‖y‖ ^ (1 : ℝ) + ‖z‖ ^ (1 : ℝ)) := by
    intro y hy z hz
    have hy1 : ‖y‖ ≤ 1 := (by simpa [Metric.mem_ball] using hy : ‖y‖ < 1).le
    have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball] using hz : ‖z‖ < 1).le
    have harg_le : |‖y‖ * ‖z‖ / (2 * c₀ ^ 2)| ≤ 1 / (2 * c₀ ^ 2) := by
      rw [abs_of_nonneg (by positivity)]
      have hmul1 : ‖y‖ * ‖z‖ ≤ 1 := by
        calc ‖y‖ * ‖z‖ ≤ 1 * 1 := mul_le_mul hy1 hz1 (norm_nonneg z) zero_le_one
          _ = 1 := one_mul 1
      exact div_le_div_of_nonneg_right hmul1 (by positivity)
    have hE_le : Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hE_sub : |Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) - 1| ≤
        (‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2) := by
      have h1 : 1 - (‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2) ≤
          Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) := by
        have hlin := Real.add_one_le_exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2))
        have heq_neg : -(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2) + 1 =
            1 - (‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2) := by ring
        linarith
      rw [abs_of_nonpos (sub_nonpos.2 hE_le)]
      linarith
    have hB_sub : |besselISeries (((d : ℝ) - 2) / 2) (‖y‖ * ‖z‖ / (2 * c₀ ^ 2)) - B0| ≤
        L_b * (‖y‖ * ‖z‖ / (2 * c₀ ^ 2)) ^ 2 := hL_b _ harg_le
    have hK0 : K_cone_w 0 0 = K_const * B0 := by
      dsimp only [K_cone_w, B0]; simp
    have hdiff : K_cone_w y z - K_cone_w 0 0 =
        K_const * (Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) *
            (besselISeries (((d : ℝ) - 2) / 2) (‖y‖ * ‖z‖ / (2 * c₀ ^ 2)) - B0) +
          (Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) - 1) * B0) := by
      rw [hK0]; dsimp only [K_cone_w]; ring
    rw [hdiff, abs_mul, abs_of_pos hK_const_pos, Real.rpow_one, Real.rpow_one]
    have hsq_le : ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖y‖ + ‖z‖ := by
      nlinarith [norm_nonneg y, norm_nonneg z]
    have hprod_le : (‖y‖ * ‖z‖) ^ 2 ≤ ‖y‖ + ‖z‖ := by
      have h1 : ‖y‖ * ‖z‖ ≤ ‖y‖ := mul_le_of_le_one_right (norm_nonneg y) hz1
      have h2 : (‖y‖ * ‖z‖) ^ 2 ≤ ‖y‖ * ‖z‖ := by
        have hmul1 : ‖y‖ * ‖z‖ ≤ 1 := by
          calc ‖y‖ * ‖z‖ ≤ 1 * 1 := mul_le_mul hy1 hz1 (norm_nonneg z) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg z)]
      linarith [norm_nonneg z]
    have hterm1 : |Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) *
        (besselISeries (((d : ℝ) - 2) / 2) (‖y‖ * ‖z‖ / (2 * c₀ ^ 2)) - B0)| ≤
        (L_b / (4 * c₀ ^ 4)) * (‖y‖ + ‖z‖) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) *
            |besselISeries (((d : ℝ) - 2) / 2) (‖y‖ * ‖z‖ / (2 * c₀ ^ 2)) - B0|
          ≤ 1 * (L_b * (‖y‖ * ‖z‖ / (2 * c₀ ^ 2)) ^ 2) :=
            mul_le_mul hE_le hB_sub (abs_nonneg _) zero_le_one
        _ = (L_b / (4 * c₀ ^ 4)) * (‖y‖ * ‖z‖) ^ 2 := by ring
        _ ≤ (L_b / (4 * c₀ ^ 4)) * (‖y‖ + ‖z‖) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hterm2 : |(Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) - 1) * B0| ≤
        (B0 / (4 * c₀ ^ 2)) * (‖y‖ + ‖z‖) := by
      rw [abs_mul, abs_of_pos hB0_pos]
      calc |Real.exp (-(‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) - 1| * B0
          ≤ ((‖y‖ ^ 2 + ‖z‖ ^ 2) / (4 * c₀ ^ 2)) * B0 :=
            mul_le_mul_of_nonneg_right hE_sub hB0_pos.le
        _ = (B0 / (4 * c₀ ^ 2)) * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by ring
        _ ≤ (B0 / (4 * c₀ ^ 2)) * (‖y‖ + ‖z‖) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have hadd := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hcomb := mul_le_mul_of_nonneg_left hadd hK_const_pos.le
    dsimp only [C_Hw]; linarith
  have hmode0_eq : ∀ r : ℝ, 0 < r →
      K_cone_w (r • ω₀) (r • ω₀) =
        (hemisphereArea d)⁻¹ * coneModeKernel d ρ₀ c₀ (((d : ℝ) - 2) / 2) r := fun r hr => by
    dsimp only [K_cone_w, coneModeKernel, besselI, K_const]
    rw [norm_smul, Real.norm_of_nonneg hr.le, hω₀_norm, mul_one]
    have harg1 : -(r ^ 2 + r ^ 2) / (4 * c₀ ^ 2) = -(r ^ 2) / (2 * c₀ ^ 2) := by ring
    have harg2 : r * r / (2 * c₀ ^ 2) = r ^ 2 / (2 * c₀ ^ 2) := by ring
    have harg3 : r ^ 2 / (2 * c₀ ^ 2) / 2 = r ^ 2 / (4 * c₀ ^ 2) := by ring
    have hrpow2 : (r ^ 2) ^ (((d : ℝ) - 2) / 2) = r ^ (2 * (((d : ℝ) - 2) / 2)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat]
    rw [harg1, harg2, harg3, Real.div_rpow (sq_nonneg r) (by positivity : (0 : ℝ) ≤ 4 * c₀ ^ 2), hrpow2]
    have h4 : (4 * c₀ ^ 2) ^ (-(((d : ℝ) - 2) / 2)) =
        ((4 * c₀ ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ := Real.rpow_neg (by positivity) _
    have hr_cancel : r ^ (2 - (d : ℝ)) * r ^ (2 * (((d : ℝ) - 2) / 2)) = 1 := by
      rw [← Real.rpow_add hr, show (2 - (d : ℝ)) + 2 * (((d : ℝ) - 2) / 2) = 0 by ring,
        Real.rpow_zero]
    rw [h4]
    calc (hemisphereArea d)⁻¹ * (1 / ρ₀) * (1 / (2 * c₀ ^ 2)) *
          ((4 * c₀ ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ *
          Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
          besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2))
        = (r ^ (2 - (d : ℝ)) * r ^ (2 * (((d : ℝ) - 2) / 2))) *
          ((hemisphereArea d)⁻¹ * (1 / ρ₀) * (1 / (2 * c₀ ^ 2)) *
            ((4 * c₀ ^ 2) ^ (((d : ℝ) - 2) / 2))⁻¹ *
            Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
            besselISeries (((d : ℝ) - 2) / 2) (r ^ 2 / (2 * c₀ ^ 2))) := by
          rw [hr_cancel, one_mul]
      _ = _ := by ring
  let M : MoscoDaviesBlowupData d W.K := {
    Θ_loc := hemisphereArea d
    hΘ_loc := hhem
    ρ_x := ρ₀
    c_x := c₀
    hρ_x := hρ₀
    hc_x := hc₀
    C := C_half
    hC_apex := hC_apex
    ω₀ := ω₀
    hω₀_norm := hω₀_norm
    hω₀_ray := hω₀_ray
    K_rescaled := fun _ y z => K_cone_w y z
    hK_diag := hK_diag_w
    hK_rescaled_cont := fun _ _ _ => Filter.Eventually.of_forall fun _ => hK_cone_cont_all.continuousOn
    K_cone_2 := K_cone_w
    hK_cone_cont := hK_cone_cont_all.continuousOn
    hsemigroup := fun _ _ _ => tendsto_const_nhds
    C_H := C_Hw
    α_H := 1
    r_H := 1
    hC_H := hC_Hw_nn
    hα_H := one_pos
    hr_H := one_pos
    hholder_rescaled := fun U _ hU => Filter.Eventually.of_forall fun _ y hy z hz =>
      hholder_w y (hU hy).2 z (hU hz).2
    hholder_cone := fun y hy z hz => hholder_w y hy.2 z hz.2
    μ_ang := fun m => if m = 0 then 0 else 1
    hμ_zero := rfl
    hμ_nonneg := fun m hm => by simp [Nat.ne_of_gt hm]
    hμ_pos := fun _ m hm => by simp [Nat.ne_of_gt hm]
    φ_sq := fun m => if m = 0 then (hemisphereArea d)⁻¹ else 0
    hφ_zero := rfl
    hφ_nonneg := fun m => by split_ifs <;> positivity
    hcone_expansion := fun r hr => by
      rw [tsum_eq_single 0]
      · simpa [coneBesselIndex] using hmode0_eq r hr
      · intro m hm; simp [hm]
    hcone_summable := ⟨1, one_pos, summable_of_ne_finset_zero (s := {0}) fun m hm => by
      simp [Finset.mem_singleton.not.1 hm]⟩
  }
  refine ⟨W, M, rfl, rfl, rfl, fun ω => ?_, rfl, rfl, rfl⟩
  dsimp only [WilcoxYafaevScatteringData.ampSqDir, W]
  have h1 : ‖(2 : ℂ) / 2‖ ^ 2 = (1 : ℝ) := by norm_num
  simp_rw [h1]
  rw [hμ_int, mul_one, inv_mul_cancel₀ hhem.ne']

/-- **Compiled 1D interior whole-line cone sanity witness (`d = 1`, `C = ℝ`, `Θ_loc = 2`):**
Verifies directly that the 1D interior whole-line heat kernel diagonal
`K_1^ℝ(r, r) = (2 ρ₀ c₀ √π)⁻¹` decomposes into the two zero-eigenvalue modes of the two-point
link `Σ = {±1}` (`m = 0`: `μ_0 = 0`, `ν_0 = -1/2`, `φ_0² = 1/2`; `m = 1`: `μ_1 = 0`, `ν_1 = +1/2`,
`φ_1² = 1/2`) via `e^{-a}(cosh a + sinh a) = 1`, satisfying `MoscoDaviesBlowupData 1 K`! -/
private lemma four_pow_mul_factorial_mul_gamma_half (k : ℕ) :
    (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2) =
      ((2 * k).factorial : ℝ) * Real.sqrt Real.pi := by
  induction k with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ k ih =>
    have harg : (((k + 1 : ℕ) : ℝ) + 1 / 2) = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hpos : 0 < (k : ℝ) + 1 / 2 := by positivity
    rw [harg, Real.Gamma_add_one hpos.ne', Nat.factorial_succ, pow_succ]
    have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfac2]
    push_cast
    rw [mul_assoc _ ((2 * k).factorial : ℝ), ← ih]
    ring

private lemma two_mul_four_pow_mul_factorial_mul_gamma_three_halves (k : ℕ) :
    2 * (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 3 / 2) =
      ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi := by
  have harg : ((k : ℝ) + 3 / 2) = ((k : ℝ) + 1 / 2) + 1 := by ring
  have hpos : 0 < (k : ℝ) + 1 / 2 := by positivity
  rw [harg, Real.Gamma_add_one hpos.ne', Nat.factorial_succ]
  have h0 := four_pow_mul_factorial_mul_gamma_half k
  push_cast
  nlinarith

private lemma besselI_neg_half_add_pos_half {a : ℝ} (ha : 0 < a) :
    besselI (-(1 / 2 : ℝ)) a + besselI (1 / 2 : ℝ) a =
      Real.sqrt (2 / (Real.pi * a)) * Real.exp a := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha2 : 0 < a / 2 := half_pos ha
  have hhalf_eq : (a / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 / a) := by
    rw [Real.rpow_neg ha2.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  have hpos_eq : (a / 2) ^ (1 / 2 : ℝ) = (a / 2) * Real.sqrt (2 / a) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (a / 2) * Real.sqrt (2 / a) = 1 := by
      rw [← Real.sqrt_mul ha2.le, show (a / 2) * (2 / a) = 1 by field_simp, Real.sqrt_one]
    have h1 : Real.sqrt (a / 2) = (a / 2) / Real.sqrt (a / 2) := by
      rw [eq_div_iff (Real.sqrt_pos.2 ha2).ne', Real.mul_self_sqrt ha2.le]
    have h2 : (Real.sqrt (a / 2))⁻¹ = Real.sqrt (2 / a) := by
      rw [← Real.sqrt_inv, inv_div]
    rw [h1, div_eq_mul_inv, h2]
  have heven : besselISeries (-(1 / 2 : ℝ)) a =
      (Real.sqrt Real.pi)⁻¹ * ∑' k : ℕ, a ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [← tsum_mul_left]
    unfold besselISeries
    refine tsum_congr fun k => ?_
    have hG := four_pow_mul_factorial_mul_gamma_half k
    have harg : (k : ℝ) + -(1 / 2 : ℝ) + 1 = (k : ℝ) + 1 / 2 := by ring
    rw [harg]
    have hpow : ((a / 2) ^ 2) ^ k = a ^ (2 * k) / (4 : ℝ) ^ k := by
      rw [show (a / 2) ^ 2 = a ^ 2 / 4 by ring, div_pow, ← pow_mul]
    rw [hpow, div_div, ← mul_assoc, hG]
    ring
  have hodd : (a / 2) * besselISeries (1 / 2 : ℝ) a =
      (Real.sqrt Real.pi)⁻¹ * ∑' k : ℕ, a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    unfold besselISeries
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hG := two_mul_four_pow_mul_factorial_mul_gamma_three_halves k
    have harg : (k : ℝ) + (1 / 2 : ℝ) + 1 = (k : ℝ) + 3 / 2 := by ring
    rw [harg]
    have hpow : ((a / 2) ^ 2) ^ k = a ^ (2 * k) / (4 : ℝ) ^ k := by
      rw [show (a / 2) ^ 2 = a ^ 2 / 4 by ring, div_pow, ← pow_mul]
    rw [hpow, pow_succ a]
    calc
      _ = a ^ (2 * k) * a / (2 * (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + 3 / 2)) := by ring
      _ = _ := by rw [hG]; ring
  have hsum_exp : (∑' k : ℕ, a ^ (2 * k) / ((2 * k).factorial : ℝ)) +
      (∑' k : ℕ, a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) = Real.exp a := by
    have hs : Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial a
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_even_add_odd (f := fun n : ℕ => a ^ n / (n.factorial : ℝ))
      (hs.comp_injective (show Function.Injective (fun n : ℕ => 2 * n) by intro i j h; dsimp at h; omega))
      (hs.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) by intro i j h; dsimp at h; omega))
  unfold besselI
  rw [hhalf_eq, hpos_eq]
  have hfac : Real.sqrt (2 / a) * besselISeries (-(1 / 2 : ℝ)) a +
      (a / 2) * Real.sqrt (2 / a) * besselISeries (1 / 2 : ℝ) a =
      Real.sqrt (2 / a) * (besselISeries (-(1 / 2 : ℝ)) a + (a / 2) * besselISeries (1 / 2 : ℝ) a) := by
    ring
  rw [hfac, heven, hodd, ← mul_add, hsum_exp]
  have hsq_comb : Real.sqrt (2 / a) * (Real.sqrt Real.pi)⁻¹ = Real.sqrt (2 / (Real.pi * a)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [← mul_assoc, hsq_comb]

private theorem witness_mosco_1d_interior {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) :
    ∃ M : MoscoDaviesBlowupData 1 (fun t => coneHeatKernel 1 2 ρ₀ c₀ t),
      M.Θ_loc = 2 ∧ M.ρ_x = ρ₀ ∧ M.c_x = c₀ ∧ M.μ_ang 1 = 0 ∧ M.φ_sq 1 = 2⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set K₀ : ℝ := coneHeatKernel 1 2 ρ₀ c₀ 1
  have hK₀_eq : K₀ = (2 * ρ₀ * c₀ * Real.sqrt Real.pi)⁻¹ := by
    dsimp only [K₀]; unfold coneHeatKernel
    have hhem : hemisphereArea 1 = 1 := rfl
    rw [hhem, Nat.cast_one, mul_one, ← Real.sqrt_eq_rpow,
      show 4 * Real.pi * c₀ ^ 2 = (2 * c₀) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  have hK₀_pos : 0 < K₀ := by rw [hK₀_eq]; positivity
  let K_cone_w : Euc 1 → Euc 1 → ℝ := fun y z =>
    K₀ * Real.exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2))
  let ω₀ : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hω₀_norm : ‖ω₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [ω₀, EuclideanSpace.single]
  have hcont : Continuous (fun p : Euc 1 × Euc 1 => K_cone_w p.1 p.2) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const (4 * c₀ ^ 2)))
  have hholder : ∀ y ∈ Metric.ball (0 : Euc 1) 1, ∀ z ∈ Metric.ball (0 : Euc 1) 1,
      |K_cone_w y z - K_cone_w 0 0| ≤ (K₀ / (2 * c₀ ^ 2)) * (‖y‖ ^ (1 : ℝ) + ‖z‖ ^ (1 : ℝ)) := by
    intro y hy z hz
    have hy1 : ‖y‖ ≤ 1 := (by simpa [Metric.mem_ball] using hy : ‖y‖ < 1).le
    have hz1 : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball] using hz : ‖z‖ < 1).le
    have hE_le : Real.exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hE_sub : |Real.exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2)) - 1| ≤ ‖y - z‖ ^ 2 / (4 * c₀ ^ 2) := by
      have hlin := Real.add_one_le_exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2))
      rw [abs_of_nonpos (sub_nonpos.2 hE_le)]
      have heq : -(‖y - z‖ ^ 2) / (4 * c₀ ^ 2) + 1 = 1 - ‖y - z‖ ^ 2 / (4 * c₀ ^ 2) := by ring
      linarith
    have htri : ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
    have hsq : ‖y - z‖ ^ 2 ≤ 2 * (‖y‖ + ‖z‖) := by
      have h1 : ‖y - z‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖y‖ + ‖z‖) ^ 2 ≤ 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - ‖z‖)]
      have h3 : ‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖y‖ + ‖z‖ := by nlinarith [norm_nonneg y, norm_nonneg z]
      linarith
    dsimp only [K_cone_w]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, mul_one, Real.rpow_one]
    rw [show K₀ * Real.exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2)) - K₀ =
        K₀ * (Real.exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2)) - 1) by ring,
      abs_mul, abs_of_pos hK₀_pos]
    calc K₀ * |Real.exp (-(‖y - z‖ ^ 2) / (4 * c₀ ^ 2)) - 1|
        ≤ K₀ * (‖y - z‖ ^ 2 / (4 * c₀ ^ 2)) := mul_le_mul_of_nonneg_left hE_sub hK₀_pos.le
      _ ≤ K₀ * (2 * (‖y‖ + ‖z‖) / (4 * c₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by positivity)) hK₀_pos.le
      _ = (K₀ / (2 * c₀ ^ 2)) * (‖y‖ + ‖z‖) := by ring
  refine ⟨{
    Θ_loc := 2
    hΘ_loc := two_pos
    ρ_x := ρ₀
    c_x := c₀
    hρ_x := hρ₀
    hc_x := hc₀
    C := ⊤
    hC_apex := fun r hr => ⟨0, trivial, by simpa using hr⟩
    ω₀ := ω₀
    hω₀_norm := hω₀_norm
    hω₀_ray := fun _ _ => trivial
    K_rescaled := fun _ y z => K_cone_w y z
    hK_diag := fun t ht => by
      dsimp only [K_cone_w, K₀]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      unfold coneHeatKernel
      have hb : 0 < 4 * Real.pi * c₀ ^ 2 := by positivity
      rw [mul_one, Real.mul_rpow hb.le ht.le]
      have h1 : (4 * Real.pi * c₀ ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
      have h2 : t ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have h3 : ρ₀ ≠ 0 := hρ₀.ne'
      field_simp
    hK_rescaled_cont := fun _ _ _ => Filter.Eventually.of_forall fun _ => hcont.continuousOn
    K_cone_2 := K_cone_w
    hK_cone_cont := hcont.continuousOn
    hsemigroup := fun _ _ _ => tendsto_const_nhds
    C_H := K₀ / (2 * c₀ ^ 2)
    α_H := 1
    r_H := 1
    hC_H := by positivity
    hα_H := one_pos
    hr_H := one_pos
    hholder_rescaled := fun U _ hU => Filter.Eventually.of_forall fun _ y hy z hz =>
      hholder y (hU hy).2 z (hU hz).2
    hholder_cone := fun y hy z hz => hholder y hy.2 z hz.2
    μ_ang := fun _ => 0
    hμ_zero := rfl
    hμ_nonneg := fun _ _ => le_rfl
    hμ_pos := fun h2 => by omega
    φ_sq := fun m => if m = 0 ∨ m = 1 then (2 : ℝ)⁻¹ else 0
    hφ_zero := by simp
    hφ_nonneg := fun m => by split_ifs <;> positivity
    hcone_expansion := fun r hr => by
      have htsum : (∑' m : ℕ, (if m = 0 ∨ m = 1 then (2 : ℝ)⁻¹ else 0) *
            coneModeKernel 1 ρ₀ c₀ (coneBesselIndex 1 m 0) r) =
          (2 : ℝ)⁻¹ * coneModeKernel 1 ρ₀ c₀ (-(1 / 2 : ℝ)) r +
          (2 : ℝ)⁻¹ * coneModeKernel 1 ρ₀ c₀ (1 / 2 : ℝ) r := by
        rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
        · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          have hzero : coneBesselIndex 1 0 0 = -(1 / 2 : ℝ) := by norm_num [coneBesselIndex]
          have hone : coneBesselIndex 1 1 0 = (1 / 2 : ℝ) := by
            simp only [coneBesselIndex, one_ne_zero, ↓reduceIte, zero_add, Real.sqrt_sq_eq_abs]
            norm_num
          simp [hzero, hone]
        · intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [hm.1, hm.2]
      rw [htsum]
      dsimp only [K_cone_w]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      rw [hK₀_eq]
      set a : ℝ := r ^ 2 / (2 * c₀ ^ 2)
      have ha : 0 < a := by positivity
      unfold coneModeKernel
      have hr1 : r ^ (2 - ((1 : ℕ) : ℝ)) = r := by norm_num
      rw [hr1]
      have hcombine : (2 : ℝ)⁻¹ * ((1 / ρ₀) * (r / (2 * c₀ ^ 2)) * Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
            besselI (-(1 / 2 : ℝ)) (r ^ 2 / (2 * c₀ ^ 2))) +
          (2 : ℝ)⁻¹ * ((1 / ρ₀) * (r / (2 * c₀ ^ 2)) * Real.exp (-(r ^ 2) / (2 * c₀ ^ 2)) *
            besselI (1 / 2 : ℝ) (r ^ 2 / (2 * c₀ ^ 2))) =
          (2 : ℝ)⁻¹ * (1 / ρ₀) * (r / (2 * c₀ ^ 2)) * Real.exp (-a) *
            (besselI (-(1 / 2 : ℝ)) a + besselI (1 / 2 : ℝ) a) := by
        dsimp only [a]; rw [neg_div]; ring
      rw [hcombine, besselI_neg_half_add_pos_half ha]
      have hsq_a : Real.sqrt (2 / (Real.pi * a)) = (2 * c₀) / (r * Real.sqrt Real.pi) := by
        dsimp only [a]
        have heq : 2 / (Real.pi * (r ^ 2 / (2 * c₀ ^ 2))) = ((2 * c₀) / r) ^ 2 / Real.pi := by
          field_simp
        rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), div_div]
      rw [hsq_a, Real.exp_neg]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
      field_simp
    hcone_summable := ⟨1, one_pos, summable_of_ne_finset_zero (s := {0, 1}) fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [hm.1, hm.2]⟩
  }, rfl, rfl, rfl, rfl, by simp⟩

/-! ### Concrete 1D Half-Space Compiled Witness for `GrisvardHalfSpaceTraceData` & `WilcoxYafaevFootprintData` -/

/-- Linear isometry `Euc 1 ≃ₗᵢ[ℝ] ℝ` given by evaluation at coordinate `0`. -/
private noncomputable def euc1EquivReal : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  left_inv x := by
    ext i
    fin_cases i; simp [EuclideanSpace.single]
  right_inv t := by simp [EuclideanSpace.single]
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma euc1EquivReal_apply (x : Euc 1) : euc1EquivReal x = x 0 := rfl

private lemma euc1_norm_eq_abs (x : Euc 1) : ‖x‖ = |x 0| := by
  have h := euc1EquivReal.norm_map x
  rw [euc1EquivReal_apply, Real.norm_eq_abs] at h
  exact h.symm

private lemma integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousWithinAt (fun s : ℝ => -(a⁻¹) * Real.exp (-a * s)) (Ici (0 : ℝ)) 0 :=
    (by fun_prop : Continuous fun s : ℝ => -(a⁻¹) * Real.exp (-a * s)).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ => -(a⁻¹) * Real.exp (-a * s)) (Real.exp (-a * t)) t := fun t _ => by
    have h1 := ((hasDerivAt_id t).const_mul (-a)).exp.const_mul (-(a⁻¹))
    exact h1.congr_deriv (by dsimp only [id_eq]; have ha0 := ha.ne'; field_simp)
  have htend : Tendsto (fun s : ℝ => -(a⁻¹) * Real.exp (-a * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -a * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(a⁻¹))
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t _ => Real.exp_nonneg _) htend

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => -(a⁻¹) * Real.exp (-a * s)) (Real.exp (-a * t)) t := fun t _ => by
    have h1 := ((hasDerivAt_id t).const_mul (-a)).exp.const_mul (-(a⁻¹))
    exact h1.congr_deriv (by dsimp only [id_eq]; have ha0 := ha.ne'; field_simp)
  have htend : Tendsto (fun s : ℝ => -(a⁻¹) * Real.exp (-a * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -a * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(a⁻¹))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_exp_neg_mul ha) htend
  simpa using hval

private lemma integrableOn_Ioi_lorentz_half {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun ω : ℝ => η / (η ^ 2 + ω ^ 2)) (Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousWithinAt (fun s : ℝ => Real.arctan (s / η)) (Ici (0 : ℝ)) 0 :=
    (by fun_prop : Continuous fun s : ℝ => Real.arctan (s / η)).continuousWithinAt
  have hderiv : ∀ ω ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.arctan (s / η)) (η / (η ^ 2 + ω ^ 2)) ω := fun ω _ => by
    have h1 := ((hasDerivAt_id ω).div_const η).arctan
    exact h1.congr_deriv (by
      dsimp only [id_eq]
      have hη0 : η ≠ 0 := hη.ne'
      have hden : η ^ 2 + ω ^ 2 ≠ 0 := by positivity
      field_simp)
  have htend : Tendsto (fun s : ℝ => Real.arctan (s / η)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.atTop_div_const hη tendsto_id)
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun ω _ => by positivity) htend

private lemma integral_Ioi_lorentz_half {η : ℝ} (hη : 0 < η) :
    ∫ ω in Ioi (0 : ℝ), η / (η ^ 2 + ω ^ 2) = Real.pi / 2 := by
  have hderiv : ∀ ω ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.arctan (s / η)) (η / (η ^ 2 + ω ^ 2)) ω := fun ω _ => by
    have h1 := ((hasDerivAt_id ω).div_const η).arctan
    exact h1.congr_deriv (by
      dsimp only [id_eq]
      have hη0 : η ≠ 0 := hη.ne'
      have hden : η ^ 2 + ω ^ 2 ≠ 0 := by positivity
      field_simp)
  have htend : Tendsto (fun s : ℝ => Real.arctan (s / η)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.atTop_div_const hη tendsto_id)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_lorentz_half hη) htend
  simpa using hval

private lemma memLp_exp_halfSpace0 {lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : Euc 1 => Real.exp (-lam * x 0)) 2
      (volume.restrict (halfSpace 0 : Set (Euc 1))) := by
  let e : Euc 1 ≃ᵐ ℝ := euc1EquivReal.toHomeomorph.toMeasurableEquiv
  have hpre : euc1EquivReal ⁻¹' Ioi (0 : ℝ) = (halfSpace 0 : Set (Euc 1)) := by
    ext x; simp [halfSpace, euc1EquivReal_apply]
  have hmp : MeasurePreserving e (volume.restrict (halfSpace 0 : Set (Euc 1)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    change MeasurePreserving euc1EquivReal _ _
    rw [← hpre]
    exact (LinearIsometryEquiv.measurePreserving euc1EquivReal).restrict_preimage measurableSet_Ioi
  have hmem_R : MemLp (fun t : ℝ => Real.exp (-lam * t)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2 ?_
    exact (integrableOn_Ioi_exp_neg_mul (by positivity : 0 < 2 * lam)).congr_fun (fun t _ => by
      dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring) measurableSet_Ioi
  exact hmem_R.comp_measurePreserving hmp

private lemma memLp_exp_grad_halfSpace0 {η : ℝ} (hη : 0 < η) :
    MemLp (fun x : Euc 1 => (-η * Real.exp (-η * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 2
      (volume.restrict (halfSpace 0 : Set (Euc 1))) := by
  have h1 : MemLp (fun x : Euc 1 => -η * Real.exp (-η * x 0)) 2
      (volume.restrict (halfSpace 0 : Set (Euc 1))) := (memLp_exp_halfSpace0 hη).const_mul (-η)
  have h2 : MemLp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∘ fun x : Euc 1 => -η * Real.exp (-η * x 0)) 2
      (volume.restrict (halfSpace 0 : Set (Euc 1))) :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp_memLp' h1
  exact h2.ae_eq (Filter.Eventually.of_forall fun x => by simp [Function.comp])

/-- Explicit exponential element `x ↦ e^{-η x₀}` in `H1Space (halfSpace 0)` with weak derivative
`-η e^{-η x₀} • e₀`. -/
private noncomputable def expH1HalfSpace0 {η : ℝ} (hη : 0 < η) : H1Space (halfSpace 0) :=
  let v : Lp ℝ 2 (volume.restrict (halfSpace 0 : Set (Euc 1))) :=
    (memLp_exp_halfSpace0 hη).toLp (fun x => Real.exp (-η * x 0))
  let g : Lp (Euc 1) 2 (volume.restrict (halfSpace 0 : Set (Euc 1))) :=
    (memLp_exp_grad_halfSpace0 hη).toLp
      (fun x => (-η * Real.exp (-η * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  ⟨WithLp.toLp 2 (v, g), by
    intro φ hφ hcs hsub i
    fin_cases i
    have hL : ∫ x in (halfSpace 0 : Set (Euc 1)),
          v x * fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        ∫ x in (halfSpace 0 : Set (Euc 1)),
          Real.exp (-η * x 0) * fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_exp_halfSpace0 hη).coeFn_toLp] with x hx; exact congrArg (· * _) hx
    have hR : ∫ x in (halfSpace 0 : Set (Euc 1)), g x 0 * φ x =
        ∫ x in (halfSpace 0 : Set (Euc 1)), (-η * Real.exp (-η * x 0)) * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_exp_grad_halfSpace0 hη).coeFn_toLp] with x hx
      have hgx : g x = (-η * Real.exp (-η * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := hx
      rw [hgx]; simp [EuclideanSpace.single]
    change (∫ x in (halfSpace 0 : Set (Euc 1)),
        v x * fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
      -(∫ x in (halfSpace 0 : Set (Euc 1)), g x 0 * φ x)
    rw [hL, hR]
    let e : Euc 1 ≃ᵐ ℝ := euc1EquivReal.toHomeomorph.toMeasurableEquiv
    have hpre : euc1EquivReal ⁻¹' Ioi (0 : ℝ) = (halfSpace 0 : Set (Euc 1)) := by
      ext x; simp [halfSpace, euc1EquivReal_apply]
    have hmp : MeasurePreserving e (volume.restrict (halfSpace 0 : Set (Euc 1)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      change MeasurePreserving euc1EquivReal _ _
      rw [← hpre]
      exact (LinearIsometryEquiv.measurePreserving euc1EquivReal).restrict_preimage measurableSet_Ioi
    let ψ : ℝ → ℝ := fun t => φ (euc1EquivReal.symm t)
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
        (fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) t := fun t => by
      have hline : HasDerivAt (fun s : ℝ => euc1EquivReal.symm s)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => euc1EquivReal.symm s) (euc1EquivReal.symm 1) t :=
          (euc1EquivReal.symm.toContinuousLinearMap.hasFDerivAt (x := t)).hasDerivAt
        have h2 : euc1EquivReal.symm 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          change (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = _
          simp
        exact h2 ▸ h1
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
    have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s => Real.exp (-η * s) * ψ s)
        (Real.exp (-η * t) * fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
          (-η * Real.exp (-η * t)) * ψ t) t := fun t _ => by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-η * s)) (Real.exp (-η * t) * (-η)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-η)).exp
      have hm := he.mul (hψ_deriv t)
      convert hm using 1; ring
    have hψ_0 : ψ 0 = 0 := by
      have h0not : euc1EquivReal.symm 0 ∉ (halfSpace 0 : Set (Euc 1)) := by
        simp [halfSpace, euc1EquivReal]
      have hnot_ts : euc1EquivReal.symm 0 ∉ tsupport φ := fun hmem => h0not (hsub hmem)
      change φ (euc1EquivReal.symm 0) = 0
      exact image_eq_zero_of_notMem_tsupport hnot_ts
    have hψ_cs : HasCompactSupport ψ :=
      hcs.comp_homeomorph euc1EquivReal.symm.toHomeomorph
    have hF_tend : Tendsto (fun s : ℝ => Real.exp (-η * s) * ψ s) atTop (𝓝 0) := by
      obtain ⟨R, hR⟩ := hψ_cs.isBounded.subset_closedBall (0 : ℝ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R] with s hs
      have hnot : s ∉ tsupport ψ := fun hmem => by
        have hb : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have : s ≤ R := (le_abs_self s).trans (by simpa [Real.norm_eq_abs] using hb)
        linarith
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have hint1 : IntegrableOn (fun t : ℝ =>
        Real.exp (-η * t) * fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
        (Ioi (0 : ℝ)) volume := by
      have hcont : Continuous (fun t : ℝ =>
          Real.exp (-η * t) * fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-η * t)).mul
          (((hφ.continuous_fderiv (by simp)).comp euc1EquivReal.symm.continuous).clm_apply continuous_const)
      have hcs1 : HasCompactSupport (fun t : ℝ =>
          Real.exp (-η * t) * fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
        ((hasCompactSupport_fderiv_apply hcs (0 : Fin 1)).comp_homeomorph
          euc1EquivReal.symm.toHomeomorph).mul_left
      exact (hcont.integrable_of_hasCompactSupport hcs1).integrableOn
    have hint2 : IntegrableOn (fun t : ℝ => (-η * Real.exp (-η * t)) * ψ t) (Ioi (0 : ℝ)) volume := by
      have hcont : Continuous (fun t : ℝ => (-η * Real.exp (-η * t)) * ψ t) :=
        (by fun_prop : Continuous fun t : ℝ => -η * Real.exp (-η * t)).mul
          (hφ.continuous.comp euc1EquivReal.symm.continuous)
      exact (hcont.integrable_of_hasCompactSupport hψ_cs.mul_left).integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (hint1.add hint2) hF_tend
    rw [hψ_0, mul_zero, sub_zero, integral_add hint1 hint2] at hftc
    have hcomp1 := hmp.integral_comp' (g := fun t : ℝ =>
      Real.exp (-η * t) * fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    have hcomp2 := hmp.integral_comp' (g := fun t : ℝ => (-η * Real.exp (-η * t)) * ψ t)
    have h1eq : ∫ x in (halfSpace 0 : Set (Euc 1)),
          Real.exp (-η * x 0) * fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-η * t) * fderiv ℝ φ (euc1EquivReal.symm t) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [← hcomp1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hsym : euc1EquivReal.symm (e x) = x := euc1EquivReal.symm_apply_apply x
      have hex : e x = x 0 := rfl
      rw [hsym, hex]
    have h2eq : ∫ x in (halfSpace 0 : Set (Euc 1)), (-η * Real.exp (-η * x 0)) * φ x =
        ∫ t in Ioi (0 : ℝ), (-η * Real.exp (-η * t)) * ψ t := by
      rw [← hcomp2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [ψ]
      have hsym : euc1EquivReal.symm (e x) = x := euc1EquivReal.symm_apply_apply x
      have hex : e x = x 0 := rfl
      rw [hsym, hex]
    rw [h1eq, h2eq]
    linarith⟩

private lemma expH1HalfSpace0_val_ae {η : ℝ} (hη : 0 < η) :
    ∀ᵐ x ∂volume.restrict (halfSpace 0 : Set (Euc 1)),
      H1Space.valCLM (halfSpace 0) (expH1HalfSpace0 hη) x = Real.exp (-η * x 0) :=
  (memLp_exp_halfSpace0 hη).coeFn_toLp

private lemma expH1HalfSpace0_grad_ae {η : ℝ} (hη : 0 < η) :
    ∀ᵐ x ∂volume.restrict (halfSpace 0 : Set (Euc 1)),
      H1Space.gradCLM (halfSpace 0) (expH1HalfSpace0 hη) x =
        (-η * Real.exp (-η * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  (memLp_exp_grad_halfSpace0 hη).coeFn_toLp

/-- Boundary trace functional `traceLamHalfSpace0 lam u = ∫_{(0,∞)} e^{-lam t} (lam u(t) - u'(t)) dt` on
`H1Space (halfSpace 0)`. -/
private noncomputable def traceLamHalfSpace0 (lam : ℝ) (u : H1Space (halfSpace 0)) : ℝ :=
  ∫ x in (halfSpace 0 : Set (Euc 1)),
    Real.exp (-lam * x 0) * (lam * H1Space.valCLM (halfSpace 0) u x -
      H1Space.gradCLM (halfSpace 0) u x 0)

/-- Key invariance: `traceLamHalfSpace0 lam u = traceLamHalfSpace0 1 u` for all `lam > 0` and
all `u ∈ H1Space (halfSpace 0)` (proved by smooth cutoff approximation near `0` and `∞` + DCT). -/
private lemma traceLamHalfSpace0_eq_one {lam : ℝ} (hlam : 0 < lam) (u : H1Space (halfSpace 0)) :
    traceLamHalfSpace0 lam u = traceLamHalfSpace0 1 u := by
  let D : Opens (Euc 1) := halfSpace 0
  let μ := volume.restrict (D : Set (Euc 1))
  let φ : Euc 1 → ℝ := fun x => Real.exp (-(x 0)) - Real.exp (-lam * x 0)
  let φ' : Euc 1 → ℝ := fun x => -Real.exp (-(x 0)) + lam * Real.exp (-lam * x 0)
  have hexp1 : MemLp (fun x : Euc 1 => Real.exp (-(x 0))) 2 μ := by
    have h := memLp_exp_halfSpace0 one_pos
    simpa [neg_one_mul] using h
  have hφ_mem : MemLp φ 2 μ := hexp1.sub (memLp_exp_halfSpace0 hlam)
  have hφ'_mem : MemLp φ' 2 μ :=
    hexp1.neg.add ((memLp_exp_halfSpace0 hlam).const_mul lam)
  have hu_mem : MemLp (H1Space.valCLM D u) 2 μ := Lp.memLp (H1Space.valCLM D u)
  have hg_mem : MemLp (fun x => H1Space.gradCLM D u x 0) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (Lp.memLp (H1Space.gradCLM D u))
  have hdiff_eq : traceLamHalfSpace0 lam u - traceLamHalfSpace0 1 u =
      ∫ x in (D : Set (Euc 1)), (H1Space.valCLM D u x * φ' x + H1Space.gradCLM D u x 0 * φ x) := by
    unfold traceLamHalfSpace0
    have hint1 : Integrable (fun x => Real.exp (-lam * x 0) *
        (lam * H1Space.valCLM D u x - H1Space.gradCLM D u x 0)) μ := by
      have ha := (memLp_exp_halfSpace0 hlam).integrable_mul (hu_mem.const_mul lam)
      have hb := (memLp_exp_halfSpace0 hlam).integrable_mul hg_mem
      exact (ha.sub hb).congr (Filter.Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hint2 : Integrable (fun x => Real.exp (-1 * x 0) *
        (1 * H1Space.valCLM D u x - H1Space.gradCLM D u x 0)) μ := by
      have ha := (memLp_exp_halfSpace0 one_pos).integrable_mul (hu_mem.const_mul 1)
      have hb := (memLp_exp_halfSpace0 one_pos).integrable_mul hg_mem
      exact (ha.sub hb).congr (Filter.Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [φ, φ']; simp only [neg_one_mul, one_mul]; ring
  -- Choose 1D smooth bump function `b0` on `ℝ` with `rIn = 1/2`, `rOut = 1`
  let b0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0_cd : ContDiff ℝ (⊤ : ℕ∞) (b0 : ℝ → ℝ) := b0.contDiff
  obtain ⟨Mb0, hMb0⟩ := (hb0_cd.continuous_deriv (by simp)).norm.bounded_above_of_compact_support
    ((b0.hasCompactSupport).deriv).norm
  set Mb : ℝ := max Mb0 0
  have hMb_nn : 0 ≤ Mb := le_max_right _ _
  have hMb_bd : ∀ s : ℝ, |deriv (b0 : ℝ → ℝ) s| ≤ Mb := fun s =>
    le_trans (by simpa [Real.norm_eq_abs] using hMb0 s) (le_max_left _ _)
  let χ_lo : ℕ → ℝ → ℝ := fun n t => if 0 < t then 1 - b0 (((n : ℝ) + 1) * t) else 0
  let χ_hi : ℕ → ℝ → ℝ := fun n t => b0 (t / (2 * ((n : ℝ) + 1)))
  let ψ_n : ℕ → Euc 1 → ℝ := fun n x => χ_lo n (x 0) * χ_hi n (x 0) * φ x
  have hχlo_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ_lo n) := fun n => by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t < 1 / (2 * ((n : ℝ) + 1))
    · have h0 : χ_lo n =ᶠ[𝓝 t] 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        dsimp only [χ_lo]; rw [Pi.zero_apply]
        by_cases hs0 : 0 < s
        · rw [ite_eq_left hs0]
          have hle : ((n : ℝ) + 1) * s ≤ 1 / 2 := by
            have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hmul := mul_lt_mul_of_pos_left (Set.mem_Iio.1 hs) hn
            have hcancel : ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by field_simp
            linarith
          have hb1 : b0 (((n : ℝ) + 1) * s) = 1 := b0.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
            exact hle)
          rw [hb1, sub_self]
        · rw [ite_eq_right hs0]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · have htpos : 0 < t := lt_of_lt_of_le (by positivity) (not_lt.1 ht)
      have heq : χ_lo n =ᶠ[𝓝 t] fun s => 1 - b0 (((n : ℝ) + 1) * s) := by
        filter_upwards [Ioi_mem_nhds htpos] with s hs
        dsimp only [χ_lo]; rw [ite_eq_left (Set.mem_Ioi.1 hs)]
      exact (contDiff_const.sub (hb0_cd.comp (contDiff_const.mul contDiff_id))).contDiffAt.congr_of_eventuallyEq heq
  have hψn_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ_n n) := fun n => by
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 1 => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 1 => χ_lo n (x 0)) := (hχlo_cd n).comp hp
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 1 => χ_hi n (x 0)) :=
      (hb0_cd.comp (contDiff_id.div_const _)).comp hp
    have h3 : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (Real.contDiff_exp.comp hp.neg).sub (Real.contDiff_exp.comp (contDiff_const.mul hp))
    exact (h1.mul h2).mul h3
  have hψn_cs : ∀ n, HasCompactSupport (ψ_n n) := fun n => by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Euc 1) (2 * ((n : ℝ) + 1))) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hgt' : 2 * ((n : ℝ) + 1) < |x 0| := by
      have : ‖x‖ = |x 0| := euc1_norm_eq_abs x
      linarith [not_le.1 hgt]
    have hb0 : χ_hi n (x 0) = 0 := b0.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      exact (one_le_div (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))).2 hgt'.le)
    exact hx (by simp [ψ_n, hb0])
  have hψn_sub : ∀ n, tsupport (ψ_n n) ⊆ (D : Set (Euc 1)) := fun n => by
    have hcl : IsClosed {x : Euc 1 | 1 / (2 * ((n : ℝ) + 1)) ≤ x 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx =>
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1))) hx
    by_contra hlt
    have hlt' : x 0 < 1 / (2 * ((n : ℝ) + 1)) := not_le.1 hlt
    have hlo0 : χ_lo n (x 0) = 0 := by
      dsimp only [χ_lo]
      by_cases hx0 : 0 < x 0
      · rw [ite_eq_left hx0]
        have hle : ((n : ℝ) + 1) * x 0 ≤ 1 / 2 := by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hmul := mul_lt_mul_of_pos_left hlt' hn
          have hcancel : ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by field_simp
          linarith
        have hb1 : b0 (((n : ℝ) + 1) * x 0) = 1 := b0.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
          exact hle)
        rw [hb1, sub_self]
      · rw [ite_eq_right hx0]
    exact hx (by simp [ψ_n, hlo0])
  -- Weak gradient identity for each `ψ_n n`
  have hwg_n : ∀ n, ∫ x in (D : Set (Euc 1)),
      (H1Space.valCLM D u x * fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        H1Space.gradCLM D u x 0 * ψ_n n x) = 0 := fun n => by
    have hw : ∫ x in (D : Set (Euc 1)),
          H1Space.valCLM D u x * fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        - ∫ x in (D : Set (Euc 1)), H1Space.gradCLM D u x 0 * ψ_n n x :=
      u.2 (ψ_n n) (hψn_cd n) (hψn_cs n) (hψn_sub n) 0
    have hd_mem : MemLp (fun x => fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 2 μ :=
      ((((hψn_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply (hψn_cs n) 0)).restrict _
    have hp_mem : MemLp (ψ_n n) 2 μ :=
      (((hψn_cd n).continuous).memLp_of_hasCompactSupport (hψn_cs n)).restrict _
    have hint1 : Integrable (fun x => H1Space.valCLM D u x *
        fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) μ :=
      hu_mem.integrable_mul hd_mem
    have hint2 : Integrable (fun x => H1Space.gradCLM D u x 0 * ψ_n n x) μ :=
      hg_mem.integrable_mul hp_mem
    rw [integral_add hint1 hint2, hw]
    ring
  -- Compute derivative of `ψ_n n` on `D = {x 0 > 0}`
  have hderiv_ψn : ∀ n (x : Euc 1), 0 < x 0 →
      fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        χ_lo n (x 0) * χ_hi n (x 0) * φ' x +
        (-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) * χ_hi n (x 0) * φ x +
        χ_lo n (x 0) * (deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1))) * φ x := by
    intro n x hx0
    have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) |>.const_add x
    have hfx : HasFDerivAt (ψ_n n) (fderiv ℝ (ψ_n n) x)
        (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      simpa [zero_smul, add_zero] using ((hψn_cd n).differentiable (by simp) x).hasFDerivAt
    have hcomp := hfx.comp_hasDerivAt 0 hline
    have hcoord : ∀ s : ℝ, (x + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = x 0 + s := fun s => by
      simp [EuclideanSpace.single]
    have hlo_d : HasDerivAt (fun s : ℝ => χ_lo n (x 0 + s))
        (-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) 0 := by
      have hev : (fun s : ℝ => χ_lo n (x 0 + s)) =ᶠ[𝓝 (0 : ℝ)]
          fun s => 1 - b0 (((n : ℝ) + 1) * (x 0 + s)) := by
        have hmem : Ioi (-(x 0)) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by linarith)
        filter_upwards [hmem] with s hs
        have hpos : 0 < x 0 + s := by linarith [Set.mem_Ioi.1 hs]
        dsimp only [χ_lo]; rw [ite_eq_left hpos]
      have hd1 : HasDerivAt (fun s : ℝ => 1 - b0 (((n : ℝ) + 1) * (x 0 + s)))
          (-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => ((n : ℝ) + 1) * (x 0 + s)) ((n : ℝ) + 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul ((n : ℝ) + 1)
        have hb : HasDerivAt (fun s : ℝ => b0 (((n : ℝ) + 1) * (x 0 + s)))
            (deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * (x 0 + 0)) * ((n : ℝ) + 1)) 0 :=
          (hb0_cd.differentiable (by simp) _).hasDerivAt.comp 0 hlin
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hb).congr_deriv (by rw [add_zero]; ring)
      exact hd1.congr_of_eventuallyEq hev
    have hhi_d : HasDerivAt (fun s : ℝ => χ_hi n (x 0 + s))
        (deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1))) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => (x 0 + s) / (2 * ((n : ℝ) + 1)))
          (1 / (2 * ((n : ℝ) + 1))) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).div_const (2 * ((n : ℝ) + 1))
      have hb : HasDerivAt (fun s : ℝ => b0 ((x 0 + s) / (2 * ((n : ℝ) + 1))))
          (deriv (b0 : ℝ → ℝ) ((x 0 + 0) / (2 * ((n : ℝ) + 1))) * (1 / (2 * ((n : ℝ) + 1)))) 0 :=
        (hb0_cd.differentiable (by simp) _).hasDerivAt.comp 0 hlin
      exact hb.congr_deriv (by rw [add_zero]; ring)
    have hφ_d : HasDerivAt (fun s : ℝ => Real.exp (-(x 0 + s)) - Real.exp (-lam * (x 0 + s))) (φ' x) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(x 0 + s))) (Real.exp (-(x 0)) * (-1)) 0 := by
        simpa [add_zero] using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).neg).exp
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-lam * (x 0 + s)))
          (Real.exp (-lam * x 0) * (-lam)) 0 := by
        simpa [add_zero] using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (-lam)).exp
      exact (h1.sub h2).congr_deriv (by dsimp only [φ']; ring)
    have hprod := (hlo_d.mul hhi_d).mul hφ_d
    have hfun : (ψ_n n ∘ fun s : ℝ => x + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        fun s : ℝ => (χ_lo n (x 0 + s) * χ_hi n (x 0 + s)) *
          (Real.exp (-(x 0 + s)) - Real.exp (-lam * (x 0 + s))) := by
      ext s; simp [Function.comp, ψ_n, φ, hcoord s]
    rw [hfun] at hcomp
    have heq := hcomp.unique hprod
    simp only [Pi.mul_apply, add_zero] at heq
    rw [heq]; dsimp only [φ]; ring
  -- Helper bound: for `0 ≤ t`, `|e^{-t} - e^{-lam t}| ≤ (1 + lam) * t`
  have hφ_lin : ∀ t : ℝ, 0 ≤ t → |Real.exp (-t) - Real.exp (-lam * t)| ≤ (1 + lam) * t := by
    intro t ht
    have h1 : |Real.exp (-t) - 1| ≤ t := by
      rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 (by linarith)))]
      linarith [Real.add_one_le_exp (-t)]
    have h2 : |Real.exp (-lam * t) - 1| ≤ lam * t := by
      rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 (by nlinarith)))]
      linarith [Real.add_one_le_exp (-lam * t)]
    calc |Real.exp (-t) - Real.exp (-lam * t)|
        = |(Real.exp (-t) - 1) - (Real.exp (-lam * t) - 1)| := by ring_nf
      _ ≤ |Real.exp (-t) - 1| + |Real.exp (-lam * t) - 1| := abs_sub _ _
      _ ≤ t + lam * t := add_le_add h1 h2
      _ = (1 + lam) * t := by ring
  -- Show integral tends to `traceLamHalfSpace0 lam u - traceLamHalfSpace0 1 u` by DCT
  let Bnd : Euc 1 → ℝ := fun x =>
    ‖H1Space.valCLM D u x‖ * (‖φ' x‖ + Set.indicator (Metric.ball (0 : Euc 1) 1) (fun _ => Mb * (1 + lam)) x +
      Mb * ‖φ x‖) + ‖H1Space.gradCLM D u x 0‖ * ‖φ x‖
  have hBnd_int : Integrable Bnd μ := by
    have h1 : Integrable (fun x => ‖H1Space.valCLM D u x‖ * ‖φ' x‖) μ :=
      hu_mem.norm.integrable_mul hφ'_mem.norm
    have h2_mem : MemLp (Set.indicator (Metric.ball (0 : Euc 1) 1) (fun _ => Mb * (1 + lam))) 2 μ := by
      refine (memLp_two_iff_integrable_sq
        (aestronglyMeasurable_const.indicator measurableSet_ball)).2 ?_
      have hfin : μ (Metric.ball (0 : Euc 1) 1) ≠ ⊤ :=
        (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_ball_lt_top).ne
      have : IntegrableOn (fun _ : Euc 1 => (Mb * (1 + lam)) ^ 2) (Metric.ball (0 : Euc 1) 1) μ :=
        integrableOn_const (hs := hfin)
      refine ((integrable_indicator_iff measurableSet_ball).2 this).congr
        (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : Euc 1) 1 <;> simp [hx]
    have h2 : Integrable (fun x => ‖H1Space.valCLM D u x‖ *
        Set.indicator (Metric.ball (0 : Euc 1) 1) (fun _ => Mb * (1 + lam)) x) μ :=
      hu_mem.norm.integrable_mul h2_mem
    have h3 : Integrable (fun x => ‖H1Space.valCLM D u x‖ * (Mb * ‖φ x‖)) μ :=
      hu_mem.norm.integrable_mul (hφ_mem.norm.const_mul Mb)
    have h4 : Integrable (fun x => ‖H1Space.gradCLM D u x 0‖ * ‖φ x‖) μ :=
      hg_mem.norm.integrable_mul hφ_mem.norm
    exact (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun x => by
      dsimp only [Bnd]; simp only [Pi.add_apply]; ring)
  have htend : Tendsto (fun n => ∫ x in (D : Set (Euc 1)),
      (H1Space.valCLM D u x * fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        H1Space.gradCLM D u x 0 * ψ_n n x)) atTop
      (𝓝 (∫ x in (D : Set (Euc 1)), (H1Space.valCLM D u x * φ' x + H1Space.gradCLM D u x 0 * φ x))) := by
    refine tendsto_integral_of_dominated_convergence Bnd ?_ hBnd_int ?_ ?_
    · intro n
      have h1 : AEStronglyMeasurable
          (fun x => H1Space.valCLM D u x * fderiv ℝ (ψ_n n) x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) μ :=
        hu_mem.aestronglyMeasurable.mul
          ((((hψn_cd n).continuous_fderiv (by simp)).clm_apply
            (continuous_const (y := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).aestronglyMeasurable)
      have h2 : AEStronglyMeasurable (fun x => H1Space.gradCLM D u x 0 * ψ_n n x) μ :=
        hg_mem.aestronglyMeasurable.mul (hψn_cd n).continuous.aestronglyMeasurable
      exact h1.add h2
    · intro n
      rw [ae_restrict_iff' D.isOpen.measurableSet]
      refine Filter.Eventually.of_forall fun x hxD => ?_
      have hx0 : 0 < x 0 := hxD
      rw [hderiv_ψn n x hx0]
      have hlo01 : 0 ≤ χ_lo n (x 0) ∧ χ_lo n (x 0) ≤ 1 := by
        dsimp only [χ_lo]; rw [ite_eq_left hx0]
        exact ⟨sub_nonneg.2 b0.le_one, by linarith [b0.nonneg (x := ((n : ℝ) + 1) * x 0)]⟩
      have hhi01 : 0 ≤ χ_hi n (x 0) ∧ χ_hi n (x 0) ≤ 1 := ⟨b0.nonneg, b0.le_one⟩
      have hlo_abs : |χ_lo n (x 0)| ≤ 1 := by rw [abs_of_nonneg hlo01.1]; exact hlo01.2
      have hhi_abs : |χ_hi n (x 0)| ≤ 1 := by rw [abs_of_nonneg hhi01.1]; exact hhi01.2
      have hterm1 : ‖χ_lo n (x 0) * χ_hi n (x 0) * φ' x‖ ≤ ‖φ' x‖ := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |χ_lo n (x 0)| * |χ_hi n (x 0)| * ‖φ' x‖ ≤ 1 * 1 * ‖φ' x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hlo_abs hhi_abs (abs_nonneg _) zero_le_one) (norm_nonneg _)
          _ = ‖φ' x‖ := by ring
      have hterm2 : ‖(-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) * χ_hi n (x 0) * φ x‖ ≤
          Set.indicator (Metric.ball (0 : Euc 1) 1) (fun _ => Mb * (1 + lam)) x := by
        by_cases hlt1 : ((n : ℝ) + 1) * x 0 < 1
        · have hx_ball : x ∈ Metric.ball (0 : Euc 1) 1 := by
            rw [Metric.mem_ball, dist_zero_right]
            have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hnx : ‖x‖ = x 0 := by rw [euc1_norm_eq_abs, abs_of_pos hx0]
            rw [hnx]; nlinarith
          rw [Set.indicator_of_mem hx_ball]
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          calc ((n : ℝ) + 1) * |deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)| * |χ_hi n (x 0)| * |φ x|
              ≤ ((n : ℝ) + 1) * Mb * 1 * ((1 + lam) * x 0) := by
                have hA : ((n : ℝ) + 1) * |deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)| ≤ ((n : ℝ) + 1) * Mb :=
                  mul_le_mul_of_nonneg_left (hMb_bd _) (by positivity)
                have hB : ((n : ℝ) + 1) * |deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)| * |χ_hi n (x 0)| ≤
                    ((n : ℝ) + 1) * Mb * 1 :=
                  mul_le_mul hA hhi_abs (abs_nonneg _) (by positivity)
                exact mul_le_mul hB (hφ_lin (x 0) hx0.le) (abs_nonneg _) (by positivity)
            _ = Mb * (1 + lam) * (((n : ℝ) + 1) * x 0) := by ring
            _ ≤ Mb * (1 + lam) * 1 := mul_le_mul_of_nonneg_left hlt1.le (by positivity)
            _ = Mb * (1 + lam) := mul_one _
        · have hd0 : deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0) = 0 := by
            have hge : 1 ≤ ((n : ℝ) + 1) * x 0 := not_lt.1 hlt1
            by_cases heq1 : 1 < ((n : ℝ) + 1) * x 0
            · have h0 : (b0 : ℝ → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1) * x 0)] 0 := by
                filter_upwards [Ioi_mem_nhds heq1] with s hs
                have hs1 : 1 < s := Set.mem_Ioi.1 hs
                exact b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hs1.le)
              simpa using h0.deriv_eq
            · have h1 : ((n : ℝ) + 1) * x 0 = 1 := le_antisymm (not_lt.1 heq1) hge
              have hlim : Tendsto (fun s : ℝ => deriv (b0 : ℝ → ℝ) s) (𝓝[>] 1) (𝓝 0) := by
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [self_mem_nhdsWithin] with s hs
                have hs1 : 1 < s := hs
                have h0 : (b0 : ℝ → ℝ) =ᶠ[𝓝 s] 0 := by
                  filter_upwards [Ioi_mem_nhds hs1] with t ht
                  have ht1 : 1 < t := Set.mem_Ioi.1 ht
                  exact b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact ht1.le)
                exact (by simpa using h0.deriv_eq : deriv (b0 : ℝ → ℝ) s = 0).symm
              have hcont : Tendsto (fun s : ℝ => deriv (b0 : ℝ → ℝ) s) (𝓝[>] 1) (𝓝 (deriv (b0 : ℝ → ℝ) 1)) :=
                ((hb0_cd.continuous_deriv (by simp)).continuousAt (x := (1 : ℝ))).tendsto.mono_left
                  nhdsWithin_le_nhds
              rw [h1]
              exact tendsto_nhds_unique hcont hlim
          rw [hd0, mul_zero, zero_mul, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) x
      have hterm3 : ‖χ_lo n (x 0) * (deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) /
          (2 * ((n : ℝ) + 1))) * φ x‖ ≤ Mb * ‖φ x‖ := by
        rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))]
        have hden : 1 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : |deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1)))| / (2 * ((n : ℝ) + 1)) ≤ Mb := by
          calc |deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1)))| / (2 * ((n : ℝ) + 1))
              ≤ Mb / (2 * ((n : ℝ) + 1)) := div_le_div_of_nonneg_right (hMb_bd _) (by positivity)
            _ ≤ Mb / 1 := div_le_div_of_nonneg_left hMb_nn zero_lt_one hden
            _ = Mb := div_one _
        calc |χ_lo n (x 0)| * (|deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1)))| /
                (2 * ((n : ℝ) + 1))) * ‖φ x‖
            ≤ 1 * Mb * ‖φ x‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul hlo_abs hdiv (by positivity) zero_le_one) (norm_nonneg _)
          _ = Mb * ‖φ x‖ := by ring
      have hψ_bd : ‖ψ_n n x‖ ≤ ‖φ x‖ := by
        dsimp only [ψ_n]; rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |χ_lo n (x 0)| * |χ_hi n (x 0)| * ‖φ x‖ ≤ 1 * 1 * ‖φ x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hlo_abs hhi_abs (abs_nonneg _) zero_le_one) (norm_nonneg _)
          _ = ‖φ x‖ := by ring
      have htri : ‖χ_lo n (x 0) * χ_hi n (x 0) * φ' x +
            (-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) * χ_hi n (x 0) * φ x +
            χ_lo n (x 0) * (deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1))) * φ x‖ ≤
          ‖φ' x‖ + Set.indicator (Metric.ball (0 : Euc 1) 1) (fun _ => Mb * (1 + lam)) x + Mb * ‖φ x‖ := by
        have h12 := norm_add_le (χ_lo n (x 0) * χ_hi n (x 0) * φ' x)
          ((-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) * χ_hi n (x 0) * φ x)
        have h123 := norm_add_le
          (χ_lo n (x 0) * χ_hi n (x 0) * φ' x +
            (-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) * χ_hi n (x 0) * φ x)
          (χ_lo n (x 0) * (deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1))) * φ x)
        linarith
      have hsum_le := norm_add_le
        (H1Space.valCLM D u x * (χ_lo n (x 0) * χ_hi n (x 0) * φ' x +
          (-((n : ℝ) + 1) * deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0)) * χ_hi n (x 0) * φ x +
          χ_lo n (x 0) * (deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) / (2 * ((n : ℝ) + 1))) * φ x))
        (H1Space.gradCLM D u x 0 * ψ_n n x)
      rw [norm_mul, norm_mul] at hsum_le
      have hm1 := mul_le_mul_of_nonneg_left htri (norm_nonneg (H1Space.valCLM D u x))
      have hm2 := mul_le_mul_of_nonneg_left hψ_bd (norm_nonneg (H1Space.gradCLM D u x 0))
      dsimp only [Bnd]
      linarith
    · rw [ae_restrict_iff' D.isOpen.measurableSet]
      refine Filter.Eventually.of_forall fun x hxD => ?_
      have hx0 : 0 < x 0 := hxD
      obtain ⟨N1, hN1⟩ := exists_nat_gt (x 0)⁻¹
      obtain ⟨N2, hN2⟩ := exists_nat_gt (x 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
      have hn1 : (N1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_trans (le_max_left _ _) hn)
      have hn2 : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
      have hgt1 : 1 < ((n : ℝ) + 1) * x 0 := by
        have h1 : (x 0)⁻¹ < (n : ℝ) + 1 := by linarith
        have h2 := mul_lt_mul_of_pos_right h1 hx0
        rwa [inv_mul_cancel₀ hx0.ne'] at h2
      have hlt_half : x 0 / (2 * ((n : ℝ) + 1)) < 1 / 2 := by
        have h1 : x 0 < (n : ℝ) + 1 := by linarith
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)) two_pos]
        linarith
      have hχlo1 : χ_lo n (x 0) = 1 := by
        dsimp only [χ_lo]; rw [ite_eq_left hx0]
        rw [b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hgt1.le),
          sub_zero]
      have hχhi1 : χ_hi n (x 0) = 1 := b0.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
        exact hlt_half.le)
      have hdlo0 : deriv (b0 : ℝ → ℝ) (((n : ℝ) + 1) * x 0) = 0 := by
        have h0 : (b0 : ℝ → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1) * x 0)] 0 := by
          filter_upwards [Ioi_mem_nhds hgt1] with s hs
          have hs1 : 1 < s := Set.mem_Ioi.1 hs
          exact b0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact hs1.le)
        simpa using h0.deriv_eq
      have hdhi0 : deriv (b0 : ℝ → ℝ) (x 0 / (2 * ((n : ℝ) + 1))) = 0 := by
        have h1 : (b0 : ℝ → ℝ) =ᶠ[𝓝 (x 0 / (2 * ((n : ℝ) + 1)))] 1 := by
          filter_upwards [Ioo_mem_nhds (by positivity : (0 : ℝ) < x 0 / (2 * ((n : ℝ) + 1))) hlt_half] with s hs
          exact b0.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hs.1.le]; exact hs.2.le)
        simpa using h1.deriv_eq
      rw [hderiv_ψn n x hx0, hχlo1, hχhi1, hdlo0, hdhi0]
      simp [ψ_n, hχlo1, hχhi1]
  have hzero : ∫ x in (D : Set (Euc 1)), (H1Space.valCLM D u x * φ' x + H1Space.gradCLM D u x 0 * φ x) = 0 :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (hwg_n n).symm)
  linarith

private lemma traceLamHalfSpace0_bound {lam : ℝ} (hlam : 0 < lam) (u : H1Space (halfSpace 0)) :
    (traceLamHalfSpace0 lam u) ^ 2 ≤
      lam * ‖H1Space.valCLM (halfSpace 0) u‖ ^ 2 + lam⁻¹ * ‖H1Space.gradCLM (halfSpace 0) u‖ ^ 2 := by
  let D : Opens (Euc 1) := halfSpace 0
  let μ := volume.restrict (D : Set (Euc 1))
  let e : Euc 1 ≃ᵐ ℝ := euc1EquivReal.toHomeomorph.toMeasurableEquiv
  have hpre : euc1EquivReal ⁻¹' Ioi (0 : ℝ) = (D : Set (Euc 1)) := by
    ext x; simp [D, halfSpace, euc1EquivReal_apply]
  have hmp : MeasurePreserving e μ (volume.restrict (Ioi (0 : ℝ))) := by
    change MeasurePreserving euc1EquivReal (volume.restrict (D : Set (Euc 1))) (volume.restrict (Ioi (0 : ℝ)))
    rw [← hpre]
    exact (LinearIsometryEquiv.measurePreserving euc1EquivReal).restrict_preimage measurableSet_Ioi
  let elp : Lp ℝ 2 μ := (memLp_exp_halfSpace0 hlam).toLp (fun x : Euc 1 => Real.exp (-lam * x 0))
  have help_sq : ‖elp‖ ^ 2 = (2 * lam)⁻¹ := by
    rw [l2_norm_sq_eq_integral_norm_sq]
    have hcongr : ∫ x in (D : Set (Euc 1)), ‖elp x‖ ^ 2 =
        ∫ x in (D : Set (Euc 1)), Real.exp (-(2 * lam) * x 0) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_exp_halfSpace0 hlam).coeFn_toLp] with x hx
      have hx' : elp x = Real.exp (-lam * x 0) := hx
      rw [hx', Real.norm_of_nonneg (Real.exp_nonneg _), sq, ← Real.exp_add]; congr 1; ring
    rw [hcongr]
    have hcomp := hmp.integral_comp' (g := fun t : ℝ => Real.exp (-(2 * lam) * t))
    have heq : ∫ x in (D : Set (Euc 1)), Real.exp (-(2 * lam) * x 0) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * lam) * t) := by rw [← hcomp]; rfl
    rw [heq, integral_Ioi_exp_neg_mul (by positivity)]
  let g0_mem := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (Lp.memLp (H1Space.gradCLM D u))
  let g0 : Lp ℝ 2 μ := g0_mem.toLp _
  have hg0_norm : ‖g0‖ ≤ ‖H1Space.gradCLM D u‖ := by
    have hsq1 : ‖g0‖ ^ 2 = ∫ x in (D : Set (Euc 1)), ‖H1Space.gradCLM D u x 0‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [g0_mem.coeFn_toLp] with x hx
      have hx' : g0 x = H1Space.gradCLM D u x 0 := hx
      rw [hx']
    have hsq2 : ‖H1Space.gradCLM D u‖ ^ 2 = ∫ x in (D : Set (Euc 1)), ‖H1Space.gradCLM D u x 0‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [euc1_norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg g0, norm_nonneg (H1Space.gradCLM D u), hsq1, hsq2]
  have hinner_eq : traceLamHalfSpace0 lam u =
      @inner ℝ _ _ elp (lam • H1Space.valCLM D u - g0) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_halfSpace0 hlam).coeFn_toLp,
      Lp.coeFn_sub (lam • H1Space.valCLM D u) g0,
      Lp.coeFn_smul lam (H1Space.valCLM D u),
      g0_mem.coeFn_toLp] with x hx1 hx2 hx3 hx4
    have hx1' : elp x = Real.exp (-lam * x 0) := hx1
    have hx4' : g0 x = H1Space.gradCLM D u x 0 := hx4
    simp only [RCLike.inner_apply, conj_trivial, hx2, Pi.sub_apply, hx3, Pi.smul_apply, smul_eq_mul]
    rw [hx1', hx4']; ring
  have hcs := abs_real_inner_le_norm elp (lam • H1Space.valCLM D u - g0)
  rw [← hinner_eq] at hcs
  have htri : ‖lam • H1Space.valCLM D u - g0‖ ≤
      lam * ‖H1Space.valCLM D u‖ + ‖H1Space.gradCLM D u‖ := by
    have h1 := norm_sub_le (lam • H1Space.valCLM D u) g0
    rw [norm_smul, Real.norm_of_nonneg hlam.le] at h1
    linarith
  have hsq_cs : (traceLamHalfSpace0 lam u) ^ 2 ≤
      ‖elp‖ ^ 2 * (lam * ‖H1Space.valCLM D u‖ + ‖H1Space.gradCLM D u‖) ^ 2 := by
    have h1 : |traceLamHalfSpace0 lam u| ≤
        ‖elp‖ * (lam * ‖H1Space.valCLM D u‖ + ‖H1Space.gradCLM D u‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left htri (norm_nonneg _))
    have h2 := mul_self_le_mul_self (abs_nonneg _) h1
    rw [← sq, sq_abs] at h2
    nlinarith
  rw [help_sq] at hsq_cs
  have h2ab : (lam * ‖H1Space.valCLM D u‖ + ‖H1Space.gradCLM D u‖) ^ 2 ≤
      2 * (lam ^ 2 * ‖H1Space.valCLM D u‖ ^ 2 + ‖H1Space.gradCLM D u‖ ^ 2) := by
    nlinarith [sq_nonneg (lam * ‖H1Space.valCLM D u‖ - ‖H1Space.gradCLM D u‖)]
  calc (traceLamHalfSpace0 lam u) ^ 2
      ≤ (2 * lam)⁻¹ * (2 * (lam ^ 2 * ‖H1Space.valCLM D u‖ ^ 2 + ‖H1Space.gradCLM D u‖ ^ 2)) :=
        hsq_cs.trans (mul_le_mul_of_nonneg_left h2ab (by positivity))
    _ = lam * ‖H1Space.valCLM D u‖ ^ 2 + lam⁻¹ * ‖H1Space.gradCLM D u‖ ^ 2 := by
        have hlam0 : lam ≠ 0 := hlam.ne'; field_simp

private noncomputable def trace0HalfSpace0 : H1Space (halfSpace 0) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := traceLamHalfSpace0 1
      map_add' := fun u v => by
        let D : Opens (Euc 1) := halfSpace 0
        let μ := volume.restrict (D : Set (Euc 1))
        unfold traceLamHalfSpace0
        have hint : ∀ w : H1Space D, Integrable (fun x => Real.exp (-1 * x 0) *
            (1 * H1Space.valCLM D w x - H1Space.gradCLM D w x 0)) μ := fun w => by
          have ha := (memLp_exp_halfSpace0 one_pos).integrable_mul ((Lp.memLp (H1Space.valCLM D w)).const_mul 1)
          have hb := (memLp_exp_halfSpace0 one_pos).integrable_mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (Lp.memLp (H1Space.gradCLM D w)))
          exact (ha.sub hb).congr (Filter.Eventually.of_forall fun x => by
            change Real.exp (-1 * x 0) * (1 * H1Space.valCLM D w x) -
              Real.exp (-1 * x 0) * H1Space.gradCLM D w x 0 = _
            ring)
        rw [← integral_add (hint u) (hint v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (H1Space.valCLM D u) (H1Space.valCLM D v),
          Lp.coeFn_add (H1Space.gradCLM D u) (H1Space.gradCLM D v)] with x hxv hxg
        change Real.exp (-1 * x 0) * (1 * (H1Space.valCLM D u + H1Space.valCLM D v) x -
          (H1Space.gradCLM D u + H1Space.gradCLM D v) x 0) = _
        rw [hxv, hxg, Pi.add_apply, Pi.add_apply, PiLp.add_apply]; ring
      map_smul' := fun c u => by
        let D : Opens (Euc 1) := halfSpace 0
        unfold traceLamHalfSpace0
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (H1Space.valCLM D u),
          Lp.coeFn_smul c (H1Space.gradCLM D u)] with x hxv hxg
        change Real.exp (-1 * x 0) * (1 * (c • H1Space.valCLM D u) x - (c • H1Space.gradCLM D u) x 0) = _
        rw [hxv, hxg, Pi.smul_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    1 fun u => by
      change |traceLamHalfSpace0 1 u| ≤ 1 * ‖u‖
      rw [one_mul]
      have h1 := traceLamHalfSpace0_bound one_pos u
      rw [one_mul, inv_one, one_mul, ← H1Space.norm_sq_eq (halfSpace 0) u] at h1
      nlinarith [abs_nonneg (traceLamHalfSpace0 1 u), norm_nonneg u, sq_abs (traceLamHalfSpace0 1 u)]

private lemma trace0HalfSpace0_exp {η : ℝ} (hη : 0 < η) :
    trace0HalfSpace0 (expH1HalfSpace0 hη) = 1 := by
  let D : Opens (Euc 1) := halfSpace 0
  let μ := volume.restrict (D : Set (Euc 1))
  let e : Euc 1 ≃ᵐ ℝ := euc1EquivReal.toHomeomorph.toMeasurableEquiv
  have hpre : euc1EquivReal ⁻¹' Ioi (0 : ℝ) = (D : Set (Euc 1)) := by
    ext x; simp [D, halfSpace, euc1EquivReal_apply]
  have hmp : MeasurePreserving e μ (volume.restrict (Ioi (0 : ℝ))) := by
    change MeasurePreserving euc1EquivReal (volume.restrict (D : Set (Euc 1))) (volume.restrict (Ioi (0 : ℝ)))
    rw [← hpre]
    exact (LinearIsometryEquiv.measurePreserving euc1EquivReal).restrict_preimage measurableSet_Ioi
  change traceLamHalfSpace0 1 (expH1HalfSpace0 hη) = 1
  rw [← traceLamHalfSpace0_eq_one hη]
  unfold traceLamHalfSpace0
  have hcongr : ∫ x in (D : Set (Euc 1)),
        Real.exp (-η * x 0) * (η * H1Space.valCLM D (expH1HalfSpace0 hη) x -
          H1Space.gradCLM D (expH1HalfSpace0 hη) x 0) =
      ∫ x in (D : Set (Euc 1)), (2 * η) * Real.exp (-(2 * η) * x 0) := by
    refine integral_congr_ae ?_
    filter_upwards [expH1HalfSpace0_val_ae hη, expH1HalfSpace0_grad_ae hη] with x hxv hxg
    have hvx : H1Space.valCLM D (expH1HalfSpace0 hη) x = Real.exp (-η * x 0) := hxv
    have hgx : H1Space.gradCLM D (expH1HalfSpace0 hη) x 0 = -η * Real.exp (-η * x 0) := by
      have h1 : H1Space.gradCLM D (expH1HalfSpace0 hη) x =
          (-η * Real.exp (-η * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := hxg
      rw [h1]; simp [EuclideanSpace.single]
    rw [hvx, hgx]
    have hexp : Real.exp (-η * x 0) * Real.exp (-η * x 0) = Real.exp (-(2 * η) * x 0) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-η * x 0) * (η * Real.exp (-η * x 0) - -η * Real.exp (-η * x 0))
        = (2 * η) * (Real.exp (-η * x 0) * Real.exp (-η * x 0)) := by ring
      _ = (2 * η) * Real.exp (-(2 * η) * x 0) := by rw [hexp]
  rw [hcongr, integral_const_mul]
  have hcomp := hmp.integral_comp' (g := fun t : ℝ => Real.exp (-(2 * η) * t))
  have heq : ∫ x in (D : Set (Euc 1)), Real.exp (-(2 * η) * x 0) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * η) * t) := by rw [← hcomp]; rfl
  rw [heq, integral_Ioi_exp_neg_mul (by positivity)]
  have hη0 : 2 * η ≠ 0 := by positivity
  field_simp

private lemma grisvardDataHalfSpace0_core (u : H1Space (halfSpace 0)) :
    ‖trace0HalfSpace0 u‖ ^ 2 ≤ 2 * (‖H1Space.valCLM (halfSpace 0) u‖ *
      Real.sqrt (‖H1Space.valCLM (halfSpace 0) u‖ ^ 2 + ‖H1Space.gradCLM (halfSpace 0) u‖ ^ 2)) := by
  change ‖traceLamHalfSpace0 1 u‖ ^ 2 ≤ 2 * (‖H1Space.valCLM (halfSpace 0) u‖ *
    Real.sqrt (‖H1Space.valCLM (halfSpace 0) u‖ ^ 2 + ‖H1Space.gradCLM (halfSpace 0) u‖ ^ 2))
  rw [Real.norm_eq_abs, sq_abs]
  by_cases hv0 : ‖H1Space.valCLM (halfSpace 0) u‖ = 0
  · have hval0 : H1Space.valCLM (halfSpace 0) u = 0 := norm_eq_zero.1 hv0
    have hu_ae : (H1Space.valCLM (halfSpace 0) u : Euc 1 → ℝ) =ᵐ[volume.restrict (halfSpace 0 : Set (Euc 1))] 0 := by
      rw [hval0]; exact Lp.coeFn_zero ℝ 2 _
    have hg_loc : LocallyIntegrableOn (H1Space.gradCLM (halfSpace 0) u) (halfSpace 0 : Set (Euc 1)) volume := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (halfSpace 0).isOpen x hx
      refine ⟨Metric.closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
      have hsub : Metric.closedBall x (r / 2) ⊆ (halfSpace 0 : Set (Euc 1)) :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
      have hmem : MemLp (H1Space.gradCLM (halfSpace 0) u) 2 (volume.restrict (Metric.closedBall x (r / 2))) :=
        (Lp.memLp (H1Space.gradCLM (halfSpace 0) u)).mono_measure (Measure.restrict_mono hsub le_rfl)
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall x (r / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact hmem.integrable one_le_two
    have hg_ae : (H1Space.gradCLM (halfSpace 0) u : Euc 1 → Euc 1) =ᵐ[volume.restrict (halfSpace 0 : Set (Euc 1))] 0 :=
      weak_grad_ae_zero_of_ae_zero_open le_rfl hg_loc u.2 hu_ae
    have ht0 : traceLamHalfSpace0 1 u = 0 := by
      unfold traceLamHalfSpace0
      have hz : (fun x => Real.exp (-1 * x 0) * (1 * H1Space.valCLM (halfSpace 0) u x -
          H1Space.gradCLM (halfSpace 0) u x 0)) =ᵐ[volume.restrict (halfSpace 0 : Set (Euc 1))] 0 := by
        filter_upwards [hu_ae, hg_ae] with x hxu hxg
        simp [hxu, hxg]
      rw [integral_congr_ae hz]; simp
    rw [ht0, hv0]; simp
  · have hv_pos : 0 < ‖H1Space.valCLM (halfSpace 0) u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
    set vN : ℝ := ‖H1Space.valCLM (halfSpace 0) u‖
    set gN : ℝ := ‖H1Space.gradCLM (halfSpace 0) u‖
    set S : ℝ := Real.sqrt (vN ^ 2 + gN ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
    set lam : ℝ := S / vN
    have hlam_pos : 0 < lam := div_pos hS_pos hv_pos
    rw [← traceLamHalfSpace0_eq_one hlam_pos u]
    have hb : traceLamHalfSpace0 lam u ^ 2 ≤ lam * vN ^ 2 + lam⁻¹ * gN ^ 2 :=
      traceLamHalfSpace0_bound hlam_pos u
    have hS_sq : S ^ 2 = vN ^ 2 + gN ^ 2 := Real.sq_sqrt (by positivity)
    have hg_le : gN ^ 2 ≤ S ^ 2 := by nlinarith [sq_nonneg vN]
    have h1 : lam * vN ^ 2 = vN * S := by dsimp only [lam]; field_simp
    have h2 : lam⁻¹ * gN ^ 2 ≤ vN * S := by
      have hlam_inv : lam⁻¹ = vN / S := by dsimp only [lam]; field_simp
      rw [hlam_inv, div_mul_eq_mul_div, div_le_iff₀ hS_pos]
      nlinarith [hv_pos.le, hg_le]
    linarith

private noncomputable def grisvardDataHalfSpace0 : GrisvardHalfSpaceTraceData (halfSpace 0) ℝ := by
  have htrace_dense : DenseRange trace0HalfSpace0 := by
    refine Function.Surjective.denseRange fun y => ⟨y • expH1HalfSpace0 one_pos, ?_⟩
    rw [map_smul, trace0HalfSpace0_exp one_pos, smul_eq_mul, mul_one]
  have hD_pert : IsHalfSpacePerturbation 0 (halfSpace 0) 1 := {
    hR := one_pos
    hconn := by
      have hconv : Convex ℝ (halfSpace 0 : Set (Euc 1)) := by
        intro x hx y hy a b ha hb hab
        change 0 < (a • x + b • y) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hx' : 0 < x 0 := hx
        have hy' : 0 < y 0 := hy
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simp [hy']
        · nlinarith
      exact hconv.isPreconnected
    hext := fun _ _ => Iff.rfl
  }
  exact {
    R := 1
    hD := hD_pert
    ρ := fun _ => 1
    κ := fun _ => 1
    ρ_min := 1
    ρ_max := 1
    κ_min := 1
    κ_max := 1
    hρ_min := one_pos
    hκ_min := one_pos
    hρ_meas := measurable_const
    hκ_meas := measurable_const
    hρ_bd := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
    hκ_bd := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
    trace := trace0HalfSpace0.toLinearMap
    htrace_dense := htrace_dense
    C_loc := 2
    hC_loc := by norm_num
    hgrisvard_core := fun u _ => grisvardDataHalfSpace0_core u
    hhalfspace_ext := fun u _ ε hε => by
      change ‖traceLamHalfSpace0 1 u‖ ^ 2 ≤ ε * ‖H1Space.gradCLM (halfSpace 0) u‖ ^ 2 +
        ε⁻¹ * ‖H1Space.valCLM (halfSpace 0) u‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, ← traceLamHalfSpace0_eq_one (inv_pos.2 hε) u]
      have hb := traceLamHalfSpace0_bound (inv_pos.2 hε) u
      rw [inv_inv] at hb
      linarith
  }

private lemma real_footprint_sol_unique {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) {φ : B} {η : ℝ} (hη : 0 < η) {v₁ v₂ : V}
    (hv₁ : IsRealFootprintSol F φ η v₁) (hv₂ : IsRealFootprintSol F φ η v₂) :
    v₁ = v₂ := by
  have hdiff : ∀ w : V, (1 / η) * F.aForm (v₁ - v₂) w + η * F.mForm (v₁ - v₂) w = 0 := fun w => by
    have h1 := hv₁ w
    have h2 := hv₂ w
    have ha_sub : F.aForm (v₁ - v₂) w = F.aForm v₁ w - F.aForm v₂ w := by rw [map_sub]; rfl
    have hm_sub : F.mForm (v₁ - v₂) w = F.mForm v₁ w - F.mForm v₂ w := by rw [map_sub]; rfl
    rw [ha_sub, hm_sub]; linarith
  have hself := hdiff (v₁ - v₂)
  have ha_nn : 0 ≤ F.aForm (v₁ - v₂) (v₁ - v₂) := F.ha_nonneg _
  have hm_nn : 0 ≤ F.mForm (v₁ - v₂) (v₁ - v₂) := F.hm_nonneg _
  have hinv : 0 < 1 / η := one_div_pos.2 hη
  have ha0 : F.aForm (v₁ - v₂) (v₁ - v₂) = 0 := by nlinarith
  have hm0 : F.mForm (v₁ - v₂) (v₁ - v₂) = 0 := by nlinarith
  have hcoerc := F.hcoerc (v₁ - v₂)
  rw [ha0, hm0, add_zero] at hcoerc
  have hnorm0 : ‖v₁ - v₂‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖v₁ - v₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < F.κ_min * ‖v₁ - v₂‖ ^ 2 := mul_pos F.hκ_min (pow_pos hpos 2)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-- Isometric linear map `ℝ →L[ℝ] Lp ℝ 2 (Measure.dirac ())` identifying the 0D boundary of
`halfSpace 0` (`∂ℝ_+ = {0} ≃ Unit`) with `L²(∂ℝ_+, δ_0)`. -/
private noncomputable def realToLpUnit : ℝ →L[ℝ] Lp ℝ 2 (Measure.dirac ()) :=
  LinearMap.mkContinuous
    { toFun := fun c => (memLp_const c).toLp (fun _ : Unit => c)
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [(memLp_const (a + b)).coeFn_toLp,
          Lp.coeFn_add ((memLp_const a).toLp (fun _ : Unit => a))
            ((memLp_const b).toLp (fun _ : Unit => b)),
          (memLp_const a).coeFn_toLp, (memLp_const b).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
      map_smul' := fun r a => by
        apply Lp.ext
        filter_upwards [(memLp_const (r • a) : MemLp (fun _ : Unit => r • a) 2 (Measure.dirac ())).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_const a : MemLp (fun _ : Unit => a) 2 (Measure.dirac ())).toLp (fun _ : Unit => a)),
          (memLp_const a : MemLp (fun _ : Unit => a) 2 (Measure.dirac ())).coeFn_toLp] with x h1 h2 h3
        change _ = (r • (memLp_const a : MemLp (fun _ : Unit => a) 2 (Measure.dirac ())).toLp (fun _ : Unit => a)) x
        rw [h1, h2, Pi.smul_apply, h3] }
    1 fun c => by
      rw [one_mul]
      change ‖(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).toLp (fun _ : Unit => c)‖ ≤ ‖c‖
      have hsq : ‖(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).toLp (fun _ : Unit => c)‖ ^ 2 = ‖c‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral_norm_sq]
        have hcongr : ∫ x : Unit, ‖(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).toLp (fun _ : Unit => c) x‖ ^ 2 ∂Measure.dirac () =
            ∫ _ : Unit, ‖c‖ ^ 2 ∂Measure.dirac () := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).coeFn_toLp] with x hx; rw [hx]
        rw [hcongr]; simp
      nlinarith [norm_nonneg ((memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).toLp (fun _ : Unit => c)), norm_nonneg c]

private lemma realToLpUnit_norm (c : ℝ) : ‖realToLpUnit c‖ = ‖c‖ := by
  have hsq : ‖realToLpUnit c‖ ^ 2 = ‖c‖ ^ 2 := by
    change ‖(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).toLp (fun _ : Unit => c)‖ ^ 2 = ‖c‖ ^ 2
    rw [l2_norm_sq_eq_integral_norm_sq]
    have hcongr : ∫ x : Unit, ‖(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).toLp (fun _ : Unit => c) x‖ ^ 2 ∂Measure.dirac () =
        ∫ _ : Unit, ‖c‖ ^ 2 ∂Measure.dirac () := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const c : MemLp (fun _ : Unit => c) 2 (Measure.dirac ())).coeFn_toLp] with x hx; rw [hx]
    rw [hcongr]; simp
  nlinarith [norm_nonneg (realToLpUnit c), norm_nonneg c]

private lemma realToLpUnit_inner (a b : ℝ) :
    @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _ (realToLpUnit a) (realToLpUnit b) = a * b := by
  rw [L2.inner_def]
  have hcongr : ∫ x : Unit, @inner ℝ ℝ _ (realToLpUnit a x) (realToLpUnit b x) ∂Measure.dirac () =
      ∫ _ : Unit, a * b ∂Measure.dirac () := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const a : MemLp (fun _ : Unit => a) 2 (Measure.dirac ())).coeFn_toLp,
      (memLp_const b : MemLp (fun _ : Unit => b) 2 (Measure.dirac ())).coeFn_toLp] with x ha hb
    change @inner ℝ ℝ _ ((memLp_const a : MemLp (fun _ : Unit => a) 2 (Measure.dirac ())).toLp (fun _ : Unit => a) x)
        ((memLp_const b : MemLp (fun _ : Unit => b) 2 (Measure.dirac ())).toLp (fun _ : Unit => b) x) = a * b
    rw [ha, hb, RCLike.inner_apply, conj_trivial]; ring
  rw [hcongr]; simp

private noncomputable def grisvardDataHalfSpace0Lp :
    GrisvardHalfSpaceTraceData (halfSpace 0) (Lp ℝ 2 (Measure.dirac ())) := by
  let tr : H1Space (halfSpace 0) →L[ℝ] Lp ℝ 2 (Measure.dirac ()) :=
    realToLpUnit.comp trace0HalfSpace0
  have htr_dense : DenseRange tr := by
    refine Function.Surjective.denseRange fun f => ?_
    refine ⟨f () • expH1HalfSpace0 one_pos, ?_⟩
    have h1 : tr (f () • expH1HalfSpace0 one_pos) = realToLpUnit (f ()) := by
      change realToLpUnit (trace0HalfSpace0 (f () • expH1HalfSpace0 one_pos)) = realToLpUnit (f ())
      rw [map_smul, trace0HalfSpace0_exp one_pos, smul_eq_mul, mul_one]
    rw [h1]
    apply Lp.ext
    filter_upwards [(memLp_const (f ()) : MemLp (fun _ : Unit => f ()) 2 (Measure.dirac ())).coeFn_toLp] with x hx
    cases x
    exact hx
  exact {
    R := grisvardDataHalfSpace0.R
    hD := grisvardDataHalfSpace0.hD
    ρ := grisvardDataHalfSpace0.ρ
    κ := grisvardDataHalfSpace0.κ
    ρ_min := grisvardDataHalfSpace0.ρ_min
    ρ_max := grisvardDataHalfSpace0.ρ_max
    κ_min := grisvardDataHalfSpace0.κ_min
    κ_max := grisvardDataHalfSpace0.κ_max
    hρ_min := grisvardDataHalfSpace0.hρ_min
    hκ_min := grisvardDataHalfSpace0.hκ_min
    hρ_meas := grisvardDataHalfSpace0.hρ_meas
    hκ_meas := grisvardDataHalfSpace0.hκ_meas
    hρ_bd := grisvardDataHalfSpace0.hρ_bd
    hκ_bd := grisvardDataHalfSpace0.hκ_bd
    trace := tr.toLinearMap
    htrace_dense := htr_dense
    C_loc := grisvardDataHalfSpace0.C_loc
    hC_loc := grisvardDataHalfSpace0.hC_loc
    hgrisvard_core := fun u hu => by
      change ‖realToLpUnit (trace0HalfSpace0 u)‖ ^ 2 ≤ _
      rw [realToLpUnit_norm]
      exact grisvardDataHalfSpace0.hgrisvard_core u hu
    hhalfspace_ext := fun u hu ε hε => by
      change ‖realToLpUnit (trace0HalfSpace0 u)‖ ^ 2 ≤ _
      rw [realToLpUnit_norm]
      exact grisvardDataHalfSpace0.hhalfspace_ext u hu ε hε
  }

/-- **Concrete 1D half-space compiled witness** on the genuine Sobolev space `H1Space (halfSpace 0)`
with boundary `L²(∂ℝ_+, δ_0) = Lp ℝ 2 (Measure.dirac ())`, establishing joint consistency of
`GrisvardHalfSpaceTraceData (halfSpace 0) (Lp ℝ 2 (Measure.dirac ()))` AND
`WilcoxYafaevFootprintData (Measure.dirac ()) (buildFootprintResolventSpace G) 1 Unit (fun _ => 1)`
(exact 1D Green's function `v_η(x) = e^{-η x}`, `Y_1(η) = 1 = (1/(2π)) ∫_0^∞ (η/(η²+ω²)) · 4 dω`). -/
theorem witness_grisvard_footprint_1d :
    ∃ (G : GrisvardHalfSpaceTraceData (halfSpace 0) (Lp ℝ 2 (Measure.dirac ())))
      (W : WilcoxYafaevFootprintData (Measure.dirac ()) (buildFootprintResolventSpace G) 1 Unit
        (fun _ : Unit => (1 : ℝ))),
      G.R = 1 ∧ G.ρ_min = 1 ∧ G.κ_min = 1 ∧ W.ρ₀ = 1 ∧ W.c₀ = 1 := by
  let D : Opens (Euc 1) := halfSpace 0
  let μ := volume.restrict (D : Set (Euc 1))
  let G := grisvardDataHalfSpace0Lp
  let F := buildFootprintResolventSpace G
  have hφ_L2 : MemLp (fun _ : Unit => (1 : ℝ)) 2 (Measure.dirac ()) := memLp_const (1 : ℝ)
  have hφ_L1 : Integrable (fun _ : Unit => (1 : ℝ)) (Measure.dirac ()) := integrable_const (1 : ℝ)
  have hφ_eq_one : hφ_L2.toLp (fun _ : Unit => (1 : ℝ)) = realToLpUnit 1 := rfl
  have hexp_sol : ∀ {η : ℝ} (hη : 0 < η),
      IsRealFootprintSol F (hφ_L2.toLp (fun _ : Unit => (1 : ℝ))) η (expH1HalfSpace0 hη) := by
    intro η hη w
    have ha_eq : F.aForm (expH1HalfSpace0 hη) w =
        ∫ x in (D : Set (Euc 1)), (-η * Real.exp (-η * x 0)) * H1Space.gradCLM D w x 0 := by
      change weightedAForm D G.κ G.hκ_min G.hκ_meas G.hκ_bd (expH1HalfSpace0 hη) w = _
      rw [weightedAForm_apply]
      refine integral_congr_ae ?_
      filter_upwards [expH1HalfSpace0_grad_ae hη] with x hxg
      have hgx : H1Space.gradCLM D (expH1HalfSpace0 hη) x =
          (-η * Real.exp (-η * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := hxg
      have hκ1 : G.κ x = 1 := rfl
      rw [hκ1, one_mul, hgx, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, EuclideanSpace.single, mul_comm]
    have hm_eq : F.mForm (expH1HalfSpace0 hη) w =
        ∫ x in (D : Set (Euc 1)), Real.exp (-η * x 0) * H1Space.valCLM D w x := by
      change weightedMForm D G.ρ G.hρ_min G.hρ_meas G.hρ_bd (expH1HalfSpace0 hη) w = _
      rw [weightedMForm_apply]
      refine integral_congr_ae ?_
      filter_upwards [expH1HalfSpace0_val_ae hη] with x hxv
      have hvx : H1Space.valCLM D (expH1HalfSpace0 hη) x = Real.exp (-η * x 0) := hxv
      have hρ1 : G.ρ x = 1 := rfl
      rw [hρ1, one_mul, hvx]
    rw [ha_eq, hm_eq, ← integral_const_mul, ← integral_const_mul]
    have hint1 : Integrable (fun x => (1 / η) * ((-η * Real.exp (-η * x 0)) * H1Space.gradCLM D w x 0)) μ :=
      (((memLp_exp_halfSpace0 hη).const_mul (-η)).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' (Lp.memLp (H1Space.gradCLM D w)))).const_mul _
    have hint2 : Integrable (fun x => η * (Real.exp (-η * x 0) * H1Space.valCLM D w x)) μ :=
      ((memLp_exp_halfSpace0 hη).integrable_mul (Lp.memLp (H1Space.valCLM D w))).const_mul _
    rw [← integral_add hint1 hint2]
    have hrhs : @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _
        (hφ_L2.toLp (fun _ : Unit => (1 : ℝ))) (F.trace w) = traceLamHalfSpace0 η w := by
      rw [hφ_eq_one]
      change @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _ (realToLpUnit 1) (realToLpUnit (trace0HalfSpace0 w)) = _
      rw [realToLpUnit_inner, one_mul]
      exact (traceLamHalfSpace0_eq_one hη w).symm
    rw [hrhs]
    unfold traceLamHalfSpace0
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hη0 : η ≠ 0 := hη.ne'
    field_simp; ring
  have hsol_val : ∀ {η : ℝ} (hη : 0 < η) {v : H1Space D},
      IsRealFootprintSol F ((hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).toLp
        (Set.indicator (Set.univ : Set Unit) (fun _ : Unit => (1 : ℝ)))) η v →
      @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _
        ((hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).toLp
          (Set.indicator (Set.univ : Set Unit) (fun _ : Unit => (1 : ℝ)))) (F.trace v) = 1 := by
    intro η hη v hv
    have hind_eq : (hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).toLp
        (Set.indicator (Set.univ : Set Unit) (fun _ : Unit => (1 : ℝ))) = hφ_L2.toLp (fun _ : Unit => (1 : ℝ)) := by
      apply Lp.ext
      filter_upwards [(hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).coeFn_toLp,
        hφ_L2.coeFn_toLp] with x h1 h2
      rw [h1, h2, Set.indicator_univ]
    rw [hind_eq] at hv ⊢
    have hveq : v = expH1HalfSpace0 hη := real_footprint_sol_unique F hη hv (hexp_sol hη)
    rw [hveq, hφ_eq_one]
    change @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _
      (realToLpUnit 1) (realToLpUnit (trace0HalfSpace0 (expH1HalfSpace0 hη))) = 1
    rw [realToLpUnit_inner, one_mul, trace0HalfSpace0_exp hη]
  let dens1 : ℝ → ℝ := fun _ => (1 / (2 * Real.pi)) * 4
  let μ_body_1d : Measure ℝ :=
    Measure.map (fun ω : ℝ => ω ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ω => ENNReal.ofReal (dens1 ω)))
  have hμ_body_1d_dens : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ lam in Ici (0 : ℝ), g lam ∂μ_body_1d =
        ∫⁻ ω in Ioi (0 : ℝ), g (ω ^ 2) * ENNReal.ofReal (dens1 ω) := by
    intro g hg
    rw [← lintegral_indicator measurableSet_Ici]
    dsimp only [μ_body_1d]
    rw [lintegral_map (hg.indicator measurableSet_Ici) (by fun_prop : Measurable (fun ω : ℝ => ω ^ 2))]
    have hm1 : Measurable (fun ω : ℝ => ENNReal.ofReal (dens1 ω)) :=
      ENNReal.continuous_ofReal.measurable.comp measurable_const
    have hm2 : Measurable (fun ω : ℝ => (Ici (0 : ℝ)).indicator g (ω ^ 2)) :=
      (hg.indicator measurableSet_Ici).comp (by fun_prop)
    rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
    refine lintegral_congr fun ω => ?_
    have hmem : ω ^ 2 ∈ Ici (0 : ℝ) := sq_nonneg ω
    simp only [Pi.mul_apply, Set.indicator_of_mem hmem]
    rw [mul_comm]
  -- This consistency model realizes the trace of the incident wave on the one-point
  -- boundary. Its coordinate map is only a model of the stated input identities.
  let q := (2 : ℝ) • expH1HalfSpace0 one_pos
  have hlocal : ∀ᵐ y ∂(Measure.dirac ()), y ∈ (Set.univ : Set Unit) →
      (2 : ℂ) = (F.trace q y : ℂ) + Complex.I * (F.trace 0 y : ℂ) := by
    dsimp only [q]
    have htr2 : F.trace ((2 : ℝ) • expH1HalfSpace0 one_pos) = realToLpUnit 2 := by
      rw [map_smul]
      change (2 : ℝ) • realToLpUnit (trace0HalfSpace0 (expH1HalfSpace0 one_pos)) = realToLpUnit 2
      rw [trace0HalfSpace0_exp one_pos]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (2 : ℝ) (realToLpUnit 1),
        (memLp_const (1 : ℝ)).coeFn_toLp, (memLp_const (2 : ℝ)).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul]
      have h2' : realToLpUnit 1 x = 1 := h2
      have h3' : realToLpUnit 2 x = 2 := h3
      rw [h2', h3']; norm_num
    have htr0 : F.trace 0 = (0 : Lp ℝ 2 (Measure.dirac ())) := map_zero F.trace
    rw [htr2, htr0]
    filter_upwards [(memLp_const (2 : ℝ)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (Measure.dirac ())] with y hy2 hy0 _
    have hy2' : realToLpUnit 2 y = 2 := hy2
    have hy0' : (0 : Lp ℝ 2 (Measure.dirac ())) y = 0 := hy0
    rw [hy2', hy0']
    norm_num
  let W : WilcoxYafaevFootprintData (Measure.dirac ()) F 1 Unit (fun _ : Unit => (1 : ℝ)) := {
    hd := Or.inl rfl
    ρ₀ := 1
    c₀ := 1
    hρ₀ := one_pos
    hc₀ := one_pos
    μ_S := Measure.dirac ()
    hφ_L2 := hφ_L2
    hφ_L1 := hφ_L1
    K_n := fun _ => Set.univ
    hKn_meas := fun _ => MeasurableSet.univ
    hKn_union := fun _ => Filter.Eventually.of_forall fun _ => Set.mem_univ _
    Γ_core := Set.univ
    hΓ_core_meas := MeasurableSet.univ
    R_ext := 2
    hR_ext := by norm_num
    r_ext := fun _ => 2
    hr_ext_ge := fun _ _ => le_rfl
    ψ := fun _ _ _ => (2 : ℂ)
    hψ_local_H1 := fun _ _ _ => ⟨q, 0, hlocal⟩
    hψ_exterior := fun _ _ _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, le_rfl,
      aestronglyMeasurable_const, Filter.Eventually.of_forall fun _ h => (h (Set.mem_univ _)).elim⟩
    hpair_meas_n := fun _ => measurable_const
    hpair_meas_k := fun _ _ _ => measurable_const
    hpair_meas_k_lim := fun _ _ => measurable_const
    hpair_meas := measurable_const
    hpair_int_k := fun _ _ _ => integrable_const _
    μ_body_n := fun _ => μ_body_1d
    μ_other_n := fun _ => 0
    hspectral_resolvent := fun _ η hη u_n hu_n => by
      have hres_meas : Measurable (fun lam : ℝ => (η ^ 2 + lam)⁻¹) :=
        (measurable_const.add measurable_id).inv
      have hres_nn : ∀ lam ∈ Ici (0 : ℝ), 0 ≤ (η ^ 2 + lam)⁻¹ := fun lam hlam =>
        inv_nonneg.2 (add_nonneg (sq_nonneg η) hlam)
      have hdens1_meas : Measurable dens1 := measurable_const
      have hdens1_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ dens1 ω := fun _ _ => by
        dsimp only [dens1]; have hpi := Real.pi_pos; positivity
      have hcov := integral_of_wilcox_density hdens1_meas hdens1_nn hres_meas hres_nn hμ_body_1d_dens
      have hint_dens : IntegrableOn (fun ω : ℝ => (η ^ 2 + ω ^ 2)⁻¹ * dens1 ω)
          (Ioi (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun ω : ℝ => (dens1 0 / η) * (η / (η ^ 2 + ω ^ 2)))
            (Ioi (0 : ℝ)) volume :=
          (integrableOn_Ioi_lorentz_half hη).const_mul (dens1 0 / η)
        exact IntegrableOn.congr_fun h1 (fun ω _ => by
          dsimp only [dens1]; have hη0 : η ≠ 0 := hη.ne'; field_simp) measurableSet_Ioi
      have hbody_int : IntegrableOn (fun lam : ℝ => (η ^ 2 + lam)⁻¹) (Ici (0 : ℝ)) μ_body_1d :=
        hcov.1.2 hint_dens
      refine ⟨hbody_int, by simp [IntegrableOn], ?_⟩
      rw [hcov.2 hbody_int, Measure.restrict_zero, integral_zero_measure, add_zero]
      have hv_sol : IsRealFootprintSol F ((hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).toLp
          (Set.indicator (Set.univ : Set Unit) (fun _ : Unit => (1 : ℝ)))) η (η • u_n) := fun w => by
        have ha_s : F.aForm (η • u_n) w = η * F.aForm u_n w := by
          rw [map_smul]; simp [smul_eq_mul]
        have hm_s : F.mForm (η • u_n) w = η * F.mForm u_n w := by
          rw [map_smul]; simp [smul_eq_mul]
        rw [ha_s, hm_s]
        have hη0 : η ≠ 0 := hη.ne'
        have hlin : (1 / η) * (η * F.aForm u_n w) + η * (η * F.mForm u_n w) =
            F.aForm u_n w + η ^ 2 * F.mForm u_n w := by field_simp
        rw [hlin, hu_n w]
      have hval1 := hsol_val hη hv_sol
      have hquad_eq : η * (F.aForm u_n u_n + η ^ 2 * F.mForm u_n u_n) = 1 := by
        have hself := hu_n u_n
        have htr : @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _
            ((hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).toLp
              (Set.indicator (Set.univ : Set Unit) (fun _ : Unit => (1 : ℝ))))
            (F.trace (η • u_n)) = η * @inner ℝ (Lp ℝ 2 (Measure.dirac ())) _
              ((hφ_L2.indicator (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit)).nullMeasurableSet).toLp
                (Set.indicator (Set.univ : Set Unit) (fun _ : Unit => (1 : ℝ)))) (F.trace u_n) := by
          rw [map_smul, real_inner_smul_right]
        rw [hself, ← htr, hval1]
      have hη0 : η ≠ 0 := hη.ne'
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hlhs : F.aForm u_n u_n + η ^ 2 * F.mForm u_n u_n = η⁻¹ := by
        have : η * (F.aForm u_n u_n + η ^ 2 * F.mForm u_n u_n) = η * η⁻¹ := by
          rw [hquad_eq, mul_inv_cancel₀ hη0]
        exact mul_left_cancel₀ hη0 this
      have hrhs : ∫ ω in Ioi (0 : ℝ), (η ^ 2 + ω ^ 2)⁻¹ * dens1 ω = η⁻¹ := by
        have hrew : ∫ ω in Ioi (0 : ℝ), (η ^ 2 + ω ^ 2)⁻¹ * dens1 ω =
            (dens1 0 / η) * ∫ ω in Ioi (0 : ℝ), η / (η ^ 2 + ω ^ 2) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => by
            dsimp only [dens1]; field_simp
        rw [hrew, integral_Ioi_lorentz_half hη]
        dsimp only [dens1]; field_simp; ring
      rw [hlhs, hrhs]
    U := fun l _ _ => (l q : ℂ)
    hU_subseq := fun L l h => by
      refine ⟨id, strictMono_id, Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_⟩
      exact (((ContinuousLinearMap.apply ℝ ℝ q).continuous.tendsto l).comp h).ofReal
    cut := fun _ => ContinuousLinearMap.id ℝ _
    hcut := fun _ _ => Eventually.of_forall fun _ _ => rfl
    locRe := fun _ _ _ => q
    locIm := fun _ _ _ => 0
    hloc := fun _ _ _ _ => hlocal
    hbulk := fun _ f => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      (dual_pair_real (F.mForm f) q).symm
    hplancherel := fun _ g hg => by
      intro b
      have hq : (traceLoad F b q : ℂ) = 2 := by
        have ht := traceLoad_pair F hφ_L2 (MeasurableSet.univ : MeasurableSet (Set.univ : Set Unit))
          (ψ := fun _ => (2 : ℂ)) (u := q) (v := 0) hlocal
        have hint : ∫ _ in (Set.univ : Set Unit), ((1 : ℝ) : ℂ) * (2 : ℂ) ∂Measure.dirac () = (2 : ℂ) := by
          rw [Measure.restrict_univ, integral_dirac]; norm_num
        exact (dual_pair_real (traceLoad F b) q).symm.trans (ht.trans hint)
      have hc4 : ∫ _ : Unit, ‖(2 : ℂ)‖ ^ 2 ∂(Measure.dirac ()) = (4 : ℝ) := by norm_num
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hq]
      simpa [hc4, dens1, h4] using hμ_body_1d_dens g hg
  }
  exact ⟨G, W, rfl, rfl, rfl, rfl, rfl⟩

end WaveAmp.Thm5
