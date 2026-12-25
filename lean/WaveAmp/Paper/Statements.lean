-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Proofs.Scalar1DCore
public import WaveAmp.Proofs.Scalar1DExt
public import WaveAmp.Proofs.Wideband
public import WaveAmp.Proofs.WidebandInterior
public import WaveAmp.Proofs.Damping
public import WaveAmp.Proofs.Counterexamples
public import WaveAmp.Proofs.MatrixStrohCore
public import WaveAmp.Proofs.MatrixStrohBounds
import Mathlib.Tactic

/-!
# Main Paper Statements — Frequency-Averaged Wave Amplification Laws (Version 1)

Assembles the 20 library statements for Theorems 1–4, Propositions 1–2, and Remark 2 of
*Frequency-Averaged Wave Amplification Obeys Exact Resonance-Free Laws from Earthquakes to Tsunamis*
(version 1) in one canonical statement file, with comments naming every hypothesis of each
compared statement.

Theorem 5 (3D heat-kernel, topographic scaling, and finite-footprint resolvent bounds, which take
assumed spectral, parabolic blow-up, and abstract Hilbert-space trace structures as inputs) is
proved in `WaveAmp.Proofs.HeatKernel3D` and `WaveAmp.Proofs.Footprint3D` and assembled in
`WaveAmp.Paper.Statements3D`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate ComplexOrder Topology

namespace WaveAmp.Paper

/-- **Theorem 1(a) (1D finite-bandwidth law):**
For any uniformly positive, bounded measurable 1D impedance profile `P : ImpedanceProfile1D`
matching `Z_b` for `τ ≥ T`: `Y(s)` and `A(s)` are holomorphic on an open neighborhood of
`overline(ℂ₊)`, `Re Y(s) > 0` on `ℂ₊`, `|A(-iω)|² = Z_b Re Y(-iω)` for all `ω : ℝ`, and for
every `η > 0`, `lorentzAvg η (|A|²) = Z_b Re Y(η) = Z_b / Z_eff(η)`. -/
theorem thm_1a_scalar1d_law (P : ImpedanceProfile1D) :
    (∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 0 ≤ s.re} ⊆ U ∧
      DifferentiableOn ℂ (scalar1DMobility P) U ∧
      DifferentiableOn ℂ (scalar1DAmp P) U) ∧
    (∀ s : ℂ, 0 < s.re → 0 < (scalar1DMobility P s).re) ∧
    (∀ ω : ℝ, ‖scalar1DAmpFreq P ω‖ ^ 2 =
      P.Z_b * (scalar1DMobility P (-Complex.I * (ω : ℂ))).re) ∧
    (∀ η : ℝ, 0 < η →
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * ‖scalar1DAmpFreq P ω‖ ^ 2)
        (Ioi (0 : ℝ)) volume ∧
      lorentzAvg η (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) =
        P.Z_b * (scalar1DMobility P (η : ℂ)).re ∧
      P.Z_b * (scalar1DMobility P (η : ℂ)).re = P.Z_b / scalar1DZeff P η) :=
  theorem_scalar1d_part_a P

/-- **Theorem 1(a) (Denominator non-vanishing and real-axis reality of `Y(η)`):**
For any `P : ImpedanceProfile1D`, `scalar1DDenom P s ≠ 0` throughout `overline(ℂ₊)`, and for every
`η > 0`, `Y(η)` is strictly positive real (`(Y(η)).im = 0`, `0 < (Y(η)).re ≤ 1 / Z_min`), so
`Y(η) = (Re Y(η) : ℂ)` and `Z_eff(η) = 1 / Y(η)` agree with the paper's real-axis formula. -/
theorem thm_1a_scalar1d_real_axis (P : ImpedanceProfile1D) :
    (∀ s : ℂ, 0 ≤ s.re → scalar1DDenom P s ≠ 0) ∧
    (∀ η : ℝ, 0 < η →
      (scalar1DMobility P (η : ℂ)).im = 0 ∧
      0 < (scalar1DMobility P (η : ℂ)).re ∧
      (scalar1DMobility P (η : ℂ)).re ≤ 1 / P.Z_min) :=
  ⟨fun _ hs => scalar1DDenom_ne_zero P hs, fun _ hη => scalar1DMobility_pos_real P hη⟩

/-- **Theorem 1(b) (Two-sided Riccati / Dirichlet–Thomson bounds and equality characterization):**
For any `P : ImpedanceProfile1D` and any bandwidth `η > 0`:
`⟨1/Z⟩_η⁻¹ ≤ Z_eff(η) ≤ ⟨Z⟩_η` (equivalently `Z_b / ⟨Z⟩_η ≤ Z_b Re Y(η) ≤ Z_b ⟨1/Z⟩_η`),
with equality in either inequality for a single `η > 0` iff `Z(τ) = Z_b` a.e. on `[0, ∞)`. -/
theorem thm_1b_scalar1d_bounds (P : ImpedanceProfile1D) {η : ℝ} (hη : 0 < η) :
    (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ ≤ scalar1DZeff P η ∧
    scalar1DZeff P η ≤ expAvg η P.Z ∧
    P.Z_b / expAvg η P.Z ≤ P.Z_b * (scalar1DMobility P (η : ℂ)).re ∧
    P.Z_b * (scalar1DMobility P (η : ℂ)).re ≤ P.Z_b * expAvg η (fun τ => (P.Z τ)⁻¹) ∧
    (scalar1DZeff P η = expAvg η P.Z ↔ ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) ∧
    (scalar1DZeff P η = (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ ↔
      ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) :=
  theorem_scalar1d_part_b P hη

/-- **Theorem 1(c) (Sharp finite-band box bound):**
For any `P : ImpedanceProfile1D`, `cesaroAvg Ω (|A|²) ≤ π Z_b Re Y(Ω)` for every `Ω > 0` and
`(1/(ω₂ - ω₁)) ∫_{ω₁}^{ω₂} |A(ω)|² dω ≤ π Z_b Re Y((ω₂-ω₁)/2 - i(ω₁+ω₂)/2)` for every `ω₁ < ω₂`;
furthermore, for every `Ω > 0` and `ε > 0`, a two-layer stack achieves ratio `> π - ε`. -/
theorem thm_1c_scalar1d_box_sharp :
    (∀ (P : ImpedanceProfile1D) (Ω : ℝ), 0 < Ω →
      cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) ≤
        Real.pi * P.Z_b * (scalar1DMobility P (Ω : ℂ)).re) ∧
    (∀ (P : ImpedanceProfile1D) (ω₁ ω₂ : ℝ), ω₁ < ω₂ →
      (1 / (ω₂ - ω₁)) * ∫ ω in ω₁..ω₂, ‖scalar1DAmpFreq P ω‖ ^ 2 ≤
        Real.pi * P.Z_b *
          (scalar1DMobility P (((ω₂ - ω₁) / 2 : ℝ) - Complex.I * (((ω₁ + ω₂) / 2 : ℝ) : ℂ))).re) ∧
    (∀ (Ω ε : ℝ), 0 < Ω → 0 < ε →
      ∃ (τ₁ τ₂ Z₁ Z₂ Z_b : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
        (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hZb : 0 < Z_b),
        let P := twoLayerProfile τ₁ τ₂ Z₁ Z₂ Z_b hτ₁ hτ₂ hZ₁ hZ₂ hZb
        (Real.pi - ε) * P.Z_b * (scalar1DMobility P (Ω : ℂ)).re <
          cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2)) :=
  ⟨fun P Ω hΩ => (theorem_scalar1d_part_c_bounds P).1 Ω hΩ,
   fun P ω₁ ω₂ hω => (theorem_scalar1d_part_c_bounds P).2 ω₁ ω₂ hω,
   fun Ω ε hΩ hε => theorem_scalar1d_part_c_sharp Ω hΩ ε hε⟩

/-- **Theorem 1(d) (Monotone profile upgrade — non-decreasing `Z`):**
For any `P : ImpedanceProfile1D` with `Z` everywhere non-decreasing on `[0, ∞)` and pointwise
right limit `Z₀ > 0` at `0⁺`, `η ↦ Z_b Re Y(η)` is non-decreasing on `(0, ∞)` with values in
`[1, Z_b / Z₀]`, and for every `η > 0`, `⟨1/Z⟩_η⁻¹ ≤ Z_eff(η) ≤ exp(⟨ln Z⟩_η) ≤ ⟨Z⟩_η`
(with the latter three inequalities strict whenever `Z` is not a.e. `Z_b`). -/
theorem thm_1d_scalar1d_monotone_nondecreasing (P : ImpedanceProfile1D)
    (hmono : MonotoneOn P.Z (Ici (0 : ℝ)))
    {Z₀ : ℝ} (hZ₀_pos : 0 < Z₀)
    (hZ₀ : Tendsto P.Z (𝓝[>] (0 : ℝ)) (𝓝 Z₀)) :
    (∀ η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      P.Z_b * (scalar1DMobility P (η₁ : ℂ)).re ≤ P.Z_b * (scalar1DMobility P (η₂ : ℂ)).re) ∧
    (∀ η : ℝ, 0 < η →
      1 ≤ P.Z_b * (scalar1DMobility P (η : ℂ)).re ∧
      P.Z_b * (scalar1DMobility P (η : ℂ)).re ≤ P.Z_b / Z₀ ∧
      (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ ≤ scalar1DZeff P η ∧
      scalar1DZeff P η ≤ Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ∧
      Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ≤ expAvg η P.Z) ∧
    ((¬ ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) →
      ∀ η : ℝ, 0 < η →
        (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ < scalar1DZeff P η ∧
        scalar1DZeff P η < Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ∧
        Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) < expAvg η P.Z) :=
  theorem_scalar1d_part_d_nondecreasing P hmono hZ₀_pos hZ₀

/-- **Theorem 1(d) (Monotone profile converse — non-increasing `Z`):**
If `P : ImpedanceProfile1D` has `Z` non-increasing on `[0, ∞)`, then `η ↦ Z_b Re Y(η)` is
non-increasing on `(0, ∞)` and `exp(⟨ln Z⟩_η) ≤ Z_eff(η)` for every `η > 0`. -/
theorem thm_1d_scalar1d_monotone_nonincreasing (P : ImpedanceProfile1D)
    (hanti : AntitoneOn P.Z (Ici (0 : ℝ))) :
    (∀ η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      P.Z_b * (scalar1DMobility P (η₂ : ℂ)).re ≤ P.Z_b * (scalar1DMobility P (η₁ : ℂ)).re) ∧
    (∀ η : ℝ, 0 < η →
      Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ≤ scalar1DZeff P η) :=
  theorem_scalar1d_part_d_nonincreasing P hanti

/-- **Theorem 2(a) (Unconditional wide-band surface law):**
For any `P : ImpedanceProfile1D` and `Z₀ > 0` with `expAvg η (|Z - Z₀|) → 0` as `η → ∞`
(in particular whenever `0` is a right Lebesgue point of `Z`),
`lim_{Ω→∞} cesaroAvg Ω (|A|²) = Z_b / Z₀`. -/
theorem thm_2a_wideband_surface (P : ImpedanceProfile1D) {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (hexp : Tendsto (fun η : ℝ => expAvg η (fun τ => |P.Z τ - Z₀|)) atTop (𝓝 0)) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
      atTop (𝓝 (P.Z_b / Z₀)) :=
  theorem_wideband_part_a P hZ₀ hexp

/-- **Theorem 2(a) (Right-Lebesgue-limit specialization advertised in Theorem 2(a) and Abstract):**
Whenever `0` is a right Lebesgue point of `P.Z` with positive value `Z₀ > 0`,
`lim_{Ω→∞} cesaroAvg Ω (|A|²) = Z_b / Z₀`. -/
theorem thm_2a_wideband_surface_lebesgue (P : ImpedanceProfile1D) {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (hLeb : HasRightLebesgueLimit P.Z 0 Z₀) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
      atTop (𝓝 (P.Z_b / Z₀)) :=
  theorem_wideband_part_a_lebesgue P hZ₀ hLeb

/-- **Theorem 2(b) (Interior/interface/basement Cesàro laws):**
For any `P : ImpedanceProfile1D` and depth `τ₀ ∈ (0, T]` with positive left and right Lebesgue
limits `Z₋, Z₊ > 0` (`Z₊ = Z_b` at `τ₀ = T`), the free-surface scattering solution `(v₂, f₂)`
obeys `cesaroAvg Ω (|v₂(τ₀)|²) → Z_b / (Z₋ + Z₊)` and
`cesaroAvg Ω (|f₂(τ₀)|²) → Z_b Z₋ Z₊ / (Z₋ + Z₊)`. -/
theorem thm_2b_wideband_interface (P : ImpedanceProfile1D) {τ₀ Z_minus Z_plus : ℝ}
    (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ P.T)
    (hZm_pos : 0 < Z_minus) (hZp_pos : 0 < Z_plus)
    (hLeb_left : HasLeftLebesgueLimit P.Z τ₀ Z_minus)
    (hLeb_right : HasRightLebesgueLimit P.Z τ₀ Z_plus) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2))
      atTop (𝓝 (P.Z_b / (Z_minus + Z_plus))) ∧
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2))
      atTop (𝓝 (P.Z_b * Z_minus * Z_plus / (Z_minus + Z_plus))) :=
  theorem_wideband_part_b_interface P hτ₀_pos hτ₀_le hZm_pos hZp_pos hLeb_left hLeb_right

/-- **Theorem 2(b) (Unconditional multi-layer NED conservation — Goto Problem 7.6):**
For any `n`-layer stack `S : LayeredStack n` (`n > 0`) with arbitrary positive travel times and
positive layer and basement impedances, Normalized Energy Density is conserved at every strictly
interior depth `τ₀ ∈ (S.cumDepth k, S.cumDepth (k + 1))` of every layer `k`:
`Z_k * lim_{Ω→∞} cesaroAvg Ω (|v_k⁺|² + |v_k⁻|²) = Z_b / 2` (outcrop normalization `2 v_↑ = 1`). -/
theorem thm_2b_wideband_ned_goto {n : ℕ} (S : LayeredStack n) :
    ∃ P : ImpedanceProfile1D,
      P.T = S.cumDepth n ∧
      P.Z = S.Zfun ∧
      P.Z_b = S.Z_b ∧
      ∀ (k : Fin n) (τ₀ : ℝ),
        S.cumDepth k.val < τ₀ → τ₀ < S.cumDepth (k.val + 1) →
        Tendsto (fun Ω : ℝ =>
          S.imp k * cesaroAvg Ω (fun ω =>
            let s : ℂ := -Complex.I * (ω : ℂ)
            let v2 := scalar1DScattV P s τ₀
            let f2 := scalar1DScattF P s τ₀
            let vp := (1 / 2 : ℂ) * (v2 - f2 / (S.imp k : ℂ))
            let vm := (1 / 2 : ℂ) * (v2 + f2 / (S.imp k : ℂ))
            ‖vp‖ ^ 2 + ‖vm‖ ^ 2))
          atTop (𝓝 (S.Z_b / 2)) :=
  theorem_wideband_part_b_ned S

/-- **Theorem 2(c) (Exact averaged Green's 1838 shoaling law):**
For any uniformly positive, bounded measurable shallow-water channel `W : ShallowWaterProfile`
with positive right coastal Lebesgue limits `h(0⁺) = h_c > 0`, `b(0⁺) = b_c > 0`, the travel-time
profile `P` obeys `lim_{Ω→∞} cesaroAvg Ω (|A|²) = (b₀ / b_c) √(h₀ / h_c)` and
`A_RMS → (b₀ / b_c)^{1/2} (h₀ / h_c)^{1/4}`. -/
theorem thm_2c_wideband_green (W : ShallowWaterProfile)
    {h_c b_c : ℝ} (hh_c : 0 < h_c) (hb_c : 0 < b_c)
    (hLeb_h : HasRightLebesgueLimit W.h 0 h_c)
    (hLeb_b : HasRightLebesgueLimit W.b 0 b_c) :
    ∃ P : ImpedanceProfile1D,
      P.T = W.travelTime W.L ∧
      P.Z_b = W.b₀ * Real.sqrt (W.g * W.h₀) ∧
      (∀ x : ℝ, 0 ≤ x → P.Z (W.travelTime x) = W.impAtX x) ∧
      Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
        atTop (𝓝 ((W.b₀ / b_c) * Real.sqrt (W.h₀ / h_c))) ∧
      Tendsto (fun Ω : ℝ => Real.sqrt (cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2)))
        atTop (𝓝 ((W.b₀ / b_c) ^ (1 / 2 : ℝ) * (W.h₀ / h_c) ^ (1 / 4 : ℝ))) :=
  theorem_wideband_part_c_green W hh_c hb_c hLeb_h hLeb_b

/-- **Theorem 3 (Causal Boltzmann viscoelastic and parallel-drag ceiling — finite bandwidth):**
For any `V : ViscoelasticProfile` and every `η > 0`:
`D(ω) ≥ 0`, `⟨|A_lossy|²⟩_{L,η} = Z_b Re Y_lossy(η) - Z_b ⟨D⟩_{L,η} ≤ Z_b Re Y_lossy(η) ≤ Z_b Re Y_{elastic,M_R}(η)`. -/
theorem thm_3_damping_finite_bandwidth (V : ViscoelasticProfile) :
    (∀ ω : ℝ, 0 ≤ lossyDissipation V ω) ∧
    (∀ η : ℝ, 0 < η →
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2)
        (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * lossyDissipation V ω)
        (Ioi (0 : ℝ)) volume ∧
      lorentzAvg η (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) =
        V.Z_b * (lossyMobility V (η : ℂ)).re - V.Z_b * lorentzAvg η (lossyDissipation V) ∧
      lorentzAvg η (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
        V.Z_b * (lossyMobility V (η : ℂ)).re ∧
      V.Z_b * (lossyMobility V (η : ℂ)).re ≤
        V.Z_b * (lossyMobility V.relaxedElastic (η : ℂ)).re) :=
  theorem_damping_finite_bandwidth V

/-- **Theorem 3 & Abstract (Direct comparison to the relaxed elastic Lorentzian mean):**
For the relaxed elastic reference profile `V.relaxedElastic` (`r = 0`, `η_KV = 0`, `ν = 0`),
internal dissipation vanishes identically (`D_relaxed(ω) = 0`), so
`⟨|A_lossy|²⟩_{L,η} ≤ ⟨|A_{elastic,M_R}|²⟩_{L,η}` for every `η > 0`. -/
theorem thm_3_damping_relaxed_mean_comparison (V : ViscoelasticProfile) :
    (∀ ω : ℝ, lossyDissipation V.relaxedElastic ω = 0) ∧
    (∀ η : ℝ, 0 < η →
      lorentzAvg η (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
        lorentzAvg η (fun ω => ‖lossyAmp V.relaxedElastic (-Complex.I * (ω : ℂ))‖ ^ 2)) := by
  have hdiss0 : ∀ ω : ℝ, lossyDissipation V.relaxedElastic ω = 0 := by
    intro ω
    unfold lossyDissipation
    have hmod : ∀ z : ℝ, (boltzmannModulus V.relaxedElastic z (-Complex.I * (ω : ℂ))).im = 0 := by
      intro z
      simp [boltzmannModulus, ViscoelasticProfile.relaxedElastic, Measure.restrict_zero]
    have hfun : ∀ z : ℝ,
        (ω * -(boltzmannModulus V.relaxedElastic z (-Complex.I * (ω : ℂ))).im /
          ‖boltzmannModulus V.relaxedElastic z (-Complex.I * (ω : ℂ))‖ ^ 2) *
          ‖lossyForcedF V.relaxedElastic (-Complex.I * (ω : ℂ)) z‖ ^ 2 +
        V.relaxedElastic.r z * ‖lossyForcedV V.relaxedElastic (-Complex.I * (ω : ℂ)) z‖ ^ 2 = 0 := by
      intro z
      rw [hmod z]
      simp [ViscoelasticProfile.relaxedElastic]
    simp only [hfun, intervalIntegral.integral_zero]
  refine ⟨hdiss0, fun η hη => ?_⟩
  have hV := (theorem_damping_finite_bandwidth V).2 η hη
  have hR := (theorem_damping_finite_bandwidth V.relaxedElastic).2 η hη
  have havg0 : lorentzAvg η (lossyDissipation V.relaxedElastic) = 0 := by
    unfold lorentzAvg
    simp [hdiss0]
  have hReq : lorentzAvg η (fun ω => ‖lossyAmp V.relaxedElastic (-Complex.I * (ω : ℂ))‖ ^ 2) =
      V.Z_b * (lossyMobility V.relaxedElastic (η : ℂ)).re := by
    have h := hR.2.2.1
    rw [havg0, mul_zero, sub_zero] at h
    exact h
  rw [hReq]
  exact hV.2.2.2.1.trans hV.2.2.2.2

/-- **Theorem 3 (Wide-band unrelaxed cap and Kelvin–Voigt zero limit):**
For any `V : ViscoelasticProfile`:
(i) If `η_KV ≡ 0`, `M_U` and `ρ` have positive right Lebesgue limits `M_U0, ρ_0` at `0⁺`, and
`ν_z` is uniformly tight near `0`, then `limsup cesaroAvg Ω (|A_lossy|²) ≤ Z_b / √(ρ_0 M_U0)`.
(ii) If `η_KV ≥ η₀ > 0` on `[0, δ]` (`0 < δ ≤ H`), then `cesaroAvg Ω (|A_lossy|²) → 0`. -/
theorem thm_3_damping_wideband (V : ViscoelasticProfile) :
    ((∀ z : ℝ, V.η_KV z = 0) →
      ∀ (M_U0 ρ_0 : ℝ), 0 < M_U0 → 0 < ρ_0 →
      HasRightLebesgueLimit (unrelaxedModulus V) 0 M_U0 →
      HasRightLebesgueLimit V.ρ 0 ρ_0 →
      IsUniformlyTightNearZero V →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ (Ω : ℝ) in atTop,
          cesaroAvg Ω (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
            V.Z_b / Real.sqrt (ρ_0 * M_U0) + ε) ∧
    (∀ (δ η₀ : ℝ), 0 < δ → δ ≤ V.H → 0 < η₀ →
      (∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) δ), η₀ ≤ V.η_KV z) →
      Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2))
        atTop (𝓝 0)) :=
  ⟨fun hKV _ _ hMU hρ hLM hLρ ht => theorem_damping_wideband_unrelaxed V hKV hMU hρ hLM hLρ ht,
   fun _ _ hδ hδH hη₀ hpos => theorem_damping_wideband_kelvin_voigt V hδ hδH hη₀ hpos⟩

/-- **Proposition 1 (`prop:unrelaxed`, dispersion counterexample against unrelaxed modulus `M_U`):**
The explicit single-layer Zener solid (`h = 0.5, ρ₁ = 1.8, M_R = 1, M_U = 4, γ = 50, Z_b = 10`)
at `η = 1` strictly exceeds the unrelaxed elastic value while obeying Theorem 3. -/
theorem prop_1_unrelaxed_counterexample
    (hh : (0 : ℝ) < 1 / 2) (hρ : (0 : ℝ) < 9 / 5) (hMR : (0 : ℝ) < 1)
    (hMU : (1 : ℝ) ≤ 4) (hM4 : (0 : ℝ) < 4) (hγ : (0 : ℝ) < 50) (hZb : (0 : ℝ) < 10) :
    let V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
    let V_U := zenerLayerProfile (1 / 2) (9 / 5) 4 4 50 10 hh hρ hM4 le_rfl hγ hZb
    lorentzAvg 1 (fun ω => ‖lossyAmp V_U (-Complex.I * (ω : ℂ))‖ ^ 2) <
      lorentzAvg 1 (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ∧
    lorentzAvg 1 (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
      V.Z_b * (lossyMobility V 1).re ∧
    V.Z_b * (lossyMobility V 1).re ≤
      V.Z_b * (lossyMobility V.relaxedElastic 1).re :=
  proposition_unrelaxed_counterexample hh hρ hMR hMU hM4 hγ hZb

/-- **Remark 2 (Shallow-water series bottom friction duality, also in Abstract):**
For any shallow-water channel with bounded linear bottom friction `r ≥ 0` and its lossless
counterpart (`r = 0`), friction subtracts a nonnegative dissipation deficit below `Z₀ Y_friction(η)`,
reverses `Y_lossless(η) ≤ Y_friction(η)`, and stays capped by Green's law in the wide-band limit. -/
theorem rem_2_shallow_water_friction (W W_lossless : ShallowWaterFrictionProfile)
    (hsame : W_lossless.toShallowWaterProfile = W.toShallowWaterProfile)
    (hr0 : ∀ x : ℝ, W_lossless.r x = 0) :
    (∀ ω : ℝ, 0 ≤ frictionDissipation W ω) ∧
    (∀ η : ℝ, 0 < η →
      lorentzAvg η (fun ω => ‖frictionAmp W (-Complex.I * (ω : ℂ))‖ ^ 2) =
        frictionOceanZ W * (frictionMobility W (η : ℂ)).re -
          frictionOceanZ W * lorentzAvg η (frictionDissipation W) ∧
      lorentzAvg η (fun ω => ‖frictionAmp W (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
        frictionOceanZ W * (frictionMobility W (η : ℂ)).re ∧
      (frictionMobility W_lossless (η : ℂ)).re ≤ (frictionMobility W (η : ℂ)).re) ∧
    (∀ (h_c b_c : ℝ), 0 < h_c → 0 < b_c →
      HasRightLebesgueLimit W.h 0 h_c →
      HasRightLebesgueLimit W.b 0 b_c →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ (Ω : ℝ) in atTop,
          cesaroAvg Ω (fun ω => ‖frictionAmp W (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
            (W.b₀ / b_c) * Real.sqrt (W.h₀ / h_c) + ε) :=
  remark_shallow_water_friction W W_lossless hsame hr0

/-- **Theorem 4(a) (Unconditional coupled P–SV and 3D anisotropic matrix amplification law):**
For any uniformly subcritical, uniformly elliptic, bounded measurable `P : StrohProfile m`
(`m > 0`, matching a uniform basement for `z ≥ H > 0`), the energy-density matrix `Q(z, p)` is
uniformly SPD, the real downgoing (`f = Z_dn v`) and upgoing (`f = -Z_up v`) basement impedances
`Z_dn, Z_up` exist uniquely with strictly positive-definite symmetric parts (`Sym Z_dn > 0`,
`Sym Z_up > 0`) and invertible determinants, and for them: `Y(s, p)` is holomorphic on a
neighborhood of `overline(ℂ₊)` with `Herm Y > 0` on `ℂ₊`, `Z_dn(-p) = Z_dn(p)ᵀ` and
`Y(s, -p) = Y(s, p)ᵀ` for all `s` with `0 ≤ s.re`,
`A(ω, p) Herm(Z_dn⁻¹) A(ω, p)ᴴ = Herm Y(-iω, p)`, and the finite-bandwidth matrix Poisson law
(2.24) holds for all `η > 0`. -/
theorem thm_4a_matrix_law {m : ℕ} (P : StrohProfile m) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z : ℝ,
        loewnerLeReal (c₁ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) (P.energyMatrix z) ∧
        loewnerLeReal (P.energyMatrix z) (c₂ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))) ∧
    (∃! Z_dn : Matrix (Fin m) (Fin m) ℝ,
      IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn) ∧
    (∃! Z_up : Matrix (Fin m) (Fin m) ℝ,
      IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up) ∧
    (∀ (Z_dn Z_up : Matrix (Fin m) (Fin m) ℝ),
      IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn →
      IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up →
      (symPart Z_dn).PosDef ∧ IsUnit Z_dn.det ∧
      (symPart Z_up).PosDef ∧ IsUnit Z_up.det ∧
      (∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 0 ≤ s.re} ⊆ U ∧
        ∀ i j : Fin m, DifferentiableOn ℂ (fun s => P.mobility Z_dn s i j) U) ∧
      (∀ s : ℂ, 0 < s.re → (hermPart (P.mobility Z_dn s)).PosDef) ∧
      (IsDowngoingImpedance (P.negSlowness.Sblock P.H) (P.negSlowness.Bblock P.H)
          (P.negSlowness.Ablock P.H) Z_dnᵀ ∧
        ∀ s : ℂ, 0 ≤ s.re → P.negSlowness.mobility Z_dnᵀ s = (P.mobility Z_dn s)ᵀ) ∧
      (∀ ω : ℝ,
        let ZinvC := (Z_dn.map Complex.ofReal)⁻¹
        P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ =
          hermPart (P.mobility Z_dn (-Complex.I * (ω : ℂ)))) ∧
      (∀ (η : ℝ), 0 < η → ∀ (i j : Fin m),
        let ZinvC := (Z_dn.map Complex.ofReal)⁻¹
        let F : ℝ → ℂ := fun ω =>
          (P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ) i j
        Integrable (fun ω : ℝ => ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * F ω) volume ∧
        ((1 / Real.pi : ℝ) : ℂ) *
          (∫ ω : ℝ, ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * F ω) =
          hermPart (P.mobility Z_dn (η : ℂ)) i j)) := by
  have hQ := stroh_energyMatrix_uniform_posDef P
  have hZ := stroh_basement_impedances_existsUnique P
  refine ⟨hQ, hZ.1, hZ.2.1, fun Z_dn Z_up hZdn hZup => ?_⟩
  have hA := theorem_matrix_part_a P hZdn hZup
  have hPdn := hZ.2.2.1 Z_dn hZdn
  have hPup := hZ.2.2.2 Z_up hZup
  exact ⟨hPdn.1, hPdn.2, hPup.1, hPup.2, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩

/-- **Theorem 4(b) (Wide-band matrix layer-independence):**
For any `P : StrohProfile m` with right-continuous `(ρ, T, R, Γ)` at `z = 0⁺`, basement
impedances `Z_dn` (`f = Z_dn v`), `Z_up` (`f = -Z_up v`), and downgoing surface half-space
impedance `Z_surf` at `z = 0`, the two-sided Cesàro average of
`A(ω, p) Herm(Z_{b,dn}⁻¹) A(ω, p)ᴴ` (with outcrop-normalized `A = T_v T_bare⁻¹`) converges to
`Herm(Z_surf⁻¹)`. -/
theorem thm_4b_matrix_wideband {m : ℕ} (P : StrohProfile m)
    {Z_dn Z_up Z_surf : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    (hZup : IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up)
    (hZsurf : IsDowngoingImpedance (P.Sblock 0) (P.Bblock 0) (P.Ablock 0) Z_surf)
    (hρ_rc : ContinuousWithinAt P.ρ (Ici (0 : ℝ)) 0)
    (hT_rc : ∀ i j : Fin m, ContinuousWithinAt (fun z => P.Tmat z i j) (Ici (0 : ℝ)) 0)
    (hR_rc : ∀ i j : Fin m, ContinuousWithinAt (fun z => P.Rmat z i j) (Ici (0 : ℝ)) 0)
    (hΓ_rc : ∀ i j : Fin m, ContinuousWithinAt (fun z => P.Γmat z i j) (Ici (0 : ℝ)) 0) :
    ∀ i j : Fin m,
      let ZinvC := (Z_dn.map Complex.ofReal)⁻¹
      let ZsurfInvC := (Z_surf.map Complex.ofReal)⁻¹
      let F : ℝ → ℂ := fun ω =>
        (P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ) i j
      Tendsto (fun Ω : ℝ => ((1 / (2 * Ω) : ℝ) : ℂ) * ∫ ω in (-Ω)..Ω, F ω)
        atTop (𝓝 (hermPart ZsurfInvC i j)) :=
  theorem_matrix_part_b_wideband P hZdn hZup hZsurf hρ_rc hT_rc hR_rc hΓ_rc

/-- **Theorem 4(c) (Cherkaev–Gibiansky variational principles and two-sided Loewner bounds):**
For any `P : StrohProfile m`, downgoing basement impedance `Z_dn`, and `η > 0`: over
`IsTrialField` pairs, `cgDirichlet` (with `v_e(0) = v₀`, `f_o(0) = 0`) and `cgThomson` (with
`f_e(0) = f₀`) attain exact minima `v₀ᵀ Y_H⁻¹ v₀` and `f₀ᵀ Y_H f₀` where `Y_H = Sym(Re Y(η))`,
and any `IsTrialField` matrix trial fields `V, F` with `V(0) = F(0) = I_m` yield the closed-form
Loewner bracket (2.29). -/
theorem thm_4c_matrix_cherkaev_gibiansky {m : ℕ} (P : StrohProfile m)
    {Z_dn : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    {η : ℝ} (hη : 0 < η) :
    let Y_H : Matrix (Fin m) (Fin m) ℝ :=
      symPart (Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re)
    (∀ v₀ : Fin m → ℝ,
      (∀ v_e f_o v_e' f_o' : ℝ → Fin m → ℝ,
        IsTrialField v_e v_e' → IsTrialField f_o f_o' →
        v_e 0 = v₀ → f_o 0 = 0 →
        dotProduct v₀ (Y_H⁻¹.mulVec v₀) ≤ cgDirichlet P η v_e f_o v_e' f_o') ∧
      (∃ v_e f_o v_e' f_o' : ℝ → Fin m → ℝ,
        IsTrialField v_e v_e' ∧ IsTrialField f_o f_o' ∧
        v_e 0 = v₀ ∧ f_o 0 = 0 ∧
        cgDirichlet P η v_e f_o v_e' f_o' = dotProduct v₀ (Y_H⁻¹.mulVec v₀))) ∧
    (∀ f₀ : Fin m → ℝ,
      (∀ f_e v_o f_e' v_o' : ℝ → Fin m → ℝ,
        IsTrialField f_e f_e' → IsTrialField v_o v_o' →
        f_e 0 = f₀ →
        dotProduct f₀ (Y_H.mulVec f₀) ≤ cgThomson P η f_e v_o f_e' v_o') ∧
      (∃ f_e v_o f_e' v_o' : ℝ → Fin m → ℝ,
        IsTrialField f_e f_e' ∧ IsTrialField v_o v_o' ∧
        f_e 0 = f₀ ∧
        cgThomson P η f_e v_o f_e' v_o' = dotProduct f₀ (Y_H.mulVec f₀))) ∧
    (∀ (V V' F F' : ℝ → Matrix (Fin m) (Fin m) ℝ),
      V 0 = 1 → F 0 = 1 →
      (∀ j : Fin m, IsTrialField (fun z i => V z i j) (fun z i => V' z i j)) →
      (∀ j : Fin m, IsTrialField (fun z i => F z i j) (fun z i => F' z i j)) →
      let L_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
        ∫ z in Ioi (0 : ℝ),
          (η • ((V z)ᵀ * P.Ablock z * V z) +
           (1 / η) • ((V' z)ᵀ * (P.energyMatrix z)⁻¹.toBlocks₂₂ * V' z)) i j
      let U_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
        ∫ z in Ioi (0 : ℝ),
          (η • ((F z)ᵀ * P.Sblock z * F z) +
           (1 / η) • ((F' z)ᵀ * (P.energyMatrix z)⁻¹.toBlocks₁₁ * F' z)) i j
      loewnerLeReal L_mat⁻¹ Y_H ∧ loewnerLeReal Y_H U_mat) :=
  ⟨(theorem_matrix_part_c_cg P hZdn hη).1,
   (theorem_matrix_part_c_cg P hZdn hη).2,
   fun V V' F F' hV0 hF0 hVa hFa => theorem_matrix_part_c_loewner P hZdn hη V V' F F' hV0 hF0 hVa hFa⟩

/-- **Proposition 2 (`prop:fastlayer`, sharpness of layer-by-layer subcriticality):**
(i) For the fixed supercritical oblique-SH surface-layer tuple
`(ρ₁ = 3, β₁ = 7, h₁ = 2, ρ_b = 14/5, β_b = 7/2, p = 1/5)`, `supercriticalSHDenom` has an infinite
sequence of positive real zeros `s_k > 0` and `Y(2) < 0`.
(ii) For the explicit three-layer coupled 2D P–SV stack with a fast middle layer, `det D(s)` has a
positive real zero `s_* ∈ (61/4, 31/2)` and `Y_{zz}(61/4) < 0`. -/
theorem prop_2_fastlayer_sharpness :
    (let ρ₁ : ℝ := 3; let β₁ : ℝ := 7; let h₁ : ℝ := 2
     let ρ_b : ℝ := 14 / 5; let β_b : ℝ := 7 / 2; let p : ℝ := 1 / 5
     let κ₁ := Real.sqrt (p ^ 2 - β₁⁻¹ ^ 2); let μ₁ := ρ₁ * β₁ ^ 2
     let Z_b := ρ_b * β_b * Real.sqrt (1 - p ^ 2 * β_b ^ 2)
     (∀ k : ℕ,
       let s_k := (h₁ * κ₁)⁻¹ * (Real.arctan (Z_b / (μ₁ * κ₁)) + (k : ℝ) * Real.pi)
       0 < s_k ∧ supercriticalSHDenom ρ₁ β₁ h₁ ρ_b β_b p s_k = 0) ∧
     supercriticalSHMobility ρ₁ β₁ h₁ ρ_b β_b p 2 < 0) ∧
    (let Zdn := isotropicPSVBsmtZdn (14 / 5) 6 (7 / 2) (3 / 20)
     let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
       let Φ := psvCounterexamplePropagator s
       Zdn * Φ.toBlocks₁₁ - Φ.toBlocks₂₁
     let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
       let Φ := psvCounterexamplePropagator s
       (D s)⁻¹ * (Φ.toBlocks₂₂ - Zdn * Φ.toBlocks₁₂)
     (∃ s_star : ℝ, 61 / 4 < s_star ∧ s_star < 31 / 2 ∧ (D s_star).det = 0) ∧
     (Y (61 / 4)) 1 1 < 0) :=
  ⟨proposition_fastlayer_sh, proposition_fastlayer_psv⟩

end WaveAmp.Paper
