-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.DefsInternal
public import WaveAmp.Proofs.HeatKernel3D
public import WaveAmp.Proofs.Footprint3D

/-!
# Library Statements for Theorem 5 (3D Heat-Kernel, Topography, and Finite-Footprint Resolvent)

Assembles the formalized statements of Theorem 5 (parts (a), (b), and (c)) together with their
non-vacuity witnesses. These theorems are proved in the library (`WaveAmp.Proofs.HeatKernel3D`,
`WaveAmp.Proofs.Footprint3D`) from assumed spectral, parabolic blow-up, and abstract Hilbert-space
trace input structures and are omitted from `RegistryChallenge.lean` / `comparator.json`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp.Paper

/-- **Theorem 5(a) (3D heat-kernel bound and equality from spectral decomposition):**
Given the spectral/scattering decomposition `S : HeatKernelSpectralData d` (`d ∈ {1, 2, 3}`,
citing Wilcox 1975; Yafaev 2010), for every `t > 0` the Gaussian- and direction-averaged squared
amplification is bounded above by `K_t(x, x) / K_t^{flat}(0, 0)`, with exact equality when
`μ_other([0, ∞)) = 0`. -/
theorem thm_5a_3d_heat_kernel {d : ℕ} (S : HeatKernelSpectralData d) {t : ℝ} (ht : 0 < t) :
    ((∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) * S.ampSqDir ω) /
      (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2))) ≤
      S.K t / flatHeatKernel d S.ρ₀ S.c₀ t ∧
    (S.μ_other (Ici (0 : ℝ)) = 0 →
      ((∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) * S.ampSqDir ω) /
        (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2))) =
        S.K t / flatHeatKernel d S.ρ₀ S.c₀ t) :=
  theorem_3d_part_a S ht

/-- **Theorem 5(a) (Piecewise-constant face-adjacency propagation lemma):**
On any face-connected subdomain partition, vanishing on an exterior subdomain `i₀` propagates
across shared `(d-1)`-faces to every subdomain. -/
theorem thm_5a_piecewise_constant_face_propagation {ι : Type*} (adj : ι → ι → Prop)
    (hconn : ∀ i j : ι, Relation.ReflTransGen adj i j)
    (vanishes : ι → Prop)
    {i₀ : ι} (hext : vanishes i₀)
    (hstep : ∀ i j : ι, adj i j → vanishes i → vanishes j) :
    ∀ i : ι, vanishes i :=
  piecewise_constant_face_propagation adj hconn vanishes hext hstep

/-- **Theorem 5(b) (Wide-band topographic and `c^{-d}` scaling via Karamata Tauberian theorem):**
Given `S : HeatKernelSpectralData d` and cited parabolic blow-up locality `C : ConeBlowupData d S`
(Mosco 1994; Kuwae–Shioya 2003; Davies 1989), the short-time heat-kernel ratio converges to
`(|S^{d-1}_+| / Θ_loc) (ρ₀ c₀^d / (ρ_x c_x^d))`, which upper-bounds the wide-band directional
average (and equals its limit when `μ_other([0, ∞)) = 0`). -/
theorem thm_5b_3d_topography {d : ℕ} (S : HeatKernelSpectralData d) (C : ConeBlowupData d S) :
    let limitVal := (hemisphereArea d / C.Θ_loc) * ((S.ρ₀ * S.c₀ ^ d) / (C.ρ_x * C.c_x ^ d))
    Tendsto (fun t : ℝ => S.K t / flatHeatKernel d S.ρ₀ S.c₀ t) (𝓝[>] (0 : ℝ)) (𝓝 limitVal) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (Ω : ℝ) in atTop,
        ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω) ≤ limitVal + ε) ∧
    (S.μ_other (Ici (0 : ℝ)) = 0 →
      Tendsto (fun Ω : ℝ => ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * S.ampSqDir ω))
        atTop (𝓝 limitVal)) :=
  theorem_3d_part_b S C

/-- **Theorem 5(b) (Specializations: 2D ridge `π/θ`, 3D peak `2π/Θ_peak`, and `c^{-d}` scaling):** -/
theorem thm_5b_3d_topography_specializations {ρ₀ c₀ c_x θ Θ_peak : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hcx : 0 < c_x) (hθ : 0 < θ) (hΘ : 0 < Θ_peak) :
    ((hemisphereArea 2 / θ) * ((ρ₀ * c₀ ^ 2) / (ρ₀ * c₀ ^ 2)) = Real.pi / θ) ∧
    ((hemisphereArea 3 / Θ_peak) * ((ρ₀ * c₀ ^ 3) / (ρ₀ * c₀ ^ 3)) = 2 * Real.pi / Θ_peak) ∧
    (∀ d : ℕ, d = 1 ∨ d = 2 ∨ d = 3 →
      (hemisphereArea d / hemisphereArea d) * ((ρ₀ * c₀ ^ d) / (ρ₀ * c_x ^ d)) =
        (c₀ / c_x) ^ d) ∧
    (∀ ρ_x : ℝ, 0 < ρ_x →
      (hemisphereArea 2 / hemisphereArea 2) * ((ρ₀ * c₀ ^ 2) / (ρ_x * c_x ^ 2)) =
        (ρ₀ * c₀ ^ 2) / (ρ_x * c_x ^ 2)) :=
  theorem_3d_part_b_specializations hρ₀ hc₀ hcx hθ hΘ

/-- Concrete flat half-space witness establishing joint consistency of `HeatKernelSpectralData`
and `ConeBlowupData`. -/
theorem thm_5a_witness_flat_halfSpace {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) :
    ∃ (S : HeatKernelSpectralData d) (C : ConeBlowupData d S),
      S.ρ₀ = ρ₀ ∧ S.c₀ = c₀ ∧ S.μ_other (Ici (0 : ℝ)) = 0 ∧
      C.Θ_loc = hemisphereArea d ∧ C.ρ_x = ρ₀ ∧ C.c_x = c₀ :=
  witness_flat_halfSpace_3d hd hρ₀ hc₀

/-- **Theorem 5(c) (Finite-footprint 3D resolvent mobility, variational max, and monotonicity):** -/
theorem thm_5c_3d_footprint {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) {φ : B} (hφ : φ ≠ 0) :
    ∃ Y_φ : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        (∃! p : V × V, IsComplexFootprintSol F φ s p.1 p.2) ∧
        (∀ p : V × V, IsComplexFootprintSol F φ s p.1 p.2 →
          Y_φ s = ((@inner ℝ B _ φ (F.trace p.1) : ℝ) : ℂ) +
            Complex.I * ((@inner ℝ B _ φ (F.trace p.2) : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ Y_φ {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → 0 < (Y_φ s).re) ∧
      (∀ η : ℝ, 0 < η → (Y_φ (η : ℂ)).im = 0) ∧
      (∀ η : ℝ, 1 ≤ η → (Y_φ (η : ℂ)).re ≤ F.C_D * ‖φ‖ ^ 2) ∧
      (∃ μ_φ : Measure ℝ,
        Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ_φ ∧
        ∀ η : ℝ, 0 < η →
          (Y_φ (η : ℂ)).re = (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) ∂μ_φ) ∧
      (∀ η : ℝ, 0 < η →
        (∀ v : V, footprintObjective F φ η v ≤ (Y_φ (η : ℂ)).re) ∧
        (∃ v_η : V, IsRealFootprintSol F φ η v_η ∧
          footprintObjective F φ η v_η = (Y_φ (η : ℂ)).re)) :=
  theorem_3d_part_c F hφ

/-- **Theorem 5(c) (Half-line `[0, ∞)` `2/π` Herglotz–Poisson measure normalization):** -/
theorem thm_5c_3d_footprint_halfline_measure {Y_re : ℝ → ℝ} {μ_φ : Measure ℝ}
    (hint : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ_φ)
    (hrep : ∀ η : ℝ, 0 < η →
      Y_re η = (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) ∂μ_φ) :
    ∃ ν_φ : Measure ℝ,
      IntegrableOn (fun ω : ℝ => (1 + ω ^ 2)⁻¹) (Ici (0 : ℝ)) ν_φ ∧
      ∀ η : ℝ, 0 < η →
        Y_re η = (2 / Real.pi) * ∫ ω in Ici (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) ∂ν_φ :=
  theorem_3d_part_c_halfline_measure hint hrep

/-- **Theorem 5(c) (Body-wave spectral lower bound (2.33)):** -/
theorem thm_5c_3d_footprint_body_lower {Y_η : ℝ} {μ_other : Measure ℝ} {f_body : ℝ → ℝ}
    {η : ℝ} (hη : 0 < η)
    (hf_nonneg : ∀ ω : ℝ, 0 ≤ f_body ω)
    (hf_int : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f_body ω) (Ioi (0 : ℝ)) volume)
    (hother_int : IntegrableOn (fun ω : ℝ => η / (η ^ 2 + ω ^ 2)) (Ici (0 : ℝ)) μ_other)
    (hdecomp : Y_η =
      (2 / Real.pi) * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_body ω) +
      (2 / Real.pi) * (∫ ω in Ici (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) ∂μ_other)) :
    (2 / Real.pi) * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_body ω) ≤ Y_η :=
  theorem_3d_part_c_body_lower hη hf_nonneg hf_int hother_int hdecomp

/-- Concrete non-vacuity witness for `FootprintResolventSpace`. -/
theorem thm_5c_witness_footprint_space {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ F : FootprintResolventSpace ℝ ℝ, F.κ_min = min κ ρ ∧ F.ρ_min = ρ :=
  witness_footprint_space hκ hρ

/-- **Theorem 5(c) (Monotonicity in `(κ, ρ)` on a fixed domain):** -/
theorem thm_5c_3d_footprint_monotone {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F₁ F₂ : FootprintResolventSpace V B) (φ : B)
    (htrace : F₁.trace = F₂.trace)
    (ha_le : ∀ v : V, F₁.aForm v v ≤ F₂.aForm v v)
    (hm_le : ∀ v : V, F₁.mForm v v ≤ F₂.mForm v v)
    {η : ℝ} (hη : 0 < η) {v₁ v₂ : V}
    (hv₁ : IsRealFootprintSol F₁ φ η v₁) (hv₂ : IsRealFootprintSol F₂ φ η v₂) :
    @inner ℝ B _ φ (F₂.trace v₂) ≤ @inner ℝ B _ φ (F₁.trace v₁) :=
  theorem_3d_part_c_monotone F₁ F₂ φ htrace ha_le hm_le hη hv₁ hv₂

end WaveAmp.Paper
