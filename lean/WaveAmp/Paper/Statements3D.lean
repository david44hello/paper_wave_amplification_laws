-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.DefsInternal
public import WaveAmp.Proofs.HeatKernel3D
public import WaveAmp.Proofs.Footprint3D
public import WaveAmp.Proofs.Trace3D
public import WaveAmp.Proofs.Theorem5OwnSteps

/-!
# Library Statements for Theorem 5 (3D Heat-Kernel, Topography, and Finite-Footprint Resolvent)

Assembles all formalized statements of Theorem 5 (parts (a), (b), and (c)) together with
compiled non-vacuity witnesses (`WaveAmp.Proofs.HeatKernel3D`, `WaveAmp.Proofs.Footprint3D`,
`WaveAmp.Proofs.Trace3D`, `WaveAmp.Proofs.Theorem5OwnSteps`), with zero custom axioms. Four
declarations take no external inputs; ten take explicit typed inputs consisting of 3 general
published 3D PDE theorem propositions and 5 sets of data.
- The spectral formula for the heat kernel and the incoming wave density in
  `WilcoxYafaevScatteringData` use an abstract direction space and measure.
- In `WilcoxYafaevNoSingCont`, absence of singular continuous spectrum and completeness
  of the incoming waves enter via the implication that the remaining measure vanishes on
  `[0, ∞)` if there are no nonnegative eigenvalues (Wilcox 1975 and Yafaev 2010).
- `WilcoxYafaevFootprintData` supplies the spectral formula in weak form for truncated
  trace loads (form-dual version, with Reed–Simon I Thm VIII.6 and Kato Ch. VI Thm 2.1
  as background), abstract spectral coordinates,
  subsequence continuity, localized bulk expansion, cutoff and local wave traces,
  and an exterior decomposition into two unit phases and a power-bounded remainder.
  Lean proves the reduction of the weak mobility equation to the resolvent form.
- Rellich's exterior theorem (`RellichExteriorTheorem` — Wilcox 1975 Thm 3.5; Colton–Kress 2019
  Thm 2.14);
- Weyl's lemma + real-analytic Helmholtz unique continuation (`WeakHelmholtzUCP` — Colton–Kress
  2019 §2.1) and smooth elliptic unique continuation (`SmoothEllipticUCP` — Aronszajn 1957;
  Colton–Kress 2019);
- `MoscoDaviesBlowupData` supplies convergence of the unit-time semigroup tests on compact
  sets (Mosco 1994 and Kuwae–Shioya 2003), kernel continuity, uniform Hölder estimates
  (Davies 1989), and the polar Bessel expansion with summability at a fixed radius
  (Cheeger 1983 §3 and Carslaw–Jaeger 1959). The open set contains a positive ray.
- `GrisvardHalfSpaceTraceData` supplies a linear trace with dense range, together with core
  and exterior multiplicative bounds (Grisvard 1985 Thm 1.5.1.10 and Evans §5.5).

These theorems remain library statements omitted from `RegistryChallenge.lean` / `comparator.json`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology
open WaveAmp.Thm5

namespace WaveAmp.Paper

/-- **Theorem 5(a) (3D heat-kernel upper bound from Wilcox/Yafaev scattering expansion):**
Given the cited unnormalized Wilcox (1975) / Yafaev (2010) scattering expansion
`W : WilcoxYafaevScatteringData d α` (`d ∈ {1, 2, 3}`), derives the normalized body-wave spectral
decomposition under `A := ψ / 2` (`4 |S^{d-1}_+| / ((2π)^d ρ₀ c₀^d)`) and proves that for every
`t > 0` the Gaussian- and direction-averaged squared amplification is bounded above by
`K_t(x, x) / K_t^{flat}(0, 0)`. -/
theorem thm_5a_3d_heat_kernel {d : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData d α) {t : ℝ} (ht : 0 < t) :
    ((∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2) * W.ampSqDir ω) /
      (∫ ω in Ioi (0 : ℝ), ω ^ (d - 1) * Real.exp (-t * ω ^ 2))) ≤
      W.K t / flatHeatKernel d W.ρ₀ W.c₀ t := by
  obtain ⟨hρ, hc, hK, _, hamp⟩ := W.toHeatKernelSpectralData_spec
  have h := (theorem_3d_part_a W.toHeatKernelSpectralData ht).1
  rwa [hρ, hc, hK, hamp] at h

/-- **Theorem 5(a) (Exact equality for piecewise-constant compact perturbations of `ℝ^d_+`):**
On any half-space perturbation `D` of `ℝ^{k+1}_+` outside `B_R` partitioned into finitely or
countably many connected piecewise-constant subdomains `(Ω_i, ρ_i, κ_i)` connected by shared
open-ball overlaps with an exterior subdomain `i₀`, given the listed scattering, Rellich, and
weak Helmholtz unique-continuation inputs (`WilcoxYafaevScatteringData`, `WilcoxYafaevNoSingCont`,
`RellichExteriorTheorem`, `WeakHelmholtzUCP`), **proves** `W.μ_other([0, ∞)) = 0` (via `λ = 0`
constant vanishing, `λ > 0` even reflection + Rellich, and adjacent-piece propagation) and
concludes **exact equality** in Theorem 5(a) (2.31) for every `t > 0`. -/
theorem thm_5a_3d_heat_kernel_eq_piecewise_constant {k : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData (k + 1) α)
    {D : Opens (Euc (k + 1))} {R : ℝ} (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = W.ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = W.ρ₀ * W.c₀ ^ 2)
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
    (hrellich : RellichExteriorTheorem (k + 1))
    (hucp : WeakHelmholtzUCP (k + 1))
    (hnosc : WilcoxYafaevNoSingCont D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd W.μ_other) :
    W.μ_other (Ici (0 : ℝ)) = 0 ∧
    ∀ t : ℝ, 0 < t →
      ((∫ ω in Ioi (0 : ℝ), ω ^ ((k + 1) - 1) * Real.exp (-t * ω ^ 2) * W.ampSqDir ω) /
        (∫ ω in Ioi (0 : ℝ), ω ^ ((k + 1) - 1) * Real.exp (-t * ω ^ 2))) =
        W.K t / flatHeatKernel (k + 1) W.ρ₀ W.c₀ t := by
  have hκ₀ : 0 < W.ρ₀ * W.c₀ ^ 2 := mul_pos W.hρ₀ (pow_pos W.hc₀ 2)
  have hμ0 : W.μ_other (Ici (0 : ℝ)) = 0 :=
    mu_other_eq_zero_piecewise_constant hD hρ_min hκ_min W.hρ₀ hκ₀ hρ_meas hκ_meas
      hρ_bd hκ_bd hρ_ext hκ_ext Ω ρ_sub κ_sub hκ_sub hΩD hΩ_conn hρ_sub hκ_sub_eq hcover
      adj hface hadj_conn hi₀_ext hrellich hucp hnosc
  refine ⟨hμ0, fun t ht => ?_⟩
  obtain ⟨hρ, hc, hK, hμ, hamp⟩ := W.toHeatKernelSpectralData_spec
  have h := (theorem_3d_part_a W.toHeatKernelSpectralData ht).2 (hμ.symm ▸ hμ0)
  rwa [hρ, hc, hK, hamp] at h

/-- **Theorem 5(a) (Exact equality for smooth compact perturbations of `ℝ^d_+`):**
On any half-space perturbation `D` of `ℝ^{k+1}_+` outside `B_R` with smooth uniformly elliptic
`(ρ, κ)` constant outside `B_R`, given the listed scattering, Rellich, and smooth elliptic
unique-continuation inputs (`WilcoxYafaevScatteringData`, `WilcoxYafaevNoSingCont`,
`RellichExteriorTheorem`, `SmoothEllipticUCP`), **proves** `W.μ_other([0, ∞)) = 0` and
concludes **exact equality** in Theorem 5(a) (2.31) for every `t > 0`. -/
theorem thm_5a_3d_heat_kernel_eq_smooth {k : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData (k + 1) α)
    {D : Opens (Euc (k + 1))} {R : ℝ} (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D : Set (Euc (k + 1))))
    (hκ_cd : ContDiffOn ℝ (⊤ : ℕ∞) κ (D : Set (Euc (k + 1))))
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = W.ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = W.ρ₀ * W.c₀ ^ 2)
    (hrellich : RellichExteriorTheorem (k + 1))
    (hsmooth_ucp : SmoothEllipticUCP (k + 1))
    (hnosc : WilcoxYafaevNoSingCont D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd W.μ_other) :
    W.μ_other (Ici (0 : ℝ)) = 0 ∧
    ∀ t : ℝ, 0 < t →
      ((∫ ω in Ioi (0 : ℝ), ω ^ ((k + 1) - 1) * Real.exp (-t * ω ^ 2) * W.ampSqDir ω) /
        (∫ ω in Ioi (0 : ℝ), ω ^ ((k + 1) - 1) * Real.exp (-t * ω ^ 2))) =
        W.K t / flatHeatKernel (k + 1) W.ρ₀ W.c₀ t := by
  have hκ₀ : 0 < W.ρ₀ * W.c₀ ^ 2 := mul_pos W.hρ₀ (pow_pos W.hc₀ 2)
  have hμ0 : W.μ_other (Ici (0 : ℝ)) = 0 :=
    mu_other_eq_zero_smooth hD hρ_min hκ_min W.hρ₀ hκ₀ hρ_meas hκ_meas hρ_cd hκ_cd
      hρ_bd hκ_bd hρ_ext hκ_ext hrellich hsmooth_ucp hnosc
  refine ⟨hμ0, fun t ht => ?_⟩
  obtain ⟨hρ, hc, hK, hμ, hamp⟩ := W.toHeatKernelSpectralData_spec
  have h := (theorem_3d_part_a W.toHeatKernelSpectralData ht).2 (hμ.symm ▸ hμ0)
  rwa [hρ, hc, hK, hamp] at h

/-- **Theorem 5(a) (Piecewise-constant face-crossing propagation proved from `WeakHelmholtzUCP`):**
On any face-connected subdomain partition `(Ω_i, ρ_i, κ_i)` of `D`, proves directly from Weyl's
lemma / weak Helmholtz unique continuation (`WeakHelmholtzUCP`) — with NO assumed `hstep` — that
a weak Neumann eigenfunction vanishing a.e. on an exterior subdomain `Ω_{i₀}` vanishes a.e. on
every subdomain `Ω_i`. -/
theorem thm_5a_piecewise_constant_face_propagation {d : ℕ} (hucp : WeakHelmholtzUCP d)
    {D : Opens (Euc d)} {ι : Type*} (Ω : ι → Opens (Euc d))
    {ρ κ : Euc d → ℝ} (ρ_sub κ_sub : ι → ℝ) {lam : ℝ}
    (hκ_sub : ∀ i, 0 < κ_sub i) (hΩD : ∀ i, Ω i ≤ D)
    (hΩ_conn : ∀ i, IsPreconnected (Ω i : Set (Euc d)))
    (hρ_sub : ∀ i, ∀ᵐ x ∂volume.restrict (Ω i : Set (Euc d)), ρ x = ρ_sub i)
    (hκ_sub_eq : ∀ i, ∀ᵐ x ∂volume.restrict (Ω i : Set (Euc d)), κ x = κ_sub i)
    (adj : ι → ι → Prop)
    (hface : ∀ i j, adj i j → ∃ B : Opens (Euc d),
      B ≤ D ∧ IsPreconnected (B : Set (Euc d)) ∧
      ((B ⊓ Ω i : Opens (Euc d)) : Set (Euc d)).Nonempty ∧
      ((B ⊓ Ω j : Opens (Euc d)) : Set (Euc d)).Nonempty ∧
      volume ((B : Set (Euc d)) \ ((Ω i : Set (Euc d)) ∪ (Ω j : Set (Euc d)))) = 0)
    (hadj_conn : ∀ i j : ι, Relation.ReflTransGen adj i j)
    {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu_loc : LocallyIntegrableOn u (D : Set (Euc d)) volume)
    (hg_loc : LocallyIntegrableOn g (D : Set (Euc d)) volume)
    (hwg : IsWeakGrad D u g)
    (heig : ∀ φ : Euc d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ (D : Set (Euc d)) →
      ∫ x in (D : Set (Euc d)),
        κ x * (∑ i : Fin d, g x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      lam * ∫ x in (D : Set (Euc d)), ρ x * u x * φ x)
    {i₀ : ι} (hu_i0 : u =ᵐ[volume.restrict (Ω i₀ : Set (Euc d))] 0) :
    ∀ i : ι, u =ᵐ[volume.restrict (Ω i : Set (Euc d))] 0 :=
  piecewise_constant_face_propagation adj hadj_conn
    (fun i => u =ᵐ[volume.restrict (Ω i : Set (Euc d))] 0) hu_i0 fun i j hij hui => by
      obtain ⟨B, hBD, hBconn, hBi, hBj, hBcov⟩ := hface i j hij
      exact face_step_of_weak_helmholtz_ucp hucp hBD (hΩD i) (hΩD j) hBconn (hΩ_conn j)
        hBi hBj (hκ_sub j) (hρ_sub j) (hκ_sub_eq j) hBcov hu_loc hg_loc hwg heig hui

/-- **Theorem 5(b) (Wide-band topographic and `c^{-d}` scaling via Karamata Tauberian theorem):**
Given the listed spectral-density input (`WilcoxYafaevScatteringData`) and the Mosco/Kuwae–Shioya
compact-set double-integral convergence, Davies Hölder estimates, and Cheeger/Carslaw–Jaeger
polar angular-mode Bessel expansion inputs (`MoscoDaviesBlowupData`, with NO radiality, NO
pointwise blow-up limit, and NO uniform mode-bound assumed), **proves** the pointwise limit
`t^{d/2} K(t) → M.K_cone_2 0 0`, **proves** the uniform summable envelope on `(0, r₀]` by
comparison with the nonnegative series at fixed radius `r₀ > 0`, **proves** that every higher
angular mode `m ≥ 1` (`μ_m ≥ 0` in `d = 1` with `ν_m = +1/2` when `μ_m = 0`, covering the
two-point whole-line link `Σ = {±1}`; `μ_m > 0` strictly in `d ≥ 2`) has strictly positive radial
exponent `2 ν_m - (d - 2) > 0` and vanishes as `r → 0+` so `M.K_cone_2 0 0 = coneHeatKernel ... 1`,
derives the normalized spectral decomposition and blow-up rescaling, and proves that the short-time
heat-kernel ratio converges to `(|S^{d-1}_+| / Θ_loc) (ρ₀ c₀^d / (ρ_x c_x^d))`, which upper-bounds
the wide-band directional Cesàro average. -/
theorem thm_5b_3d_topography {d : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData d α) (M : MoscoDaviesBlowupData d W.K) :
    let limitVal := (hemisphereArea d / M.Θ_loc) * ((W.ρ₀ * W.c₀ ^ d) / (M.ρ_x * M.c_x ^ d))
    Tendsto (fun t : ℝ => W.K t / flatHeatKernel d W.ρ₀ W.c₀ t) (𝓝[>] (0 : ℝ)) (𝓝 limitVal) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (Ω : ℝ) in atTop,
        ((d : ℝ) / Ω ^ d) * (∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * W.ampSqDir ω) ≤ limitVal + ε) := by
  obtain ⟨hρ, hc, hK, _, hamp⟩ := W.toHeatKernelSpectralData_spec
  let M' : MoscoDaviesBlowupData d W.toHeatKernelSpectralData.K :=
    { M with hK_diag := fun t ht => by rw [hK]; exact M.hK_diag t ht }
  let C := M'.toConeBlowupData W.toHeatKernelSpectralData
  have h := theorem_3d_part_b W.toHeatKernelSpectralData C
  have hΘ : C.Θ_loc = M.Θ_loc := rfl
  have hρx : C.ρ_x = M.ρ_x := rfl
  have hcx : C.c_x = M.c_x := rfl
  rw [hρ, hc, hK, hamp, hΘ, hρx, hcx] at h
  exact ⟨h.1, h.2.1⟩

/-- **Theorem 5(b) (Exact wide-band limit for piecewise-constant compact perturbations):**
Combines `thm_5b_3d_topography` with `mu_other_eq_zero_piecewise_constant` to prove the exact
wide-band Cesàro limit (2.32) with NO `μ_other = 0` assumption. -/
theorem thm_5b_3d_topography_eq_piecewise_constant {k : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData (k + 1) α) (M : MoscoDaviesBlowupData (k + 1) W.K)
    {D : Opens (Euc (k + 1))} {R : ℝ} (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = W.ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = W.ρ₀ * W.c₀ ^ 2)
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
    (hrellich : RellichExteriorTheorem (k + 1))
    (hucp : WeakHelmholtzUCP (k + 1))
    (hnosc : WilcoxYafaevNoSingCont D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd W.μ_other) :
    let limitVal := (hemisphereArea (k + 1) / M.Θ_loc) *
      ((W.ρ₀ * W.c₀ ^ (k + 1)) / (M.ρ_x * M.c_x ^ (k + 1)))
    Tendsto (fun Ω : ℝ => (((k + 1 : ℕ) : ℝ) / Ω ^ (k + 1)) *
      (∫ ω in (0 : ℝ)..Ω, ω ^ ((k + 1) - 1) * W.ampSqDir ω)) atTop (𝓝 limitVal) := by
  have hκ₀ : 0 < W.ρ₀ * W.c₀ ^ 2 := mul_pos W.hρ₀ (pow_pos W.hc₀ 2)
  have hμ0 : W.μ_other (Ici (0 : ℝ)) = 0 :=
    mu_other_eq_zero_piecewise_constant hD hρ_min hκ_min W.hρ₀ hκ₀ hρ_meas hκ_meas
      hρ_bd hκ_bd hρ_ext hκ_ext Ω ρ_sub κ_sub hκ_sub hΩD hΩ_conn hρ_sub hκ_sub_eq hcover
      adj hface hadj_conn hi₀_ext hrellich hucp hnosc
  obtain ⟨hρ, hc, hK, hμ, hamp⟩ := W.toHeatKernelSpectralData_spec
  let M' : MoscoDaviesBlowupData (k + 1) W.toHeatKernelSpectralData.K :=
    { M with hK_diag := fun t ht => by rw [hK]; exact M.hK_diag t ht }
  let C := M'.toConeBlowupData W.toHeatKernelSpectralData
  have h := (theorem_3d_part_b W.toHeatKernelSpectralData C).2.2 (hμ.symm ▸ hμ0)
  have hΘ : C.Θ_loc = M.Θ_loc := rfl
  have hρx : C.ρ_x = M.ρ_x := rfl
  have hcx : C.c_x = M.c_x := rfl
  rwa [hρ, hc, hamp, hΘ, hρx, hcx] at h

/-- **Theorem 5(b) (Exact wide-band limit for smooth compact perturbations):**
Combines `thm_5b_3d_topography` with `mu_other_eq_zero_smooth` to prove the exact wide-band
Cesàro limit (2.32) with NO `μ_other = 0` assumption. -/
theorem thm_5b_3d_topography_eq_smooth {k : ℕ} {α : Type*} [MeasurableSpace α]
    (W : WilcoxYafaevScatteringData (k + 1) α) (M : MoscoDaviesBlowupData (k + 1) W.K)
    {D : Opens (Euc (k + 1))} {R : ℝ} (hD : IsHalfSpacePerturbation k D R)
    {ρ κ : Euc (k + 1) → ℝ} {ρ_min ρ_max κ_min κ_max : ℝ}
    (hρ_min : 0 < ρ_min) (hκ_min : 0 < κ_min)
    (hρ_meas : Measurable ρ) (hκ_meas : Measurable κ)
    (hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D : Set (Euc (k + 1))))
    (hκ_cd : ContDiffOn ℝ (⊤ : ℕ∞) κ (D : Set (Euc (k + 1))))
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (hρ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), ρ x = W.ρ₀)
    (hκ_ext : ∀ᵐ x ∂volume.restrict ((D : Set (Euc (k + 1))) ∩
        (exteriorBall (k + 1) R : Set (Euc (k + 1)))), κ x = W.ρ₀ * W.c₀ ^ 2)
    (hrellich : RellichExteriorTheorem (k + 1))
    (hsmooth_ucp : SmoothEllipticUCP (k + 1))
    (hnosc : WilcoxYafaevNoSingCont D ρ κ hρ_min hκ_min hρ_meas hκ_meas hρ_bd hκ_bd W.μ_other) :
    let limitVal := (hemisphereArea (k + 1) / M.Θ_loc) *
      ((W.ρ₀ * W.c₀ ^ (k + 1)) / (M.ρ_x * M.c_x ^ (k + 1)))
    Tendsto (fun Ω : ℝ => (((k + 1 : ℕ) : ℝ) / Ω ^ (k + 1)) *
      (∫ ω in (0 : ℝ)..Ω, ω ^ ((k + 1) - 1) * W.ampSqDir ω)) atTop (𝓝 limitVal) := by
  have hκ₀ : 0 < W.ρ₀ * W.c₀ ^ 2 := mul_pos W.hρ₀ (pow_pos W.hc₀ 2)
  have hμ0 : W.μ_other (Ici (0 : ℝ)) = 0 :=
    mu_other_eq_zero_smooth hD hρ_min hκ_min W.hρ₀ hκ₀ hρ_meas hκ_meas hρ_cd hκ_cd
      hρ_bd hκ_bd hρ_ext hκ_ext hrellich hsmooth_ucp hnosc
  obtain ⟨hρ, hc, hK, hμ, hamp⟩ := W.toHeatKernelSpectralData_spec
  let M' : MoscoDaviesBlowupData (k + 1) W.toHeatKernelSpectralData.K :=
    { M with hK_diag := fun t ht => by rw [hK]; exact M.hK_diag t ht }
  let C := M'.toConeBlowupData W.toHeatKernelSpectralData
  have h := (theorem_3d_part_b W.toHeatKernelSpectralData C).2.2 (hμ.symm ▸ hμ0)
  have hΘ : C.Θ_loc = M.Θ_loc := rfl
  have hρx : C.ρ_x = M.ρ_x := rfl
  have hcx : C.c_x = M.c_x := rfl
  rwa [hρ, hc, hamp, hΘ, hρx, hcx] at h

/-- **Theorem 5(b) (Exact infinite-cone Neumann fundamental solution):**
Unconditionally proves (0 external theorems) that `coneRadialKernel d Θ_loc ρ_x c_x t x` solves
the heat equation `ρ_x ∂_t u = (ρ_x c_x²) Δ u`, satisfies the cone Neumann boundary condition
`⟪∇u(x), n⟫ = 0` whenever `⟪x, n⟫ = 0`, integrates to unit total mass `1` on the cone for
`d ∈ {1, 2, 3}`, concentrates as a Dirac delta at the apex `0` as `t → 0+`, and evaluates at the
apex `x = 0` to `coneHeatKernel d Θ_loc ρ_x c_x t`. -/
theorem thm_5b_cone_fundamental_solution {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {Θ_loc ρ_x c_x t : ℝ} (hΘ : 0 < Θ_loc) (hρ : 0 < ρ_x) (hc : 0 < c_x) (ht : 0 < t) :
    (∀ x : Euc d,
      ρ_x * deriv (fun s => coneRadialKernel d Θ_loc ρ_x c_x s x) t =
        (ρ_x * c_x ^ 2) * ∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ (coneRadialKernel d Θ_loc ρ_x c_x t) y
            (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) ∧
    (∀ x n : Euc d, @inner ℝ (Euc d) _ x n = 0 →
      HasFDerivAt (coneRadialKernel d Θ_loc ρ_x c_x t)
        ((-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) • (innerSL ℝ x)) x ∧
      ((-(coneRadialKernel d Θ_loc ρ_x c_x t x / (2 * c_x ^ 2 * t))) • (innerSL ℝ x)) n = 0) ∧
    (ρ_x * Θ_loc * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
      (coneHeatKernel d Θ_loc ρ_x c_x t * Real.exp (-(r ^ 2) / (4 * c_x ^ 2 * t)))) = 1) ∧
    (∀ r₀ : ℝ, 0 < r₀ → ∀ e : Euc d, ‖e‖ = 1 →
      Tendsto (fun s : ℝ => ρ_x * Θ_loc *
        ∫ r in Ioi r₀, r ^ (d - 1) * coneRadialKernel d Θ_loc ρ_x c_x s (r • e))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (coneRadialKernel d Θ_loc ρ_x c_x t 0 = coneHeatKernel d Θ_loc ρ_x c_x t) :=
  ⟨fun x => coneRadialKernel_solves_heat_eq hd hΘ hρ hc ht x,
   fun x n horth => coneRadialKernel_neumann_orthog Θ_loc ρ_x c_x t x n horth,
   coneRadialKernel_unit_mass hd hΘ hρ hc ht,
   fun _ hr₀ e he => coneRadialKernel_delta_concentration hd hΘ hρ hc hr₀ e he,
   coneRadialKernel_apex d Θ_loc ρ_x c_x t⟩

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

/-- Concrete flat half-space witness establishing joint consistency of `WilcoxYafaevScatteringData`
and `MoscoDaviesBlowupData`. -/
theorem thm_5a_witness_flat_halfSpace {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3)
    {ρ₀ c₀ : ℝ} (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) :
    ∃ (W : WilcoxYafaevScatteringData d Unit) (M : MoscoDaviesBlowupData d W.K),
      W.ρ₀ = ρ₀ ∧ W.c₀ = c₀ ∧ W.μ_other (Ici (0 : ℝ)) = 0 ∧
      (∀ ω : ℝ, W.ampSqDir ω = 1) ∧
      M.Θ_loc = hemisphereArea d ∧ M.ρ_x = ρ₀ ∧ M.c_x = c₀ :=
  witness_wilcox_mosco_flat_halfSpace hd hρ₀ hc₀

/-- **Theorem 5(c) (Finite-footprint 3D resolvent mobility and variational max on `H¹(D)`):**
Given `G : GrisvardHalfSpaceTraceData D B` (a linear trace of dense range and core and
exterior multiplicative bounds), **proves** global continuity and `htrace_mult` on
`H1Space D` via smooth radial partition of unity (`buildFootprintResolventSpace G`), and
establishes unique complex Lax–Milgram solutions, holomorphicity, strict positive-realness,
real-axis reality, uniform bound for `η ≥ 1`, positive Herglotz–Poisson measure representation on
`[0, ∞)` (`2/π` normalization), and real-axis variational max on `H1Space D`. -/
theorem thm_5c_3d_footprint {k : ℕ} {D : Opens (Euc (k + 1))} {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (G : GrisvardHalfSpaceTraceData D B) {φ : B} (hφ : φ ≠ 0) :
    let F := buildFootprintResolventSpace G
    ∃ Y_φ : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        (∃! p : H1Space D × H1Space D, IsComplexFootprintSol F φ s p.1 p.2) ∧
        (∀ p : H1Space D × H1Space D, IsComplexFootprintSol F φ s p.1 p.2 →
          Y_φ s = ((@inner ℝ B _ φ (G.trace p.1) : ℝ) : ℂ) +
            Complex.I * ((@inner ℝ B _ φ (G.trace p.2) : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ Y_φ {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → 0 < (Y_φ s).re) ∧
      (∀ η : ℝ, 0 < η → (Y_φ (η : ℂ)).im = 0) ∧
      (∀ η : ℝ, 1 ≤ η → (Y_φ (η : ℂ)).re ≤ F.C_D * ‖φ‖ ^ 2) ∧
      (∃ ν_φ : Measure ℝ,
        IntegrableOn (fun ω : ℝ => (1 + ω ^ 2)⁻¹) (Ici (0 : ℝ)) ν_φ ∧
        ∀ η : ℝ, 0 < η →
          (Y_φ (η : ℂ)).re = (2 / Real.pi) * ∫ ω in Ici (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) ∂ν_φ) ∧
      (∀ η : ℝ, 0 < η →
        (∀ v : H1Space D, footprintObjective F φ η v ≤ (Y_φ (η : ℂ)).re) ∧
        (∃ v_η : H1Space D, IsRealFootprintSol F φ η v_η ∧
          footprintObjective F φ η v_η = (Y_φ (η : ℂ)).re)) := by
  obtain ⟨Y_φ, hsol, hdiff, hpos, him, hbd, ⟨μ_φ, hint, hrep⟩, hvar⟩ :=
    theorem_3d_part_c (buildFootprintResolventSpace G) hφ
  exact ⟨Y_φ, hsol, hdiff, hpos, him, hbd, theorem_3d_part_c_halfline_measure hint hrep, hvar⟩

/-- **Theorem 5(c) (Body-wave spectral lower bound (2.33) proved via core/exterior trace split,
adjoint-trace reduction, DCT, Lax–Milgram continuity & Double Fatou):**
Given `G : GrisvardHalfSpaceTraceData D (Lp ℝ 2 σ)` and separated Kato/Reed–Simon + Wilcox/Yafaev
spectral data in abstract coordinates, localized bulk expansion, subsequence continuity,
cutoff and local wave traces, and exterior unit phases with a power bound on the remainder in the
data (`WilcoxYafaevFootprintData` on measurable sets `K_n` eventually containing every point of
`Γ`, in dimension `k + 1 ∈ {1, 2, 3}`), **proves** the `L²(Γ, σ) + L^∞(Γ, σ)` core/exterior
decomposition of `ψ ω k`, Step 3's adjoint-trace resolvent reduction
`Y_{φ_n}(η) = η (a(u_n,u_n) + η² m(u_n,u_n))`, conversion of the given squared-frequency
pushforward formula to ordinary integrals after identifying the boundary coefficient by
approximation with volume loads, `φ_n → φ` in `L²(Γ, σ)`, boundary-integral convergence
`∫_{K_n} φ ψ → ∫_Γ φ ψ` by DCT, limiting integrability `IntegrableOn`, AND the body-wave lower
bound (2.33) for the actual Lax–Milgram mobility `Y_φ(η) = ⟨φ, G.trace v⟩` under `A := ψ / 2`. -/
theorem thm_5c_3d_footprint_body_lower {k : ℕ} {D : Opens (Euc (k + 1))} {Γ α : Type*}
    [MeasurableSpace Γ] {σ : Measure Γ} [MeasurableSpace α]
    (G : GrisvardHalfSpaceTraceData D (Lp ℝ 2 σ)) {φ : Γ → ℝ}
    (W : WilcoxYafaevFootprintData σ (buildFootprintResolventSpace G) (k + 1) α φ)
    {η : ℝ} (hη : 0 < η) {v : H1Space D}
    (hv : IsRealFootprintSol (buildFootprintResolventSpace G) (W.hφ_L2.toLp φ) η v) :
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
      (ω ^ ((k + 1) - 1) * (∫ k_1 : α, ‖(∫ y, (φ y : ℂ) * W.ψ ω k_1 y ∂σ) / 2‖ ^ 2 ∂W.μ_S)))
      (Ioi (0 : ℝ)) volume ∧
    (4 / ((2 * Real.pi) ^ (k + 1) * W.ρ₀ * W.c₀ ^ (k + 1))) *
      (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) *
        (ω ^ ((k + 1) - 1) * (∫ k_1 : α, ‖(∫ y, (φ y : ℂ) * W.ψ ω k_1 y ∂σ) / 2‖ ^ 2 ∂W.μ_S))) ≤
      @inner ℝ (Lp ℝ 2 σ) _ (W.hφ_L2.toLp φ) (G.trace v) :=
  thm_5c_body_lower_of_wilcox_yafaev (buildFootprintResolventSpace G) W hη hv

/-- **Theorem 5(c) (Material monotonicity in `(κ, ρ)` on a fixed domain `D`):**
If `κ₁ ≤ κ₂` and `ρ₁ ≤ ρ₂` a.e. on `D` with the same boundary trace operator, then the
finite-footprint mobility obeys `Y_φ^{(2)}(η) ≤ Y_φ^{(1)}(η)` for every `η > 0`. -/
theorem thm_5c_3d_footprint_monotone {k : ℕ} {D : Opens (Euc (k + 1))} {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (G₁ G₂ : GrisvardHalfSpaceTraceData D B) (φ : B)
    (htrace : G₁.trace = G₂.trace)
    (hκ_le : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), G₁.κ x ≤ G₂.κ x)
    (hρ_le : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), G₁.ρ x ≤ G₂.ρ x)
    {η : ℝ} (hη : 0 < η) {v₁ v₂ : H1Space D}
    (hv₁ : IsRealFootprintSol (buildFootprintResolventSpace G₁) φ η v₁)
    (hv₂ : IsRealFootprintSol (buildFootprintResolventSpace G₂) φ η v₂) :
    @inner ℝ B _ φ (G₂.trace v₂) ≤ @inner ℝ B _ φ (G₁.trace v₁) :=
  theorem_3d_part_c_monotone (buildFootprintResolventSpace G₁) (buildFootprintResolventSpace G₂)
    φ (by
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun htrace v) (buildFootprintResolventSpace_aForm_mono G₁ G₂ hκ_le)
    (buildFootprintResolventSpace_mForm_mono G₁ G₂ hρ_le) hη hv₁ hv₂

/-- Concrete 1D half-space compiled witness on `H1Space (halfSpace 0)` with boundary
`L²(∂ℝ_+, δ_0) = Lp ℝ 2 (Measure.dirac ())` establishing joint consistency of
`GrisvardHalfSpaceTraceData` and `WilcoxYafaevFootprintData`. -/
theorem thm_5c_witness_grisvard_footprint :
    ∃ (G : GrisvardHalfSpaceTraceData (halfSpace 0) (Lp ℝ 2 (Measure.dirac ())))
      (W : WilcoxYafaevFootprintData (Measure.dirac ()) (buildFootprintResolventSpace G) 1 Unit
        (fun _ : Unit => (1 : ℝ))),
      G.R = 1 ∧ G.ρ_min = 1 ∧ G.κ_min = 1 ∧ W.ρ₀ = 1 ∧ W.c₀ = 1 :=
  witness_grisvard_footprint_1d

end WaveAmp.Paper
