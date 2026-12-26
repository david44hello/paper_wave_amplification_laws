<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean proves the formulations of Theorems 1–4 and Remark 2 (plus the inequality part of Proposition 1 and the fixed-parameter denominator-zero and negative-sign parts of Proposition 2) described below in `WaveAmp` without external hypothesis structures and with zero steps of this paper's own proof assumed, and conditional parts of Theorem 5 in `WaveAmp` given assumed 3D PDE/spectral structures and six steps of this paper's own proof (listed below; scattering and blow-up background references Wilcox, Yafaev, Mosco, Kuwae–Shioya, and Davies; zero custom Lean axioms). Four core statements covering Theorem 2(b) (interior/interface Cesàro laws and the Goto Problem 7.6 NED conservation corollary) and Theorem 4(a)–(b) (coupled elastic Stroh matrix amplification law and wide-band layer-independence) are compared with Comparator in `RegistryChallenge.lean` (zero external theorems and zero own steps assumed); Theorem 1, Theorem 2(a) and 2(c), Theorem 3, Theorem 4(c), Propositions 1–2, Remark 2, and Theorem 5 have the partial or conditional formalizations listed below in `WaveAmp` and are omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the four compared theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_wave_amplification_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Frequency-Averaged Wave Amplification Obeys Exact Resonance-Free Laws from Earthquakes to Tsunamis

Theorem numbers as in version 1 of the paper.

20 of 30 statements (the formulations of Theorems 1–4, Remark 2, the inequality part of Proposition 1, and the fixed-parameter denominator-zero and negative-sign parts of Proposition 2 in `WaveAmp/Paper/Statements.lean`) take no external hypothesis structures and assume no step of this paper's own proof, and 10 are in `WaveAmp/Paper/Statements3D.lean`: 4 declarations (`thm_5a_3d_heat_kernel`, `thm_5b_3d_topography`, `thm_5c_3d_footprint`, `thm_5c_3d_footprint_monotone`) take the assumed 3D spectral, blow-up, or abstract Hilbert-space trace structures below (passed as theorem inputs, not formalized in Lean, and not custom Lean axioms), while 6 (`thm_5a_piecewise_constant_face_propagation`, `thm_5b_3d_topography_specializations`, `thm_5a_witness_flat_halfSpace`, `thm_5c_3d_footprint_halfline_measure`, `thm_5c_3d_footprint_body_lower`, and `thm_5c_witness_footprint_space`) take none of those structures (so 26 of the 30 declarations take none of those structures). Six paper-specific steps of this paper's own proof are assumed in the uncompared Theorem 5 library (`Statements3D.lean` / `DefsInternal.lean`), as listed below. Four core statements (`thm_2b_wideband_interface`, `thm_2b_wideband_ned_goto`, `thm_4a_matrix_law`, `thm_4b_matrix_wideband`) are compared by Comparator in `RegistryChallenge.lean` / `comparator.json`; Theorem 1(a)–(d), Theorem 2(a) and 2(c), Theorem 3, Theorem 4(c), Propositions 1–2, Remark 2, and Theorem 5 have the partial or conditional formalizations listed below in `WaveAmp` and are omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_wave_amplification_laws).

## What is proved

Lean proves the formulations of Theorems 1–4 and Remark 2 (plus the inequality part of Proposition 1 and the fixed-parameter denominator-zero and negative-sign parts of Proposition 2) described below in `WaveAmp/Paper/Statements.lean`, and conditional parts of Theorem 5 in `WaveAmp/Paper/Statements3D.lean` (exported through `RegistrySolution.lean`), with zero `sorry` in `WaveAmp` and zero custom `axiom` declarations.

Conventions used in the compared statements: 1D amplification `A` and free-surface scattering fields `(v₂, f₂)` use bare-rock outcrop normalization (`f₂(0) = 0`, `2 v_↑ = 1`, so `|A| = 1` on a uniform half-space; the paper derives `|v_↓| = 1/2` from total reflection, and no Lean statement states `|v_↓| = 1/2`), frequency averages are in angular frequency `ω` (`cesaroAvg Ω F := (1/Ω) ∫_0^Ω F(ω) dω`), and Stroh basement impedances use `f = Z_dn v` (downgoing), `f = -Z_up v` (upgoing), and outcrop-normalized `A(ω, p) = T_v(-iω, p) T_bare(p)⁻¹`.

### Compared with Comparator (4 statements in `RegistryChallenge.lean` / `comparator.json`)

1. **`WaveAmp.Paper.thm_2b_wideband_interface`** — Theorem 2(b), eq. (2.12): for every `P : ImpedanceProfile1D` (measurable on `ℝ`, with positive uniform bounds almost everywhere on `[0, ∞)`, matching a uniform basement `Z_b` for `τ ≥ T > 0`) and any depth `τ₀ ∈ (0, T]` with positive left and right Lebesgue limits `Z₋, Z₊ > 0`, the free-surface scattering solution `(v₂, f₂)` normalized to unit bare-rock outcrop motion (`f₂(0) = 0`, `2 v_↑ = 1`) satisfies `cesaroAvg Ω (|v₂(τ₀)|²) → Z_b / (Z₋ + Z₊)` and `cesaroAvg Ω (|f₂(τ₀)|²) → Z_b Z₋ Z₊ / (Z₋ + Z₊)`.
2. **`WaveAmp.Paper.thm_2b_wideband_ned_goto`** — Theorem 2(b), eq. (2.13) (Goto Problem 7.6, corollary of `thm_2b_wideband_interface`): for any discrete `n`-layer stack `S : LayeredStack n` (`n > 0`) with arbitrary positive travel times and positive layer and basement impedances `Z_k, Z_b > 0`, conservation of Normalized Energy Density `Z_k cesaroAvg Ω (|v_k⁺|² + |v_k⁻|²) → Z_b / 2` (with outcrop normalization `2 v_↑ = 1` and `v_k^± = (1/2)(v₂ ∓ f₂ / Z_k)`; the paper derives `|v_↓| = 1/2` from total reflection, and no Lean statement says it) at every strictly interior depth `τ₀ ∈ (cumDepth k, cumDepth (k + 1))` of every layer `k`, across all rational-dependence dimensions.
3. **`WaveAmp.Paper.thm_4a_matrix_law`** — Theorem 4(a), eq. (2.24): for any measurable, uniformly bounded, uniformly elliptic (`T ⪰ c_min I`, `ρ ≥ c_min > 0`), uniformly subcritical (`ρ I - Γ ⪰ δ₀ I`, `δ₀ > 0` on `ℝ`) `StrohProfile m` (`m > 0`, matching a uniform basement for `z ≥ H > 0`), uniform SPD energy matrix `Q(z)`, unique downgoing (`f = Z_dn v`) and upgoing (`f = -Z_up v`) basement impedances `Z_dn`, `Z_up` with `Sym Z > 0` and invertible determinant, holomorphicity and `Herm Y > 0` on the right half-plane, transpose reciprocity for `0 ≤ s.re` between `P` and the profile with `R` replaced by `-R` (how Lean writes `-p`), boundary identity, and finite-bandwidth matrix Poisson amplification law (2.24) for all `η > 0`.
4. **`WaveAmp.Paper.thm_4b_matrix_wideband`** — Theorem 4(b), eq. (2.25): for any `StrohProfile m` (uniformly subcritical, matching a uniform basement for `z ≥ H > 0`) with right-continuous `(ρ, T, R, Γ)` at `0⁺`, basement impedances `Z_dn` (`f = Z_dn v`), `Z_up` (`f = -Z_up v`), and downgoing surface half-space impedance `Z_surf` at `z = 0`, wide-band two-sided Cesàro limit of `A(ω, p) Herm(Z_{b,dn}⁻¹) A(ω, p)ᴴ` (with outcrop-normalized `A = T_v T_bare⁻¹`) to `Herm(Z_surf⁻¹)`.

### Also proved in `WaveAmp` (not compared in `RegistryChallenge.lean`)

- **Without external hypothesis structures (`WaveAmp/Paper/Statements.lean`, 16 statements):**
  - Theorem 1(a)–(d) (`thm_1a_scalar1d_law`, `thm_1a_scalar1d_real_axis`, `thm_1b_scalar1d_bounds`, `thm_1c_scalar1d_box_sharp`, `thm_1d_scalar1d_monotone_nondecreasing`, `thm_1d_scalar1d_monotone_nonincreasing`, eqs. (2.4)–(2.7)): for positive bandwidths `η > 0` and `Ω > 0`, 1D finite-bandwidth Lorentzian law (`⟨F⟩_{L,η} := (2/π) ∫_0^∞ (η/(η²+ω²)) F(ω) dω`), real-axis reality `Im Y(η) = 0`, two-sided Riccati bounds for rate-`2η` exponential averages `⟨g⟩_η := ∫_0^∞ 2η e^{-2ητ} g(τ) dτ`, box bound `cesaroAvg Ω (|A|²) ≤ π Z_b Re Y(Ω)` (and shifted-band bound on `[ω₁, ω₂]` for `ω₁ < ω₂`) with two-layer sharpness on `[0, Ω]`, and monotone geometric-mean bounds (pointwise monotonicity, where the stated range `[1, Z_b/Z₀]` applies to nondecreasing profiles with a positive pointwise right limit `Z₀ > 0` at `0⁺`, without endpoint limits).
  - Theorem 2(a) and 2(c) (`thm_2a_wideband_surface`, `thm_2a_wideband_surface_lebesgue`, `thm_2c_wideband_green`, eqs. (2.11) and (2.14)): wide-band surface Cesàro law (requiring a positive exponential-average limit or positive right Lebesgue limit `Z₀ > 0`) and averaged Green's 1838 shoaling law for uniform-channel-normalized `A` (requiring positive coastal right Lebesgue limits `h_c, b_c > 0` for depth and width).
  - Theorem 3 (`thm_3_damping_finite_bandwidth`, `thm_3_damping_relaxed_mean_comparison`, `thm_3_damping_wideband`, eq. (2.18)) and Remark 2 (`rem_2_shallow_water_friction`): causal Boltzmann viscoelastic and parallel-drag ceilings (for `η > 0`), unrelaxed wide-band cap (requiring zero Kelvin–Voigt viscosity on `ℝ`, positive surface right Lebesgue limits `M_U0, ρ_0 > 0`, and uniform tightness near `0`), Kelvin–Voigt zero limit (requiring viscosity bounded below by `η₀ > 0` a.e. on `[0, δ]` near the surface), and shallow-water bottom friction duality (comparing against the identical lossless channel `r ≡ 0`, with its wide-band cap requiring positive coastal right Lebesgue limits `h_c, b_c > 0`).
  - Theorem 4(c) (`thm_4c_matrix_cherkaev_gibiansky`, eqs. (2.26)–(2.29)): for positive `η > 0` and a downgoing basement impedance `Z_dn`, Cherkaev–Gibiansky Dirichlet (`v_e(0) = v₀, f_o(0) = 0`) and Thomson (`f_e(0) = f₀`) variational attainment over `IsTrialField` pairs (tending to zero at infinity) and closed-form matrix Loewner brackets for matrix trials satisfying `V(0) = F(0) = I_m`.
  - Proposition 1 (`prop_1_unrelaxed_counterexample`: inequalities only, not decimal evaluations, given the seven elementary numerical positivity and ordering premises) and Proposition 2 (`prop_2_fastlayer_sharpness`: positive real zeros of `supercriticalSHDenom` and `Y(2) < 0` for the single fixed oblique-SH tuple `(ρ₁ = 3, β₁ = 7, h₁ = 2, ρ_b = 14/5, β_b = 7/2, p = 1/5)`—not arbitrary `h₁ > 0`—and positive real zero of `det D(s)` on `(61/4, 31/2)` and `Y_zz(61/4) < 0` for 3-layer P–SV; the SH denominator, P–SV basement impedance, and P–SV propagator are explicit formulas that Lean does not prove come from the wave system, and pole non-cancellation, decimal values, and loss of positivity of `Q` are not proved).
- **3D library statements (`WaveAmp/Paper/Statements3D.lean`, 10 statements):** `thm_5a_3d_heat_kernel` (eq. (2.31), incident body-wave upper bound and equality under `μ_other([0, ∞)) = 0`) and `thm_5a_piecewise_constant_face_propagation` (Theorem 5(a)), `thm_5b_3d_topography` (eq. (2.32)) and `thm_5b_3d_topography_specializations` (Theorem 5(b)), `thm_5c_3d_footprint`, `thm_5c_3d_footprint_halfline_measure`, `thm_5c_3d_footprint_body_lower`, and `thm_5c_3d_footprint_monotone` (for equal traces, ordered quadratic forms, positive `η`, and real weak solutions; Theorem 5(c), eq. (2.33)), together with joint non-vacuity witnesses `thm_5a_witness_flat_halfSpace` and `thm_5c_witness_footprint_space`. Of these 10 statements, 4 take the assumed 3D structures below (`thm_5a_3d_heat_kernel`, `thm_5b_3d_topography`, `thm_5c_3d_footprint`, `thm_5c_3d_footprint_monotone`) and 6 do not (`thm_5a_piecewise_constant_face_propagation`, `thm_5b_3d_topography_specializations`, `thm_5a_witness_flat_halfSpace`, `thm_5c_3d_footprint_halfline_measure`, `thm_5c_3d_footprint_body_lower`, and `thm_5c_witness_footprint_space`); thus 26 of the 30 declarations take none of these structures.

## What is assumed (explicit theorem parameters; zero custom axioms)

No external theorem and no step of this paper's own proof is assumed in the 4 compared statements in `RegistryChallenge.lean` or in the 20 statements of `WaveAmp/Paper/Statements.lean`; Proposition 1 (`prop_1_unrelaxed_counterexample`) takes seven elementary numerical positivity and ordering inequalities as proof arguments. Their hypotheses are those of the paper, except that `StrohProfile` asks its conditions at every `z : ℝ` (including `z < 0`), Theorem 1(d) asks monotonicity at every point of `[0, ∞)` (with a positive pointwise right limit at `0⁺` in the nondecreasing branch), `thm_3_damping_wideband` requires zero Kelvin–Voigt viscosity `V.η_KV z = 0` for all `z : ℝ` (not only on `[0, H]`), `ViscoelasticProfile.hν_meas` requires measurability of the integral transform on all of `ℝ`, and Proposition 1 takes the seven elementary numerical premises above.

Only Theorem 5 (`WaveAmp/Paper/Statements3D.lean`, omitted from Comparator comparison) takes the assumed 3D PDE/spectral structures (defined in `WaveAmp/DefsInternal.lean`) and additional auxiliary hypotheses below. Four declarations take these named structures, and six paper-specific steps of this paper's own proof are assumed:
- **`HeatKernelSpectralData d`**: holds arbitrary functions `K` and `ampSqDir` and assumes the paper's normalized spectral decomposition formula for `K` with its exact constant; the scattering background references are Wilcox 1975 and Yafaev 2010 (Colton–Kress 2019 is cited in the paper for Rellich's theorem and unique continuation, which are not formalized). For `d ∈ {1, 2, 3}`, positive time `t > 0`, positive density `ρ₀` and speed `c₀`, measurable nonnegative `ampSqDir`, and the stated integrability conditions, Theorem 5(a) proves only the incident body-wave upper bound and equality under `S.μ_other (Ici 0) = 0`; neither exact equality for the full diffuse-field local density of states ratio nor the Rellich/unique-continuation deduction of `μ_other = 0` is formalized.
- **`ConeBlowupData d S`**: with strictly positive solid angle `Θ_loc > 0`, local density `ρ_x > 0`, and local speed `c_x > 0`, assumes that `S.K t / coneHeatKernel d Θ_loc ρ_x c_x t → 1` as `t → 0⁺`, where `coneHeatKernel` is an explicit formula, not proved in Lean to be a heat kernel (background references Mosco 1994; Kuwae–Shioya 2003; Davies 1989).
- **`FootprintResolventSpace V B`**: concerns two abstract real Hilbert spaces `V` and `B` with two continuous symmetric nonnegative bilinear forms on `V` whose sum is coercive and a continuous dense-range trace obeying the multiplicative trace bound `C_D` for every `0 < ε ≤ 1`; no geometric domain or `H¹(D)` space is defined in Lean. For a nonzero footprint `φ ≠ 0`, Theorem 5(c) proves the existence of a positive Herglotz–Poisson representing measure on `[0, ∞)` without formalizing its reduction to `Re Y_φ(-iω + 0⁺) dω` when `L` has purely absolutely continuous spectrum.
- **Additional hypotheses in three auxiliary declarations:** Three auxiliary declarations have additional hypotheses, including the following: `thm_5a_piecewise_constant_face_propagation` requires graph connectivity (`hconn`), initial exterior vanishing (`hext`), and the one-step face-crossing hypothesis (`hstep`); `thm_5c_3d_footprint_halfline_measure` requires weighted integrability of `(1 + ω²)⁻¹` under `μ_φ` (`hint`) and the full-line Poisson representation (`hrep`, which `thm_5c_3d_footprint` supplies); and `thm_5c_3d_footprint_body_lower` requires positive bandwidth `η > 0`, nonnegative body density `f_body`, two integrability conditions (`hf_int`, `hother_int`), and the additive spectral split (`hdecomp`) of an arbitrary real number `Y_η`.

### Six paper-specific steps assumed in Theorem 5 (uncompared library only)

While the 4 compared statements (`RegistryChallenge.lean`) and all 20 statements in `WaveAmp/Paper/Statements.lean` assume zero steps of this paper's own proof, the uncompared Theorem 5 library (`WaveAmp/Paper/Statements3D.lean` / `WaveAmp/DefsInternal.lean`) assumes the following six paper-specific steps (each combining cited 3D PDE/scattering references with an argument from Steps 1–3 of Theorem 5 in the paper):

1. **Normalized spectral decomposition** (`HeatKernelSpectralData.hspectral` in `WaveAmp/DefsInternal.lean`): assumes the paper's body-wave spectral decomposition and normalization (Theorem 5, Step 1; scattering background Wilcox 1975; Yafaev 2010).
2. **Vanishing across a shared face** (`hstep` in `thm_5a_piecewise_constant_face_propagation` in `WaveAmp/Paper/Statements3D.lean`): assumes one-step vanishing propagation across a shared `(d-1)`-face argued via transmission conditions and analyticity in Theorem 5, Step 1 (Lean proves graph propagation).
3. **Absence of residual spectral weight** (`S.μ_other (Ici 0) = 0` in `thm_5a_3d_heat_kernel` and `thm_5b_3d_topography` in `WaveAmp/Paper/Statements3D.lean`): assumed as a hypothesis for both equality conclusions rather than deduced in Lean via Rellich's theorem and unique continuation (Theorem 5, Step 1).
4. **Explicit tangent-cone asymptotic** (`ConeBlowupData.hblowup` in `WaveAmp/DefsInternal.lean`): assumes the combined rescaled heat-kernel convergence and cone-apex calculation (Theorem 5, Step 2; blow-up background Mosco 1994; Kuwae–Shioya 2003; Davies 1989).
5. **Global multiplicative trace inequality** (`FootprintResolventSpace.htrace_mult` in `WaveAmp/DefsInternal.lean`): assumes the global multiplicative trace inequality for `0 < ε ≤ 1` argued by partition of unity in Theorem 5, Step 3.
6. **Footprint body/other spectral split** (`hdecomp` in `thm_5c_3d_footprint_body_lower` in `WaveAmp/Paper/Statements3D.lean`): assumes the additive spectral split into body-wave and residual parts for an arbitrary real `Y_η` and density `f_body` (Theorem 5, Step 3).

## Modelling notes and what is not formalized

- `ImpedanceProfile1D` starts in one-way travel-time coordinates `τ ≥ 0` (matching `Z_b` for `τ ≥ T > 0`) and `StrohProfile m` (`m > 0`) starts from the Stroh acoustic blocks `(T, R, Γ, ρ)` (matching a uniform basement for `z ≥ H > 0`); continuum PDE-to-ODE reductions are not formalized. Matrix mobility (`StrohProfile.mobility`), `A`, `v₂`, and `f₂` are defined in `WaveAmp/Defs.lean` / `RegistryChallenge.lean`, while scalar mobility (`scalar1DMobility`) is defined in `WaveAmp/DefsInternal.lean`, all via closed formulas from the Peano–Baker series (proved in `WaveAmp/Core/CaratheodoryODE.lean` to solve the Carathéodory ODE for measurable, entrywise pointwise bounded coefficient matrices on `[0, T]`).
- All conditions of `StrohProfile m` (symmetry of `T` and `Γ`, `T ≥ c_min I`, `Γ ≥ 0`, bounds, and subcriticality) are stated pointwise for every `z : ℝ` (including `z < 0`) rather than a.e. on `[0, ∞)`. To pass from the paper's a.e. conditions on `[0, ∞)` to these, change the profile on a null set and extend it to `z < 0`; neither the paper nor Lean states this step. In `thm_4a_matrix_law`, transpose reciprocity between `P` and `P.negSlowness` (`R ↦ -R`) is stated for `0 ≤ s.re`. In `thm_4b_matrix_wideband`, `Z_dn`, `Z_up`, and `Z_surf` are passed as hypotheses: unique existence of `Z_dn` and `Z_up` follows from `thm_4a_matrix_law` for `P`, and that of `Z_surf` follows from the same theorem applied to the constant profile with the values of `P` at `z = 0`.
- In `thm_2b_wideband_ned_goto`, the right-hand side is stated directly as `S.Z_b / 2` rather than `Z_b (|v_↑|² + |v_↓|²)` (Lean fixes `2 v_↑ = 1`; the paper derives `|v_↓| = 1/2` from total reflection, and no Lean statement states it).
- Library-only notes: Theorem 1(d) uses everywhere monotonicity on `[0, ∞)`, and only the nondecreasing branch explicitly requires a positive pointwise right limit at `0⁺` (without endpoint limits `η → 0⁺, ∞`); Theorem 3, Remark 2, and Theorem 4(c) write `Re Y(η)` (and `Sym(Re Y(η))` in 4(c)); Theorem 4(c) uses explicit FTC `L²` trial pairs `IsTrialField` without separate invertibility of `L_mat` or basement-truncated Loewner bounds.
- Remark 1, Remark 3, and Sections 3–4 (measured velocity/coastal datasets, strong-motion station diagnostics, and time-domain PDE simulations) are not formalized in Lean.

## Guide and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the file map, proof guide, and full discussion of inputs and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves the exact four statements in `RegistryChallenge` (Lean's kernel in standard mode; Lean's kernel, `nanoda`, `con-leche`, and `con-ron` in `--paranoid` mode):

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Expected final line from each command:

```text
Your solution is okay!
```

To inspect axioms directly for all 30 mapped declarations in `WaveAmp`:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
