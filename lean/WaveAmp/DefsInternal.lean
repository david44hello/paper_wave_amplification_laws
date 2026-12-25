-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Additional Library Definitions (Shallow-Water, Viscoelastic, Counterexamples, Internal ODE, and 3D)

Definitions used by the library proofs and non-compared statements (Theorem 1, Theorem 2(a) and
2(c), Theorem 3, Theorem 4(c), Propositions 1–2, Remark 2, and Theorem 5). Kept separate from
`WaveAmp.Defs` so that `WaveAmp.Defs` contains only the definitions referenced by the 4 compared
statements in `RegistryChallenge.lean`, in the exact same order.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate ComplexOrder Topology

namespace WaveAmp

/-! ## Additional 1D & Variational Definitions (Theorems 1, 2(a), 4(c)) -/

/-- One-sided Lorentzian frequency average `(2/π) ∫_0^∞ (η / (η² + ω²)) F(ω) dω`. -/
noncomputable def lorentzAvg (η : ℝ) (F : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * F ω

/-- Exponential travel-time average `∫_0^∞ 2 η e^{-2 η τ} g(τ) dτ`. -/
noncomputable def expAvg (η : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), (2 * η * Real.exp (-2 * η * τ)) * g τ

/-- Surface mobility (admittance) `Y(s) = v₁(0, s)` for the forced problem `f₁(0) = 1`,
`f₁(T) = Z_b v₁(T)`. -/
noncomputable def scalar1DMobility (P : ImpedanceProfile1D) (s : ℂ) : ℂ :=
  (scalar1DFundMat P s P.T 1 1 - (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 1) / scalar1DDenom P s

/-- Real-axis effective surface impedance `Z_eff(η) = 1 / Re Y(η)`. -/
noncomputable def scalar1DZeff (P : ImpedanceProfile1D) (η : ℝ) : ℝ :=
  1 / (scalar1DMobility P (η : ℂ)).re

/-- Frequency-domain surface-to-outcrop amplification `A(ω) := A(-i ω)`. -/
noncomputable def scalar1DAmpFreq (P : ImpedanceProfile1D) (ω : ℝ) : ℂ :=
  scalar1DAmp P (-Complex.I * (ω : ℂ))

/-- A two-layer impedance profile over basement `Z_b` with travel-time thicknesses `τ₁, τ₂ > 0`. -/
noncomputable def twoLayerProfile (τ₁ τ₂ Z₁ Z₂ Z_b : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hZb : 0 < Z_b) :
    ImpedanceProfile1D where
  T := τ₁ + τ₂
  hT := add_pos hτ₁ hτ₂
  Z := fun τ => if τ < τ₁ then Z₁ else if τ < τ₁ + τ₂ then Z₂ else Z_b
  Z_min := min Z₁ (min Z₂ Z_b)
  Z_max := max Z₁ (max Z₂ Z_b)
  Z_b := Z_b
  hZ_min := lt_min hZ₁ (lt_min hZ₂ hZb)
  hZ_meas := Measurable.ite (measurableSet_Iio) measurable_const
    (Measurable.ite (measurableSet_Iio) measurable_const measurable_const)
  hZ_bounds := Filter.Eventually.of_forall fun τ =>
    if h1 : τ < τ₁ then
      ⟨(ite_eq_left h1).symm ▸ min_le_left Z₁ (min Z₂ Z_b),
       (ite_eq_left h1).symm ▸ le_max_left Z₁ (max Z₂ Z_b)⟩
    else if h2 : τ < τ₁ + τ₂ then
      ⟨((ite_eq_right h1).trans (ite_eq_left h2)).symm ▸ le_trans (min_le_right Z₁ _) (min_le_left Z₂ Z_b),
       ((ite_eq_right h1).trans (ite_eq_left h2)).symm ▸ le_trans (le_max_left Z₂ Z_b) (le_max_right Z₁ _)⟩
    else
      ⟨((ite_eq_right h1).trans (ite_eq_right h2)).symm ▸ le_trans (min_le_right Z₁ _) (min_le_right Z₂ Z_b),
       ((ite_eq_right h1).trans (ite_eq_right h2)).symm ▸ le_trans (le_max_right Z₂ Z_b) (le_max_right Z₁ _)⟩
  hZ_base := fun _τ hτ =>
    (ite_eq_right (not_lt.mpr (le_trans (le_of_lt (lt_add_of_pos_right τ₁ hτ₂)) hτ))).trans
      (ite_eq_right (not_lt.mpr hτ))
  hZ_b := ⟨le_trans (min_le_right _ _) (min_le_right _ _),
           le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- Cherkaev–Gibiansky Dirichlet functional `J_D[v_e, f_o]` (2.26). -/
noncomputable def cgDirichlet {m : ℕ} (P : StrohProfile m) (η : ℝ)
    (v_e f_o v_e' f_o' : ℝ → Fin m → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ),
    let Q := P.energyMatrix z
    let Qinv := Q⁻¹
    let w := Sum.elim (v_e z) (f_o z)
    let w' := Sum.elim (f_o' z) (v_e' z)
    η * dotProduct w (Q.mulVec w) + (1 / η) * dotProduct w' (Qinv.mulVec w')

/-- Cherkaev–Gibiansky Thomson functional `J_T[f_e, v_o]` (2.27). -/
noncomputable def cgThomson {m : ℕ} (P : StrohProfile m) (η : ℝ)
    (f_e v_o f_e' v_o' : ℝ → Fin m → ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ),
    let Q := P.energyMatrix z
    let Qinv := Q⁻¹
    let w := Sum.elim (v_o z) (f_e z)
    let w' := Sum.elim (f_e' z) (v_o' z)
    η * dotProduct w (Q.mulVec w) + (1 / η) * dotProduct w' (Qinv.mulVec w')

/-- Admissibility predicate for a trial vector-field pair `(w, w')` on `[0, ∞)` used in
Theorem 4(c): `w` continuous on `[0, ∞)`, `w'` measurable on `ℝ`, `w(b) - w(a) = ∫_a^b w'` for
all `0 ≤ a ≤ b`, `w, w' ∈ L²(0, ∞)`, and `w(z) → 0` as `z → ∞`. -/
def IsTrialField {m : ℕ} (w w' : ℝ → Fin m → ℝ) : Prop :=
  (∀ i : Fin m, ContinuousOn (fun z => w z i) (Ici (0 : ℝ))) ∧
  (∀ i : Fin m, Measurable (fun z => w' z i)) ∧
  (∀ (a b : ℝ), 0 ≤ a → a ≤ b → ∀ i : Fin m, w b i - w a i = ∫ z in a..b, w' z i) ∧
  (∀ i : Fin m, IntegrableOn (fun z => (w z i) ^ 2) (Ioi (0 : ℝ)) volume) ∧
  (∀ i : Fin m, IntegrableOn (fun z => (w' z i) ^ 2) (Ioi (0 : ℝ)) volume) ∧
  (∀ i : Fin m, Tendsto (fun z : ℝ => w z i) atTop (𝓝 0))

/-! ## Internal 1D / ODE / Matrix Averages and Predicates -/

/-- Two-sided Lorentzian frequency average `(1/π) ∫_{-∞}^∞ (η / (η² + (ξ - ω)²)) F(ω) dω`. -/
noncomputable def lorentzAvgTwoSided (η ξ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + (ξ - ω) ^ 2)) * F ω

/-- Two-sided Cesàro frequency average `(1/(2Ω)) ∫_{-Ω}^Ω F(ω) dω`. -/
noncomputable def cesaroAvgTwoSided (Ω : ℝ) (F : ℝ → ℝ) : ℝ :=
  (1 / (2 * Ω)) * ∫ ω in (-Ω)..Ω, F ω

/-- Carathéodory solution predicate for a linear ODE `y' = A(τ) y` on `[0, T]`. -/
def IsLinearCaratheodorySol {ι : Type*} [Fintype ι] (T : ℝ) (A : ℝ → Matrix ι ι ℂ)
    (y : ℝ → ι → ℂ) : Prop :=
  (∀ i : ι, AbsolutelyContinuousOnInterval (fun τ => y τ i) 0 T) ∧
  ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T),
    ∀ i : ι, HasDerivAt (fun t => y t i) ((A τ).mulVec (y τ) i) τ

/-- Carathéodory solution predicate for the 1D scalar wave system (2.3) on `[0, T]`. -/
def IsScalar1DSol (P : ImpedanceProfile1D) (s : ℂ) (v f : ℝ → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval v 0 P.T ∧
  AbsolutelyContinuousOnInterval f 0 P.T ∧
  ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
    HasDerivAt v (-(s / (P.Z τ : ℂ)) * f τ) τ ∧
    HasDerivAt f (-(s * (P.Z τ : ℂ)) * v τ) τ

/-- Forced velocity field `v₁(τ, s)` on `[0, T]`. -/
noncomputable def scalar1DForcedV (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) : ℂ :=
  scalar1DFundMat P s τ 0 0 * scalar1DMobility P s + scalar1DFundMat P s τ 0 1

/-- Forced traction field `f₁(τ, s)` on `[0, T]`. -/
noncomputable def scalar1DForcedF (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) : ℂ :=
  scalar1DFundMat P s τ 1 0 * scalar1DMobility P s + scalar1DFundMat P s τ 1 1

/-- Fundamental matrix propagated downward from depth `τ₀` to `τ₀ + u`. -/
noncomputable def scalar1DFundMatFrom (P : ImpedanceProfile1D) (τ₀ : ℝ) (s : ℂ) (u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  peanoBaker (fun t => scalar1DMatrix P s (τ₀ + t)) u

/-- Internal traction-jump mobility `Y_{τ₀}(s)` at depth `τ₀ ∈ (0, T]`. -/
noncomputable def scalar1DInteriorMobility (P : ImpedanceProfile1D) (τ₀ : ℝ) (s : ℂ) : ℂ :=
  let Pdn := scalar1DFundMatFrom P τ₀ s (P.T - τ₀)
  let Ndn := Pdn 1 1 - (P.Z_b : ℂ) * Pdn 0 1
  scalar1DFundMat P s τ₀ 0 0 * Ndn / scalar1DDenom P s

/-- Internal velocity-jump transfer impedance `Z_int(τ₀, s)` at depth `τ₀ ∈ (0, T]`. -/
noncomputable def scalar1DInteriorImpedance (P : ImpedanceProfile1D) (τ₀ : ℝ) (s : ℂ) : ℂ :=
  let Pdn := scalar1DFundMatFrom P τ₀ s (P.T - τ₀)
  let Ddn := (P.Z_b : ℂ) * Pdn 0 0 - Pdn 1 0
  (-(scalar1DFundMat P s τ₀ 1 0 * Ddn)) / scalar1DDenom P s

/-- Loewner order `A ⪯ B` for complex matrices (`B - A` positive semidefinite). -/
def loewnerLe {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Prop :=
  (B - A).PosSemidef

/-! ## Shallow-Water Channels (Theorem 2(c) & Remark 2) -/

/-- Linearized 1D shallow-water channel profile `(h(x), b(x))` on `[0, L]` with uniform open ocean
`(h₀, b₀)` on `x ≥ L` and gravity `g > 0`. -/
structure ShallowWaterProfile where
  L : ℝ
  hL : 0 < L
  g : ℝ
  hg : 0 < g
  h : ℝ → ℝ
  b : ℝ → ℝ
  h_min : ℝ
  h_max : ℝ
  b_min : ℝ
  b_max : ℝ
  h₀ : ℝ
  b₀ : ℝ
  hh_min : 0 < h_min
  hb_min : 0 < b_min
  hh_meas : Measurable h
  hb_meas : Measurable b
  hh_bounds : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)), h_min ≤ h x ∧ h x ≤ h_max
  hb_bounds : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)), b_min ≤ b x ∧ b x ≤ b_max
  hh_ocean : ∀ x : ℝ, L ≤ x → h x = h₀
  hb_ocean : ∀ x : ℝ, L ≤ x → b x = b₀
  hh₀ : h_min ≤ h₀ ∧ h₀ ≤ h_max
  hb₀ : b_min ≤ b₀ ∧ b₀ ≤ b_max

/-- Shallow-water travel time coordinate `τ(x) = ∫_0^x (g h(x'))^{-1/2} dx'`. -/
noncomputable def ShallowWaterProfile.travelTime (W : ShallowWaterProfile) (x : ℝ) : ℝ :=
  ∫ x' in (0 : ℝ)..x, (W.g * W.h x') ^ (-(1 / 2 : ℝ))

/-- Shallow-water characteristic impedance `Z(x) = b(x) √(g h(x))`. -/
noncomputable def ShallowWaterProfile.impAtX (W : ShallowWaterProfile) (x : ℝ) : ℝ :=
  W.b x * Real.sqrt (W.g * W.h x)

/-! ## Causal Boltzmann Viscoelasticity and Friction (Theorem 3, Prop 1, Rem 2) -/

/-- Causal Boltzmann viscoelastic and parallel-drag medium on `[0, H]` overlying an elastic
basement of impedance `Z_b > 0`. -/
structure ViscoelasticProfile where
  H : ℝ
  hH : 0 < H
  Z_b : ℝ
  hZb : 0 < Z_b
  ρ : ℝ → ℝ
  ρ_min : ℝ
  ρ_max : ℝ
  hρ_min : 0 < ρ_min
  hρ_meas : Measurable ρ
  hρ_bounds : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), ρ_min ≤ ρ z ∧ ρ z ≤ ρ_max
  r : ℝ → ℝ
  r_max : ℝ
  hr_meas : Measurable r
  hr_bounds : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ r z ∧ r z ≤ r_max
  M_R : ℝ → ℝ
  M_min : ℝ
  M_max : ℝ
  hM_min : 0 < M_min
  hMR_meas : Measurable M_R
  hMR_bounds : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), M_min ≤ M_R z ∧ M_R z ≤ M_max
  η_KV : ℝ → ℝ
  η_KV_max : ℝ
  hKV_meas : Measurable η_KV
  hKV_bounds : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ η_KV z ∧ η_KV z ≤ η_KV_max
  ν : ℝ → Measure ℝ
  ν_mass_max : ℝ
  hν_mass_nonneg : 0 ≤ ν_mass_max
  hν_bound : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
    (ν z (Ioi (0 : ℝ))).toReal ≤ ν_mass_max ∧ ν z (Ioi (0 : ℝ)) ≠ ⊤
  hν_meas : ∀ s : ℂ, 0 ≤ s.re →
    Measurable (fun z : ℝ => ∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂(ν z))

/-- Causal Boltzmann viscoelastic modulus `M(z, s) = M_R(z) + η_KV(z) s + ∫_{(0,∞)} s/(s+γ) dν_z(γ)`. -/
noncomputable def boltzmannModulus (V : ViscoelasticProfile) (z : ℝ) (s : ℂ) : ℂ :=
  (V.M_R z : ℂ) + (V.η_KV z : ℂ) * s + ∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂(V.ν z)

/-- Unrelaxed modulus `M_U(z) = M_R(z) + ν_z((0, ∞))`. -/
noncomputable def unrelaxedModulus (V : ViscoelasticProfile) (z : ℝ) : ℝ :=
  V.M_R z + (V.ν z (Ioi (0 : ℝ))).toReal

/-- Coefficient matrix of the lossy viscoelastic ODE (2.17) in physical depth `z ∈ [0, H]`. -/
noncomputable def lossyMatrix (V : ViscoelasticProfile) (s : ℂ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(s / boltzmannModulus V z s); -(s * (V.ρ z : ℂ) + (V.r z : ℂ)), 0]

/-- Fundamental matrix of the lossy viscoelastic system on `[0, H]`. -/
noncomputable def lossyFundMat (V : ViscoelasticProfile) (s : ℂ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  peanoBaker (lossyMatrix V s) z

/-- Lossy characteristic denominator `D_lossy(s)`. -/
noncomputable def lossyDenom (V : ViscoelasticProfile) (s : ℂ) : ℂ :=
  (V.Z_b : ℂ) * lossyFundMat V s V.H 0 0 - lossyFundMat V s V.H 1 0

/-- Lossy surface mobility `Y_lossy(s)`. -/
noncomputable def lossyMobility (V : ViscoelasticProfile) (s : ℂ) : ℂ :=
  (lossyFundMat V s V.H 1 1 - (V.Z_b : ℂ) * lossyFundMat V s V.H 0 1) / lossyDenom V s

/-- Lossy surface-to-outcrop amplification `A_lossy(s)`. -/
noncomputable def lossyAmp (V : ViscoelasticProfile) (s : ℂ) : ℂ :=
  (V.Z_b : ℂ) / lossyDenom V s

/-- Lossy forced velocity `v₁(z, s)` and traction `f₁(z, s)`. -/
noncomputable def lossyForcedV (V : ViscoelasticProfile) (s : ℂ) (z : ℝ) : ℂ :=
  lossyFundMat V s z 0 0 * lossyMobility V s + lossyFundMat V s z 0 1

noncomputable def lossyForcedF (V : ViscoelasticProfile) (s : ℂ) (z : ℝ) : ℂ :=
  lossyFundMat V s z 1 0 * lossyMobility V s + lossyFundMat V s z 1 1

/-- Internal dissipation power `D(ω)` in Theorem 3 (following (2.18)). -/
noncomputable def lossyDissipation (V : ViscoelasticProfile) (ω : ℝ) : ℝ :=
  let s : ℂ := -Complex.I * (ω : ℂ)
  ∫ z in (0 : ℝ)..V.H,
    (ω * (-(boltzmannModulus V z s).im) / ‖boltzmannModulus V z s‖ ^ 2) *
      ‖lossyForcedF V s z‖ ^ 2 +
    V.r z * ‖lossyForcedV V s z‖ ^ 2

/-- Relaxed elastic reference profile obtained from `V` by setting `η_KV = 0`, `ν = 0`, `r = 0`. -/
noncomputable def ViscoelasticProfile.relaxedElastic (V : ViscoelasticProfile) :
    ViscoelasticProfile where
  H := V.H
  hH := V.hH
  Z_b := V.Z_b
  hZb := V.hZb
  ρ := V.ρ
  ρ_min := V.ρ_min
  ρ_max := V.ρ_max
  hρ_min := V.hρ_min
  hρ_meas := V.hρ_meas
  hρ_bounds := V.hρ_bounds
  r := fun _ => 0
  r_max := 0
  hr_meas := measurable_const
  hr_bounds := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  M_R := V.M_R
  M_min := V.M_min
  M_max := V.M_max
  hM_min := V.hM_min
  hMR_meas := V.hMR_meas
  hMR_bounds := V.hMR_bounds
  η_KV := fun _ => 0
  η_KV_max := 0
  hKV_meas := measurable_const
  hKV_bounds := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  ν := fun _ => 0
  ν_mass_max := 0
  hν_mass_nonneg := le_rfl
  hν_bound := Filter.Eventually.of_forall fun _ =>
    ⟨le_of_eq (congrArg ENNReal.toReal (show (0 : Measure ℝ) (Ioi (0 : ℝ)) = 0 from rfl) |>.trans
       ENNReal.toReal_zero),
     (show (0 : Measure ℝ) (Ioi (0 : ℝ)) = 0 from rfl).symm ▸ ENNReal.zero_ne_top⟩
  hν_meas := fun s _ =>
    (show (fun _ : ℝ => ∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂(0 : Measure ℝ)) = fun _ => (0 : ℂ) from
      funext fun _ => (Measure.restrict_zero (s := Ioi (0 : ℝ))).symm ▸
        integral_zero_measure (fun γ : ℝ => s / (s + (γ : ℂ)))) ▸ measurable_const

/-- Uniform tightness of relaxation measures near `z = 0`. -/
def IsUniformlyTightNearZero (V : ViscoelasticProfile) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ V.H ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) δ), (V.ν z (Ici R)).toReal ≤ ε

/-- Single-layer Zener (standard linear solid) profile for Proposition 1 (`prop:unrelaxed`). -/
noncomputable def zenerLayerProfile (h ρ₁ M_R M_U γ Z_b : ℝ)
    (hh : 0 < h) (hρ : 0 < ρ₁) (hMR : 0 < M_R) (hMU : M_R ≤ M_U) (hγ : 0 < γ) (hZb : 0 < Z_b) :
    ViscoelasticProfile where
  H := h
  hH := hh
  Z_b := Z_b
  hZb := hZb
  ρ := fun _ => ρ₁
  ρ_min := ρ₁
  ρ_max := ρ₁
  hρ_min := hρ
  hρ_meas := measurable_const
  hρ_bounds := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  r := fun _ => 0
  r_max := 0
  hr_meas := measurable_const
  hr_bounds := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  M_R := fun _ => M_R
  M_min := M_R
  M_max := M_R
  hM_min := hMR
  hMR_meas := measurable_const
  hMR_bounds := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  η_KV := fun _ => 0
  η_KV_max := 0
  hKV_meas := measurable_const
  hKV_bounds := Filter.Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
  ν := fun _ => ENNReal.ofReal (M_U - M_R) • Measure.dirac γ
  ν_mass_max := M_U - M_R
  hν_mass_nonneg := sub_nonneg.mpr hMU
  hν_bound := Filter.Eventually.of_forall fun _ =>
    let h1 : (ENNReal.ofReal (M_U - M_R) • Measure.dirac γ) (Ioi (0 : ℝ)) =
        ENNReal.ofReal (M_U - M_R) :=
      (congrFun (FunLike.coe_smul (ENNReal.ofReal (M_U - M_R)) (Measure.dirac γ)) (Ioi (0 : ℝ))).trans <|
        (Pi.smul_apply (ENNReal.ofReal (M_U - M_R)) (Measure.dirac γ) (Ioi (0 : ℝ))).trans <|
          (smul_eq_mul (ENNReal.ofReal (M_U - M_R)) (Measure.dirac γ (Ioi (0 : ℝ)))).trans <|
            (congrArg (ENNReal.ofReal (M_U - M_R) * ·)
              ((Measure.dirac_apply' γ measurableSet_Ioi).trans
                (Set.indicator_of_mem hγ (fun _ => (1 : ENNReal))))).trans
              (mul_one (ENNReal.ofReal (M_U - M_R)))
    ⟨h1.symm ▸ le_of_eq (ENNReal.toReal_ofReal (sub_nonneg.mpr hMU)),
     h1.symm ▸ ENNReal.ofReal_ne_top⟩
  hν_meas := fun _ _ => measurable_const

/-- Linearized 1D shallow-water profile with series bottom friction `r(x) ≥ 0` (Remark 2). -/
structure ShallowWaterFrictionProfile extends ShallowWaterProfile where
  r : ℝ → ℝ
  r_max : ℝ
  hr_meas : Measurable r
  hr_bounds : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) L), 0 ≤ r x ∧ r x ≤ r_max

/-- Coefficient matrix for shallow-water waves with series bottom friction. -/
noncomputable def frictionMatrix (W : ShallowWaterFrictionProfile) (s : ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -((s + (W.r x : ℂ)) / ((W.g * W.b x * W.h x : ℝ) : ℂ));
     -(s * (W.b x : ℂ)), 0]

noncomputable def frictionFundMat (W : ShallowWaterFrictionProfile) (s : ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  peanoBaker (frictionMatrix W s) x

noncomputable def frictionOceanZ (W : ShallowWaterFrictionProfile) : ℝ :=
  W.b₀ * Real.sqrt (W.g * W.h₀)

noncomputable def frictionDenom (W : ShallowWaterFrictionProfile) (s : ℂ) : ℂ :=
  (frictionOceanZ W : ℂ) * frictionFundMat W s W.L 0 0 - frictionFundMat W s W.L 1 0

noncomputable def frictionMobility (W : ShallowWaterFrictionProfile) (s : ℂ) : ℂ :=
  (frictionFundMat W s W.L 1 1 - (frictionOceanZ W : ℂ) * frictionFundMat W s W.L 0 1) /
    frictionDenom W s

noncomputable def frictionAmp (W : ShallowWaterFrictionProfile) (s : ℂ) : ℂ :=
  (frictionOceanZ W : ℂ) / frictionDenom W s

noncomputable def frictionForcedQ (W : ShallowWaterFrictionProfile) (s : ℂ) (x : ℝ) : ℂ :=
  frictionFundMat W s x 1 0 * frictionMobility W s + frictionFundMat W s x 1 1

noncomputable def frictionDissipation (W : ShallowWaterFrictionProfile) (ω : ℝ) : ℝ :=
  let s : ℂ := -Complex.I * (ω : ℂ)
  ∫ x in (0 : ℝ)..W.L,
    (W.r x / (W.g * W.b x * W.h x)) * ‖frictionForcedQ W s x‖ ^ 2

/-! ## Fast-Layer Sharpness Counterexamples (Proposition 2) -/

/-- Exact supercritical oblique-SH denominator for a fast surface layer (Proposition 2(i)). -/
noncomputable def supercriticalSHDenom (ρ₁ β₁ h₁ ρ_b β_b p s : ℝ) : ℝ :=
  let κ₁ := Real.sqrt (p ^ 2 - β₁⁻¹ ^ 2)
  let μ₁ := ρ₁ * β₁ ^ 2
  let Z_b := ρ_b * β_b * Real.sqrt (1 - p ^ 2 * β_b ^ 2)
  Z_b * Real.cos (s * h₁ * κ₁) - μ₁ * κ₁ * Real.sin (s * h₁ * κ₁)

/-- Exact supercritical oblique-SH surface mobility `Y(s, p)` (Proposition 2(i)). -/
noncomputable def supercriticalSHMobility (ρ₁ β₁ h₁ ρ_b β_b p s : ℝ) : ℝ :=
  let κ₁ := Real.sqrt (p ^ 2 - β₁⁻¹ ^ 2)
  let μ₁ := ρ₁ * β₁ ^ 2
  let Z_b := ρ_b * β_b * Real.sqrt (1 - p ^ 2 * β_b ^ 2)
  (μ₁ * κ₁ * Real.cos (s * h₁ * κ₁) + Z_b * Real.sin (s * h₁ * κ₁)) /
    (μ₁ * κ₁ * supercriticalSHDenom ρ₁ β₁ h₁ ρ_b β_b p s)

/-- Isotropic 2D P–SV `4 × 4` Stroh matrix `M(p)` (Proposition 2(ii)). -/
noncomputable def isotropicPSVStrohMatrix (ρ vP vS p : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let μ := ρ * vS ^ 2
  let M := ρ * vP ^ 2
  let lam := M - 2 * μ
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1 / μ, 0; 0, 1 / M]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, p; p * lam / M, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![ρ - 4 * μ * (lam + μ) * p ^ 2 / M, 0; 0, ρ]
  Matrix.fromBlocks B (-S) (-A) Bᵀ

/-- Exact downgoing basement impedance `Z_{b,dn}(p)` for a subcritical isotropic 2D P–SV half-space. -/
noncomputable def isotropicPSVBsmtZdn (ρ_b vPb vSb p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let qP := Real.sqrt (vPb⁻¹ ^ 2 - p ^ 2)
  let qS := Real.sqrt (vSb⁻¹ ^ 2 - p ^ 2)
  let μ := ρ_b * vSb ^ 2
  let denom := qP * qS + p ^ 2
  !![ρ_b * qP / denom, -(p * (ρ_b / denom - 2 * μ));
     p * (ρ_b / denom - 2 * μ), ρ_b * qS / denom]

/-- Propagator matrix for the three-layer supercritical P–SV stack in Proposition 2(ii). -/
noncomputable def psvCounterexamplePropagator (s : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let M₁ := isotropicPSVStrohMatrix (19 / 10) (11 / 5) (9 / 10) (3 / 20)
  let M₂ := isotropicPSVStrohMatrix 3 7 4 (3 / 20)
  let M₃ := isotropicPSVStrohMatrix (23 / 10) (19 / 5) (9 / 5) (3 / 20)
  matrixExp ((s * (2 / 5)) • M₃) * matrixExp ((s * 2) • M₂) * matrixExp ((s * (1 / 4)) • M₁)

/-! ## 3D Heterogeneous Media, Topography, and Finite-Footprint Resolvent (Theorem 5) -/

/-- Surface area of the incoming unit hemisphere `S^{d-1}_+` for `d ∈ {1, 2, 3}`. -/
noncomputable def hemisphereArea (d : ℕ) : ℝ :=
  match d with
  | 1 => 1
  | 2 => Real.pi
  | 3 => 2 * Real.pi
  | _ => 0

/-- Flat half-space boundary benchmark heat kernel `K_t^{flat}(0, 0) = 2 / (ρ₀ (4π c₀² t)^{d/2})`. -/
noncomputable def flatHeatKernel (d : ℕ) (ρ₀ c₀ t : ℝ) : ℝ :=
  2 / (ρ₀ * (4 * Real.pi * c₀ ^ 2 * t) ^ ((d : ℝ) / 2))

/-- Infinite tangent-cone apex heat kernel. -/
noncomputable def coneHeatKernel (d : ℕ) (Θ_loc ρ_x c_x t : ℝ) : ℝ :=
  (hemisphereArea d / Θ_loc) * (2 / (ρ_x * (4 * Real.pi * c_x ^ 2 * t) ^ ((d : ℝ) / 2)))

/-- Spectral-measure and scattering input data for Theorem 5(a)–(b) (Wilcox 1975; Yafaev 2010). -/
structure HeatKernelSpectralData (d : ℕ) where
  hd : d = 1 ∨ d = 2 ∨ d = 3
  ρ₀ : ℝ
  c₀ : ℝ
  hρ₀ : 0 < ρ₀
  hc₀ : 0 < c₀
  K : ℝ → ℝ
  ampSqDir : ℝ → ℝ
  hamp_nonneg : ∀ ω : ℝ, 0 ≤ ampSqDir ω
  hamp_meas : Measurable ampSqDir
  μ_other : Measure ℝ
  hspectral : ∀ t : ℝ, 0 < t →
    IntegrableOn (fun ω : ℝ => Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * ampSqDir ω) (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ_other ∧
    K t = (4 * hemisphereArea d / ((2 * Real.pi) ^ d * ρ₀ * c₀ ^ d)) *
            (∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * ampSqDir ω) +
          ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ_other

/-- Parabolic blow-up locality input for Theorem 5(b) (Mosco 1994; Kuwae–Shioya 2003; Davies 1989). -/
structure ConeBlowupData (d : ℕ) (S : HeatKernelSpectralData d) where
  Θ_loc : ℝ
  hΘ_loc : 0 < Θ_loc
  ρ_x : ℝ
  c_x : ℝ
  hρ_x : 0 < ρ_x
  hc_x : 0 < c_x
  hblowup : Tendsto (fun t : ℝ => S.K t / coneHeatKernel d Θ_loc ρ_x c_x t) (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- Finite-footprint 3D resolvent variational structure for Theorem 5(c). -/
structure FootprintResolventSpace (V B : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] where
  aForm : V →L[ℝ] V →L[ℝ] ℝ
  mForm : V →L[ℝ] V →L[ℝ] ℝ
  ha_symm : ∀ u v : V, aForm u v = aForm v u
  hm_symm : ∀ u v : V, mForm u v = mForm v u
  ha_nonneg : ∀ u : V, 0 ≤ aForm u u
  hm_nonneg : ∀ u : V, 0 ≤ mForm u u
  κ_min : ℝ
  ρ_min : ℝ
  hκ_min : 0 < κ_min
  hρ_min : 0 < ρ_min
  hcoerc : ∀ u : V, κ_min * ‖u‖ ^ 2 ≤ aForm u u + mForm u u
  trace : V →L[ℝ] B
  htrace_dense : DenseRange trace
  C_D : ℝ
  hC_D : 0 < C_D
  htrace_mult : ∀ (ε : ℝ) (u : V), 0 < ε → ε ≤ 1 →
    ‖trace u‖ ^ 2 ≤ C_D * (ε * aForm u u + ε⁻¹ * mForm u u)

/-- Real-axis variational objective in Theorem 5(c). -/
noncomputable def footprintObjective {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) (φ : B) (η : ℝ) (v : V) : ℝ :=
  2 * @inner ℝ B _ φ (F.trace v) - (1 / η) * F.aForm v v - η * F.mForm v v

/-- Real-axis Lax–Milgram weak solution predicate for `s = η > 0` (Theorem 5(c)). -/
def IsRealFootprintSol {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) (φ : B) (η : ℝ) (v : V) : Prop :=
  ∀ w : V, (1 / η) * F.aForm v w + η * F.mForm v w = @inner ℝ B _ φ (F.trace w)

/-- Complex weak solution predicate for `s ∈ ℂ₊` on `V × V` (Theorem 5(c)). -/
def IsComplexFootprintSol {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : FootprintResolventSpace V B) (φ : B) (s : ℂ) (v_re v_im : V) : Prop :=
  let α : ℂ := s⁻¹
  ∀ w : V,
    (α.re * F.aForm v_re w - α.im * F.aForm v_im w) +
      (s.re * F.mForm v_re w - s.im * F.mForm v_im w) = @inner ℝ B _ φ (F.trace w) ∧
    (α.re * F.aForm v_im w + α.im * F.aForm v_re w) +
      (s.re * F.mForm v_im w + s.im * F.mForm v_re w) = 0

end WaveAmp
