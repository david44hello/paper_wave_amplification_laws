-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Registry Challenge — Frequency-Averaged Wave Amplification Laws (Version 1)

This file contains all mathematical definitions referenced by the 4 compared statements
(Theorem 2(b) including Goto Problem 7.6 and Theorem 4(a)–(b)), followed by those four
compared theorem statements with open goals to be discharged by `RegistrySolution`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate ComplexOrder Topology

namespace WaveAmp

/-! ## 1. Frequency Average -/

/-- Unweighted Cesàro frequency average `(1/Ω) ∫_0^Ω F(ω) dω`. -/
noncomputable def cesaroAvg (Ω : ℝ) (F : ℝ → ℝ) : ℝ :=
  (1 / Ω) * ∫ ω in (0 : ℝ)..Ω, F ω

/-! ## 2. Entrywise Peano–Baker Fundamental Matrix for Linear Carathéodory ODEs -/

/-- The `n`-th iterated integral term in the Peano–Baker series for `P' = A(τ) P`, `P(0) = I`. -/
noncomputable def peanoBakerTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0, _ => 1
  | n + 1, τ => Matrix.of fun i j => ∫ u in (0 : ℝ)..τ, (A u * peanoBakerTerm A n u) i j

/-- Fundamental matrix `P(τ)` solving `P'(τ) = A(τ) P(τ)`, `P(0) = I`, via the entrywise
Peano–Baker series. -/
noncomputable def peanoBaker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑' n : ℕ, peanoBakerTerm A n τ i j

/-! ## 3. One-Dimensional Lossless Impedance Profiles (Theorem 2(b)) -/

/-- A uniformly positive, bounded measurable 1D impedance profile `Z(τ)` on `[0, ∞)` (measurable
on `ℝ`) matching a uniform basement impedance `Z_b` for all `τ ≥ T` (`T > 0`). -/
structure ImpedanceProfile1D where
  T : ℝ
  hT : 0 < T
  Z : ℝ → ℝ
  Z_min : ℝ
  Z_max : ℝ
  Z_b : ℝ
  hZ_min : 0 < Z_min
  hZ_meas : Measurable Z
  hZ_bounds : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), Z_min ≤ Z τ ∧ Z τ ≤ Z_max
  hZ_base : ∀ τ : ℝ, T ≤ τ → Z τ = Z_b
  hZ_b : Z_min ≤ Z_b ∧ Z_b ≤ Z_max

/-- The `2 × 2` coefficient matrix `s M(τ)` of the 1D wave system (2.3):
`v' = -(s / Z(τ)) f`, `f' = -s Z(τ) v`. -/
noncomputable def scalar1DMatrix (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(s / (P.Z τ : ℂ)); -(s * (P.Z τ : ℂ)), 0]

/-- Fundamental matrix `P(τ, s)` of the 1D scalar wave system with `P(0, s) = I₂`. -/
noncomputable def scalar1DFundMat (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  peanoBaker (scalar1DMatrix P s) τ

/-- Characteristic radiation denominator `D(s) = Z_b P₁₁(T, s) - P₂₁(T, s)`. -/
noncomputable def scalar1DDenom (P : ImpedanceProfile1D) (s : ℂ) : ℂ :=
  (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 0 - scalar1DFundMat P s P.T 1 0

/-- Surface-to-outcrop amplification `A(s) = v₂(0, s)` normalized to unit bare-rock outcrop motion
(`f₂(0) = 0`, `Z_b v₂(T) - f₂(T) = Z_b`). -/
noncomputable def scalar1DAmp (P : ImpedanceProfile1D) (s : ℂ) : ℂ :=
  (P.Z_b : ℂ) / scalar1DDenom P s

/-- Free-surface scattering velocity field `v₂(τ, s)` on `[0, T]` (`f₂(0) = 0`, `2 v_↑ = 1`). -/
noncomputable def scalar1DScattV (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) : ℂ :=
  scalar1DFundMat P s τ 0 0 * scalar1DAmp P s

/-- Free-surface scattering traction field `f₂(τ, s)` on `[0, T]` (`f₂(0) = 0`, `2 v_↑ = 1`). -/
noncomputable def scalar1DScattF (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) : ℂ :=
  scalar1DFundMat P s τ 1 0 * scalar1DAmp P s

/-- Right Lebesgue limit predicate at `τ₀` for a function `g : ℝ → ℝ`. -/
def HasRightLebesgueLimit (g : ℝ → ℝ) (τ₀ L : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (1 / h) * ∫ τ in τ₀..(τ₀ + h), |g τ - L|) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Left Lebesgue limit predicate at `τ₀` for a function `g : ℝ → ℝ`. -/
def HasLeftLebesgueLimit (g : ℝ → ℝ) (τ₀ L : ℝ) : Prop :=
  Tendsto (fun h : ℝ => (1 / h) * ∫ τ in (τ₀ - h)..τ₀, |g τ - L|) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- A discrete `n`-layer impedance stack (`n > 0`) with positive travel times `τ_k > 0`,
positive layer impedances `Z_k > 0`, and positive basement impedance `Z_b > 0`. -/
structure LayeredStack (n : ℕ) where
  hn : 0 < n
  thick : Fin n → ℝ
  hthick : ∀ k : Fin n, 0 < thick k
  imp : Fin n → ℝ
  himp : ∀ k : Fin n, 0 < imp k
  Z_b : ℝ
  hZb : 0 < Z_b

/-- Cumulative travel-time depth of the top of layer `k` (`k : ℕ`). -/
noncomputable def LayeredStack.cumDepth {n : ℕ} (S : LayeredStack n) (m : ℕ) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) < m then S.thick k else 0

/-- Piecewise-constant impedance function of a discrete `n`-layer stack. -/
noncomputable def LayeredStack.Zfun {n : ℕ} (S : LayeredStack n) (τ : ℝ) : ℝ :=
  if h : ∃ k : Fin n, S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1) then
    S.imp (Classical.choose h)
  else S.Z_b

/-! ## 4. Coupled Multi-Mode Elastic Stroh Strata (Theorem 4(a)–(b)) -/

/-- Hermitian part `Herm(M) = (1/2) (M + Mᴴ)` of a complex square matrix. -/
noncomputable def hermPart {ι : Type*} (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)

/-- Symmetric part `Sym(M) = (1/2) (M + Mᵀ)` of a real square matrix. -/
noncomputable def symPart {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Loewner order `A ⪯ B` for real matrices (`B - A` positive semidefinite). -/
def loewnerLeReal {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Prop :=
  (B - A).PosSemidef

/-- Horizontally stratified elastic medium of mode dimension `m > 0` (`m = 2` for 2D P–SV,
`m = 3` for 3D anisotropic elasticity) at fixed horizontal slowness `p`, with measurable `ρ` and
entrywise measurable symmetric `T(z)`, `R(z)`, symmetric `Γ(z) ⪰ 0` on `ℝ`, uniformly bounded
(`c_min ≤ ρ ≤ c_max`, `|T_ij|, |R_ij|, |Γ_ij| ≤ c_max`), uniformly elliptic (`T(z) ⪰ c_min I`,
`c_min > 0`), uniformly subcritical (`ρ(z) I - Γ(z) ⪰ δ₀ I`, `δ₀ > 0`) for all `z : ℝ`, and
matching a uniform basement `(ρ_b, T_b, R_b, Γ_b)` for all `z ≥ H` (`H > 0`). -/
structure StrohProfile (m : ℕ) where
  hm : 0 < m
  H : ℝ
  hH : 0 < H
  ρ : ℝ → ℝ
  Tmat : ℝ → Matrix (Fin m) (Fin m) ℝ
  Rmat : ℝ → Matrix (Fin m) (Fin m) ℝ
  Γmat : ℝ → Matrix (Fin m) (Fin m) ℝ
  ρ_b : ℝ
  T_b : Matrix (Fin m) (Fin m) ℝ
  R_b : Matrix (Fin m) (Fin m) ℝ
  Γ_b : Matrix (Fin m) (Fin m) ℝ
  c_min : ℝ
  c_max : ℝ
  δ₀ : ℝ
  hc_min : 0 < c_min
  hδ₀ : 0 < δ₀
  hρ_meas : Measurable ρ
  hT_meas : ∀ i j : Fin m, Measurable (fun z => Tmat z i j)
  hR_meas : ∀ i j : Fin m, Measurable (fun z => Rmat z i j)
  hΓ_meas : ∀ i j : Fin m, Measurable (fun z => Γmat z i j)
  hbase : ∀ z : ℝ, H ≤ z → ρ z = ρ_b ∧ Tmat z = T_b ∧ Rmat z = R_b ∧ Γmat z = Γ_b
  hT_symm : ∀ z : ℝ, (Tmat z).IsSymm
  hΓ_symm : ∀ z : ℝ, (Γmat z).IsSymm
  hT_pos : ∀ z : ℝ, loewnerLeReal (c_min • (1 : Matrix (Fin m) (Fin m) ℝ)) (Tmat z)
  hΓ_nonneg : ∀ z : ℝ, (Γmat z).PosSemidef
  hbounds : ∀ z : ℝ, c_min ≤ ρ z ∧ ρ z ≤ c_max ∧
    (∀ i j : Fin m, |Tmat z i j| ≤ c_max ∧ |Rmat z i j| ≤ c_max ∧ |Γmat z i j| ≤ c_max)
  hsubcrit : ∀ z : ℝ,
    loewnerLeReal (δ₀ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - Γmat z)

/-- Stroh compliance block `S(z) = T(z)⁻¹`. -/
noncomputable def StrohProfile.Sblock {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (P.Tmat z)⁻¹

/-- Stroh coupling block `B(z) = T(z)⁻¹ R(z)`. -/
noncomputable def StrohProfile.Bblock {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (P.Tmat z)⁻¹ * P.Rmat z

/-- Stroh inertia block `A(z) = ρ(z) I - Γ(z) + R(z)ᵀ T(z)⁻¹ R(z)`. -/
noncomputable def StrohProfile.Ablock {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - P.Γmat z + (P.Rmat z)ᵀ * (P.Tmat z)⁻¹ * P.Rmat z

/-- The `2m × 2m` symmetric Stroh energy-density matrix `Q(z) = [[A, -Bᵀ], [-B, S]]`. -/
noncomputable def StrohProfile.energyMatrix {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (P.Ablock z) (-(P.Bblock z)ᵀ) (-(P.Bblock z)) (P.Sblock z)

/-- The `2m × 2m` real Stroh system matrix `M(z) = [[B, -S], [-A, Bᵀ]]` (using `Fin m ⊕ Fin m`). -/
noncomputable def StrohProfile.strohMatrix {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (P.Bblock z) (-(P.Sblock z)) (-(P.Ablock z)) (P.Bblock z)ᵀ

/-- Sign-reversed slowness profile `-p` (replaces `R` by `-R`, keeping `ρ, T, Γ` unchanged). -/
def StrohProfile.negSlowness {m : ℕ} (P : StrohProfile m) : StrohProfile m where
  hm := P.hm
  H := P.H
  hH := P.hH
  ρ := P.ρ
  Tmat := P.Tmat
  Rmat := fun z => -(P.Rmat z)
  Γmat := P.Γmat
  ρ_b := P.ρ_b
  T_b := P.T_b
  R_b := -(P.R_b)
  Γ_b := P.Γ_b
  c_min := P.c_min
  c_max := P.c_max
  δ₀ := P.δ₀
  hc_min := P.hc_min
  hδ₀ := P.hδ₀
  hρ_meas := P.hρ_meas
  hT_meas := P.hT_meas
  hR_meas := fun i j => (P.hR_meas i j).neg
  hΓ_meas := P.hΓ_meas
  hbase := fun z hz => let h := P.hbase z hz; ⟨h.1, h.2.1, congrArg Neg.neg h.2.2.1, h.2.2.2⟩
  hT_symm := P.hT_symm
  hΓ_symm := P.hΓ_symm
  hT_pos := P.hT_pos
  hΓ_nonneg := P.hΓ_nonneg
  hbounds := fun z =>
    let h := P.hbounds z
    ⟨h.1, h.2.1, fun i j =>
      let hij := h.2.2 i j
      ⟨hij.1, (abs_neg (P.Rmat z i j)).symm ▸ hij.2.1, hij.2.2⟩⟩
  hsubcrit := P.hsubcrit

/-- Entrywise real matrix exponential `exp(A) = ∑_{n=0}^∞ (n!)⁻¹ A^n`. -/
noncomputable def matrixExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (A ^ n) i j)

/-- Predicate characterizing the real downgoing basement impedance matrix `Z_dn` (`f = Z_dn v`
spanning the exponentially decaying `z → +∞` invariant subspace of `M_b`). -/
def IsDowngoingImpedance {m : ℕ} (S_b B_b A_b : Matrix (Fin m) (Fin m) ℝ)
    (Z : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Z * S_b * Z - Z * B_b + B_bᵀ * Z - A_b = 0 ∧
  ∀ i j : Fin m, Tendsto (fun z : ℝ => matrixExp (z • (B_b - S_b * Z)) i j) atTop (𝓝 0)

/-- Predicate characterizing the real upgoing basement impedance matrix `Z_up` (`f = -Z_up v`
spanning the exponentially decaying `z → -∞` invariant subspace of `M_b`). -/
def IsUpgoingImpedance {m : ℕ} (S_b B_b A_b : Matrix (Fin m) (Fin m) ℝ)
    (Z : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Z * S_b * Z + Z * B_b - B_bᵀ * Z - A_b = 0 ∧
  ∀ i j : Fin m, Tendsto (fun z : ℝ => matrixExp ((-z) • (B_b + S_b * Z)) i j) atTop (𝓝 0)

/-- Entrywise Peano–Baker fundamental matrix for `y' = s M(z) y` on `Fin m ⊕ Fin m`. -/
noncomputable def StrohProfile.fundMat {m : ℕ} (P : StrohProfile m) (s : ℂ) (z : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  peanoBaker (fun u => s • (P.strohMatrix u).map Complex.ofReal) z

/-- Forced surface mobility matrix `Y(s, p) = D(s)⁻¹ (P₂₂(H, s) - Z_dn P₁₂(H, s))` given the
downgoing basement impedance `Z_dn`. -/
noncomputable def StrohProfile.mobility {m : ℕ} (P : StrohProfile m)
    (Z_dn : Matrix (Fin m) (Fin m) ℝ) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  let Φ := P.fundMat s P.H
  let P11 := Φ.toBlocks₁₁
  let P12 := Φ.toBlocks₁₂
  let P21 := Φ.toBlocks₂₁
  let P22 := Φ.toBlocks₂₂
  let Zc := Z_dn.map Complex.ofReal
  (Zc * P11 - P21)⁻¹ * (P22 - Zc * P12)

/-- Free-surface velocity matrix `T_v(s, p)` for unit incident upgoing basement velocity, given
`Z_dn` and `Z_up`. -/
noncomputable def StrohProfile.surfaceTransfer {m : ℕ} (P : StrohProfile m)
    (Z_dn Z_up : Matrix (Fin m) (Fin m) ℝ) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  let Φ := P.fundMat s P.H
  let P11 := Φ.toBlocks₁₁
  let P21 := Φ.toBlocks₂₁
  let Zdn := Z_dn.map Complex.ofReal
  let Zup := Z_up.map Complex.ofReal
  (Zdn * P11 - P21)⁻¹ * (Zdn + Zup)

/-- Bare-rock reference transfer matrix `T_bare(p) = Z_dn⁻¹ (Z_dn + Z_up)`. -/
noncomputable def bareRockTransfer {m : ℕ}
    (Z_dn Z_up : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  (Z_dn.map Complex.ofReal)⁻¹ * ((Z_dn + Z_up).map Complex.ofReal)

/-- Outcrop-normalized scattering amplification matrix `A(ω, p) = T_v(-iω, p) T_bare(p)⁻¹`. -/
noncomputable def StrohProfile.ampMatrix {m : ℕ} (P : StrohProfile m)
    (Z_dn Z_up : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  P.surfaceTransfer Z_dn Z_up (-Complex.I * (ω : ℂ)) * (bareRockTransfer Z_dn Z_up)⁻¹

end WaveAmp

namespace WaveAmp.Paper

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
      atTop (𝓝 (P.Z_b * Z_minus * Z_plus / (Z_minus + Z_plus))) := by
  sorry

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
          atTop (𝓝 (S.Z_b / 2)) := by
  sorry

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
  sorry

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
        atTop (𝓝 (hermPart ZsurfInvC i j)) := by
  sorry

end WaveAmp.Paper
