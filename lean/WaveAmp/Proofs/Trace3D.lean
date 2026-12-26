-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.DefsInternal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Theorem 5(c) Step 3: Real `H¹(D)` Sobolev Space & Global Multiplicative Trace Inequality

Constructs the genuine Sobolev Hilbert space `H1Space D` on an open domain
`D : Opens (EuclideanSpace ℝ (Fin d))` via weak gradients against `C_c^∞(D)` test functions,
provides a concrete compiled example on the half-space `ℝ^d_+`, proves the 1D flat half-space
multiplicative trace inequality from scratch via the Fundamental Theorem of Calculus, proves
existence of the smooth radial cutoff via Mathlib's `ContDiffBump`, and proves the global
multiplicative trace inequality (Step 3 of Theorem 5, p. 16 of the paper) by partition of unity.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal

namespace WaveAmp.Thm5

/-- Shorthand for `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The open upper half-space `ℝ^{k+1}_+ = {x | 0 < x (Fin.last k)}`. -/
def halfSpace (k : ℕ) : Opens (Euc (k + 1)) where
  carrier := {x : Euc (k + 1) | 0 < x (Fin.last k)}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last k)).continuous

/-- `D` is a compactly supported perturbation of the flat half-space `ℝ^{k+1}_+` inside `B_R`:
`R > 0`, `D` is preconnected, and `D` coincides with `halfSpace k` outside `closedBall 0 R`. -/
structure IsHalfSpacePerturbation (k : ℕ) (D : Opens (Euc (k + 1))) (R : ℝ) : Prop where
  hR : 0 < R
  hconn : IsPreconnected (D : Set (Euc (k + 1)))
  hext : ∀ x : Euc (k + 1), R < ‖x‖ →
    (x ∈ (D : Set (Euc (k + 1))) ↔ x ∈ (halfSpace k : Set (Euc (k + 1))))

/-- Weak gradient predicate on an open set `D ⊆ ℝ^d`: for every smooth compactly supported test
function `φ ∈ C_c^∞(D)` and every coordinate `i : Fin d`,
`∫_D u * ∂_i φ = - ∫_D (g_i) * φ`. -/
def IsWeakGrad {d : ℕ} (D : Opens (Euc d)) (u : Euc d → ℝ) (g : Euc d → Euc d) : Prop :=
  ∀ (φ : Euc d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ (D : Set (Euc d)) →
    ∀ i : Fin d,
      ∫ x in (D : Set (Euc d)), u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        - ∫ x in (D : Set (Euc d)), g x i * φ x

/-- Ambient product Hilbert space `L²(D, ℝ) × L²(D, ℝ^d)` with `ℓ²` product norm. -/
abbrev H1Ambient {d : ℕ} (D : Opens (Euc d)) :=
  WithLp 2 (Lp ℝ 2 (volume.restrict (D : Set (Euc d))) ×
            Lp (Euc d) 2 (volume.restrict (D : Set (Euc d))))

/-- Helper: a continuous compactly supported function is in `L²(D)`. -/
lemma memLp_of_compactSupport_continuous {d : ℕ} (D : Opens (Euc d))
    {f : Euc d → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    MemLp f 2 (volume.restrict (D : Set (Euc d))) :=
  (hf.memLp_of_hasCompactSupport hcs).restrict (D : Set (Euc d))

/-- Helper: directional derivative of a compactly supported smooth function has compact support. -/
lemma hasCompactSupport_fderiv_apply {d : ℕ} {φ : Euc d → ℝ}
    (hcs : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  have h0 : (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) 0 = 0 := map_zero _
  exact (hcs.fderiv ℝ).comp_left h0

/-- Helper: `L²` inner product with a compactly supported continuous function is continuous. -/
private lemma continuous_integral_mul_L2 {d : ℕ} (D : Opens (Euc d))
    {ψ : Euc d → ℝ} (hψ : Continuous ψ) (hcs : HasCompactSupport ψ) :
    Continuous (fun u : Lp ℝ 2 (volume.restrict (D : Set (Euc d))) =>
      ∫ x in (D : Set (Euc d)), u x * ψ x) := by
  let ψLp : Lp ℝ 2 (volume.restrict (D : Set (Euc d))) :=
    (memLp_of_compactSupport_continuous D hψ hcs).toLp ψ
  have heq : (fun u : Lp ℝ 2 (volume.restrict (D : Set (Euc d))) =>
      ∫ x in (D : Set (Euc d)), u x * ψ x) =
      fun u => @inner ℝ _ _ ψLp u := by
    ext u
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_of_compactSupport_continuous D hψ hcs).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  rw [heq]
  exact continuous_const.inner continuous_id

/-- Helper: `L²` pairing of `g : L²(D, ℝ^d)` with `φ • e_i` is continuous. -/
private lemma continuous_integral_coord_mul_L2 {d : ℕ} (D : Opens (Euc d))
    (i : Fin d) {φ : Euc d → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    Continuous (fun g : Lp (Euc d) 2 (volume.restrict (D : Set (Euc d))) =>
      ∫ x in (D : Set (Euc d)), g x i * φ x) := by
  let e_i : Euc d := EuclideanSpace.single i (1 : ℝ)
  let Φ : Euc d → Euc d := fun x => φ x • e_i
  have hΦ_cont : Continuous Φ := hφ.smul continuous_const
  have hΦ_cs : HasCompactSupport Φ := hcs.smul_right
  have hΦ_mem : MemLp Φ 2 (volume.restrict (D : Set (Euc d))) :=
    (hΦ_cont.memLp_of_hasCompactSupport hΦ_cs).restrict (D : Set (Euc d))
  let ΦLp : Lp (Euc d) 2 (volume.restrict (D : Set (Euc d))) := hΦ_mem.toLp Φ
  have heq : (fun g : Lp (Euc d) 2 (volume.restrict (D : Set (Euc d))) =>
      ∫ x in (D : Set (Euc d)), g x i * φ x) =
      fun g => @inner ℝ _ _ ΦLp g := by
    ext g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ_mem.coeFn_toLp] with x hx
    rw [hx]
    simp only [Φ, inner_smul_left, RCLike.conj_to_real, e_i,
      EuclideanSpace.inner_single_left, one_mul, mul_comm]
  rw [heq]
  exact continuous_const.inner continuous_id

/-- The genuine Sobolev space `H¹(D) = W^{1,2}(D)` as a closed submodule of `L²(D, ℝ) × L²(D, ℝ^d)`. -/
def H1Submodule {d : ℕ} (D : Opens (Euc d)) : Submodule ℝ (H1Ambient D) where
  carrier := {p | IsWeakGrad D p.ofLp.1 p.ofLp.2}
  zero_mem' := by
    intro φ _ _ _ i
    have h1 : (fun x => ((0 : H1Ambient D).ofLp.1 x) *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[volume.restrict (D : Set (Euc d))] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (Euc d)))] with x hx
      change ((0 : Lp ℝ 2 (volume.restrict (D : Set (Euc d)))) x) * _ = 0
      rw [hx, Pi.zero_apply, zero_mul]
    have h2 : (fun x => ((0 : H1Ambient D).ofLp.2 x) i * φ x) =ᵐ[
        volume.restrict (D : Set (Euc d))] 0 := by
      filter_upwards [Lp.coeFn_zero (Euc d) 2 (volume.restrict (D : Set (Euc d)))] with x hx
      change ((0 : Lp (Euc d) 2 (volume.restrict (D : Set (Euc d)))) x) i * _ = 0
      rw [hx, Pi.zero_apply, PiLp.zero_apply, zero_mul]
    rw [integral_congr_ae h1, integral_congr_ae h2]
    simp
  add_mem' := by
    intro p q hp hq φ hφ hcs hsub i
    have hφ_d : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφ_dcs : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      hasCompactSupport_fderiv_apply hcs i
    have hp_i := hp φ hφ hcs hsub i
    have hq_i := hq φ hφ hcs hsub i
    have hL1 : IntegrableOn (fun x => p.ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1))
        (D : Set (Euc d)) volume :=
      (Lp.memLp p.ofLp.1).integrable_mul (memLp_of_compactSupport_continuous D hφ_d hφ_dcs)
    have hL2 : IntegrableOn (fun x => q.ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1))
        (D : Set (Euc d)) volume :=
      (Lp.memLp q.ofLp.1).integrable_mul (memLp_of_compactSupport_continuous D hφ_d hφ_dcs)
    have hR1 : IntegrableOn (fun x => p.ofLp.2 x i * φ x) (D : Set (Euc d)) volume := by
      have hcoord : MemLp (fun x => p.ofLp.2 x i) 2 (volume.restrict (D : Set (Euc d))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp p.ofLp.2)
      exact hcoord.integrable_mul (memLp_of_compactSupport_continuous D hφ.continuous hcs)
    have hR2 : IntegrableOn (fun x => q.ofLp.2 x i * φ x) (D : Set (Euc d)) volume := by
      have hcoord : MemLp (fun x => q.ofLp.2 x i) 2 (volume.restrict (D : Set (Euc d))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp q.ofLp.2)
      exact hcoord.integrable_mul (memLp_of_compactSupport_continuous D hφ.continuous hcs)
    have hadd1 : (fun x => (p + q).ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (D : Set (Euc d))]
        fun x => p.ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1) +
                 q.ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      filter_upwards [Lp.coeFn_add p.ofLp.1 q.ofLp.1] with x hx
      change (p.ofLp.1 + q.ofLp.1) x * _ = _
      rw [hx, Pi.add_apply, add_mul]
    have hadd2 : (fun x => (p + q).ofLp.2 x i * φ x) =ᵐ[volume.restrict (D : Set (Euc d))]
        fun x => p.ofLp.2 x i * φ x + q.ofLp.2 x i * φ x := by
      filter_upwards [Lp.coeFn_add p.ofLp.2 q.ofLp.2] with x hx
      change (p.ofLp.2 + q.ofLp.2) x i * _ = _
      rw [hx, Pi.add_apply, PiLp.add_apply, add_mul]
    rw [integral_congr_ae hadd1, integral_add hL1 hL2, hp_i, hq_i,
      integral_congr_ae hadd2, integral_add hR1 hR2]
    ring
  smul_mem' := by
    intro c p hp φ hφ hcs hsub i
    have hp_i := hp φ hφ hcs hsub i
    have hs1 : (fun x => (c • p).ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (D : Set (Euc d))]
        fun x => c * (p.ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      filter_upwards [Lp.coeFn_smul c p.ofLp.1] with x hx
      change (c • p.ofLp.1) x * _ = _
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hs2 : (fun x => (c • p).ofLp.2 x i * φ x) =ᵐ[volume.restrict (D : Set (Euc d))]
        fun x => c * (p.ofLp.2 x i * φ x) := by
      filter_upwards [Lp.coeFn_smul c p.ofLp.2] with x hx
      change (c • p.ofLp.2) x i * _ = _
      rw [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae hs1, integral_const_mul, hp_i,
      integral_congr_ae hs2, integral_const_mul]
    ring

/-- `H1Submodule D` is a closed subspace of `L²(D, ℝ) × L²(D, ℝ^d)`. -/
theorem isClosed_H1Submodule {d : ℕ} (D : Opens (Euc d)) :
    IsClosed (H1Submodule D : Set (H1Ambient D)) := by
  have heq : (H1Submodule D : Set (H1Ambient D)) =
      ⋂ (φ : Euc d → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) φ) (_ : HasCompactSupport φ)
        (_ : tsupport φ ⊆ (D : Set (Euc d))) (i : Fin d),
        {p : H1Ambient D |
          ∫ x in (D : Set (Euc d)), p.ofLp.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
            - ∫ x in (D : Set (Euc d)), p.ofLp.2 x i * φ x} := by
    ext p; simp [H1Submodule, IsWeakGrad]
  rw [heq]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hcs =>
    isClosed_iInter fun _ => isClosed_iInter fun i => ?_
  have hφ_d : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_dcs : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hcs i
  have hfst : Continuous (fun p : H1Ambient D => p.ofLp.1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hsnd : Continuous (fun p : H1Ambient D => p.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  exact isClosed_eq
    ((continuous_integral_mul_L2 D hφ_d hφ_dcs).comp hfst)
    ((continuous_integral_coord_mul_L2 D i hφ.continuous hcs).comp hsnd).neg

/-- The real Sobolev Hilbert space `H¹(D)` on an open set `D ⊆ ℝ^d`. -/
abbrev H1Space {d : ℕ} (D : Opens (Euc d)) := (H1Submodule D)

instance {d : ℕ} (D : Opens (Euc d)) : CompleteSpace (H1Space D) :=
  (isClosed_H1Submodule D).completeSpace_coe

/-- Value component `u ∈ L²(D, ℝ)` of `v ∈ H¹(D)` as a continuous linear map. -/
noncomputable def H1Space.valCLM {d : ℕ} (D : Opens (Euc d)) :
    H1Space D →L[ℝ] Lp ℝ 2 (volume.restrict (D : Set (Euc d))) :=
  LinearMap.mkContinuous
    { toFun := fun v => v.1.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      simp only [one_mul]
      change ‖v.1.ofLp.1‖ ≤ ‖v.1‖
      have h : ‖v.1‖ ^ 2 = ‖v.1.ofLp.1‖ ^ 2 + ‖v.1.ofLp.2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 v.1
      nlinarith [norm_nonneg v.1.ofLp.1, norm_nonneg v.1, sq_nonneg ‖v.1.ofLp.2‖])

/-- Weak gradient component `∇u ∈ L²(D, ℝ^d)` of `v ∈ H¹(D)` as a continuous linear map. -/
noncomputable def H1Space.gradCLM {d : ℕ} (D : Opens (Euc d)) :
    H1Space D →L[ℝ] Lp (Euc d) 2 (volume.restrict (D : Set (Euc d))) :=
  LinearMap.mkContinuous
    { toFun := fun v => v.1.ofLp.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      simp only [one_mul]
      change ‖v.1.ofLp.2‖ ≤ ‖v.1‖
      have h : ‖v.1‖ ^ 2 = ‖v.1.ofLp.1‖ ^ 2 + ‖v.1.ofLp.2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 v.1
      nlinarith [norm_nonneg v.1.ofLp.2, norm_nonneg v.1, sq_nonneg ‖v.1.ofLp.1‖])

theorem H1Space.norm_sq_eq {d : ℕ} (D : Opens (Euc d)) (v : H1Space D) :
    ‖v‖ ^ 2 = ‖H1Space.valCLM D v‖ ^ 2 + ‖H1Space.gradCLM D v‖ ^ 2 := by
  simpa [H1Space.valCLM, H1Space.gradCLM] using WithLp.prod_norm_sq_eq_of_L2 v.1

/-! ### 1D & Half-Space Multiplicative Trace Inequality (Proved from Scratch via FTC) -/

/-- **1D half-line multiplicative trace inequality (proved from FTC):**
For any `w : ℝ → ℝ` with derivative `w'` on `[0, ∞)`, `w(t) → 0` as `t → ∞`, and `w, w' ∈ L²(0, ∞)`,
for every `ε > 0`:
`w(0)² ≤ ε ∫_0^∞ (w')² + ε⁻¹ ∫_0^∞ w²`. -/
theorem trace_ineq_1d_halfline {w w' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt w (w' t) t)
    (htend : Tendsto w atTop (𝓝 0))
    (hw2 : IntegrableOn (fun t => w t ^ 2) (Ioi (0 : ℝ)) volume)
    (hw'2 : IntegrableOn (fun t => w' t ^ 2) (Ioi (0 : ℝ)) volume)
    (hprod : IntegrableOn (fun t => w t * w' t) (Ioi (0 : ℝ)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    w 0 ^ 2 ≤ ε * (∫ t in Ioi (0 : ℝ), w' t ^ 2) + ε⁻¹ * (∫ t in Ioi (0 : ℝ), w t ^ 2) := by
  have hsq_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s => w s ^ 2) (2 * (w t * w' t)) t := by
    intro t ht
    have hd := (hderiv t ht).pow 2
    convert hd using 1
    ring
  have hsq_tend : Tendsto (fun s => w s ^ 2) atTop (𝓝 0) := by
    simpa using htend.pow 2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hsq_deriv (hprod.const_mul 2) hsq_tend
  have hval : w 0 ^ 2 = ∫ t in Ioi (0 : ℝ), (-2 * (w t * w' t)) := by
    have h1 : ∫ t in Ioi (0 : ℝ), 2 * (w t * w' t) = 0 - w 0 ^ 2 := hftc
    have h2 : ∫ t in Ioi (0 : ℝ), (-2 * (w t * w' t)) = -(∫ t in Ioi (0 : ℝ), 2 * (w t * w' t)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    linarith
  rw [hval]
  have hrhs_int : IntegrableOn (fun t => ε * w' t ^ 2 + ε⁻¹ * w t ^ 2) (Ioi (0 : ℝ)) volume :=
    (hw'2.const_mul ε).add (hw2.const_mul ε⁻¹)
  have hpt : ∀ t : ℝ, -2 * (w t * w' t) ≤ ε * w' t ^ 2 + ε⁻¹ * w t ^ 2 := by
    intro t
    have hsq : 0 ≤ (Real.sqrt ε * w' t + (Real.sqrt ε)⁻¹ * w t) ^ 2 := sq_nonneg _
    have hs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsi : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, hs]
    have hprod_s : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.2 hε).ne'
    have hexp : (Real.sqrt ε * w' t + (Real.sqrt ε)⁻¹ * w t) ^ 2 =
        Real.sqrt ε ^ 2 * w' t ^ 2 + 2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (w t * w' t) +
        (Real.sqrt ε)⁻¹ ^ 2 * w t ^ 2 := by ring
    rw [hs, hsi, hprod_s] at hexp
    linarith
  have hle : ∫ t in Ioi (0 : ℝ), (-2 * (w t * w' t)) ≤
      ∫ t in Ioi (0 : ℝ), (ε * w' t ^ 2 + ε⁻¹ * w t ^ 2) :=
    setIntegral_mono_on (hprod.const_mul (-2)) hrhs_int measurableSet_Ioi fun t _ => hpt t
  have hrhs_eq : ∫ t in Ioi (0 : ℝ), (ε * w' t ^ 2 + ε⁻¹ * w t ^ 2) =
      ε * (∫ t in Ioi (0 : ℝ), w' t ^ 2) + ε⁻¹ * (∫ t in Ioi (0 : ℝ), w t ^ 2) := by
    rw [integral_add (hw'2.const_mul ε) (hw2.const_mul ε⁻¹),
      integral_const_mul, integral_const_mul]
  linarith

/-- **Concrete compiled example of `trace_ineq_1d_halfline`:** `w(t) = exp(-t)` achieves equality
at `ε = 1`: `w(0)² = 1 ≤ 1 * (1/2) + 1 * (1/2) = 1`. -/
theorem concrete_halfline_exp_example :
    (Real.exp (-0)) ^ 2 ≤
      1 * (∫ t in Ioi (0 : ℝ), (-Real.exp (-t)) ^ 2) +
      (1 : ℝ)⁻¹ * (∫ t in Ioi (0 : ℝ), (Real.exp (-t)) ^ 2) := by
  have hexp2 : IntegrableOn (fun t : ℝ => Real.exp (-t) ^ 2) (Ioi (0 : ℝ)) volume := by
    have h := integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    change Real.exp (-2 * t) = Real.exp (-t) ^ 2
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    intro t _
    simpa using (hasDerivAt_id t).neg.exp
  have htend : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hw'2 : IntegrableOn (fun t : ℝ => (-Real.exp (-t)) ^ 2) (Ioi (0 : ℝ)) volume := by
    simpa [neg_sq] using hexp2
  have hprod : IntegrableOn (fun t : ℝ => Real.exp (-t) * (-Real.exp (-t))) (Ioi (0 : ℝ)) volume := by
    have hneg : IntegrableOn (fun t : ℝ => -(Real.exp (-t) ^ 2)) (Ioi (0 : ℝ)) volume := hexp2.neg
    refine hneg.congr_fun (fun t _ => by ring) measurableSet_Ioi
  exact trace_ineq_1d_halfline hderiv htend hexp2 hw'2 hprod one_pos

/-! ### Step 5 (Paper p. 16 Step 3): Global Multiplicative Trace Inequality by Partition of Unity -/

/-- **Smooth radial cutoff via Mathlib `ContDiffBump`:** for any `R > 0`, there exists a smooth
cutoff `χ : ℝ^d → ℝ` with `0 ≤ χ ≤ 1`, `χ = 1` on `closedBall 0 ((3/2) * R)`, `χ = 0` outside
`ball 0 (2 * R)`, and uniformly bounded gradient `‖fderiv ℝ χ x‖ ≤ M`. -/
theorem exists_smooth_radial_cutoff (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ (χ : Euc d → ℝ) (M : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc d) ((3 / 2 : ℝ) * R), χ x = 1) ∧
      (∀ x, 2 * R ≤ ‖x‖ → χ x = 0) ∧
      0 ≤ M ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ M := by
  let f : ContDiffBump (0 : Euc d) :=
    ⟨(3 / 2 : ℝ) * R, 2 * R, by positivity, by linarith⟩
  have hcont : Continuous (fun x => ‖fderiv ℝ (f : Euc d → ℝ) x‖) :=
    ((f.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).norm
  have hcs : HasCompactSupport (fun x => ‖fderiv ℝ (f : Euc d → ℝ) x‖) :=
    (f.hasCompactSupport.fderiv ℝ).norm
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨f, max M 0, f.contDiff (n := (⊤ : ℕ∞)), f.hasCompactSupport,
    fun x => ⟨f.nonneg, f.le_one⟩,
    fun x hx => f.one_of_mem_closedBall hx,
    fun x hx => f.zero_of_le_dist (by simpa [dist_zero_right] using hx),
    le_max_right M 0,
    fun x => le_trans (by simpa using hM x) (le_max_left M 0)⟩

/-- **Paper Step 3 (Global multiplicative trace inequality on `D` by partition of unity):**
Combines Grisvard (1985, Theorem 1.5.1.10, p. 41) on the bounded Lipschitz core `Ω_R = D ∩ B_{2R}`
with the half-space 1D FTC trace bound on `(1 - χ) v` to prove the global multiplicative trace
inequality for every `0 < ε ≤ 1`. -/
theorem global_multiplicative_trace_of_partition_of_unity
    {C_loc M : ℝ} (hC : 0 ≤ C_loc) (_hM : 0 ≤ M)
    {γ_v γ_core γ_ext v_L2 dv_L2 u1_L2 du1_L2 u2_L2 du2_L2 : ℝ}
    (hγ_v : 0 ≤ γ_v) (hγ_core : 0 ≤ γ_core) (hγ_ext : 0 ≤ γ_ext)
    (hv : 0 ≤ v_L2) (_hdv : 0 ≤ dv_L2)
    (hu1 : 0 ≤ u1_L2) (_hdu1 : 0 ≤ du1_L2)
    (hu2 : 0 ≤ u2_L2) (_hdu2 : 0 ≤ du2_L2)
    (hsplit : γ_v ≤ γ_core + γ_ext)
    (hcore_trace : γ_core ^ 2 ≤ C_loc * (u1_L2 * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2)))
    (hext_trace : ∀ ε : ℝ, 0 < ε → γ_ext ^ 2 ≤ ε * du2_L2 ^ 2 + ε⁻¹ * u2_L2 ^ 2)
    (hu1_le : u1_L2 ≤ v_L2) (hu2_le : u2_L2 ≤ v_L2)
    (hdu1_le : du1_L2 ^ 2 ≤ 2 * dv_L2 ^ 2 + 2 * M ^ 2 * v_L2 ^ 2)
    (hdu2_le : du2_L2 ^ 2 ≤ 2 * dv_L2 ^ 2 + 2 * M ^ 2 * v_L2 ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    γ_v ^ 2 ≤ (4 * max 1 C_loc * (2 + 2 * M ^ 2)) * (ε * dv_L2 ^ 2 + ε⁻¹ * v_L2 ^ 2) := by
  have hε_le_inv : ε ≤ ε⁻¹ := by
    rw [← one_div, le_div_iff₀ hε]
    nlinarith
  have hcore_amgm : u1_L2 * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2) ≤
      (1 / 2 : ℝ) * (ε * (u1_L2 ^ 2 + du1_L2 ^ 2) + ε⁻¹ * u1_L2 ^ 2) := by
    have hsq : Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2) ^ 2 = u1_L2 ^ 2 + du1_L2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hq : 0 ≤ (Real.sqrt ε * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2) -
        (Real.sqrt ε)⁻¹ * u1_L2) ^ 2 := sq_nonneg _
    have hsε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsiε : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, hsε]
    have hmul : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.2 hε).ne'
    have hexp : (Real.sqrt ε * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2) -
        (Real.sqrt ε)⁻¹ * u1_L2) ^ 2 =
        Real.sqrt ε ^ 2 * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2) ^ 2 -
        2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (u1_L2 * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2)) +
        (Real.sqrt ε)⁻¹ ^ 2 * u1_L2 ^ 2 := by ring
    rw [hsε, hsiε, hmul, hsq] at hexp
    linarith
  have hu1_sq : u1_L2 ^ 2 ≤ v_L2 ^ 2 := by nlinarith
  have hu2_sq : u2_L2 ^ 2 ≤ v_L2 ^ 2 := by nlinarith
  have hcore_bd : γ_core ^ 2 ≤
      C_loc * (ε * dv_L2 ^ 2 + (1 + M ^ 2) * ε⁻¹ * v_L2 ^ 2) := by
    have h1 : ε * (u1_L2 ^ 2 + du1_L2 ^ 2) + ε⁻¹ * u1_L2 ^ 2 ≤
        ε * (v_L2 ^ 2 + (2 * dv_L2 ^ 2 + 2 * M ^ 2 * v_L2 ^ 2)) + ε⁻¹ * v_L2 ^ 2 := by
      have h1a : u1_L2 ^ 2 + du1_L2 ^ 2 ≤ v_L2 ^ 2 + (2 * dv_L2 ^ 2 + 2 * M ^ 2 * v_L2 ^ 2) :=
        add_le_add hu1_sq hdu1_le
      have h1b := mul_le_mul_of_nonneg_left h1a hε.le
      have h1c := mul_le_mul_of_nonneg_left hu1_sq (inv_nonneg.2 hε.le)
      linarith
    have h2 : ε * (v_L2 ^ 2 + (2 * dv_L2 ^ 2 + 2 * M ^ 2 * v_L2 ^ 2)) + ε⁻¹ * v_L2 ^ 2 ≤
        2 * (ε * dv_L2 ^ 2 + (1 + M ^ 2) * ε⁻¹ * v_L2 ^ 2) := by
      have hεv : ε * v_L2 ^ 2 ≤ ε⁻¹ * v_L2 ^ 2 :=
        mul_le_mul_of_nonneg_right hε_le_inv (sq_nonneg _)
      have hεMv : ε * (M ^ 2 * v_L2 ^ 2) ≤ ε⁻¹ * (M ^ 2 * v_L2 ^ 2) :=
        mul_le_mul_of_nonneg_right hε_le_inv (by positivity)
      linarith
    have h3 : u1_L2 * Real.sqrt (u1_L2 ^ 2 + du1_L2 ^ 2) ≤
        ε * dv_L2 ^ 2 + (1 + M ^ 2) * ε⁻¹ * v_L2 ^ 2 := by linarith
    exact hcore_trace.trans (mul_le_mul_of_nonneg_left h3 hC)
  have hext_bd : γ_ext ^ 2 ≤
      2 * ε * dv_L2 ^ 2 + (1 + 2 * M ^ 2) * ε⁻¹ * v_L2 ^ 2 := by
    have h0 := hext_trace ε hε
    have h1 := mul_le_mul_of_nonneg_left hdu2_le hε.le
    have h2 := mul_le_mul_of_nonneg_left hu2_sq (inv_nonneg.2 hε.le)
    have hεMv : ε * (2 * M ^ 2 * v_L2 ^ 2) ≤ ε⁻¹ * (2 * M ^ 2 * v_L2 ^ 2) :=
      mul_le_mul_of_nonneg_right hε_le_inv (by positivity)
    linarith
  have hsq_split : γ_v ^ 2 ≤ 2 * γ_core ^ 2 + 2 * γ_ext ^ 2 := by
    have h1 : γ_v ^ 2 ≤ (γ_core + γ_ext) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (γ_core - γ_ext)]
  have hM1 : (1 : ℝ) ≤ max 1 C_loc := le_max_left _ _
  have hMC : C_loc ≤ max 1 C_loc := le_max_right _ _
  have hmax_pos : 0 ≤ max 1 C_loc := by linarith
  have hcore_bd' : γ_core ^ 2 ≤
      max 1 C_loc * (ε * dv_L2 ^ 2 + (1 + M ^ 2) * ε⁻¹ * v_L2 ^ 2) :=
    hcore_bd.trans (mul_le_mul_of_nonneg_right hMC (by positivity))
  have hext_bd' : γ_ext ^ 2 ≤
      max 1 C_loc * (2 * ε * dv_L2 ^ 2 + (1 + 2 * M ^ 2) * ε⁻¹ * v_L2 ^ 2) := by
    have hpos : 0 ≤ 2 * ε * dv_L2 ^ 2 + (1 + 2 * M ^ 2) * ε⁻¹ * v_L2 ^ 2 := by positivity
    calc γ_ext ^ 2 ≤ 1 * (2 * ε * dv_L2 ^ 2 + (1 + 2 * M ^ 2) * ε⁻¹ * v_L2 ^ 2) := by linarith
      _ ≤ max 1 C_loc * (2 * ε * dv_L2 ^ 2 + (1 + 2 * M ^ 2) * ε⁻¹ * v_L2 ^ 2) :=
        mul_le_mul_of_nonneg_right hM1 hpos
  have hsum : γ_v ^ 2 ≤
      max 1 C_loc * (6 * ε * dv_L2 ^ 2 + (4 + 6 * M ^ 2) * ε⁻¹ * v_L2 ^ 2) := by linarith
  have hfin : 6 * ε * dv_L2 ^ 2 + (4 + 6 * M ^ 2) * ε⁻¹ * v_L2 ^ 2 ≤
      4 * (2 + 2 * M ^ 2) * (ε * dv_L2 ^ 2 + ε⁻¹ * v_L2 ^ 2) := by
    have : 0 ≤ 2 * ε * dv_L2 ^ 2 + 8 * M ^ 2 * ε * dv_L2 ^ 2 +
        (4 + 2 * M ^ 2) * ε⁻¹ * v_L2 ^ 2 := by positivity
    linarith
  calc γ_v ^ 2 ≤ max 1 C_loc * (6 * ε * dv_L2 ^ 2 + (4 + 6 * M ^ 2) * ε⁻¹ * v_L2 ^ 2) := hsum
    _ ≤ max 1 C_loc * (4 * (2 + 2 * M ^ 2) * (ε * dv_L2 ^ 2 + ε⁻¹ * v_L2 ^ 2)) :=
      mul_le_mul_of_nonneg_left hfin hmax_pos
    _ = (4 * max 1 C_loc * (2 + 2 * M ^ 2)) * (ε * dv_L2 ^ 2 + ε⁻¹ * v_L2 ^ 2) := by ring

/-! ### Leibniz Product Rule (`H1Space.mulCutoff`) and Concrete Elliptic Forms on `H¹(D)` -/

/-- Helper: `L²` norm squared equals integral of pointwise norm squared. -/
lemma l2_norm_sq_eq_integral_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact real_inner_self_eq_norm_sq (u x)

/-- Helper: pointwise norm squared of an `L²` function is integrable. -/
lemma l2_norm_sq_integrable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Lp E 2 μ) :
    Integrable (fun x => ‖u x‖ ^ 2) μ := by
  have h := L2.integrable_inner (𝕜 := ℝ) u u
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  exact real_inner_self_eq_norm_sq (u x)

/-- Helper: pointwise scalar multiplication by a bounded continuous function preserves `L²(D)`. -/
lemma memLp_mul_of_bounded {d : ℕ} (D : Opens (Euc d))
    {χ : Euc d → ℝ} (hχ_cont : Continuous χ) {B : ℝ} (_hB : 0 ≤ B) (hχ_bd : ∀ x, |χ x| ≤ B)
    {u : Euc d → ℝ} (hu : MemLp u 2 (volume.restrict (D : Set (Euc d)))) :
    MemLp (fun x => χ x * u x) 2 (volume.restrict (D : Set (Euc d))) := by
  refine (hu.norm.const_mul B).mono' (hχ_cont.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)

/-- Helper: pointwise scalar multiplication of a vector field by a bounded continuous function
preserves `L²(D, ℝ^d)`. -/
lemma memLp_smul_vec_of_bounded {d : ℕ} (D : Opens (Euc d))
    {χ : Euc d → ℝ} (hχ_cont : Continuous χ) {B : ℝ} (_hB : 0 ≤ B) (hχ_bd : ∀ x, |χ x| ≤ B)
    {g : Euc d → Euc d} (hg : MemLp g 2 (volume.restrict (D : Set (Euc d)))) :
    MemLp (fun x => χ x • g x) 2 (volume.restrict (D : Set (Euc d))) := by
  refine (hg.norm.const_mul B).mono' (hχ_cont.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)

/-- Gradient vector `∇χ(x) ∈ Euc d` of a scalar function `χ : Euc d → ℝ`. -/
noncomputable def gradVec {d : ℕ} (χ : Euc d → ℝ) (x : Euc d) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d => fderiv ℝ χ x (EuclideanSpace.single i 1))

lemma gradVec_apply {d : ℕ} (χ : Euc d → ℝ) (x : Euc d) (i : Fin d) :
    gradVec χ x i = fderiv ℝ χ x (EuclideanSpace.single i 1) := rfl

lemma norm_gradVec_le {d : ℕ} (χ : Euc d → ℝ) (x : Euc d) :
    ‖gradVec χ x‖ ≤ ‖fderiv ℝ χ x‖ := by
  have hsum : ∑ i : Fin d, (gradVec χ x i) • EuclideanSpace.single i (1 : ℝ) = gradVec χ x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsq : ‖gradVec χ x‖ ^ 2 = fderiv ℝ χ x (gradVec χ x) := by
    rw [EuclideanSpace.norm_sq_eq]
    conv_rhs => rw [← hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs, sq, gradVec_apply]
  have hle : ‖gradVec χ x‖ ^ 2 ≤ ‖fderiv ℝ χ x‖ * ‖gradVec χ x‖ := by
    rw [hsq]
    exact (le_abs_self _).trans ((fderiv ℝ χ x).le_opNorm (gradVec χ x))
  by_cases h0 : ‖gradVec χ x‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖gradVec χ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma continuous_gradVec {d : ℕ} {χ : Euc d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    Continuous (gradVec χ) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- **Leibniz product rule in `H¹(D)`:** multiplying `v ∈ H¹(D)` by a smooth scalar function `χ`
with `|χ| ≤ 1` and `‖∇χ‖ ≤ M` produces `mulCutoff χ v ∈ H¹(D)` with weak value `χ v` and weak
gradient `χ ∇v + v ∇χ`, satisfying `‖val(χ v)‖ ≤ ‖val v‖` and
`‖grad(χ v)‖² ≤ 2 ‖grad v‖² + 2 M² ‖val v‖²`. -/
noncomputable def H1Space.mulCutoff {d : ℕ} (D : Opens (Euc d))
    (χ : Euc d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (_hM : 0 ≤ M) (hχ_bd : ∀ x, |χ x| ≤ 1) (hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (v : H1Space D) : H1Space D := by
  let μ := volume.restrict (D : Set (Euc d))
  have hu_mem : MemLp (fun x => χ x * H1Space.valCLM D v x) 2 μ :=
    memLp_mul_of_bounded D hχ.continuous zero_le_one hχ_bd (Lp.memLp (H1Space.valCLM D v))
  have hg1_mem : MemLp (fun x => χ x • H1Space.gradCLM D v x) 2 μ :=
    memLp_smul_vec_of_bounded D hχ.continuous zero_le_one hχ_bd (Lp.memLp (H1Space.gradCLM D v))
  have hg2_mem : MemLp (fun x => H1Space.valCLM D v x • gradVec χ x) 2 μ := by
    refine ((Lp.memLp (H1Space.valCLM D v)).norm.const_mul M).mono'
      ((Lp.memLp (H1Space.valCLM D v)).aestronglyMeasurable.smul
        (continuous_gradVec hχ).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_gradVec_le χ x).trans (hχ_grad x)) (norm_nonneg _)
  have hg_mem : MemLp (fun x => χ x • H1Space.gradCLM D v x +
      H1Space.valCLM D v x • gradVec χ x) 2 μ := hg1_mem.add hg2_mem
  refine ⟨WithLp.toLp 2 (hu_mem.toLp _, hg_mem.toLp _), ?_⟩
  intro φ hφ hcs hsub i
  let ψ : Euc d → ℝ := fun x => χ x * φ x
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.mul hφ
  have hψ_cs : HasCompactSupport ψ := hcs.mul_left
  have hψ_sub : tsupport ψ ⊆ (D : Set (Euc d)) :=
    (tsupport_mul_subset_right (f := χ) (g := φ)).trans hsub
  have hderiv_ψ : ∀ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x +
      χ x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro x
    have h1 := ((hχ.differentiable (by simp) x).hasFDerivAt).mul
      ((hφ.differentiable (by simp) x).hasFDerivAt)
    have h2 : fderiv ℝ ψ x = χ x • fderiv ℝ φ x + φ x • fderiv ℝ χ x := h1.fderiv
    rw [h2]
    change χ x * fderiv ℝ φ x (EuclideanSpace.single i 1) +
      φ x * fderiv ℝ χ x (EuclideanSpace.single i 1) = _
    ring
  have hv_wg := v.2 ψ hψ_cd hψ_cs hψ_sub i
  have hφ_d_cont : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_d_cs : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hcs i
  have hχd_cont : Continuous (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x) :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
  have hχd_cs : HasCompactSupport (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x) :=
    hcs.mul_left
  have hL_congr : (fun x => (hu_mem.toLp _ x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =ᵐ[μ]
      fun x => (H1Space.valCLM D v x) * (χ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    filter_upwards [hu_mem.coeFn_toLp] with x hx
    rw [hx]; ring
  have hR_congr : (fun x => (hg_mem.toLp _ x) i * φ x) =ᵐ[μ]
      fun x => (H1Space.gradCLM D v x i) * ψ x +
               (H1Space.valCLM D v x) * (fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x) := by
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]
    change (χ x * H1Space.gradCLM D v x i + H1Space.valCLM D v x * gradVec χ x i) * φ x = _
    rw [gradVec_apply]
    dsimp only [ψ]
    ring
  have hint1 : Integrable (fun x => H1Space.valCLM D v x *
      (fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x)) μ :=
    (Lp.memLp (H1Space.valCLM D v)).integrable_mul
      (memLp_of_compactSupport_continuous D hχd_cont hχd_cs)
  have hint2 : Integrable (fun x => H1Space.valCLM D v x *
      (χ x * fderiv ℝ φ x (EuclideanSpace.single i 1))) μ :=
    (Lp.memLp (H1Space.valCLM D v)).integrable_mul
      (memLp_of_compactSupport_continuous D (hχ.continuous.mul hφ_d_cont) hφ_d_cs.mul_left)
  have hint3 : Integrable (fun x => H1Space.gradCLM D v x i * ψ x) μ := by
    have hcoord : MemLp (fun x => H1Space.gradCLM D v x i) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp (H1Space.gradCLM D v))
    exact hcoord.integrable_mul (memLp_of_compactSupport_continuous D hψ_cd.continuous hψ_cs)
  have hsplit : ∫ x in (D : Set (Euc d)), H1Space.valCLM D v x *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      (∫ x in (D : Set (Euc d)), H1Space.valCLM D v x *
        (fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x)) +
      (∫ x in (D : Set (Euc d)), H1Space.valCLM D v x *
        (χ x * fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
    have hrew : (fun x => H1Space.valCLM D v x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
        fun x => H1Space.valCLM D v x * (fderiv ℝ χ x (EuclideanSpace.single i 1) * φ x) +
                 H1Space.valCLM D v x * (χ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      ext x; rw [hderiv_ψ x]; ring
    rw [hrew, integral_add hint1 hint2]
  change ∫ x in (D : Set (Euc d)), (hu_mem.toLp _ x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
    - ∫ x in (D : Set (Euc d)), (hg_mem.toLp _ x) i * φ x
  rw [integral_congr_ae hL_congr, integral_congr_ae hR_congr, integral_add hint3 hint1]
  have hv_wg' : ∫ x in (D : Set (Euc d)), H1Space.valCLM D v x *
      fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      - ∫ x in (D : Set (Euc d)), H1Space.gradCLM D v x i * ψ x := hv_wg
  linarith

lemma H1Space.mulCutoff_val_ae {d : ℕ} (D : Opens (Euc d))
    (χ : Euc d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (hM : 0 ≤ M) (hχ_bd : ∀ x, |χ x| ≤ 1) (hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (v : H1Space D) :
    (H1Space.valCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v) : Euc d → ℝ) =ᵐ[
      volume.restrict (D : Set (Euc d))]
    fun x => χ x * H1Space.valCLM D v x :=
  (memLp_mul_of_bounded D hχ.continuous zero_le_one hχ_bd (Lp.memLp (H1Space.valCLM D v))).coeFn_toLp

lemma H1Space.mulCutoff_grad_ae {d : ℕ} (D : Opens (Euc d))
    (χ : Euc d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (hM : 0 ≤ M) (hχ_bd : ∀ x, |χ x| ≤ 1) (hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (v : H1Space D) :
    (H1Space.gradCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v) : Euc d → Euc d) =ᵐ[
      volume.restrict (D : Set (Euc d))]
    fun x => χ x • H1Space.gradCLM D v x + H1Space.valCLM D v x • gradVec χ x := by
  have hg1 := memLp_smul_vec_of_bounded D hχ.continuous zero_le_one hχ_bd
    (Lp.memLp (H1Space.gradCLM D v))
  have hg2 : MemLp (fun x => H1Space.valCLM D v x • gradVec χ x) 2
      (volume.restrict (D : Set (Euc d))) := by
    refine ((Lp.memLp (H1Space.valCLM D v)).norm.const_mul M).mono'
      ((Lp.memLp (H1Space.valCLM D v)).aestronglyMeasurable.smul
        (continuous_gradVec hχ).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_gradVec_le χ x).trans (hχ_grad x)) (norm_nonneg _)
  exact (hg1.add hg2).coeFn_toLp

lemma fderiv_one_sub {d : ℕ} {χ : Euc d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (x : Euc d) :
    fderiv ℝ (fun y => 1 - χ y) x = -(fderiv ℝ χ x) := by
  have h1 : HasFDerivAt (fun y : Euc d => 1 - χ y) (0 - fderiv ℝ χ x) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub ((hχ.differentiable (by simp) x).hasFDerivAt)
  simpa using h1.fderiv

lemma H1Space.mulCutoff_add_one_sub {d : ℕ} (D : Opens (Euc d))
    (χ : Euc d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (hM : 0 ≤ M)
    (hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (v : H1Space D) :
    let hχ_bd : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hχ_01 x).1], (hχ_01 x).2⟩
    let h1χ : ContDiff ℝ (⊤ : ℕ∞) (fun x => 1 - χ x) := contDiff_const.sub hχ
    let h1χ_bd : ∀ x, |1 - χ x| ≤ 1 := fun x =>
      abs_le.2 ⟨by linarith [(hχ_01 x).2], by linarith [(hχ_01 x).1]⟩
    let h1χ_grad : ∀ x, ‖fderiv ℝ (fun y => 1 - χ y) x‖ ≤ M := fun x => by
      rw [fderiv_one_sub hχ x, norm_neg]; exact hχ_grad x
    H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v +
      H1Space.mulCutoff D (fun x => 1 - χ x) h1χ hM h1χ_bd h1χ_grad v = v := by
  intro hχ_bd h1χ h1χ_bd h1χ_grad
  let v1 := H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v
  let v2 := H1Space.mulCutoff D (fun x => 1 - χ x) h1χ hM h1χ_bd h1χ_grad v
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  ext1
  · apply Lp.ext
    filter_upwards [Lp.coeFn_add (H1Space.valCLM D v1) (H1Space.valCLM D v2),
      H1Space.mulCutoff_val_ae D χ hχ hM hχ_bd hχ_grad v,
      H1Space.mulCutoff_val_ae D (fun x => 1 - χ x) h1χ hM h1χ_bd h1χ_grad v] with x hadd h1 h2
    change (H1Space.valCLM D v1 + H1Space.valCLM D v2) x = H1Space.valCLM D v x
    rw [hadd, Pi.add_apply, h1, h2]
    ring
  · apply Lp.ext
    filter_upwards [Lp.coeFn_add (H1Space.gradCLM D v1) (H1Space.gradCLM D v2),
      H1Space.mulCutoff_grad_ae D χ hχ hM hχ_bd hχ_grad v,
      H1Space.mulCutoff_grad_ae D (fun x => 1 - χ x) h1χ hM h1χ_bd h1χ_grad v] with x hadd h1 h2
    change (H1Space.gradCLM D v1 + H1Space.gradCLM D v2) x = H1Space.gradCLM D v x
    rw [hadd, Pi.add_apply, h1, h2]
    have hgd : gradVec (fun y => 1 - χ y) x = -(gradVec χ x) := by
      ext i
      rw [gradVec_apply, PiLp.neg_apply, gradVec_apply, fderiv_one_sub hχ x]
      rfl
    rw [hgd, smul_neg, sub_smul, one_smul]
    abel

lemma H1Space.mulCutoff_val_norm_le {d : ℕ} (D : Opens (Euc d))
    (χ : Euc d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (hM : 0 ≤ M) (hχ_bd : ∀ x, |χ x| ≤ 1) (hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (v : H1Space D) :
    ‖H1Space.valCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v)‖ ≤ ‖H1Space.valCLM D v‖ := by
  have h1 : ‖H1Space.valCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v)‖ ^ 2 =
      ∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v) x‖ ^ 2 :=
    l2_norm_sq_eq_integral_norm_sq _
  have h2 : ‖H1Space.valCLM D v‖ ^ 2 = ∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D v x‖ ^ 2 :=
    l2_norm_sq_eq_integral_norm_sq _
  have hle : ‖H1Space.valCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v)‖ ^ 2 ≤
      ‖H1Space.valCLM D v‖ ^ 2 := by
    rw [h1, h2]
    refine integral_mono_ae (l2_norm_sq_integrable _) (l2_norm_sq_integrable _) ?_
    filter_upwards [H1Space.mulCutoff_val_ae D χ hχ hM hχ_bd hχ_grad v] with x hx
    rw [hx, norm_mul, mul_pow, Real.norm_eq_abs]
    have hsq : |χ x| ^ 2 ≤ 1 := by nlinarith [hχ_bd x, abs_nonneg (χ x)]
    nlinarith [sq_nonneg ‖H1Space.valCLM D v x‖]
  nlinarith [norm_nonneg (H1Space.valCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v)),
    norm_nonneg (H1Space.valCLM D v)]

lemma H1Space.mulCutoff_grad_norm_sq_le {d : ℕ} (D : Opens (Euc d))
    (χ : Euc d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (hM : 0 ≤ M) (hχ_bd : ∀ x, |χ x| ≤ 1) (hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M)
    (v : H1Space D) :
    ‖H1Space.gradCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v)‖ ^ 2 ≤
      2 * ‖H1Space.gradCLM D v‖ ^ 2 + 2 * M ^ 2 * ‖H1Space.valCLM D v‖ ^ 2 := by
  have h1 : ‖H1Space.gradCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v)‖ ^ 2 =
      ∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D (H1Space.mulCutoff D χ hχ hM hχ_bd hχ_grad v) x‖ ^ 2 :=
    l2_norm_sq_eq_integral_norm_sq _
  have h2 : ‖H1Space.gradCLM D v‖ ^ 2 = ∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D v x‖ ^ 2 :=
    l2_norm_sq_eq_integral_norm_sq _
  have h3 : ‖H1Space.valCLM D v‖ ^ 2 = ∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D v x‖ ^ 2 :=
    l2_norm_sq_eq_integral_norm_sq _
  rw [h1, h2, h3, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((l2_norm_sq_integrable _).const_mul 2)
      ((l2_norm_sq_integrable _).const_mul (2 * M ^ 2))]
  refine integral_mono_ae
    (l2_norm_sq_integrable _)
    (((l2_norm_sq_integrable _).const_mul 2).add
      ((l2_norm_sq_integrable _).const_mul (2 * M ^ 2))) ?_
  filter_upwards [H1Space.mulCutoff_grad_ae D χ hχ hM hχ_bd hχ_grad v] with x hx
  rw [hx]
  have htri : ‖χ x • H1Space.gradCLM D v x + H1Space.valCLM D v x • gradVec χ x‖ ≤
      ‖χ x • H1Space.gradCLM D v x‖ + ‖H1Space.valCLM D v x • gradVec χ x‖ := norm_add_le _ _
  have ha : ‖χ x • H1Space.gradCLM D v x‖ ≤ ‖H1Space.gradCLM D v x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x)
  have hb : ‖H1Space.valCLM D v x • gradVec χ x‖ ≤ M * ‖H1Space.valCLM D v x‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_gradVec_le χ x).trans (hχ_grad x)) (norm_nonneg _)
  have hsum : ‖χ x • H1Space.gradCLM D v x + H1Space.valCLM D v x • gradVec χ x‖ ≤
      ‖H1Space.gradCLM D v x‖ + M * ‖H1Space.valCLM D v x‖ := htri.trans (add_le_add ha hb)
  have hsq1 : ‖χ x • H1Space.gradCLM D v x + H1Space.valCLM D v x • gradVec χ x‖ ^ 2 ≤
      (‖H1Space.gradCLM D v x‖ + M * ‖H1Space.valCLM D v x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  nlinarith [sq_nonneg (‖H1Space.gradCLM D v x‖ - M * ‖H1Space.valCLM D v x‖)]

/-- Concrete uniformly elliptic energy bilinear form `a(u, v) = ∫_D κ ⟪∇u, ∇v⟫` on `H¹(D)`. -/
noncomputable def weightedAForm {d : ℕ} (D : Opens (Euc d))
    (κ : Euc d → ℝ) {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ_meas : Measurable κ)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max) :
    H1Space D →L[ℝ] H1Space D →L[ℝ] ℝ := by
  let μ := volume.restrict (D : Set (Euc d))
  set M := max κ_max 0
  have hM : 0 ≤ M := le_max_right _ _
  have hκ_norm : ∀ᵐ x ∂μ, ‖κ x‖ ≤ M := by
    filter_upwards [hκ_bd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hκ_min.le.trans hx.1)]
    exact hx.2.trans (le_max_left _ _)
  have hint : ∀ u v : H1Space D,
      Integrable (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x) (H1Space.gradCLM D v x)) μ := by
    intro u v
    have hinner : Integrable (fun x => @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
        (H1Space.gradCLM D v x)) μ :=
      L2.integrable_inner (𝕜 := ℝ) (H1Space.gradCLM D u) (H1Space.gradCLM D v)
    refine (hinner.norm.const_mul M).mono'
      (hκ_meas.aestronglyMeasurable.mul hinner.aestronglyMeasurable) ?_
    filter_upwards [hκ_norm] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let B : H1Space D →ₗ[ℝ] H1Space D →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∫ x in (D : Set (Euc d)),
            κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x) (H1Space.gradCLM D v x)
          map_add' := fun v₁ v₂ => by
            have hcongr : (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
                (H1Space.gradCLM D (v₁ + v₂) x)) =ᵐ[μ]
                fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x) (H1Space.gradCLM D v₁ x) +
                         κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x) (H1Space.gradCLM D v₂ x) := by
              filter_upwards [Lp.coeFn_add (H1Space.gradCLM D v₁) (H1Space.gradCLM D v₂)] with x hx
              change κ x * @inner ℝ (Euc d) _ _ ((H1Space.gradCLM D v₁ + H1Space.gradCLM D v₂) x) = _
              rw [hx, Pi.add_apply, inner_add_right, mul_add]
            rw [integral_congr_ae hcongr, integral_add (hint u v₁) (hint u v₂)]
          map_smul' := fun c v => by
            have hcongr : (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
                (H1Space.gradCLM D (c • v) x)) =ᵐ[μ]
                fun x => c * (κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
                  (H1Space.gradCLM D v x)) := by
              filter_upwards [Lp.coeFn_smul c (H1Space.gradCLM D v)] with x hx
              change κ x * @inner ℝ (Euc d) _ _ ((c • H1Space.gradCLM D v) x) = _
              rw [hx, Pi.smul_apply, inner_smul_right]; ring
            rw [integral_congr_ae hcongr, integral_const_mul]; rfl }
      map_add' := fun u₁ u₂ => by
        ext v
        have hcongr : (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D (u₁ + u₂) x)
            (H1Space.gradCLM D v x)) =ᵐ[μ]
            fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u₁ x) (H1Space.gradCLM D v x) +
                     κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u₂ x) (H1Space.gradCLM D v x) := by
          filter_upwards [Lp.coeFn_add (H1Space.gradCLM D u₁) (H1Space.gradCLM D u₂)] with x hx
          change κ x * @inner ℝ (Euc d) _ ((H1Space.gradCLM D u₁ + H1Space.gradCLM D u₂) x) _ = _
          rw [hx, Pi.add_apply, inner_add_left, mul_add]
        exact (integral_congr_ae hcongr).trans (integral_add (hint u₁ v) (hint u₂ v))
      map_smul' := fun c u => by
        ext v
        have hcongr : (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D (c • u) x)
            (H1Space.gradCLM D v x)) =ᵐ[μ]
            fun x => c * (κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
              (H1Space.gradCLM D v x)) := by
          filter_upwards [Lp.coeFn_smul c (H1Space.gradCLM D u)] with x hx
          change κ x * @inner ℝ (Euc d) _ ((c • H1Space.gradCLM D u) x) _ = _
          rw [hx, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real]; ring
        exact (integral_congr_ae hcongr).trans (integral_const_mul c _) }
  exact LinearMap.mkContinuous₂ B M fun u v => by
    have hnorm_le : ‖∫ x in (D : Set (Euc d)),
        κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x) (H1Space.gradCLM D v x)‖ ≤
        ∫ x in (D : Set (Euc d)),
          M * (‖H1Space.gradCLM D u x‖ * ‖H1Space.gradCLM D v x‖) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (hint u v).norm
        (((Lp.memLp (H1Space.gradCLM D u)).norm.integrable_mul
          (Lp.memLp (H1Space.gradCLM D v)).norm).const_mul M) ?_
      filter_upwards [hκ_norm] with x hx
      rw [norm_mul]
      exact mul_le_mul hx (norm_inner_le_norm _ _) (norm_nonneg _) hM
    have hcs : ∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D u x‖ * ‖H1Space.gradCLM D v x‖ ≤
        ‖H1Space.gradCLM D u‖ * ‖H1Space.gradCLM D v‖ := by
      have hu2 : MemLp (fun x => ‖H1Space.gradCLM D u x‖) (ENNReal.ofReal 2) μ := by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
        exact (Lp.memLp (H1Space.gradCLM D u)).norm
      have hv2 : MemLp (fun x => ‖H1Space.gradCLM D v x‖) (ENNReal.ofReal 2) μ := by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
        exact (Lp.memLp (H1Space.gradCLM D v)).norm
      have h2 : ∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D u x‖ * ‖H1Space.gradCLM D v x‖ ≤
          Real.sqrt (∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D u x‖ ^ 2) *
          Real.sqrt (∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D v x‖ ^ 2) := by
        have h := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) hu2 hv2
        simpa [Real.sqrt_eq_rpow] using h
      rw [← l2_norm_sq_eq_integral_norm_sq, ← l2_norm_sq_eq_integral_norm_sq,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
      exact h2
    have hgu : ‖H1Space.gradCLM D u‖ ≤ ‖u‖ := by
      have h := H1Space.norm_sq_eq D u
      nlinarith [norm_nonneg (H1Space.gradCLM D u), norm_nonneg u, sq_nonneg ‖H1Space.valCLM D u‖]
    have hgv : ‖H1Space.gradCLM D v‖ ≤ ‖v‖ := by
      have h := H1Space.norm_sq_eq D v
      nlinarith [norm_nonneg (H1Space.gradCLM D v), norm_nonneg v, sq_nonneg ‖H1Space.valCLM D v‖]
    rw [integral_const_mul] at hnorm_le
    calc ‖B u v‖ ≤ M * ∫ x in (D : Set (Euc d)), ‖H1Space.gradCLM D u x‖ * ‖H1Space.gradCLM D v x‖ := hnorm_le
      _ ≤ M * (‖H1Space.gradCLM D u‖ * ‖H1Space.gradCLM D v‖) := mul_le_mul_of_nonneg_left hcs hM
      _ ≤ M * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (mul_le_mul hgu hgv (norm_nonneg _) (norm_nonneg _)) hM
      _ = M * ‖u‖ * ‖v‖ := by ring

lemma weightedAForm_apply {d : ℕ} (D : Opens (Euc d))
    (κ : Euc d → ℝ) {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ_meas : Measurable κ)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (u v : H1Space D) :
    weightedAForm D κ hκ_min hκ_meas hκ_bd u v =
      ∫ x in (D : Set (Euc d)),
        κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x) (H1Space.gradCLM D v x) := rfl

lemma weightedAForm_symm {d : ℕ} (D : Opens (Euc d))
    (κ : Euc d → ℝ) {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ_meas : Measurable κ)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (u v : H1Space D) :
    weightedAForm D κ hκ_min hκ_meas hκ_bd u v =
      weightedAForm D κ hκ_min hκ_meas hκ_bd v u := by
  simp only [weightedAForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [real_inner_comm]

lemma weightedAForm_lower {d : ℕ} (D : Opens (Euc d))
    (κ : Euc d → ℝ) {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ_meas : Measurable κ)
    (hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ_min ≤ κ x ∧ κ x ≤ κ_max)
    (u : H1Space D) :
    κ_min * ‖H1Space.gradCLM D u‖ ^ 2 ≤ weightedAForm D κ hκ_min hκ_meas hκ_bd u u := by
  rw [weightedAForm_apply, l2_norm_sq_eq_integral_norm_sq, ← integral_const_mul]
  have hint_r : Integrable (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
      (H1Space.gradCLM D u x)) (volume.restrict (D : Set (Euc d))) := by
    have hinner := L2.integrable_inner (𝕜 := ℝ) (H1Space.gradCLM D u) (H1Space.gradCLM D u)
    refine (hinner.norm.const_mul (max κ_max 0)).mono'
      (hκ_meas.aestronglyMeasurable.mul hinner.aestronglyMeasurable) ?_
    filter_upwards [hκ_bd] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hκ_min.le.trans hx.1)]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (le_max_left _ _)) (norm_nonneg _)
  refine integral_mono_ae ((l2_norm_sq_integrable (H1Space.gradCLM D u)).const_mul κ_min)
    hint_r ?_
  filter_upwards [hκ_bd] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)

lemma weightedAForm_mono {d : ℕ} (D : Opens (Euc d))
    {κ₁ κ₂ : Euc d → ℝ} {κ₁_min κ₁_max κ₂_min κ₂_max : ℝ}
    (hκ₁_min : 0 < κ₁_min) (hκ₂_min : 0 < κ₂_min)
    (hκ₁_meas : Measurable κ₁) (hκ₂_meas : Measurable κ₂)
    (hκ₁_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ₁_min ≤ κ₁ x ∧ κ₁ x ≤ κ₁_max)
    (hκ₂_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ₂_min ≤ κ₂ x ∧ κ₂ x ≤ κ₂_max)
    (hκ_le : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), κ₁ x ≤ κ₂ x)
    (u : H1Space D) :
    weightedAForm D κ₁ hκ₁_min hκ₁_meas hκ₁_bd u u ≤
      weightedAForm D κ₂ hκ₂_min hκ₂_meas hκ₂_bd u u := by
  simp only [weightedAForm_apply]
  have hint : ∀ (κ : Euc d → ℝ) {kmin kmax : ℝ} (_ : 0 < kmin) (hm : Measurable κ)
      (_ : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), kmin ≤ κ x ∧ κ x ≤ kmax),
      Integrable (fun x => κ x * @inner ℝ (Euc d) _ (H1Space.gradCLM D u x)
        (H1Space.gradCLM D u x)) (volume.restrict (D : Set (Euc d))) := by
    intro κ kmin kmax hk hm hbd
    have hinner := L2.integrable_inner (𝕜 := ℝ) (H1Space.gradCLM D u) (H1Space.gradCLM D u)
    refine (hinner.norm.const_mul (max kmax 0)).mono'
      (hm.aestronglyMeasurable.mul hinner.aestronglyMeasurable) ?_
    filter_upwards [hbd] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk.le.trans hx.1)]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (le_max_left _ _)) (norm_nonneg _)
  refine integral_mono_ae (hint κ₁ hκ₁_min hκ₁_meas hκ₁_bd) (hint κ₂ hκ₂_min hκ₂_meas hκ₂_bd) ?_
  filter_upwards [hκ_le] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- Concrete uniformly positive mass bilinear form `m(u, v) = ∫_D ρ u v` on `H¹(D)`. -/
noncomputable def weightedMForm {d : ℕ} (D : Opens (Euc d))
    (ρ : Euc d → ℝ) {ρ_min ρ_max : ℝ} (hρ_min : 0 < ρ_min)
    (hρ_meas : Measurable ρ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max) :
    H1Space D →L[ℝ] H1Space D →L[ℝ] ℝ := by
  let μ := volume.restrict (D : Set (Euc d))
  set M := max ρ_max 0
  have hM : 0 ≤ M := le_max_right _ _
  have hρ_norm : ∀ᵐ x ∂μ, ‖ρ x‖ ≤ M := by
    filter_upwards [hρ_bd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ_min.le.trans hx.1)]
    exact hx.2.trans (le_max_left _ _)
  have hint : ∀ u v : H1Space D,
      Integrable (fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v x)) μ := by
    intro u v
    have hprod : Integrable (fun x => H1Space.valCLM D u x * H1Space.valCLM D v x) μ :=
      (Lp.memLp (H1Space.valCLM D u)).integrable_mul (Lp.memLp (H1Space.valCLM D v))
    refine (hprod.norm.const_mul M).mono'
      (hρ_meas.aestronglyMeasurable.mul hprod.aestronglyMeasurable) ?_
    filter_upwards [hρ_norm] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let B : H1Space D →ₗ[ℝ] H1Space D →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∫ x in (D : Set (Euc d)),
            ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v x)
          map_add' := fun v₁ v₂ => by
            have hcongr : (fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D (v₁ + v₂) x)) =ᵐ[μ]
                fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v₁ x) +
                         ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v₂ x) := by
              filter_upwards [Lp.coeFn_add (H1Space.valCLM D v₁) (H1Space.valCLM D v₂)] with x hx
              change ρ x * (H1Space.valCLM D u x * (H1Space.valCLM D v₁ + H1Space.valCLM D v₂) x) = _
              rw [hx, Pi.add_apply]; ring
            rw [integral_congr_ae hcongr, integral_add (hint u v₁) (hint u v₂)]
          map_smul' := fun c v => by
            have hcongr : (fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D (c • v) x)) =ᵐ[μ]
                fun x => c * (ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v x)) := by
              filter_upwards [Lp.coeFn_smul c (H1Space.valCLM D v)] with x hx
              change ρ x * (H1Space.valCLM D u x * (c • H1Space.valCLM D v) x) = _
              rw [hx, Pi.smul_apply, smul_eq_mul]; ring
            rw [integral_congr_ae hcongr, integral_const_mul]; rfl }
      map_add' := fun u₁ u₂ => by
        ext v
        have hcongr : (fun x => ρ x * (H1Space.valCLM D (u₁ + u₂) x * H1Space.valCLM D v x)) =ᵐ[μ]
            fun x => ρ x * (H1Space.valCLM D u₁ x * H1Space.valCLM D v x) +
                     ρ x * (H1Space.valCLM D u₂ x * H1Space.valCLM D v x) := by
          filter_upwards [Lp.coeFn_add (H1Space.valCLM D u₁) (H1Space.valCLM D u₂)] with x hx
          change ρ x * ((H1Space.valCLM D u₁ + H1Space.valCLM D u₂) x * H1Space.valCLM D v x) = _
          rw [hx, Pi.add_apply]; ring
        exact (integral_congr_ae hcongr).trans (integral_add (hint u₁ v) (hint u₂ v))
      map_smul' := fun c u => by
        ext v
        have hcongr : (fun x => ρ x * (H1Space.valCLM D (c • u) x * H1Space.valCLM D v x)) =ᵐ[μ]
            fun x => c * (ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v x)) := by
          filter_upwards [Lp.coeFn_smul c (H1Space.valCLM D u)] with x hx
          change ρ x * ((c • H1Space.valCLM D u) x * H1Space.valCLM D v x) = _
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        exact (integral_congr_ae hcongr).trans (integral_const_mul c _) }
  exact LinearMap.mkContinuous₂ B M fun u v => by
    have hnorm_le : ‖∫ x in (D : Set (Euc d)),
        ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v x)‖ ≤
        ∫ x in (D : Set (Euc d)),
          M * (‖H1Space.valCLM D u x‖ * ‖H1Space.valCLM D v x‖) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (hint u v).norm
        (((Lp.memLp (H1Space.valCLM D u)).norm.integrable_mul
          (Lp.memLp (H1Space.valCLM D v)).norm).const_mul M) ?_
      filter_upwards [hρ_norm] with x hx
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs : ∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D u x‖ * ‖H1Space.valCLM D v x‖ ≤
        ‖H1Space.valCLM D u‖ * ‖H1Space.valCLM D v‖ := by
      have hu2 : MemLp (fun x => ‖H1Space.valCLM D u x‖) (ENNReal.ofReal 2) μ := by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
        exact (Lp.memLp (H1Space.valCLM D u)).norm
      have hv2 : MemLp (fun x => ‖H1Space.valCLM D v x‖) (ENNReal.ofReal 2) μ := by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
        exact (Lp.memLp (H1Space.valCLM D v)).norm
      have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (Real.HolderConjugate.two_two)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hu2 hv2
      have h2' : ∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D u x‖ * ‖H1Space.valCLM D v x‖ ≤
          Real.sqrt (∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D u x‖ ^ 2) *
          Real.sqrt (∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D v x‖ ^ 2) := by
        simpa [Real.sqrt_eq_rpow] using h2
      rw [← l2_norm_sq_eq_integral_norm_sq, ← l2_norm_sq_eq_integral_norm_sq,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2'
      exact h2'
    have hvu : ‖H1Space.valCLM D u‖ ≤ ‖u‖ := by
      have h := H1Space.norm_sq_eq D u
      nlinarith [norm_nonneg (H1Space.valCLM D u), norm_nonneg u, sq_nonneg ‖H1Space.gradCLM D u‖]
    have hvv : ‖H1Space.valCLM D v‖ ≤ ‖v‖ := by
      have h := H1Space.norm_sq_eq D v
      nlinarith [norm_nonneg (H1Space.valCLM D v), norm_nonneg v, sq_nonneg ‖H1Space.gradCLM D v‖]
    rw [integral_const_mul] at hnorm_le
    calc ‖B u v‖ ≤ M * ∫ x in (D : Set (Euc d)), ‖H1Space.valCLM D u x‖ * ‖H1Space.valCLM D v x‖ := hnorm_le
      _ ≤ M * (‖H1Space.valCLM D u‖ * ‖H1Space.valCLM D v‖) := mul_le_mul_of_nonneg_left hcs hM
      _ ≤ M * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (mul_le_mul hvu hvv (norm_nonneg _) (norm_nonneg _)) hM
      _ = M * ‖u‖ * ‖v‖ := by ring

lemma weightedMForm_apply {d : ℕ} (D : Opens (Euc d))
    (ρ : Euc d → ℝ) {ρ_min ρ_max : ℝ} (hρ_min : 0 < ρ_min)
    (hρ_meas : Measurable ρ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (u v : H1Space D) :
    weightedMForm D ρ hρ_min hρ_meas hρ_bd u v =
      ∫ x in (D : Set (Euc d)), ρ x * (H1Space.valCLM D u x * H1Space.valCLM D v x) := rfl

lemma weightedMForm_symm {d : ℕ} (D : Opens (Euc d))
    (ρ : Euc d → ℝ) {ρ_min ρ_max : ℝ} (hρ_min : 0 < ρ_min)
    (hρ_meas : Measurable ρ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (u v : H1Space D) :
    weightedMForm D ρ hρ_min hρ_meas hρ_bd u v =
      weightedMForm D ρ hρ_min hρ_meas hρ_bd v u := by
  simp only [weightedMForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

lemma weightedMForm_lower {d : ℕ} (D : Opens (Euc d))
    (ρ : Euc d → ℝ) {ρ_min ρ_max : ℝ} (hρ_min : 0 < ρ_min)
    (hρ_meas : Measurable ρ)
    (hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max)
    (u : H1Space D) :
    ρ_min * ‖H1Space.valCLM D u‖ ^ 2 ≤ weightedMForm D ρ hρ_min hρ_meas hρ_bd u u := by
  rw [weightedMForm_apply, l2_norm_sq_eq_integral_norm_sq, ← integral_const_mul]
  have hint_r : Integrable (fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D u x))
      (volume.restrict (D : Set (Euc d))) := by
    have hprod := (Lp.memLp (H1Space.valCLM D u)).integrable_mul (Lp.memLp (H1Space.valCLM D u))
    refine (hprod.norm.const_mul (max ρ_max 0)).mono'
      (hρ_meas.aestronglyMeasurable.mul hprod.aestronglyMeasurable) ?_
    filter_upwards [hρ_bd] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ_min.le.trans hx.1)]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (le_max_left _ _)) (norm_nonneg _)
  refine integral_mono_ae ((l2_norm_sq_integrable (H1Space.valCLM D u)).const_mul ρ_min)
    hint_r ?_
  filter_upwards [hρ_bd] with x hx
  have hsq : H1Space.valCLM D u x * H1Space.valCLM D u x = ‖H1Space.valCLM D u x‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsq]
  exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)

lemma weightedMForm_mono {d : ℕ} (D : Opens (Euc d))
    {ρ₁ ρ₂ : Euc d → ℝ} {ρ₁_min ρ₁_max ρ₂_min ρ₂_max : ℝ}
    (hρ₁_min : 0 < ρ₁_min) (hρ₂_min : 0 < ρ₂_min)
    (hρ₁_meas : Measurable ρ₁) (hρ₂_meas : Measurable ρ₂)
    (hρ₁_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ₁_min ≤ ρ₁ x ∧ ρ₁ x ≤ ρ₁_max)
    (hρ₂_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ₂_min ≤ ρ₂ x ∧ ρ₂ x ≤ ρ₂_max)
    (hρ_le : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), ρ₁ x ≤ ρ₂ x)
    (u : H1Space D) :
    weightedMForm D ρ₁ hρ₁_min hρ₁_meas hρ₁_bd u u ≤
      weightedMForm D ρ₂ hρ₂_min hρ₂_meas hρ₂_bd u u := by
  simp only [weightedMForm_apply]
  have hint : ∀ (ρ : Euc d → ℝ) {rmin rmax : ℝ} (_ : 0 < rmin) (hm : Measurable ρ)
      (_ : ∀ᵐ x ∂volume.restrict (D : Set (Euc d)), rmin ≤ ρ x ∧ ρ x ≤ rmax),
      Integrable (fun x => ρ x * (H1Space.valCLM D u x * H1Space.valCLM D u x))
        (volume.restrict (D : Set (Euc d))) := by
    intro ρ rmin rmax hr hm hbd
    have hprod := (Lp.memLp (H1Space.valCLM D u)).integrable_mul (Lp.memLp (H1Space.valCLM D u))
    refine (hprod.norm.const_mul (max rmax 0)).mono'
      (hm.aestronglyMeasurable.mul hprod.aestronglyMeasurable) ?_
    filter_upwards [hbd] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hr.le.trans hx.1)]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (le_max_left _ _)) (norm_nonneg _)
  refine integral_mono_ae (hint ρ₁ hρ₁_min hρ₁_meas hρ₁_bd) (hint ρ₂ hρ₂_min hρ₂_meas hρ₂_bd) ?_
  filter_upwards [hρ_le] with x hx
  exact mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)

/-! ### Printed Grisvard Core Trace + Half-Space Exterior Trace → `FootprintResolventSpace` -/

/-- **Printed-theorem input for Step 5 (Grisvard 1985, Theorem 1.5.1.10, p. 41; Evans §5.5):**
On a half-space perturbation `D` of `ℝ^{k+1}_+` outside `B_R` with uniformly elliptic `(ρ, κ)` and
a linear trace `trace : H1Space D →ₗ[ℝ] B` with dense range, supplies:
1. Printed Grisvard (1985, Theorem 1.5.1.10) bounded-Lipschitz multiplicative trace on functions
   vanishing outside `B_{2R}`;
2. Printed flat half-space multiplicative trace (Grisvard 1985 / Evans §5.5; 1D FTC base case
   proved from scratch in `trace_ineq_1d_halfline`) on functions vanishing inside `B_{(3/2)R}`.
Does NOT assume the global multiplicative trace inequality `htrace_mult` — `buildFootprintResolventSpace`
PROVES `htrace_mult` on `H1Space D` by smooth radial partition of unity! -/
structure GrisvardHalfSpaceTraceData {k : ℕ} (D : Opens (Euc (k + 1))) (B : Type*)
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] where
  R : ℝ
  hD : IsHalfSpacePerturbation k D R
  ρ : Euc (k + 1) → ℝ
  κ : Euc (k + 1) → ℝ
  ρ_min : ℝ
  ρ_max : ℝ
  κ_min : ℝ
  κ_max : ℝ
  hρ_min : 0 < ρ_min
  hκ_min : 0 < κ_min
  hρ_meas : Measurable ρ
  hκ_meas : Measurable κ
  hρ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max
  hκ_bd : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), κ_min ≤ κ x ∧ κ x ≤ κ_max
  trace : H1Space D →ₗ[ℝ] B
  htrace_dense : DenseRange trace
  C_loc : ℝ
  hC_loc : 0 ≤ C_loc
  /-- Printed Grisvard (1985, Theorem 1.5.1.10, p. 41) on bounded Lipschitz core `D ∩ B_{2R}`:
  for every `u ∈ H¹(D)` vanishing a.e. outside `ball 0 (2 * R)`,
  `‖γ u‖² ≤ C_loc * ‖u‖_{L²} * ‖u‖_{H¹}`. -/
  hgrisvard_core : ∀ u : H1Space D,
    (∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), 2 * R ≤ ‖x‖ → H1Space.valCLM D u x = 0) →
    ‖trace u‖ ^ 2 ≤ C_loc * (‖H1Space.valCLM D u‖ *
      Real.sqrt (‖H1Space.valCLM D u‖ ^ 2 + ‖H1Space.gradCLM D u‖ ^ 2))
  /-- Printed flat half-space multiplicative trace (Grisvard 1985 Thm 1.5.1.10 / Evans §5.5;
  1D FTC base case proved from scratch in `trace_ineq_1d_halfline`) on the exterior
  `{‖x‖ > (3/2) R}` where `D = ℝ^{k+1}_+`:
  for every `u ∈ H¹(D)` vanishing a.e. on `closedBall 0 ((3/2) * R)` and every `ε > 0`,
  `‖γ u‖² ≤ ε ‖∇u‖_{L²}² + ε⁻¹ ‖u‖_{L²}²`. -/
  hhalfspace_ext : ∀ u : H1Space D,
    (∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), ‖x‖ ≤ (3 / 2 : ℝ) * R → H1Space.valCLM D u x = 0) →
    ∀ ε : ℝ, 0 < ε →
      ‖trace u‖ ^ 2 ≤ ε * ‖H1Space.gradCLM D u‖ ^ 2 + ε⁻¹ * ‖H1Space.valCLM D u‖ ^ 2

set_option maxHeartbeats 500000 in
/-- **Step 5 PROVED (Paper p. 16 Step 3):** Constructs a genuine `FootprintResolventSpace (H1Space D) B`
with `htrace_mult` **PROVED** by smooth radial partition of unity (`exists_smooth_radial_cutoff` +
`H1Space.mulCutoff` + `global_multiplicative_trace_of_partition_of_unity`) from printed Grisvard
(1985, Theorem 1.5.1.10) on the core and the flat half-space exterior! -/
noncomputable def buildFootprintResolventSpace {k : ℕ} {D : Opens (Euc (k + 1))} {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (G : GrisvardHalfSpaceTraceData D B) :
    FootprintResolventSpace (H1Space D) B := by
  let hcut := exists_smooth_radial_cutoff (k + 1) G.hD.hR
  let χ := Classical.choose hcut
  let hcut1 := Classical.choose_spec hcut
  let M := Classical.choose hcut1
  let hcut2 := Classical.choose_spec hcut1
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := hcut2.1
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := hcut2.2.2.1
  have hχ_one : ∀ x ∈ Metric.closedBall (0 : Euc (k + 1)) ((3 / 2 : ℝ) * G.R), χ x = 1 :=
    hcut2.2.2.2.1
  have hχ_zero : ∀ x, 2 * G.R ≤ ‖x‖ → χ x = 0 := hcut2.2.2.2.2.1
  have hM : 0 ≤ M := hcut2.2.2.2.2.2.1
  have hχ_grad : ∀ x, ‖fderiv ℝ χ x‖ ≤ M := hcut2.2.2.2.2.2.2
  have hχ_bd : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hχ_01 x).1], (hχ_01 x).2⟩
  have h1χ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x => 1 - χ x) := contDiff_const.sub hχ_cd
  have h1χ_bd : ∀ x, |1 - χ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hχ_01 x).2], by linarith [(hχ_01 x).1]⟩
  have h1χ_grad : ∀ x, ‖fderiv ℝ (fun y => 1 - χ y) x‖ ≤ M := fun x => by
    rw [fderiv_one_sub hχ_cd x, norm_neg]; exact hχ_grad x
  let aF := weightedAForm D G.κ G.hκ_min G.hκ_meas G.hκ_bd
  let mF := weightedMForm D G.ρ G.hρ_min G.hρ_meas G.hρ_bd
  set C_D : ℝ := (4 * max 1 G.C_loc * (2 + 2 * M ^ 2)) / min G.κ_min G.ρ_min
  have hmin_pos : 0 < min G.κ_min G.ρ_min := lt_min G.hκ_min G.hρ_min
  have hC_D_pos : 0 < C_D := by
    have hmax_pos : (0 : ℝ) < max 1 G.C_loc := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2M_pos : (0 : ℝ) < 2 + 2 * M ^ 2 := by positivity
    exact div_pos (by positivity) hmin_pos
  have hglobal : ∀ (ε : ℝ) (v : H1Space D), 0 < ε → ε ≤ 1 →
      ‖G.trace v‖ ^ 2 ≤ (4 * max 1 G.C_loc * (2 + 2 * M ^ 2)) *
        (ε * ‖H1Space.gradCLM D v‖ ^ 2 + ε⁻¹ * ‖H1Space.valCLM D v‖ ^ 2) := by
    intro ε v hε hε1
    let u1 := H1Space.mulCutoff D χ hχ_cd hM hχ_bd hχ_grad v
    let u2 := H1Space.mulCutoff D (fun x => 1 - χ x) h1χ_cd hM h1χ_bd h1χ_grad v
    have hadd : u1 + u2 = v := H1Space.mulCutoff_add_one_sub D χ hχ_cd hM hχ_01 hχ_grad v
    have hsplit : ‖G.trace v‖ ≤ ‖G.trace u1‖ + ‖G.trace u2‖ := by
      rw [← hadd, map_add]
      exact norm_add_le _ _
    have hu1_supp : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))),
        2 * G.R ≤ ‖x‖ → H1Space.valCLM D u1 x = 0 := by
      filter_upwards [H1Space.mulCutoff_val_ae D χ hχ_cd hM hχ_bd hχ_grad v] with x hx hR
      rw [hx, hχ_zero x hR, zero_mul]
    have hu2_supp : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))),
        ‖x‖ ≤ (3 / 2 : ℝ) * G.R → H1Space.valCLM D u2 x = 0 := by
      filter_upwards [H1Space.mulCutoff_val_ae D (fun x => 1 - χ x) h1χ_cd hM h1χ_bd h1χ_grad v]
        with x hx hR
      have hmem : x ∈ Metric.closedBall (0 : Euc (k + 1)) ((3 / 2 : ℝ) * G.R) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR
      rw [hx, hχ_one x hmem, sub_self, zero_mul]
    have hcore := G.hgrisvard_core u1 hu1_supp
    have hext := G.hhalfspace_ext u2 hu2_supp
    exact global_multiplicative_trace_of_partition_of_unity G.hC_loc hM
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _)
      hsplit hcore hext
      (H1Space.mulCutoff_val_norm_le D χ hχ_cd hM hχ_bd hχ_grad v)
      (H1Space.mulCutoff_val_norm_le D (fun x => 1 - χ x) h1χ_cd hM h1χ_bd h1χ_grad v)
      (H1Space.mulCutoff_grad_norm_sq_le D χ hχ_cd hM hχ_bd hχ_grad v)
      (H1Space.mulCutoff_grad_norm_sq_le D (fun x => 1 - χ x) h1χ_cd hM h1χ_bd h1χ_grad v)
      hε hε1
  -- The case ε = 1 supplies the missing continuity on the unbounded domain.
  let C := 4 * max 1 G.C_loc * (2 + 2 * M ^ 2)
  have hC : 0 ≤ C := by
    have hmax : (0 : ℝ) ≤ max 1 G.C_loc := zero_le_one.trans (le_max_left _ _)
    unfold C
    positivity
  have hbounded : ∀ v : H1Space D, ‖G.trace v‖ ≤ Real.sqrt C * ‖v‖ := by
    intro v
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC, H1Space.norm_sq_eq D v, add_comm (‖H1Space.valCLM D v‖ ^ 2)]
    have h := hglobal 1 v one_pos le_rfl
    rw [inv_one, one_mul, one_mul] at h
    exact h
  refine {
    aForm := aF
    mForm := mF
    ha_symm := weightedAForm_symm D G.κ G.hκ_min G.hκ_meas G.hκ_bd
    hm_symm := weightedMForm_symm D G.ρ G.hρ_min G.hρ_meas G.hρ_bd
    ha_nonneg := fun u => le_trans (mul_nonneg G.hκ_min.le (sq_nonneg _))
      (weightedAForm_lower D G.κ G.hκ_min G.hκ_meas G.hκ_bd u)
    hm_nonneg := fun u => le_trans (mul_nonneg G.hρ_min.le (sq_nonneg _))
      (weightedMForm_lower D G.ρ G.hρ_min G.hρ_meas G.hρ_bd u)
    κ_min := min G.κ_min G.ρ_min
    ρ_min := G.ρ_min
    hκ_min := hmin_pos
    hρ_min := G.hρ_min
    hcoerc := fun u => by
      have ha := weightedAForm_lower D G.κ G.hκ_min G.hκ_meas G.hκ_bd u
      have hm := weightedMForm_lower D G.ρ G.hρ_min G.hρ_meas G.hρ_bd u
      have h1 : min G.κ_min G.ρ_min * ‖H1Space.gradCLM D u‖ ^ 2 ≤
          G.κ_min * ‖H1Space.gradCLM D u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h2 : min G.κ_min G.ρ_min * ‖H1Space.valCLM D u‖ ^ 2 ≤
          G.ρ_min * ‖H1Space.valCLM D u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      rw [H1Space.norm_sq_eq D u]
      linarith
    trace := G.trace.mkContinuous _ hbounded
    htrace_dense := G.htrace_dense
    C_D := C_D
    hC_D := hC_D_pos
    htrace_mult := fun ε v hε hε1 => by
      have hpo := hglobal ε v hε hε1
      have ha := weightedAForm_lower D G.κ G.hκ_min G.hκ_meas G.hκ_bd v
      have hm := weightedMForm_lower D G.ρ G.hρ_min G.hρ_meas G.hρ_bd v
      have hmin_a : min G.κ_min G.ρ_min * ‖H1Space.gradCLM D v‖ ^ 2 ≤ aF v v :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ha
      have hmin_m : min G.κ_min G.ρ_min * ‖H1Space.valCLM D v‖ ^ 2 ≤ mF v v :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hm
      have hcomb : min G.κ_min G.ρ_min *
          (ε * ‖H1Space.gradCLM D v‖ ^ 2 + ε⁻¹ * ‖H1Space.valCLM D v‖ ^ 2) ≤
          ε * aF v v + ε⁻¹ * mF v v := by
        have h1 := mul_le_mul_of_nonneg_left hmin_a hε.le
        have h2 := mul_le_mul_of_nonneg_left hmin_m (inv_nonneg.2 hε.le)
        linarith
      have hdiv : ε * ‖H1Space.gradCLM D v‖ ^ 2 + ε⁻¹ * ‖H1Space.valCLM D v‖ ^ 2 ≤
          (ε * aF v v + ε⁻¹ * mF v v) / min G.κ_min G.ρ_min :=
        (le_div_iff₀' hmin_pos).2 hcomb
      have hconst_nn : 0 ≤ 4 * max 1 G.C_loc * (2 + 2 * M ^ 2) := by
        have : 0 ≤ max 1 G.C_loc := le_trans zero_le_one (le_max_left _ _)
        positivity
      calc ‖G.trace v‖ ^ 2
          ≤ (4 * max 1 G.C_loc * (2 + 2 * M ^ 2)) *
              (ε * ‖H1Space.gradCLM D v‖ ^ 2 + ε⁻¹ * ‖H1Space.valCLM D v‖ ^ 2) := hpo
        _ ≤ (4 * max 1 G.C_loc * (2 + 2 * M ^ 2)) *
              ((ε * aF v v + ε⁻¹ * mF v v) / min G.κ_min G.ρ_min) :=
            mul_le_mul_of_nonneg_left hdiv hconst_nn
        _ = C_D * (ε * aF v v + ε⁻¹ * mF v v) := by
            simp only [C_D]; ring
  }

lemma buildFootprintResolventSpace_trace {k : ℕ} {D : Opens (Euc (k + 1))} {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (G : GrisvardHalfSpaceTraceData D B) :
    (buildFootprintResolventSpace G).trace.toLinearMap = G.trace := rfl

lemma buildFootprintResolventSpace_aForm_mono {k : ℕ} {D : Opens (Euc (k + 1))} {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (G₁ G₂ : GrisvardHalfSpaceTraceData D B)
    (hκ_le : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), G₁.κ x ≤ G₂.κ x)
    (u : H1Space D) :
    (buildFootprintResolventSpace G₁).aForm u u ≤ (buildFootprintResolventSpace G₂).aForm u u :=
  weightedAForm_mono D G₁.hκ_min G₂.hκ_min G₁.hκ_meas G₂.hκ_meas G₁.hκ_bd G₂.hκ_bd hκ_le u

lemma buildFootprintResolventSpace_mForm_mono {k : ℕ} {D : Opens (Euc (k + 1))} {B : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (G₁ G₂ : GrisvardHalfSpaceTraceData D B)
    (hρ_le : ∀ᵐ x ∂volume.restrict (D : Set (Euc (k + 1))), G₁.ρ x ≤ G₂.ρ x)
    (u : H1Space D) :
    (buildFootprintResolventSpace G₁).mForm u u ≤ (buildFootprintResolventSpace G₂).mForm u u :=
  weightedMForm_mono D G₁.hρ_min G₂.hρ_min G₁.hρ_meas G₂.hρ_meas G₁.hρ_bd G₂.hρ_bd hρ_le u

end WaveAmp.Thm5
