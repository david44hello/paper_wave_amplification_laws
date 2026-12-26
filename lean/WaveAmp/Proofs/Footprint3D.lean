-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.HerglotzPoisson
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Tactic

/-!
# Theorem 5(c): Finite-Footprint 3D Resolvent Mobility, Variational Max, and Monotonicity

Proves part (c) of Theorem 5 (`thm:3d`):
For any `FootprintResolventSpace V B` and nonzero real surface footprint `φ : B` (`φ ≠ 0`):
- Unique complex weak solution `v_s` on `ℂ₊` via Lax–Milgram on `WithLp 2 (V × V)`, defining the
  finite-footprint mobility `Y_φ(s) = ⟨φ, γ v_s⟩`.
- Holomorphicity, strict positive-realness (`Re Y_φ(s) > 0`) on `ℂ₊`, and real-axis reality
  (`Im Y_φ(η) = 0` for `η > 0`).
- Uniform bound `Y_φ(η) ≤ C_D ‖φ‖²` for `η ≥ 1` via the multiplicative trace inequality,
  forcing vanishing Herglotz slope (`a_φ = 0`) and establishing the Herglotz–Poisson measure
  representation (2.33) on both `ℝ` (`1/π`) and `[0, ∞)` (`2/π`).
- Exact real-axis variational maximum characterization
  `Y_φ(η) = max_{v ∈ V} { 2 ⟨φ, γ v⟩ - (1/η) a(v, v) - η m(v, v) }`.
- Monotonicity in `(κ, ρ)`: `a₁ ≤ a₂` and `m₁ ≤ m₂` imply `Y_φ^{(2)}(η) ≤ Y_φ^{(1)}(η)` for all
  `η > 0`.
- Body-wave spectral lower bound (2.33).
- Concrete non-vacuity witness showing all hypotheses of `FootprintResolventSpace` hold jointly.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

private lemma clm_add_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f g : X →L[ℝ] Y) (x : X) : (f + g) x = f x + g x := rfl

private lemma clm_sub_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f g : X →L[ℝ] Y) (x : X) : (f - g) x = f x - g x := rfl

private lemma clm_smul_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : ℝ) (f : X →L[ℝ] Y) (x : X) : (c • f) x = c • f x := rfl

private lemma clm_zero_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (x : X) : (0 : X →L[ℝ] Y) x = 0 := rfl

section FootprintHelpers

variable {V B : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private lemma norm_sq_withLp_prod (u : WithLp 2 (V × V)) :
    ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
  simpa using WithLp.prod_norm_sq_eq_of_L2 u

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private lemma norm_fst_le_withLp (u : WithLp 2 (V × V)) : ‖u.ofLp.1‖ ≤ ‖u‖ := by
  have h := norm_sq_withLp_prod u
  nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u.ofLp.2, norm_nonneg u, sq_nonneg ‖u.ofLp.2‖]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private lemma norm_snd_le_withLp (u : WithLp 2 (V × V)) : ‖u.ofLp.2‖ ≤ ‖u‖ := by
  have h := norm_sq_withLp_prod u
  nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u.ofLp.2, norm_nonneg u, sq_nonneg ‖u.ofLp.1‖]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Continuous projection from `WithLp 2 (V × V)` to its first coordinate. -/
private noncomputable def fstCLM : WithLp 2 (V × V) →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun u => u.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_fst_le_withLp u)

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
/-- Continuous projection from `WithLp 2 (V × V)` to its second coordinate. -/
private noncomputable def sndCLM : WithLp 2 (V × V) →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun u => u.ofLp.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_snd_le_withLp u)

omit [CompleteSpace V] in
private lemma fstCLM_apply (u : WithLp 2 (V × V)) : fstCLM u = u.ofLp.1 := rfl
omit [CompleteSpace V] in
private lemma sndCLM_apply (u : WithLp 2 (V × V)) : sndCLM u = u.ofLp.2 := rfl

/-- Bounded bilinear form on `WithLp 2 (V × V)` encoding the complex weak equation at `s ∈ ℂ`. -/
private noncomputable def complexBilin (F : FootprintResolventSpace V B) (s : ℂ) :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ :=
  let α : ℂ := s⁻¹
  let p₁ : WithLp 2 (V × V) →L[ℝ] V := fstCLM
  let p₂ : WithLp 2 (V × V) →L[ℝ] V := sndCLM
  let term (c : ℝ) (Q : V →L[ℝ] V →L[ℝ] ℝ)
      (qL qR : WithLp 2 (V × V) →L[ℝ] V) :
      WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ :=
    c • (ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) V ℝ |>.flip qR).comp (Q.comp qL)
  term α.re F.aForm p₁ p₁ - term α.im F.aForm p₂ p₁ +
    term s.re F.mForm p₁ p₁ - term s.im F.mForm p₂ p₁ +
    term α.re F.aForm p₂ p₂ + term α.im F.aForm p₁ p₂ +
    term s.re F.mForm p₂ p₂ + term s.im F.mForm p₁ p₂

private lemma complexBilin_apply (F : FootprintResolventSpace V B) (s : ℂ)
    (u w : WithLp 2 (V × V)) :
    complexBilin F s u w =
      ((s⁻¹.re * F.aForm u.ofLp.1 w.ofLp.1 - s⁻¹.im * F.aForm u.ofLp.2 w.ofLp.1) +
        (s.re * F.mForm u.ofLp.1 w.ofLp.1 - s.im * F.mForm u.ofLp.2 w.ofLp.1)) +
      ((s⁻¹.re * F.aForm u.ofLp.2 w.ofLp.2 + s⁻¹.im * F.aForm u.ofLp.1 w.ofLp.2) +
        (s.re * F.mForm u.ofLp.2 w.ofLp.2 + s.im * F.mForm u.ofLp.1 w.ofLp.2)) := by
  have hadd : ∀ (f g : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ)
      (x y : WithLp 2 (V × V)), (f + g) x y = f x y + g x y := fun _ _ _ _ => rfl
  have hsub : ∀ (f g : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ)
      (x y : WithLp 2 (V × V)), (f - g) x y = f x y - g x y := fun _ _ _ _ => rfl
  have hsmul : ∀ (c : ℝ) (f : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ)
      (x y : WithLp 2 (V × V)), (c • f) x y = c * f x y := fun _ _ _ _ => rfl
  simp only [complexBilin, hadd, hsub, hsmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, fstCLM_apply, sndCLM_apply]
  ring

private lemma complexBilin_diag (F : FootprintResolventSpace V B) (s : ℂ)
    (u : WithLp 2 (V × V)) :
    complexBilin F s u u =
      s⁻¹.re * (F.aForm u.ofLp.1 u.ofLp.1 + F.aForm u.ofLp.2 u.ofLp.2) +
      s.re * (F.mForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.2 u.ofLp.2) := by
  rw [complexBilin_apply, F.ha_symm u.ofLp.2 u.ofLp.1, F.hm_symm u.ofLp.2 u.ofLp.1]
  ring

private lemma complexBilin_coercive (F : FootprintResolventSpace V B) {s : ℂ} (hs : 0 < s.re) :
    IsCoercive (complexBilin F s) := by
  have hns : 0 < Complex.normSq s := Complex.normSq_pos.2 (fun h => by simp [h] at hs)
  have hα_re : 0 < s⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hs hns
  set c : ℝ := min s⁻¹.re s.re
  have hc : 0 < c := lt_min hα_re hs
  refine ⟨c * F.κ_min, mul_pos hc F.hκ_min, fun u => ?_⟩
  rw [complexBilin_diag]
  have h1 : c * (F.aForm u.ofLp.1 u.ofLp.1 + F.aForm u.ofLp.2 u.ofLp.2) ≤
      s⁻¹.re * (F.aForm u.ofLp.1 u.ofLp.1 + F.aForm u.ofLp.2 u.ofLp.2) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (F.ha_nonneg _) (F.ha_nonneg _))
  have h2 : c * (F.mForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.2 u.ofLp.2) ≤
      s.re * (F.mForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.2 u.ofLp.2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg (F.hm_nonneg _) (F.hm_nonneg _))
  have h3 : F.κ_min * (‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2) ≤
      (F.aForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.1 u.ofLp.1) +
      (F.aForm u.ofLp.2 u.ofLp.2 + F.mForm u.ofLp.2 u.ofLp.2) := by
    linarith [F.hcoerc u.ofLp.1, F.hcoerc u.ofLp.2]
  have h4 : c * F.κ_min * ‖u‖ * ‖u‖ = c * (F.κ_min * (‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2)) := by
    rw [← norm_sq_withLp_prod u]
    ring
  rw [h4]
  calc c * (F.κ_min * (‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2))
      ≤ c * ((F.aForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.1 u.ofLp.1) +
          (F.aForm u.ofLp.2 u.ofLp.2 + F.mForm u.ofLp.2 u.ofLp.2)) :=
        mul_le_mul_of_nonneg_left h3 hc.le
    _ = c * (F.aForm u.ofLp.1 u.ofLp.1 + F.aForm u.ofLp.2 u.ofLp.2) +
        c * (F.mForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.2 u.ofLp.2) := by ring
    _ ≤ s⁻¹.re * (F.aForm u.ofLp.1 u.ofLp.1 + F.aForm u.ofLp.2 u.ofLp.2) +
        s.re * (F.mForm u.ofLp.1 u.ofLp.1 + F.mForm u.ofLp.2 u.ofLp.2) := add_le_add h1 h2

/-- Bounded linear functional `w ↦ ⟨φ, γ w.ofLp.1⟩` on `WithLp 2 (V × V)`. -/
private noncomputable def rhsCLM (F : FootprintResolventSpace V B) (φ : B) :
    WithLp 2 (V × V) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ B φ).comp (F.trace.comp fstCLM)

private lemma rhsCLM_apply (F : FootprintResolventSpace V B) (φ : B) (w : WithLp 2 (V × V)) :
    rhsCLM F φ w = @inner ℝ B _ φ (F.trace w.ofLp.1) := by
  simp [rhsCLM, fstCLM_apply]

private lemma complexBilin_iff_sol (F : FootprintResolventSpace V B) (φ : B) (s : ℂ)
    (u : WithLp 2 (V × V)) :
    (∀ w : WithLp 2 (V × V), complexBilin F s u w = rhsCLM F φ w) ↔
      IsComplexFootprintSol F φ s u.ofLp.1 u.ofLp.2 := by
  constructor
  · intro h w
    have h1 := h (WithLp.toLp 2 (w, (0 : V)))
    have h2 := h (WithLp.toLp 2 ((0 : V), w))
    rw [complexBilin_apply, rhsCLM_apply] at h1 h2
    simp only [map_zero, mul_zero, add_zero, sub_zero, zero_add,
      inner_zero_right] at h1 h2
    exact ⟨h1, h2⟩
  · intro h w
    rw [complexBilin_apply, rhsCLM_apply]
    have h1 := (h w.ofLp.1).1
    have h2 := (h w.ofLp.2).2
    linarith

/-- Unique solution `u_s ∈ WithLp 2 (V × V)` of the complex weak problem at `s ∈ ℂ₊`. -/
private noncomputable def complexSol (F : FootprintResolventSpace V B) (φ : B) (s : ℂ) :
    WithLp 2 (V × V) :=
  if hs : 0 < s.re then
    (complexBilin_coercive F hs).continuousLinearEquivOfBilin.symm
      ((InnerProductSpace.toDual ℝ (WithLp 2 (V × V))).symm (rhsCLM F φ))
  else 0

private lemma complexSol_spec (F : FootprintResolventSpace V B) (φ : B)
    {s : ℂ} (hs : 0 < s.re) :
    IsComplexFootprintSol F φ s (complexSol F φ s).ofLp.1 (complexSol F φ s).ofLp.2 := by
  rw [← complexBilin_iff_sol]
  intro w
  simp only [complexSol, dite_eq_left hs]
  have h1 := (complexBilin_coercive F hs).continuousLinearEquivOfBilin_apply
    ((complexBilin_coercive F hs).continuousLinearEquivOfBilin.symm
      ((InnerProductSpace.toDual ℝ (WithLp 2 (V × V))).symm (rhsCLM F φ))) w
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [← h1]
  have h2 := (InnerProductSpace.toDual ℝ (WithLp 2 (V × V))).apply_symm_apply (rhsCLM F φ)
  have _ := congrArg (fun f => f w) h2
  simp

private lemma complexSol_unique (F : FootprintResolventSpace V B) (φ : B)
    {s : ℂ} (hs : 0 < s.re) {p : V × V} (hp : IsComplexFootprintSol F φ s p.1 p.2) :
    p = (complexSol F φ s).ofLp := by
  let u : WithLp 2 (V × V) := WithLp.toLp 2 p
  have hu : ∀ w : WithLp 2 (V × V), complexBilin F s u w = rhsCLM F φ w :=
    (complexBilin_iff_sol F φ s u).2 hp
  have hv : ∀ w : WithLp 2 (V × V), complexBilin F s (complexSol F φ s) w = rhsCLM F φ w :=
    (complexBilin_iff_sol F φ s (complexSol F φ s)).2 (complexSol_spec F φ hs)
  have hdiff : complexBilin F s (u - complexSol F φ s) (u - complexSol F φ s) = 0 := by
    have h1 := hu (u - complexSol F φ s)
    have h2 := hv (u - complexSol F φ s)
    have hlin : complexBilin F s (u - complexSol F φ s) (u - complexSol F φ s) =
        complexBilin F s u (u - complexSol F φ s) -
        complexBilin F s (complexSol F φ s) (u - complexSol F φ s) := by
      rw [map_sub (complexBilin F s) u (complexSol F φ s)]
      rfl
    linarith
  obtain ⟨c, hc, hco⟩ := complexBilin_coercive F hs
  have hle : c * ‖u - complexSol F φ s‖ * ‖u - complexSol F φ s‖ ≤ 0 := by
    rw [← hdiff]
    exact hco (u - complexSol F φ s)
  have hnorm0 : ‖u - complexSol F φ s‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u - complexSol F φ s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have : 0 < c * ‖u - complexSol F φ s‖ * ‖u - complexSol F φ s‖ := by positivity
    linarith
  have heq : u = complexSol F φ s := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  calc p = u.ofLp := rfl
    _ = (complexSol F φ s).ofLp := by rw [heq]

/-- Complexified symmetric bilinear form `aℂ(u, w)` on `V × V`. -/
private noncomputable def aComplex (F : FootprintResolventSpace V B) (u w : V × V) : ℂ :=
  ⟨F.aForm u.1 w.1 - F.aForm u.2 w.2, F.aForm u.1 w.2 + F.aForm u.2 w.1⟩

/-- Complexified symmetric bilinear form `mℂ(u, w)` on `V × V`. -/
private noncomputable def mComplex (F : FootprintResolventSpace V B) (u w : V × V) : ℂ :=
  ⟨F.mForm u.1 w.1 - F.mForm u.2 w.2, F.mForm u.1 w.2 + F.mForm u.2 w.1⟩

/-- Complexified boundary pairing `Lℂ(w) = ⟨φ, γ w₁⟩ + i ⟨φ, γ w₂⟩`. -/
private noncomputable def rhsComplex (F : FootprintResolventSpace V B) (φ : B) (w : V × V) : ℂ :=
  ⟨@inner ℝ B _ φ (F.trace w.1), @inner ℝ B _ φ (F.trace w.2)⟩

private lemma aComplex_symm (F : FootprintResolventSpace V B) (u w : V × V) :
    aComplex F u w = aComplex F w u := by
  apply Complex.ext
  · simp [aComplex, F.ha_symm]
  · simp [aComplex, F.ha_symm]; ring

private lemma mComplex_symm (F : FootprintResolventSpace V B) (u w : V × V) :
    mComplex F u w = mComplex F w u := by
  apply Complex.ext
  · simp [mComplex, F.hm_symm]
  · simp [mComplex, F.hm_symm]; ring

private lemma isComplexFootprintSol_complex_eq (F : FootprintResolventSpace V B) (φ : B)
    {s : ℂ} {u : V × V} (hu : IsComplexFootprintSol F φ s u.1 u.2) (w : V × V) :
    s⁻¹ * aComplex F u w + s * mComplex F u w = rhsComplex F φ w := by
  have h1 := (hu w.1).1
  have h2 := (hu w.2).2
  have h3 := (hu w.2).1
  have h4 := (hu w.1).2
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, aComplex, mComplex, rhsComplex]
    linarith
  · simp only [Complex.add_im, Complex.mul_im, aComplex, mComplex, rhsComplex]
    linarith

private lemma complexSol_continuousAt (F : FootprintResolventSpace V B) (φ : B)
    {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    ContinuousAt (complexSol F φ) s₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set u₀ := complexSol F φ s₀
  have hα₀_re : 0 < s₀⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hs₀ (Complex.normSq_pos.2 (fun h => by simp [h] at hs₀))
  have hinv_cont : ContinuousAt (fun s : ℂ => s⁻¹.re) s₀ :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_inv₀ (fun h => by simp [h] at hs₀))
  have hre_cont : ContinuousAt (fun s : ℂ => s.re) s₀ :=
    Complex.continuous_re.continuousAt
  have hinv_near : ∀ᶠ s : ℂ in 𝓝 s₀, s₀⁻¹.re / 2 < s⁻¹.re :=
    hinv_cont.eventually (Ioi_mem_nhds (half_lt_self hα₀_re))
  have hre_near : ∀ᶠ s : ℂ in 𝓝 s₀, s₀.re / 2 < s.re :=
    hre_cont.eventually (Ioi_mem_nhds (half_lt_self hs₀))
  set c₀ : ℝ := min (s₀⁻¹.re / 2) (s₀.re / 2) * F.κ_min
  have hc₀ : 0 < c₀ := mul_pos (lt_min (half_pos hα₀_re) (half_pos hs₀)) F.hκ_min
  have hinv_contC : ContinuousAt (fun s : ℂ => s⁻¹) s₀ :=
    continuousAt_inv₀ (fun h => by simp [h] at hs₀)
  set M : ℝ := 2 * (‖F.aForm‖ + ‖F.mForm‖ + 1) * (‖u₀‖ + 1)
  have hM_pos : 0 < M := by positivity
  have hdiff_small : ∀ᶠ s : ℂ in 𝓝 s₀,
      ‖s⁻¹ - s₀⁻¹‖ + ‖s - s₀‖ < c₀ * ε / (2 * M) := by
    have hcont : ContinuousAt (fun s : ℂ => ‖s⁻¹ - s₀⁻¹‖ + ‖s - s₀‖) s₀ :=
      ((hinv_contC.sub continuousAt_const).norm).add ((continuousAt_id.sub continuousAt_const).norm)
    have hval : ‖s₀⁻¹ - s₀⁻¹‖ + ‖s₀ - s₀‖ = 0 := by simp
    have hmem : Iio (c₀ * ε / (2 * M)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    rw [← hval] at hmem
    exact hcont.eventually hmem
  have hall := (hinv_near.and (hre_near.and hdiff_small))
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  refine ⟨δ, hδ, fun s hs_dist => ?_⟩
  obtain ⟨hαs, hres, hsm⟩ := hball hs_dist
  have hs_pos : 0 < s.re := lt_trans (half_pos hs₀) hres
  set u := complexSol F φ s
  set d := u - u₀
  have hcoerc_s : c₀ * ‖d‖ ^ 2 ≤ complexBilin F s d d := by
    rw [complexBilin_diag]
    have h1 : min (s₀⁻¹.re / 2) (s₀.re / 2) * (F.aForm d.ofLp.1 d.ofLp.1 + F.aForm d.ofLp.2 d.ofLp.2) ≤
        s⁻¹.re * (F.aForm d.ofLp.1 d.ofLp.1 + F.aForm d.ofLp.2 d.ofLp.2) :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hαs.le)
        (add_nonneg (F.ha_nonneg _) (F.ha_nonneg _))
    have h2 : min (s₀⁻¹.re / 2) (s₀.re / 2) * (F.mForm d.ofLp.1 d.ofLp.1 + F.mForm d.ofLp.2 d.ofLp.2) ≤
        s.re * (F.mForm d.ofLp.1 d.ofLp.1 + F.mForm d.ofLp.2 d.ofLp.2) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hres.le)
        (add_nonneg (F.hm_nonneg _) (F.hm_nonneg _))
    have h3 : F.κ_min * (‖d.ofLp.1‖ ^ 2 + ‖d.ofLp.2‖ ^ 2) ≤
        (F.aForm d.ofLp.1 d.ofLp.1 + F.mForm d.ofLp.1 d.ofLp.1) +
        (F.aForm d.ofLp.2 d.ofLp.2 + F.mForm d.ofLp.2 d.ofLp.2) := by
      linarith [F.hcoerc d.ofLp.1, F.hcoerc d.ofLp.2]
    have h4 : c₀ * ‖d‖ ^ 2 = min (s₀⁻¹.re / 2) (s₀.re / 2) * (F.κ_min * (‖d.ofLp.1‖ ^ 2 + ‖d.ofLp.2‖ ^ 2)) := by
      rw [← norm_sq_withLp_prod d]
      simp only [c₀]
      ring
    rw [h4]
    calc min (s₀⁻¹.re / 2) (s₀.re / 2) * (F.κ_min * (‖d.ofLp.1‖ ^ 2 + ‖d.ofLp.2‖ ^ 2))
        ≤ min (s₀⁻¹.re / 2) (s₀.re / 2) *
            ((F.aForm d.ofLp.1 d.ofLp.1 + F.mForm d.ofLp.1 d.ofLp.1) +
            (F.aForm d.ofLp.2 d.ofLp.2 + F.mForm d.ofLp.2 d.ofLp.2)) :=
          mul_le_mul_of_nonneg_left h3 (lt_min (half_pos hα₀_re) (half_pos hs₀)).le
      _ = min (s₀⁻¹.re / 2) (s₀.re / 2) * (F.aForm d.ofLp.1 d.ofLp.1 + F.aForm d.ofLp.2 d.ofLp.2) +
          min (s₀⁻¹.re / 2) (s₀.re / 2) * (F.mForm d.ofLp.1 d.ofLp.1 + F.mForm d.ofLp.2 d.ofLp.2) := by ring
      _ ≤ s⁻¹.re * (F.aForm d.ofLp.1 d.ofLp.1 + F.aForm d.ofLp.2 d.ofLp.2) +
          s.re * (F.mForm d.ofLp.1 d.ofLp.1 + F.mForm d.ofLp.2 d.ofLp.2) := add_le_add h1 h2
  have heq_bilin : complexBilin F s d d = complexBilin F s₀ u₀ d - complexBilin F s u₀ d := by
    have hu := (complexBilin_iff_sol F φ s u).2 (complexSol_spec F φ hs_pos) d
    have hu₀ := (complexBilin_iff_sol F φ s₀ u₀).2 (complexSol_spec F φ hs₀) d
    have hlin : complexBilin F s (u - u₀) d = complexBilin F s u d - complexBilin F s u₀ d := by
      rw [map_sub (complexBilin F s) u u₀]
      rfl
    dsimp only [d]
    linarith
  have hform_a : ∀ i j : V, |F.aForm i j| ≤ ‖F.aForm‖ * ‖i‖ * ‖j‖ := fun i j => by
    simpa [Real.norm_eq_abs] using F.aForm.le_opNorm₂ i j
  have hform_m : ∀ i j : V, |F.mForm i j| ≤ ‖F.mForm‖ * ‖i‖ * ‖j‖ := fun i j => by
    simpa [Real.norm_eq_abs] using F.mForm.le_opNorm₂ i j
  have hre_le : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
  have him_le : ∀ z : ℂ, |z.im| ≤ ‖z‖ := fun z => Complex.abs_im_le_norm z
  have hupper : complexBilin F s₀ u₀ d - complexBilin F s u₀ d ≤
      2 * M * (‖s⁻¹ - s₀⁻¹‖ + ‖s - s₀‖) * ‖d‖ := by
    have hdiff_expr : complexBilin F s₀ u₀ d - complexBilin F s u₀ d =
        (s₀⁻¹ - s⁻¹).re * (F.aForm u₀.ofLp.1 d.ofLp.1 + F.aForm u₀.ofLp.2 d.ofLp.2) +
        (s₀⁻¹ - s⁻¹).im * (F.aForm u₀.ofLp.1 d.ofLp.2 - F.aForm u₀.ofLp.2 d.ofLp.1) +
        (s₀ - s).re * (F.mForm u₀.ofLp.1 d.ofLp.1 + F.mForm u₀.ofLp.2 d.ofLp.2) +
        (s₀ - s).im * (F.mForm u₀.ofLp.1 d.ofLp.2 - F.mForm u₀.ofLp.2 d.ofLp.1) := by
      rw [complexBilin_apply, complexBilin_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    rw [hdiff_expr]
    have ha_bd : ∀ a b : V, ‖a‖ ≤ ‖u₀‖ → ‖b‖ ≤ ‖d‖ → |F.aForm a b| ≤ ‖F.aForm‖ * ‖u₀‖ * ‖d‖ := by
      intro a b ha hb
      calc |F.aForm a b| ≤ ‖F.aForm‖ * ‖a‖ * ‖b‖ := hform_a a b
        _ ≤ ‖F.aForm‖ * ‖u₀‖ * ‖d‖ := by gcongr
    have hm_bd : ∀ a b : V, ‖a‖ ≤ ‖u₀‖ → ‖b‖ ≤ ‖d‖ → |F.mForm a b| ≤ ‖F.mForm‖ * ‖u₀‖ * ‖d‖ := by
      intro a b ha hb
      calc |F.mForm a b| ≤ ‖F.mForm‖ * ‖a‖ * ‖b‖ := hform_m a b
        _ ≤ ‖F.mForm‖ * ‖u₀‖ * ‖d‖ := by gcongr
    have ha11 := ha_bd u₀.ofLp.1 d.ofLp.1 (norm_fst_le_withLp u₀) (norm_fst_le_withLp d)
    have ha22 := ha_bd u₀.ofLp.2 d.ofLp.2 (norm_snd_le_withLp u₀) (norm_snd_le_withLp d)
    have ha12 := ha_bd u₀.ofLp.1 d.ofLp.2 (norm_fst_le_withLp u₀) (norm_snd_le_withLp d)
    have ha21 := ha_bd u₀.ofLp.2 d.ofLp.1 (norm_snd_le_withLp u₀) (norm_fst_le_withLp d)
    have hm11 := hm_bd u₀.ofLp.1 d.ofLp.1 (norm_fst_le_withLp u₀) (norm_fst_le_withLp d)
    have hm22 := hm_bd u₀.ofLp.2 d.ofLp.2 (norm_snd_le_withLp u₀) (norm_snd_le_withLp d)
    have hm12 := hm_bd u₀.ofLp.1 d.ofLp.2 (norm_fst_le_withLp u₀) (norm_snd_le_withLp d)
    have hm21 := hm_bd u₀.ofLp.2 d.ofLp.1 (norm_snd_le_withLp u₀) (norm_fst_le_withLp d)
    have hna : ‖s₀⁻¹ - s⁻¹‖ = ‖s⁻¹ - s₀⁻¹‖ := norm_sub_rev _ _
    have hns : ‖s₀ - s‖ = ‖s - s₀‖ := norm_sub_rev _ _
    have hterm1 : (s₀⁻¹ - s⁻¹).re * (F.aForm u₀.ofLp.1 d.ofLp.1 + F.aForm u₀.ofLp.2 d.ofLp.2) ≤
        ‖s⁻¹ - s₀⁻¹‖ * (2 * ‖F.aForm‖ * ‖u₀‖ * ‖d‖) := by
      calc (s₀⁻¹ - s⁻¹).re * (F.aForm u₀.ofLp.1 d.ofLp.1 + F.aForm u₀.ofLp.2 d.ofLp.2)
          ≤ |(s₀⁻¹ - s⁻¹).re * (F.aForm u₀.ofLp.1 d.ofLp.1 + F.aForm u₀.ofLp.2 d.ofLp.2)| :=
            le_abs_self _
        _ = |(s₀⁻¹ - s⁻¹).re| * |F.aForm u₀.ofLp.1 d.ofLp.1 + F.aForm u₀.ofLp.2 d.ofLp.2| :=
            abs_mul _ _
        _ ≤ ‖s₀⁻¹ - s⁻¹‖ * (|F.aForm u₀.ofLp.1 d.ofLp.1| + |F.aForm u₀.ofLp.2 d.ofLp.2|) :=
            mul_le_mul (hre_le _) (abs_add_le _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖s⁻¹ - s₀⁻¹‖ * (2 * ‖F.aForm‖ * ‖u₀‖ * ‖d‖) := by
            rw [hna]
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hterm2 : (s₀⁻¹ - s⁻¹).im * (F.aForm u₀.ofLp.1 d.ofLp.2 - F.aForm u₀.ofLp.2 d.ofLp.1) ≤
        ‖s⁻¹ - s₀⁻¹‖ * (2 * ‖F.aForm‖ * ‖u₀‖ * ‖d‖) := by
      calc (s₀⁻¹ - s⁻¹).im * (F.aForm u₀.ofLp.1 d.ofLp.2 - F.aForm u₀.ofLp.2 d.ofLp.1)
          ≤ |(s₀⁻¹ - s⁻¹).im * (F.aForm u₀.ofLp.1 d.ofLp.2 - F.aForm u₀.ofLp.2 d.ofLp.1)| :=
            le_abs_self _
        _ = |(s₀⁻¹ - s⁻¹).im| * |F.aForm u₀.ofLp.1 d.ofLp.2 - F.aForm u₀.ofLp.2 d.ofLp.1| :=
            abs_mul _ _
        _ ≤ ‖s₀⁻¹ - s⁻¹‖ * (|F.aForm u₀.ofLp.1 d.ofLp.2| + |F.aForm u₀.ofLp.2 d.ofLp.1|) :=
            mul_le_mul (him_le _) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖s⁻¹ - s₀⁻¹‖ * (2 * ‖F.aForm‖ * ‖u₀‖ * ‖d‖) := by
            rw [hna]
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hterm3 : (s₀ - s).re * (F.mForm u₀.ofLp.1 d.ofLp.1 + F.mForm u₀.ofLp.2 d.ofLp.2) ≤
        ‖s - s₀‖ * (2 * ‖F.mForm‖ * ‖u₀‖ * ‖d‖) := by
      calc (s₀ - s).re * (F.mForm u₀.ofLp.1 d.ofLp.1 + F.mForm u₀.ofLp.2 d.ofLp.2)
          ≤ |(s₀ - s).re * (F.mForm u₀.ofLp.1 d.ofLp.1 + F.mForm u₀.ofLp.2 d.ofLp.2)| :=
            le_abs_self _
        _ = |(s₀ - s).re| * |F.mForm u₀.ofLp.1 d.ofLp.1 + F.mForm u₀.ofLp.2 d.ofLp.2| :=
            abs_mul _ _
        _ ≤ ‖s₀ - s‖ * (|F.mForm u₀.ofLp.1 d.ofLp.1| + |F.mForm u₀.ofLp.2 d.ofLp.2|) :=
            mul_le_mul (hre_le _) (abs_add_le _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖s - s₀‖ * (2 * ‖F.mForm‖ * ‖u₀‖ * ‖d‖) := by
            rw [hns]
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hterm4 : (s₀ - s).im * (F.mForm u₀.ofLp.1 d.ofLp.2 - F.mForm u₀.ofLp.2 d.ofLp.1) ≤
        ‖s - s₀‖ * (2 * ‖F.mForm‖ * ‖u₀‖ * ‖d‖) := by
      calc (s₀ - s).im * (F.mForm u₀.ofLp.1 d.ofLp.2 - F.mForm u₀.ofLp.2 d.ofLp.1)
          ≤ |(s₀ - s).im * (F.mForm u₀.ofLp.1 d.ofLp.2 - F.mForm u₀.ofLp.2 d.ofLp.1)| :=
            le_abs_self _
        _ = |(s₀ - s).im| * |F.mForm u₀.ofLp.1 d.ofLp.2 - F.mForm u₀.ofLp.2 d.ofLp.1| :=
            abs_mul _ _
        _ ≤ ‖s₀ - s‖ * (|F.mForm u₀.ofLp.1 d.ofLp.2| + |F.mForm u₀.ofLp.2 d.ofLp.1|) :=
            mul_le_mul (him_le _) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖s - s₀‖ * (2 * ‖F.mForm‖ * ‖u₀‖ * ‖d‖) := by
            rw [hns]
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hM1 : 4 * ‖F.aForm‖ * ‖u₀‖ ≤ 2 * M := by
      dsimp only [M]
      have h1 : 0 ≤ ‖F.mForm‖ := ContinuousLinearMap.opNorm_nonneg F.mForm
      have h2 : 0 ≤ ‖F.aForm‖ := ContinuousLinearMap.opNorm_nonneg F.aForm
      have h3 : 0 ≤ ‖u₀‖ := norm_nonneg _
      nlinarith
    have hM2 : 4 * ‖F.mForm‖ * ‖u₀‖ ≤ 2 * M := by
      dsimp only [M]
      have h1 : 0 ≤ ‖F.mForm‖ := ContinuousLinearMap.opNorm_nonneg F.mForm
      have h2 : 0 ≤ ‖F.aForm‖ := ContinuousLinearMap.opNorm_nonneg F.aForm
      have h3 : 0 ≤ ‖u₀‖ := norm_nonneg _
      nlinarith
    have hsum1 : (s₀⁻¹ - s⁻¹).re * (F.aForm u₀.ofLp.1 d.ofLp.1 + F.aForm u₀.ofLp.2 d.ofLp.2) +
        (s₀⁻¹ - s⁻¹).im * (F.aForm u₀.ofLp.1 d.ofLp.2 - F.aForm u₀.ofLp.2 d.ofLp.1) ≤
        2 * M * ‖s⁻¹ - s₀⁻¹‖ * ‖d‖ := by
      have h1 : ‖s⁻¹ - s₀⁻¹‖ * (2 * ‖F.aForm‖ * ‖u₀‖ * ‖d‖) +
          ‖s⁻¹ - s₀⁻¹‖ * (2 * ‖F.aForm‖ * ‖u₀‖ * ‖d‖) =
          (4 * ‖F.aForm‖ * ‖u₀‖) * (‖s⁻¹ - s₀⁻¹‖ * ‖d‖) := by ring
      have h2 : (4 * ‖F.aForm‖ * ‖u₀‖) * (‖s⁻¹ - s₀⁻¹‖ * ‖d‖) ≤
          (2 * M) * (‖s⁻¹ - s₀⁻¹‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_right hM1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith
    have hsum2 : (s₀ - s).re * (F.mForm u₀.ofLp.1 d.ofLp.1 + F.mForm u₀.ofLp.2 d.ofLp.2) +
        (s₀ - s).im * (F.mForm u₀.ofLp.1 d.ofLp.2 - F.mForm u₀.ofLp.2 d.ofLp.1) ≤
        2 * M * ‖s - s₀‖ * ‖d‖ := by
      have h1 : ‖s - s₀‖ * (2 * ‖F.mForm‖ * ‖u₀‖ * ‖d‖) +
          ‖s - s₀‖ * (2 * ‖F.mForm‖ * ‖u₀‖ * ‖d‖) =
          (4 * ‖F.mForm‖ * ‖u₀‖) * (‖s - s₀‖ * ‖d‖) := by ring
      have h2 : (4 * ‖F.mForm‖ * ‖u₀‖) * (‖s - s₀‖ * ‖d‖) ≤
          (2 * M) * (‖s - s₀‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_right hM2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith
    linarith
  rw [dist_eq_norm]
  change ‖d‖ < ε
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]; exact hε
  · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    have hle1 : c₀ * ‖d‖ ^ 2 ≤ 2 * M * (‖s⁻¹ - s₀⁻¹‖ + ‖s - s₀‖) * ‖d‖ :=
      hcoerc_s.trans (heq_bilin ▸ hupper)
    have hle2 : c₀ * ‖d‖ ≤ 2 * M * (‖s⁻¹ - s₀⁻¹‖ + ‖s - s₀‖) := by
      nlinarith [hle1, hdpos]
    have hlt3 : 2 * M * (‖s⁻¹ - s₀⁻¹‖ + ‖s - s₀‖) < c₀ * ε := by
      have := mul_lt_mul_of_pos_left hsm (mul_pos two_pos hM_pos)
      rwa [mul_div_cancel₀ _ (mul_pos two_pos hM_pos).ne'] at this
    nlinarith [hle2, hlt3, hc₀]

end FootprintHelpers

/-- **Theorem 5(c) (Existence, holomorphicity, positive-realness, Poisson representation,
variational max, and `(κ, ρ)` monotonicity):**
For any `FootprintResolventSpace V B` and nonzero `φ : B`:
1. For every `s ∈ ℂ₊` there is a unique `(v_re, v_im)` solving `IsComplexFootprintSol F φ s`,
   and the mobility `Y_φ(s) := ⟨φ, γ v_re⟩ + i ⟨φ, γ v_im⟩` is holomorphic on `ℂ₊` with
   strictly positive real part `0 < (Y_φ s).re` and real-axis reality `(Y_φ η).im = 0` (`η > 0`).
2. For every `η ≥ 1`, `(Y_φ η).re ≤ C_D * ‖φ‖²`, so `Y_φ` admits a positive Borel Herglotz
   measure `μ_φ` on `ℝ` with `∫ (1 + ω²)⁻¹ dμ_φ < ∞` such that
   `(Y_φ η).re = (1/π) ∫_ℝ (η / (η² + ω²)) dμ_φ(ω)` for all `η > 0`.
3. For every `η > 0`, `(Y_φ η).re` equals the exact maximum of `footprintObjective F φ η` over `V`,
   attained at the unique real weak solution `v_η`. -/
theorem theorem_3d_part_c {V B : Type*}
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
          footprintObjective F φ η v_η = (Y_φ (η : ℂ)).re)) := by
  let Y_φ : ℂ → ℂ := fun s => rhsComplex F φ (complexSol F φ s).ofLp
  have hY_eq : ∀ s : ℂ, Y_φ s =
      ((@inner ℝ B _ φ (F.trace (complexSol F φ s).ofLp.1) : ℝ) : ℂ) +
      Complex.I * ((@inner ℝ B _ φ (F.trace (complexSol F φ s).ofLp.2) : ℝ) : ℂ) := by
    intro s
    apply Complex.ext <;> simp [Y_φ, rhsComplex]
  have huniq : ∀ s : ℂ, 0 < s.re →
      (∃! p : V × V, IsComplexFootprintSol F φ s p.1 p.2) ∧
      (∀ p : V × V, IsComplexFootprintSol F φ s p.1 p.2 →
        Y_φ s = ((@inner ℝ B _ φ (F.trace p.1) : ℝ) : ℂ) +
          Complex.I * ((@inner ℝ B _ φ (F.trace p.2) : ℝ) : ℂ)) := by
    intro s hs
    refine ⟨⟨(complexSol F φ s).ofLp, complexSol_spec F φ hs,
      fun p hp => complexSol_unique F φ hs hp⟩, ?_⟩
    intro p hp
    have heq := complexSol_unique F φ hs hp
    rw [heq]
    exact hY_eq s
  -- Holomorphicity on ℂ₊ via the exact resolvent difference identity
  have hholo : DifferentiableOn ℂ Y_φ {s : ℂ | 0 < s.re} := by
    intro s₀ hs₀
    have hs₀_re : 0 < s₀.re := hs₀
    have hs₀_ne : s₀ ≠ 0 := fun h => by simp [h] at hs₀_re
    let u₀ : V × V := (complexSol F φ s₀).ofLp
    let derivVal : ℂ := (s₀ * s₀)⁻¹ * aComplex F u₀ u₀ - mComplex F u₀ u₀
    have hderiv : HasDerivAt Y_φ derivVal s₀ := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hopen : {s : ℂ | 0 < s.re} ∈ 𝓝[≠] s₀ :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_re)
      have hf1 : ContinuousAt (fun s : ℂ => (complexSol F φ s).ofLp.1) s₀ :=
        fstCLM.continuous.continuousAt.comp (complexSol_continuousAt F φ hs₀_re)
      have hf2 : ContinuousAt (fun s : ℂ => (complexSol F φ s).ofLp.2) s₀ :=
        sndCLM.continuous.continuousAt.comp (complexSol_continuousAt F φ hs₀_re)
      have hcont_a : ContinuousAt (fun s : ℂ => aComplex F u₀ (complexSol F φ s).ofLp) s₀ := by
        unfold aComplex
        refine ContinuousAt.congr (f := fun s : ℂ =>
            ((F.aForm u₀.1 (complexSol F φ s).ofLp.1 - F.aForm u₀.2 (complexSol F φ s).ofLp.2 : ℝ) : ℂ) +
            Complex.I * ((F.aForm u₀.1 (complexSol F φ s).ofLp.2 + F.aForm u₀.2 (complexSol F φ s).ofLp.1 : ℝ) : ℂ)) ?_
          (Eventually.of_forall fun s => by apply Complex.ext <;> simp)
        have ha1 : ContinuousAt (fun s : ℂ => F.aForm u₀.1 (complexSol F φ s).ofLp.1) s₀ :=
          (F.aForm u₀.1).continuous.continuousAt.comp hf1
        have ha2 : ContinuousAt (fun s : ℂ => F.aForm u₀.2 (complexSol F φ s).ofLp.2) s₀ :=
          (F.aForm u₀.2).continuous.continuousAt.comp hf2
        have ha3 : ContinuousAt (fun s : ℂ => F.aForm u₀.1 (complexSol F φ s).ofLp.2) s₀ :=
          (F.aForm u₀.1).continuous.continuousAt.comp hf2
        have ha4 : ContinuousAt (fun s : ℂ => F.aForm u₀.2 (complexSol F φ s).ofLp.1) s₀ :=
          (F.aForm u₀.2).continuous.continuousAt.comp hf1
        exact (Complex.continuous_ofReal.continuousAt.comp (ha1.sub ha2)).add
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (ha3.add ha4)))
      have hcont_m : ContinuousAt (fun s : ℂ => mComplex F u₀ (complexSol F φ s).ofLp) s₀ := by
        unfold mComplex
        refine ContinuousAt.congr (f := fun s : ℂ =>
            ((F.mForm u₀.1 (complexSol F φ s).ofLp.1 - F.mForm u₀.2 (complexSol F φ s).ofLp.2 : ℝ) : ℂ) +
            Complex.I * ((F.mForm u₀.1 (complexSol F φ s).ofLp.2 + F.mForm u₀.2 (complexSol F φ s).ofLp.1 : ℝ) : ℂ)) ?_
          (Eventually.of_forall fun s => by apply Complex.ext <;> simp)
        have hm1 : ContinuousAt (fun s : ℂ => F.mForm u₀.1 (complexSol F φ s).ofLp.1) s₀ :=
          (F.mForm u₀.1).continuous.continuousAt.comp hf1
        have hm2 : ContinuousAt (fun s : ℂ => F.mForm u₀.2 (complexSol F φ s).ofLp.2) s₀ :=
          (F.mForm u₀.2).continuous.continuousAt.comp hf2
        have hm3 : ContinuousAt (fun s : ℂ => F.mForm u₀.1 (complexSol F φ s).ofLp.2) s₀ :=
          (F.mForm u₀.1).continuous.continuousAt.comp hf2
        have hm4 : ContinuousAt (fun s : ℂ => F.mForm u₀.2 (complexSol F φ s).ofLp.1) s₀ :=
          (F.mForm u₀.2).continuous.continuousAt.comp hf1
        exact (Complex.continuous_ofReal.continuousAt.comp (hm1.sub hm2)).add
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (hm3.add hm4)))
      have hcont_inv : ContinuousAt (fun s : ℂ => (s * s₀)⁻¹) s₀ :=
        (continuousAt_id.mul continuousAt_const).inv₀ (mul_ne_zero hs₀_ne hs₀_ne)
      have hlim : Tendsto (fun s : ℂ =>
            (s * s₀)⁻¹ * aComplex F u₀ (complexSol F φ s).ofLp -
            mComplex F u₀ (complexSol F φ s).ofLp)
          (𝓝[≠] s₀) (𝓝 derivVal) :=
        ((hcont_inv.mul hcont_a).sub hcont_m).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [hopen, self_mem_nhdsWithin] with s hs_mem hne
      have hs_re : 0 < s.re := hs_mem
      have hs_ne : s ≠ 0 := fun h => by simp [h] at hs_re
      have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.2 hne
      let us : V × V := (complexSol F φ s).ofLp
      have heq1 := isComplexFootprintSol_complex_eq F φ (complexSol_spec F φ hs₀_re) us
      have heq2 := isComplexFootprintSol_complex_eq F φ (complexSol_spec F φ hs_re) u₀
      rw [aComplex_symm F us u₀, mComplex_symm F us u₀] at heq2
      have hdiff : Y_φ s - Y_φ s₀ =
          (s - s₀) * ((s * s₀)⁻¹ * aComplex F u₀ us - mComplex F u₀ us) := by
        change rhsComplex F φ us - rhsComplex F φ u₀ = _
        rw [← heq1, ← heq2]
        have hinv_diff : s₀⁻¹ - s⁻¹ = (s - s₀) * (s * s₀)⁻¹ := by
          field_simp [hs_ne, hs₀_ne]
        calc s₀⁻¹ * aComplex F u₀ us + s₀ * mComplex F u₀ us -
              (s⁻¹ * aComplex F u₀ us + s * mComplex F u₀ us)
            = (s₀⁻¹ - s⁻¹) * aComplex F u₀ us + (s₀ - s) * mComplex F u₀ us := by ring
          _ = (s - s₀) * (s * s₀)⁻¹ * aComplex F u₀ us - (s - s₀) * mComplex F u₀ us := by
              rw [hinv_diff]; ring
          _ = (s - s₀) * ((s * s₀)⁻¹ * aComplex F u₀ us - mComplex F u₀ us) := by ring
      rw [slope_def_field, hdiff, mul_div_cancel_left₀ _ hsub_ne]
    exact hderiv.differentiableAt.differentiableWithinAt
  -- Strict positive real part on ℂ₊
  have hpos : ∀ s : ℂ, 0 < s.re → 0 < (Y_φ s).re := by
    intro s hs
    set u := complexSol F φ s
    have hre : (Y_φ s).re = complexBilin F s u u := by
      have h1 := (complexBilin_iff_sol F φ s u).2 (complexSol_spec F φ hs) u
      rw [rhsCLM_apply] at h1
      simpa [Y_φ, rhsComplex] using h1.symm
    obtain ⟨c, hc, hco⟩ := complexBilin_coercive F hs
    have hnonneg : 0 ≤ (Y_φ s).re := by
      rw [hre]
      exact (by positivity : 0 ≤ c * ‖u‖ * ‖u‖).trans (hco u)
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    have hle0 : c * ‖u‖ * ‖u‖ ≤ 0 := by
      have hcu := hco u
      rw [← hre, ← hzero] at hcu
      exact hcu
    have hu0 : u = 0 := by
      rw [← norm_eq_zero]
      by_contra hne
      have hpos_n : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hne)
      have : 0 < c * ‖u‖ * ‖u‖ := by positivity
      linarith
    have horth : ∀ w : V, @inner ℝ B _ φ (F.trace w) = 0 := by
      intro w
      have h1 := ((complexSol_spec F φ hs) w).1
      rw [show complexSol F φ s = 0 from hu0] at h1
      simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, map_zero,
        clm_zero_apply, mul_zero, sub_self, add_zero] at h1
      exact h1.symm
    have hinner_zero : @inner ℝ B _ φ φ = 0 := by
      have hcont : Continuous (fun b : B => @inner ℝ B _ φ b) :=
        continuous_const.inner continuous_id
      have hdense : ∀ b ∈ Set.range F.trace, @inner ℝ B _ φ b = 0 := by
        rintro b ⟨w, rfl⟩
        exact horth w
      have hclosed : IsClosed {b : B | @inner ℝ B _ φ b = 0} :=
        isClosed_eq hcont continuous_const
      have hsub : Set.range F.trace ⊆ {b : B | @inner ℝ B _ φ b = 0} := hdense
      have hall : closure (Set.range F.trace) ⊆ {b : B | @inner ℝ B _ φ b = 0} :=
        closure_minimal hsub hclosed
      rw [F.htrace_dense.closure_eq] at hall
      exact hall (Set.mem_univ φ)
    exact hφ (inner_self_eq_zero.1 hinner_zero)
  -- Real-axis reality and real weak solution identification
  have hreal_sol : ∀ η : ℝ, 0 < η →
      (complexSol F φ (η : ℂ)).ofLp.2 = 0 ∧
      IsRealFootprintSol F φ η (complexSol F φ (η : ℂ)).ofLp.1 := by
    intro η hη
    have hs : 0 < (η : ℂ).re := by simpa using hη
    set u := complexSol F φ (η : ℂ)
    have hα_re : (η : ℂ)⁻¹.re = 1 / η := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    have hα_im : (η : ℂ)⁻¹.im = 0 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_im]
    have h2 : ∀ w : V, (1 / η) * F.aForm u.ofLp.2 w + η * F.mForm u.ofLp.2 w = 0 := by
      intro w
      have hw := ((complexSol_spec F φ hs) w).2
      simp only [hα_re, hα_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw
      exact hw
    have hu2_zero : u.ofLp.2 = 0 := by
      have htest := h2 u.ofLp.2
      have hmin_pos : 0 < min (1 / η) η := lt_min (one_div_pos.2 hη) hη
      have hle : min (1 / η) η * (F.κ_min * ‖u.ofLp.2‖ ^ 2) ≤ 0 := by
        calc min (1 / η) η * (F.κ_min * ‖u.ofLp.2‖ ^ 2)
            ≤ min (1 / η) η * (F.aForm u.ofLp.2 u.ofLp.2 + F.mForm u.ofLp.2 u.ofLp.2) :=
              mul_le_mul_of_nonneg_left (F.hcoerc u.ofLp.2) hmin_pos.le
          _ = min (1 / η) η * F.aForm u.ofLp.2 u.ofLp.2 +
              min (1 / η) η * F.mForm u.ofLp.2 u.ofLp.2 := by ring
          _ ≤ (1 / η) * F.aForm u.ofLp.2 u.ofLp.2 + η * F.mForm u.ofLp.2 u.ofLp.2 :=
              add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (F.ha_nonneg _))
                (mul_le_mul_of_nonneg_right (min_le_right _ _) (F.hm_nonneg _))
          _ = 0 := htest
      rw [← norm_eq_zero]
      by_contra hne
      have hpos_n : 0 < ‖u.ofLp.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < min (1 / η) η * (F.κ_min * ‖u.ofLp.2‖ ^ 2) :=
        mul_pos hmin_pos (mul_pos F.hκ_min (sq_pos_of_pos hpos_n))
      linarith
    refine ⟨hu2_zero, fun w => ?_⟩
    have hw := ((complexSol_spec F φ hs) w).1
    simp only [hα_re, hα_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hw
    exact hw
  have him_zero : ∀ η : ℝ, 0 < η → (Y_φ (η : ℂ)).im = 0 := by
    intro η hη
    have hu2 := (hreal_sol η hη).1
    change @inner ℝ B _ φ (F.trace (complexSol F φ (η : ℂ)).ofLp.2) = 0
    rw [hu2, map_zero, inner_zero_right]
  -- Uniform bound on [1, ∞) via the multiplicative trace inequality
  have hbound : ∀ η : ℝ, 1 ≤ η → (Y_φ (η : ℂ)).re ≤ F.C_D * ‖φ‖ ^ 2 := by
    intro η hη1
    have hη : 0 < η := lt_of_lt_of_le zero_lt_one hη1
    set v := (complexSol F φ (η : ℂ)).ofLp.1
    have hv : IsRealFootprintSol F φ η v := (hreal_sol η hη).2
    have hYre : (Y_φ (η : ℂ)).re = @inner ℝ B _ φ (F.trace v) := rfl
    have hYpos : 0 < (Y_φ (η : ℂ)).re := hpos (η : ℂ) (by simpa using hη)
    have henergy : (1 / η) * F.aForm v v + η * F.mForm v v = (Y_φ (η : ℂ)).re := by
      rw [hYre]
      exact hv v
    have htrace : ‖F.trace v‖ ^ 2 ≤ F.C_D * (Y_φ (η : ℂ)).re := by
      have h1 := F.htrace_mult η⁻¹ v (inv_pos.2 hη) (inv_le_one_of_one_le₀ hη1)
      rw [inv_inv, ← one_div, henergy] at h1
      exact h1
    have hcs : (Y_φ (η : ℂ)).re ≤ ‖φ‖ * ‖F.trace v‖ := by
      rw [hYre]
      exact real_inner_le_norm φ (F.trace v)
    have hsq : ((Y_φ (η : ℂ)).re) ^ 2 ≤ (‖φ‖ * ‖F.trace v‖) ^ 2 :=
      pow_le_pow_left₀ hYpos.le hcs 2
    have hsq2 : ((Y_φ (η : ℂ)).re) ^ 2 ≤ F.C_D * ‖φ‖ ^ 2 * (Y_φ (η : ℂ)).re := by
      calc ((Y_φ (η : ℂ)).re) ^ 2
          ≤ ‖φ‖ ^ 2 * ‖F.trace v‖ ^ 2 := by rw [mul_pow] at hsq; exact hsq
        _ ≤ ‖φ‖ ^ 2 * (F.C_D * (Y_φ (η : ℂ)).re) :=
            mul_le_mul_of_nonneg_left htrace (sq_nonneg _)
        _ = F.C_D * ‖φ‖ ^ 2 * (Y_φ (η : ℂ)).re := by ring
    nlinarith [hsq2, hYpos]
  -- Herglotz–Poisson measure representation on ℝ
  have hmeasure : ∃ μ_φ : Measure ℝ,
      Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ_φ ∧
      ∀ η : ℝ, 0 < η →
        (Y_φ (η : ℂ)).re = (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) ∂μ_φ := by
    have hslope : Tendsto (fun η : ℝ => (Y_φ (η : ℂ)).re / η) atTop (𝓝 0) := by
      have hupper : Tendsto (fun η : ℝ => (F.C_D * ‖φ‖ ^ 2) * η⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (F.C_D * ‖φ‖ ^ 2)
      refine squeeze_zero' ?_ ?_ hupper
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη1
        have hη : 0 < η := lt_of_lt_of_le zero_lt_one hη1
        exact div_nonneg (hpos (η : ℂ) (by simpa using hη)).le hη.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη1
        have hη : 0 < η := lt_of_lt_of_le zero_lt_one hη1
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hbound η hη1) (inv_nonneg.2 hη.le)
    obtain ⟨μ, hint, hrep⟩ := herglotz_halfPlane_measure hholo
      (fun s hs => (hpos s hs).le) hslope
    refine ⟨μ, hint, fun η hη => ?_⟩
    have h0 := hrep η 0 hη
    have e1 : (η : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = (η : ℂ) := by simp
    have e2 : ∀ ω : ℝ, (0 - ω) ^ 2 = ω ^ 2 := fun ω => by ring
    rw [e1] at h0
    simp only [e2] at h0
    exact h0
  -- Real-axis variational maximum characterization
  have hvar : ∀ η : ℝ, 0 < η →
      (∀ v : V, footprintObjective F φ η v ≤ (Y_φ (η : ℂ)).re) ∧
      (∃ v_η : V, IsRealFootprintSol F φ η v_η ∧
        footprintObjective F φ η v_η = (Y_φ (η : ℂ)).re) := by
    intro η hη
    set v_η := (complexSol F φ (η : ℂ)).ofLp.1
    have hv_η : IsRealFootprintSol F φ η v_η := (hreal_sol η hη).2
    have hYre : (Y_φ (η : ℂ)).re = @inner ℝ B _ φ (F.trace v_η) := rfl
    have hattain : footprintObjective F φ η v_η = (Y_φ (η : ℂ)).re := by
      unfold footprintObjective
      have h1 := hv_η v_η
      linarith
    refine ⟨fun v => ?_, ⟨v_η, hv_η, hattain⟩⟩
    set e := v - v_η
    have hv_eq : v = v_η + e := by simp [e]
    have ha_exp : F.aForm v v = F.aForm v_η v_η + 2 * F.aForm v_η e + F.aForm e e := by
      rw [hv_eq]
      simp only [map_add, clm_add_apply, F.ha_symm e v_η]
      ring
    have hm_exp : F.mForm v v = F.mForm v_η v_η + 2 * F.mForm v_η e + F.mForm e e := by
      rw [hv_eq]
      simp only [map_add, clm_add_apply, F.hm_symm e v_η]
      ring
    have htr_exp : @inner ℝ B _ φ (F.trace v) =
        @inner ℝ B _ φ (F.trace v_η) + @inner ℝ B _ φ (F.trace e) := by
      rw [hv_eq, map_add, inner_add_right]
    have hweak_e := hv_η e
    have hweak_v := hv_η v_η
    have hdiff : (Y_φ (η : ℂ)).re - footprintObjective F φ η v =
        (1 / η) * F.aForm e e + η * F.mForm e e := by
      unfold footprintObjective
      rw [hYre, ha_exp, hm_exp, htr_exp]
      linarith
    have hnonneg : 0 ≤ (1 / η) * F.aForm e e + η * F.mForm e e :=
      add_nonneg (mul_nonneg (one_div_nonneg.2 hη.le) (F.ha_nonneg e))
        (mul_nonneg hη.le (F.hm_nonneg e))
    linarith
  exact ⟨Y_φ, huniq, hholo, hpos, him_zero, hbound, hmeasure, hvar⟩

/-- **Theorem 5(c) (Half-line `[0, ∞)` Herglotz–Poisson measure normalization `(2/π)`):**
Any positive Borel measure `μ_φ` on `ℝ` representing `Y_φ(η) = (1/π) ∫_ℝ (η / (η² + ω²)) dμ_φ`
folds by `ω ↦ |ω|` to a positive Borel measure `ν_φ` on `[0, ∞)` with
`Y_φ(η) = (2/π) ∫_{[0, ∞)} (η / (η² + ω²)) dν_φ` and `∫_{[0, ∞)} (1 + ω²)⁻¹ dν_φ < ∞`. -/
theorem theorem_3d_part_c_halfline_measure {Y_re : ℝ → ℝ} {μ_φ : Measure ℝ}
    (hint : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) μ_φ)
    (hrep : ∀ η : ℝ, 0 < η →
      Y_re η = (1 / Real.pi) * ∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) ∂μ_φ) :
    ∃ ν_φ : Measure ℝ,
      IntegrableOn (fun ω : ℝ => (1 + ω ^ 2)⁻¹) (Ici (0 : ℝ)) ν_φ ∧
      ∀ η : ℝ, 0 < η →
        Y_re η = (2 / Real.pi) * ∫ ω in Ici (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) ∂ν_φ := by
  let ν_φ : Measure ℝ := (ENNReal.ofReal (1 / 2)) • Measure.map (fun ω : ℝ => |ω|) μ_φ
  have habs_meas : Measurable (fun ω : ℝ => |ω|) := continuous_abs.measurable
  have hmap_res : (Measure.map (fun ω : ℝ => |ω|) μ_φ).restrict (Ici (0 : ℝ)) =
      Measure.map (fun ω : ℝ => |ω|) μ_φ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact (ae_map_iff habs_meas.aemeasurable measurableSet_Ici).2
      (Eventually.of_forall fun ω => abs_nonneg ω)
  have hres : ν_φ.restrict (Ici (0 : ℝ)) = ν_φ := by
    dsimp only [ν_φ]
    rw [Measure.restrict_smul, hmap_res]
  refine ⟨ν_φ, ?_, ?_⟩
  · show Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) (ν_φ.restrict (Ici (0 : ℝ)))
    rw [hres]
    dsimp only [ν_φ]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    have hf_meas : Measurable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) := by fun_prop
    refine (integrable_map_measure hf_meas.aestronglyMeasurable habs_meas.aemeasurable).2 ?_
    exact hint.congr (Eventually.of_forall fun ω => by simp [sq_abs])
  · intro η hη
    have hK_meas : Measurable (fun ω : ℝ => η / (η ^ 2 + ω ^ 2)) := by fun_prop
    show Y_re η = (2 / Real.pi) * ∫ ω, (η / (η ^ 2 + ω ^ 2)) ∂(ν_φ.restrict (Ici (0 : ℝ)))
    rw [hres]
    dsimp only [ν_φ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_map habs_meas.aemeasurable hK_meas.aestronglyMeasurable]
    simp only [sq_abs]
    rw [hrep η hη]
    ring

/-- **Theorem 5(c) (Material monotonicity in `(κ, ρ)` on a fixed domain):**
If `F₁, F₂` share the same trace operator and satisfy `a₁ ≤ a₂` and `m₁ ≤ m₂` pointwise on `V`,
then for every `η > 0` and any real weak solutions `v₁, v₂` of `F₁, F₂`,
`⟨φ, γ v₂⟩ ≤ ⟨φ, γ v₁⟩`. -/
theorem theorem_3d_part_c_monotone {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F₁ F₂ : FootprintResolventSpace V B) (φ : B)
    (htrace : F₁.trace = F₂.trace)
    (ha_le : ∀ v : V, F₁.aForm v v ≤ F₂.aForm v v)
    (hm_le : ∀ v : V, F₁.mForm v v ≤ F₂.mForm v v)
    {η : ℝ} (hη : 0 < η) {v₁ v₂ : V}
    (hv₁ : IsRealFootprintSol F₁ φ η v₁) (hv₂ : IsRealFootprintSol F₂ φ η v₂) :
    @inner ℝ B _ φ (F₂.trace v₂) ≤ @inner ℝ B _ φ (F₁.trace v₁) := by
  have hobj₂ : footprintObjective F₂ φ η v₂ = @inner ℝ B _ φ (F₂.trace v₂) := by
    unfold footprintObjective
    linarith [hv₂ v₂]
  have hobj₁_le : footprintObjective F₂ φ η v₂ ≤ footprintObjective F₁ φ η v₂ := by
    unfold footprintObjective
    rw [htrace]
    have h1 : (1 / η) * F₁.aForm v₂ v₂ ≤ (1 / η) * F₂.aForm v₂ v₂ :=
      mul_le_mul_of_nonneg_left (ha_le v₂) (one_div_nonneg.2 hη.le)
    have h2 : η * F₁.mForm v₂ v₂ ≤ η * F₂.mForm v₂ v₂ :=
      mul_le_mul_of_nonneg_left (hm_le v₂) hη.le
    linarith
  have hmax₁ : footprintObjective F₁ φ η v₂ ≤ @inner ℝ B _ φ (F₁.trace v₁) := by
    set e := v₂ - v₁
    have hv_eq : v₂ = v₁ + e := by simp [e]
    have ha_exp : F₁.aForm v₂ v₂ = F₁.aForm v₁ v₁ + 2 * F₁.aForm v₁ e + F₁.aForm e e := by
      rw [hv_eq]
      simp only [map_add, clm_add_apply, F₁.ha_symm e v₁]
      ring
    have hm_exp : F₁.mForm v₂ v₂ = F₁.mForm v₁ v₁ + 2 * F₁.mForm v₁ e + F₁.mForm e e := by
      rw [hv_eq]
      simp only [map_add, clm_add_apply, F₁.hm_symm e v₁]
      ring
    have htr_exp : @inner ℝ B _ φ (F₁.trace v₂) =
        @inner ℝ B _ φ (F₁.trace v₁) + @inner ℝ B _ φ (F₁.trace e) := by
      rw [hv_eq, map_add, inner_add_right]
    have hnonneg : 0 ≤ (1 / η) * F₁.aForm e e + η * F₁.mForm e e :=
      add_nonneg (mul_nonneg (one_div_nonneg.2 hη.le) (F₁.ha_nonneg e))
        (mul_nonneg hη.le (F₁.hm_nonneg e))
    unfold footprintObjective
    rw [ha_exp, hm_exp, htr_exp]
    linarith [hv₁ v₁, hv₁ e, hnonneg]
  linarith

/-- **Theorem 5(c) (Body-wave spectral lower bound (2.33)):**
Given the spectral decomposition `dμ_φ = dμ_φ^{body} + dμ_φ^{other}` with nonnegative `μ_other`
and body-wave density `f_body(ω) ≥ 0`, `Y_φ(η) ≥ (2/π) ∫_0^∞ (η / (η² + ω²)) f_body(ω) dω`. -/
theorem theorem_3d_part_c_body_lower {Y_η : ℝ} {μ_other : Measure ℝ} {f_body : ℝ → ℝ}
    {η : ℝ} (hη : 0 < η)
    (_hf_nonneg : ∀ ω : ℝ, 0 ≤ f_body ω)
    (_hf_int : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * f_body ω) (Ioi (0 : ℝ)) volume)
    (_hother_int : IntegrableOn (fun ω : ℝ => η / (η ^ 2 + ω ^ 2)) (Ici (0 : ℝ)) μ_other)
    (hdecomp : Y_η =
      (2 / Real.pi) * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_body ω) +
      (2 / Real.pi) * (∫ ω in Ici (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) ∂μ_other)) :
    (2 / Real.pi) * (∫ ω in Ioi (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) * f_body ω) ≤ Y_η := by
  have hnonneg : 0 ≤ (2 / Real.pi) * (∫ ω in Ici (0 : ℝ), (η / (η ^ 2 + ω ^ 2)) ∂μ_other) :=
    mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
      (integral_nonneg fun ω => div_nonneg hη.le (by positivity))
  linarith

/-- Concrete witness (`V = B = ℝ`, `a(u,v) = κ u v`, `m(u,v) = ρ u v`, `trace = id`, `φ = 1`)
showing all hypotheses of `FootprintResolventSpace` hold simultaneously. -/
theorem witness_footprint_space {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ F : FootprintResolventSpace ℝ ℝ, F.κ_min = min κ ρ ∧ F.ρ_min = ρ := by
  let aF : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := κ • ContinuousLinearMap.mul ℝ ℝ
  let mF : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ρ • ContinuousLinearMap.mul ℝ ℝ
  have haF : ∀ u v : ℝ, aF u v = κ * (u * v) := fun _ _ => rfl
  have hmF : ∀ u v : ℝ, mF u v = ρ * (u * v) := fun _ _ => rfl
  have hmin : 0 < min κ ρ := lt_min hκ hρ
  let F : FootprintResolventSpace ℝ ℝ := {
    aForm := aF
    mForm := mF
    ha_symm := fun u v => by rw [haF, haF]; ring
    hm_symm := fun u v => by rw [hmF, hmF]; ring
    ha_nonneg := fun u => by rw [haF]; nlinarith [sq_nonneg u]
    hm_nonneg := fun u => by rw [hmF]; nlinarith [sq_nonneg u]
    κ_min := min κ ρ
    ρ_min := ρ
    hκ_min := hmin
    hρ_min := hρ
    hcoerc := fun u => by
      rw [haF, hmF, Real.norm_eq_abs, sq_abs]
      have h1 : min κ ρ ≤ κ := min_le_left κ ρ
      have h2 : min κ ρ ≤ ρ := min_le_right κ ρ
      nlinarith [sq_nonneg u]
    trace := ContinuousLinearMap.id ℝ ℝ
    htrace_dense := Function.Surjective.denseRange Function.surjective_id
    C_D := (min κ ρ)⁻¹
    hC_D := inv_pos.2 hmin
    htrace_mult := fun ε u hε hε1 => by
      rw [ContinuousLinearMap.id_apply, haF, hmF, Real.norm_eq_abs, sq_abs]
      have h1 : min κ ρ ≤ κ := min_le_left κ ρ
      have h2 : min κ ρ ≤ ρ := min_le_right κ ρ
      have hε_inv : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.2 hε1
      have hsum : min κ ρ ≤ ε * κ + ε⁻¹ * ρ := by
        calc min κ ρ = 1 * min κ ρ := (one_mul _).symm
          _ ≤ ε⁻¹ * min κ ρ := mul_le_mul_of_nonneg_right hε_inv hmin.le
          _ ≤ ε⁻¹ * ρ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hε.le)
          _ ≤ ε * κ + ε⁻¹ * ρ := by nlinarith [mul_pos hε hκ]
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      calc u ^ 2 = (min κ ρ)⁻¹ * (min κ ρ * u ^ 2) := by field_simp [hmin.ne']
        _ ≤ (min κ ρ)⁻¹ * ((ε * κ + ε⁻¹ * ρ) * u ^ 2) := by
            gcongr
        _ = (min κ ρ)⁻¹ * (ε * (κ * (u * u)) + ε⁻¹ * (ρ * (u * u))) := by ring
  }
  exact ⟨F, rfl, rfl⟩

end WaveAmp
