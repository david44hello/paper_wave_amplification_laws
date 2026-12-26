-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.CaratheodoryODE
public import WaveAmp.Core.HerglotzPoisson
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Theorem 1(a)–(b): 1D Finite-Bandwidth Law and Two-Sided Riccati / Dirichlet–Thomson Bounds

Proves parts (a) and (b) of Theorem 1 (`thm:scalar1d`):
- (a) Holomorphicity of `Y(s)` and `A(s)` on a neighborhood of `overline(ℂ₊)`, strict passivity
  `Re Y(s) > 0` on `ℂ₊`, pointwise reciprocity–flux identity `|A(ω)|² = Z_b Re Y(-iω)`, and
  the exact finite-bandwidth Lorentzian average `lorentzAvg η (|A|²) = Z_b Re Y(η) = Z_b / Z_eff(η)`.
- (b) Exact Riccati / Dirichlet–Thomson deficit identities and two-sided harmonic/arithmetic
  bounds `⟨1/Z⟩_η⁻¹ ≤ Z_eff(η) ≤ ⟨Z⟩_η`, with equality in either for a single `η > 0` iff
  `Z(τ) = Z_b` a.e. on `[0, ∞)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology

namespace WaveAmp

/-! ### Clipping: a profile whose bounds hold at every depth -/

/-- Same data as `P`, but the bounds `Z_min ≤ Z ≤ Z_max` hold everywhere, not only a.e. -/
private noncomputable def clipProfile (P : ImpedanceProfile1D) : ImpedanceProfile1D where
  T := P.T
  hT := P.hT
  Z := fun τ => max P.Z_min (min P.Z_max (P.Z τ))
  Z_min := P.Z_min
  Z_max := P.Z_max
  Z_b := P.Z_b
  hZ_min := P.hZ_min
  hZ_meas := Measurable.max measurable_const (Measurable.min measurable_const P.hZ_meas)
  hZ_bounds := Filter.Eventually.of_forall fun _ =>
    ⟨le_max_left _ _, max_le (P.hZ_b.1.trans P.hZ_b.2) (min_le_left _ _)⟩
  hZ_base := fun τ hτ => by
    rw [P.hZ_base τ hτ, min_eq_right P.hZ_b.2, max_eq_right P.hZ_b.1]
  hZ_b := P.hZ_b

private theorem clip_bounds (P : ImpedanceProfile1D) (τ : ℝ) :
    (clipProfile P).Z_min ≤ (clipProfile P).Z τ ∧
      (clipProfile P).Z τ ≤ (clipProfile P).Z_max :=
  ⟨le_max_left _ _, max_le (P.hZ_b.1.trans P.hZ_b.2) (min_le_left _ _)⟩

private theorem clip_Z_eq (P : ImpedanceProfile1D) {τ : ℝ}
    (h : P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) : (clipProfile P).Z τ = P.Z τ := by
  change max P.Z_min (min P.Z_max (P.Z τ)) = P.Z τ
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem Zb_pos (P : ImpedanceProfile1D) : 0 < P.Z_b :=
  lt_of_lt_of_le P.hZ_min P.hZ_b.1

private theorem Zmax_pos (P : ImpedanceProfile1D) : 0 < P.Z_max :=
  lt_of_lt_of_le (Zb_pos P) P.hZ_b.2

/-! ### Entries, measurability and bounds of the coefficient matrix -/

private theorem mat00 (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) :
    scalar1DMatrix P s τ 0 0 = 0 := by simp [scalar1DMatrix]

private theorem mat01 (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) :
    scalar1DMatrix P s τ 0 1 = -(s / (P.Z τ : ℂ)) := by simp [scalar1DMatrix]

private theorem mat10 (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) :
    scalar1DMatrix P s τ 1 0 = -(s * (P.Z τ : ℂ)) := by simp [scalar1DMatrix]

private theorem mat11 (P : ImpedanceProfile1D) (s : ℂ) (τ : ℝ) :
    scalar1DMatrix P s τ 1 1 = 0 := by simp [scalar1DMatrix]

private theorem mat_meas (P : ImpedanceProfile1D) (s : ℂ) :
    ∀ i j : Fin 2, Measurable (fun τ => scalar1DMatrix P s τ i j) := by
  have h : Measurable (fun τ => (P.Z τ : ℂ)) := Complex.measurable_ofReal.comp P.hZ_meas
  have h01 : Measurable (fun τ => -(s / (P.Z τ : ℂ))) := (h.const_div s).neg
  have h10 : Measurable (fun τ => -(s * (P.Z τ : ℂ))) := (h.const_mul s).neg
  simp only [Fin.forall_fin_two, mat00, mat01, mat10, mat11]
  exact ⟨⟨measurable_const, h01⟩, h10, measurable_const⟩

/-- Bound for the entries of the coefficient matrix when `‖s‖ ≤ S`. -/
private noncomputable def matBd (P : ImpedanceProfile1D) (S : ℝ) : ℝ :=
  S / P.Z_min + S * P.Z_max

private theorem matBd_nonneg (P : ImpedanceProfile1D) {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ matBd P S :=
  add_nonneg (div_nonneg hS P.hZ_min.le) (mul_nonneg hS (Zmax_pos P).le)

private theorem mat_bound (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (τ : ℝ) :
    ∀ i j : Fin 2, ‖scalar1DMatrix P s τ i j‖ ≤ matBd P S := by
  have hS : 0 ≤ S := (norm_nonneg s).trans hs
  have hz : 0 < P.Z τ := lt_of_lt_of_le P.hZ_min (hb τ).1
  have hn : ‖(P.Z τ : ℂ)‖ = P.Z τ := Complex.norm_of_nonneg hz.le
  have ha : 0 ≤ S / P.Z_min := div_nonneg hS P.hZ_min.le
  have hc : 0 ≤ S * P.Z_max := mul_nonneg hS (Zmax_pos P).le
  have h01 : ‖-(s / (P.Z τ : ℂ))‖ ≤ matBd P S := by
    rw [norm_neg, norm_div, hn]
    have h1 : ‖s‖ / P.Z τ ≤ S / P.Z τ := div_le_div_of_nonneg_right hs hz.le
    have h2 : S / P.Z τ ≤ S / P.Z_min := div_le_div_of_nonneg_left hS P.hZ_min (hb τ).1
    unfold matBd
    linarith
  have h10 : ‖-(s * (P.Z τ : ℂ))‖ ≤ matBd P S := by
    rw [norm_neg, norm_mul, hn]
    have h1 : ‖s‖ * P.Z τ ≤ S * P.Z_max := mul_le_mul hs (hb τ).2 hz.le hS
    unfold matBd
    linarith
  have h0 : ‖(0 : ℂ)‖ ≤ matBd P S := by
    rw [norm_zero]
    exact matBd_nonneg P hS
  simp only [Fin.forall_fin_two, mat00, mat01, mat10, mat11]
  exact ⟨⟨h0, h01⟩, h10, h0⟩

/-! ### The fundamental matrix depends only on the a.e. class of the coefficients -/

private theorem pbTerm_congr {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ᵐ u ∂(volume : Measure ℝ), 0 ≤ u → A u = B u) (n : ℕ) :
    ∀ τ : ℝ, 0 ≤ τ → peanoBakerTerm A n τ = peanoBakerTerm B n τ := by
  induction n with
  | zero =>
    intro τ _
    simp only [peanoBakerTerm]
  | succ n ih =>
    intro τ hτ
    ext i j
    simp only [peanoBakerTerm, Matrix.of_apply]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h] with u hu hmem
    have h0 : 0 ≤ u := by
      rw [uIoc_of_le hτ] at hmem
      exact hmem.1.le
    rw [hu h0, ih u h0]

private theorem pb_congr {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ᵐ u ∂(volume : Measure ℝ), 0 ≤ u → A u = B u) {τ : ℝ} (hτ : 0 ≤ τ) :
    peanoBaker A τ = peanoBaker B τ := by
  ext i j
  simp only [peanoBaker, Matrix.of_apply]
  exact tsum_congr fun n => by rw [pbTerm_congr h n τ hτ]

private theorem fund_congr (P : ImpedanceProfile1D) (s : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    scalar1DFundMat P s τ = scalar1DFundMat (clipProfile P) s τ := by
  have h := (ae_restrict_iff' measurableSet_Ici).mp P.hZ_bounds
  refine pb_congr ?_ hτ
  filter_upwards [h] with u hu h0
  have he := clip_Z_eq P (hu h0)
  simp only [scalar1DMatrix, he]

private theorem denom_congr (P : ImpedanceProfile1D) (s : ℂ) :
    scalar1DDenom P s = scalar1DDenom (clipProfile P) s := by
  have h := fund_congr P s P.hT.le
  change (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 0 - scalar1DFundMat P s P.T 1 0 =
    (P.Z_b : ℂ) * scalar1DFundMat (clipProfile P) s P.T 0 0 -
      scalar1DFundMat (clipProfile P) s P.T 1 0
  rw [h]

private theorem mob_congr (P : ImpedanceProfile1D) (s : ℂ) :
    scalar1DMobility P s = scalar1DMobility (clipProfile P) s := by
  have h := fund_congr P s P.hT.le
  change (scalar1DFundMat P s P.T 1 1 - (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 1) /
      scalar1DDenom P s =
    (scalar1DFundMat (clipProfile P) s P.T 1 1 -
      (P.Z_b : ℂ) * scalar1DFundMat (clipProfile P) s P.T 0 1) /
      scalar1DDenom (clipProfile P) s
  rw [h, denom_congr P s]

private theorem amp_congr (P : ImpedanceProfile1D) (s : ℂ) :
    scalar1DAmp P s = scalar1DAmp (clipProfile P) s := by
  change (P.Z_b : ℂ) / scalar1DDenom P s = (P.Z_b : ℂ) / scalar1DDenom (clipProfile P) s
  rw [denom_congr P s]

/-! ### Basic facts on the fundamental matrix (bounded profile) -/

private theorem fund_ode (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (s : ℂ) :
    (∀ i j : Fin 2, AbsolutelyContinuousOnInterval
      (fun τ => scalar1DFundMat P s τ i j) 0 P.T) ∧
    (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T), ∀ i j : Fin 2,
      HasDerivAt (fun t => scalar1DFundMat P s t i j)
        ((scalar1DMatrix P s τ * scalar1DFundMat P s τ) i j) τ) := by
  have h := peanoBaker_solves_ode P.hT.le (matBd_nonneg P (norm_nonneg s)) (mat_meas P s)
    (fun τ _ => mat_bound P hb le_rfl τ)
  exact ⟨h.2.2.1, h.2.2.2⟩

private theorem fund_zero (P : ImpedanceProfile1D) (s : ℂ) :
    scalar1DFundMat P s 0 = 1 := peanoBaker_zero _

private theorem fund_det (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (s : ℂ) :
    scalar1DFundMat P s P.T 0 0 * scalar1DFundMat P s P.T 1 1 -
      scalar1DFundMat P s P.T 0 1 * scalar1DFundMat P s P.T 1 0 = 1 := by
  have h := peanoBaker_det_eq_one_two P.hT.le (matBd_nonneg P (norm_nonneg s)) (mat_meas P s)
    (fun τ _ => mat_bound P hb le_rfl τ)
    (fun τ _ => by rw [mat00, mat11, add_zero]) (right_mem_Icc.mpr P.hT.le)
  rw [Matrix.det_fin_two] at h
  exact h

private theorem fund_conj (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (s : ℂ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) P.T) (i j : Fin 2) :
    scalar1DFundMat P (starRingEnd ℂ s) τ i j = starRingEnd ℂ (scalar1DFundMat P s τ i j) := by
  refine peanoBaker_conj P.hT.le (matBd_nonneg P (norm_nonneg s)) (mat_meas P s)
    (fun τ _ => mat_bound P hb le_rfl τ) (fun u _ => ?_) hτ i j
  simp only [Fin.forall_fin_two, mat00, mat01, mat10, mat11, map_neg, map_div₀, map_mul,
    map_zero, Complex.conj_ofReal, and_self]

private theorem mob_conj (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (s : ℂ) :
    scalar1DMobility P (starRingEnd ℂ s) = starRingEnd ℂ (scalar1DMobility P s) := by
  have h := fund_conj P hb s (right_mem_Icc.mpr P.hT.le)
  simp only [scalar1DMobility, scalar1DDenom, h, map_div₀, map_sub, map_mul,
    Complex.conj_ofReal]

/-- Linear combinations of the columns solve the system. -/
private theorem sol_comb (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (s a b : ℂ) :
    IsScalar1DSol P s
      (fun τ => a * scalar1DFundMat P s τ 0 0 + b * scalar1DFundMat P s τ 0 1)
      (fun τ => a * scalar1DFundMat P s τ 1 0 + b * scalar1DFundMat P s τ 1 1) := by
  obtain ⟨hac, hd⟩ := fund_ode P hb s
  refine ⟨((hac 0 0).const_smul a).add ((hac 0 1).const_smul b),
    ((hac 1 0).const_smul a).add ((hac 1 1).const_smul b), ?_⟩
  filter_upwards [hd] with τ h
  constructor
  · refine (((h 0 0).const_mul a).add ((h 0 1).const_mul b)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mat00, mat01]
    ring
  · refine (((h 1 0).const_mul a).add ((h 1 1).const_mul b)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mat10, mat11]
    ring

/-! ### The energy identity -/

private theorem ac_re {g : ℝ → ℂ} {a b : ℝ} (h : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun τ => (g τ).re) a b := by
  have h1 := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval h
  simpa only [Function.comp_def, Complex.reCLM_apply] using h1

private theorem ac_im {g : ℝ → ℂ} {a b : ℝ} (h : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun τ => (g τ).im) a b := by
  have h1 := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval h
  simpa only [Function.comp_def, Complex.imCLM_apply] using h1

private theorem hasDerivAt_re' {g : ℝ → ℂ} {g' : ℂ} {τ : ℝ} (h : HasDerivAt g g' τ) :
    HasDerivAt (fun t => (g t).re) g'.re τ := by
  have h1 := (Complex.reCLM.hasFDerivAt (x := g τ)).comp_hasDerivAt τ h
  simpa only [Function.comp_def, Complex.reCLM_apply] using h1

private theorem hasDerivAt_im' {g : ℝ → ℂ} {g' : ℂ} {τ : ℝ} (h : HasDerivAt g g' τ) :
    HasDerivAt (fun t => (g t).im) g'.im τ := by
  have h1 := (Complex.imCLM.hasFDerivAt (x := g τ)).comp_hasDerivAt τ h
  simpa only [Function.comp_def, Complex.imCLM_apply] using h1

/-- `Re (conj v * f)`. -/
private noncomputable def enr (v f : ℝ → ℂ) (τ : ℝ) : ℝ :=
  (v τ).re * (f τ).re + (v τ).im * (f τ).im

private theorem enr_deriv_alg (s v f : ℂ) (z : ℝ) :
    ((-(s / (z : ℂ)) * f).re * f.re + v.re * (-(s * (z : ℂ)) * v).re) +
      ((-(s / (z : ℂ)) * f).im * f.im + v.im * (-(s * (z : ℂ)) * v).im) =
    -(s.re * (z * (v.re ^ 2 + v.im ^ 2) + (f.re ^ 2 + f.im ^ 2) / z)) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem enr_ode (P : ImpedanceProfile1D) {s : ℂ} {v f : ℝ → ℂ}
    (h : IsScalar1DSol P s v f) :
    AbsolutelyContinuousOnInterval (enr v f) 0 P.T ∧
    ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T), HasDerivAt (enr v f)
      (-(s.re * (P.Z τ * ((v τ).re ^ 2 + (v τ).im ^ 2) +
        ((f τ).re ^ 2 + (f τ).im ^ 2) / P.Z τ))) τ := by
  obtain ⟨hv, hf, hd⟩ := h
  refine ⟨((ac_re hv).mul (ac_re hf)).add ((ac_im hv).mul (ac_im hf)), ?_⟩
  filter_upwards [hd] with τ hτ
  have h1 := ((hasDerivAt_re' hτ.1).mul (hasDerivAt_re' hτ.2)).add
    ((hasDerivAt_im' hτ.1).mul (hasDerivAt_im' hτ.2))
  exact h1.congr_deriv (enr_deriv_alg s (v τ) (f τ) (P.Z τ))

/-- An absolutely continuous function with nonpositive a.e. derivative decreases. -/
private theorem ac_antitone {g g' : ℝ → ℝ} {T a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (hd : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt g (g' τ) τ)
    (hs : ∀ τ, g' τ ≤ 0) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) : g b ≤ g a := by
  have hsub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha hbT
  have hg' : AbsolutelyContinuousOnInterval g a b := by
    refine hg.mono ?_
    rw [uIcc_of_le hab, uIcc_of_le ((ha.trans hab).trans hbT)]
    exact hsub
  have h1 : 0 ≤ ∫ x in a..b, -(deriv g x) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hd] with x hx
    change (0 : ℝ) ≤ -(deriv g x)
    rw [hx.deriv]
    linarith [hs x]
  rw [intervalIntegral.integral_neg, hg'.integral_deriv_eq_sub] at h1
  linarith

private theorem enr_antitone (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) {v f : ℝ → ℂ}
    (h : IsScalar1DSol P s v f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ P.T) :
    enr v f b ≤ enr v f a := by
  obtain ⟨h1, h2⟩ := enr_ode P h
  refine ac_antitone h1 h2 (fun τ => ?_) ha hab hbT
  have hz : 0 < P.Z τ := lt_of_lt_of_le P.hZ_min (hb τ).1
  have h3 : 0 ≤ P.Z τ * ((v τ).re ^ 2 + (v τ).im ^ 2) +
      ((f τ).re ^ 2 + (f τ).im ^ 2) / P.Z τ := by positivity
  exact neg_nonpos.mpr (mul_nonneg hs h3)

private theorem enr_const (P : ImpedanceProfile1D) {s : ℂ} (hs : s.re = 0) {v f : ℝ → ℂ}
    (h : IsScalar1DSol P s v f) : enr v f 0 ≤ enr v f P.T := by
  obtain ⟨h1, h2⟩ := enr_ode P h
  have h2' : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
      HasDerivAt (fun t => -(enr v f t)) (0 : ℝ) τ := by
    filter_upwards [h2] with τ hτ
    refine hτ.neg.congr_deriv ?_
    rw [hs, zero_mul, neg_zero, neg_zero]
  have h3 : -(enr v f P.T) ≤ -(enr v f 0) :=
    ac_antitone (g := fun t => -(enr v f t)) (g' := fun _ => 0) h1.neg h2'
      (fun _ => le_rfl) le_rfl P.hT.le le_rfl
  linarith

/-! ### Nonvanishing of the denominator -/

private theorem denom_ne_aux (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) :
    scalar1DDenom P s ≠ 0 := by
  intro h0
  have hc : scalar1DFundMat P s P.T 1 0 = (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 0 :=
    (sub_eq_zero.mp h0).symm
  have hdet := fund_det P hb s
  have hE := enr_antitone P hb hs (sol_comb P hb s 1 0) le_rfl P.hT.le le_rfl
  have hE0 : enr (fun τ => 1 * scalar1DFundMat P s τ 0 0 + 0 * scalar1DFundMat P s τ 0 1)
      (fun τ => 1 * scalar1DFundMat P s τ 1 0 + 0 * scalar1DFundMat P s τ 1 1) 0 = 0 := by
    simp [enr, fund_zero]
  have hET : enr (fun τ => 1 * scalar1DFundMat P s τ 0 0 + 0 * scalar1DFundMat P s τ 0 1)
      (fun τ => 1 * scalar1DFundMat P s τ 1 0 + 0 * scalar1DFundMat P s τ 1 1) P.T =
      P.Z_b * ((scalar1DFundMat P s P.T 0 0).re ^ 2 +
        (scalar1DFundMat P s P.T 0 0).im ^ 2) := by
    simp only [enr, hc, one_mul, zero_mul, add_zero, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    ring
  rw [hE0, hET] at hE
  generalize scalar1DFundMat P s P.T 0 0 = x at hE hc hdet
  have hS : x.re ^ 2 + x.im ^ 2 ≤ 0 := by
    by_contra hcon
    have h1 := mul_pos (Zb_pos P) (not_le.mp hcon)
    linarith
  have hre2 : x.re ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x.im]) (sq_nonneg x.re)
  have him2 : x.im ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg x.re]) (sq_nonneg x.im)
  have hre : x.re = 0 := (pow_eq_zero_iff two_ne_zero).mp hre2
  have him : x.im = 0 := (pow_eq_zero_iff two_ne_zero).mp him2
  have hx : x = 0 := Complex.ext hre him
  rw [hc, hx, zero_mul, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

/-! ### The forced solution -/

private theorem forced_alg (z a b c d D : ℂ) (hD : D ≠ 0) (hDe : D = z * a - c)
    (hdet : a * d - b * c = 1) :
    (d - z * b) / D * a + 1 * b = 1 / D ∧ (d - z * b) / D * c + 1 * d = z * (1 / D) := by
  have hi : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  simp only [div_eq_mul_inv]
  generalize D⁻¹ = e at hi ⊢
  constructor
  · linear_combination e * hdet + e * b * hDe - b * hi
  · linear_combination z * e * hdet + e * d * hDe - d * hi

private theorem forced_end (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) :
    scalar1DMobility P s * scalar1DFundMat P s P.T 0 0 + 1 * scalar1DFundMat P s P.T 0 1 =
      1 / scalar1DDenom P s ∧
    scalar1DMobility P s * scalar1DFundMat P s P.T 1 0 + 1 * scalar1DFundMat P s P.T 1 1 =
      (P.Z_b : ℂ) * (1 / scalar1DDenom P s) := by
  have h := forced_alg (P.Z_b : ℂ) (scalar1DFundMat P s P.T 0 0) (scalar1DFundMat P s P.T 0 1)
    (scalar1DFundMat P s P.T 1 0) (scalar1DFundMat P s P.T 1 1) (scalar1DDenom P s)
    (denom_ne_aux P hb hs) rfl (fund_det P hb s)
  exact h

private theorem forced_enr_zero (P : ImpedanceProfile1D) (s : ℂ) :
    enr (fun τ => scalar1DMobility P s * scalar1DFundMat P s τ 0 0 +
        1 * scalar1DFundMat P s τ 0 1)
      (fun τ => scalar1DMobility P s * scalar1DFundMat P s τ 1 0 +
        1 * scalar1DFundMat P s τ 1 1) 0 = (scalar1DMobility P s).re := by
  simp [enr, fund_zero]

private theorem forced_enr_end (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) :
    enr (fun τ => scalar1DMobility P s * scalar1DFundMat P s τ 0 0 +
        1 * scalar1DFundMat P s τ 0 1)
      (fun τ => scalar1DMobility P s * scalar1DFundMat P s τ 1 0 +
        1 * scalar1DFundMat P s τ 1 1) P.T = P.Z_b * ‖1 / scalar1DDenom P s‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := forced_end P hb hs
  simp only [enr]
  rw [h1, h2, Complex.sq_norm, Complex.normSq_apply, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private theorem flux_pos (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) :
    0 < P.Z_b * ‖1 / scalar1DDenom P s‖ ^ 2 :=
  mul_pos (Zb_pos P)
    (pow_pos (norm_pos_iff.mpr (one_div_ne_zero (denom_ne_aux P hb hs))) 2)

private theorem mob_re_ge (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) :
    P.Z_b * ‖1 / scalar1DDenom P s‖ ^ 2 ≤ (scalar1DMobility P s).re := by
  have h := enr_antitone P hb hs (sol_comb P hb s (scalar1DMobility P s) 1) le_rfl P.hT.le
    le_rfl
  rw [forced_enr_zero P s, forced_enr_end P hb hs] at h
  exact h

private theorem mob_re_pos (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : 0 ≤ s.re) :
    0 < (scalar1DMobility P s).re :=
  lt_of_lt_of_le (flux_pos P hb hs) (mob_re_ge P hb hs)

private theorem mob_re_eq (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {s : ℂ} (hs : s.re = 0) :
    (scalar1DMobility P s).re = P.Z_b * ‖1 / scalar1DDenom P s‖ ^ 2 := by
  have h := enr_const P hs (sol_comb P hb s (scalar1DMobility P s) 1)
  rw [forced_enr_zero P s, forced_enr_end P hb hs.ge] at h
  exact le_antisymm h (mob_re_ge P hb hs.ge)

private theorem mob_im_real (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (η : ℝ) :
    (scalar1DMobility P (η : ℂ)).im = 0 := by
  have h := mob_conj P hb (η : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

private theorem fund_im_real (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (η : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) P.T) (i j : Fin 2) :
    (scalar1DFundMat P (η : ℂ) τ i j).im = 0 := by
  have h := fund_conj P hb (η : ℂ) hτ i j
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm
/-- The real forced solution for real `s = η > 0`. -/
private theorem real_sol (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η) :
    ∃ v f : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 P.T ∧
      AbsolutelyContinuousOnInterval f 0 P.T ∧
      (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
        HasDerivAt v (-(η / P.Z τ) * f τ) τ ∧ HasDerivAt f (-(η * P.Z τ) * v τ) τ) ∧
      v 0 = (scalar1DMobility P (η : ℂ)).re ∧ f 0 = 1 ∧ f P.T = P.Z_b * v P.T ∧
      ∀ τ ∈ Icc (0 : ℝ) P.T, 0 < v τ ∧ 0 < f τ := by
  have hs : 0 ≤ ((η : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact hη.le
  have hsol := sol_comb P hb (η : ℂ) (scalar1DMobility P (η : ℂ)) 1
  have hend := forced_end P hb hs
  have henE := forced_enr_end P hb hs
  have hflux := flux_pos P hb hs
  have hV0 : scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) 0 0 0 +
      1 * scalar1DFundMat P (η : ℂ) 0 0 1 = scalar1DMobility P (η : ℂ) := by
    simp [fund_zero]
  have hF0 : scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) 0 1 0 +
      1 * scalar1DFundMat P (η : ℂ) 0 1 1 = 1 := by
    simp [fund_zero]
  have hVim : ∀ τ ∈ Icc (0 : ℝ) P.T,
      (scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) τ 0 0 +
        1 * scalar1DFundMat P (η : ℂ) τ 0 1).im = 0 := by
    intro τ hτ
    have e1 := mob_im_real P hb η
    have e2 := fund_im_real P hb η hτ 0 0
    have e3 := fund_im_real P hb η hτ 0 1
    simp only [one_mul, Complex.add_im, Complex.mul_im, e1, e2, e3, mul_zero, zero_mul,
      add_zero]
  generalize hVd : (fun τ => scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) τ 0 0 +
    1 * scalar1DFundMat P (η : ℂ) τ 0 1) = V at hsol henE
  generalize hFd : (fun τ => scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) τ 1 0 +
    1 * scalar1DFundMat P (η : ℂ) τ 1 1) = F at hsol henE
  have hV : ∀ τ, V τ = scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) τ 0 0 +
      1 * scalar1DFundMat P (η : ℂ) τ 0 1 := fun τ => (congrFun hVd τ).symm
  have hF : ∀ τ, F τ = scalar1DMobility P (η : ℂ) * scalar1DFundMat P (η : ℂ) τ 1 0 +
      1 * scalar1DFundMat P (η : ℂ) τ 1 1 := fun τ => (congrFun hFd τ).symm
  have hprod : ∀ τ ∈ Icc (0 : ℝ) P.T, 0 < (V τ).re * (F τ).re := by
    intro τ hτ
    have h1 := enr_antitone P hb hs hsol hτ.1 hτ.2 le_rfl
    have him : (V τ).im = 0 := by
      rw [hV τ]
      exact hVim τ hτ
    have h2 : enr V F τ = (V τ).re * (F τ).re := by
      simp only [enr, him, zero_mul, add_zero]
    rw [henE, h2] at h1
    exact lt_of_lt_of_le hflux h1
  have hF0' : (F 0).re = 1 := by
    rw [hF 0, hF0, Complex.one_re]
  obtain ⟨hsV, hsF, hsd⟩ := hsol
  have hacF := ac_re hsF
  have hcont : ContinuousOn (fun τ => (F τ).re) (Icc (0 : ℝ) P.T) := by
    have h1 := hacF.continuousOn
    rwa [uIcc_of_le P.hT.le] at h1
  have hFpos : ∀ τ ∈ Icc (0 : ℝ) P.T, 0 < (F τ).re := by
    intro τ hτ
    by_contra hcon
    have hle : (F τ).re ≤ 0 := not_lt.mp hcon
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc le_rfl hτ.2
    have hiv := intermediate_value_Icc' hτ.1 (hcont.mono hsub)
    have hmem : (0 : ℝ) ∈ Icc ((fun τ => (F τ).re) τ) ((fun τ => (F τ).re) 0) := by
      refine ⟨hle, ?_⟩
      change (0 : ℝ) ≤ (F 0).re
      rw [hF0']
      exact zero_le_one
    obtain ⟨σ, hσ, hσ0⟩ := hiv hmem
    have h1 := hprod σ (hsub hσ)
    have h2 : (F σ).re = 0 := hσ0
    rw [h2, mul_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨fun τ => (V τ).re, fun τ => (F τ).re, ac_re hsV, hacF, ?_, ?_, hF0', ?_, ?_⟩
  · filter_upwards [hsd] with τ hτ
    constructor
    · refine (hasDerivAt_re' hτ.1).congr_deriv ?_
      have h1 : -((η : ℂ) / (P.Z τ : ℂ)) = ((-(η / P.Z τ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul]
    · refine (hasDerivAt_re' hτ.2).congr_deriv ?_
      have h1 : -((η : ℂ) * (P.Z τ : ℂ)) = ((-(η * P.Z τ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul]
  · change (V 0).re = _
    rw [hV 0, hV0]
  · change (F P.T).re = P.Z_b * (V P.T).re
    rw [hV P.T, hF P.T, hend.1, hend.2, Complex.re_ofReal_mul]
  · intro τ hτ
    exact ⟨(pos_iff_pos_of_mul_pos (hprod τ hτ)).mpr (hFpos τ hτ), hFpos τ hτ⟩

/-! ### Exponential averages -/

private theorem exp_tail_alg {η : ℝ} (hη : 0 < η) (E c : ℝ) :
    2 * η * (-E / (-2 * η)) * c = E * c := by
  have h : -2 * η ≠ 0 := by
    have : -2 * η < 0 := by linarith
    exact this.ne
  have hk : (-2 * η) * (-2 * η)⁻¹ = 1 := mul_inv_cancel₀ h
  rw [div_eq_mul_inv]
  generalize (-2 * η)⁻¹ = k at hk ⊢
  linear_combination E * c * hk

private theorem exp_tail {η : ℝ} (hη : 0 < η) (a c : ℝ) :
    ∫ τ in Ioi a, (2 * η * Real.exp (-2 * η * τ)) * c = Real.exp (-2 * η * a) * c := by
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -2 * η < 0) a]
  exact exp_tail_alg hη _ _

private theorem expAvg_const {η : ℝ} (hη : 0 < η) (c : ℝ) : expAvg η (fun _ => c) = c := by
  have h := exp_tail hη 0 c
  rw [mul_zero, Real.exp_zero, one_mul] at h
  exact h

private theorem expAvg_congr {η : ℝ} {g k : ℝ → ℝ}
    (h : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), g τ = k τ) : expAvg η g = expAvg η k := by
  unfold expAvg
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self h] with τ hτ
  simp only [hτ]

private theorem exp_int {η : ℝ} (hη : 0 < η) {W : ℝ → ℝ} {M : ℝ} (hWm : Measurable W)
    (hW : ∀ τ, 0 < W τ) (hWM : ∀ τ, W τ ≤ M) :
    IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * W τ) (Ioi (0 : ℝ)) volume := by
  have h1 : Integrable (fun τ : ℝ => Real.exp (-2 * η * τ)) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (by linarith : -2 * η < 0) 0
  have h2 := h1.const_mul (2 * η)
  exact h2.mul_bdd (c := M) hWm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => by
      rw [Real.norm_of_nonneg (hW τ).le]
      exact hWM τ)

private theorem expAvg_le {η : ℝ} (hη : 0 < η) {W : ℝ → ℝ} {M : ℝ} (hWm : Measurable W)
    (hW : ∀ τ, 0 < W τ) (hWM : ∀ τ, W τ ≤ M) : expAvg η W ≤ M := by
  have hM : 0 < M := lt_of_lt_of_le (hW 0) (hWM 0)
  have h1 : expAvg η W ≤ expAvg η (fun _ => M) := by
    unfold expAvg
    refine MeasureTheory.integral_mono (exp_int hη hWm hW hWM)
      (exp_int hη measurable_const (fun _ => hM) (fun _ => le_rfl)) (fun τ => ?_)
    exact mul_le_mul_of_nonneg_left (hWM τ)
      (mul_nonneg (by linarith) (Real.exp_pos _).le)
  exact h1.trans_eq (expAvg_const hη M)

private theorem expAvg_split {T η : ℝ} (hT : 0 < T) (hη : 0 < η) {W : ℝ → ℝ} {M Wb : ℝ}
    (hWm : Measurable W) (hW : ∀ τ, 0 < W τ) (hWM : ∀ τ, W τ ≤ M)
    (hbase : ∀ τ, T ≤ τ → W τ = Wb) :
    expAvg η W = (∫ τ in (0 : ℝ)..T, (2 * η * Real.exp (-2 * η * τ)) * W τ) +
      Real.exp (-2 * η * T) * Wb := by
  have hint := exp_int hη hWm hW hWM
  have h1 := intervalIntegral.integral_interval_add_Ioi hint
    (hint.mono_set (Ioi_subset_Ioi hT.le))
  have h2 : ∫ τ in Ioi T, (2 * η * Real.exp (-2 * η * τ)) * W τ =
      ∫ τ in Ioi T, (2 * η * Real.exp (-2 * η * τ)) * Wb := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => ?_)
    change (2 * η * Real.exp (-2 * η * τ)) * W τ = (2 * η * Real.exp (-2 * η * τ)) * Wb
    rw [hbase τ (le_of_lt hτ)]
  rw [h2, exp_tail hη] at h1
  exact h1.symm

/-! ### The Riccati variable and the exact deficit identity -/

private theorem quot_alg {η W u w : ℝ} (hW : W ≠ 0) (hu : u ≠ 0) :
    -(η * W) * u * u⁻¹ + w * (-(-(η / W) * w) / u ^ 2) =
      η / W * ((w * u⁻¹) ^ 2 - W ^ 2) := by
  have hi : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hj : W * W⁻¹ = 1 := mul_inv_cancel₀ hW
  have he : (u ^ 2)⁻¹ = u⁻¹ ^ 2 := (inv_pow u 2).symm
  simp only [div_eq_mul_inv, he]
  generalize u⁻¹ = i at hi ⊢
  generalize W⁻¹ = j at hj ⊢
  linear_combination (-(η * W)) * hi + (η * W) * hj

private theorem ricc_quot {T η : ℝ} (hT : 0 < T) {W u w : ℝ → ℝ} (hW : ∀ τ, 0 < W τ)
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hd : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt u (-(η / W τ) * w τ) τ ∧ HasDerivAt w (-(η * W τ) * u τ) τ)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) T, 0 < u τ) :
    AbsolutelyContinuousOnInterval (fun τ => w τ * (u τ)⁻¹) 0 T ∧
    ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun τ => w τ * (u τ)⁻¹)
      (η / W τ * ((w τ * (u τ)⁻¹) ^ 2 - W τ ^ 2)) τ := by
  have huc : ContinuousOn u (Icc (0 : ℝ) T) := by
    have h1 := hu.continuousOn
    rwa [uIcc_of_le hT.le] at h1
  have hne : (Icc (0 : ℝ) T).Nonempty := nonempty_Icc.mpr hT.le
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn hne huc
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn hne huc
  have hcd : ContDiffOn ℝ 1 (fun x : ℝ => x⁻¹) (Icc (u m) (u M)) :=
    contDiffOn_id.inv (fun x hx => (lt_of_lt_of_le (hpos m hm) hx.1).ne')
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo u (uIcc 0 T) (Icc (u m) (u M)) := by
    intro τ hτ
    rw [uIcc_of_le hT.le] at hτ
    exact ⟨hmin hτ, hmax hτ⟩
  have hinv := hK.comp_absolutelyContinuousOnInterval hmaps hu
  refine ⟨hw.mul hinv, ?_⟩
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with τ h hτ
  have hne' : u τ ≠ 0 := (hpos τ hτ).ne'
  have h1 := h.2.mul (h.1.inv hne')
  exact h1.congr_deriv (quot_alg (hW τ).ne' hne')

private theorem deficit_alg {η W z E : ℝ} (hW : W ≠ 0) :
    E * (-2 * η) * z + E * (η / W * (z ^ 2 - W ^ 2)) =
      η * E / W * (z - W) ^ 2 - 2 * η * E * W := by
  have hj : W * W⁻¹ = 1 := mul_inv_cancel₀ hW
  simp only [div_eq_mul_inv]
  generalize W⁻¹ = j at hj ⊢
  linear_combination (2 * η * E * (z - W)) * hj

private theorem ricc_deficit {T η : ℝ} (hT : 0 < T) (hη : 0 < η) {W ζ : ℝ → ℝ} {M Wb : ℝ}
    (hWm : Measurable W) (hW : ∀ τ, 0 < W τ) (hWM : ∀ τ, W τ ≤ M)
    (hbase : ∀ τ, T ≤ τ → W τ = Wb)
    (hζ : AbsolutelyContinuousOnInterval ζ 0 T)
    (hd : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt ζ (η / W τ * (ζ τ ^ 2 - W τ ^ 2)) τ)
    (hζT : ζ T = Wb) :
    ζ 0 ≤ expAvg η W ∧
    (ζ 0 = expAvg η W → ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), W τ = Wb) := by
  have hsplit := expAvg_split hT hη hWm hW hWM hbase
  have hh : IntervalIntegrable (fun τ => (2 * η * Real.exp (-2 * η * τ)) * W τ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((exp_int hη hWm hW hWM).mono_set Ioc_subset_Ioi_self)
  have hexpc : ContDiff ℝ 1 (fun τ : ℝ => Real.exp (-2 * η * τ)) := by fun_prop
  have hexpAC : AbsolutelyContinuousOnInterval (fun τ : ℝ => Real.exp (-2 * η * τ)) 0 T :=
    hexpc.contDiffOn.absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval (fun τ => Real.exp (-2 * η * τ) * ζ τ) 0 T :=
    hexpAC.mul hζ
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun τ =>
      deriv (fun t => Real.exp (-2 * η * t) * ζ t) τ +
        (2 * η * Real.exp (-2 * η * τ)) * W τ := ⟨_, rfl⟩
  have hrq : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T),
      r τ = η * Real.exp (-2 * η * τ) / W τ * (ζ τ - W τ) ^ 2 := by
    filter_upwards [hd] with τ hτ
    have h0 : HasDerivAt (fun x : ℝ => -2 * η * x) (-2 * η) τ :=
      ((hasDerivAt_id τ).const_mul (-2 * η)).congr_deriv (mul_one _)
    have h1 : HasDerivAt (fun t => Real.exp (-2 * η * t) * ζ t)
        (Real.exp (-2 * η * τ) * (-2 * η) * ζ τ +
          Real.exp (-2 * η * τ) * (η / W τ * (ζ τ ^ 2 - W τ ^ 2))) τ := h0.exp.mul hτ
    have h2 : r τ = deriv (fun t => Real.exp (-2 * η * t) * ζ t) τ +
        (2 * η * Real.exp (-2 * η * τ)) * W τ := congrFun hr τ
    rw [h2, h1.deriv, deficit_alg (hW τ).ne']
    ring
  have hri : IntervalIntegrable r volume 0 T := by
    rw [hr]
    exact hG.intervalIntegrable_deriv.add hh
  have hrI : ∫ τ in (0 : ℝ)..T, r τ = expAvg η W - ζ 0 := by
    have h1 : ∫ τ in (0 : ℝ)..T, r τ =
        (∫ τ in (0 : ℝ)..T, deriv (fun t => Real.exp (-2 * η * t) * ζ t) τ) +
          ∫ τ in (0 : ℝ)..T, (2 * η * Real.exp (-2 * η * τ)) * W τ := by
      rw [hr]
      exact intervalIntegral.integral_add hG.intervalIntegrable_deriv hh
    have h2 : ∫ τ in (0 : ℝ)..T, deriv (fun t => Real.exp (-2 * η * t) * ζ t) τ =
        Real.exp (-2 * η * T) * ζ T - Real.exp (-2 * η * 0) * ζ 0 :=
      hG.integral_deriv_eq_sub
    rw [h1, h2, hζT, mul_zero, Real.exp_zero, one_mul, hsplit]
    ring
  have hrn : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), 0 ≤ r τ := by
    filter_upwards [hrq] with τ hτ
    rw [hτ]
    exact mul_nonneg (div_pos (mul_pos hη (Real.exp_pos _)) (hW τ)).le (sq_nonneg _)
  constructor
  · have h1 : (0 : ℝ) ≤ ∫ τ in (0 : ℝ)..T, r τ :=
      intervalIntegral.integral_nonneg_of_ae_restrict hT.le hrn
    rw [hrI] at h1
    linarith
  · intro hEq
    have hI0 : ∫ τ in (0 : ℝ)..T, r τ = 0 := by
      rw [hrI, hEq, sub_self]
    have hrn' : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] r :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hrn
    have hz : r =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le hrn' hri).mp hI0
    have hz' : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) T), ζ τ = W τ := by
      filter_upwards [hz, ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hrq]
        with τ h1 h2
      have h3 : η * Real.exp (-2 * η * τ) / W τ * (ζ τ - W τ) ^ 2 = 0 := h2.symm.trans h1
      have h4 : η * Real.exp (-2 * η * τ) / W τ ≠ 0 :=
        (div_pos (mul_pos hη (Real.exp_pos _)) (hW τ)).ne'
      have h5 : (ζ τ - W τ) ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left h4
      have h6 : ζ τ - W τ = 0 := (pow_eq_zero_iff two_ne_zero).mp h5
      linarith
    have hz2 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioc (0 : ℝ) T → ζ τ = W τ :=
      (ae_restrict_iff' measurableSet_Ioc).mp hz'
    have hd2 := (ae_restrict_iff' measurableSet_Icc).mp hd
    have hne0 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ (0 : ℝ) := Measure.ae_ne volume 0
    have hconst : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ uIcc (0 : ℝ) T → HasDerivAt ζ 0 τ := by
      filter_upwards [hz2, hd2, hne0] with τ h1 h2 h3 h4
      rw [uIcc_of_le hT.le] at h4
      refine (h2 h4).congr_deriv ?_
      rw [h1 ⟨lt_of_le_of_ne h4.1 (Ne.symm h3), h4.2⟩, sub_self, mul_zero]
    obtain ⟨C, hC⟩ := hζ.const_of_ae_hasDerivAt_zero hconst
    rw [uIcc_of_le hT.le] at hC
    have hCb : C = Wb := (hC T (right_mem_Icc.mpr hT.le)).symm.trans hζT
    refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
    filter_upwards [hz2, hne0] with τ h1 h2 h3
    rcases le_total T τ with h4 | h4
    · exact hbase τ h4
    · have h5 : (0 : ℝ) < τ := lt_of_le_of_ne h3 (Ne.symm h2)
      exact ((h1 ⟨h5, h4⟩).symm.trans (hC τ ⟨h5.le, h4⟩)).trans hCb

/-- Both one-sided bounds with their equality cases, for a bounded profile. -/
private theorem core_bounds (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η) :
    ((scalar1DMobility P (η : ℂ)).re⁻¹ ≤ expAvg η P.Z ∧
      ((scalar1DMobility P (η : ℂ)).re⁻¹ = expAvg η P.Z →
        ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b)) ∧
    ((scalar1DMobility P (η : ℂ)).re ≤ expAvg η (fun τ => (P.Z τ)⁻¹) ∧
      ((scalar1DMobility P (η : ℂ)).re = expAvg η (fun τ => (P.Z τ)⁻¹) →
        ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b)) := by
  obtain ⟨v, f, hv, hf, hd, hv0, hf0, hfT, hpos⟩ := real_sol P hb hη
  have hz : ∀ τ, 0 < P.Z τ := fun τ => lt_of_lt_of_le P.hZ_min (hb τ).1
  have hvT : v P.T ≠ 0 := (hpos P.T (right_mem_Icc.mpr P.hT.le)).1.ne'
  constructor
  · obtain ⟨h1, h2⟩ := ricc_quot P.hT hz hv hf hd (fun τ hτ => (hpos τ hτ).1)
    have hend : f P.T * (v P.T)⁻¹ = P.Z_b := by
      rw [hfT, mul_assoc, mul_inv_cancel₀ hvT, mul_one]
    have h3 := ricc_deficit P.hT hη P.hZ_meas hz (fun τ => (hb τ).2) P.hZ_base h1 h2 hend
    simp only [hv0, hf0, one_mul] at h3
    exact h3
  · have hd' : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
        HasDerivAt f (-(η / (P.Z τ)⁻¹) * v τ) τ ∧
          HasDerivAt v (-(η * (P.Z τ)⁻¹) * f τ) τ := by
      filter_upwards [hd] with τ h
      refine ⟨h.2.congr_deriv ?_, h.1.congr_deriv ?_⟩
      · rw [div_inv_eq_mul]
      · rw [div_eq_mul_inv]
    have hzi : ∀ τ, 0 < (P.Z τ)⁻¹ := fun τ => inv_pos.mpr (hz τ)
    obtain ⟨h1, h2⟩ := ricc_quot (W := fun τ => (P.Z τ)⁻¹) P.hT hzi hf hv hd'
      (fun τ hτ => (hpos τ hτ).2)
    have hend : v P.T * (f P.T)⁻¹ = P.Z_b⁻¹ := by
      rw [hfT, mul_inv, mul_comm (P.Z_b⁻¹), ← mul_assoc, mul_inv_cancel₀ hvT, one_mul]
    have h3 := ricc_deficit (W := fun τ => (P.Z τ)⁻¹) (M := P.Z_min⁻¹) (Wb := P.Z_b⁻¹)
      P.hT hη P.hZ_meas.inv hzi (fun τ => inv_anti₀ P.hZ_min (hb τ).1)
      (fun τ hτ => congrArg Inv.inv (P.hZ_base τ hτ)) h1 h2 hend
    simp only [hv0, hf0, inv_one, mul_one] at h3
    refine ⟨h3.1, fun h => ?_⟩
    filter_upwards [h3.2 h] with τ hτ
    exact inv_injective hτ

/-- The clipped impedance agrees with the given one a.e. on `[0, ∞)`. -/
private theorem clip_ae (P : ImpedanceProfile1D) :
    ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), (clipProfile P).Z τ = P.Z τ := by
  filter_upwards [P.hZ_bounds] with τ h
  exact clip_Z_eq P h

private theorem clip_avg_inv (P : ImpedanceProfile1D) (η : ℝ) :
    expAvg η (fun τ => ((clipProfile P).Z τ)⁻¹) = expAvg η (fun τ => (P.Z τ)⁻¹) := by
  apply expAvg_congr
  filter_upwards [clip_ae P] with τ h
  simp only [h]

/-- `core_bounds` for a general profile. -/
private theorem core_bounds' (P : ImpedanceProfile1D) {η : ℝ} (hη : 0 < η) :
    ((scalar1DMobility P (η : ℂ)).re⁻¹ ≤ expAvg η P.Z ∧
      ((scalar1DMobility P (η : ℂ)).re⁻¹ = expAvg η P.Z →
        ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b)) ∧
    ((scalar1DMobility P (η : ℂ)).re ≤ expAvg η (fun τ => (P.Z τ)⁻¹) ∧
      ((scalar1DMobility P (η : ℂ)).re = expAvg η (fun τ => (P.Z τ)⁻¹) →
        ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b)) := by
  have hA : expAvg η (clipProfile P).Z = expAvg η P.Z := expAvg_congr (clip_ae P)
  have hback : (∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)),
      (clipProfile P).Z τ = (clipProfile P).Z_b) →
      ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b := by
    intro h
    filter_upwards [h, clip_ae P] with τ h1 h2
    exact h2.symm.trans h1
  have h := core_bounds (clipProfile P) (clip_bounds P) hη
  rw [hA, clip_avg_inv P η, ← mob_congr P (η : ℂ)] at h
  exact ⟨⟨h.1.1, fun he => hback (h.1.2 he)⟩, ⟨h.2.1, fun he => hback (h.2.2 he)⟩⟩

private theorem mob_pos' (P : ImpedanceProfile1D) {s : ℂ} (hs : 0 ≤ s.re) :
    0 < (scalar1DMobility P s).re := by
  rw [mob_congr P s]
  exact mob_re_pos (clipProfile P) (clip_bounds P) hs

private theorem avg_inv_le (P : ImpedanceProfile1D) {η : ℝ} (hη : 0 < η) :
    expAvg η (fun τ => (P.Z τ)⁻¹) ≤ 1 / P.Z_min := by
  have hz : ∀ τ, 0 < (clipProfile P).Z τ := fun τ =>
    lt_of_lt_of_le (clipProfile P).hZ_min (clip_bounds P τ).1
  rw [← clip_avg_inv P η, one_div]
  exact expAvg_le hη (clipProfile P).hZ_meas.inv (fun τ => inv_pos.mpr (hz τ))
    (fun τ => inv_anti₀ P.hZ_min (clip_bounds P τ).1)

/-- The characteristic denominator `D(s)` of a 1D impedance profile is nonzero everywhere on
`overline(ℂ₊) = {s : ℂ | 0 ≤ s.re}`. -/
theorem scalar1DDenom_ne_zero (P : ImpedanceProfile1D) {s : ℂ} (hs : 0 ≤ s.re) :
    scalar1DDenom P s ≠ 0 := by
  rw [denom_congr P s]
  exact denom_ne_aux (clipProfile P) (clip_bounds P) hs

/-- On the positive real axis `s = η > 0`, the forced solution `(v₁, f₁)` is real-valued with
`v₁(τ, η) > 0` and `f₁(τ, η) > 0` for all `τ ∈ [0, T]`, and `Y(η) ∈ (0, 1/Z_min]`. -/
theorem scalar1DMobility_pos_real (P : ImpedanceProfile1D) {η : ℝ} (hη : 0 < η) :
    (scalar1DMobility P (η : ℂ)).im = 0 ∧
    0 < (scalar1DMobility P (η : ℂ)).re ∧
    (scalar1DMobility P (η : ℂ)).re ≤ 1 / P.Z_min := by
  refine ⟨?_, mob_pos' P (by rw [Complex.ofReal_re]; exact hη.le),
    (core_bounds' P hη).2.1.trans (avg_inv_le P hη)⟩
  rw [mob_congr P (η : ℂ)]
  exact mob_im_real (clipProfile P) (clip_bounds P) η

/-- **Theorem 1(b) (Two-sided Riccati / Dirichlet–Thomson bounds and strict equality):**
For every 1D impedance profile `P` and every bandwidth `η > 0`,
`1 / ⟨1/Z⟩_η ≤ Z_eff(η) ≤ ⟨Z⟩_η` (equivalently `Z_b / ⟨Z⟩_η ≤ Z_b Y(η) ≤ Z_b ⟨1/Z⟩_η`),
and equality holds in either inequality for a single `η > 0` iff `Z(τ) = Z_b` a.e. on `[0, ∞)`. -/
theorem theorem_scalar1d_part_b (P : ImpedanceProfile1D) {η : ℝ} (hη : 0 < η) :
    (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ ≤ scalar1DZeff P η ∧
    scalar1DZeff P η ≤ expAvg η P.Z ∧
    P.Z_b / expAvg η P.Z ≤ P.Z_b * (scalar1DMobility P (η : ℂ)).re ∧
    P.Z_b * (scalar1DMobility P (η : ℂ)).re ≤ P.Z_b * expAvg η (fun τ => (P.Z τ)⁻¹) ∧
    (scalar1DZeff P η = expAvg η P.Z ↔ ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) ∧
    (scalar1DZeff P η = (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ ↔
      ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) := by
  have hy : 0 < (scalar1DMobility P (η : ℂ)).re :=
    mob_pos' P (by rw [Complex.ofReal_re]; exact hη.le)
  have hZe : scalar1DZeff P η = (scalar1DMobility P (η : ℂ)).re⁻¹ := one_div _
  obtain ⟨⟨hA, hAe⟩, hB, hBe⟩ := core_bounds' P hη
  have hlow : (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ ≤ (scalar1DMobility P (η : ℂ)).re⁻¹ :=
    inv_anti₀ hy hB
  have hconstA : (∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) →
      expAvg η P.Z = P.Z_b := fun h =>
    (expAvg_congr (k := fun _ => P.Z_b) h).trans (expAvg_const hη _)
  have hconstB : (∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) →
      (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ = P.Z_b := by
    intro h
    have h1 : expAvg η (fun τ => (P.Z τ)⁻¹) = expAvg η (fun _ => P.Z_b⁻¹) := by
      apply expAvg_congr
      filter_upwards [h] with τ hτ
      simp only [hτ]
    rw [h1, expAvg_const hη, inv_inv]
  have h3 : P.Z_b / expAvg η P.Z ≤ P.Z_b * (scalar1DMobility P (η : ℂ)).re := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Zb_pos P).le
    have h1 := inv_anti₀ (inv_pos.mpr hy) hA
    rwa [inv_inv] at h1
  rw [hZe]
  refine ⟨hlow, hA, h3, mul_le_mul_of_nonneg_left hB (Zb_pos P).le, ⟨hAe, fun h => ?_⟩,
    ⟨fun h => hBe (inv_injective h), fun h => ?_⟩⟩
  · exact le_antisymm hA
      (((hconstA h).trans (hconstB h).symm).le.trans hlow)
  · exact le_antisymm
      (hA.trans ((hconstA h).trans (hconstB h).symm).le) hlow

/-! ### Holomorphy and the finite-bandwidth law -/

private theorem fund_diff (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (i j : Fin 2) :
    Differentiable ℂ (fun s => scalar1DFundMat P s P.T i j) := by
  refine differentiableOn_univ.mp ?_
  refine peanoBaker_differentiableOn_param (A := fun s τ => scalar1DMatrix P s τ) P.hT.le
    isOpen_univ (fun s _ => mat_meas P s) (fun τ _ => ?_) (fun s₀ _ => ?_)
    (right_mem_Icc.mpr P.hT.le) i j
  · have h01 : DifferentiableOn ℂ (fun s : ℂ => -(s / (P.Z τ : ℂ))) univ :=
      (differentiableOn_id.div_const _).neg
    have h10 : DifferentiableOn ℂ (fun s : ℂ => -(s * (P.Z τ : ℂ))) univ :=
      (differentiableOn_id.mul_const _).neg
    have h00 : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) univ := differentiableOn_const _
    simp only [Fin.forall_fin_two, mat00, mat01, mat10, mat11]
    exact ⟨⟨h00, h01⟩, h10, h00⟩
  · refine ⟨1, one_pos, matBd P (‖s₀‖ + 1),
      matBd_nonneg P (add_nonneg (norm_nonneg _) zero_le_one), subset_univ _, ?_⟩
    intro s hs τ _
    exact mat_bound P hb (norm_lt_of_mem_ball hs).le τ

private theorem denom_diff (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) :
    Differentiable ℂ (scalar1DDenom P) :=
  ((fund_diff P hb 0 0).const_mul (P.Z_b : ℂ)).sub (fund_diff P hb 1 0)

private theorem amp_sq (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (ω : ℝ) :
    ‖scalar1DAmpFreq P ω‖ ^ 2 =
      P.Z_b * (scalar1DMobility P (-Complex.I * (ω : ℂ))).re := by
  have hre : (-Complex.I * (ω : ℂ)).re = 0 := by simp
  have h1 : scalar1DAmpFreq P ω =
      (P.Z_b : ℂ) * (1 / scalar1DDenom P (-Complex.I * (ω : ℂ))) := div_eq_mul_one_div _ _
  rw [mob_re_eq P hb hre, h1, norm_mul, Complex.norm_of_nonneg (Zb_pos P).le]
  ring

private theorem part_a_aux (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) :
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
      P.Z_b * (scalar1DMobility P (η : ℂ)).re = P.Z_b / scalar1DZeff P η) := by
  have hDd := denom_diff P hb
  have hNd : Differentiable ℂ (fun s => scalar1DFundMat P s P.T 1 1 -
      (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 1) :=
    (fund_diff P hb 1 1).sub ((fund_diff P hb 0 1).const_mul (P.Z_b : ℂ))
  have hYd : DifferentiableOn ℂ (scalar1DMobility P) {s : ℂ | scalar1DDenom P s ≠ 0} :=
    hNd.differentiableOn.div hDd.differentiableOn (fun s hs => hs)
  have hAd : DifferentiableOn ℂ (scalar1DAmp P) {s : ℂ | scalar1DDenom P s ≠ 0} :=
    (differentiableOn_const (P.Z_b : ℂ)).div hDd.differentiableOn (fun s hs => hs)
  have hU : IsOpen {s : ℂ | scalar1DDenom P s ≠ 0} :=
    isOpen_ne_fun hDd.continuous continuous_const
  have hsub : {s : ℂ | 0 ≤ s.re} ⊆ {s : ℂ | scalar1DDenom P s ≠ 0} :=
    fun s hs => denom_ne_aux P hb hs
  have hsub' : {s : ℂ | 0 < s.re} ⊆ {s : ℂ | scalar1DDenom P s ≠ 0} :=
    fun s hs => denom_ne_aux P hb (le_of_lt hs)
  have hpos : ∀ s : ℂ, 0 < s.re → 0 < (scalar1DMobility P s).re :=
    fun s hs => mob_re_pos P hb hs.le
  have hsq := amp_sq P hb
  refine ⟨⟨_, hU, hsub, hYd, hAd⟩, hpos, hsq, fun η hη => ?_⟩
  have hslope : Tendsto (fun x : ℝ => (scalar1DMobility P (x : ℂ)).re / x) atTop (𝓝 0) := by
    have hg : Tendsto (fun x : ℝ => (1 / P.Z_min) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (scalar1DMobility_pos_real P hx).2.1.le hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (scalar1DMobility_pos_real P hx).2.2 hx.le
  have heven : ∀ ω : ℝ, (scalar1DMobility P (-Complex.I * ((-ω : ℝ) : ℂ))).re =
      (scalar1DMobility P (-Complex.I * (ω : ℂ))).re := by
    intro ω
    have h1 : -Complex.I * ((-ω : ℝ) : ℂ) = starRingEnd ℂ (-Complex.I * (ω : ℂ)) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [h1, mob_conj P hb, Complex.conj_re]
  obtain ⟨hint, hval⟩ := herglotz_halfPlane_poisson_even (hYd.mono hsub')
    (hYd.continuousOn.mono hsub) (fun s hs => (hpos s hs).le) hslope heven hη
  have hfun : (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * ‖scalar1DAmpFreq P ω‖ ^ 2) =
      fun ω : ℝ => P.Z_b * ((η / (η ^ 2 + ω ^ 2)) *
        (scalar1DMobility P (-Complex.I * (ω : ℂ))).re) := by
    funext ω
    rw [hsq ω]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact Integrable.const_mul hint P.Z_b
  · change (2 / Real.pi) * (∫ ω in Ioi (0 : ℝ),
      (η / (η ^ 2 + ω ^ 2)) * ‖scalar1DAmpFreq P ω‖ ^ 2) = _
    rw [hfun, MeasureTheory.integral_const_mul, hval]
    simp only [lorentzAvg]
    ring
  · simp only [scalar1DZeff]
    rw [div_div_eq_mul_div, div_one]

/-- **Theorem 1(a) (Exact 1D finite-bandwidth law):**
For every 1D impedance profile `P`, `Y(s)` and `A(s)` are holomorphic on an open neighborhood
`U ⊇ {s : ℂ | 0 ≤ s.re}`, satisfy `0 < (Y s).re` for `0 < s.re`, satisfy
`‖A(-iω)‖² = Z_b (Y(-iω)).re` for all `ω : ℝ`, and obey for every `η > 0`:
`lorentzAvg η (fun ω => ‖A(-iω)‖²) = Z_b (Y η).re = Z_b / Z_eff(η)`. -/
theorem theorem_scalar1d_part_a (P : ImpedanceProfile1D) :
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
      P.Z_b * (scalar1DMobility P (η : ℂ)).re = P.Z_b / scalar1DZeff P η) := by
  have hm : scalar1DMobility P = scalar1DMobility (clipProfile P) := funext (mob_congr P)
  have ha : scalar1DAmp P = scalar1DAmp (clipProfile P) := funext (amp_congr P)
  have hf : scalar1DAmpFreq P = scalar1DAmpFreq (clipProfile P) :=
    funext fun ω => amp_congr P (-Complex.I * (ω : ℂ))
  have hz : scalar1DZeff P = scalar1DZeff (clipProfile P) := by
    funext η
    simp only [scalar1DZeff, hm]
  rw [hm, ha, hf, hz]
  exact part_a_aux (clipProfile P) (clip_bounds P)

end WaveAmp
