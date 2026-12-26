-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Proofs.Scalar1DCore
import Mathlib

/-!
# Theorem 1(c)–(d): Sharp Finite-Band Box Bound and Monotone Profile Upgrade

Proves parts (c) and (d) of Theorem 1 (`thm:scalar1d`):
- (c) Finite-band box bounds on `[0, Ω]` and `[ω₁, ω₂]` with constant `π`, and sharpness of `π`
  within the class of two-layer impedance stacks `twoLayerProfile`.
- (d) Monotone profile upgrade: for non-decreasing `Z`, `η ↦ Z_b Y(η)` is non-decreasing with
  `1 ≤ Z_b Y(η) ≤ Z_b / Z(0⁺)` and `Z_eff(η) ≤ exp(⟨ln Z⟩_η) ≤ ⟨Z⟩_η` (strict when non-uniform);
  and the reversed inequalities for non-increasing `Z`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix Topology

namespace WaveAmp

/-! ### Section 1: Elementary real/complex helpers, Lipschitz FTC, and Peano–Baker congruence -/

private lemma fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private lemma mat2_00 {α : Type*} (a b c d : α) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) α) 0 0 = a := by simp
private lemma mat2_01 {α : Type*} (a b c d : α) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) α) 0 1 = b := by simp
private lemma mat2_10 {α : Type*} (a b c d : α) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) α) 1 0 = c := by simp
private lemma mat2_11 {α : Type*} (a b c d : α) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) α) 1 1 = d := by simp

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
  rw [ae_iff]
  have h : {t : ℝ | ¬ t ≠ c} = {c} := by ext t; simp
  rw [h]
  exact measure_singleton c

private lemma integrableOn_const_Ioc (a b C : ℝ) :
    IntegrableOn (fun _ : ℝ => C) (Ioc a b) volume :=
  (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma integral_nonpos_of_ae' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ᵐ x ∂μ, f x ≤ 0) : ∫ x, f x ∂μ ≤ 0 := by
  have h : 0 ≤ ∫ x, -f x ∂μ := integral_nonneg_of_ae (hf.mono fun _ hx => neg_nonneg.mpr hx)
  rw [integral_neg] at h
  linarith

private lemma hasDerivAt_ofReal_aux (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun x => ?_)
  symm
  rw [mul_eq_zero]
  right
  rw [norm_eq_zero, sub_eq_zero, ← Complex.ofReal_sub]
  symm
  first
  | (rw [Complex.real_smul, mul_one])
  | (rw [Algebra.smul_def, mul_one]; rfl)
  | (rw [RCLike.real_smul_eq_coe_mul, mul_one])

private lemma hasDerivAt_re_aux {g : ℝ → ℂ} {g' : ℂ} {τ : ℝ} (h : HasDerivAt g g' τ) :
    HasDerivAt (fun t => (g t).re) g'.re τ := by
  rw [hasDerivAt_iff_tendsto] at h ⊢
  refine squeeze_zero (fun x => by positivity) (fun x => ?_) h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [Real.norm_eq_abs]
  congr 1
  simp only [Complex.sub_re, smul_eq_mul]
  first
  | (rw [Complex.real_smul]; simp)
  | (rw [Algebra.smul_def]; simp)
  | (rw [RCLike.real_smul_eq_coe_mul]; simp)

private lemma one_le_cosh' (u : ℝ) : 1 ≤ Real.cosh u := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hp : 0 < Real.exp u := Real.exp_pos u
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have h1 : 2 * Real.exp u ≤ Real.exp u * Real.exp u + 1 := by nlinarith
  have h2 : 2 ≤ Real.exp u + (Real.exp u)⁻¹ := by
    have := (div_le_div_iff_of_pos_right hp).mpr h1
    rw [mul_div_cancel_right₀ _ hp.ne', add_div, mul_div_cancel_right₀ _ hp.ne', one_div] at this
    exact this
  linarith

private lemma one_lt_cosh' {u : ℝ} (hu : u ≠ 0) : 1 < Real.cosh u := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hp : 0 < Real.exp u := Real.exp_pos u
  have hne : Real.exp u ≠ 1 := fun h => hu (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hsq : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1 : 2 * Real.exp u < Real.exp u * Real.exp u + 1 := by nlinarith
  have h2 : 2 < Real.exp u + (Real.exp u)⁻¹ := by
    have := (div_lt_div_iff_of_pos_right hp).mpr h1
    rw [mul_div_cancel_right₀ _ hp.ne', add_div, mul_div_cancel_right₀ _ hp.ne', one_div] at this
    exact this
  linarith

private lemma lt_sinh_of_pos' {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  have hcont : ContinuousOn Real.sinh (Icc 0 u) := Real.continuous_sinh.continuousOn
  have hdiff : ∀ x ∈ Ioo 0 u, HasDerivAt Real.sinh (Real.cosh x) x :=
    fun x _ => Real.hasDerivAt_sinh x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hu hcont hdiff
  rw [Real.sinh_zero, sub_zero, sub_zero] at hslope
  have hc1 : 1 < Real.cosh c := one_lt_cosh' (ne_of_gt hc.1)
  rw [hslope] at hc1
  exact (lt_div_iff₀ hu).mp hc1 |>.trans_eq (by ring) |> fun h => by linarith

private lemma le_sinh_of_nonneg' {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · exact le_of_lt (lt_sinh_of_pos' hpos)

private lemma sinh_le_of_nonpos' {u : ℝ} (hu : u ≤ 0) : Real.sinh u ≤ u := by
  have h := le_sinh_of_nonneg' (neg_nonneg.mpr hu)
  rw [Real.sinh_neg] at h
  linarith

private lemma cosh_le_one_add' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.cosh x ≤ 1 + x := by
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1x : 0 < 1 - x := by linarith
  have hexp_inv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h1x hneg
  have hpoly : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' h1x]
    nlinarith [sq_nonneg x]
  have hneg_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.cosh_eq]
  nlinarith [sq_nonneg x]

private lemma sinh_le_mul_one_add' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.sinh x ≤ x * (1 + x) := by
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1x : 0 < 1 - x := by linarith
  have hexp_inv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h1x hneg
  have hpoly : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' h1x]
    nlinarith [sq_nonneg x]
  rw [Real.sinh_eq]
  nlinarith

private lemma one_sub_sq_div_two_le_cos' {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_pow 2 t).div_const 2)))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt g (-Real.sin t + t) t := by
        have h1 : HasDerivAt g (-Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2)) t :=
          (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
            ((hasDerivAt_pow 2 t).div_const 2))
        have heq : -Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = -Real.sin t + t := by
          norm_num
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [Real.sin_le ht0]
  have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, sub_self] at this
  linarith

private lemma sub_cube_div_six_le_sin' {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
        (((hasDerivAt_pow 3 t).div_const 6)))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 : HasDerivAt g (Real.cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6)) t :=
          (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
            ((hasDerivAt_pow 3 t).div_const 6))
        have heq : Real.cos t - (1 - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) =
            Real.cos t - (1 - t ^ 2 / 2) := by norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos' ht0]
  have := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [g, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, sub_self] at this
  linarith

private lemma pbTerm_congr_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ → Matrix ι ι ℂ} {T : ℝ}
    (h : ∀ᵐ u ∂volume, u ∈ Icc (0 : ℝ) T → A u = B u) :
    ∀ (n : ℕ) (τ : ℝ), τ ∈ Icc (0 : ℝ) T → peanoBakerTerm A n τ = peanoBakerTerm B n τ
  | 0, _, _ => rfl
  | n + 1, τ, hτ => by
    ext i j
    simp only [peanoBakerTerm, Matrix.of_apply]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h] with u hu huI
    rw [uIoc_of_le hτ.1] at huI
    have huT : u ∈ Icc (0 : ℝ) T := ⟨le_of_lt huI.1, huI.2.trans hτ.2⟩
    rw [hu huT, pbTerm_congr_Icc h n u huT]

private lemma pb_congr_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ → Matrix ι ι ℂ} {T : ℝ}
    (h : ∀ᵐ u ∂volume, u ∈ Icc (0 : ℝ) T → A u = B u)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) :
    peanoBaker A τ = peanoBaker B τ := by
  ext i j
  simp only [peanoBaker, Matrix.of_apply]
  congr 1
  ext n
  rw [pbTerm_congr_Icc h n τ hτ]

/-- Self-contained Fundamental Theorem of Calculus for Lipschitz functions with a.e. derivative. -/
private lemma lipschitz_ftc {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {F g : ℝ → ℝ}
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ K * |x - y|)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (g t) t) :
    F b - F a = ∫ t in a..b, g t := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let clamp : ℝ → ℝ := fun x => max a (min b x)
  let Fc : ℝ → ℝ := fun x => F (clamp x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc a b := fun x =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_lip : ∀ x y : ℝ, |clamp x - clamp y| ≤ |x - y| := by
    intro x y
    rw [abs_le]
    have h1 := neg_abs_le (x - y)
    have h2 := le_abs_self (x - y)
    simp only [clamp, max_def, min_def]
    split_ifs <;> constructor <;> linarith
  have hFc_lip : ∀ x y : ℝ, |Fc x - Fc y| ≤ K * |x - y| := fun x y =>
    (hLip (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)).trans
      (mul_le_mul_of_nonneg_left (hclamp_lip x y) hK)
  have hFc_eq : ∀ x ∈ Icc a b, Fc x = F x := by
    intro x hx
    simp only [Fc, clamp, min_eq_right hx.2, max_eq_right hx.1]
  have hFc_cont : Continuous Fc := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (K + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |Fc y - Fc x| ≤ K * |y - x| := hFc_lip y x
      _ ≤ (K + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (K + 1) * (ε / (K + 1)) := by
          exact mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let h : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n => by positivity
  have hh_tendsto : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall hh_pos)
  let q : ℕ → ℝ → ℝ := fun n t => (Fc (t + h n) - Fc t) / h n
  have hlim_lhs : Tendsto (fun n : ℕ => ∫ t in a..b, q n t) atTop (𝓝 (F b - F a)) := by
    have hrewrite : ∀ n : ℕ, ∫ t in a..b, q n t =
        (h n)⁻¹ * ((∫ t in b..(b + h n), Fc t) - (∫ t in a..(a + h n), Fc t)) := by
      intro n
      have h1 : ∫ t in a..b, q n t = (h n)⁻¹ * ∫ t in a..b, (Fc (t + h n) - Fc t) := by
        simp only [q, div_eq_inv_mul]
        rw [intervalIntegral.integral_const_mul]
      rw [h1]
      congr 1
      have hi1 : IntervalIntegrable (fun t => Fc (t + h n)) volume a b :=
        (hFc_cont.comp (continuous_id.add continuous_const)).intervalIntegrable a b
      have hi2 : IntervalIntegrable Fc volume a b := hFc_cont.intervalIntegrable a b
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_comp_add_right Fc (h n)]
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hFc_cont.intervalIntegrable (μ := volume) a (a + h n))
        (hFc_cont.intervalIntegrable (μ := volume) (a + h n) (b + h n))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hFc_cont.intervalIntegrable (μ := volume) a b)
        (hFc_cont.intervalIntegrable (μ := volume) b (b + h n))
      linarith
    simp_rw [hrewrite]
    have hdb : HasDerivAt (fun u => ∫ t in b..u, Fc t) (Fc b) b :=
      intervalIntegral.integral_hasDerivAt_right (hFc_cont.intervalIntegrable b b)
        hFc_cont.stronglyMeasurable.stronglyMeasurableAtFilter hFc_cont.continuousAt
    have hda : HasDerivAt (fun u => ∫ t in a..u, Fc t) (Fc a) a :=
      intervalIntegral.integral_hasDerivAt_right (hFc_cont.intervalIntegrable a a)
        hFc_cont.stronglyMeasurable.stronglyMeasurableAtFilter hFc_cont.continuousAt
    have htb : Tendsto (fun n : ℕ => (h n)⁻¹ * ∫ t in b..(b + h n), Fc t) atTop (𝓝 (F b)) := by
      have h1 := hdb.tendsto_slope_zero_right.comp hh_tendsto
      rw [hFc_eq b (right_mem_Icc.mpr hab)] at h1
      simpa [Function.comp_def, smul_eq_mul] using h1
    have hta : Tendsto (fun n : ℕ => (h n)⁻¹ * ∫ t in a..(a + h n), Fc t) atTop (𝓝 (F a)) := by
      have h1 := hda.tendsto_slope_zero_right.comp hh_tendsto
      rw [hFc_eq a (left_mem_Icc.mpr hab)] at h1
      simpa [Function.comp_def, smul_eq_mul] using h1
    have hsub := htb.sub hta
    simpa [mul_sub] using hsub
  have hlim_rhs : Tendsto (fun n : ℕ => ∫ t in a..b, q n t) atTop (𝓝 (∫ t in a..b, g t)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => K)
    · intro n
      exact (((hFc_cont.comp (continuous_id.add continuous_const)).sub hFc_cont).div_const
        (h n)).aestronglyMeasurable
    · exact integrableOn_const_Ioc a b K
    · intro n
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hh_pos n)]
      have h1 := hFc_lip (t + h n) t
      rw [add_sub_cancel_left, abs_of_pos (hh_pos n)] at h1
      exact (div_le_iff₀ (hh_pos n)).mpr h1
    · have hderiv_ioc : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt F (g t) t :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hderiv
      have hne_b : ∀ᵐ t ∂volume.restrict (Ioc a b), t ≠ b :=
        ae_restrict_of_ae (ae_ne_volume b)
      filter_upwards [hderiv_ioc, hne_b, ae_restrict_mem measurableSet_Ioc] with t ht hneb htI
      have ht_ioo : t ∈ Ioo a b := ⟨htI.1, lt_of_le_of_ne htI.2 hneb⟩
      have hev : Fc =ᶠ[𝓝 t] F :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht_ioo.1 ht_ioo.2) fun x hx =>
          hFc_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have ht' : HasDerivAt Fc (g t) t := ht.congr_of_eventuallyEq hev
      have h1 := ht'.tendsto_slope_zero_right.comp hh_tendsto
      simpa [q, Function.comp_def, smul_eq_mul, div_eq_inv_mul] using h1
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma expAvg_tail_eq {η : ℝ} (hη : 0 < η) (a c : ℝ) :
    ∫ τ in Ioi a, (2 * η * Real.exp (-2 * η * τ)) * c = Real.exp (-2 * η * a) * c := by
  have ha : -2 * η < 0 := by linarith
  have h1 := integral_exp_mul_Ioi ha a
  have hrewrite : (fun τ : ℝ => (2 * η * Real.exp (-2 * η * τ)) * c) =
      fun τ : ℝ => (2 * η * c) * Real.exp (-2 * η * τ) := by
    ext τ; ring
  rw [hrewrite, integral_const_mul, h1]
  have hne : (-2 * η : ℝ) ≠ 0 := by linarith
  field_simp

private lemma expAvg_const_eq {η : ℝ} (hη : 0 < η) (c : ℝ) :
    expAvg η (fun _ => c) = c := by
  unfold expAvg
  rw [expAvg_tail_eq hη 0 c]
  simp

private lemma expAvg_congr_ae {η : ℝ} {g k : ℝ → ℝ}
    (h : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), g τ = k τ) :
    expAvg η g = expAvg η k := by
  unfold expAvg
  apply setIntegral_congr_ae measurableSet_Ioi
  have h' : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), g τ = k τ :=
    ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self h
  filter_upwards [ae_imp_of_ae_restrict h'] with τ hτ hτI
  rw [hτ hτI]

private lemma expAvg_integrable_bdd {η : ℝ} (hη : 0 < η) {W : ℝ → ℝ} {M : ℝ}
    (hWm : Measurable W) (hWM : ∀ τ, |W τ| ≤ M) :
    IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * W τ) (Ioi (0 : ℝ)) volume := by
  have ha : -2 * η < 0 := by linarith
  have hdom : IntegrableOn (fun τ => (2 * η * M) * Real.exp (-2 * η * τ)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul (2 * η * M)
  refine hdom.mono' ?_ ?_
  · exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).mul hWm).aestronglyMeasurable
  · filter_upwards with τ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc 2 * η * Real.exp (-2 * η * τ) * |W τ|
        ≤ 2 * η * Real.exp (-2 * η * τ) * M := by
          exact mul_le_mul_of_nonneg_left (hWM τ) (by positivity)
      _ = 2 * η * M * Real.exp (-2 * η * τ) := by ring

private lemma expAvg_split_bdd {T η : ℝ} (hT : 0 < T) (hη : 0 < η) {W : ℝ → ℝ} {M Wb : ℝ}
    (hWm : Measurable W) (hWM : ∀ τ, |W τ| ≤ M) (hbase : ∀ τ, T ≤ τ → W τ = Wb) :
    expAvg η W = (∫ τ in (0 : ℝ)..T, (2 * η * Real.exp (-2 * η * τ)) * W τ) +
      Real.exp (-2 * η * T) * Wb := by
  unfold expAvg
  have hint := expAvg_integrable_bdd hη hWm hWM
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Ioc_disjoint_Ioi_same
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (Ioc_subset_Ioi_self))
    (hint.mono_set (Ioi_subset_Ioi hT.le)),
    ← intervalIntegral.integral_of_le hT.le]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by rw [hbase τ (le_of_lt hτ)]]
  exact expAvg_tail_eq hη T Wb

/-! ### Section 2: Proof of `theorem_scalar1d_part_c_bounds` -/

/-- **Theorem 1(c) (Finite-band box bounds):**
For every 1D impedance profile `P`, every `Ω > 0`, and every band `[ω₁, ω₂]` (`ω₁ < ω₂`) with
center `ω₀ = (ω₁ + ω₂)/2` and half-width `Δ = (ω₂ - ω₁)/2`,
`cesaroAvg Ω (|A|²) ≤ π Z_b Re Y(Ω)` and
`(1/(ω₂ - ω₁)) ∫_{ω₁}^{ω₂} |A(ω)|² dω ≤ π Z_b Re Y(Δ - i ω₀)`. -/
theorem theorem_scalar1d_part_c_bounds (P : ImpedanceProfile1D) :
    (∀ Ω : ℝ, 0 < Ω →
      cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) ≤
        Real.pi * P.Z_b * (scalar1DMobility P (Ω : ℂ)).re) ∧
    (∀ ω₁ ω₂ : ℝ, ω₁ < ω₂ →
      (1 / (ω₂ - ω₁)) * ∫ ω in ω₁..ω₂, ‖scalar1DAmpFreq P ω‖ ^ 2 ≤
        Real.pi * P.Z_b *
          (scalar1DMobility P (((ω₂ - ω₁) / 2 : ℝ) - Complex.I * (((ω₁ + ω₂) / 2 : ℝ) : ℂ))).re) := by
  obtain ⟨⟨U, _hU_open, hU_sub, hY_diff, _hA_diff⟩, hY_pos, hamp_sq, hlor⟩ :=
    theorem_scalar1d_part_a P
  constructor
  · intro Ω hΩ
    obtain ⟨hInt, hEq, _⟩ := hlor Ω hΩ
    have hbox := lorentz_box_bound_oneSided hΩ (fun ω => sq_nonneg _) hInt
    rw [hEq] at hbox
    linarith
  · intro ω₁ ω₂ hω
    set Δ : ℝ := (ω₂ - ω₁) / 2
    set ω₀ : ℝ := (ω₁ + ω₂) / 2
    have hΔ : 0 < Δ := by simp only [Δ]; linarith
    have hholo : DifferentiableOn ℂ (scalar1DMobility P) {s : ℂ | 0 < s.re} :=
      hY_diff.mono fun s (hs : 0 < s.re) => hU_sub (show (0 : ℝ) ≤ s.re from le_of_lt hs)
    have hcont : ContinuousOn (scalar1DMobility P) {s : ℂ | 0 ≤ s.re} :=
      (hY_diff.mono hU_sub).continuousOn
    have hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (scalar1DMobility P s).re :=
      fun s hs => le_of_lt (hY_pos s hs)
    have hslope : Tendsto (fun η : ℝ => (scalar1DMobility P (η : ℂ)).re / η) atTop (𝓝 0) := by
      have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have hhi : Tendsto (fun η : ℝ => (1 / P.Z_min) * η⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (1 / P.Z_min)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
        have hre := (scalar1DMobility_pos_real P hη).2.1
        exact div_nonneg (le_of_lt hre) (le_of_lt hη)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
        have hle := (scalar1DMobility_pos_real P hη).2.2
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (le_of_lt hη))
    obtain ⟨hIntY, hEqY⟩ :=
      herglotz_halfPlane_poisson_continuous hholo hcont hpos hslope (η := Δ) (ξ := ω₀) hΔ
    have hIntA : Integrable (fun ω : ℝ =>
        (Δ / (Δ ^ 2 + (ω₀ - ω) ^ 2)) * ‖scalar1DAmpFreq P ω‖ ^ 2) volume := by
      have hEqFun : (fun ω : ℝ => (Δ / (Δ ^ 2 + (ω₀ - ω) ^ 2)) * ‖scalar1DAmpFreq P ω‖ ^ 2) =
          fun ω : ℝ => P.Z_b * ((Δ / (Δ ^ 2 + (ω₀ - ω) ^ 2)) *
            (scalar1DMobility P (-Complex.I * (ω : ℂ))).re) := by
        ext ω
        rw [hamp_sq ω]
        ring
      rw [hEqFun]
      exact hIntY.const_mul P.Z_b
    have hbox := lorentz_box_bound_interval hω (fun ω => sq_nonneg _) hIntA
    have hlorEq : lorentzAvgTwoSided Δ ω₀ (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) =
        P.Z_b * lorentzAvgTwoSided Δ ω₀ (fun ω => (scalar1DMobility P (-Complex.I * (ω : ℂ))).re) := by
      unfold lorentzAvgTwoSided
      have hEqFun : (fun ω : ℝ => (Δ / (Δ ^ 2 + (ω₀ - ω) ^ 2)) * ‖scalar1DAmpFreq P ω‖ ^ 2) =
          fun ω : ℝ => P.Z_b * ((Δ / (Δ ^ 2 + (ω₀ - ω) ^ 2)) *
            (scalar1DMobility P (-Complex.I * (ω : ℂ))).re) := by
        ext ω
        rw [hamp_sq ω]
        ring
      rw [hEqFun, integral_const_mul]
      ring
    rw [hlorEq, ← hEqY] at hbox
    simpa [Δ, ω₀, mul_assoc] using hbox

/-! ### Section 3: Exact two-layer formula and proof of `theorem_scalar1d_part_c_sharp` -/

private lemma tsum_pow_div_factorial_eq_exp (z : ℂ) :
    ∑' n : ℕ, z ^ n / (n.factorial : ℂ) = Complex.exp z := by
  have hsum_norm : Summable (fun n : ℕ => ‖z ^ n / (n.factorial : ℂ)‖) := by
    have hEq : (fun n : ℕ => ‖z ^ n / (n.factorial : ℂ)‖) =
        fun n : ℕ => ‖z‖ ^ n / (n.factorial : ℝ) := by
      ext n
      rw [norm_div, norm_pow, Complex.norm_natCast]
    rw [hEq]
    exact Real.summable_pow_div_factorial ‖z‖
  have hsum : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) := hsum_norm.of_norm
  let S : ℕ → ℝ → ℂ := fun N t =>
    ∑ n ∈ Finset.range N, ((t : ℂ) ^ n * z ^ n) / (n.factorial : ℂ)
  have hS_deriv : ∀ N : ℕ, ∀ t : ℝ, HasDerivAt (S (N + 1)) (z * S N t) t := by
    intro N
    induction N with
    | zero =>
      intro t
      have hEq : S 1 = fun _ : ℝ => (1 : ℂ) := by
        ext x; simp [S]
      have h0 : S 0 t = 0 := by simp [S]
      rw [hEq, h0, mul_zero]
      exact hasDerivAt_const t (1 : ℂ)
    | succ N ih =>
      intro t
      have hEq : S (N + 2) = fun x : ℝ =>
          S (N + 1) x + ((x : ℂ) ^ (N + 1) * z ^ (N + 1)) / (((N + 1).factorial : ℕ) : ℂ) := by
        ext x
        simp only [S, Finset.sum_range_succ]
      rw [hEq]
      have hterm : HasDerivAt (fun x : ℝ =>
          ((x : ℂ) ^ (N + 1) * z ^ (N + 1)) / (((N + 1).factorial : ℕ) : ℂ))
          (z * (((t : ℂ) ^ N * z ^ N) / (N.factorial : ℂ))) t := by
        have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := hasDerivAt_ofReal_aux t
        have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (N + 1))
            (((N + 1 : ℕ) : ℂ) * (t : ℂ) ^ N * 1) t := hof.pow (N + 1)
        have h1 := (hpow.mul_const (z ^ (N + 1))).div_const (((N + 1).factorial : ℕ) : ℂ)
        convert h1 using 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        have hne2 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        field_simp
        ring
      have hadd := (ih t).add hterm
      convert hadd using 1
      simp only [S, Finset.sum_range_succ, mul_add]
  have hprod_deriv : ∀ N : ℕ, ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * z) * S (N + 1) x)
        (-Complex.exp (-(t : ℂ) * z) * (((t : ℂ) ^ N * z ^ (N + 1)) / (N.factorial : ℂ))) t := by
    intro N t
    have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := hasDerivAt_ofReal_aux t
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * z))
        (Complex.exp (-(t : ℂ) * z) * (-1 * z)) t :=
      ((hof.neg).mul_const z).cexp
    have h1 := hexp.mul (hS_deriv N t)
    convert h1 using 1
    have hdiff : S (N + 1) t = S N t + ((t : ℂ) ^ N * z ^ N) / (N.factorial : ℂ) := by
      simp only [S, Finset.sum_range_succ]
    rw [hdiff]
    ring
  have hbound : ∀ N : ℕ,
      ‖Complex.exp (-z) * S (N + 1) 1 - 1‖ ≤
        Real.exp ‖z‖ * ‖z‖ * (‖z‖ ^ N / (N.factorial : ℝ)) := by
    intro N
    have hcont : Continuous (fun t : ℝ =>
        -Complex.exp (-(t : ℂ) * z) * (((t : ℂ) ^ N * z ^ (N + 1)) / (N.factorial : ℂ))) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hprod_deriv N t) (hcont.intervalIntegrable 0 1)
    have hval0 : Complex.exp (-(0 : ℝ) * z) * S (N + 1) 0 = 1 := by
      have hS0 : S (N + 1) 0 = 1 := by
        simp only [S, Complex.ofReal_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          simp [zero_pow hb]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
      simp [hS0]
    have hval1 : Complex.exp (-(1 : ℝ) * z) * S (N + 1) 1 = Complex.exp (-z) * S (N + 1) 1 := by
      simp
    rw [hval1, hval0] at hftc
    rw [← hftc]
    have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖-Complex.exp (-(t : ℂ) * z) * (((t : ℂ) ^ N * z ^ (N + 1)) / (N.factorial : ℂ))‖ ≤
          Real.exp ‖z‖ * ‖z‖ * (‖z‖ ^ N / (N.factorial : ℝ)) := by
      intro t ht
      rw [norm_mul, norm_neg, Complex.norm_exp, norm_div, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, Complex.norm_natCast]
      have hre : (-(t : ℂ) * z).re ≤ ‖z‖ := by
        calc (-(t : ℂ) * z).re ≤ ‖-(t : ℂ) * z‖ := Complex.re_le_norm _
          _ = t * ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos ht.1]
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
          _ = ‖z‖ := one_mul _
      have hexp_le : Real.exp (-(t : ℂ) * z).re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hre
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have htpow : t ^ N ≤ 1 := pow_le_one₀ ht0 ht.2
      have hfac_pos : (0 : ℝ) ≤ (N.factorial : ℝ) := by positivity
      calc Real.exp (-(t : ℂ) * z).re * (t ^ N * ‖z‖ ^ (N + 1) / (N.factorial : ℝ))
          ≤ Real.exp ‖z‖ * (1 * ‖z‖ ^ (N + 1) / (N.factorial : ℝ)) := by
            exact mul_le_mul hexp_le
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htpow (by positivity)) hfac_pos)
              (by positivity) (by positivity)
        _ = Real.exp ‖z‖ * ‖z‖ * (‖z‖ ^ N / (N.factorial : ℝ)) := by
            rw [pow_succ]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Real.exp ‖z‖ * ‖z‖ * (‖z‖ ^ N / (N.factorial : ℝ)))
      (fun t ht => by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hle t ht)
    simpa using hnorm
  have hlim_err : Tendsto (fun N : ℕ => ‖Complex.exp (-z) * S (N + 1) 1 - 1‖) atTop (𝓝 0) := by
    have hhi : Tendsto (fun N : ℕ => Real.exp ‖z‖ * ‖z‖ * (‖z‖ ^ N / (N.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using (Real.summable_pow_div_factorial ‖z‖).tendsto_atTop_zero.const_mul
        (Real.exp ‖z‖ * ‖z‖)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun N => norm_nonneg _) hbound
  have hlim_prod : Tendsto (fun N : ℕ => Complex.exp (-z) * S (N + 1) 1) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hlim_err
  have hlim_S : Tendsto (fun N : ℕ => S (N + 1) 1) atTop (𝓝 (Complex.exp z)) := by
    have h1 := hlim_prod.const_mul (Complex.exp z)
    simp only [mul_one, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul] at h1
    exact h1
  have hlim_tsum : Tendsto (fun N : ℕ => S (N + 1) 1) atTop
      (𝓝 (∑' n : ℕ, z ^ n / (n.factorial : ℂ))) := by
    have hEq : (fun N : ℕ => S (N + 1) 1) =
        fun N : ℕ => ∑ n ∈ Finset.range (N + 1), z ^ n / (n.factorial : ℂ) := by
      ext N; simp [S]
    rw [hEq]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim_tsum hlim_S

private lemma peanoBaker_const_1d {T Z : ℝ} (hT : 0 ≤ T) (hZ : Z ≠ 0) (s : ℂ)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ u ∈ Ico (0 : ℝ) T, A u = !![0, -(s / (Z : ℂ)); -(s * (Z : ℂ)), 0]) :
    peanoBaker A T =
      !![Complex.cosh (s * (T : ℂ)), -(1 / (Z : ℂ)) * Complex.sinh (s * (T : ℂ));
         -(Z : ℂ) * Complex.sinh (s * (T : ℂ)), Complex.cosh (s * (T : ℂ))] := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  let M_term : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun n τ =>
    if Even n then
      !![(s * (τ : ℂ)) ^ n / (n.factorial : ℂ), 0;
         0, (s * (τ : ℂ)) ^ n / (n.factorial : ℂ)]
    else
      !![0, -(1 / (Z : ℂ)) * ((s * (τ : ℂ)) ^ n / (n.factorial : ℂ));
         -(Z : ℂ) * ((s * (τ : ℂ)) ^ n / (n.factorial : ℂ)), 0]
  have hterm : ∀ (n : ℕ) (τ : ℝ), τ ∈ Icc (0 : ℝ) T → peanoBakerTerm A n τ = M_term n τ := by
    intro n
    induction n with
    | zero =>
      intro τ _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [peanoBakerTerm, M_term]
    | succ n ih =>
      intro τ hτ
      have hint_pow : ∫ u in (0 : ℝ)..τ, (u : ℂ) ^ n = (τ : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
        have h1 : (fun u : ℝ => (u : ℂ) ^ n) = fun u : ℝ => ((u ^ n : ℝ) : ℂ) := by
          ext u; simp
        rw [h1, intervalIntegral.integral_ofReal, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero]
        push_cast
        rfl
      have hcongr_int : ∀ i j : Fin 2,
          peanoBakerTerm A (n + 1) τ i j =
            ∫ u in (0 : ℝ)..τ,
              (!![0, -(s / (Z : ℂ)); -(s * (Z : ℂ)), 0] * M_term n u) i j := by
        intro i j
        simp only [peanoBakerTerm, Matrix.of_apply]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_ne_volume T] with u huT huI
        rw [uIoc_of_le hτ.1] at huI
        have hu_icc : u ∈ Icc (0 : ℝ) T := ⟨le_of_lt huI.1, huI.2.trans hτ.2⟩
        have hu_ico : u ∈ Ico (0 : ℝ) T := ⟨hu_icc.1, lt_of_le_of_ne hu_icc.2 huT⟩
        rw [hA u hu_ico, ih u hu_icc]
      have hfac : ((n.factorial : ℂ) * ((n + 1 : ℕ) : ℂ)) = ((n + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1c : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      by_cases hn : Even n
      · have hn1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
        ext i j
        rw [hcongr_int i j]
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
        · simp [M_term, hn, hn1, Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11]
        · simp only [M_term, hn, hn1, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
            mat2_00, mat2_01, mat2_10, mat2_11, zero_mul, mul_zero, zero_add]
          have hpull : (fun u : ℝ => -(s / (Z : ℂ)) * ((s * (u : ℂ)) ^ n / (n.factorial : ℂ))) =
              fun u : ℝ => (-(1 / (Z : ℂ)) * (s ^ (n + 1) / (n.factorial : ℂ))) * (u : ℂ) ^ n := by
            ext u; rw [mul_pow, pow_succ]; field_simp [hZc, hfn]
          rw [hpull, intervalIntegral.integral_const_mul, hint_pow, mul_pow, ← hfac]
          field_simp [hZc, hfn, hn1c]
        · simp only [M_term, hn, hn1, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
            mat2_00, mat2_01, mat2_10, mat2_11, zero_mul, mul_zero, add_zero]
          have hpull : (fun u : ℝ => -(s * (Z : ℂ)) * ((s * (u : ℂ)) ^ n / (n.factorial : ℂ))) =
              fun u : ℝ => (-(Z : ℂ) * (s ^ (n + 1) / (n.factorial : ℂ))) * (u : ℂ) ^ n := by
            ext u; rw [mul_pow, pow_succ]; field_simp [hfn]
          rw [hpull, intervalIntegral.integral_const_mul, hint_pow, mul_pow, ← hfac]
          field_simp [hfn, hn1c]
        · simp [M_term, hn, hn1, Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11]
      · have hn1 : Even (n + 1) := by rwa [Nat.even_add_one]
        ext i j
        rw [hcongr_int i j]
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
        · simp only [M_term, hn, hn1, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
            mat2_00, mat2_01, mat2_10, mat2_11, zero_mul, mul_zero, zero_add]
          have hpull : (fun u : ℝ => -(s / (Z : ℂ)) *
              (-(Z : ℂ) * ((s * (u : ℂ)) ^ n / (n.factorial : ℂ)))) =
              fun u : ℝ => (s ^ (n + 1) / (n.factorial : ℂ)) * (u : ℂ) ^ n := by
            ext u; rw [mul_pow, pow_succ]; field_simp [hZc, hfn]
          rw [hpull, intervalIntegral.integral_const_mul, hint_pow, mul_pow, ← hfac]
          field_simp [hfn, hn1c]
        · simp [M_term, hn, hn1, Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11]
        · simp [M_term, hn, hn1, Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11]
        · simp only [M_term, hn, hn1, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
            mat2_00, mat2_01, mat2_10, mat2_11, zero_mul, mul_zero, add_zero]
          have hpull : (fun u : ℝ => -(s * (Z : ℂ)) *
              (-(1 / (Z : ℂ)) * ((s * (u : ℂ)) ^ n / (n.factorial : ℂ)))) =
              fun u : ℝ => (s ^ (n + 1) / (n.factorial : ℂ)) * (u : ℂ) ^ n := by
            ext u; rw [mul_pow, pow_succ]; field_simp [hZc, hfn]
          rw [hpull, intervalIntegral.integral_const_mul, hint_pow, mul_pow, ← hfac]
          field_simp [hfn, hn1c]
  set w : ℂ := s * (T : ℂ)
  have hsum_pos : Summable (fun n : ℕ => w ^ n / (n.factorial : ℂ)) := by
    apply Summable.of_norm
    simpa [norm_div, norm_pow, Complex.norm_natCast] using Real.summable_pow_div_factorial ‖w‖
  have hsum_neg : Summable (fun n : ℕ => (-w) ^ n / (n.factorial : ℂ)) := by
    apply Summable.of_norm
    simpa [norm_div, norm_pow, Complex.norm_natCast] using Real.summable_pow_div_factorial ‖-w‖
  have heven_sum : (∑' n : ℕ, if Even n then w ^ n / (n.factorial : ℂ) else 0) =
      Complex.cosh w := by
    have hEq : (fun n : ℕ => if Even n then w ^ n / (n.factorial : ℂ) else 0) =
        fun n : ℕ => (w ^ n / (n.factorial : ℂ) + (-w) ^ n / (n.factorial : ℂ)) / 2 := by
      ext n
      by_cases hn : Even n
      · rw [if_pos hn, hn.neg_pow]; ring
      · rw [if_neg hn, (Nat.not_even_iff_odd.mp hn).neg_pow]; ring
    rw [hEq, tsum_div_const, hsum_pos.tsum_add hsum_neg,
      tsum_pow_div_factorial_eq_exp w, tsum_pow_div_factorial_eq_exp (-w), Complex.cosh]
  have hodd_sum : (∑' n : ℕ, if Even n then 0 else w ^ n / (n.factorial : ℂ)) =
      Complex.sinh w := by
    have hEq : (fun n : ℕ => if Even n then 0 else w ^ n / (n.factorial : ℂ)) =
        fun n : ℕ => (w ^ n / (n.factorial : ℂ) - (-w) ^ n / (n.factorial : ℂ)) / 2 := by
      ext n
      by_cases hn : Even n
      · rw [if_pos hn, hn.neg_pow]; ring
      · rw [if_neg hn, (Nat.not_even_iff_odd.mp hn).neg_pow]; ring
    rw [hEq, tsum_div_const, hsum_pos.tsum_sub hsum_neg,
      tsum_pow_div_factorial_eq_exp w, tsum_pow_div_factorial_eq_exp (-w), Complex.sinh]
  ext i j
  simp only [peanoBaker, Matrix.of_apply]
  have hT_mem : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  simp_rw [hterm _ T hT_mem]
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
  · have hEq : (fun n : ℕ => M_term n T 0 0) =
        fun n : ℕ => if Even n then w ^ n / (n.factorial : ℂ) else 0 := by
      ext n; by_cases hn : Even n <;> simp [M_term, hn, w, mat2_00]
    rw [hEq, heven_sum]; simp
  · have hEq : (fun n : ℕ => M_term n T 0 1) =
        fun n : ℕ => -(1 / (Z : ℂ)) * (if Even n then 0 else w ^ n / (n.factorial : ℂ)) := by
      ext n; by_cases hn : Even n <;> simp [M_term, hn, w, mat2_01]
    rw [hEq, tsum_mul_left, hodd_sum]; simp
  · have hEq : (fun n : ℕ => M_term n T 1 0) =
        fun n : ℕ => -(Z : ℂ) * (if Even n then 0 else w ^ n / (n.factorial : ℂ)) := by
      ext n; by_cases hn : Even n <;> simp [M_term, hn, w, mat2_10]
    rw [hEq, tsum_mul_left, hodd_sum]; simp
  · have hEq : (fun n : ℕ => M_term n T 1 1) =
        fun n : ℕ => if Even n then w ^ n / (n.factorial : ℂ) else 0 := by
      ext n; by_cases hn : Even n <;> simp [M_term, hn, w, mat2_11]
    rw [hEq, heven_sum]; simp

private lemma twoLayer_fundMat (τ₁ τ₂ Z₁ Z₂ Z_b : ℝ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hZb : 0 < Z_b) (s : ℂ) :
    let P := twoLayerProfile τ₁ τ₂ Z₁ Z₂ Z_b hτ₁ hτ₂ hZ₁ hZ₂ hZb
    let c₁ := Complex.cosh (s * (τ₁ : ℂ))
    let s₁ := Complex.sinh (s * (τ₁ : ℂ))
    let c₂ := Complex.cosh (s * (τ₂ : ℂ))
    let s₂ := Complex.sinh (s * (τ₂ : ℂ))
    scalar1DFundMat P s P.T =
      !![c₁ * c₂ + ((Z₁ : ℂ) / (Z₂ : ℂ)) * s₁ * s₂,
         -((1 / (Z₁ : ℂ)) * s₁ * c₂ + (1 / (Z₂ : ℂ)) * c₁ * s₂);
         -((Z₁ : ℂ) * s₁ * c₂ + (Z₂ : ℂ) * c₁ * s₂),
         c₁ * c₂ + ((Z₂ : ℂ) / (Z₁ : ℂ)) * s₁ * s₂] := by
  intro P c₁ s₁ c₂ s₂
  have hP_T : P.T = τ₁ + τ₂ := rfl
  have hM_meas : ∀ i j : Fin 2, Measurable (fun τ => scalar1DMatrix P s τ i j) := by
    intro i j
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [scalar1DMatrix, mat2_00, mat2_01, mat2_10, mat2_11]
    · exact measurable_const
    · exact (measurable_const.div (Complex.continuous_ofReal.measurable.comp P.hZ_meas)).neg
    · exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp P.hZ_meas)).neg
    · exact measurable_const
  set M_bd : ℝ := ‖s‖ / P.Z_min + ‖s‖ * P.Z_max
  have hM_nonneg : 0 ≤ M_bd := by
    have hZmin : 0 < P.Z_min := P.hZ_min
    have hZmax : 0 < P.Z_max := P.hZ_min.trans_le (P.hZ_b.1.trans P.hZ_b.2)
    positivity
  have hZ_all : ∀ τ : ℝ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max := by
    intro τ
    simp only [P, twoLayerProfile]
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
             le_trans (le_max_left _ _) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (min_le_right _ _),
             le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hM_bound : ∀ τ ∈ Icc (0 : ℝ) P.T, ∀ i j : Fin 2, ‖scalar1DMatrix P s τ i j‖ ≤ M_bd := by
    intro τ _ i j
    have ⟨hlo, hhi⟩ := hZ_all τ
    have hZpos : 0 < P.Z τ := P.hZ_min.trans_le hlo
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [scalar1DMatrix, mat2_00, mat2_01, mat2_10, mat2_11]
    · simpa using hM_nonneg
    · rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
      have h1 : ‖s‖ / P.Z τ ≤ ‖s‖ / P.Z_min :=
        div_le_div_of_nonneg_left (norm_nonneg s) P.hZ_min hlo
      have h2 : 0 ≤ ‖s‖ * P.Z_max := by
        have := P.hZ_min.trans_le (P.hZ_b.1.trans P.hZ_b.2)
        positivity
      linarith
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
      have h1 : ‖s‖ * P.Z τ ≤ ‖s‖ * P.Z_max :=
        mul_le_mul_of_nonneg_left hhi (norm_nonneg s)
      have h2 : 0 ≤ ‖s‖ / P.Z_min := div_nonneg (norm_nonneg s) P.hZ_min.le
      linarith
    · simpa using hM_nonneg
  have hsplit := peanoBaker_split (hT := P.hT.le) (hM := hM_nonneg)
    (hτ₀ := ⟨hτ₁.le, by rw [hP_T]; linarith⟩) hM_meas hM_bound
  have h1 : peanoBaker (scalar1DMatrix P s) τ₁ =
      !![c₁, -(1 / (Z₁ : ℂ)) * s₁; -(Z₁ : ℂ) * s₁, c₁] := by
    apply peanoBaker_const_1d hτ₁.le hZ₁.ne' s
    intro u hu
    simp [P, twoLayerProfile, scalar1DMatrix, hu.2]
  have h2 : peanoBaker (fun u => scalar1DMatrix P s (τ₁ + u)) (P.T - τ₁) =
      !![c₂, -(1 / (Z₂ : ℂ)) * s₂; -(Z₂ : ℂ) * s₂, c₂] := by
    have hsub : P.T - τ₁ = τ₂ := by rw [hP_T]; ring
    rw [hsub]
    apply peanoBaker_const_1d hτ₂.le hZ₂.ne' s
    intro u hu
    have hnot : ¬ (τ₁ + u < τ₁) := by linarith [hu.1]
    have hlt : τ₁ + u < τ₁ + τ₂ := by linarith [hu.2]
    simp [P, twoLayerProfile, scalar1DMatrix, hnot, hlt]
  unfold scalar1DFundMat
  rw [hsplit, h1, h2]
  ext i j
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11] <;> ring

private lemma complex_cosh_neg_I_mul (x : ℝ) :
    Complex.cosh (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) := by
  rw [Complex.cosh]
  have h1 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : -(-Complex.I * (x : ℂ)) = (x : ℂ) * Complex.I := by ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
  simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma complex_sinh_neg_I_mul (x : ℝ) :
    Complex.sinh (-Complex.I * (x : ℂ)) = -Complex.I * (Real.sin x : ℂ) := by
  rw [Complex.sinh]
  have h1 : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : -(-Complex.I * (x : ℂ)) = (x : ℂ) * Complex.I := by ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
  simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg]
  push_cast
  ring

set_option maxHeartbeats 400000 in
/-- **Theorem 1(c) (Sharpness of constant `π` in two-layer stacks):**
For every `Ω > 0` and every `ε > 0`, there exists a two-layer stack `twoLayerProfile` whose
unweighted box average on `[0, Ω]` exceeds `(π - ε) Z_b Re Y(Ω)`. -/
theorem theorem_scalar1d_part_c_sharp (Ω : ℝ) (hΩ : 0 < Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ (τ₁ τ₂ Z₁ Z₂ Z_b : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
      (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hZb : 0 < Z_b),
      let P := twoLayerProfile τ₁ τ₂ Z₁ Z₂ Z_b hτ₁ hτ₂ hZ₁ hZ₂ hZb
      (Real.pi - ε) * P.Z_b * (scalar1DMobility P (Ω : ℂ)).re <
        cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hpi_sub_pos : 0 < Real.pi - ε₀ := by
    have : ε₀ ≤ 1 := min_le_right _ _
    linarith [Real.pi_gt_three]
  let Lfun : ℝ → ℝ := fun d =>
    (Real.pi - ε₀) * ((d + (1 + d) ^ 3) / (1 + (1 - d) ^ 2))
  let Rfun : ℝ → ℝ := fun d =>
    (Real.pi / 2 - d) * ((2 * (1 - d) ^ 2) / ((1 + d) ^ 2 * (2 - 3 * d / 2) * (1 - d / 2)))
  have hcont_diff : ContinuousAt (fun d => Rfun d - Lfun d) 0 := by
    have hR : ContinuousAt Rfun 0 := by
      unfold Rfun
      apply ContinuousAt.mul
      · exact continuousAt_const.sub continuousAt_id
      · apply ContinuousAt.div
        · exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)
        · exact (((continuousAt_const.add continuousAt_id).pow 2).mul
            (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const 2))).mul
            (continuousAt_const.sub (continuousAt_id.div_const 2))
        · norm_num
    have hL : ContinuousAt Lfun 0 := by
      unfold Lfun
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.div
      · exact continuousAt_id.add ((continuousAt_const.add continuousAt_id).pow 3)
      · exact continuousAt_const.add ((continuousAt_const.sub continuousAt_id).pow 2)
      · norm_num
    exact hR.sub hL
  have hval0 : 0 < Rfun 0 - Lfun 0 := by
    simp only [Rfun, Lfun]
    ring_nf
    linarith
  have hev_d := hcont_diff.eventually (Ioi_mem_nhds hval0)
  rw [Metric.eventually_nhds_iff] at hev_d
  obtain ⟨r, hr_pos, hr⟩ := hev_d
  set δ : ℝ := min (1 / 8) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hLR : Lfun δ < Rfun δ := by
    have hdist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have := hr hdist
    linarith
  set ω_r : ℝ := (1 - δ) * Ω
  set h : ℝ := (δ / 2) * Ω
  have h1d_pos : 0 < 1 - δ := by linarith
  have hωr_pos : 0 < ω_r := mul_pos h1d_pos hΩ
  have hh_pos : 0 < h := by positivity
  have hsub_pos : 0 < ω_r - h := by
    simp only [ω_r, h]
    nlinarith
  have hadd_lt : ω_r + h < Ω := by
    simp only [ω_r, h]
    nlinarith
  -- Choose Z_b large enough for both the arctan factor and the N(Ω) tail
  have hatan_lim : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) := by
    first
    | exact Real.tendsto_arctan_atTop
    | exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hatan := hatan_lim.eventually
    (Ioi_mem_nhds (by linarith : Real.pi / 2 - δ < Real.pi / 2))
  rw [Filter.eventually_atTop] at hatan
  obtain ⟨M_atan, hM_atan⟩ := hatan
  set k_atan : ℝ := (2 * ω_r + h) * h / (ω_r ^ 2 * (ω_r + h))
  have hk_atan_pos : 0 < k_atan := by positivity
  set Z_b : ℝ := max 1 (max ((max M_atan 0 + 1) / k_atan)
    (((1 + δ) ^ 2 + 1) * ω_r ^ 2 / (δ * Ω)))
  have hZb_pos : 0 < Z_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hZb_atan : M_atan ≤ Z_b * k_atan := by
    have h1 : (max M_atan 0 + 1) / k_atan ≤ Z_b :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : max M_atan 0 + 1 ≤ Z_b * k_atan := (div_le_iff₀ hk_atan_pos).mp h1
    linarith [le_max_left M_atan 0]
  have hZb_tail : ((1 + δ) ^ 2 + 1) / Z_b ≤ δ * (Ω / ω_r ^ 2) := by
    have h1 : ((1 + δ) ^ 2 + 1) * ω_r ^ 2 / (δ * Ω) ≤ Z_b :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : ((1 + δ) ^ 2 + 1) * ω_r ^ 2 ≤ Z_b * (δ * Ω) :=
      (div_le_iff₀ (by positivity : 0 < δ * Ω)).mp h1
    rw [div_le_iff₀ hZb_pos, show δ * (Ω / ω_r ^ 2) * Z_b = (Z_b * (δ * Ω)) / ω_r ^ 2 by ring,
      le_div_iff₀ (by positivity : 0 < ω_r ^ 2)]
    exact h2
  -- Choose τ small enough for all error estimates
  set C₀ : ℝ := Ω ^ 2 + Ω ^ 4 / (3 * ω_r ^ 2)
  have hC₀_pos : 0 < C₀ := by positivity
  set τ_bound : ℝ := min (min (1 / (2 * Ω)) (δ / Ω))
    (min (min (Real.sqrt (δ / 3) / ω_r) (Real.sqrt δ / ω_r))
         (Real.sqrt (Real.sqrt (δ * ω_r ^ 2 / (1 + 1 / δ)) / (Z_b * C₀))))
  have hτ_bound_pos : 0 < τ_bound := by
    have h1 : 0 < 1 / (2 * Ω) := by positivity
    have h2 : 0 < δ / Ω := by positivity
    have h3 : 0 < Real.sqrt (δ / 3) / ω_r := by positivity
    have h4 : 0 < Real.sqrt δ / ω_r := by positivity
    have h5 : 0 < Real.sqrt (Real.sqrt (δ * ω_r ^ 2 / (1 + 1 / δ)) / (Z_b * C₀)) := by
      apply Real.sqrt_pos.mpr
      apply div_pos
      · exact Real.sqrt_pos.mpr (by positivity)
      · positivity
    exact lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) h5)
  set τ : ℝ := τ_bound / 2
  have hτ_pos : 0 < τ := by positivity
  have hτ_le : τ ≤ τ_bound := by simp only [τ]; linarith
  have hΩτ_half : Ω * τ ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * Ω) := hτ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Ω)).mp h1
    linarith
  have hΩτ_δ : Ω * τ ≤ δ := by
    have h1 : τ ≤ δ / Ω := hτ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ hΩ).mp h1
    linarith
  have hωrτ_sq_third : ω_r ^ 2 * τ ^ 2 ≤ δ / 3 := by
    have h1 : τ ≤ Real.sqrt (δ / 3) / ω_r :=
      hτ_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : ω_r * τ ≤ Real.sqrt (δ / 3) := by
      have := (le_div_iff₀ hωr_pos).mp h1; linarith
    have h3 : (ω_r * τ) ^ 2 ≤ (Real.sqrt (δ / 3)) ^ 2 :=
      sq_le_sq' (by linarith [mul_pos hωr_pos hτ_pos, Real.sqrt_nonneg (δ / 3)]) h2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
    exact h3
  have hωrτ_sq_δ : ω_r ^ 2 * τ ^ 2 ≤ δ := by linarith
  have hτ_err : (1 + 1 / δ) * (Z_b * C₀ * τ ^ 2) ^ 2 ≤ δ * ω_r ^ 2 := by
    set s₁ : ℝ := Real.sqrt (δ * ω_r ^ 2 / (1 + 1 / δ))
    set s₂ : ℝ := Real.sqrt (s₁ / (Z_b * C₀))
    have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
    have hs₂_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
    have h1 : τ ≤ s₂ := hτ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : τ ^ 2 ≤ s₁ / (Z_b * C₀) := by
      have hsq : τ ^ 2 ≤ s₂ ^ 2 := sq_le_sq' (by linarith) h1
      have hs₂_sq : s₂ ^ 2 = s₁ / (Z_b * C₀) := Real.sq_sqrt (by positivity)
      rwa [hs₂_sq] at hsq
    have h3 : Z_b * C₀ * τ ^ 2 ≤ s₁ := by
      have := (le_div_iff₀ (by positivity : 0 < Z_b * C₀)).mp h2; linarith
    have h4 : (Z_b * C₀ * τ ^ 2) ^ 2 ≤ δ * ω_r ^ 2 / (1 + 1 / δ) := by
      have hnn : 0 ≤ Z_b * C₀ * τ ^ 2 := by positivity
      have hsq : (Z_b * C₀ * τ ^ 2) ^ 2 ≤ s₁ ^ 2 := sq_le_sq' (by linarith) h3
      have hs₁_sq : s₁ ^ 2 = δ * ω_r ^ 2 / (1 + 1 / δ) := Real.sq_sqrt (by positivity)
      rwa [hs₁_sq] at hsq
    have h5 := (le_div_iff₀ (by positivity : 0 < 1 + 1 / δ)).mp h4
    linarith
  set Z₁ : ℝ := 1 / τ
  set Z₂ : ℝ := ω_r ^ 2 * τ
  have hZ₁_pos : 0 < Z₁ := by positivity
  have hZ₂_pos : 0 < Z₂ := by positivity
  refine ⟨τ, τ, Z₁, Z₂, Z_b, hτ_pos, hτ_pos, hZ₁_pos, hZ₂_pos, hZb_pos, ?_⟩
  set P := twoLayerProfile τ τ Z₁ Z₂ Z_b hτ_pos hτ_pos hZ₁_pos hZ₂_pos hZb_pos
  -- Step 1: Upper bound on P.Z_b * (scalar1DMobility P (Ω : ℂ)).re
  have hY_upper : P.Z_b * (scalar1DMobility P (Ω : ℂ)).re ≤
      (Z_b / Ω) * ((δ + (1 + δ) ^ 3) / (1 + (1 - δ) ^ 2)) := by
    have hΦ := twoLayer_fundMat τ τ Z₁ Z₂ Z_b hτ_pos hτ_pos hZ₁_pos hZ₂_pos hZb_pos (Ω : ℂ)
    set c : ℝ := Real.cosh (Ω * τ)
    set sh : ℝ := Real.sinh (Ω * τ)
    have hc_eq : Complex.cosh ((Ω : ℂ) * (τ : ℂ)) = (c : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    have hsh_eq : Complex.sinh ((Ω : ℂ) * (τ : ℂ)) = (sh : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    have hD_eq : scalar1DDenom P (Ω : ℂ) =
        ((Z_b * (c ^ 2 + (Z₁ / Z₂) * sh ^ 2) + (Z₁ * sh * c + Z₂ * c * sh) : ℝ) : ℂ) := by
      unfold scalar1DDenom
      rw [hΦ]
      simp only [P, twoLayerProfile, hc_eq, hsh_eq, mat2_00, mat2_10]
      push_cast
      ring
    have hN_eq : scalar1DFundMat P (Ω : ℂ) P.T 1 1 -
        (P.Z_b : ℂ) * scalar1DFundMat P (Ω : ℂ) P.T 0 1 =
        (((c ^ 2 + (Z₂ / Z₁) * sh ^ 2) + Z_b * ((1 / Z₁) * sh * c + (1 / Z₂) * c * sh) : ℝ) : ℂ) := by
      rw [hΦ]
      simp only [P, twoLayerProfile, hc_eq, hsh_eq, mat2_11, mat2_01]
      push_cast
      ring
    set D_r : ℝ := Z_b * (c ^ 2 + (Z₁ / Z₂) * sh ^ 2) + (Z₁ * sh * c + Z₂ * c * sh)
    set N_r : ℝ := (c ^ 2 + (Z₂ / Z₁) * sh ^ 2) + Z_b * ((1 / Z₁) * sh * c + (1 / Z₂) * c * sh)
    have hY_re : (scalar1DMobility P (Ω : ℂ)).re = N_r / D_r := by
      unfold scalar1DMobility
      rw [hN_eq, hD_eq, ← Complex.ofReal_div, Complex.ofReal_re]
    have hc_ge : 1 ≤ c := one_le_cosh' (Ω * τ)
    have hsh_ge : Ω * τ ≤ sh := le_sinh_of_nonneg' (by positivity)
    have hsh_pos : 0 < sh := lt_of_lt_of_le (by positivity) hsh_ge
    have hD_lb : Z_b * (1 + Ω ^ 2 / ω_r ^ 2) ≤ D_r := by
      have hterm1 : Ω ^ 2 / ω_r ^ 2 ≤ (Z₁ / Z₂) * sh ^ 2 := by
        have hEq : (Z₁ / Z₂) * sh ^ 2 = (sh / τ) ^ 2 / ω_r ^ 2 := by
          simp only [Z₁, Z₂]; field_simp <;> ring
        rw [hEq]
        have hsh_div : Ω ≤ sh / τ := (le_div_iff₀ hτ_pos).mpr hsh_ge
        have hsq : Ω ^ 2 ≤ (sh / τ) ^ 2 := sq_le_sq' (by linarith) hsh_div
        exact div_le_div_of_nonneg_right hsq (sq_nonneg ω_r)
      have hc2 : 1 ≤ c ^ 2 := by nlinarith only [hc_ge]
      have hrest : 0 ≤ Z₁ * sh * c + Z₂ * c * sh := by positivity
      have hZbm : Z_b * (1 + Ω ^ 2 / ω_r ^ 2) ≤ Z_b * (c ^ 2 + (Z₁ / Z₂) * sh ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hc2 hterm1) hZb_pos.le
      simp only [D_r]
      linarith
    have hD_pos : 0 < D_r := lt_of_lt_of_le (by positivity) hD_lb
    have hc_ub : c ≤ 1 + δ := (cosh_le_one_add' (by positivity) hΩτ_half).trans (by linarith)
    have hsh_ub : sh / τ ≤ (1 + δ) * Ω := by
      have h1 : sh ≤ Ω * τ * (1 + Ω * τ) := sinh_le_mul_one_add' (by positivity) hΩτ_half
      rw [div_le_iff₀ hτ_pos]
      calc sh ≤ Ω * τ * (1 + Ω * τ) := h1
        _ ≤ Ω * τ * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith [hΩτ_δ]) (by positivity)
        _ = (1 + δ) * Ω * τ := by ring
    have hsh_le1 : sh ≤ 1 := by
      have h1 : sh ≤ Ω * τ * (1 + Ω * τ) := sinh_le_mul_one_add' (by positivity) hΩτ_half
      calc sh ≤ Ω * τ * (1 + Ω * τ) := h1
        _ ≤ (1 / 2) * (1 + 1 / 2) := mul_le_mul hΩτ_half (by linarith [hΩτ_half]) (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    have hN_ub : N_r ≤ Z_b * (δ + (1 + δ) ^ 3) * (Ω / ω_r ^ 2) := by
      have h1 : c ^ 2 ≤ (1 + δ) ^ 2 := sq_le_sq' (by linarith) hc_ub
      have h2 : (Z₂ / Z₁) * sh ^ 2 ≤ 1 := by
        have hEq : (Z₂ / Z₁) * sh ^ 2 = (ω_r ^ 2 * τ ^ 2) * sh ^ 2 := by
          simp only [Z₁, Z₂]; field_simp <;> ring
        rw [hEq]
        have hsh2 : sh ^ 2 ≤ 1 := by nlinarith only [hsh_pos, hsh_le1]
        calc (ω_r ^ 2 * τ ^ 2) * sh ^ 2 ≤ (ω_r ^ 2 * τ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hsh2 (by positivity)
          _ ≤ 1 := by linarith [hωrτ_sq_δ]
      have h3 : (1 / Z₁) * sh * c + (1 / Z₂) * c * sh =
          c * (sh / τ) * (τ ^ 2 + 1 / ω_r ^ 2) := by
        simp only [Z₁, Z₂]; field_simp <;> ring
      have h4 : τ ^ 2 + 1 / ω_r ^ 2 ≤ (1 + δ) / ω_r ^ 2 := by
        have hτ2 : τ ^ 2 ≤ δ / ω_r ^ 2 :=
          (le_div_iff₀ (by positivity : 0 < ω_r ^ 2)).mpr (by rw [mul_comm]; exact hωrτ_sq_δ)
        rw [add_div]
        linarith
      have h5 : c * (sh / τ) * (τ ^ 2 + 1 / ω_r ^ 2) ≤ (1 + δ) ^ 3 * (Ω / ω_r ^ 2) := by
        have hcs : c * (sh / τ) ≤ (1 + δ) * ((1 + δ) * Ω) :=
          mul_le_mul hc_ub hsh_ub (by positivity) (by positivity)
        have hprod := mul_le_mul hcs h4 (by positivity) (by positivity)
        linarith [show (1 + δ) * ((1 + δ) * Ω) * ((1 + δ) / ω_r ^ 2) =
          (1 + δ) ^ 3 * (Ω / ω_r ^ 2) by ring]
      have h6 : (1 + δ) ^ 2 + 1 ≤ Z_b * (δ * (Ω / ω_r ^ 2)) := by
        have h := (div_le_iff₀ hZb_pos).mp hZb_tail
        linarith
      have h5' := mul_le_mul_of_nonneg_left h5 hZb_pos.le
      simp only [N_r]
      rw [h3]
      linarith
    have hPZb : P.Z_b = Z_b := rfl
    rw [hPZb, hY_re]
    calc Z_b * (N_r / D_r)
        ≤ Z_b * (N_r / (Z_b * (1 + Ω ^ 2 / ω_r ^ 2))) := by
          have hN_nonneg : 0 ≤ N_r := by positivity
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hN_nonneg (by positivity) hD_lb) hZb_pos.le
      _ = N_r / (1 + Ω ^ 2 / ω_r ^ 2) := by
          field_simp <;> ring
      _ ≤ (Z_b * (δ + (1 + δ) ^ 3) * (Ω / ω_r ^ 2)) / (1 + Ω ^ 2 / ω_r ^ 2) := by
          exact div_le_div_of_nonneg_right hN_ub (by positivity)
      _ = (Z_b / Ω) * ((δ + (1 + δ) ^ 3) / (1 + (1 - δ) ^ 2)) := by
          have h1 : 1 + (1 - δ) ^ 2 ≠ 0 := by positivity
          have h1d : 1 - δ ≠ 0 := by linarith
          simp only [ω_r]
          field_simp [h1, h1d] <;> ring
  -- Step 2: Lower bound on cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2)
  set A_c : ℝ := (1 + δ) * Z_b * (2 * ω_r + h) / ω_r ^ 2
  set B_c : ℝ := (1 + δ) * (ω_r + h)
  have hAc_pos : 0 < A_c := by positivity
  have hBc_pos : 0 < B_c := by positivity
  have hamp_pw : ∀ ω ∈ Icc (ω_r - h) (ω_r + h),
      Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2) ≤ ‖scalar1DAmpFreq P ω‖ ^ 2 := by
    intro ω hωI
    have hω_pos : 0 < ω := lt_of_lt_of_le hsub_pos hωI.1
    have hω_le_Ω : ω ≤ Ω := hωI.2.trans (le_of_lt hadd_lt)
    have hΦ := twoLayer_fundMat τ τ Z₁ Z₂ Z_b hτ_pos hτ_pos hZ₁_pos hZ₂_pos hZb_pos
      (-Complex.I * (ω : ℂ))
    have hc_eq : Complex.cosh (-Complex.I * (ω : ℂ) * (τ : ℂ)) = (Real.cos (ω * τ) : ℂ) := by
      have hmul : -Complex.I * (ω : ℂ) * (τ : ℂ) = -Complex.I * ((ω * τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, complex_cosh_neg_I_mul]
    have hsh_eq : Complex.sinh (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
        -Complex.I * (Real.sin (ω * τ) : ℂ) := by
      have hmul : -Complex.I * (ω : ℂ) * (τ : ℂ) = -Complex.I * ((ω * τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, complex_sinh_neg_I_mul]
    set Cω : ℝ := Real.cos (ω * τ)
    set Sω : ℝ := Real.sin (ω * τ)
    set reD : ℝ := Z_b * (Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2)
    set imD : ℝ := -(Cω * (Sω / τ) * (1 + ω_r ^ 2 * τ ^ 2))
    have hD_eq : scalar1DDenom P (-Complex.I * (ω : ℂ)) = (reD : ℂ) + (imD : ℂ) * Complex.I := by
      unfold scalar1DDenom
      rw [hΦ]
      simp only [P, twoLayerProfile, hc_eq, hsh_eq, mat2_00, mat2_10,
        reD, imD, Cω, Sω, Z₁, Z₂]
      push_cast
      have hmul_s : ∀ a : ℂ, a * (-Complex.I * Complex.sin ((ω : ℂ) * (τ : ℂ))) *
          (-Complex.I * Complex.sin ((ω : ℂ) * (τ : ℂ))) = -a * Complex.sin ((ω : ℂ) * (τ : ℂ)) ^ 2 :=
        fun a => by linear_combination a * Complex.sin ((ω : ℂ) * (τ : ℂ)) ^ 2 * Complex.I_sq
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
      have hωrc : (ω_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωr_pos.ne'
      rw [hmul_s]
      field_simp [hτc, hωrc] <;> ring
    have hD_norm_sq : ‖scalar1DDenom P (-Complex.I * (ω : ℂ))‖ ^ 2 = reD ^ 2 + imD ^ 2 := by
      rw [hD_eq]
      first | rw [Complex.sq_norm] | rw [← Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_apply]
      simp [sq]
    have hD_ne : scalar1DDenom P (-Complex.I * (ω : ℂ)) ≠ 0 :=
      scalar1DDenom_ne_zero P (by simp)
    have hD_pos : 0 < ‖scalar1DDenom P (-Complex.I * (ω : ℂ))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hD_ne)
    have hA_sq : ‖scalar1DAmpFreq P ω‖ ^ 2 = Z_b ^ 2 / (reD ^ 2 + imD ^ 2) := by
      unfold scalar1DAmpFreq scalar1DAmp
      rw [norm_div, div_pow, hD_norm_sq]
      simp [P, twoLayerProfile, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZb_pos]
    -- Bound |reD| and imD^2
    have hx_nonneg : 0 ≤ ω * τ := by positivity
    have hx_le_half : ω * τ ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hω_le_Ω hτ_pos.le).trans hΩτ_half
    have hS_nonneg : 0 ≤ Sω :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx_nonneg (hx_le_half.trans (by linarith [Real.pi_gt_three]))
    have hS_le : Sω ≤ ω * τ := Real.sin_le hx_nonneg
    have hS_ge : ω * τ - (ω * τ) ^ 3 / 6 ≤ Sω := sub_cube_div_six_le_sin' hx_nonneg
    have hsc : Sω ^ 2 + Cω ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * τ)
    have hre_err : |(Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2) - (1 - (ω / ω_r) ^ 2)| ≤ C₀ * τ ^ 2 := by
      have h1 : 0 ≤ 1 - Cω ^ 2 := by
        rw [show 1 - Cω ^ 2 = Sω ^ 2 by linarith [hsc]]
        exact sq_nonneg _
      have h2 : 1 - Cω ^ 2 ≤ Ω ^ 2 * τ ^ 2 := by
        rw [show 1 - Cω ^ 2 = Sω ^ 2 by linarith [hsc]]
        have hSΩ : Sω ≤ Ω * τ := hS_le.trans (mul_le_mul_of_nonneg_right hω_le_Ω hτ_pos.le)
        have hsq : Sω ^ 2 ≤ (Ω * τ) ^ 2 := sq_le_sq' (by linarith [hS_nonneg, mul_pos hΩ hτ_pos]) hSΩ
        simpa [mul_pow] using hsq
      have h3 : 0 ≤ (ω / ω_r) ^ 2 - (Sω / (ω_r * τ)) ^ 2 := by
        have hSdiv : Sω / (ω_r * τ) ≤ ω / ω_r := by
          rw [div_le_div_iff₀ (by positivity) hωr_pos]
          have h := mul_le_mul_of_nonneg_right hS_le hωr_pos.le
          linarith
        have hnn : 0 ≤ Sω / (ω_r * τ) := div_nonneg hS_nonneg (by positivity)
        have hsq : (Sω / (ω_r * τ)) ^ 2 ≤ (ω / ω_r) ^ 2 :=
          sq_le_sq' (by linarith [div_pos hω_pos hωr_pos]) hSdiv
        linarith
      have h4 : (ω / ω_r) ^ 2 - (Sω / (ω_r * τ)) ^ 2 ≤ (Ω ^ 4 / (3 * ω_r ^ 2)) * τ ^ 2 := by
        have hdiff : ω * τ - Sω ≤ (ω * τ) ^ 3 / 6 := by linarith
        have hsum : ω * τ + Sω ≤ 2 * (ω * τ) := by linarith
        have hfac : (ω / ω_r) ^ 2 - (Sω / (ω_r * τ)) ^ 2 =
            (ω * τ - Sω) * (ω * τ + Sω) / (ω_r * τ) ^ 2 := by
          field_simp <;> ring
        rw [hfac]
        have hnum : (ω * τ - Sω) * (ω * τ + Sω) ≤ ((ω * τ) ^ 3 / 6) * (2 * (ω * τ)) :=
          mul_le_mul hdiff hsum (by positivity) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (ω_r * τ))
        have hsimp : ((ω * τ) ^ 3 / 6) * (2 * (ω * τ)) / (ω_r * τ) ^ 2 =
            (ω ^ 4 / (3 * ω_r ^ 2)) * τ ^ 2 := by
          field_simp <;> ring
        rw [hsimp] at hdiv
        have hω4 : ω ^ 4 ≤ Ω ^ 4 := pow_le_pow_left₀ hω_pos.le hω_le_Ω 4
        exact hdiv.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hω4 (by positivity)) (sq_nonneg τ))
      have hsplit : (Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2) - (1 - (ω / ω_r) ^ 2) =
          ((ω / ω_r) ^ 2 - (Sω / (ω_r * τ)) ^ 2) - (1 - Cω ^ 2) := by ring
      rw [hsplit, abs_le]
      have hterm_nn1 : 0 ≤ Ω ^ 2 * τ ^ 2 := by positivity
      have hterm_nn2 : 0 ≤ Ω ^ 4 / (3 * ω_r ^ 2) * τ ^ 2 := by positivity
      have hC0_eq : C₀ * τ ^ 2 = Ω ^ 2 * τ ^ 2 + Ω ^ 4 / (3 * ω_r ^ 2) * τ ^ 2 := by
        simp only [C₀]; ring
      rw [hC0_eq]
      constructor <;> linarith
    have hre_abs : |reD| ≤ Z_b * ((2 * ω_r + h) / ω_r ^ 2) * |ω - ω_r| + Z_b * C₀ * τ ^ 2 := by
      have h1 : |1 - (ω / ω_r) ^ 2| ≤ ((2 * ω_r + h) / ω_r ^ 2) * |ω - ω_r| := by
        have hEq : 1 - (ω / ω_r) ^ 2 = -((ω + ω_r) / ω_r ^ 2) * (ω - ω_r) := by
          field_simp <;> ring
        rw [hEq, abs_mul, abs_neg, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [hωI.2]) (sq_nonneg ω_r))
          (abs_nonneg _)
      have h2 : |Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2| ≤
          ((2 * ω_r + h) / ω_r ^ 2) * |ω - ω_r| + C₀ * τ ^ 2 := by
        calc |Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2|
            = |((Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2) - (1 - (ω / ω_r) ^ 2)) + (1 - (ω / ω_r) ^ 2)| := by
              congr 1; ring
          _ ≤ |(Cω ^ 2 - (Sω / (ω_r * τ)) ^ 2) - (1 - (ω / ω_r) ^ 2)| + |1 - (ω / ω_r) ^ 2| :=
              abs_add_le _ _
          _ ≤ C₀ * τ ^ 2 + ((2 * ω_r + h) / ω_r ^ 2) * |ω - ω_r| := add_le_add hre_err h1
          _ = ((2 * ω_r + h) / ω_r ^ 2) * |ω - ω_r| + C₀ * τ ^ 2 := add_comm _ _
      simp only [reD]
      rw [abs_mul, abs_of_pos hZb_pos]
      have hmul := mul_le_mul_of_nonneg_left h2 hZb_pos.le
      linarith
    have hre_sq : reD ^ 2 ≤ A_c ^ 2 * (ω - ω_r) ^ 2 + δ * ω_r ^ 2 := by
      set u1 : ℝ := Z_b * ((2 * ω_r + h) / ω_r ^ 2) * |ω - ω_r|
      set u2 : ℝ := Z_b * C₀ * τ ^ 2
      have hsq_le : reD ^ 2 ≤ (u1 + u2) ^ 2 := by
        rw [← sq_abs reD]
        exact sq_le_sq' (by linarith [abs_nonneg reD, show 0 ≤ u1 + u2 by positivity]) hre_abs
      have hamgm : (u1 + u2) ^ 2 ≤ (1 + δ) * u1 ^ 2 + (1 + 1 / δ) * u2 ^ 2 := by
        have h0 : 0 ≤ (δ * u1 - u2) ^ 2 := sq_nonneg _
        have h1 : 0 ≤ δ * ((1 + δ) * u1 ^ 2 + (1 + 1 / δ) * u2 ^ 2 - (u1 + u2) ^ 2) := by
          have : δ * ((1 + δ) * u1 ^ 2 + (1 + 1 / δ) * u2 ^ 2 - (u1 + u2) ^ 2) =
              (δ * u1 - u2) ^ 2 := by field_simp <;> ring
          linarith
        have h2 : 0 ≤ (1 + δ) * u1 ^ 2 + (1 + 1 / δ) * u2 ^ 2 - (u1 + u2) ^ 2 :=
          nonneg_of_mul_nonneg_right h1 hδ_pos
        linarith
      have h1d : (1 + δ) * u1 ^ 2 ≤ A_c ^ 2 * (ω - ω_r) ^ 2 := by
        have hEq : A_c ^ 2 * (ω - ω_r) ^ 2 = (1 + δ) ^ 2 * u1 ^ 2 := by
          simp only [A_c, u1, mul_pow, div_pow, sq_abs]
          ring
        rw [hEq]
        have hle1 : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith only [hδ_pos]
        exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg u1)
      have hu2 : (1 + 1 / δ) * u2 ^ 2 ≤ δ * ω_r ^ 2 := hτ_err
      linarith
    have him_sq : imD ^ 2 ≤ (1 + δ) * (ω_r + h) ^ 2 := by
      have habs : |imD| ≤ (ω_r + h) * (1 + ω_r ^ 2 * τ ^ 2) := by
        simp only [imD, abs_neg, abs_mul]
        have hC1 : |Cω| ≤ 1 := Real.abs_cos_le_one _
        have hS1 : |Sω / τ| ≤ ω_r + h := by
          rw [abs_of_nonneg (div_nonneg hS_nonneg hτ_pos.le), div_le_iff₀ hτ_pos]
          exact hS_le.trans (mul_le_mul_of_nonneg_right hωI.2 hτ_pos.le)
        have hfac : |1 + ω_r ^ 2 * τ ^ 2| = 1 + ω_r ^ 2 * τ ^ 2 := abs_of_pos (by positivity)
        rw [hfac]
        have hprod : |Cω| * |Sω / τ| ≤ 1 * (ω_r + h) :=
          mul_le_mul hC1 hS1 (abs_nonneg _) zero_le_one
        rw [one_mul] at hprod
        exact mul_le_mul_of_nonneg_right hprod (by positivity)
      have hsq : imD ^ 2 ≤ ((ω_r + h) * (1 + ω_r ^ 2 * τ ^ 2)) ^ 2 := by
        rw [← sq_abs imD]
        exact sq_le_sq' (by linarith [abs_nonneg imD, show 0 ≤ (ω_r + h) * (1 + ω_r ^ 2 * τ ^ 2) by positivity]) habs
      have h1d : (1 + ω_r ^ 2 * τ ^ 2) ^ 2 ≤ 1 + δ := by
        have hx : 0 ≤ ω_r ^ 2 * τ ^ 2 := by positivity
        nlinarith only [hx, hωrτ_sq_third, hδ_lt, hδ_pos]
      calc imD ^ 2 ≤ (ω_r + h) ^ 2 * (1 + ω_r ^ 2 * τ ^ 2) ^ 2 := by linarith [mul_pow (ω_r + h) (1 + ω_r ^ 2 * τ ^ 2) 2]
        _ ≤ (ω_r + h) ^ 2 * (1 + δ) := mul_le_mul_of_nonneg_left h1d (sq_nonneg _)
        _ = (1 + δ) * (ω_r + h) ^ 2 := mul_comm _ _
    have hdenom_ub : reD ^ 2 + imD ^ 2 ≤ A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2 := by
      have hBc_split : δ * ω_r ^ 2 + (1 + δ) * (ω_r + h) ^ 2 ≤ B_c ^ 2 := by
        simp only [B_c]
        have hωle : ω_r ^ 2 ≤ (ω_r + h) ^ 2 :=
          sq_le_sq' (by linarith [hωr_pos, hh_pos]) (by linarith [hh_pos])
        have hδ_mul : δ * ω_r ^ 2 ≤ δ * (ω_r + h) ^ 2 := mul_le_mul_of_nonneg_left hωle hδ_pos.le
        have hsq_exp : ((1 + δ) * (ω_r + h)) ^ 2 =
            (1 + 2 * δ) * (ω_r + h) ^ 2 + (δ * (ω_r + h)) ^ 2 := by ring
        linarith [sq_nonneg (δ * (ω_r + h)), hδ_mul, hsq_exp]
      linarith
    rw [hA_sq]
    rw [hD_norm_sq] at hD_pos
    exact div_le_div_of_nonneg_left (sq_nonneg Z_b) hD_pos hdenom_ub
  -- Integrate the lower bound over [ω_r - h, ω_r + h] ⊆ [0, Ω]
  have hcesaro_lb : (Z_b / Ω) * Rfun δ ≤ cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) := by
    have hA_cont : Continuous (fun ω : ℝ => ‖scalar1DAmpFreq P ω‖ ^ 2) := by
      obtain ⟨⟨U, _hUo, hUs, _, hAdiff⟩, _, _, _⟩ := theorem_scalar1d_part_a P
      have h1 : Continuous (fun ω : ℝ => scalar1DAmpFreq P ω) := by
        have hmap : Continuous (fun ω : ℝ => -Complex.I * (ω : ℂ)) := by fun_prop
        exact (hAdiff.continuousOn).comp_continuous hmap fun ω =>
          hUs (show (0 : ℝ) ≤ (-Complex.I * (ω : ℂ)).re by simp)
      exact (continuous_norm.comp h1).pow 2
    have hg_cont : Continuous (fun ω : ℝ => Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2)) := by
      apply Continuous.div continuous_const
      · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add continuous_const
      · intro ω; positivity
    have hint_sub : ∫ ω in (ω_r - h)..(ω_r + h), ‖scalar1DAmpFreq P ω‖ ^ 2 ≤
        ∫ ω in (0 : ℝ)..Ω, ‖scalar1DAmpFreq P ω‖ ^ 2 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hA_cont.intervalIntegrable (μ := volume) 0 (ω_r - h))
        (hA_cont.intervalIntegrable (μ := volume) (ω_r - h) (ω_r + h))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hA_cont.intervalIntegrable (μ := volume) 0 (ω_r + h))
        (hA_cont.intervalIntegrable (μ := volume) (ω_r + h) Ω)
      have hn1 : 0 ≤ ∫ ω in (0 : ℝ)..(ω_r - h), ‖scalar1DAmpFreq P ω‖ ^ 2 :=
        intervalIntegral.integral_nonneg hsub_pos.le fun _ _ => sq_nonneg _
      have hn2 : 0 ≤ ∫ ω in (ω_r + h)..Ω, ‖scalar1DAmpFreq P ω‖ ^ 2 :=
        intervalIntegral.integral_nonneg hadd_lt.le fun _ _ => sq_nonneg _
      linarith
    have hint_mono : ∫ ω in (ω_r - h)..(ω_r + h),
        Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2) ≤
        ∫ ω in (ω_r - h)..(ω_r + h), ‖scalar1DAmpFreq P ω‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith)
        (hg_cont.intervalIntegrable _ _) (hA_cont.intervalIntegrable _ _) hamp_pw
    have hint_atan : ∫ ω in (ω_r - h)..(ω_r + h),
        Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2) =
        (2 * Z_b ^ 2 / (A_c * B_c)) * Real.arctan (A_c * h / B_c) := by
      let F : ℝ → ℝ := fun ω => (Z_b ^ 2 / (A_c * B_c)) * Real.arctan (A_c * (ω - ω_r) / B_c)
      have hF_deriv : ∀ ω ∈ uIcc (ω_r - h) (ω_r + h),
          HasDerivAt F (Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2)) ω := by
        intro ω _
        have hlin : HasDerivAt (fun t : ℝ => A_c * (t - ω_r) / B_c) (A_c / B_c) ω := by
          have h1 : HasDerivAt (fun t : ℝ => A_c * (t - ω_r) / B_c) (A_c * 1 / B_c) ω :=
            ((hasDerivAt_id ω).sub_const ω_r).const_mul A_c |>.div_const B_c
          have heq : A_c * 1 / B_c = A_c / B_c := by ring
          rwa [heq] at h1
        have hat : HasDerivAt F
            ((Z_b ^ 2 / (A_c * B_c)) * (1 / (1 + (A_c * (ω - ω_r) / B_c) ^ 2) * (A_c / B_c))) ω :=
          ((Real.hasDerivAt_arctan (A_c * (ω - ω_r) / B_c)).comp ω hlin).const_mul
            (Z_b ^ 2 / (A_c * B_c))
        have hder : (Z_b ^ 2 / (A_c * B_c)) * (1 / (1 + (A_c * (ω - ω_r) / B_c) ^ 2) * (A_c / B_c)) =
            Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2) := by
          have hden1 : A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2 ≠ 0 := by positivity
          have hden2 : 1 + (A_c * (ω - ω_r) / B_c) ^ 2 ≠ 0 := by positivity
          field_simp <;> ring
        rwa [hder] at hat
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hg_cont.intervalIntegrable _ _)]
      simp only [F, add_sub_cancel_left, sub_sub_cancel_left, mul_neg, neg_div, Real.arctan_neg]
      ring
    have hatan_arg : A_c * h / B_c = Z_b * k_atan := by
      simp only [A_c, B_c, k_atan]
      have h1 : 1 + δ ≠ 0 := by positivity
      field_simp <;> ring
    have hatan_gt : Real.pi / 2 - δ < Real.arctan (A_c * h / B_c) := by
      rw [hatan_arg]
      exact hM_atan _ hZb_atan
    have hcoeff : (1 / Ω) * (2 * Z_b ^ 2 / (A_c * B_c)) =
        (Z_b / Ω) * ((2 * (1 - δ) ^ 2) / ((1 + δ) ^ 2 * (2 - 3 * δ / 2) * (1 - δ / 2))) := by
      have h1 : 1 - δ ≠ 0 := by linarith
      have h2 : 1 + δ ≠ 0 := by positivity
      have h3 : 2 - 3 * δ / 2 ≠ 0 := by linarith
      have h4 : 1 - δ / 2 ≠ 0 := by linarith
      have hA_eq : A_c = (1 + δ) * Z_b * (2 - 3 * δ / 2) / ((1 - δ) ^ 2 * Ω) := by
        simp only [A_c, ω_r, h]
        field_simp [h1, hΩ.ne']
        ring
      have hB_eq : B_c = (1 + δ) * (1 - δ / 2) * Ω := by
        simp only [B_c, ω_r, h]; ring
      rw [hA_eq, hB_eq]
      field_simp [h1, h2, h3, h4, hZb_pos.ne', hΩ.ne']
    unfold cesaroAvg
    calc (Z_b / Ω) * Rfun δ
        = (1 / Ω) * (2 * Z_b ^ 2 / (A_c * B_c)) * (Real.pi / 2 - δ) := by
          rw [hcoeff]; simp only [Rfun]; ring
      _ ≤ (1 / Ω) * (2 * Z_b ^ 2 / (A_c * B_c)) * Real.arctan (A_c * h / B_c) := by
          exact mul_le_mul_of_nonneg_left (le_of_lt hatan_gt) (by positivity)
      _ = (1 / Ω) * ∫ ω in (ω_r - h)..(ω_r + h),
            Z_b ^ 2 / (A_c ^ 2 * (ω - ω_r) ^ 2 + B_c ^ 2) := by
          rw [hint_atan]; ring
      _ ≤ (1 / Ω) * ∫ ω in (0 : ℝ)..Ω, ‖scalar1DAmpFreq P ω‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left (hint_mono.trans hint_sub) (by positivity)
  -- Step 3: Combine upper and lower bounds
  have hY_nonneg : 0 ≤ P.Z_b * (scalar1DMobility P (Ω : ℂ)).re :=
    mul_nonneg hZb_pos.le (le_of_lt (scalar1DMobility_pos_real P hΩ).2.1)
  calc (Real.pi - ε) * P.Z_b * (scalar1DMobility P (Ω : ℂ)).re
      = (Real.pi - ε) * (P.Z_b * (scalar1DMobility P (Ω : ℂ)).re) := by ring
    _ ≤ (Real.pi - ε₀) * (P.Z_b * (scalar1DMobility P (Ω : ℂ)).re) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hY_nonneg
    _ ≤ (Real.pi - ε₀) * ((Z_b / Ω) * ((δ + (1 + δ) ^ 3) / (1 + (1 - δ) ^ 2))) := by
        exact mul_le_mul_of_nonneg_left hY_upper hpi_sub_pos.le
    _ = (Z_b / Ω) * Lfun δ := by simp only [Lfun]; ring
    _ < (Z_b / Ω) * Rfun δ := mul_lt_mul_of_pos_left hLR (by positivity)
    _ ≤ cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2) := hcesaro_lb

/-! ### Section 4: Clipped profiles, Riccati flow, barriers, and proof of Theorem 1(d) -/

private noncomputable def clipP (P : ImpedanceProfile1D) : ImpedanceProfile1D where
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

private lemma clipP_bounds (P : ImpedanceProfile1D) (τ : ℝ) :
    (clipP P).Z_min ≤ (clipP P).Z τ ∧ (clipP P).Z τ ≤ (clipP P).Z_max :=
  ⟨le_max_left _ _, max_le (P.hZ_b.1.trans P.hZ_b.2) (min_le_left _ _)⟩

private lemma clipP_ae (P : ImpedanceProfile1D) :
    ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), (clipP P).Z τ = P.Z τ := by
  filter_upwards [P.hZ_bounds] with τ ⟨hlo, hhi⟩
  simp only [clipP, min_eq_right hhi, max_eq_right hlo]

private lemma clipP_fundMat (P : ImpedanceProfile1D) (s : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) P.T) :
    scalar1DFundMat (clipP P) s τ = scalar1DFundMat P s τ := by
  unfold scalar1DFundMat
  apply pb_congr_Icc _ hτ
  filter_upwards [ae_imp_of_ae_restrict (clipP_ae P)] with u hu huI
  simp only [scalar1DMatrix, hu huI.1]

private lemma clipP_mobility (P : ImpedanceProfile1D) (s : ℂ) :
    scalar1DMobility (clipP P) s = scalar1DMobility P s := by
  unfold scalar1DMobility scalar1DDenom
  have hT : P.T ∈ Icc (0 : ℝ) P.T := ⟨P.hT.le, le_rfl⟩
  have hEq : scalar1DFundMat (clipP P) s (clipP P).T = scalar1DFundMat P s P.T :=
    clipP_fundMat P s hT
  have hZb : (clipP P).Z_b = P.Z_b := rfl
  rw [hEq, hZb]

private lemma clipP_Zeff (P : ImpedanceProfile1D) (η : ℝ) :
    scalar1DZeff (clipP P) η = scalar1DZeff P η := by
  unfold scalar1DZeff
  rw [clipP_mobility]

private lemma clipP_mono (P : ImpedanceProfile1D) (hmono : MonotoneOn P.Z (Ici (0 : ℝ))) :
    MonotoneOn (clipP P).Z (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  exact max_le_max_left _ (min_le_min_left _ (hmono ha hb hab))

private lemma clipP_anti (P : ImpedanceProfile1D) (hanti : AntitoneOn P.Z (Ici (0 : ℝ))) :
    AntitoneOn (clipP P).Z (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  exact max_le_max_left _ (min_le_min_left _ (hanti ha hb hab))

private lemma clipP_Z_eq_of_mono_pos (P : ImpedanceProfile1D)
    (hmono : MonotoneOn P.Z (Ici (0 : ℝ))) {τ : ℝ} (hτ : 0 < τ) :
    (clipP P).Z τ = P.Z τ := by
  have hhi : P.Z τ ≤ P.Z_max := by
    by_cases hT : τ ≤ P.T
    · exact (hmono (le_of_lt hτ) P.hT.le hT).trans (by rw [P.hZ_base P.T le_rfl]; exact P.hZ_b.2)
    · rw [P.hZ_base τ (le_of_not_ge hT)]; exact P.hZ_b.2
  have hlo : P.Z_min ≤ P.Z τ := by
    have hvol : volume (Ioo (0 : ℝ) τ) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hbad : volume {t ∈ Ioo (0 : ℝ) τ | ¬ P.Z_min ≤ P.Z t} = 0 := by
      have hsub : {t ∈ Ioo (0 : ℝ) τ | ¬ P.Z_min ≤ P.Z t} ⊆
          {t ∈ Ici (0 : ℝ) | ¬ (P.Z_min ≤ P.Z t ∧ P.Z t ≤ P.Z_max)} := by
        intro t ⟨htI, htnot⟩
        exact ⟨le_of_lt htI.1, fun h => htnot h.1⟩
      have hzero : volume {t ∈ Ici (0 : ℝ) | ¬ (P.Z_min ≤ P.Z t ∧ P.Z t ≤ P.Z_max)} = 0 := by
        have h1 := P.hZ_bounds
        rw [ae_iff, Measure.restrict_apply'] at h1
        · convert h1 using 2
          ext t
          simp [Set.mem_Ici, and_comm]
        · exact measurableSet_Ici
      exact measure_mono_null hsub hzero
    have hex : ∃ t ∈ Ioo (0 : ℝ) τ, P.Z_min ≤ P.Z t := by
      by_contra hno
      push_neg at hno
      have heq : {t ∈ Ioo (0 : ℝ) τ | ¬ P.Z_min ≤ P.Z t} = Ioo (0 : ℝ) τ := by
        ext t; simp only [mem_setOf_eq, not_le, and_iff_left_iff_imp]; exact hno t
      rw [heq] at hbad
      exact hvol hbad
    obtain ⟨t, htI, htlo⟩ := hex
    exact htlo.trans (hmono (le_of_lt htI.1) (le_of_lt hτ) (le_of_lt htI.2))
  simp only [clipP, min_eq_right hhi, max_eq_right hlo]

/-- Profile obtained by replacing the basement impedance `Z_b` with any `c > 0` on `[T, ∞)`. -/
private noncomputable def withBsmt (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (c : ℝ) (hc : 0 < c) :
    ImpedanceProfile1D where
  T := P.T
  hT := P.hT
  Z := fun τ => if τ < P.T then P.Z τ else c
  Z_min := min P.Z_min c
  Z_max := max P.Z_max c
  Z_b := c
  hZ_min := lt_min P.hZ_min hc
  hZ_meas := Measurable.ite measurableSet_Iio P.hZ_meas measurable_const
  hZ_bounds := Filter.Eventually.of_forall fun τ => by
    split_ifs
    · exact ⟨le_trans (min_le_left _ _) (hb τ).1, le_trans (hb τ).2 (le_max_left _ _)⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  hZ_base := fun τ hτ => if_neg (not_lt.mpr hτ)
  hZ_b := ⟨min_le_right _ _, le_max_right _ _⟩

private lemma withBsmt_fundMat (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) (c : ℝ) (hc : 0 < c)
    (s : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) P.T) :
    scalar1DFundMat (withBsmt P hb c hc) s τ = scalar1DFundMat P s τ := by
  unfold scalar1DFundMat
  apply pb_congr_Icc _ hτ
  filter_upwards [ae_ne_volume P.T] with u huT huI
  have hlt : u < P.T := lt_of_le_of_ne huI.2 huT
  simp [withBsmt, scalar1DMatrix, hlt]

/-- Real Riccati solution `ζ(τ) = f(τ)/v(τ)` on `[0, P.T]` with terminal value `ζ(P.T) = c`. -/
private noncomputable def riccatiFn (P : ImpedanceProfile1D) (η c : ℝ) (τ : ℝ) : ℝ :=
  let Φ := scalar1DFundMat P (η : ℂ)
  let D := c * (Φ P.T 0 0).re - (Φ P.T 1 0).re
  let Y := ((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) / D
  let v := Y * (Φ τ 0 0).re + (Φ τ 0 1).re
  let f := Y * (Φ τ 1 0).re + (Φ τ 1 1).re
  f / v

private lemma fundMat_real_props (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η) :
    (∀ τ ∈ Icc (0 : ℝ) P.T, ∀ i j : Fin 2, (scalar1DFundMat P (η : ℂ) τ i j).im = 0) ∧
    ((scalar1DFundMat P (η : ℂ) P.T 0 0).re * (scalar1DFundMat P (η : ℂ) P.T 1 1).re -
      (scalar1DFundMat P (η : ℂ) P.T 0 1).re * (scalar1DFundMat P (η : ℂ) P.T 1 0).re = 1) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |(scalar1DFundMat P (η : ℂ) x i j).re - (scalar1DFundMat P (η : ℂ) y i j).re| ≤
        K * |x - y|) ∧
    (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T), ∀ i j : Fin 2,
      HasDerivAt (fun t => (scalar1DFundMat P (η : ℂ) t i j).re)
        ((scalar1DMatrix P (η : ℂ) τ * scalar1DFundMat P (η : ℂ) τ) i j).re τ) := by
  have hmeas : ∀ i j : Fin 2, Measurable (fun τ => scalar1DMatrix P (η : ℂ) τ i j) := by
    intro i j
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [scalar1DMatrix, mat2_00, mat2_01, mat2_10, mat2_11]
    · exact measurable_const
    · exact (measurable_const.div (Complex.continuous_ofReal.measurable.comp P.hZ_meas)).neg
    · exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp P.hZ_meas)).neg
    · exact measurable_const
  set M_bd : ℝ := η / P.Z_min + η * P.Z_max
  have hZmin_pos : 0 < P.Z_min := P.hZ_min
  have hZmax_pos : 0 < P.Z_max := P.hZ_min.trans_le (P.hZ_b.1.trans P.hZ_b.2)
  have hM_nonneg : 0 ≤ M_bd := by positivity
  have hbound : ∀ τ ∈ Icc (0 : ℝ) P.T, ∀ i j : Fin 2, ‖scalar1DMatrix P (η : ℂ) τ i j‖ ≤ M_bd := by
    intro τ _ i j
    have ⟨hlo, hhi⟩ := hb τ
    have hZpos : 0 < P.Z τ := P.hZ_min.trans_le hlo
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp only [scalar1DMatrix, mat2_00, mat2_01, mat2_10, mat2_11]
    · simpa using hM_nonneg
    · rw [norm_neg, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hη, abs_of_pos hZpos]
      have h1 : η / P.Z τ ≤ η / P.Z_min := div_le_div_of_nonneg_left hη.le P.hZ_min hlo
      linarith [show 0 ≤ η * P.Z_max by positivity]
    · rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hη, abs_of_pos hZpos]
      have h1 : η * P.Z τ ≤ η * P.Z_max := mul_le_mul_of_nonneg_left hhi hη.le
      linarith [show 0 ≤ η / P.Z_min by positivity]
    · simpa using hM_nonneg
  have him : ∀ τ ∈ Icc (0 : ℝ) P.T, ∀ i j : Fin 2, (scalar1DFundMat P (η : ℂ) τ i j).im = 0 := by
    intro τ hτ i j
    have hconj := peanoBaker_conj P.hT.le hM_nonneg hmeas hbound
      (B := scalar1DMatrix P (η : ℂ)) (fun u _ a b => by
        rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
          simp [scalar1DMatrix, mat2_00, mat2_01, mat2_10, mat2_11]) hτ i j
    have him0 : (scalar1DFundMat P (η : ℂ) τ i j).im = -(scalar1DFundMat P (η : ℂ) τ i j).im := by
      have := congrArg Complex.im hconj
      simpa [scalar1DFundMat] using this
    linarith
  have hdet : (scalar1DFundMat P (η : ℂ) P.T 0 0).re * (scalar1DFundMat P (η : ℂ) P.T 1 1).re -
      (scalar1DFundMat P (η : ℂ) P.T 0 1).re * (scalar1DFundMat P (η : ℂ) P.T 1 0).re = 1 := by
    have hd := peanoBaker_det_eq_one_two P.hT.le hM_nonneg hmeas hbound
      (fun u _ => by simp [scalar1DMatrix]) ⟨P.hT.le, le_rfl⟩
    rw [Matrix.det_fin_two] at hd
    have hre : (scalar1DFundMat P (η : ℂ) P.T 0 0 * scalar1DFundMat P (η : ℂ) P.T 1 1 -
        scalar1DFundMat P (η : ℂ) P.T 0 1 * scalar1DFundMat P (η : ℂ) P.T 1 0).re = 1 := by
      simpa [scalar1DFundMat] using congrArg Complex.re hd
    have hTmem : P.T ∈ Icc (0 : ℝ) P.T := ⟨P.hT.le, le_rfl⟩
    simp only [Complex.sub_re, Complex.mul_re,
      him P.T hTmem 0 0, him P.T hTmem 1 1, him P.T hTmem 0 1, him P.T hTmem 1 0,
      mul_zero, sub_zero] at hre
    exact hre
  obtain ⟨_, hvolt, hac, hderiv⟩ := peanoBaker_solves_ode P.hT.le hM_nonneg hmeas hbound
  have hcont_phi : ∀ i j : Fin 2, ContinuousOn (fun u => scalar1DFundMat P (η : ℂ) u i j) (Icc 0 P.T) :=
    fun i j => by simpa [scalar1DFundMat, uIcc_of_le P.hT.le] using (hac i j).continuousOn
  have hlip : ∃ K : ℝ, 0 ≤ K ∧ ∀ i j : Fin 2, ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |(scalar1DFundMat P (η : ℂ) x i j).re - (scalar1DFundMat P (η : ℂ) y i j).re| ≤
        K * |x - y| := by
    have hbd_phi : ∀ i j : Fin 2, ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) P.T,
        ‖scalar1DFundMat P (η : ℂ) u i j‖ ≤ C :=
      fun i j => isCompact_Icc.exists_bound_of_continuousOn (hcont_phi i j)
    choose C hC using hbd_phi
    set Cmax : ℝ := max 0 (max (max (C 0 0) (C 0 1)) (max (C 1 0) (C 1 1)))
    have hCmax : ∀ i j : Fin 2, ∀ u ∈ Icc (0 : ℝ) P.T,
        ‖scalar1DFundMat P (η : ℂ) u i j‖ ≤ Cmax := by
      intro i j u hu
      have := hC i j u hu
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
      · exact this.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      · exact this.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
      · exact this.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · exact this.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hCmax_nn : 0 ≤ Cmax := le_max_left _ _
    refine ⟨2 * M_bd * Cmax, by positivity, fun i j x hx y hy => ?_⟩
    have hsub : scalar1DFundMat P (η : ℂ) x i j - scalar1DFundMat P (η : ℂ) y i j =
        ∫ u in y..x, (scalar1DMatrix P (η : ℂ) u * scalar1DFundMat P (η : ℂ) u) i j := by
      have hvx : scalar1DFundMat P (η : ℂ) x i j =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
          ∫ u in (0 : ℝ)..x, (scalar1DMatrix P (η : ℂ) u * scalar1DFundMat P (η : ℂ) u) i j :=
        hvolt x hx i j
      have hvy : scalar1DFundMat P (η : ℂ) y i j =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
          ∫ u in (0 : ℝ)..y, (scalar1DMatrix P (η : ℂ) u * scalar1DFundMat P (η : ℂ) u) i j :=
        hvolt y hy i j
      rw [hvx, hvy]
      have hmeas_prod : AEStronglyMeasurable
          (fun u => (scalar1DMatrix P (η : ℂ) u * scalar1DFundMat P (η : ℂ) u) i j)
          (volume.restrict (Icc 0 P.T)) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hmeas i 0).aestronglyMeasurable.mul ((hcont_phi 0 j).aestronglyMeasurable
          measurableSet_Icc)).add
          ((hmeas i 1).aestronglyMeasurable.mul ((hcont_phi 1 j).aestronglyMeasurable
            measurableSet_Icc))
      have hint_u : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) P.T → b ∈ Icc (0 : ℝ) P.T →
          IntervalIntegrable
            (fun u => (scalar1DMatrix P (η : ℂ) u * scalar1DFundMat P (η : ℂ) u) i j)
            volume a b := by
        intro a b ha hb'
        have hsubI : uIoc a b ⊆ Icc (0 : ℝ) P.T := by
          intro u hu
          rcases le_total a b with hab | hba
          · rw [uIoc_of_le hab] at hu; exact ⟨ha.1.trans hu.1.le, hu.2.trans hb'.2⟩
          · rw [uIoc_of_ge hba] at hu; exact ⟨hb'.1.trans hu.1.le, hu.2.trans ha.2⟩
        rw [intervalIntegrable_iff]
        refine (integrableOn_const_Ioc (min a b) (max a b) (2 * M_bd * Cmax)).mono'
          (hmeas_prod.mono_set hsubI) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have huI := hsubI hu
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        calc ‖scalar1DMatrix P (η : ℂ) u i 0 * scalar1DFundMat P (η : ℂ) u 0 j +
              scalar1DMatrix P (η : ℂ) u i 1 * scalar1DFundMat P (η : ℂ) u 1 j‖
            ≤ ‖scalar1DMatrix P (η : ℂ) u i 0‖ * ‖scalar1DFundMat P (η : ℂ) u 0 j‖ +
              ‖scalar1DMatrix P (η : ℂ) u i 1‖ * ‖scalar1DFundMat P (η : ℂ) u 1 j‖ := by
              exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ M_bd * Cmax + M_bd * Cmax := add_le_add
              (mul_le_mul (hbound u huI i 0) (hCmax 0 j u huI) (norm_nonneg _) hM_nonneg)
              (mul_le_mul (hbound u huI i 1) (hCmax 1 j u huI) (norm_nonneg _) hM_nonneg)
          _ = 2 * M_bd * Cmax := by ring
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_u 0 y ⟨le_rfl, P.hT.le⟩ hy) (hint_u y x hy hx)
      linear_combination -hadj
    have hnorm_le : ‖scalar1DFundMat P (η : ℂ) x i j - scalar1DFundMat P (η : ℂ) y i j‖ ≤
        (2 * M_bd * Cmax) * |x - y| := by
      rw [hsub]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
        (f := fun u => (scalar1DMatrix P (η : ℂ) u * scalar1DFundMat P (η : ℂ) u) i j)
        (C := 2 * M_bd * Cmax) (fun u hu => by
          have huI : u ∈ Icc (0 : ℝ) P.T := by
            rcases le_total y x with hyx | hxy
            · rw [uIoc_of_le hyx] at hu; exact ⟨hy.1.trans hu.1.le, hu.2.trans hx.2⟩
            · rw [uIoc_of_ge hxy] at hu; exact ⟨hx.1.trans hu.1.le, hu.2.trans hy.2⟩
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          calc ‖scalar1DMatrix P (η : ℂ) u i 0 * scalar1DFundMat P (η : ℂ) u 0 j +
                scalar1DMatrix P (η : ℂ) u i 1 * scalar1DFundMat P (η : ℂ) u 1 j‖
              ≤ ‖scalar1DMatrix P (η : ℂ) u i 0‖ * ‖scalar1DFundMat P (η : ℂ) u 0 j‖ +
                ‖scalar1DMatrix P (η : ℂ) u i 1‖ * ‖scalar1DFundMat P (η : ℂ) u 1 j‖ := by
                exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ M_bd * Cmax + M_bd * Cmax := add_le_add
                (mul_le_mul (hbound u huI i 0) (hCmax 0 j u huI) (norm_nonneg _) hM_nonneg)
                (mul_le_mul (hbound u huI i 1) (hCmax 1 j u huI) (norm_nonneg _) hM_nonneg)
            _ = 2 * M_bd * Cmax := by ring)
      first | exact h1 | rwa [mul_comm] at h1
    calc |(scalar1DFundMat P (η : ℂ) x i j).re - (scalar1DFundMat P (η : ℂ) y i j).re|
        = |(scalar1DFundMat P (η : ℂ) x i j - scalar1DFundMat P (η : ℂ) y i j).re| := by
          rw [Complex.sub_re]
      _ ≤ ‖scalar1DFundMat P (η : ℂ) x i j - scalar1DFundMat P (η : ℂ) y i j‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (2 * M_bd * Cmax) * |x - y| := hnorm_le
  refine ⟨him, hdet, hlip, ?_⟩
  filter_upwards [hderiv] with τ hτ i j
  exact hasDerivAt_re_aux (hτ i j)

private lemma riccati_zero_Zb (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η) :
    riccatiFn P η P.Z_b 0 = scalar1DZeff P η := by
  obtain ⟨him, _, _, _⟩ := fundMat_real_props P hb hη
  have hTmem : P.T ∈ Icc (0 : ℝ) P.T := ⟨P.hT.le, le_rfl⟩
  have h0 : scalar1DFundMat P (η : ℂ) 0 = 1 := peanoBaker_zero _
  have hD_re : ((P.Z_b * (scalar1DFundMat P (η : ℂ) P.T 0 0).re -
      (scalar1DFundMat P (η : ℂ) P.T 1 0).re : ℝ) : ℂ) = scalar1DDenom P (η : ℂ) := by
    unfold scalar1DDenom
    apply Complex.ext
    · simp
    · simp [him P.T hTmem 0 0, him P.T hTmem 1 0]
  have hY_re : (((scalar1DFundMat P (η : ℂ) P.T 1 1).re -
      P.Z_b * (scalar1DFundMat P (η : ℂ) P.T 0 1).re) /
      (P.Z_b * (scalar1DFundMat P (η : ℂ) P.T 0 0).re -
      (scalar1DFundMat P (η : ℂ) P.T 1 0).re)) = (scalar1DMobility P (η : ℂ)).re := by
    have hnum : (((scalar1DFundMat P (η : ℂ) P.T 1 1).re -
        P.Z_b * (scalar1DFundMat P (η : ℂ) P.T 0 1).re : ℝ) : ℂ) =
        scalar1DFundMat P (η : ℂ) P.T 1 1 - (P.Z_b : ℂ) * scalar1DFundMat P (η : ℂ) P.T 0 1 := by
      apply Complex.ext
      · simp
      · simp [him P.T hTmem 1 1, him P.T hTmem 0 1]
    have hmob : ((((scalar1DFundMat P (η : ℂ) P.T 1 1).re -
        P.Z_b * (scalar1DFundMat P (η : ℂ) P.T 0 1).re) /
        (P.Z_b * (scalar1DFundMat P (η : ℂ) P.T 0 0).re -
        (scalar1DFundMat P (η : ℂ) P.T 1 0).re) : ℝ) : ℂ) = scalar1DMobility P (η : ℂ) := by
      unfold scalar1DMobility
      rw [Complex.ofReal_div, hnum, hD_re]
    rw [← hmob, Complex.ofReal_re]
  unfold riccatiFn scalar1DZeff
  simp only [h0, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Complex.one_re, Complex.zero_re,
    mul_one, add_zero, mul_zero, zero_add]
  rw [hY_re]

private lemma riccati_props (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    (∀ τ ∈ Icc (0 : ℝ) P.T, 0 < riccatiFn P η c τ) ∧
    riccatiFn P η c P.T = c ∧
    (c = P.Z_b → riccatiFn P η c 0 = scalar1DZeff P η) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |riccatiFn P η c x - riccatiFn P η c y| ≤ K * |x - y|) ∧
    (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
      HasDerivAt (riccatiFn P η c)
        (η / P.Z τ * (riccatiFn P η c τ ^ 2 - P.Z τ ^ 2)) τ) := by
  obtain ⟨him, hdet, ⟨Kφ, hKφ_nn, hKφ⟩, hderiv_φ⟩ := fundMat_real_props P hb hη
  let Φ := scalar1DFundMat P (η : ℂ)
  let Pc := withBsmt P hb c hc
  have hΦc : ∀ τ ∈ Icc (0 : ℝ) P.T, scalar1DFundMat Pc (η : ℂ) τ = Φ τ :=
    fun τ hτ => withBsmt_fundMat P hb c hc (η : ℂ) hτ
  let D : ℝ := c * (Φ P.T 0 0).re - (Φ P.T 1 0).re
  let Y : ℝ := ((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) / D
  have hTmem : P.T ∈ Icc (0 : ℝ) P.T := ⟨P.hT.le, le_rfl⟩
  have hDc : (D : ℂ) = scalar1DDenom Pc (η : ℂ) := by
    unfold scalar1DDenom
    have hPcT : Pc.T = P.T := rfl
    have hPcb : Pc.Z_b = c := rfl
    rw [hPcT, hPcb, hΦc P.T hTmem]
    apply Complex.ext
    · simp [D]
    · simp [Φ, him P.T hTmem 0 0, him P.T hTmem 1 0]
  have hD_ne : D ≠ 0 := by
    intro h0
    have := scalar1DDenom_ne_zero Pc (s := (η : ℂ)) (by simp [hη.le])
    rw [← hDc, h0, Complex.ofReal_zero] at this
    exact this rfl
  have hYc : (Y : ℂ) = scalar1DMobility Pc (η : ℂ) := by
    unfold scalar1DMobility
    have hPcT : Pc.T = P.T := rfl
    have hPcb : Pc.Z_b = c := rfl
    rw [← hDc, hPcT, hPcb, hΦc P.T hTmem]
    have hnum : (((Φ P.T 1 1).re - c * (Φ P.T 0 1).re : ℝ) : ℂ) =
        Φ P.T 1 1 - (c : ℂ) * Φ P.T 0 1 := by
      apply Complex.ext
      · simp
      · simp [Φ, him P.T hTmem 1 1, him P.T hTmem 0 1]
    simp only [Y, Complex.ofReal_div, hnum]
  have hY_pos : 0 < Y := by
    have := (scalar1DMobility_pos_real Pc hη).2.1
    rwa [← hYc, Complex.ofReal_re] at this
  let v : ℝ → ℝ := fun τ => Y * (Φ τ 0 0).re + (Φ τ 0 1).re
  let f : ℝ → ℝ := fun τ => Y * (Φ τ 1 0).re + (Φ τ 1 1).re
  have hζ_eq : riccatiFn P η c = fun τ => f τ / v τ := rfl
  have hv0 : v 0 = Y := by
    have h0 : Φ 0 = 1 := peanoBaker_zero _
    simp [v, h0]
  have hf0 : f 0 = 1 := by
    have h0 : Φ 0 = 1 := peanoBaker_zero _
    simp [f, h0]
  have hvT : v P.T = 1 / D := by
    simp only [v, Y]
    rw [eq_div_iff hD_ne]
    have h1 : (((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) / D * (Φ P.T 0 0).re + (Φ P.T 0 1).re) * D =
        ((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) * (Φ P.T 0 0).re + (Φ P.T 0 1).re * D := by
      field_simp [hD_ne] <;> ring
    rw [h1]
    simp only [D]
    linear_combination hdet
  have hfT : f P.T = c / D := by
    simp only [f, Y]
    rw [eq_div_iff hD_ne]
    have h1 : (((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) / D * (Φ P.T 1 0).re + (Φ P.T 1 1).re) * D =
        ((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) * (Φ P.T 1 0).re + (Φ P.T 1 1).re * D := by
      field_simp [hD_ne] <;> ring
    rw [h1]
    simp only [D]
    linear_combination c * hdet
  have hv_lip : ∃ Kv : ℝ, 0 ≤ Kv ∧ ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |v x - v y| ≤ Kv * |x - y| := by
    refine ⟨(|Y| + 1) * Kφ, by positivity, fun x hx y hy => ?_⟩
    have h1 : v x - v y = Y * ((Φ x 0 0).re - (Φ y 0 0).re) + ((Φ x 0 1).re - (Φ y 0 1).re) := by
      simp only [v]; ring
    rw [h1]
    calc |Y * ((Φ x 0 0).re - (Φ y 0 0).re) + ((Φ x 0 1).re - (Φ y 0 1).re)|
        ≤ |Y| * |(Φ x 0 0).re - (Φ y 0 0).re| + |(Φ x 0 1).re - (Φ y 0 1).re| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |Y| * (Kφ * |x - y|) + Kφ * |x - y| := add_le_add
          (mul_le_mul_of_nonneg_left (hKφ 0 0 x hx y hy) (abs_nonneg Y)) (hKφ 0 1 x hx y hy)
      _ = (|Y| + 1) * Kφ * |x - y| := by ring
  have hf_lip : ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |f x - f y| ≤ Kf * |x - y| := by
    refine ⟨(|Y| + 1) * Kφ, by positivity, fun x hx y hy => ?_⟩
    have h1 : f x - f y = Y * ((Φ x 1 0).re - (Φ y 1 0).re) + ((Φ x 1 1).re - (Φ y 1 1).re) := by
      simp only [f]; ring
    rw [h1]
    calc |Y * ((Φ x 1 0).re - (Φ y 1 0).re) + ((Φ x 1 1).re - (Φ y 1 1).re)|
        ≤ |Y| * |(Φ x 1 0).re - (Φ y 1 0).re| + |(Φ x 1 1).re - (Φ y 1 1).re| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |Y| * (Kφ * |x - y|) + Kφ * |x - y| := add_le_add
          (mul_le_mul_of_nonneg_left (hKφ 1 0 x hx y hy) (abs_nonneg Y)) (hKφ 1 1 x hx y hy)
      _ = (|Y| + 1) * Kφ * |x - y| := by ring
  obtain ⟨Kv, hKv_nn, hKv⟩ := hv_lip
  obtain ⟨Kf, hKf_nn, hKf⟩ := hf_lip
  have hv_cont : ContinuousOn v (Icc (0 : ℝ) P.T) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (Kv + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |v y - v x| ≤ Kv * |y - x| := hKv y hy x hx
      _ ≤ (Kv + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (Kv + 1) * (ε / (Kv + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) P.T) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (Kf + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |f y - f x| ≤ Kf * |y - x| := hKf y hy x hx
      _ ≤ (Kf + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (Kf + 1) * (ε / (Kf + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hvf_deriv : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
      HasDerivAt v (-(η / P.Z τ) * f τ) τ ∧ HasDerivAt f (-(η * P.Z τ) * v τ) τ := by
    filter_upwards [hderiv_φ, ae_restrict_mem measurableSet_Icc] with τ hτ hτI
    have hdv : HasDerivAt v
        (Y * ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 0 0).re +
          ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 0 1).re) τ :=
      ((hτ 0 0).const_mul Y).add (hτ 0 1)
    have hdf : HasDerivAt f
        (Y * ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 1 0).re +
          ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 1 1).re) τ :=
      ((hτ 1 0).const_mul Y).add (hτ 1 1)
    constructor
    · have hder : Y * ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 0 0).re +
          ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 0 1).re = -(η / P.Z τ) * f τ := by
        simp only [f, Φ, Matrix.mul_apply, Fin.sum_univ_two, scalar1DMatrix,
          mat2_00, mat2_01, zero_mul, zero_add, Complex.mul_re, Complex.neg_re,
          Complex.neg_im, him τ hτI 1 0, him τ hτI 1 1, mul_zero, sub_zero]
        have hre : ((η : ℂ) / (P.Z τ : ℂ)).re = η / P.Z τ := by
          rw [← Complex.ofReal_div, Complex.ofReal_re]
        rw [hre]; ring
      rwa [hder] at hdv
    · have hder : Y * ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 1 0).re +
          ((scalar1DMatrix P (η : ℂ) τ * Φ τ) 1 1).re = -(η * P.Z τ) * v τ := by
        simp only [v, Φ, Matrix.mul_apply, Fin.sum_univ_two, scalar1DMatrix,
          mat2_10, mat2_11, zero_mul, add_zero, Complex.mul_re, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          him τ hτI 0 0, him τ hτI 0 1, mul_zero, sub_zero]
        ring
      rwa [hder] at hdf
  -- Positivity of v and f on [0, P.T] via energy E = v * f
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hMv_nn : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0 ⟨le_rfl, P.hT.le⟩)
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0 ⟨le_rfl, P.hT.le⟩)
  have hvf_pos : ∀ τ ∈ Icc (0 : ℝ) P.T, 0 < v τ * f τ := by
    intro τ hτ
    have hE_lip : ∀ x ∈ Icc τ P.T, ∀ y ∈ Icc τ P.T,
        |v x * f x - v y * f y| ≤ (Kv * Mf + Mv * Kf) * |x - y| := by
      intro x hx y hy
      have hx' : x ∈ Icc (0 : ℝ) P.T := ⟨hτ.1.trans hx.1, hx.2⟩
      have hy' : y ∈ Icc (0 : ℝ) P.T := ⟨hτ.1.trans hy.1, hy.2⟩
      have h1 : v x * f x - v y * f y = (v x - v y) * f x + v y * (f x - f y) := by ring
      rw [h1]
      calc |(v x - v y) * f x + v y * (f x - f y)|
          ≤ |v x - v y| * |f x| + |v y| * |f x - f y| := by
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (Kv * |x - y|) * Mf + Mv * (Kf * |x - y|) := add_le_add
            (mul_le_mul (hKv x hx' y hy') (by simpa [Real.norm_eq_abs] using hMf x hx')
              (abs_nonneg _) (by positivity))
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMv y hy') (hKf x hx' y hy')
              (abs_nonneg _) hMv_nn)
        _ = (Kv * Mf + Mv * Kf) * |x - y| := by ring
    have hE_deriv : ∀ᵐ t ∂volume.restrict (Icc τ P.T),
        HasDerivAt (fun s => v s * f s)
          (-(η / P.Z t) * f t ^ 2 - (η * P.Z t) * v t ^ 2) t := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hτ.1) hvf_deriv
      filter_upwards [hsub] with t ⟨hdv, hdf⟩
      have hm : HasDerivAt (fun s => v s * f s)
          ((-(η / P.Z t) * f t) * f t + v t * (-(η * P.Z t) * v t)) t := hdv.mul hdf
      have hder : (-(η / P.Z t) * f t) * f t + v t * (-(η * P.Z t) * v t) =
          -(η / P.Z t) * f t ^ 2 - (η * P.Z t) * v t ^ 2 := by ring
      rwa [hder] at hm
    have hftc := lipschitz_ftc hτ.2 (by positivity) hE_lip hE_deriv
    have hint_le : ∫ t in τ..P.T, (-(η / P.Z t) * f t ^ 2 - (η * P.Z t) * v t ^ 2) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hτ.2]
      exact integral_nonpos_of_ae' (Eventually.of_forall fun t => by
        have hZpos : 0 < P.Z t := P.hZ_min.trans_le (hb t).1
        have h1 : 0 ≤ (η / P.Z t) * f t ^ 2 := by positivity
        have h2 : 0 ≤ (η * P.Z t) * v t ^ 2 := by positivity
        linarith)
    have hET : 0 < v P.T * f P.T := by
      rw [hvT, hfT]
      have : 1 / D * (c / D) = c / D ^ 2 := by ring
      rw [this]
      exact div_pos hc (sq_pos_of_ne_zero hD_ne)
    linarith
  have hv_pos : ∀ τ ∈ Icc (0 : ℝ) P.T, 0 < v τ := by
    intro τ hτ
    by_contra hle
    push_neg at hle
    have h0mem : (0 : ℝ) ∈ Icc (v τ) (v 0) := ⟨hle, by rw [hv0]; exact hY_pos.le⟩
    obtain ⟨t, htI, hvt⟩ :=
      intermediate_value_Icc' hτ.1 (hv_cont.mono (Icc_subset_Icc_right hτ.2)) h0mem
    have hpos := hvf_pos t ⟨htI.1, htI.2.trans hτ.2⟩
    rw [hvt, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hf_pos : ∀ τ ∈ Icc (0 : ℝ) P.T, 0 < f τ := by
    intro τ hτ
    have h1 := hvf_pos τ hτ
    have h2 := hv_pos τ hτ
    exact (mul_pos_iff_of_pos_left h2).mp h1
  -- Minimum of v on [0, P.T] for Lipschitz bound of ζ = f / v
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, ⟨le_rfl, P.hT.le⟩⟩ hv_cont
  set mv : ℝ := v t_min
  have hmv_pos : 0 < mv := hv_pos t_min ht_min_mem
  have hmv_le : ∀ τ ∈ Icc (0 : ℝ) P.T, mv ≤ v τ := fun τ hτ => ht_min hτ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [hζ_eq]
    exact div_pos (hf_pos τ hτ) (hv_pos τ hτ)
  · rw [hζ_eq]
    simp only [hfT, hvT]
    field_simp [hD_ne] <;> ring
  · rintro rfl
    exact riccati_zero_Zb P hb hη
  · refine ⟨(Kf * Mv + Mf * Kv) / mv ^ 2, by positivity, fun x hx y hy => ?_⟩
    rw [hζ_eq]
    have hvx : mv ≤ v x := hmv_le x hx
    have hvy : mv ≤ v y := hmv_le y hy
    have hvx_pos : 0 < v x := lt_of_lt_of_le hmv_pos hvx
    have hvy_pos : 0 < v y := lt_of_lt_of_le hmv_pos hvy
    have hEq : f x / v x - f y / v y = ((f x - f y) * v y - f y * (v x - v y)) / (v x * v y) := by
      field_simp <;> ring
    rw [hEq, abs_div, abs_of_pos (mul_pos hvx_pos hvy_pos)]
    have hnum : |(f x - f y) * v y - f y * (v x - v y)| ≤
        (Kf * Mv + Mf * Kv) * |x - y| := by
      calc |(f x - f y) * v y - f y * (v x - v y)|
          ≤ |f x - f y| * |v y| + |f y| * |v x - v y| := by
            exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (Kf * |x - y|) * Mv + Mf * (Kv * |x - y|) := add_le_add
            (mul_le_mul (hKf x hx y hy) (by simpa [Real.norm_eq_abs] using hMv y hy)
              (abs_nonneg _) (by positivity))
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMf y hy) (hKv x hx y hy)
              (abs_nonneg _) hMf_nn)
        _ = (Kf * Mv + Mf * Kv) * |x - y| := by ring
    have hden : mv ^ 2 ≤ v x * v y := by nlinarith
    calc |(f x - f y) * v y - f y * (v x - v y)| / (v x * v y)
        ≤ ((Kf * Mv + Mf * Kv) * |x - y|) / mv ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hmv_pos) hden
      _ = (Kf * Mv + Mf * Kv) / mv ^ 2 * |x - y| := by ring
  · filter_upwards [hvf_deriv, ae_restrict_mem measurableSet_Icc] with τ ⟨hdv, hdf⟩ hτI
    rw [hζ_eq]
    have hv_ne : v τ ≠ 0 := (hv_pos τ hτI).ne'
    have hZ_ne : P.Z τ ≠ 0 := (P.hZ_min.trans_le (hb τ).1).ne'
    have hdq : HasDerivAt (fun t => f t / v t)
        ((-(η * P.Z τ) * v τ * v τ - f τ * (-(η / P.Z τ) * f τ)) / v τ ^ 2) τ :=
      hdf.div hdv hv_ne
    have hder : (-(η * P.Z τ) * v τ * v τ - f τ * (-(η / P.Z τ) * f τ)) / v τ ^ 2 =
        η / P.Z τ * ((f τ / v τ) ^ 2 - P.Z τ ^ 2) := by
      field_simp [hv_ne, hZ_ne] <;> ring
    rwa [hder] at hdq

private lemma riccati_continuousAt_bsmt (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) P.T) :
    ContinuousAt (fun c => riccatiFn P η c τ) P.Z_b := by
  obtain ⟨him, hdet, _, _⟩ := fundMat_real_props P hb hη
  have hTmem : P.T ∈ Icc (0 : ℝ) P.T := ⟨P.hT.le, le_rfl⟩
  let Φ := scalar1DFundMat P (η : ℂ)
  let Dfn : ℝ → ℝ := fun c => c * (Φ P.T 0 0).re - (Φ P.T 1 0).re
  let Yfn : ℝ → ℝ := fun c => ((Φ P.T 1 1).re - c * (Φ P.T 0 1).re) / Dfn c
  let vfn : ℝ → ℝ := fun c => Yfn c * (Φ τ 0 0).re + (Φ τ 0 1).re
  let ffn : ℝ → ℝ := fun c => Yfn c * (Φ τ 1 0).re + (Φ τ 1 1).re
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  have hD_ne : Dfn P.Z_b ≠ 0 := by
    intro h0
    have hDc : (Dfn P.Z_b : ℂ) = scalar1DDenom P (η : ℂ) := by
      unfold scalar1DDenom
      apply Complex.ext
      · simp [Dfn, Φ]
      · simp [Dfn, Φ, him P.T hTmem 0 0, him P.T hTmem 1 0]
    have := scalar1DDenom_ne_zero P (s := (η : ℂ)) (by simp [hη.le])
    rw [← hDc, h0, Complex.ofReal_zero] at this
    exact this rfl
  have hv_ne : vfn P.Z_b ≠ 0 := by
    -- Reuse positivity from riccati_props? Even simpler: vfn P.Z_b > 0 via energy/riccatiFn!
    have hζ_pos := (riccati_props P hb hη hZb_pos).1 τ hτ
    intro h0
    have : riccatiFn P η P.Z_b τ = ffn P.Z_b / vfn P.Z_b := rfl
    rw [this, h0, div_zero] at hζ_pos
    exact lt_irrefl 0 hζ_pos
  have hD_cont : ContinuousAt Dfn P.Z_b := by fun_prop
  have hY_cont : ContinuousAt Yfn P.Z_b :=
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div hD_cont hD_ne
  have hv_cont : ContinuousAt vfn P.Z_b :=
    (hY_cont.mul continuousAt_const).add continuousAt_const
  have hf_cont : ContinuousAt ffn P.Z_b :=
    (hY_cont.mul continuousAt_const).add continuousAt_const
  exact hf_cont.div hv_cont hv_ne

/-- Barrier lemma for non-decreasing `Z`: `P.Z τ ≤ riccatiFn P η P.Z_b τ` on `[0, P.T]`. -/
private lemma barrier_mono (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max)
    (hmono : MonotoneOn P.Z (Ici (0 : ℝ))) {η : ℝ} (hη : 0 < η) :
    ∀ τ ∈ Icc (0 : ℝ) P.T, P.Z τ ≤ riccatiFn P η P.Z_b τ := by
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  have hstep : ∀ ε : ℝ, 0 < ε → ∀ τ ∈ Icc (0 : ℝ) P.T, P.Z τ ≤ riccatiFn P η (P.Z_b + ε) τ := by
    intro ε hε
    have hc_pos : 0 < P.Z_b + ε := by linarith
    obtain ⟨hζ_pos, hζT, _, ⟨Kζ, hKζ_nn, hKζ⟩, hζ_deriv⟩ := riccati_props P hb hη hc_pos
    let ζ := riccatiFn P η (P.Z_b + ε)
    have hζ_cont : ContinuousOn ζ (Icc (0 : ℝ) P.T) := by
      rw [Metric.continuousOn_iff]
      intro x hx δ hδ
      refine ⟨δ / (Kζ + 1), by positivity, fun y hy hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |ζ y - ζ x| ≤ Kζ * |y - x| := hKζ y hy x hx
        _ ≤ (Kζ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
        _ < (Kζ + 1) * (δ / (Kζ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    intro τ₀ hτ₀
    by_contra hlt
    push_neg at hlt
    have hZT : P.Z P.T = P.Z_b := P.hZ_base P.T le_rfl
    have hτ₀_lt : τ₀ < P.T := by
      rcases eq_or_lt_of_le hτ₀.2 with rfl | h
      · linarith [hζT, hZT]
      · exact h
    let S : Set ℝ := {τ ∈ Icc τ₀ P.T | P.Z τ ≤ ζ τ}
    have hT_mem : P.T ∈ S := ⟨⟨hτ₀.2, le_rfl⟩, by dsimp only [ζ]; rw [hZT, hζT]; linarith⟩
    have hS_ne : S.Nonempty := ⟨P.T, hT_mem⟩
    have hS_bdd : BddBelow S := ⟨τ₀, fun t ht => ht.1.1⟩
    set τ₁ : ℝ := sInf S
    have hτ₀_le_τ₁ : τ₀ ≤ τ₁ := le_csInf hS_ne fun t ht => ht.1.1
    have hτ₁_le_T : τ₁ ≤ P.T := csInf_le hS_bdd hT_mem
    -- Show τ₀ < τ₁ using continuity of ζ at τ₀ and monotonicity of P.Z
    have hτ₀_lt_τ₁ : τ₀ < τ₁ := by
      have hcont0 := Metric.continuousOn_iff.mp hζ_cont τ₀ hτ₀ (P.Z τ₀ - ζ τ₀) (by linarith)
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont0
      set m : ℝ := min (τ₀ + δ / 2) P.T
      have hm_gt : τ₀ < m := lt_min (by linarith) hτ₀_lt
      have hm_le : m ≤ τ₁ := by
        apply le_csInf hS_ne
        intro t ht
        by_contra htm
        push_neg at htm
        have hdist : dist t τ₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.1)]
          have : t < τ₀ + δ / 2 := lt_of_lt_of_le htm (min_le_left _ _)
          linarith
        have hzt := hδ t ⟨hτ₀.1.trans ht.1.1, ht.1.2⟩ hdist
        rw [Real.dist_eq] at hzt
        have hζ_lt : ζ t < P.Z τ₀ := by linarith [(abs_lt.mp hzt).2]
        have hZ_le : P.Z τ₀ ≤ P.Z t := hmono hτ₀.1 (hτ₀.1.trans ht.1.1) ht.1.1
        linarith [ht.2]
      exact lt_of_lt_of_le hm_gt hm_le
    -- On [τ₀, τ₁), ζ t < P.Z t, so ζ' ≤ 0 a.e. on [τ₀, τ₁]
    have hle_end : ζ τ₁ ≤ ζ τ₀ := by
      have hlip_sub : ∀ x ∈ Icc τ₀ τ₁, ∀ y ∈ Icc τ₀ τ₁, |ζ x - ζ y| ≤ Kζ * |x - y| :=
        fun x hx y hy => hKζ x ⟨hτ₀.1.trans hx.1, hx.2.trans hτ₁_le_T⟩
          y ⟨hτ₀.1.trans hy.1, hy.2.trans hτ₁_le_T⟩
      have hderiv_sub := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc hτ₀.1 hτ₁_le_T) hζ_deriv
      have hftc := lipschitz_ftc hτ₀_le_τ₁ hKζ_nn hlip_sub hderiv_sub
      have hint_le : ∫ t in τ₀..τ₁, (η / P.Z t * (ζ t ^ 2 - P.Z t ^ 2)) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hτ₀_le_τ₁]
        apply integral_nonpos_of_ae'
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_ne_volume τ₁)] with t htI hne
        have ht_lt : t < τ₁ := lt_of_le_of_ne htI.2 hne
        have ht_notS : t ∉ S := fun htS => not_le_of_gt ht_lt (csInf_le hS_bdd htS)
        have hζ_lt : ζ t < P.Z t := by
          by_contra hge
          push_neg at hge
          exact ht_notS ⟨⟨htI.1.le, htI.2.trans hτ₁_le_T⟩, hge⟩
        have hZpos : 0 < P.Z t := P.hZ_min.trans_le (hb t).1
        have hζp : 0 < ζ t := hζ_pos t ⟨hτ₀.1.trans htI.1.le, htI.2.trans hτ₁_le_T⟩
        have hsq : ζ t ^ 2 - P.Z t ^ 2 ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsq
      linarith
    -- From τ₁ = sInf S and continuity of ζ at τ₁, P.Z τ₀ ≤ ζ τ₁
    have hge_end : P.Z τ₀ ≤ ζ τ₁ := by
      by_contra hbad
      push_neg at hbad
      set r : ℝ := (P.Z τ₀ - ζ τ₁) / 2
      have hr : 0 < r := by simp only [r]; linarith
      have hτ₁_mem : τ₁ ∈ Icc (0 : ℝ) P.T := ⟨hτ₀.1.trans hτ₀_le_τ₁, hτ₁_le_T⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hζ_cont τ₁ hτ₁_mem r hr
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : τ₁ < τ₁ + δ)
      have hτ₁_le_t : τ₁ ≤ t := csInf_le hS_bdd htS
      have hdist : dist t τ₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ₁_le_t)]
        linarith
      have hzt := hδ t ⟨hτ₀.1.trans htS.1.1, htS.1.2⟩ hdist
      rw [Real.dist_eq] at hzt
      have hζ_lt : ζ t < ζ τ₁ + r := by linarith [(abs_lt.mp hzt).2]
      have hZ_le : P.Z τ₀ ≤ P.Z t := hmono hτ₀.1 (hτ₀.1.trans htS.1.1) htS.1.1
      have hr_eq : r = (P.Z τ₀ - ζ τ₁) / 2 := rfl
      linarith [htS.2, hr_eq]
    linarith
  intro τ hτ
  have hcont := riccati_continuousAt_bsmt P hb hη hτ
  have hseq : Tendsto (fun n : ℕ => P.Z_b + 1 / ((n : ℝ) + 1)) atTop (𝓝 P.Z_b) := by
    simpa [one_div] using (tendsto_const_nhds (x := P.Z_b)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := hcont.tendsto.comp hseq
  exact ge_of_tendsto' hlim fun n => hstep (1 / ((n : ℝ) + 1)) (by positivity) τ hτ

/-- Barrier lemma for non-increasing `Z`: `riccatiFn P η P.Z_b τ ≤ P.Z τ` on `[0, P.T]`. -/
private lemma barrier_anti (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max)
    (hanti : AntitoneOn P.Z (Ici (0 : ℝ))) {η : ℝ} (hη : 0 < η) :
    ∀ τ ∈ Icc (0 : ℝ) P.T, riccatiFn P η P.Z_b τ ≤ P.Z τ := by
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  have hstep : ∀ c : ℝ, 0 < c → c < P.Z_b →
      ∀ τ ∈ Icc (0 : ℝ) P.T, riccatiFn P η c τ ≤ P.Z τ := by
    intro c hc_pos hc_lt
    obtain ⟨hζ_pos, hζT, _, ⟨Kζ, hKζ_nn, hKζ⟩, hζ_deriv⟩ := riccati_props P hb hη hc_pos
    let ζ := riccatiFn P η c
    have hζ_cont : ContinuousOn ζ (Icc (0 : ℝ) P.T) := by
      rw [Metric.continuousOn_iff]
      intro x hx δ hδ
      refine ⟨δ / (Kζ + 1), by positivity, fun y hy hxy => ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |ζ y - ζ x| ≤ Kζ * |y - x| := hKζ y hy x hx
        _ ≤ (Kζ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
        _ < (Kζ + 1) * (δ / (Kζ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    intro τ₀ hτ₀
    by_contra hlt
    push_neg at hlt
    have hZT : P.Z P.T = P.Z_b := P.hZ_base P.T le_rfl
    have hτ₀_lt : τ₀ < P.T := by
      rcases eq_or_lt_of_le hτ₀.2 with rfl | h
      · linarith [hζT, hZT]
      · exact h
    let S : Set ℝ := {τ ∈ Icc τ₀ P.T | ζ τ ≤ P.Z τ}
    have hT_mem : P.T ∈ S := ⟨⟨hτ₀.2, le_rfl⟩, by dsimp only [ζ]; rw [hZT, hζT]; linarith⟩
    have hS_ne : S.Nonempty := ⟨P.T, hT_mem⟩
    have hS_bdd : BddBelow S := ⟨τ₀, fun t ht => ht.1.1⟩
    set τ₁ : ℝ := sInf S
    have hτ₀_le_τ₁ : τ₀ ≤ τ₁ := le_csInf hS_ne fun t ht => ht.1.1
    have hτ₁_le_T : τ₁ ≤ P.T := csInf_le hS_bdd hT_mem
    have hτ₀_lt_τ₁ : τ₀ < τ₁ := by
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousOn_iff.mp hζ_cont τ₀ hτ₀ (ζ τ₀ - P.Z τ₀) (by linarith)
      set m : ℝ := min (τ₀ + δ / 2) P.T
      have hm_gt : τ₀ < m := lt_min (by linarith) hτ₀_lt
      have hm_le : m ≤ τ₁ := by
        apply le_csInf hS_ne
        intro t ht
        by_contra htm
        push_neg at htm
        have hdist : dist t τ₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.1)]
          have : t < τ₀ + δ / 2 := lt_of_lt_of_le htm (min_le_left _ _)
          linarith
        have hzt := hδ t ⟨hτ₀.1.trans ht.1.1, ht.1.2⟩ hdist
        rw [Real.dist_eq] at hzt
        have hζ_gt : P.Z τ₀ < ζ t := by linarith [(abs_lt.mp hzt).1]
        have hZ_ge : P.Z t ≤ P.Z τ₀ := hanti hτ₀.1 (hτ₀.1.trans ht.1.1) ht.1.1
        linarith [ht.2]
      exact lt_of_lt_of_le hm_gt hm_le
    have hge_end : ζ τ₀ ≤ ζ τ₁ := by
      have hlip_sub : ∀ x ∈ Icc τ₀ τ₁, ∀ y ∈ Icc τ₀ τ₁, |ζ x - ζ y| ≤ Kζ * |x - y| :=
        fun x hx y hy => hKζ x ⟨hτ₀.1.trans hx.1, hx.2.trans hτ₁_le_T⟩
          y ⟨hτ₀.1.trans hy.1, hy.2.trans hτ₁_le_T⟩
      have hderiv_sub := ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc hτ₀.1 hτ₁_le_T) hζ_deriv
      have hftc := lipschitz_ftc hτ₀_le_τ₁ hKζ_nn hlip_sub hderiv_sub
      have hint_ge : 0 ≤ ∫ t in τ₀..τ₁, (η / P.Z t * (ζ t ^ 2 - P.Z t ^ 2)) := by
        rw [intervalIntegral.integral_of_le hτ₀_le_τ₁]
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_ne_volume τ₁)] with t htI hne
        have ht_lt : t < τ₁ := lt_of_le_of_ne htI.2 hne
        have ht_notS : t ∉ S := fun htS => not_le_of_gt ht_lt (csInf_le hS_bdd htS)
        have hζ_gt : P.Z t < ζ t := by
          by_contra hle
          push_neg at hle
          exact ht_notS ⟨⟨htI.1.le, htI.2.trans hτ₁_le_T⟩, hle⟩
        have hZpos : 0 < P.Z t := P.hZ_min.trans_le (hb t).1
        have hsq : 0 ≤ ζ t ^ 2 - P.Z t ^ 2 := by nlinarith
        exact mul_nonneg (by positivity) hsq
      linarith
    have hle_end : ζ τ₁ ≤ P.Z τ₀ := by
      by_contra hbad
      push_neg at hbad
      set r : ℝ := (ζ τ₁ - P.Z τ₀) / 2
      have hr : 0 < r := by simp only [r]; linarith
      have hτ₁_mem : τ₁ ∈ Icc (0 : ℝ) P.T := ⟨hτ₀.1.trans hτ₀_le_τ₁, hτ₁_le_T⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hζ_cont τ₁ hτ₁_mem r hr
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : τ₁ < τ₁ + δ)
      have hτ₁_le_t : τ₁ ≤ t := csInf_le hS_bdd htS
      have hdist : dist t τ₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ₁_le_t)]
        linarith
      have hzt := hδ t ⟨hτ₀.1.trans htS.1.1, htS.1.2⟩ hdist
      rw [Real.dist_eq] at hzt
      have hζ_gt : ζ τ₁ - r < ζ t := by linarith [(abs_lt.mp hzt).1]
      have hZ_le : P.Z t ≤ P.Z τ₀ := hanti hτ₀.1 (hτ₀.1.trans htS.1.1) htS.1.1
      have hr_eq : r = (ζ τ₁ - P.Z τ₀) / 2 := rfl
      linarith [htS.2, hr_eq]
    linarith
  intro τ hτ
  have hcont := riccati_continuousAt_bsmt P hb hη hτ
  have hseq : Tendsto (fun n : ℕ => P.Z_b - P.Z_b / ((n : ℝ) + 2)) atTop (𝓝 P.Z_b) := by
    have h0 : Tendsto (fun n : ℕ => P.Z_b / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
      simpa [div_eq_mul_inv] using h1.const_mul P.Z_b
    simpa using tendsto_const_nhds.sub h0
  have hlim := hcont.tendsto.comp hseq
  refine le_of_tendsto' hlim fun n => hstep (P.Z_b - P.Z_b / ((n : ℝ) + 2)) ?_ ?_ τ hτ
  · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have : P.Z_b / ((n : ℝ) + 2) < P.Z_b := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  · have : 0 < P.Z_b / ((n : ℝ) + 2) := by positivity
    linarith

/-- Positive Lipschitz integrating factor `E` solving `E' = -g E`, `E(0) = 1` a.e. on `[0, T]`. -/
private lemma exists_integrating_factor {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ τ ∈ Icc (0 : ℝ) T, |g τ| ≤ M) :
    ∃ E : ℝ → ℝ, E 0 = 1 ∧ (∀ τ ∈ Icc (0 : ℝ) T, 0 < E τ) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T, |E x - E y| ≤ K * |x - y|) ∧
      ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt E (-g τ * E τ) τ := by
  let A : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun τ _ _ => -(g τ : ℂ)
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun τ _ _ => (g τ : ℂ)
  have hA_meas : ∀ i j : Fin 1, Measurable (fun τ => A τ i j) :=
    fun _ _ => (Complex.continuous_ofReal.measurable.comp hg_meas).neg
  have hB_meas : ∀ i j : Fin 1, Measurable (fun τ => B τ i j) :=
    fun _ _ => Complex.continuous_ofReal.measurable.comp hg_meas
  have hA_bd : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : Fin 1, ‖A τ i j‖ ≤ M := by
    intro τ hτ _ _; simpa [A, Complex.norm_real, Real.norm_eq_abs] using hg_bd τ hτ
  have hB_bd : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : Fin 1, ‖B τ i j‖ ≤ M := by
    intro τ hτ _ _; simpa [B, Complex.norm_real, Real.norm_eq_abs] using hg_bd τ hτ
  obtain ⟨_, hvoltA, hacA, hderivA⟩ := peanoBaker_solves_ode hT.le hM hA_meas hA_bd
  obtain ⟨_, hvoltB, hacB, hderivB⟩ := peanoBaker_solves_ode hT.le hM hB_meas hB_bd
  have himA : ∀ τ ∈ Icc (0 : ℝ) T, (peanoBaker A τ 0 0).im = 0 := by
    intro τ hτ
    have hc := peanoBaker_conj hT.le hM hA_meas hA_bd (B := A)
      (fun u _ _ _ => by simp [A]) hτ 0 0
    have := congrArg Complex.im hc
    simp at this
    linarith
  have himB : ∀ τ ∈ Icc (0 : ℝ) T, (peanoBaker B τ 0 0).im = 0 := by
    intro τ hτ
    have hc := peanoBaker_conj hT.le hM hB_meas hB_bd (B := B)
      (fun u _ _ _ => by simp [B]) hτ 0 0
    have := congrArg Complex.im hc
    simp at this
    linarith
  let E : ℝ → ℝ := fun τ => (peanoBaker A τ 0 0).re
  let Einv : ℝ → ℝ := fun τ => (peanoBaker B τ 0 0).re
  have hE0 : E 0 = 1 := by simp [E, peanoBaker_zero]
  have hEinv0 : Einv 0 = 1 := by simp [Einv, peanoBaker_zero]
  have hcontA : ContinuousOn (fun τ => peanoBaker A τ 0 0) (Icc (0 : ℝ) T) := by
    simpa [uIcc_of_le hT.le] using (hacA 0 0).continuousOn
  have hcontB : ContinuousOn (fun τ => peanoBaker B τ 0 0) (Icc (0 : ℝ) T) := by
    simpa [uIcc_of_le hT.le] using (hacB 0 0).continuousOn
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontB
  have hCA_nn : 0 ≤ CA := (norm_nonneg _).trans (hCA 0 ⟨le_rfl, hT.le⟩)
  have hCB_nn : 0 ≤ CB := (norm_nonneg _).trans (hCB 0 ⟨le_rfl, hT.le⟩)
  have hE_lip : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T, |E x - E y| ≤ (M * CA) * |x - y| := by
    intro x hx y hy
    have hsub : peanoBaker A x 0 0 - peanoBaker A y 0 0 =
        ∫ u in y..x, (A u * peanoBaker A u) 0 0 := by
      rw [hvoltA x hx 0 0, hvoltA y hy 0 0]
      have hint : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
          IntervalIntegrable (fun u => (A u * peanoBaker A u) 0 0) volume a b := by
        intro a b ha hb'
        have hsubI : uIoc a b ⊆ Icc (0 : ℝ) T := by
          intro u hu
          rcases le_total a b with hab | hba
          · rw [uIoc_of_le hab] at hu; exact ⟨ha.1.trans hu.1.le, hu.2.trans hb'.2⟩
          · rw [uIoc_of_ge hba] at hu; exact ⟨hb'.1.trans hu.1.le, hu.2.trans ha.2⟩
        rw [intervalIntegrable_iff]
        refine (integrableOn_const_Ioc (min a b) (max a b) (M * CA)).mono' ?_ ?_
        · simp only [Matrix.mul_apply, Fin.sum_univ_one]
          exact ((hA_meas 0 0).aestronglyMeasurable.mul
            (hcontA.aestronglyMeasurable measurableSet_Icc)).mono_set hsubI
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have huI := hsubI hu
          simp only [Matrix.mul_apply, Fin.sum_univ_one, norm_mul]
          exact mul_le_mul (hA_bd u huI 0 0) (hCA u huI) (norm_nonneg _) hM
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint 0 y ⟨le_rfl, hT.le⟩ hy) (hint y x hy hx)
      linear_combination -hadj
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := fun u => (A u * peanoBaker A u) 0 0)
      (C := M * CA) (fun u hu => by
        have huI : u ∈ Icc (0 : ℝ) T := by
          rcases le_total y x with hyx | hxy
          · rw [uIoc_of_le hyx] at hu; exact ⟨hy.1.trans hu.1.le, hu.2.trans hx.2⟩
          · rw [uIoc_of_ge hxy] at hu; exact ⟨hx.1.trans hu.1.le, hu.2.trans hy.2⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_one, norm_mul]
        exact mul_le_mul (hA_bd u huI 0 0) (hCA u huI) (norm_nonneg _) hM)
    rw [← hsub] at hnorm
    have hre : |E x - E y| = |(peanoBaker A x 0 0 - peanoBaker A y 0 0).re| := by
      dsimp only [E]; rw [Complex.sub_re]
    rw [hre]
    first
    | exact (Complex.abs_re_le_norm _).trans hnorm
    | (rw [mul_comm] at hnorm; exact (Complex.abs_re_le_norm _).trans hnorm)
  have hEinv_lip : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T,
      |Einv x - Einv y| ≤ (M * CB) * |x - y| := by
    intro x hx y hy
    have hsub : peanoBaker B x 0 0 - peanoBaker B y 0 0 =
        ∫ u in y..x, (B u * peanoBaker B u) 0 0 := by
      rw [hvoltB x hx 0 0, hvoltB y hy 0 0]
      have hint : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
          IntervalIntegrable (fun u => (B u * peanoBaker B u) 0 0) volume a b := by
        intro a b ha hb'
        have hsubI : uIoc a b ⊆ Icc (0 : ℝ) T := by
          intro u hu
          rcases le_total a b with hab | hba
          · rw [uIoc_of_le hab] at hu; exact ⟨ha.1.trans hu.1.le, hu.2.trans hb'.2⟩
          · rw [uIoc_of_ge hba] at hu; exact ⟨hb'.1.trans hu.1.le, hu.2.trans ha.2⟩
        rw [intervalIntegrable_iff]
        refine (integrableOn_const_Ioc (min a b) (max a b) (M * CB)).mono' ?_ ?_
        · simp only [Matrix.mul_apply, Fin.sum_univ_one]
          exact ((hB_meas 0 0).aestronglyMeasurable.mul
            (hcontB.aestronglyMeasurable measurableSet_Icc)).mono_set hsubI
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have huI := hsubI hu
          simp only [Matrix.mul_apply, Fin.sum_univ_one, norm_mul]
          exact mul_le_mul (hB_bd u huI 0 0) (hCB u huI) (norm_nonneg _) hM
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint 0 y ⟨le_rfl, hT.le⟩ hy) (hint y x hy hx)
      linear_combination -hadj
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := fun u => (B u * peanoBaker B u) 0 0)
      (C := M * CB) (fun u hu => by
        have huI : u ∈ Icc (0 : ℝ) T := by
          rcases le_total y x with hyx | hxy
          · rw [uIoc_of_le hyx] at hu; exact ⟨hy.1.trans hu.1.le, hu.2.trans hx.2⟩
          · rw [uIoc_of_ge hxy] at hu; exact ⟨hx.1.trans hu.1.le, hu.2.trans hy.2⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_one, norm_mul]
        exact mul_le_mul (hB_bd u huI 0 0) (hCB u huI) (norm_nonneg _) hM)
    rw [← hsub] at hnorm
    have hre : |Einv x - Einv y| = |(peanoBaker B x 0 0 - peanoBaker B y 0 0).re| := by
      dsimp only [Einv]; rw [Complex.sub_re]
    rw [hre]
    first
    | exact (Complex.abs_re_le_norm _).trans hnorm
    | (rw [mul_comm] at hnorm; exact (Complex.abs_re_le_norm _).trans hnorm)
  have hE_deriv : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt E (-g τ * E τ) τ := by
    filter_upwards [hderivA, ae_restrict_mem measurableSet_Icc] with τ hτ hτI
    have h1 : HasDerivAt E ((A τ * peanoBaker A τ) 0 0).re τ := hasDerivAt_re_aux (hτ 0 0)
    have hder : ((A τ * peanoBaker A τ) 0 0).re = -g τ * E τ := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp only [E, A, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, himA τ hτI, mul_zero, sub_zero, neg_zero]
    rwa [hder] at h1
  have hEinv_deriv : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Einv (g τ * Einv τ) τ := by
    filter_upwards [hderivB, ae_restrict_mem measurableSet_Icc] with τ hτ hτI
    have h1 : HasDerivAt Einv ((B τ * peanoBaker B τ) 0 0).re τ := hasDerivAt_re_aux (hτ 0 0)
    have hder : ((B τ * peanoBaker B τ) 0 0).re = g τ * Einv τ := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      simp only [Einv, B, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, himB τ hτI, mul_zero, sub_zero]
    rwa [hder] at h1
  have hprod_one : ∀ τ ∈ Icc (0 : ℝ) T, E τ * Einv τ = 1 := by
    intro τ hτ
    have hlip_prod : ∀ x ∈ Icc (0 : ℝ) τ, ∀ y ∈ Icc (0 : ℝ) τ,
        |E x * Einv x - E y * Einv y| ≤ (M * CA * CB + CA * (M * CB)) * |x - y| := by
      intro x hx y hy
      have hx' : x ∈ Icc (0 : ℝ) T := ⟨hx.1, hx.2.trans hτ.2⟩
      have hy' : y ∈ Icc (0 : ℝ) T := ⟨hy.1, hy.2.trans hτ.2⟩
      have h1 : E x * Einv x - E y * Einv y = (E x - E y) * Einv x + E y * (Einv x - Einv y) := by
        ring
      rw [h1]
      calc |(E x - E y) * Einv x + E y * (Einv x - Einv y)|
          ≤ |E x - E y| * |Einv x| + |E y| * |Einv x - Einv y| := by
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (M * CA * |x - y|) * CB + CA * (M * CB * |x - y|) := add_le_add
            (mul_le_mul (hE_lip x hx' y hy') ((Complex.abs_re_le_norm _).trans (hCB x hx'))
              (abs_nonneg _) (by positivity))
            (mul_le_mul ((Complex.abs_re_le_norm _).trans (hCA y hy')) (hEinv_lip x hx' y hy')
              (abs_nonneg _) hCA_nn)
        _ = (M * CA * CB + CA * (M * CB)) * |x - y| := by ring
    have hderiv_prod : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) τ),
        HasDerivAt (fun s => E s * Einv s) 0 t := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) hE_deriv
      have h2 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) hEinv_deriv
      filter_upwards [h1, h2] with t ht1 ht2
      have hm : HasDerivAt (fun s => E s * Einv s)
          ((-g t * E t) * Einv t + E t * (g t * Einv t)) t := ht1.mul ht2
      have hder : (-g t * E t) * Einv t + E t * (g t * Einv t) = 0 := by ring
      rwa [hder] at hm
    have hftc := lipschitz_ftc hτ.1 (by positivity) hlip_prod hderiv_prod
    simp only [intervalIntegral.integral_zero, hE0, hEinv0, mul_one] at hftc
    linarith
  have hE_pos : ∀ τ ∈ Icc (0 : ℝ) T, 0 < E τ := by
    have hE_cont : ContinuousOn E (Icc (0 : ℝ) T) :=
      Complex.continuous_re.comp_continuousOn hcontA
    intro τ hτ
    by_contra hle
    push_neg at hle
    have h0mem : (0 : ℝ) ∈ Icc (E τ) (E 0) := ⟨hle, by rw [hE0]; norm_num⟩
    obtain ⟨t, htI, hEt⟩ :=
      intermediate_value_Icc' hτ.1 (hE_cont.mono (Icc_subset_Icc_right hτ.2)) h0mem
    have h1 := hprod_one t ⟨htI.1, htI.2.trans hτ.2⟩
    rw [hEt, zero_mul] at h1
    norm_num at h1
  exact ⟨E, hE0, hE_pos, ⟨M * CA, by positivity, hE_lip⟩, hE_deriv⟩

/-- Comparison of `Z_eff(η₁)` vs `Z_eff(η₂)` via the integrating factor on `δ = ζ₁ - ζ₂`. -/
private lemma riccati_eta_diff (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    ∃ E : ℝ → ℝ, (∀ τ ∈ Icc (0 : ℝ) P.T, 0 < E τ) ∧
      scalar1DZeff P η₂ - scalar1DZeff P η₁ =
        ∫ τ in (0 : ℝ)..P.T,
          E τ * ((η₁ - η₂) / P.Z τ * (riccatiFn P η₂ P.Z_b τ ^ 2 - P.Z τ ^ 2)) := by
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  let ζ₁ := riccatiFn P η₁ P.Z_b
  let ζ₂ := riccatiFn P η₂ P.Z_b
  obtain ⟨_, hζ₁T, _, ⟨K₁, hK₁_nn, hK₁⟩, hζ₁_deriv⟩ := riccati_props P hb hη₁ hZb_pos
  obtain ⟨_, hζ₂T, _, ⟨K₂, hK₂_nn, hK₂⟩, hζ₂_deriv⟩ := riccati_props P hb hη₂ hZb_pos
  have hζ₁0 : ζ₁ 0 = scalar1DZeff P η₁ := riccati_zero_Zb P hb hη₁
  have hζ₂0 : ζ₂ 0 = scalar1DZeff P η₂ := riccati_zero_Zb P hb hη₂
  have hζ₁_cont : ContinuousOn ζ₁ (Icc (0 : ℝ) P.T) := by
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    refine ⟨δ / (K₁ + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |ζ₁ y - ζ₁ x| ≤ K₁ * |y - x| := hK₁ y hy x hx
      _ ≤ (K₁ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (K₁ + 1) * (δ / (K₁ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hζ₂_cont : ContinuousOn ζ₂ (Icc (0 : ℝ) P.T) := by
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    refine ⟨δ / (K₂ + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |ζ₂ y - ζ₂ x| ≤ K₂ * |y - x| := hK₂ y hy x hx
      _ ≤ (K₂ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (K₂ + 1) * (δ / (K₂ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ₁_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ₂_cont
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, P.hT.le⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, P.hT.le⟩)
  -- Clamp ζ₁, ζ₂ outside [0, P.T] for measurability of g
  let clamp : ℝ → ℝ := fun x => max 0 (min P.T x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc (0 : ℝ) P.T := fun x =>
    ⟨le_max_left _ _, max_le P.hT.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hζ₁c_cont : Continuous (fun x => ζ₁ (clamp x)) :=
    hζ₁_cont.comp_continuous hclamp_cont hclamp_mem
  have hζ₂c_cont : Continuous (fun x => ζ₂ (clamp x)) :=
    hζ₂_cont.comp_continuous hclamp_cont hclamp_mem
  let g : ℝ → ℝ := fun τ => η₁ * (ζ₁ (clamp τ) + ζ₂ (clamp τ)) / P.Z τ
  have hg_meas : Measurable g :=
    (measurable_const.mul (hζ₁c_cont.measurable.add hζ₂c_cont.measurable)).div P.hZ_meas
  have hg_bd : ∀ τ ∈ Icc (0 : ℝ) P.T, |g τ| ≤ η₁ * (M₁ + M₂) / P.Z_min := by
    intro τ hτ
    have hZpos : 0 < P.Z τ := P.hZ_min.trans_le (hb τ).1
    have hcl : clamp τ = τ := by simp [clamp, min_eq_right hτ.2, max_eq_right hτ.1]
    simp only [g, hcl, abs_div, abs_mul, abs_of_pos hη₁, abs_of_pos hZpos]
    have hsum : |ζ₁ τ + ζ₂ τ| ≤ M₁ + M₂ :=
      (abs_add_le _ _).trans (add_le_add
        (by simpa [Real.norm_eq_abs] using hM₁ τ hτ)
        (by simpa [Real.norm_eq_abs] using hM₂ τ hτ))
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum hη₁.le) P.hZ_min (hb τ).1
  have hZmin_pos : 0 < P.Z_min := P.hZ_min
  obtain ⟨E, hE0, hE_pos, ⟨KE, hKE_nn, hKE⟩, hE_deriv⟩ :=
    exists_integrating_factor P.hT (by positivity) hg_meas hg_bd
  have hE_cont : ContinuousOn E (Icc (0 : ℝ) P.T) := by
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    refine ⟨δ / (KE + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |E y - E x| ≤ KE * |y - x| := hKE y hy x hx
      _ ≤ (KE + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (KE + 1) * (δ / (KE + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
  have hME_nn : 0 ≤ ME := (norm_nonneg _).trans (hME 0 ⟨le_rfl, P.hT.le⟩)
  have hprod_lip : ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |E x * (ζ₁ x - ζ₂ x) - E y * (ζ₁ y - ζ₂ y)| ≤
        (KE * (M₁ + M₂) + ME * (K₁ + K₂)) * |x - y| := by
    intro x hx y hy
    have h1 : E x * (ζ₁ x - ζ₂ x) - E y * (ζ₁ y - ζ₂ y) =
        (E x - E y) * (ζ₁ x - ζ₂ x) + E y * ((ζ₁ x - ζ₁ y) - (ζ₂ x - ζ₂ y)) := by ring
    rw [h1]
    have hδx : |ζ₁ x - ζ₂ x| ≤ M₁ + M₂ :=
      (abs_sub _ _).trans (add_le_add
        (by simpa [Real.norm_eq_abs] using hM₁ x hx)
        (by simpa [Real.norm_eq_abs] using hM₂ x hx))
    have hδdiff : |(ζ₁ x - ζ₁ y) - (ζ₂ x - ζ₂ y)| ≤ (K₁ + K₂) * |x - y| :=
      (abs_sub _ _).trans (by linarith [hK₁ x hx y hy, hK₂ x hx y hy])
    calc |(E x - E y) * (ζ₁ x - ζ₂ x) + E y * ((ζ₁ x - ζ₁ y) - (ζ₂ x - ζ₂ y))|
        ≤ |E x - E y| * |ζ₁ x - ζ₂ x| + |E y| * |(ζ₁ x - ζ₁ y) - (ζ₂ x - ζ₂ y)| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (KE * |x - y|) * (M₁ + M₂) + ME * ((K₁ + K₂) * |x - y|) := add_le_add
          (mul_le_mul (hKE x hx y hy) hδx (abs_nonneg _) (by positivity))
          (mul_le_mul (by simpa [Real.norm_eq_abs] using hME y hy) hδdiff
            (abs_nonneg _) hME_nn)
      _ = (KE * (M₁ + M₂) + ME * (K₁ + K₂)) * |x - y| := by ring
  have hprod_deriv : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
      HasDerivAt (fun t => E t * (ζ₁ t - ζ₂ t))
        (E τ * ((η₁ - η₂) / P.Z τ * (ζ₂ τ ^ 2 - P.Z τ ^ 2))) τ := by
    filter_upwards [hE_deriv, hζ₁_deriv, hζ₂_deriv, ae_restrict_mem measurableSet_Icc] with
      τ hdE hd1 hd2 hτI
    have hcl : clamp τ = τ := by simp [clamp, min_eq_right hτI.2, max_eq_right hτI.1]
    have hZ_ne : P.Z τ ≠ 0 := (P.hZ_min.trans_le (hb τ).1).ne'
    have hm : HasDerivAt (fun t => E t * (ζ₁ t - ζ₂ t))
        ((-g τ * E τ) * (ζ₁ τ - ζ₂ τ) +
          E τ * (η₁ / P.Z τ * (ζ₁ τ ^ 2 - P.Z τ ^ 2) -
            η₂ / P.Z τ * (ζ₂ τ ^ 2 - P.Z τ ^ 2))) τ :=
      hdE.mul (hd1.sub hd2)
    have hder : (-g τ * E τ) * (ζ₁ τ - ζ₂ τ) +
        E τ * (η₁ / P.Z τ * (ζ₁ τ ^ 2 - P.Z τ ^ 2) -
          η₂ / P.Z τ * (ζ₂ τ ^ 2 - P.Z τ ^ 2)) =
        E τ * ((η₁ - η₂) / P.Z τ * (ζ₂ τ ^ 2 - P.Z τ ^ 2)) := by
      simp only [g, hcl]
      field_simp [hZ_ne] <;> ring
    rwa [hder] at hm
  have hftc := lipschitz_ftc P.hT.le (by positivity) hprod_lip hprod_deriv
  have hζ₁T' : ζ₁ P.T = P.Z_b := hζ₁T
  have hζ₂T' : ζ₂ P.T = P.Z_b := hζ₂T
  rw [hζ₁T', hζ₂T', sub_self, mul_zero, hE0, one_mul, hζ₁0, hζ₂0] at hftc
  refine ⟨E, hE_pos, ?_⟩
  linarith

/-- Exact logarithmic deficit identity for `Z_eff(η)` vs `expAvg η (log ∘ Z)`. -/
private lemma log_deficit_eq (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η) :
    expAvg η (fun τ => Real.log (P.Z τ)) - Real.log (scalar1DZeff P η) =
      ∫ τ in (0 : ℝ)..P.T,
        2 * η * Real.exp (-2 * η * τ) *
          (Real.sinh (Real.log (riccatiFn P η P.Z_b τ / P.Z τ)) -
            Real.log (riccatiFn P η P.Z_b τ / P.Z τ)) := by
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  let ζ := riccatiFn P η P.Z_b
  obtain ⟨hζ_pos, hζT, _, ⟨Kζ, hKζ_nn, hKζ⟩, hζ_deriv⟩ := riccati_props P hb hη hZb_pos
  have hζ0 : ζ 0 = scalar1DZeff P η := riccati_zero_Zb P hb hη
  have hζ_cont : ContinuousOn ζ (Icc (0 : ℝ) P.T) := by
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    refine ⟨δ / (Kζ + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |ζ y - ζ x| ≤ Kζ * |y - x| := hKζ y hy x hx
      _ ≤ (Kζ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (Kζ + 1) * (δ / (Kζ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, P.hT.le⟩⟩ hζ_cont
  set mζ : ℝ := ζ tmin
  have hmζ_pos : 0 < mζ := hζ_pos tmin htmin_mem
  have hlogζ_cont : ContinuousOn (fun τ => Real.log (ζ τ)) (Icc (0 : ℝ) P.T) :=
    fun τ hτ => (Real.continuousAt_log (hζ_pos τ hτ).ne').comp_continuousWithinAt (hζ_cont τ hτ)
  obtain ⟨Mlog, hMlog⟩ := isCompact_Icc.exists_bound_of_continuousOn hlogζ_cont
  have hMlog_nn : 0 ≤ Mlog := (norm_nonneg _).trans (hMlog 0 ⟨le_rfl, P.hT.le⟩)
  have hlog_lip : ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |Real.log (ζ x) - Real.log (ζ y)| ≤ (Kζ / mζ) * |x - y| := by
    intro x hx y hy
    have hlog_mvt : ∀ a b : ℝ, mζ ≤ a → mζ ≤ b → |Real.log a - Real.log b| ≤ |a - b| / mζ := by
      intro a b ha hb'
      rcases eq_or_ne a b with rfl | hne
      · simp
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hcont : ContinuousOn Real.log (Icc a b) :=
          fun t ht => (Real.continuousAt_log (lt_of_lt_of_le hmζ_pos (ha.trans ht.1)).ne').continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t => t⁻¹) hab hcont
          (fun t ht => Real.hasDerivAt_log (lt_of_lt_of_le hmζ_pos (ha.trans ht.1.le)).ne')
        have hEq : Real.log b - Real.log a = c⁻¹ * (b - a) := by
          rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope; linarith
        rw [abs_sub_comm, hEq, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hmζ_pos (ha.trans hc.1.le))),
          abs_sub_comm]
        have hcinv : c⁻¹ ≤ mζ⁻¹ := inv_anti₀ hmζ_pos (ha.trans hc.1.le)
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hcinv (abs_nonneg _)
      · have hcont : ContinuousOn Real.log (Icc b a) :=
          fun t ht => (Real.continuousAt_log (lt_of_lt_of_le hmζ_pos (hb'.trans ht.1)).ne').continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t => t⁻¹) hba hcont
          (fun t ht => Real.hasDerivAt_log (lt_of_lt_of_le hmζ_pos (hb'.trans ht.1.le)).ne')
        have hEq : Real.log a - Real.log b = c⁻¹ * (a - b) := by
          rw [eq_div_iff (sub_ne_zero.mpr hba.ne')] at hslope; linarith
        rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hmζ_pos (hb'.trans hc.1.le)))]
        have hcinv : c⁻¹ ≤ mζ⁻¹ := inv_anti₀ hmζ_pos (hb'.trans hc.1.le)
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hcinv (abs_nonneg _)
    calc |Real.log (ζ x) - Real.log (ζ y)|
        ≤ |ζ x - ζ y| / mζ := hlog_mvt (ζ x) (ζ y) (htmin hx) (htmin hy)
      _ ≤ (Kζ * |x - y|) / mζ := div_le_div_of_nonneg_right (hKζ x hx y hy) hmζ_pos.le
      _ = (Kζ / mζ) * |x - y| := by ring
  have hexp_lip : ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |Real.exp (-2 * η * x) - Real.exp (-2 * η * y)| ≤ (2 * η) * |x - y| := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · simp
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t => Real.exp (-2 * η * t)) (fun t => Real.exp (-2 * η * t) * (-2 * η)) hxy
        (by fun_prop) (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (-2 * η)).exp)
      have hEq : Real.exp (-2 * η * y) - Real.exp (-2 * η * x) =
          Real.exp (-2 * η * c) * (-(2 * η)) * (y - x) := by
        rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope; linarith
      rw [abs_sub_comm, hEq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_pos (by positivity : 0 < 2 * η), abs_sub_comm]
      have hexp1 : Real.exp (-2 * η * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1, hc.1])
      calc Real.exp (-2 * η * c) * (2 * η) * |x - y|
          = Real.exp (-2 * η * c) * (2 * η * |x - y|) := by ring
        _ ≤ 1 * (2 * η * |x - y|) := mul_le_mul_of_nonneg_right hexp1 (by positivity)
        _ = 2 * η * |x - y| := one_mul _
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t => Real.exp (-2 * η * t)) (fun t => Real.exp (-2 * η * t) * (-2 * η)) hyx
        (by fun_prop) (fun t _ => by simpa using ((hasDerivAt_id t).const_mul (-2 * η)).exp)
      have hEq : Real.exp (-2 * η * x) - Real.exp (-2 * η * y) =
          Real.exp (-2 * η * c) * (-(2 * η)) * (x - y) := by
        rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hslope; linarith
      rw [hEq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_pos (by positivity : 0 < 2 * η)]
      have hexp1 : Real.exp (-2 * η * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1, hc.1])
      calc Real.exp (-2 * η * c) * (2 * η) * |x - y|
          = Real.exp (-2 * η * c) * (2 * η * |x - y|) := by ring
        _ ≤ 1 * (2 * η * |x - y|) := mul_le_mul_of_nonneg_right hexp1 (by positivity)
        _ = 2 * η * |x - y| := one_mul _
  have hG_lip : ∀ x ∈ Icc (0 : ℝ) P.T, ∀ y ∈ Icc (0 : ℝ) P.T,
      |Real.exp (-2 * η * x) * Real.log (ζ x) - Real.exp (-2 * η * y) * Real.log (ζ y)| ≤
        (2 * η * Mlog + Kζ / mζ) * |x - y| := by
    intro x hx y hy
    have h1 : Real.exp (-2 * η * x) * Real.log (ζ x) - Real.exp (-2 * η * y) * Real.log (ζ y) =
        (Real.exp (-2 * η * x) - Real.exp (-2 * η * y)) * Real.log (ζ x) +
          Real.exp (-2 * η * y) * (Real.log (ζ x) - Real.log (ζ y)) := by ring
    rw [h1]
    have hey1 : |Real.exp (-2 * η * y)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
    calc |(Real.exp (-2 * η * x) - Real.exp (-2 * η * y)) * Real.log (ζ x) +
          Real.exp (-2 * η * y) * (Real.log (ζ x) - Real.log (ζ y))|
        ≤ |Real.exp (-2 * η * x) - Real.exp (-2 * η * y)| * |Real.log (ζ x)| +
          |Real.exp (-2 * η * y)| * |Real.log (ζ x) - Real.log (ζ y)| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (2 * η * |x - y|) * Mlog + 1 * ((Kζ / mζ) * |x - y|) := add_le_add
          (mul_le_mul (hexp_lip x hx y hy) (by simpa [Real.norm_eq_abs] using hMlog x hx)
            (abs_nonneg _) (by positivity))
          (mul_le_mul hey1 (hlog_lip x hx y hy) (abs_nonneg _) zero_le_one)
      _ = (2 * η * Mlog + Kζ / mζ) * |x - y| := by ring
  have hG_deriv : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) P.T),
      HasDerivAt (fun t => Real.exp (-2 * η * t) * Real.log (ζ t))
        (2 * η * Real.exp (-2 * η * τ) *
            (Real.sinh (Real.log (ζ τ / P.Z τ)) - Real.log (ζ τ / P.Z τ)) -
          (2 * η * Real.exp (-2 * η * τ)) * Real.log (P.Z τ)) τ := by
    filter_upwards [hζ_deriv, ae_restrict_mem measurableSet_Icc] with τ hd hτI
    have hζp : 0 < ζ τ := hζ_pos τ hτI
    have hZp : 0 < P.Z τ := P.hZ_min.trans_le (hb τ).1
    have hde : HasDerivAt (fun t => Real.exp (-2 * η * t)) (Real.exp (-2 * η * τ) * (-2 * η)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-2 * η)).exp
    have hdl : HasDerivAt (fun t => Real.log (ζ t))
        ((η / P.Z τ * (ζ τ ^ 2 - P.Z τ ^ 2)) / ζ τ) τ := hd.log hζp.ne'
    have hm : HasDerivAt (fun t => Real.exp (-2 * η * t) * Real.log (ζ t))
        (Real.exp (-2 * η * τ) * (-2 * η) * Real.log (ζ τ) +
          Real.exp (-2 * η * τ) * ((η / P.Z τ * (ζ τ ^ 2 - P.Z τ ^ 2)) / ζ τ)) τ :=
      hde.mul hdl
    have hder : Real.exp (-2 * η * τ) * (-2 * η) * Real.log (ζ τ) +
        Real.exp (-2 * η * τ) * ((η / P.Z τ * (ζ τ ^ 2 - P.Z τ ^ 2)) / ζ τ) =
        2 * η * Real.exp (-2 * η * τ) *
          (Real.sinh (Real.log (ζ τ / P.Z τ)) - Real.log (ζ τ / P.Z τ)) -
          (2 * η * Real.exp (-2 * η * τ)) * Real.log (P.Z τ) := by
      have hsinh_eq : Real.sinh (Real.log (ζ τ / P.Z τ)) = (ζ τ / P.Z τ - P.Z τ / ζ τ) / 2 := by
        rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hζp hZp), inv_div]
      have hlog_div : Real.log (ζ τ / P.Z τ) = Real.log (ζ τ) - Real.log (P.Z τ) :=
        Real.log_div hζp.ne' hZp.ne'
      rw [hsinh_eq, hlog_div]
      have hζne : ζ τ ≠ 0 := hζp.ne'
      have hZne : P.Z τ ≠ 0 := hZp.ne'
      field_simp [hζne, hZne] <;> ring
    rwa [hder] at hm
  have hftc := lipschitz_ftc P.hT.le (by positivity) hG_lip hG_deriv
  have hζT' : ζ P.T = P.Z_b := hζT
  rw [hζT', hζ0, mul_zero, Real.exp_zero, one_mul] at hftc
  -- Split the integral of the difference
  have hlogZ_meas : Measurable (fun τ => Real.log (P.Z τ)) := Real.measurable_log.comp P.hZ_meas
  set MlogZ : ℝ := max |Real.log P.Z_min| |Real.log P.Z_max|
  have hlogZ_bd : ∀ τ : ℝ, |Real.log (P.Z τ)| ≤ MlogZ := by
    intro τ
    have ⟨hlo, hhi⟩ := hb τ
    have h1 : Real.log P.Z_min ≤ Real.log (P.Z τ) := Real.log_le_log P.hZ_min hlo
    have h2 : Real.log (P.Z τ) ≤ Real.log P.Z_max :=
      Real.log_le_log (P.hZ_min.trans_le hlo) hhi
    rw [abs_le]
    simp only [MlogZ]
    exact ⟨by linarith [neg_abs_le (Real.log P.Z_min), le_max_left |Real.log P.Z_min| |Real.log P.Z_max|],
           by linarith [le_abs_self (Real.log P.Z_max), le_max_right |Real.log P.Z_min| |Real.log P.Z_max|]⟩
  have hsplit_log := expAvg_split_bdd P.hT hη hlogZ_meas hlogZ_bd
    (fun τ hτ => by rw [P.hZ_base τ hτ])
  have hint_log : IntervalIntegrable
      (fun τ => (2 * η * Real.exp (-2 * η * τ)) * Real.log (P.Z τ)) volume 0 P.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.hT.le]
    exact (expAvg_integrable_bdd hη hlogZ_meas hlogZ_bd).mono_set Ioc_subset_Ioi_self
  have hint_sinh : IntervalIntegrable
      (fun τ => 2 * η * Real.exp (-2 * η * τ) *
        (Real.sinh (Real.log (ζ τ / P.Z τ)) - Real.log (ζ τ / P.Z τ))) volume 0 P.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le P.hT.le]
    obtain ⟨Mζ, hMζ⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_cont
    have hMζ_nn : 0 ≤ Mζ := (norm_nonneg _).trans (hMζ 0 ⟨le_rfl, P.hT.le⟩)
    set B : ℝ := |Real.log (mζ / P.Z_max)| + |Real.log (Mζ / P.Z_min)| + 1
    have hdom := integrableOn_const_Ioc 0 P.T (2 * η * (Real.sinh B + B))
    refine hdom.mono' ?_ ?_
    · have hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Ioc 0 P.T)) :=
        (hζ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hdiv_meas : AEStronglyMeasurable (fun τ => Real.log (ζ τ / P.Z τ))
          (volume.restrict (Ioc 0 P.T)) :=
        Real.measurable_log.comp_aemeasurable
          (hζ_meas.aemeasurable.div P.hZ_meas.aemeasurable) |>.aestronglyMeasurable
      have hexp_meas : AEStronglyMeasurable (fun τ => 2 * η * Real.exp (-2 * η * τ))
          (volume.restrict (Ioc 0 P.T)) := by fun_prop
      exact hexp_meas.mul ((Real.continuous_sinh.comp_aestronglyMeasurable hdiv_meas).sub hdiv_meas)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) P.T := ⟨hτ.1.le, hτ.2⟩
      have hζp : 0 < ζ τ := hζ_pos τ hτI
      have hZp : 0 < P.Z τ := P.hZ_min.trans_le (hb τ).1
      have hZmax_pos : 0 < P.Z_max := P.hZ_min.trans_le (P.hZ_b.1.trans P.hZ_b.2)
      have hratio_lo : mζ / P.Z_max ≤ ζ τ / P.Z τ :=
        div_le_div₀ (by positivity) (htmin hτI) hZp (hb τ).2
      have hratio_hi : ζ τ / P.Z τ ≤ Mζ / P.Z_min :=
        div_le_div₀ hMζ_nn (by simpa [Real.norm_eq_abs, abs_of_pos hζp] using hMζ τ hτI)
          P.hZ_min (hb τ).1
      have hlog_bd : |Real.log (ζ τ / P.Z τ)| ≤ B := by
        have h1 : Real.log (mζ / P.Z_max) ≤ Real.log (ζ τ / P.Z τ) :=
          Real.log_le_log (by positivity) hratio_lo
        have h2 : Real.log (ζ τ / P.Z τ) ≤ Real.log (Mζ / P.Z_min) :=
          Real.log_le_log (div_pos hζp hZp) hratio_hi
        rw [abs_le]
        simp only [B]
        exact ⟨by linarith [neg_abs_le (Real.log (mζ / P.Z_max)), abs_nonneg (Real.log (Mζ / P.Z_min))],
               by linarith [le_abs_self (Real.log (Mζ / P.Z_min)), abs_nonneg (Real.log (mζ / P.Z_max))]⟩
      have hsinh_bd : |Real.sinh (Real.log (ζ τ / P.Z τ))| ≤ Real.sinh B := by
        rw [abs_le]
        have hmono_sh : Monotone Real.sinh := by
          intro a b hab
          have : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
          have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
          rw [Real.sinh_eq, Real.sinh_eq]; linarith
        have ⟨hl, hr⟩ := abs_le.mp hlog_bd
        exact ⟨by rw [← Real.sinh_neg]; exact hmono_sh hl, hmono_sh hr⟩
      have hexp1 : Real.exp (-2 * η * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc 2 * η * Real.exp (-2 * η * τ) *
            |Real.sinh (Real.log (ζ τ / P.Z τ)) - Real.log (ζ τ / P.Z τ)|
          ≤ 2 * η * 1 * (Real.sinh B + B) := by
            apply mul_le_mul
            · nlinarith
            · exact (abs_sub _ _).trans (add_le_add hsinh_bd hlog_bd)
            · exact abs_nonneg _
            · positivity
        _ = 2 * η * (Real.sinh B + B) := by ring
  rw [intervalIntegral.integral_sub hint_sinh hint_log] at hftc
  linarith

/-- Jensen's inequality `exp(expAvg η (log ∘ Z)) ≤ expAvg η Z` with strictness characterization. -/
private lemma jensen_expAvg (P : ImpedanceProfile1D)
    (hb : ∀ τ, P.Z_min ≤ P.Z τ ∧ P.Z τ ≤ P.Z_max) {η : ℝ} (hη : 0 < η) :
    Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ≤ expAvg η P.Z ∧
    (Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) = expAvg η P.Z →
      ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), P.Z τ = P.Z_b) := by
  set M : ℝ := expAvg η P.Z
  have hZmax_pos : 0 < P.Z_max := P.hZ_min.trans_le (P.hZ_b.1.trans P.hZ_b.2)
  have hIntZ : IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * P.Z τ)
      (Ioi (0 : ℝ)) volume :=
    expAvg_integrable_bdd hη P.hZ_meas (fun τ => by
      rw [abs_of_pos (P.hZ_min.trans_le (hb τ).1)]; exact (hb τ).2)
  have hInt1 : IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * (1 : ℝ))
      (Ioi (0 : ℝ)) volume :=
    expAvg_integrable_bdd hη measurable_const (M := 1) (fun _ => by norm_num)
  have hM_ge : P.Z_min ≤ M := by
    rw [← expAvg_const_eq hη P.Z_min]
    unfold expAvg M
    apply setIntegral_mono_on
      (expAvg_integrable_bdd hη measurable_const (fun _ => by rw [abs_of_pos P.hZ_min]))
      hIntZ measurableSet_Ioi
    intro τ _
    exact mul_le_mul_of_nonneg_left (hb τ).1 (by positivity)
  have hM_pos : 0 < M := P.hZ_min.trans_le hM_ge
  have hlogZ_meas : Measurable (fun τ => Real.log (P.Z τ)) := Real.measurable_log.comp P.hZ_meas
  set MlogZ : ℝ := max |Real.log P.Z_min| |Real.log P.Z_max|
  have hlogZ_bd : ∀ τ : ℝ, |Real.log (P.Z τ)| ≤ MlogZ := by
    intro τ
    have ⟨hlo, hhi⟩ := hb τ
    have h1 : Real.log P.Z_min ≤ Real.log (P.Z τ) := Real.log_le_log P.hZ_min hlo
    have h2 : Real.log (P.Z τ) ≤ Real.log P.Z_max :=
      Real.log_le_log (P.hZ_min.trans_le hlo) hhi
    rw [abs_le]
    simp only [MlogZ]
    exact ⟨by linarith [neg_abs_le (Real.log P.Z_min), le_max_left |Real.log P.Z_min| |Real.log P.Z_max|],
           by linarith [le_abs_self (Real.log P.Z_max), le_max_right |Real.log P.Z_min| |Real.log P.Z_max|]⟩
  have hIntLog : IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * Real.log (P.Z τ))
      (Ioi (0 : ℝ)) volume :=
    expAvg_integrable_bdd hη hlogZ_meas hlogZ_bd
  let gap : ℝ → ℝ := fun τ =>
    (2 * η * Real.exp (-2 * η * τ)) * (P.Z τ / M - 1 - Real.log (P.Z τ / M))
  have hgap_nonneg : ∀ τ : ℝ, 0 ≤ gap τ := by
    intro τ
    have hZp : 0 < P.Z τ := P.hZ_min.trans_le (hb τ).1
    have hle := Real.log_le_sub_one_of_pos (div_pos hZp hM_pos)
    exact mul_nonneg (by positivity) (by linarith)
  have hgap_eq : gap = fun τ =>
      (1 / M) * ((2 * η * Real.exp (-2 * η * τ)) * P.Z τ) -
      (1 - Real.log M) * ((2 * η * Real.exp (-2 * η * τ)) * 1) -
      ((2 * η * Real.exp (-2 * η * τ)) * Real.log (P.Z τ)) := by
    ext τ
    have hZp : 0 < P.Z τ := P.hZ_min.trans_le (hb τ).1
    simp only [gap, Real.log_div hZp.ne' hM_pos.ne']
    ring
  have hgap_int : IntegrableOn gap (Ioi (0 : ℝ)) volume := by
    rw [hgap_eq]
    exact ((hIntZ.const_mul (1 / M)).sub (hInt1.const_mul (1 - Real.log M))).sub hIntLog
  have hgap_val : ∫ τ in Ioi (0 : ℝ), gap τ =
      Real.log M - expAvg η (fun τ => Real.log (P.Z τ)) := by
    rw [hgap_eq]
    dsimp only
    have hIntDiff : IntegrableOn
        (fun τ => (1 / M) * ((2 * η * Real.exp (-2 * η * τ)) * P.Z τ) -
          (1 - Real.log M) * ((2 * η * Real.exp (-2 * η * τ)) * 1))
        (Ioi (0 : ℝ)) volume :=
      (hIntZ.const_mul (1 / M)).sub (hInt1.const_mul (1 - Real.log M))
    rw [integral_sub hIntDiff hIntLog,
      integral_sub (hIntZ.const_mul (1 / M)) (hInt1.const_mul (1 - Real.log M)),
      integral_const_mul, integral_const_mul]
    have h1 : ∫ τ in Ioi (0 : ℝ), (2 * η * Real.exp (-2 * η * τ)) * (1 : ℝ) = 1 :=
      expAvg_const_eq hη 1
    rw [h1]
    change (1 / M) * M - (1 - Real.log M) * 1 - expAvg η (fun τ => Real.log (P.Z τ)) =
      Real.log M - expAvg η (fun τ => Real.log (P.Z τ))
    field_simp [hM_pos.ne'] <;> ring
  have hgap_ge0 : 0 ≤ ∫ τ in Ioi (0 : ℝ), gap τ :=
    setIntegral_nonneg measurableSet_Ioi fun τ _ => hgap_nonneg τ
  have hle : Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ≤ M := by
    rw [← Real.exp_log hM_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨hle, fun heq => ?_⟩
  have hlog_eq : expAvg η (fun τ => Real.log (P.Z τ)) = Real.log M := by
    rw [← heq, Real.log_exp]
  have hgap_zero : ∫ τ in Ioi (0 : ℝ), gap τ = 0 := by linarith
  have hgap_ae : gap =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hgap_nonneg) hgap_int).mp hgap_zero
  have hZ_eq_M : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), P.Z τ = M := by
    filter_upwards [hgap_ae] with τ hτ
    have hpos_w : 0 < 2 * η * Real.exp (-2 * η * τ) := by positivity
    have h0 : P.Z τ / M - 1 - Real.log (P.Z τ / M) = 0 :=
      (mul_eq_zero.mp hτ).resolve_left hpos_w.ne'
    have hZp : 0 < P.Z τ := P.hZ_min.trans_le (hb τ).1
    have hdiv1 : P.Z τ / M = 1 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
      have hexp : Real.exp (P.Z τ / M - 1) = P.Z τ / M := by
        rw [show P.Z τ / M - 1 = Real.log (P.Z τ / M) by linarith,
          Real.exp_log (div_pos hZp hM_pos)]
      linarith
    exact (div_eq_one_iff_eq hM_pos.ne').mp hdiv1
  -- Deduce M = P.Z_b by evaluating on Ioi P.T ⊆ Ioi 0 (which has infinite measure)
  have hM_eq_Zb : M = P.Z_b := by
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi P.hT.le) hZ_eq_M
    have hne : volume (Ioi P.T) ≠ 0 := by
      rw [Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    have hex : ∃ τ ∈ Ioi P.T, P.Z τ = M := by
      by_contra hno
      push_neg at hno
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi] at hsub
      have hEq : {τ | ¬ P.Z τ = M} ∩ Ioi P.T = Ioi P.T := by
        ext τ; simp only [mem_inter_iff, mem_setOf_eq, and_iff_right_iff_imp]; exact hno τ
      rw [hEq] at hsub
      exact hne hsub
    obtain ⟨τ, hτ, hZM⟩ := hex
    rw [← hZM, P.hZ_base τ (le_of_lt hτ)]
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  filter_upwards [hZ_eq_M] with τ hτ
  rw [hτ, hM_eq_Zb]

/-- **Theorem 1(d) (Monotone non-decreasing profile upgrade):**
If `Z` is non-decreasing on `[0, ∞)` (with positive right limit `Z₀` at `0⁺`), then
`η ↦ Z_b Re Y(η)` is non-decreasing on `(0, ∞)`, satisfies `1 ≤ Z_b Re Y(η) ≤ Z_b / Z₀`, and
`⟨1/Z⟩_η⁻¹ ≤ Z_eff(η) ≤ exp(⟨ln Z⟩_η) ≤ ⟨Z⟩_η`, with strict inequalities whenever `Z` is not
a.e. equal to `Z_b` on `[0, ∞)`. -/
theorem theorem_scalar1d_part_d_nondecreasing (P : ImpedanceProfile1D)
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
        Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) < expAvg η P.Z) := by
  let Q := clipP P
  have hQ_bd : ∀ τ, Q.Z_min ≤ Q.Z τ ∧ Q.Z τ ≤ Q.Z_max := clipP_bounds P
  have hQ_mono : MonotoneOn Q.Z (Ici (0 : ℝ)) := clipP_mono P hmono
  have hQ_ae : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), Q.Z τ = P.Z τ := clipP_ae P
  have hQ_Zb : Q.Z_b = P.Z_b := rfl
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  have havgZ : ∀ η : ℝ, expAvg η Q.Z = expAvg η P.Z := fun η => expAvg_congr_ae hQ_ae
  have havgLog : ∀ η : ℝ, expAvg η (fun τ => Real.log (Q.Z τ)) =
      expAvg η (fun τ => Real.log (P.Z τ)) := fun η =>
    expAvg_congr_ae (hQ_ae.mono fun τ hτ => congrArg Real.log hτ)
  have havgInv : ∀ η : ℝ, expAvg η (fun τ => (Q.Z τ)⁻¹) =
      expAvg η (fun τ => (P.Z τ)⁻¹) := fun η =>
    expAvg_congr_ae (hQ_ae.mono fun τ hτ => congrArg Inv.inv hτ)
  have hQ_Z₀ : Tendsto Q.Z (𝓝[>] (0 : ℝ)) (𝓝 Z₀) :=
    hZ₀.congr' (eventually_nhdsWithin_of_forall fun τ hτ =>
      (clipP_Z_eq_of_mono_pos P hmono hτ).symm)
  -- Helper: geometric-mean bound + equality case on Q
  have hgeo : ∀ η : ℝ, 0 < η →
      scalar1DZeff Q η ≤ Real.exp (expAvg η (fun τ => Real.log (Q.Z τ))) ∧
      (scalar1DZeff Q η = Real.exp (expAvg η (fun τ => Real.log (Q.Z τ))) →
        ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), Q.Z τ = Q.Z_b) := by
    intro η hη
    have hbar := barrier_mono Q hQ_bd hQ_mono hη
    have hdef := log_deficit_eq Q hQ_bd hη
    have hZeff_pos : 0 < scalar1DZeff Q η :=
      one_div_pos.mpr (scalar1DMobility_pos_real Q hη).2.1
    let ζ := riccatiFn Q η Q.Z_b
    let fn : ℝ → ℝ := fun τ =>
      2 * η * Real.exp (-2 * η * τ) *
        (Real.sinh (Real.log (ζ τ / Q.Z τ)) - Real.log (ζ τ / Q.Z τ))
    have hfn_nn : ∀ τ ∈ Ioc (0 : ℝ) Q.T, 0 ≤ fn τ := by
      intro τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) Q.T := ⟨hτ.1.le, hτ.2⟩
      have hZp : 0 < Q.Z τ := Q.hZ_min.trans_le (hQ_bd τ).1
      have hge1 : 1 ≤ ζ τ / Q.Z τ := (one_le_div hZp).mpr (hbar τ hτI)
      have hlog_nn : 0 ≤ Real.log (ζ τ / Q.Z τ) := Real.log_nonneg hge1
      have hsh := le_sinh_of_nonneg' hlog_nn
      exact mul_nonneg (by positivity) (by linarith)
    have hdef_nn : 0 ≤ expAvg η (fun τ => Real.log (Q.Z τ)) - Real.log (scalar1DZeff Q η) := by
      rw [hdef, intervalIntegral.integral_of_le Q.hT.le]
      exact setIntegral_nonneg measurableSet_Ioc hfn_nn
    have hle : scalar1DZeff Q η ≤ Real.exp (expAvg η (fun τ => Real.log (Q.Z τ))) := by
      rw [← Real.exp_log hZeff_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    refine ⟨hle, fun heq => ?_⟩
    have hzero : ∫ τ in Ioc (0 : ℝ) Q.T, fn τ = 0 := by
      rw [← intervalIntegral.integral_of_le Q.hT.le, ← hdef, heq, Real.log_exp, sub_self]
    obtain ⟨hζ_pos, hζT, _, ⟨Kζ, hKζ_nn, hKζ⟩, hζ_deriv⟩ :=
      riccati_props Q hQ_bd hη (Q.hZ_min.trans_le Q.hZ_b.1)
    have hfn_int : IntegrableOn fn (Ioc (0 : ℝ) Q.T) volume := by
      -- Reuse boundedness on [0, Q.T]
      have hζ_cont : ContinuousOn ζ (Icc (0 : ℝ) Q.T) := by
        rw [Metric.continuousOn_iff]
        intro x hx δ hδ
        refine ⟨δ / (Kζ + 1), by positivity, fun y hy hxy => ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        calc |ζ y - ζ x| ≤ Kζ * |y - x| := hKζ y hy x hx
          _ ≤ (Kζ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
          _ < (Kζ + 1) * (δ / (Kζ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
          _ = δ := mul_div_cancel₀ δ (by positivity)
      obtain ⟨Mζ, hMζ⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_cont
      obtain ⟨tmin, htmin_mem, htmin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, Q.hT.le⟩⟩ hζ_cont
      set mζ := ζ tmin
      have hmζ_pos : 0 < mζ := hζ_pos tmin htmin_mem
      have hMζ_nn : 0 ≤ Mζ := (norm_nonneg _).trans (hMζ 0 ⟨le_rfl, Q.hT.le⟩)
      have hQmax_pos : 0 < Q.Z_max := Q.hZ_min.trans_le (Q.hZ_b.1.trans Q.hZ_b.2)
      set B := |Real.log (mζ / Q.Z_max)| + |Real.log (Mζ / Q.Z_min)| + 1
      refine (integrableOn_const_Ioc 0 Q.T (2 * η * (Real.sinh B + B))).mono' ?_ ?_
      · have hζ_m : AEStronglyMeasurable ζ (volume.restrict (Ioc (0 : ℝ) Q.T)) :=
          (hζ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        have hd_m := (Real.measurable_log.comp_aemeasurable
          (hζ_m.aemeasurable.div Q.hZ_meas.aemeasurable)).aestronglyMeasurable
        have he_m : AEStronglyMeasurable (fun τ => 2 * η * Real.exp (-2 * η * τ))
            (volume.restrict (Ioc 0 Q.T)) := by fun_prop
        exact he_m.mul ((Real.continuous_sinh.comp_aestronglyMeasurable hd_m).sub hd_m)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτI : τ ∈ Icc (0 : ℝ) Q.T := ⟨hτ.1.le, hτ.2⟩
        have hζp : 0 < ζ τ := hζ_pos τ hτI
        have hZp : 0 < Q.Z τ := Q.hZ_min.trans_le (hQ_bd τ).1
        have hratio_lo : mζ / Q.Z_max ≤ ζ τ / Q.Z τ :=
          div_le_div₀ (by positivity) (htmin hτI) hZp (hQ_bd τ).2
        have hratio_hi : ζ τ / Q.Z τ ≤ Mζ / Q.Z_min :=
          div_le_div₀ hMζ_nn (by simpa [Real.norm_eq_abs, abs_of_pos hζp] using hMζ τ hτI)
            Q.hZ_min (hQ_bd τ).1
        have hlog_bd : |Real.log (ζ τ / Q.Z τ)| ≤ B := by
          have h1 := Real.log_le_log (by positivity : 0 < mζ / Q.Z_max) hratio_lo
          have h2 := Real.log_le_log (div_pos hζp hZp) hratio_hi
          rw [abs_le]
          simp only [B]
          exact ⟨by linarith [neg_abs_le (Real.log (mζ / Q.Z_max)), abs_nonneg (Real.log (Mζ / Q.Z_min))],
                 by linarith [le_abs_self (Real.log (Mζ / Q.Z_min)), abs_nonneg (Real.log (mζ / Q.Z_max))]⟩
        have hsinh_bd : |Real.sinh (Real.log (ζ τ / Q.Z τ))| ≤ Real.sinh B := by
          rw [abs_le]
          have hmono_sh : Monotone Real.sinh := fun a b hab => by
            have h1 := Real.exp_le_exp.mpr hab
            have h2 := Real.exp_le_exp.mpr (neg_le_neg hab)
            rw [Real.sinh_eq, Real.sinh_eq]; linarith
          have ⟨hl, hr⟩ := abs_le.mp hlog_bd
          exact ⟨by rw [← Real.sinh_neg]; exact hmono_sh hl, hmono_sh hr⟩
        have hexp1 : Real.exp (-2 * η * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        calc 2 * η * Real.exp (-2 * η * τ) *
              |Real.sinh (Real.log (ζ τ / Q.Z τ)) - Real.log (ζ τ / Q.Z τ)|
            ≤ 2 * η * 1 * (Real.sinh B + B) := by
              apply mul_le_mul
              · nlinarith
              · exact (abs_sub _ _).trans (add_le_add hsinh_bd hlog_bd)
              · exact abs_nonneg _
              · positivity
          _ = 2 * η * (Real.sinh B + B) := by ring
    have hfn_ae0 : fn =ᵐ[volume.restrict (Ioc (0 : ℝ) Q.T)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc hfn_nn) hfn_int).mp hzero
    have hζ_eq_Z : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) Q.T), ζ τ = Q.Z τ := by
      filter_upwards [hfn_ae0, ae_restrict_mem measurableSet_Ioc] with τ hτ0 hτI
      have hpos_w : 0 < 2 * η * Real.exp (-2 * η * τ) := by positivity
      have hsh_eq : Real.sinh (Real.log (ζ τ / Q.Z τ)) = Real.log (ζ τ / Q.Z τ) := by
        have := (mul_eq_zero.mp hτ0).resolve_left hpos_w.ne'
        linarith
      have hZp : 0 < Q.Z τ := Q.hZ_min.trans_le (hQ_bd τ).1
      have hge1 : 1 ≤ ζ τ / Q.Z τ := (one_le_div hZp).mpr (hbar τ ⟨hτI.1.le, hτI.2⟩)
      have hlog_nn : 0 ≤ Real.log (ζ τ / Q.Z τ) := Real.log_nonneg hge1
      have hlog0 : Real.log (ζ τ / Q.Z τ) = 0 := by
        by_contra hne
        have hpos : 0 < Real.log (ζ τ / Q.Z τ) := lt_of_le_of_ne hlog_nn (Ne.symm hne)
        linarith [lt_sinh_of_pos' hpos]
      have hdiv1 : ζ τ / Q.Z τ = 1 := by
        have := Real.exp_log (div_pos (hζ_pos τ ⟨hτI.1.le, hτI.2⟩) hZp)
        rw [hlog0, Real.exp_zero] at this
        exact this.symm
      exact (div_eq_one_iff_eq hZp.ne').mp hdiv1
    -- Hence ζ' = 0 a.e. on [0, Q.T], so ζ ≡ Q.Z_b on [0, Q.T], so Q.Z = Q.Z_b a.e. on [0, ∞)
    have hζ_const : ∀ τ ∈ Icc (0 : ℝ) Q.T, ζ τ = Q.Z_b := by
      intro τ hτ
      have hderiv0 : ∀ᵐ t ∂volume.restrict (Icc τ Q.T), HasDerivAt ζ 0 t := by
        have h1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hτ.1) hζ_deriv
        have h2 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) Q.T), ζ t = Q.Z t := by
          rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        have h3 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hτ.1) h2
        filter_upwards [h1, h3] with t hdt heqt
        change HasDerivAt ζ (η / Q.Z t * (ζ t ^ 2 - Q.Z t ^ 2)) t at hdt
        rw [heqt, sub_self, mul_zero] at hdt
        exact hdt
      have hftc := lipschitz_ftc hτ.2 hKζ_nn
        (fun x hx y hy => hKζ x ⟨hτ.1.trans hx.1, hx.2⟩ y ⟨hτ.1.trans hy.1, hy.2⟩) hderiv0
      simp only [intervalIntegral.integral_zero, hζT] at hftc
      linarith
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    rw [← Ioc_union_Ioi_eq_Ioi Q.hT.le]
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hζ_eq_Z, ae_restrict_mem measurableSet_Ioc] with τ hτ hτI
      rw [← hτ, hζ_const τ ⟨hτI.1.le, hτI.2⟩]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      exact Q.hZ_base τ (le_of_lt hτ)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Monotonicity of η ↦ P.Z_b * (scalar1DMobility P (η : ℂ)).re
    intro η₁ η₂ hη₁ h12
    have hη₂ : 0 < η₂ := lt_of_lt_of_le hη₁ h12
    obtain ⟨E, hE_pos, hdiff⟩ := riccati_eta_diff Q hQ_bd hη₁ hη₂
    have hbar2 := barrier_mono Q hQ_bd hQ_mono hη₂
    have hint_le : ∫ τ in (0 : ℝ)..Q.T,
        E τ * ((η₁ - η₂) / Q.Z τ * (riccatiFn Q η₂ Q.Z_b τ ^ 2 - Q.Z τ ^ 2)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le Q.hT.le]
      apply integral_nonpos_of_ae'
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) Q.T := ⟨hτ.1.le, hτ.2⟩
      have hZp : 0 < Q.Z τ := Q.hZ_min.trans_le (hQ_bd τ).1
      have hge := hbar2 τ hτI
      have hsq : 0 ≤ riccatiFn Q η₂ Q.Z_b τ ^ 2 - Q.Z τ ^ 2 := by nlinarith
      have hneg : (η₁ - η₂) / Q.Z τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hZp.le
      exact mul_nonpos_of_nonneg_of_nonpos (hE_pos τ hτI).le
        (mul_nonpos_of_nonpos_of_nonneg hneg hsq)
    have hZeff_le : scalar1DZeff Q η₂ ≤ scalar1DZeff Q η₁ := by linarith
    rw [clipP_Zeff, clipP_Zeff] at hZeff_le
    have hY1_pos : 0 < (scalar1DMobility P (η₁ : ℂ)).re := (scalar1DMobility_pos_real P hη₁).2.1
    have hY2_pos : 0 < (scalar1DMobility P (η₂ : ℂ)).re := (scalar1DMobility_pos_real P hη₂).2.1
    have hY_le : (scalar1DMobility P (η₁ : ℂ)).re ≤ (scalar1DMobility P (η₂ : ℂ)).re := by
      unfold scalar1DZeff at hZeff_le
      rwa [one_div, one_div, inv_le_inv₀ hY2_pos hY1_pos] at hZeff_le
    exact mul_le_mul_of_nonneg_left hY_le hZb_pos.le
  · -- Part 2: Non-strict bounds for every η > 0
    intro η hη
    obtain ⟨hhar, harith, hZb_lo, _, _, _⟩ := theorem_scalar1d_part_b P hη
    have hY_pos : 0 < (scalar1DMobility P (η : ℂ)).re := (scalar1DMobility_pos_real P hη).2.1
    -- 1 ≤ P.Z_b * (Y η).re via P.Z τ ≤ P.Z_b on Ioi 0
    have h1_le : 1 ≤ P.Z_b * (scalar1DMobility P (η : ℂ)).re := by
      have hQ_le_Zb : ∀ τ : ℝ, 0 ≤ τ → Q.Z τ ≤ Q.Z_b := by
        intro τ hτ
        by_cases hT : τ ≤ Q.T
        · exact (hQ_mono hτ Q.hT.le hT).trans_eq (Q.hZ_base Q.T le_rfl)
        · exact le_of_eq (Q.hZ_base τ (le_of_not_ge hT))
      have hIntQ := expAvg_integrable_bdd hη Q.hZ_meas (fun τ => by
        rw [abs_of_pos (Q.hZ_min.trans_le (hQ_bd τ).1)]; exact (hQ_bd τ).2)
      have hIntZb := expAvg_integrable_bdd hη (W := fun _ => Q.Z_b) measurable_const
        (fun _ => by rw [abs_of_pos (Q.hZ_min.trans_le Q.hZ_b.1)])
      have havg_le : expAvg η P.Z ≤ P.Z_b := by
        rw [← havgZ η, ← hQ_Zb, ← expAvg_const_eq hη Q.Z_b]
        unfold expAvg
        exact setIntegral_mono_on hIntQ hIntZb measurableSet_Ioi fun τ hτ =>
          mul_le_mul_of_nonneg_left (hQ_le_Zb τ (le_of_lt hτ)) (by positivity)
      have havg_pos : 0 < expAvg η P.Z := by
        have hIntMin := expAvg_integrable_bdd hη (W := fun _ => Q.Z_min) measurable_const
          (fun _ => by rw [abs_of_pos Q.hZ_min])
        have hge : Q.Z_min ≤ expAvg η P.Z := by
          rw [← havgZ η, ← expAvg_const_eq hη Q.Z_min]
          unfold expAvg
          exact setIntegral_mono_on hIntMin hIntQ measurableSet_Ioi fun τ _ =>
            mul_le_mul_of_nonneg_left (hQ_bd τ).1 (by positivity)
        exact Q.hZ_min.trans_le hge
      have hdiv : 1 ≤ P.Z_b / expAvg η P.Z := (one_le_div havg_pos).mpr havg_le
      exact hdiv.trans hZb_lo
    -- P.Z_b * (Y η).re ≤ P.Z_b / Z₀ via barrier Q.Z τ ≤ ζ τ as τ → 0⁺
    have h_le_Z0 : P.Z_b * (scalar1DMobility P (η : ℂ)).re ≤ P.Z_b / Z₀ := by
      have hbar := barrier_mono Q hQ_bd hQ_mono hη
      obtain ⟨_, _, _, ⟨Kζ, hKζ_nn, hKζ⟩, _⟩ :=
        riccati_props Q hQ_bd hη (Q.hZ_min.trans_le Q.hZ_b.1)
      have hζ_cont : ContinuousOn (riccatiFn Q η Q.Z_b) (Icc (0 : ℝ) Q.T) := by
        rw [Metric.continuousOn_iff]
        intro x hx δ hδ
        refine ⟨δ / (Kζ + 1), by positivity, fun y hy hxy => ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        calc |riccatiFn Q η Q.Z_b y - riccatiFn Q η Q.Z_b x| ≤ Kζ * |y - x| := hKζ y hy x hx
          _ ≤ (Kζ + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
          _ < (Kζ + 1) * (δ / (Kζ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
          _ = δ := mul_div_cancel₀ δ (by positivity)
      have hζ_lim : Tendsto (riccatiFn Q η Q.Z_b) (𝓝[>] (0 : ℝ)) (𝓝 (scalar1DZeff Q η)) := by
        rw [← riccati_zero_Zb Q hQ_bd hη]
        have h1 : Tendsto (riccatiFn Q η Q.Z_b) (𝓝[Icc 0 Q.T] (0 : ℝ)) (𝓝 (riccatiFn Q η Q.Z_b 0)) :=
          hζ_cont 0 ⟨le_rfl, Q.hT.le⟩
        refine h1.mono_left ?_
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Ioo_mem_nhdsGT Q.hT) fun t ht => ⟨ht.1.le, ht.2.le⟩
      have hZ0_le : Z₀ ≤ scalar1DZeff P η := by
        rw [← clipP_Zeff P η]
        refine le_of_tendsto_of_tendsto hQ_Z₀ hζ_lim ?_
        exact Filter.mem_of_superset (Ioo_mem_nhdsGT Q.hT) fun t ht => hbar t ⟨ht.1.le, ht.2.le⟩
      unfold scalar1DZeff at hZ0_le
      have hY_le : (scalar1DMobility P (η : ℂ)).re ≤ 1 / Z₀ := by
        have hmul : Z₀ * (scalar1DMobility P (η : ℂ)).re ≤ 1 := (le_div_iff₀ hY_pos).mp hZ0_le
        exact (le_div_iff₀ hZ₀_pos).mpr (by linarith)
      calc P.Z_b * (scalar1DMobility P (η : ℂ)).re
          ≤ P.Z_b * (1 / Z₀) := mul_le_mul_of_nonneg_left hY_le hZb_pos.le
        _ = P.Z_b / Z₀ := by ring
    have hgeo1 := (hgeo η hη).1
    rw [clipP_Zeff, havgLog] at hgeo1
    have hjen1 := (jensen_expAvg Q hQ_bd hη).1
    rw [havgLog, havgZ] at hjen1
    exact ⟨h1_le, h_le_Z0, hhar, hgeo1, hjen1⟩
  · -- Part 3: Strict inequalities when Z ≠ Z_b a.e.
    intro hnot η hη
    have hnotQ : ¬ ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), Q.Z τ = Q.Z_b := by
      intro hQeq
      apply hnot
      filter_upwards [hQeq, hQ_ae] with τ h1 h2
      rw [← h2, h1, hQ_Zb]
    obtain ⟨hhar, _, _, _, _, hhar_iff⟩ := theorem_scalar1d_part_b P hη
    have h1 : (expAvg η (fun τ => (P.Z τ)⁻¹))⁻¹ < scalar1DZeff P η := by
      refine lt_of_le_of_ne hhar fun heq => hnot (hhar_iff.mp heq.symm)
    obtain ⟨hgeo_le, hgeo_eq⟩ := hgeo η hη
    have h2 : scalar1DZeff P η < Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) := by
      rw [← clipP_Zeff P η, ← havgLog η]
      exact lt_of_le_of_ne hgeo_le fun heq => hnotQ (hgeo_eq heq)
    obtain ⟨hjen_le, hjen_eq⟩ := jensen_expAvg Q hQ_bd hη
    have h3 : Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) < expAvg η P.Z := by
      rw [← havgLog η, ← havgZ η]
      exact lt_of_le_of_ne hjen_le fun heq => hnotQ (hjen_eq heq)
    exact ⟨h1, h2, h3⟩

/-- **Theorem 1(d) (Monotone non-increasing profile converse):**
If `Z` is non-increasing on `[0, ∞)`, then `η ↦ Z_b Re Y(η)` is non-increasing on `(0, ∞)` and
`exp(⟨ln Z⟩_η) ≤ Z_eff(η)` for every `η > 0`. -/
theorem theorem_scalar1d_part_d_nonincreasing (P : ImpedanceProfile1D)
    (hanti : AntitoneOn P.Z (Ici (0 : ℝ))) :
    (∀ η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      P.Z_b * (scalar1DMobility P (η₂ : ℂ)).re ≤ P.Z_b * (scalar1DMobility P (η₁ : ℂ)).re) ∧
    (∀ η : ℝ, 0 < η →
      Real.exp (expAvg η (fun τ => Real.log (P.Z τ))) ≤ scalar1DZeff P η) := by
  let Q := clipP P
  have hQ_bd : ∀ τ, Q.Z_min ≤ Q.Z τ ∧ Q.Z τ ≤ Q.Z_max := clipP_bounds P
  have hQ_anti : AntitoneOn Q.Z (Ici (0 : ℝ)) := clipP_anti P hanti
  have hQ_ae : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), Q.Z τ = P.Z τ := clipP_ae P
  have hZb_pos : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  have havgLog : ∀ η : ℝ, expAvg η (fun τ => Real.log (Q.Z τ)) =
      expAvg η (fun τ => Real.log (P.Z τ)) := fun η =>
    expAvg_congr_ae (hQ_ae.mono fun τ hτ => congrArg Real.log hτ)
  constructor
  · intro η₁ η₂ hη₁ h12
    have hη₂ : 0 < η₂ := lt_of_lt_of_le hη₁ h12
    obtain ⟨E, hE_pos, hdiff⟩ := riccati_eta_diff Q hQ_bd hη₁ hη₂
    have hbar2 := barrier_anti Q hQ_bd hQ_anti hη₂
    have hζ2_pos := (riccati_props Q hQ_bd hη₂ (Q.hZ_min.trans_le Q.hZ_b.1)).1
    have hint_ge : 0 ≤ ∫ τ in (0 : ℝ)..Q.T,
        E τ * ((η₁ - η₂) / Q.Z τ * (riccatiFn Q η₂ Q.Z_b τ ^ 2 - Q.Z τ ^ 2)) := by
      rw [intervalIntegral.integral_of_le Q.hT.le]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) Q.T := ⟨hτ.1.le, hτ.2⟩
      have hZp : 0 < Q.Z τ := Q.hZ_min.trans_le (hQ_bd τ).1
      have hle := hbar2 τ hτI
      have hζp := hζ2_pos τ hτI
      have hsq : riccatiFn Q η₂ Q.Z_b τ ^ 2 - Q.Z τ ^ 2 ≤ 0 := by nlinarith
      have hneg : (η₁ - η₂) / Q.Z τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hZp.le
      exact mul_nonneg (hE_pos τ hτI).le (mul_nonneg_of_nonpos_of_nonpos hneg hsq)
    have hZeff_le : scalar1DZeff Q η₁ ≤ scalar1DZeff Q η₂ := by linarith
    rw [clipP_Zeff, clipP_Zeff] at hZeff_le
    have hY1_pos : 0 < (scalar1DMobility P (η₁ : ℂ)).re := (scalar1DMobility_pos_real P hη₁).2.1
    have hY2_pos : 0 < (scalar1DMobility P (η₂ : ℂ)).re := (scalar1DMobility_pos_real P hη₂).2.1
    have hY_le : (scalar1DMobility P (η₂ : ℂ)).re ≤ (scalar1DMobility P (η₁ : ℂ)).re := by
      unfold scalar1DZeff at hZeff_le
      rwa [one_div, one_div, inv_le_inv₀ hY1_pos hY2_pos] at hZeff_le
    exact mul_le_mul_of_nonneg_left hY_le hZb_pos.le
  · intro η hη
    have hbar := barrier_anti Q hQ_bd hQ_anti hη
    have hdef := log_deficit_eq Q hQ_bd hη
    have hZeff_pos : 0 < scalar1DZeff Q η :=
      one_div_pos.mpr (scalar1DMobility_pos_real Q hη).2.1
    have hζ_pos := (riccati_props Q hQ_bd hη (Q.hZ_min.trans_le Q.hZ_b.1)).1
    have hdef_le : expAvg η (fun τ => Real.log (Q.Z τ)) - Real.log (scalar1DZeff Q η) ≤ 0 := by
      rw [hdef, intervalIntegral.integral_of_le Q.hT.le]
      apply integral_nonpos_of_ae'
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) Q.T := ⟨hτ.1.le, hτ.2⟩
      have hZp : 0 < Q.Z τ := Q.hZ_min.trans_le (hQ_bd τ).1
      have hζp : 0 < riccatiFn Q η Q.Z_b τ := hζ_pos τ hτI
      have hle1 : riccatiFn Q η Q.Z_b τ / Q.Z τ ≤ 1 := (div_le_one hZp).mpr (hbar τ hτI)
      have hlog_np : Real.log (riccatiFn Q η Q.Z_b τ / Q.Z τ) ≤ 0 :=
        Real.log_nonpos (div_pos hζp hZp).le hle1
      have hsh := sinh_le_of_nonpos' hlog_np
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [← clipP_Zeff P η, ← havgLog η, ← Real.exp_log hZeff_pos]
    exact Real.exp_le_exp.mpr (by linarith)

end WaveAmp
