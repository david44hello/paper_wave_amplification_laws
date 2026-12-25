-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
import Mathlib

/-!
# Linear Carathéodory ODEs and Peano–Baker Fundamental Matrices

Establishes well-posedness, integral equation, absolute continuity, a.e. differentiability,
uniqueness, cocycle splitting, determinant invariance, Schwarz reflection, and holomorphic /
continuous parameter dependence for the entrywise Peano–Baker fundamental matrix `peanoBaker`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology

namespace WaveAmp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Private lemmas: scalar integrals -/

private lemma pb_intervalIntegrable {f : ℝ → ℂ} {T C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) T)))
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ‖f u‖ ≤ C)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb' : b ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable f volume a b := by
  have h : IntegrableOn f (Icc (0 : ℝ) T) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top hf C
      (ae_restrict_of_forall_mem measurableSet_Icc hb)
  exact (h.mono_set (Set.uIcc_subset_Icc ha hb')).intervalIntegrable

private lemma pb_volterra_ac {f g : ℝ → ℂ} {T C a : ℝ} {c : ℂ} (hT : 0 ≤ T)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ‖g u‖ ≤ C) (ha : a ∈ Icc (0 : ℝ) T)
    (h : ∀ τ ∈ Icc (0 : ℝ) T, f τ = c + ∫ u in a..τ, g u) :
    AbsolutelyContinuousOnInterval f 0 T := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb a ha)
  have hL : LipschitzOnWith (Real.toNNReal C) f (uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [h x hx, h y hy, dist_add_left, dist_eq_norm,
      intervalIntegral.integral_interval_sub_left (pb_intervalIntegrable hg hb ha hx)
        (pb_intervalIntegrable hg hb ha hy), Real.dist_eq, Real.coe_toNNReal C hC]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
      hb u (Set.uIcc_subset_Icc hy hx (Set.uIoc_subset_uIcc hu))
  exact hL.absolutelyContinuousOnInterval

private lemma pb_volterra_deriv {f g : ℝ → ℂ} {T C a : ℝ} {c : ℂ} (hT : 0 ≤ T)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ‖g u‖ ≤ C) (ha : a ∈ Icc (0 : ℝ) T)
    (h : ∀ τ ∈ Icc (0 : ℝ) T, f τ = c + ∫ u in a..τ, g u) :
    ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (g τ) τ := by
  have hi : IntervalIntegrable g volume 0 T :=
    pb_intervalIntegrable hg hb (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hi.ae_hasDerivAt_integral] with τ hτ hm
  have h1 := hτ (by rw [Set.uIcc_of_le hT]; exact Ioo_subset_Icc_self hm) a
    (by rw [Set.uIcc_of_le hT]; exact ha)
  refine (h1.const_add c).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx
  exact h x (Ioo_subset_Icc_self hx)

private lemma pb_ode_volterra {f g : ℝ → ℂ} {T C a : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ‖g u‖ ≤ C) (ha : a ∈ Icc (0 : ℝ) T)
    (hd : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt f (g τ) τ) :
    ∀ τ ∈ Icc (0 : ℝ) T, f τ = f a + ∫ u in a..τ, g u := by
  have hu : uIcc (0 : ℝ) T = Icc 0 T := Set.uIcc_of_le hT
  have h0 : ∀ τ ∈ Icc (0 : ℝ) T,
      (fun x : ℝ => ∫ u in a..x, g u) τ = 0 + ∫ u in a..τ, g u :=
    fun τ _ => (zero_add _).symm
  have hac := pb_volterra_ac hT hg hb ha h0
  have hder := pb_volterra_deriv hT hg hb ha h0
  have hw : AbsolutelyContinuousOnInterval (fun x => f x - ∫ u in a..x, g u) 0 T :=
    hf.fun_sub hac
  have hw0 : ∀ᵐ x, x ∈ uIcc (0 : ℝ) T →
      HasDerivAt (fun x => f x - ∫ u in a..x, g u) 0 x := by
    rw [hu, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hd, hder] with x h1 h2
    have h3 : HasDerivAt (fun x => f x - ∫ u in a..x, g u) (g x - g x) x := h1.fun_sub h2
    rwa [sub_self] at h3
  obtain ⟨C', hC'⟩ := hw.const_of_ae_hasDerivAt_zero hw0
  intro τ hτ
  have h1 : f τ - ∫ u in a..τ, g u = C' := hC' τ (by rw [hu]; exact hτ)
  have h2 : f a - ∫ u in a..a, g u = C' := hC' a (by rw [hu]; exact ha)
  rw [intervalIntegral.integral_same] at h2
  linear_combination h1 - h2

private lemma pb_step {f : ℝ → ℂ} {a b C : ℝ} (n : ℕ)
    (h : ∀ u ∈ uIoc a b, ‖f u‖ ≤ C * |u - a| ^ n) :
    ‖∫ u in a..b, f u‖ ≤ C * (|b - a| ^ (n + 1) / (n + 1)) := by
  rw [intervalIntegral.norm_intervalIntegral_eq, ← integral_pow_abs_sub_uIoc,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.norm_integral_le_of_norm_le ?_
    (ae_restrict_of_forall_mem measurableSet_uIoc h)
  have hc : Continuous fun u : ℝ => C * |u - a| ^ n := by fun_prop
  exact hc.integrableOn_uIoc

/-! ### Private lemmas: rows `∑ k, A u i k * g u k` -/

omit [DecidableEq ι] in
private lemma pb_row_meas {T : ℝ} {A : ℝ → Matrix ι ι ℂ}
    (hA : ∀ i j : ι, Measurable (fun τ => A τ i j)) {g : ℝ → ι → ℂ}
    (hg : ∀ k, ContinuousOn (fun u => g u k) (Icc (0 : ℝ) T)) (i : ι) :
    AEStronglyMeasurable (fun u => ∑ k, A u i k * g u k)
      (volume.restrict (Icc (0 : ℝ) T)) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  exact (hA i k).aestronglyMeasurable.mul ((hg k).aestronglyMeasurable measurableSet_Icc)

omit [DecidableEq ι] in
private lemma pb_row_bound {A : Matrix ι ι ℂ} {M D : ℝ} (hA : ∀ i j : ι, ‖A i j‖ ≤ M)
    (hM : 0 ≤ M) {g : ι → ℂ} (hg : ∀ k, ‖g k‖ ≤ D) (i : ι) :
    ‖∑ k, A i k * g k‖ ≤ (Fintype.card ι : ℝ) * M * D := by
  calc ‖∑ k, A i k * g k‖ ≤ ∑ _k : ι, M * D := norm_sum_le_of_le _ fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i k) (hg k) (norm_nonneg _) hM
    _ = (Fintype.card ι : ℝ) * M * D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
private lemma pb_exists_bound {T : ℝ} {g : ℝ → ι → ℂ}
    (hg : ∀ k, ContinuousOn (fun u => g u k) (Icc (0 : ℝ) T)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ k, ‖g u k‖ ≤ D := by
  have h : ∀ k, ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ‖g u k‖ ≤ C := fun k =>
    isCompact_Icc.exists_bound_of_continuousOn (hg k)
  choose C hC using h
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u hu k => ?_⟩
  exact (hC k u hu).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))

/-! ### Private lemmas: the terms of the series -/

private lemma pb_zero (A : ℝ → Matrix ι ι ℂ) (τ : ℝ) :
    peanoBakerTerm A 0 τ = 1 := by
  simp only [peanoBakerTerm]

private lemma pb_succ (A : ℝ → Matrix ι ι ℂ) (n : ℕ) (τ : ℝ) (i j : ι) :
    peanoBakerTerm A (n + 1) τ i j =
      ∫ u in (0 : ℝ)..τ, ∑ k, A u i k * peanoBakerTerm A n u k j := by
  simp only [peanoBakerTerm, Matrix.of_apply, Matrix.mul_apply]

private lemma pb_tsum (A : ℝ → Matrix ι ι ℂ) (τ : ℝ) (i j : ι) :
    peanoBaker A τ i j = ∑' n : ℕ, peanoBakerTerm A n τ i j := by
  simp only [peanoBaker, Matrix.of_apply]

private lemma pb_mono {K u T : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (huT : u ≤ T) (n : ℕ) :
    (K * u) ^ n / (n.factorial : ℝ) ≤ (K * T) ^ n / (n.factorial : ℝ) := by
  have h1 : 0 ≤ K * u := mul_nonneg hK hu
  have h2 : K * u ≤ K * T := mul_le_mul_of_nonneg_left huT hK
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 h2 n) (Nat.cast_nonneg _)

private lemma pb_fact (K X : ℝ) (n : ℕ) :
    K ^ (n + 1) / (n.factorial : ℝ) * (X ^ (n + 1) / ((n : ℝ) + 1)) =
      (K * X) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
    div_mul_div_comm, mul_comm (n.factorial : ℝ)]

private lemma pb_term {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M) (j : ι) (n : ℕ) :
    (∀ i, ContinuousOn (fun τ => peanoBakerTerm A n τ i j) (Icc (0 : ℝ) T)) ∧
    ∀ τ ∈ Icc (0 : ℝ) T, ∀ i, ‖peanoBakerTerm A n τ i j‖ ≤
      ((Fintype.card ι : ℝ) * M * τ) ^ n / (n.factorial : ℝ) := by
  have hK0 : 0 ≤ (Fintype.card ι : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
  induction n with
  | zero =>
    refine ⟨fun i => ?_, fun τ _ i => ?_⟩
    · simp only [pb_zero]
      exact continuousOn_const
    · rw [pb_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Matrix.one_apply]
      split_ifs <;> simp
  | succ n ih =>
    obtain ⟨hc, hb⟩ := ih
    have hrow : ∀ i, ∀ u ∈ Icc (0 : ℝ) T,
        ‖∑ k, A u i k * peanoBakerTerm A n u k j‖ ≤ (Fintype.card ι : ℝ) * M *
          (((Fintype.card ι : ℝ) * M * u) ^ n / (n.factorial : ℝ)) :=
      fun i u hu => pb_row_bound (hA_bound u hu) hM (hb u hu) i
    have hrow' : ∀ i, ∀ u ∈ Icc (0 : ℝ) T,
        ‖∑ k, A u i k * peanoBakerTerm A n u k j‖ ≤ (Fintype.card ι : ℝ) * M *
          (((Fintype.card ι : ℝ) * M * T) ^ n / (n.factorial : ℝ)) :=
      fun i u hu => (hrow i u hu).trans
        (mul_le_mul_of_nonneg_left (pb_mono hK0 hu.1 hu.2 n) hK0)
    have hmeas := fun i => pb_row_meas hA_meas (g := fun u k => peanoBakerTerm A n u k j) hc i
    refine ⟨fun i => ?_, fun τ hτ i => ?_⟩
    · have h := (pb_volterra_ac (f := fun τ => peanoBakerTerm A (n + 1) τ i j) (c := 0) hT
        (hmeas i) (hrow' i) (left_mem_Icc.2 hT)
        (fun τ _ => by rw [zero_add]; exact pb_succ A n τ i j)).continuousOn
      rwa [Set.uIcc_of_le hT] at h
    · rw [pb_succ]
      refine (pb_step (C := ((Fintype.card ι : ℝ) * M) ^ (n + 1) / (n.factorial : ℝ)) n
        fun u hu => ?_).trans (le_of_eq ?_)
      · rw [Set.uIoc_of_le hτ.1] at hu
        have hu' : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le, hu.2.trans hτ.2⟩
        refine (hrow i u hu').trans (le_of_eq ?_)
        rw [sub_zero, abs_of_nonneg hu'.1, mul_pow, pow_succ]
        ring
      · rw [sub_zero, abs_of_nonneg hτ.1]
        exact pb_fact _ _ _

/-- At `τ = 0`, the Peano–Baker fundamental matrix equals the identity matrix `1`. -/
theorem peanoBaker_zero (A : ℝ → Matrix ι ι ℂ) :
    peanoBaker A 0 = 1 := by
  ext i j
  rw [pb_tsum, tsum_eq_single 0]
  · rw [pb_zero]
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m => rw [pb_succ, intervalIntegral.integral_same]

/-- Entrywise factorial bound `‖peanoBakerTerm A n τ i j‖ ≤ (K * τ)^n / n!` on `[0, T]`. -/
theorem norm_peanoBakerTerm_le {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    ‖peanoBakerTerm A n τ i j‖ ≤ ((Fintype.card ι : ℝ) * M * τ) ^ n / (n.factorial : ℝ) :=
  (pb_term hT hM hA_meas hA_bound j n).2 τ hτ i

/-! ### Private lemmas: the sum of the series -/

section Series

variable {T M : ℝ} {A : ℝ → Matrix ι ι ℂ}

private lemma pb_le_T (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    ‖peanoBakerTerm A n τ i j‖ ≤
      ((Fintype.card ι : ℝ) * M * T) ^ n / (n.factorial : ℝ) :=
  (norm_peanoBakerTerm_le hT hM hA_meas hA_bound n hτ i j).trans
    (pb_mono (mul_nonneg (Nat.cast_nonneg _) hM) hτ.1 hτ.2 n)

private lemma pb_termrow_meas (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    AEStronglyMeasurable (fun u => ∑ k, A u i k * peanoBakerTerm A n u k j)
      (volume.restrict (uIoc 0 τ)) := by
  have h := pb_row_meas hA_meas (g := fun u k => peanoBakerTerm A n u k j)
    (pb_term hT hM hA_meas hA_bound j n).1 i
  refine h.mono_measure (Measure.restrict_mono ?_ le_rfl)
  exact Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc (left_mem_Icc.2 hT) hτ)

private lemma pb_termrow_bound (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (i j : ι) :
    ‖∑ k, A u i k * peanoBakerTerm A n u k j‖ ≤ (Fintype.card ι : ℝ) * M *
      (((Fintype.card ι : ℝ) * M * T) ^ n / (n.factorial : ℝ)) :=
  pb_row_bound (hA_bound u hu) hM
    (fun k => pb_le_T hT hM hA_meas hA_bound n hu k j) i

private lemma pb_summable (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    Summable (fun n : ℕ => peanoBakerTerm A n τ i j) :=
  Summable.of_norm_bounded
    (Real.summable_pow_div_factorial ((Fintype.card ι : ℝ) * M * T))
    fun n => pb_le_T hT hM hA_meas hA_bound n hτ i j

private lemma pb_continuousOn (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M) (i j : ι) :
    ContinuousOn (fun τ => peanoBaker A τ i j) (Icc (0 : ℝ) T) := by
  simp only [pb_tsum]
  exact continuousOn_tsum (fun n => (pb_term hT hM hA_meas hA_bound j n).1 i)
    (Real.summable_pow_div_factorial ((Fintype.card ι : ℝ) * M * T))
    fun n τ hτ => pb_le_T hT hM hA_meas hA_bound n hτ i j

private lemma pb_volterra (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    peanoBaker A τ i j = (1 : Matrix ι ι ℂ) i j +
      ∫ u in (0 : ℝ)..τ, ∑ k, A u i k * peanoBaker A u k j := by
  have hsub : ∀ u ∈ uIoc 0 τ, u ∈ Icc (0 : ℝ) T := fun u hu =>
    Set.uIcc_subset_Icc (left_mem_Icc.2 hT) hτ (Set.uIoc_subset_uIcc hu)
  have key : HasSum
      (fun n : ℕ => ∫ u in (0 : ℝ)..τ, ∑ k, A u i k * peanoBakerTerm A n u k j)
      (∫ u in (0 : ℝ)..τ, ∑ k, A u i k * peanoBaker A u k j) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => (Fintype.card ι : ℝ) * M *
        (((Fintype.card ι : ℝ) * M * T) ^ n / (n.factorial : ℝ))) ?_ ?_ ?_ ?_ ?_
    · exact fun n => pb_termrow_meas hT hM hA_meas hA_bound n hτ i j
    · exact fun n => Eventually.of_forall fun u hu =>
        pb_termrow_bound hT hM hA_meas hA_bound n (hsub u hu) i j
    · exact Eventually.of_forall fun u _ =>
        (Real.summable_pow_div_factorial ((Fintype.card ι : ℝ) * M * T)).mul_left _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun u hu => hasSum_sum fun k _ => ?_
      have h := (pb_summable hT hM hA_meas hA_bound (hsub u hu) k j).hasSum
      rw [← pb_tsum] at h
      exact h.mul_left _
  rw [pb_tsum, (pb_summable hT hM hA_meas hA_bound hτ i j).tsum_eq_zero_add, pb_zero,
    ← key.tsum_eq]
  exact congrArg (fun z => (1 : Matrix ι ι ℂ) i j + z)
    (tsum_congr fun n => pb_succ A n τ i j)

private lemma pb_row_facts (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M) (i j : ι) :
    AEStronglyMeasurable (fun u => ∑ k, A u i k * peanoBaker A u k j)
      (volume.restrict (Icc (0 : ℝ) T)) ∧
    ∃ C : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ‖∑ k, A u i k * peanoBaker A u k j‖ ≤ C := by
  have hc : ∀ k, ContinuousOn (fun u => (fun (v : ℝ) (k : ι) => peanoBaker A v k j) u k)
      (Icc (0 : ℝ) T) := fun k => pb_continuousOn hT hM hA_meas hA_bound k j
  obtain ⟨D, _, hD⟩ := pb_exists_bound hc
  exact ⟨pb_row_meas hA_meas hc i, (Fintype.card ι : ℝ) * M * D,
    fun u hu => pb_row_bound (hA_bound u hu) hM (hD u hu) i⟩

end Series

/-- The Peano–Baker series converges entrywise, satisfies the Volterra integral equation
`P(τ) = I + ∫_0^τ A(u) P(u) du`, is absolutely continuous on `[0, T]`, and satisfies
`P'(τ) = A(τ) P(τ)` a.e. on `[0, T]`. -/
theorem peanoBaker_solves_ode {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M) :
    (∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, Summable (fun n : ℕ => peanoBakerTerm A n τ i j)) ∧
    (∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι,
      peanoBaker A τ i j = (1 : Matrix ι ι ℂ) i j +
        ∫ u in (0 : ℝ)..τ, (A u * peanoBaker A u) i j) ∧
    (∀ i j : ι, AbsolutelyContinuousOnInterval (fun τ => peanoBaker A τ i j) 0 T) ∧
    (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ i j : ι, HasDerivAt (fun t => peanoBaker A t i j) ((A τ * peanoBaker A τ) i j) τ) := by
  have hv := fun i j => fun τ (hτ : τ ∈ Icc (0 : ℝ) T) =>
    pb_volterra hT hM hA_meas hA_bound hτ i j
  refine ⟨fun τ hτ i j => pb_summable hT hM hA_meas hA_bound hτ i j, ?_, ?_, ?_⟩
  · intro τ hτ i j
    simp only [Matrix.mul_apply]
    exact hv i j τ hτ
  · intro i j
    obtain ⟨hm, C, hC⟩ := pb_row_facts hT hM hA_meas hA_bound i j
    exact pb_volterra_ac hT hm hC (left_mem_Icc.2 hT) (hv i j)
  · simp only [Matrix.mul_apply]
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    obtain ⟨hm, C, hC⟩ := pb_row_facts hT hM hA_meas hA_bound i j
    exact pb_volterra_deriv hT hm hC (left_mem_Icc.2 hT) (hv i j)

/-- Uniqueness of Carathéodory solutions to a bounded measurable linear ODE on `[0, T]`. -/
theorem isLinearCaratheodorySol_unique {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    {y₁ y₂ : ℝ → ι → ℂ}
    (hy₁ : IsLinearCaratheodorySol T A y₁) (hy₂ : IsLinearCaratheodorySol T A y₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (heq : y₁ t₀ = y₂ t₀) :
    ∀ τ ∈ Icc (0 : ℝ) T, y₁ τ = y₂ τ := by
  obtain ⟨hac₁, hd₁⟩ := hy₁
  obtain ⟨hac₂, hd₂⟩ := hy₂
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ι → ℂ, ∀ τ i, w τ i = y₁ τ i - y₂ τ i :=
    ⟨fun τ i => y₁ τ i - y₂ τ i, fun _ _ => rfl⟩
  have hw' : ∀ i, (fun τ => w τ i) = fun τ => y₁ τ i - y₂ τ i := fun i =>
    funext fun τ => hw τ i
  have hwac : ∀ i, AbsolutelyContinuousOnInterval (fun τ => w τ i) 0 T := fun i => by
    rw [hw' i]
    exact (hac₁ i).fun_sub (hac₂ i)
  have hwc : ∀ i, ContinuousOn (fun τ => w τ i) (Icc (0 : ℝ) T) := fun i => by
    have h := (hwac i).continuousOn
    rwa [Set.uIcc_of_le hT] at h
  obtain ⟨G, hG0, hG⟩ := pb_exists_bound hwc
  have hd : ∀ i, ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun τ => w τ i) (∑ k, A τ i k * w τ k) τ := by
    intro i
    rw [hw' i]
    filter_upwards [hd₁, hd₂] with τ h1 h2
    have h := (h1 i).fun_sub (h2 i)
    have he : (A τ).mulVec (y₁ τ) i - (A τ).mulVec (y₂ τ) i = ∑ k, A τ i k * w τ k := by
      simp only [hw, mul_sub, Finset.sum_sub_distrib]
      rfl
    rwa [he] at h
  have hK0 : 0 ≤ (Fintype.card ι : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
  have hV : ∀ i, ∀ τ ∈ Icc (0 : ℝ) T, w τ i = ∫ u in t₀..τ, ∑ k, A u i k * w u k := by
    intro i τ hτ
    have h := pb_ode_volterra hT (hwac i) (pb_row_meas hA_meas hwc i)
      (fun u hu => pb_row_bound (hA_bound u hu) hM (hG u hu) i) ht₀ (hd i) τ hτ
    have h0 : w t₀ i = 0 := by rw [hw, heq, sub_self]
    simpa only [h0, zero_add] using h
  have hN : ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) T, ∀ i,
      ‖w τ i‖ ≤ G * (((Fintype.card ι : ℝ) * M * |τ - t₀|) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro τ hτ i
      simpa using hG τ hτ i
    | succ n ih =>
      intro τ hτ i
      rw [hV i τ hτ]
      refine (pb_step
        (C := G * (((Fintype.card ι : ℝ) * M) ^ (n + 1) / (n.factorial : ℝ))) n
        fun u hu => ?_).trans (le_of_eq ?_)
      · have hu' : u ∈ Icc (0 : ℝ) T :=
          Set.uIcc_subset_Icc ht₀ hτ (Set.uIoc_subset_uIcc hu)
        refine (pb_row_bound (hA_bound u hu') hM (ih u hu') i).trans (le_of_eq ?_)
        rw [mul_pow, pow_succ]
        ring
      · rw [mul_assoc, pb_fact]
  intro τ hτ
  funext i
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop
    ((Fintype.card ι : ℝ) * M * |τ - t₀|)).const_mul G
  rw [mul_zero] at ht
  have h0 : ‖w τ i‖ ≤ 0 := ge_of_tendsto' ht fun n => hN n τ hτ i
  have h1 : w τ i = 0 := norm_le_zero_iff.1 h0
  rw [hw] at h1
  exact sub_eq_zero.1 h1
private lemma pb_ac_sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℂ} {a b : ℝ}
    (h : ∀ k ∈ s, AbsolutelyContinuousOnInterval (f k) a b) :
    AbsolutelyContinuousOnInterval (fun x => ∑ k ∈ s, f k x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ((LipschitzWith.const (0 : ℂ)).lipschitzOnWith).absolutelyContinuousOnInterval
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).fun_add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- Representation of any Carathéodory solution via the Peano–Baker fundamental matrix. -/
theorem isLinearCaratheodorySol_eq_peanoBaker {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    {y : ℝ → ι → ℂ} (hy : IsLinearCaratheodorySol T A y) :
    ∀ τ ∈ Icc (0 : ℝ) T, y τ = (peanoBaker A τ).mulVec (y 0) := by
  obtain ⟨_, _, hPac, hPd⟩ := peanoBaker_solves_ode hT hM hA_meas hA_bound
  have hz : IsLinearCaratheodorySol T A (fun τ => (peanoBaker A τ).mulVec (y 0)) := by
    refine And.intro ?_ ?_
    · intro i
      change AbsolutelyContinuousOnInterval
        (fun τ => ∑ k, peanoBaker A τ i k * y 0 k) 0 T
      refine pb_ac_sum _ fun k _ => ?_
      have h : AbsolutelyContinuousOnInterval
          (fun τ => y 0 k • peanoBaker A τ i k) 0 T := (hPac i k).const_smul (y 0 k)
      simpa only [smul_eq_mul, mul_comm (y 0 k)] using h
    · filter_upwards [hPd] with τ h i
      change HasDerivAt (fun t => ∑ k, peanoBaker A t i k * y 0 k)
        ((A τ).mulVec ((peanoBaker A τ).mulVec (y 0)) i) τ
      rw [Matrix.mulVec_mulVec]
      change HasDerivAt (fun t => ∑ k, peanoBaker A t i k * y 0 k)
        (∑ k, (A τ * peanoBaker A τ) i k * y 0 k) τ
      exact HasDerivAt.fun_sum fun k _ => (h i k).mul_const (y 0 k)
  intro τ hτ
  exact isLinearCaratheodorySol_unique hT hM hA_meas hA_bound hy hz (left_mem_Icc.2 hT)
    (by simp only [peanoBaker_zero, Matrix.one_mulVec]) τ hτ

/-- Cocycle (splitting) property of the Peano–Baker fundamental matrix at `τ₀ ∈ [0, T]`. -/
theorem peanoBaker_split {T M τ₀ : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) T)
    {A : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M) :
    peanoBaker A T = peanoBaker (fun u => A (τ₀ + u)) (T - τ₀) * peanoBaker A τ₀ := by
  have hT0 : 0 ≤ T - τ₀ := sub_nonneg.2 hτ₀.2
  have hmem : ∀ u ∈ Icc (0 : ℝ) (T - τ₀), τ₀ + u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨add_nonneg hτ₀.1 hu.1, by linarith [hu.2]⟩
  have hshm : Measurable (fun u : ℝ => τ₀ + u) := by fun_prop
  have hshc : Continuous (fun u : ℝ => τ₀ + u) := by fun_prop
  have hA' : ∀ i j : ι, Measurable (fun u => A (τ₀ + u) i j) := fun i j =>
    (hA_meas i j).comp hshm
  have hAb' : ∀ u ∈ Icc (0 : ℝ) (T - τ₀), ∀ i j : ι, ‖A (τ₀ + u) i j‖ ≤ M :=
    fun u hu => hA_bound _ (hmem u hu)
  ext i j
  have hcont : ∀ k, ContinuousOn
      (fun u => (fun (v : ℝ) (k : ι) => peanoBaker A (τ₀ + v) k j) u k)
      (Icc (0 : ℝ) (T - τ₀)) := fun k =>
    (pb_continuousOn hT hM hA_meas hA_bound k j).comp hshc.continuousOn hmem
  obtain ⟨D, _, hD⟩ := pb_exists_bound hcont
  have hm := fun i => pb_row_meas (A := fun u => A (τ₀ + u)) hA' hcont i
  have hb : ∀ i, ∀ u ∈ Icc (0 : ℝ) (T - τ₀),
      ‖∑ k, A (τ₀ + u) i k * peanoBaker A (τ₀ + u) k j‖ ≤ (Fintype.card ι : ℝ) * M * D :=
    fun i u hu => pb_row_bound (hAb' u hu) hM (hD u hu) i
  have hv : ∀ i, ∀ u ∈ Icc (0 : ℝ) (T - τ₀), peanoBaker A (τ₀ + u) i j =
      peanoBaker A τ₀ i j +
        ∫ v in (0 : ℝ)..u, ∑ k, A (τ₀ + v) i k * peanoBaker A (τ₀ + v) k j := by
    intro i u hu
    obtain ⟨hm', C, hC⟩ := pb_row_facts hT hM hA_meas hA_bound i j
    have e : (∫ v in (0 : ℝ)..u, ∑ k, A (τ₀ + v) i k * peanoBaker A (τ₀ + v) k j) =
        ∫ v in τ₀..(τ₀ + u), ∑ k, A v i k * peanoBaker A v k j := by
      have h := intervalIntegral.integral_comp_add_left (a := 0) (b := u)
        (fun v => ∑ k, A v i k * peanoBaker A v k j) τ₀
      rw [add_zero] at h
      exact h
    rw [e, pb_volterra hT hM hA_meas hA_bound (hmem u hu) i j,
      pb_volterra hT hM hA_meas hA_bound hτ₀ i j, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (pb_intervalIntegrable hm' hC (left_mem_Icc.2 hT) hτ₀)
        (pb_intervalIntegrable hm' hC hτ₀ (hmem u hu))]
  have hsol : IsLinearCaratheodorySol (T - τ₀) (fun u => A (τ₀ + u))
      (fun u i => peanoBaker A (τ₀ + u) i j) := by
    refine And.intro (fun i => ?_) ?_
    · exact pb_volterra_ac hT0 (hm i) (hb i) (left_mem_Icc.2 hT0) (hv i)
    · rw [ae_all_iff]
      intro i
      have h := pb_volterra_deriv hT0 (hm i) (hb i) (left_mem_Icc.2 hT0) (hv i)
      exact h
  have h := isLinearCaratheodorySol_eq_peanoBaker (A := fun u => A (τ₀ + u)) hT0 hM hA' hAb'
    hsol (T - τ₀) (right_mem_Icc.2 hT0)
  have h2 := congrFun h i
  simp only [add_sub_cancel, add_zero] at h2
  exact h2

/-- Liouville determinant invariance for traceless `2 × 2` linear Carathéodory ODEs. -/
theorem peanoBaker_det_eq_one_two {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA_meas : ∀ i j : Fin 2, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2, ‖A τ i j‖ ≤ M)
    (htrace : ∀ τ ∈ Icc (0 : ℝ) T, A τ 0 0 + A τ 1 1 = 0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) :
    (peanoBaker A τ).det = 1 := by
  obtain ⟨_, _, hPac, hPd⟩ := peanoBaker_solves_ode hT hM hA_meas hA_bound
  have hu : uIcc (0 : ℝ) T = Icc 0 T := Set.uIcc_of_le hT
  have hac : AbsolutelyContinuousOnInterval (fun x => peanoBaker A x 0 0 * peanoBaker A x 1 1 -
      peanoBaker A x 0 1 * peanoBaker A x 1 0) 0 T :=
    ((hPac 0 0).fun_smul (hPac 1 1)).fun_sub ((hPac 0 1).fun_smul (hPac 1 0))
  have hd : ∀ᵐ x, x ∈ uIcc (0 : ℝ) T → HasDerivAt (fun x => peanoBaker A x 0 0 *
      peanoBaker A x 1 1 - peanoBaker A x 0 1 * peanoBaker A x 1 0) 0 x := by
    rw [hu, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hPd, ae_restrict_mem measurableSet_Icc] with x h hx
    have h3 := ((h 0 0).fun_mul (h 1 1)).fun_sub ((h 0 1).fun_mul (h 1 0))
    have e : ((A x * peanoBaker A x) 0 0 * peanoBaker A x 1 1 +
          peanoBaker A x 0 0 * (A x * peanoBaker A x) 1 1) -
        ((A x * peanoBaker A x) 0 1 * peanoBaker A x 1 0 +
          peanoBaker A x 0 1 * (A x * peanoBaker A x) 1 0) = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (peanoBaker A x 0 0 * peanoBaker A x 1 1 -
        peanoBaker A x 0 1 * peanoBaker A x 1 0) * htrace x hx
    rw [e] at h3
    exact h3
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hd
  have h1 : peanoBaker A τ 0 0 * peanoBaker A τ 1 1 -
      peanoBaker A τ 0 1 * peanoBaker A τ 1 0 = C := hC τ (by rw [hu]; exact hτ)
  have h0 : peanoBaker A 0 0 0 * peanoBaker A 0 1 1 -
      peanoBaker A 0 0 1 * peanoBaker A 0 1 0 = C :=
    hC 0 (by rw [hu]; exact left_mem_Icc.2 hT)
  rw [← Matrix.det_fin_two, peanoBaker_zero, Matrix.det_one] at h0
  rw [Matrix.det_fin_two, h1, ← h0]

private lemma pb_holo_integral {F : ℂ → ℝ → ℂ} {z₀ : ℂ} {r C a b : ℝ}
    (hm : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (F z) (volume.restrict (uIoc a b)))
    (hb : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ uIoc a b, ‖F z t‖ ≤ C)
    (hd : ∀ t ∈ uIoc a b, DifferentiableOn ℂ (fun z => F z t) (Metric.ball z₀ r)) :
    DifferentiableOn ℂ (fun z => ∫ t in a..b, F z t) (Metric.ball z₀ r) := by
  intro z hz
  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ Metric.ball z (2 * ε) ⊆ Metric.ball z₀ r := by
    have h := Metric.mem_ball.1 hz
    exact ⟨(r - dist z z₀) / 2, by linarith, Metric.ball_subset_ball' (by linarith)⟩
  have hsub : Metric.ball z ε ⊆ Metric.ball z₀ r :=
    (Metric.ball_subset_ball (by linarith)).trans hεb
  have hderiv : ∀ t ∈ uIoc a b, ∀ w ∈ Metric.ball z₀ r,
      HasDerivAt (fun z => F z t) (deriv (fun z => F z t) w) w := fun t ht w hw =>
    ((hd t ht).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hbd : ∀ t ∈ uIoc a b, ∀ w ∈ Metric.ball z ε,
      ‖deriv (fun z => F z t) w‖ ≤ C / ε := by
    intro t ht w hw
    have hcl : Metric.closedBall w ε ⊆ Metric.ball z₀ r := fun v hv => hεb (by
      rw [Metric.mem_ball] at hw ⊢
      rw [Metric.mem_closedBall] at hv
      linarith [dist_triangle v w z])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε
      ((hd t ht).diffContOnCl_ball hcl)
      fun v hv => hb v (hcl (Metric.sphere_subset_closedBall hv)) t ht
  have hF' : AEStronglyMeasurable (fun t => deriv (fun z => F z t) z)
      (volume.restrict (uIoc a b)) := by
    obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, ∀ n : ℕ, δ n = ε / 2 * (1 / ((n : ℝ) + 1)) :=
      ⟨_, fun _ => rfl⟩
    have hδ0 : ∀ n, 0 < δ n := fun n => by rw [hδ]; positivity
    have hδε : ∀ n, δ n < ε := fun n => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h2 : ε / 2 * (1 / ((n : ℝ) + 1)) ≤ ε / 2 * 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      rw [hδ]
      linarith
    have hxb : ∀ n, z + (δ n : ℂ) ∈ Metric.ball z₀ r := fun n => hsub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hδ0 n)]
      exact hδε n)
    have hxne : ∀ n, z + (δ n : ℂ) ≠ z := fun n h => (hδ0 n).ne' (by
      have h' : (δ n : ℂ) = 0 := by linear_combination h
      exact_mod_cast h')
    have hδt : Tendsto δ atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 2)
      rw [mul_zero] at h
      exact h.congr fun n => (hδ n).symm
    have hxt : Tendsto (fun n => z + (δ n : ℂ)) atTop (𝓝 z) := by
      have h : Tendsto (fun n => (δ n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hδt
      have h2 := h.const_add z
      rwa [Complex.ofReal_zero, add_zero] at h2
    have hxt' : Tendsto (fun n => z + (δ n : ℂ)) atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_iff.2 ⟨hxt, Eventually.of_forall hxne⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => slope (fun z => F z t) z (z + (δ n : ℂ))) ?_ ?_
    · intro n
      simp only [slope, vsub_eq_sub]
      have h0 := ((hm _ (hxb n)).sub (hm z hz)).const_smul ((z + (δ n : ℂ) - z)⁻¹)
      exact h0
    · exact ae_restrict_of_forall_mem measurableSet_uIoc fun t ht =>
        (hderiv t ht z hz).tendsto_slope.comp hxt'
  have hFi : IntervalIntegrable (F z) volume a b := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.of_bound measure_Ioc_lt_top (hm z hz) C
      (ae_restrict_of_forall_mem measurableSet_uIoc (hb z hz))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := fun w t => deriv (fun z => F z t) w)
    (bound := fun _ => C / ε) (Metric.ball_mem_nhds z hε)
    (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hm) hFi hF'
    (Eventually.of_forall hbd) intervalIntegrable_const
    (Eventually.of_forall fun t ht w hw => hderiv t ht w (hsub hw))
  exact key.2.differentiableAt.differentiableWithinAt

/-- Holomorphic parameter dependence of `s ↦ peanoBaker (A s) τ i j` on an open set `U ⊆ ℂ`. -/
theorem peanoBaker_differentiableOn_param {T : ℝ} (hT : 0 ≤ T)
    {U : Set ℂ} (hU : IsOpen U) {A : ℂ → ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ s ∈ U, ∀ i j : ι, Measurable (fun τ => A s τ i j))
    (hA_holo : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, DifferentiableOn ℂ (fun s => A s τ i j) U)
    (hA_locBdd : ∀ s₀ ∈ U, ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      Metric.ball s₀ r ⊆ U ∧ ∀ s ∈ Metric.ball s₀ r, ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A s τ i j‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    DifferentiableOn ℂ (fun s => peanoBaker (A s) τ i j) U := by
  intro s₀ hs₀
  obtain ⟨r, hr, M, hM, hball, hb⟩ := hA_locBdd s₀ hs₀
  have hterm : ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι,
      DifferentiableOn ℂ (fun s => peanoBakerTerm (A s) n τ i j) (Metric.ball s₀ r) := by
    intro n
    induction n with
    | zero =>
      intro τ _ i j
      simp only [pb_zero]
      exact differentiableOn_const _
    | succ n ih =>
      intro τ hτ i j
      simp only [pb_succ]
      have hsub : ∀ u ∈ uIoc 0 τ, u ∈ Icc (0 : ℝ) T := fun u hu =>
        Set.uIcc_subset_Icc (left_mem_Icc.2 hT) hτ (Set.uIoc_subset_uIcc hu)
      exact pb_holo_integral
        (F := fun s u => ∑ k, A s u i k * peanoBakerTerm (A s) n u k j)
        (fun s hs => pb_termrow_meas hT hM (hA_meas s (hball hs)) (hb s hs) n hτ i j)
        (fun s hs u hu => pb_termrow_bound hT hM (hA_meas s (hball hs)) (hb s hs) n
          (hsub u hu) i j)
        (fun u hu => DifferentiableOn.fun_sum fun k _ =>
          ((hA_holo u (hsub u hu) i k).mono hball).fun_mul (ih u (hsub u hu) k j))
  have h : DifferentiableOn ℂ (fun s => ∑' n : ℕ, peanoBakerTerm (A s) n τ i j)
      (Metric.ball s₀ r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (Real.summable_pow_div_factorial ((Fintype.card ι : ℝ) * M * T))
      (fun n => hterm n τ hτ i j) Metric.isOpen_ball
      (fun n s hs => pb_le_T hT hM (hA_meas s (hball hs)) (hb s hs) n hτ i j)
  simp only [pb_tsum]
  exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hr)).differentiableWithinAt

/-- Continuous parameter dependence of `s ↦ peanoBaker (A s) τ i j` on a set `S ⊆ ℂ`. -/
theorem peanoBaker_continuousOn_param {T : ℝ} (hT : 0 ≤ T)
    {S : Set ℂ} {A : ℂ → ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ s ∈ S, ∀ i j : ι, Measurable (fun τ => A s τ i j))
    (hA_cont : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ContinuousOn (fun s => A s τ i j) S)
    (hA_locBdd : ∀ s₀ ∈ S, ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ s ∈ S ∩ Metric.ball s₀ r, ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A s τ i j‖ ≤ M)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    ContinuousOn (fun s => peanoBaker (A s) τ i j) S := by
  intro s₀ hs₀
  obtain ⟨r, hr, M, hM, hb⟩ := hA_locBdd s₀ hs₀
  have hterm : ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι,
      ContinuousOn (fun s => peanoBakerTerm (A s) n τ i j) (S ∩ Metric.ball s₀ r) := by
    intro n
    induction n with
    | zero =>
      intro τ _ i j
      simp only [pb_zero]
      exact continuousOn_const
    | succ n ih =>
      intro τ hτ i j
      simp only [pb_succ]
      have hsub : ∀ u ∈ uIoc 0 τ, u ∈ Icc (0 : ℝ) T := fun u hu =>
        Set.uIcc_subset_Icc (left_mem_Icc.2 hT) hτ (Set.uIoc_subset_uIcc hu)
      intro s hs
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ => (Fintype.card ι : ℝ) * M *
          (((Fintype.card ι : ℝ) * M * T) ^ n / (n.factorial : ℝ))) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with s' hs'
        exact pb_termrow_meas hT hM (hA_meas s' hs'.1) (hb s' hs') n hτ i j
      · filter_upwards [self_mem_nhdsWithin] with s' hs'
        exact Eventually.of_forall fun u hu =>
          pb_termrow_bound hT hM (hA_meas s' hs'.1) (hb s' hs') n (hsub u hu) i j
      · refine Eventually.of_forall fun u hu => ?_
        have hc : ContinuousOn (fun x => ∑ k, A x u i k * peanoBakerTerm (A x) n u k j)
            (S ∩ Metric.ball s₀ r) := by
          refine continuousOn_finsetSum _ fun k _ => ?_
          exact ((hA_cont u (hsub u hu) i k).mono inter_subset_left).mul
            (ih u (hsub u hu) k j)
        exact hc s hs
  have h : ContinuousOn (fun s => ∑' n : ℕ, peanoBakerTerm (A s) n τ i j)
      (S ∩ Metric.ball s₀ r) :=
    continuousOn_tsum (fun n => hterm n τ hτ i j)
      (Real.summable_pow_div_factorial ((Fintype.card ι : ℝ) * M * T))
      (fun n s hs => pb_le_T hT hM (hA_meas s hs.1) (hb s hs) n hτ i j)
  simp only [pb_tsum]
  exact (h s₀ ⟨hs₀, Metric.mem_ball_self hr⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin S (Metric.ball_mem_nhds s₀ hr))

/-- Schwarz reflection for Peano–Baker fundamental matrices with conjugate-symmetric coefficients. -/
theorem peanoBaker_conj {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {A B : ℝ → Matrix ι ι ℂ}
    (hA_meas : ∀ i j : ι, Measurable (fun τ => A τ i j))
    (hA_bound : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, ‖A τ i j‖ ≤ M)
    (hAB : ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι, B τ i j = starRingEnd ℂ (A τ i j))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (i j : ι) :
    peanoBaker B τ i j = starRingEnd ℂ (peanoBaker A τ i j) := by
  have h : ∀ n : ℕ, ∀ τ ∈ Icc (0 : ℝ) T, ∀ i j : ι,
      peanoBakerTerm B n τ i j = starRingEnd ℂ (peanoBakerTerm A n τ i j) := by
    intro n
    induction n with
    | zero =>
      intro τ _ i j
      rw [pb_zero, pb_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ n ih =>
      intro τ hτ i j
      rw [pb_succ, pb_succ, ← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' : u ∈ Icc (0 : ℝ) T := Set.uIcc_subset_Icc (left_mem_Icc.2 hT) hτ hu
      simp only [map_sum, map_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hAB u hu' i k, ih u hu' k j]
  rw [pb_tsum, pb_tsum, Complex.conj_tsum]
  exact tsum_congr fun n => h n τ hτ i j

end WaveAmp
