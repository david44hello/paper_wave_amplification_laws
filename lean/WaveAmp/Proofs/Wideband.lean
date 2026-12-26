-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.Tauberian
public import WaveAmp.Proofs.Scalar1DCore
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Theorem 2(a) and 2(c): Wide-Band Universality and Exact Averaged Green's 1838 Law

Proves parts (a) and (c) of Theorem 2 (`thm:wideband`):
- (a) Unconditional wide-band Cesàro limit `lim_{Ω→∞} (1/Ω) ∫_0^Ω |A(ω)|² dω = Z_b / Z₀`
  whenever `expAvg η (|Z - Z₀|) → 0` as `η → ∞` (in particular whenever `0` is a right Lebesgue
  point of `Z` with value `Z₀ > 0`).
- (c) Exact averaged Green's 1838 shoaling law for linearized 1D shallow-water waves in a channel
  of arbitrary uniformly positive, bounded measurable depth `h(x)` and width `b(x)` admitting
  positive right coastal Lebesgue limits `(h_c, b_c)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

/-! ### Helper lemmas for exponential travel-time averages -/

private lemma integral_two_eta_exp_Ioi {η a : ℝ} (hη : 0 < η) :
    ∫ τ in Ioi a, (2 * η * Real.exp (-2 * η * τ)) = Real.exp (-2 * η * a) := by
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun τ => -Real.exp (-2 * η * τ)) (2 * η * Real.exp (-2 * η * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ => -2 * η * τ) (-2 * η) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * η)
    convert h1.exp.neg using 1
    ring
  have htend : Tendsto (fun τ : ℝ => -Real.exp (-2 * η * τ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun τ : ℝ => -2 * η * τ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hnonneg : ∀ x ∈ Ioi a, 0 ≤ 2 * η * Real.exp (-2 * η * x) := fun x _ => by positivity
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend

private lemma integrableOn_two_eta_exp_Ioi {η a : ℝ} (hη : 0 < η) :
    IntegrableOn (fun τ : ℝ => 2 * η * Real.exp (-2 * η * τ)) (Ioi a) volume := by
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun τ => -Real.exp (-2 * η * τ)) (2 * η * Real.exp (-2 * η * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ => -2 * η * τ) (-2 * η) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * η)
    convert h1.exp.neg using 1
    ring
  have htend : Tendsto (fun τ : ℝ => -Real.exp (-2 * η * τ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun τ : ℝ => -2 * η * τ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) htend

private lemma expAvg_const {η c : ℝ} (hη : 0 < η) :
    expAvg η (fun _ => c) = c := by
  unfold expAvg
  rw [integral_mul_const, integral_two_eta_exp_Ioi hη]
  simp

private lemma expAvg_integrableOn_of_ae_bound {η M : ℝ} (hη : 0 < η) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_bound : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), |g τ| ≤ M) :
    IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * g τ) (Ioi (0 : ℝ)) volume := by
  have hM_int : IntegrableOn (fun τ => (2 * η * Real.exp (-2 * η * τ)) * M) (Ioi (0 : ℝ)) volume :=
    (integrableOn_two_eta_exp_Ioi hη).mul_const M
  refine hM_int.mono' ?_ ?_
  · exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).mul hg_meas).aestronglyMeasurable
  · have h_ioi : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), |g τ| ≤ M :=
      ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hg_bound
    filter_upwards [h_ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * η * Real.exp (-2 * η * τ))]
    exact mul_le_mul_of_nonneg_left hτ (by positivity)

/-- Right Lebesgue limit at `0⁺` implies exponential-average `L¹` convergence `expAvg η (|Z - Z₀|) → 0`. -/
theorem expAvg_abs_sub_tendsto_zero_of_rightLebesgue (P : ImpedanceProfile1D) {Z₀ : ℝ}
    (hLeb : HasRightLebesgueLimit P.Z 0 Z₀) :
    Tendsto (fun η : ℝ => expAvg η (fun τ => |P.Z τ - Z₀|)) atTop (𝓝 0) := by
  set M : ℝ := P.Z_max + |Z₀| + 1
  have hM_pos : 0 < M := by
    have h1 : 0 < P.Z_max := lt_of_lt_of_le P.hZ_min (le_trans P.hZ_b.1 P.hZ_b.2)
    have h2 : 0 ≤ |Z₀| := abs_nonneg Z₀
    linarith
  have hg_meas : Measurable (fun τ => |P.Z τ - Z₀|) :=
    continuous_abs.measurable.comp (P.hZ_meas.sub measurable_const)
  have hg_bound : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), |P.Z τ - Z₀| ≤ M := by
    filter_upwards [P.hZ_bounds] with τ ⟨hlo, hhi⟩
    have hlo' : 0 ≤ P.Z τ := le_of_lt (lt_of_lt_of_le P.hZ_min hlo)
    have h1 : |P.Z τ - Z₀| ≤ |P.Z τ| + |Z₀| := abs_sub (P.Z τ) Z₀
    rw [abs_of_nonneg hlo'] at h1
    linarith
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  have hN_exists : ∃ N : ℕ, 0 < N ∧ M * Real.exp (-(N : ℝ)) < ε' / 2 := by
    have ht : Tendsto (fun n : ℕ => M * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa using h1.const_mul M
    rcases (Metric.tendsto_atTop.mp ht (ε' / 2) (half_pos hε')) with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_⟩
    have hdist := hN₀ (max N₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    exact hdist
  rcases hN_exists with ⟨N, hN_pos, hN_tail⟩
  set S_N : ℝ := ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * Real.exp (-(k : ℝ))
  have hSN_nonneg : 0 ≤ S_N := Finset.sum_nonneg fun k _ => by positivity
  set ε : ℝ := (ε' / 2) / (S_N + 1)
  have hε_pos : 0 < ε := by positivity
  have hLeb_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 / h) * ∫ τ in (0 : ℝ)..h, |P.Z τ - Z₀| < ε := by
    have h1 := (Metric.tendsto_nhds.mp hLeb) ε hε_pos
    filter_upwards [h1, self_mem_nhdsWithin] with h hh _
    rw [Real.dist_eq, sub_zero, zero_add] at hh
    exact lt_of_le_of_lt (le_abs_self _) hh
  rcases Metric.mem_nhdsWithin_iff.mp hLeb_ev with ⟨δ, hδ_pos, hδ⟩
  refine ⟨(N : ℝ) / δ + 1, fun η hη_ge => ?_⟩
  have hη_pos : 0 < η := by
    have : 0 ≤ (N : ℝ) / δ := by positivity
    linarith
  have hN_div_lt : (N : ℝ) / (2 * η) < δ := by
    have h2η : (N : ℝ) / δ < 2 * η := by
      have : 0 ≤ (N : ℝ) / δ := by positivity
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)]
    have := (div_lt_iff₀ hδ_pos).mp h2η
    linarith
  have hexp_nonneg : 0 ≤ expAvg η (fun τ => |P.Z τ - Z₀|) := by
    unfold expAvg
    exact setIntegral_nonneg measurableSet_Ioi fun τ _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hexp_nonneg]
  set a : ℝ := (N : ℝ) / (2 * η)
  have ha_pos : 0 < a := by positivity
  set F : ℝ → ℝ := fun τ => (2 * η * Real.exp (-2 * η * τ)) * |P.Z τ - Z₀|
  have hF_int : IntegrableOn F (Ioi (0 : ℝ)) volume :=
    expAvg_integrableOn_of_ae_bound hη_pos hg_meas
      (hg_bound.mono fun τ hτ => by rwa [abs_of_nonneg (abs_nonneg _)])
  have hsplit_top :
      ∫ τ in Ioi (0 : ℝ), F τ = (∫ τ in Ioc (0 : ℝ) a, F τ) + ∫ τ in Ioi a, F τ := by
    have hunion : Ioc (0 : ℝ) a ∪ Ioi a = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi (le_of_lt ha_pos)
    rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF_int.mono_set (hunion ▸ subset_union_left))
      (hF_int.mono_set (hunion ▸ subset_union_right))]
  have htail_le : ∫ τ in Ioi a, F τ ≤ M * Real.exp (-(N : ℝ)) := by
    have hle_ae : ∀ᵐ τ ∂volume.restrict (Ioi a),
        F τ ≤ (2 * η * Real.exp (-2 * η * τ)) * M := by
      have h_sub : Ioi a ⊆ Ici (0 : ℝ) := fun τ hτ => le_of_lt (lt_trans ha_pos hτ)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset h_sub hg_bound] with τ hτ
      exact mul_le_mul_of_nonneg_left hτ (by positivity)
    calc ∫ τ in Ioi a, F τ
        ≤ ∫ τ in Ioi a, (2 * η * Real.exp (-2 * η * τ)) * M :=
          integral_mono_ae (hF_int.mono_set (Ioi_subset_Ioi (le_of_lt ha_pos)))
            ((integrableOn_two_eta_exp_Ioi hη_pos).mul_const M) hle_ae
      _ = M * Real.exp (-2 * η * a) := by
          rw [integral_mul_const, integral_two_eta_exp_Ioi hη_pos, mul_comm]
      _ = M * Real.exp (-(N : ℝ)) := by
          congr 2; simp only [a]; field_simp
  have hF_intervalInt : ∀ k : ℕ,
      IntervalIntegrable F volume ((k : ℝ) / (2 * η)) (((k : ℝ) + 1) / (2 * η)) := by
    intro k
    have hsub : Ioc ((k : ℝ) / (2 * η)) (((k : ℝ) + 1) / (2 * η)) ⊆ Ioi (0 : ℝ) := fun τ hτ =>
      lt_of_le_of_lt (by positivity) hτ.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith)]
    exact hF_int.mono_set hsub
  have hhead_eq_sum :
      ∫ τ in Ioc (0 : ℝ) a, F τ =
        ∑ k ∈ Finset.range N, ∫ τ in ((k : ℝ) / (2 * η))..(((k : ℝ) + 1) / (2 * η)), F τ := by
    rw [← intervalIntegral.integral_of_le (le_of_lt ha_pos)]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (a := fun k : ℕ => (k : ℝ) / (2 * η)) (n := N)
      (fun k _ => by
        simpa [Nat.cast_add, Nat.cast_one] using hF_intervalInt k)
    simp only [Nat.cast_zero, zero_div] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hslice_le : ∀ k ∈ Finset.range N,
      ∫ τ in ((k : ℝ) / (2 * η))..(((k : ℝ) + 1) / (2 * η)), F τ ≤
        ε * (((k : ℝ) + 1) * Real.exp (-(k : ℝ))) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    set t₀ : ℝ := (k : ℝ) / (2 * η)
    set t₁ : ℝ := ((k : ℝ) + 1) / (2 * η)
    have ht₀_nonneg : 0 ≤ t₀ := by positivity
    have ht₀_le_t₁ : t₀ ≤ t₁ := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have ht₁_pos : 0 < t₁ := by positivity
    have ht₁_lt_δ : t₁ < δ := by
      have hk1_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk_lt
      calc t₁ = ((k : ℝ) + 1) / (2 * η) := rfl
        _ ≤ (N : ℝ) / (2 * η) := div_le_div_of_nonneg_right hk1_le (by positivity)
        _ < δ := hN_div_lt
    have hg_int_t₁ : IntervalIntegrable (fun τ => |P.Z τ - Z₀|) volume 0 t₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht₁_pos)]
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
        hg_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hg_bound] with τ hτ
      rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have hg_int_slice : IntervalIntegrable (fun τ => |P.Z τ - Z₀|) volume t₀ t₁ :=
      hg_int_t₁.mono_set (by
        rw [uIcc_of_le ht₀_le_t₁, uIcc_of_le (le_of_lt ht₁_pos)]
        exact Icc_subset_Icc_left ht₀_nonneg)
    have hstep1 :
        ∫ τ in t₀..t₁, F τ ≤
          ∫ τ in t₀..t₁, (2 * η * Real.exp (-(k : ℝ))) * |P.Z τ - Z₀| := by
      refine intervalIntegral.integral_mono_on ht₀_le_t₁ (hF_intervalInt k)
        (hg_int_slice.const_mul _) fun τ hτ => ?_
      have hτ_ge : t₀ ≤ τ := hτ.1
      have hexp_le : Real.exp (-2 * η * τ) ≤ Real.exp (-(k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h1 : (k : ℝ) ≤ 2 * η * τ := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hτ_ge
          linarith
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (abs_nonneg _)
    have hstep2 :
        ∫ τ in t₀..t₁, |P.Z τ - Z₀| ≤ ∫ τ in (0 : ℝ)..t₁, |P.Z τ - Z₀| := by
      have h0_t₀ : IntervalIntegrable (fun τ => |P.Z τ - Z₀|) volume 0 t₀ :=
        hg_int_t₁.mono_set (by
          rw [uIcc_of_le ht₀_nonneg, uIcc_of_le (le_of_lt ht₁_pos)]
          exact Icc_subset_Icc_right ht₀_le_t₁)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0_t₀ hg_int_slice
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t₀, |P.Z τ - Z₀| :=
        intervalIntegral.integral_nonneg ht₀_nonneg fun τ _ => abs_nonneg _
      linarith
    have hstep3 : ∫ τ in (0 : ℝ)..t₁, |P.Z τ - Z₀| ≤ ε * t₁ := by
      have hmem : t₁ ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) := by
        refine ⟨?_, ht₁_pos⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact ht₁_lt_δ
      have hlt' : (1 / t₁) * ∫ τ in (0 : ℝ)..t₁, |P.Z τ - Z₀| ≤ ε := le_of_lt (hδ hmem)
      have := mul_le_mul_of_nonneg_left hlt' (le_of_lt ht₁_pos)
      have hcancel : t₁ * ((1 / t₁) * ∫ τ in (0 : ℝ)..t₁, |P.Z τ - Z₀|) =
          ∫ τ in (0 : ℝ)..t₁, |P.Z τ - Z₀| := by field_simp
      linarith
    calc ∫ τ in t₀..t₁, F τ
        ≤ ∫ τ in t₀..t₁, (2 * η * Real.exp (-(k : ℝ))) * |P.Z τ - Z₀| := hstep1
      _ = (2 * η * Real.exp (-(k : ℝ))) * ∫ τ in t₀..t₁, |P.Z τ - Z₀| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * η * Real.exp (-(k : ℝ))) * ∫ τ in (0 : ℝ)..t₁, |P.Z τ - Z₀| :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ ≤ (2 * η * Real.exp (-(k : ℝ))) * (ε * t₁) :=
          mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = ε * (((k : ℝ) + 1) * Real.exp (-(k : ℝ))) := by
          simp only [t₁]; field_simp
  have hhead_le : ∫ τ in Ioc (0 : ℝ) a, F τ < ε' / 2 := by
    rw [hhead_eq_sum]
    have hsum_le : ∑ k ∈ Finset.range N, ∫ τ in ((k : ℝ) / (2 * η))..(((k : ℝ) + 1) / (2 * η)), F τ ≤
        ε * S_N := by
      calc ∑ k ∈ Finset.range N, ∫ τ in ((k : ℝ) / (2 * η))..(((k : ℝ) + 1) / (2 * η)), F τ
          ≤ ∑ k ∈ Finset.range N, ε * (((k : ℝ) + 1) * Real.exp (-(k : ℝ))) :=
            Finset.sum_le_sum hslice_le
        _ = ε * S_N := by rw [← Finset.mul_sum]
    have hlt : ε * S_N < ε' / 2 := by
      simp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < S_N + 1)]
      nlinarith
    linarith
  change ∫ τ in Ioi (0 : ℝ), F τ < ε'
  linarith [hsplit_top, htail_le, hN_tail, hhead_le]

/-- **Theorem 2(a) (Unconditional wide-band surface law):**
If `Z₀ > 0` satisfies `expAvg η (|Z - Z₀|) → 0` as `η → ∞` (which holds in particular when `0`
is a right Lebesgue point of `Z` with value `Z₀`), then
`lim_{Ω→∞} (1/Ω) ∫_0^Ω |A(ω)|² dω = Z_b / Z₀`. -/
theorem theorem_wideband_part_a (P : ImpedanceProfile1D) {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (hexp : Tendsto (fun η : ℝ => expAvg η (fun τ => |P.Z τ - Z₀|)) atTop (𝓝 0)) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
      atTop (𝓝 (P.Z_b / Z₀)) := by
  have hZb_pos : 0 < P.Z_b := lt_of_lt_of_le P.hZ_min P.hZ_b.1
  have habs_meas : Measurable (fun τ => |P.Z τ - Z₀|) :=
    continuous_abs.measurable.comp (P.hZ_meas.sub measurable_const)
  -- Step 1: expAvg η P.Z → Z₀
  have hZ_lim : Tendsto (fun η : ℝ => expAvg η P.Z) atTop (𝓝 Z₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hexp ε hε with ⟨N, hN⟩
    refine ⟨max N 1, fun η hη => ?_⟩
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hη)
    have hdist := hN η (le_trans (le_max_left _ _) hη)
    rw [Real.dist_eq, sub_zero] at hdist
    have hZ_int := expAvg_integrableOn_of_ae_bound hη_pos P.hZ_meas
      (P.hZ_bounds.mono fun τ ⟨hlo, hhi⟩ => by
        rwa [abs_of_nonneg (le_of_lt (lt_of_lt_of_le P.hZ_min hlo))])
    have hc_int := expAvg_integrableOn_of_ae_bound hη_pos measurable_const
      (Eventually.of_forall fun _ => le_rfl (a := |Z₀|))
    have hsub_eq : expAvg η P.Z - Z₀ = expAvg η (fun τ => P.Z τ - Z₀) := by
      have hc_eq : Z₀ = expAvg η (fun _ => Z₀) := (expAvg_const hη_pos).symm
      conv_lhs => rw [hc_eq]
      unfold expAvg
      rw [← integral_sub hZ_int hc_int]
      congr 1; ext τ; ring
    rw [Real.dist_eq, hsub_eq]
    calc |expAvg η (fun τ => P.Z τ - Z₀)|
        ≤ ∫ τ in Ioi (0 : ℝ), |(2 * η * Real.exp (-2 * η * τ)) * (P.Z τ - Z₀)| :=
          abs_integral_le_integral_abs
      _ = expAvg η (fun τ => |P.Z τ - Z₀|) := by
          unfold expAvg
          congr 1; ext τ
          rw [abs_mul, abs_of_pos (mul_pos (mul_pos two_pos hη_pos) (Real.exp_pos _))]
      _ ≤ |expAvg η (fun τ => |P.Z τ - Z₀|)| := le_abs_self _
      _ < ε := hdist
  -- Step 2: expAvg η (fun τ => (P.Z τ)⁻¹) → Z₀⁻¹
  have hZinv_lim : Tendsto (fun η : ℝ => expAvg η (fun τ => (P.Z τ)⁻¹)) atTop (𝓝 Z₀⁻¹) := by
    set C : ℝ := (P.Z_min * Z₀)⁻¹
    have hC_pos : 0 < C := inv_pos.mpr (mul_pos P.hZ_min hZ₀)
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hexp (ε / C) (by positivity) with ⟨N, hN⟩
    refine ⟨max N 1, fun η hη => ?_⟩
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hη)
    have hdist := hN η (le_trans (le_max_left _ _) hη)
    rw [Real.dist_eq, sub_zero] at hdist
    have hinv_bound : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), |(P.Z τ)⁻¹| ≤ P.Z_min⁻¹ := by
      filter_upwards [P.hZ_bounds] with τ ⟨hlo, _⟩
      have hpos : 0 < P.Z τ := lt_of_lt_of_le P.hZ_min hlo
      rw [abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ P.hZ_min hlo
    have hinv_int := expAvg_integrableOn_of_ae_bound hη_pos
      (show Measurable (fun τ => (P.Z τ)⁻¹) from P.hZ_meas.inv) hinv_bound
    have hc_int := expAvg_integrableOn_of_ae_bound hη_pos measurable_const
      (Eventually.of_forall fun _ => le_rfl (a := |Z₀⁻¹|))
    have habs_int := expAvg_integrableOn_of_ae_bound (M := P.Z_max + |Z₀|) hη_pos habs_meas
      (P.hZ_bounds.mono fun τ ⟨hlo, hhi⟩ => by
        have hlo' : 0 ≤ P.Z τ := le_of_lt (lt_of_lt_of_le P.hZ_min hlo)
        rw [abs_of_nonneg (abs_nonneg _)]
        have := abs_sub (P.Z τ) Z₀
        rw [abs_of_nonneg hlo'] at this
        linarith)
    have hsub_eq : expAvg η (fun τ => (P.Z τ)⁻¹) - Z₀⁻¹ =
        expAvg η (fun τ => (P.Z τ)⁻¹ - Z₀⁻¹) := by
      have hc_eq : Z₀⁻¹ = expAvg η (fun _ => Z₀⁻¹) := (expAvg_const hη_pos).symm
      conv_lhs => rw [hc_eq]
      unfold expAvg
      rw [← integral_sub hinv_int hc_int]
      congr 1; ext τ; ring
    have hae_le : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)),
        |(2 * η * Real.exp (-2 * η * τ)) * ((P.Z τ)⁻¹ - Z₀⁻¹)| ≤
          C * ((2 * η * Real.exp (-2 * η * τ)) * |P.Z τ - Z₀|) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self P.hZ_bounds]
        with τ ⟨hlo, _⟩
      have hpos : 0 < P.Z τ := lt_of_lt_of_le P.hZ_min hlo
      have hinv_diff : |(P.Z τ)⁻¹ - Z₀⁻¹| = |P.Z τ - Z₀| / (P.Z τ * Z₀) := by
        have h1 : (P.Z τ)⁻¹ - Z₀⁻¹ = -(P.Z τ - Z₀) / (P.Z τ * Z₀) := by field_simp; ring
        rw [h1, abs_div, abs_neg, abs_of_pos (mul_pos hpos hZ₀)]
      rw [abs_mul, abs_of_pos (mul_pos (mul_pos two_pos hη_pos) (Real.exp_pos _)), hinv_diff]
      have hdenom : P.Z_min * Z₀ ≤ P.Z τ * Z₀ := mul_le_mul_of_nonneg_right hlo (le_of_lt hZ₀)
      have hle : |P.Z τ - Z₀| / (P.Z τ * Z₀) ≤ C * |P.Z τ - Z₀| := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos P.hZ_min hZ₀) hdenom) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * η * Real.exp (-2 * η * τ))
      linarith
    have hdiff_abs_int : IntegrableOn
        (fun τ => |(2 * η * Real.exp (-2 * η * τ)) * ((P.Z τ)⁻¹ - Z₀⁻¹)|) (Ioi (0 : ℝ)) volume :=
      (hinv_int.sub hc_int).norm.congr (ae_of_all _ fun τ => by simp [mul_sub])
    rw [Real.dist_eq, hsub_eq]
    calc |expAvg η (fun τ => (P.Z τ)⁻¹ - Z₀⁻¹)|
        ≤ ∫ τ in Ioi (0 : ℝ), |(2 * η * Real.exp (-2 * η * τ)) * ((P.Z τ)⁻¹ - Z₀⁻¹)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ τ in Ioi (0 : ℝ), C * ((2 * η * Real.exp (-2 * η * τ)) * |P.Z τ - Z₀|) :=
          integral_mono_ae hdiff_abs_int (habs_int.const_mul C) hae_le
      _ = C * expAvg η (fun τ => |P.Z τ - Z₀|) := integral_const_mul C _
      _ ≤ C * |expAvg η (fun τ => |P.Z τ - Z₀|)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hC_pos)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  -- Step 3: Squeeze lorentzAvg η (|A|²) = Z_b Re Y(η) → Z_b / Z₀
  have hlo_lim : Tendsto (fun η : ℝ => P.Z_b / expAvg η P.Z) atTop (𝓝 (P.Z_b / Z₀)) :=
    tendsto_const_nhds.div hZ_lim (ne_of_gt hZ₀)
  have hhi_lim : Tendsto (fun η : ℝ => P.Z_b * expAvg η (fun τ => (P.Z τ)⁻¹)) atTop
      (𝓝 (P.Z_b / Z₀)) := by
    rw [div_eq_mul_inv]
    exact hZinv_lim.const_mul P.Z_b
  have hpart_a := theorem_scalar1d_part_a P
  have hlorentz_lim : Tendsto (fun η : ℝ => lorentzAvg η (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
      atTop (𝓝 (P.Z_b / Z₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
      rw [(hpart_a.2.2.2 η hη).2.1]
      exact (theorem_scalar1d_part_b P hη).2.2.1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
      rw [(hpart_a.2.2.2 η hη).2.1]
      exact (theorem_scalar1d_part_b P hη).2.2.2.1
  -- Step 4: Apply Herglotz–Tauberian theorem
  have hmeas : Measurable (fun ω : ℝ => ‖scalar1DAmpFreq P ω‖ ^ 2) := by
    rcases hpart_a.1 with ⟨U, _, hU_sub, _, hA_diff⟩
    have hcont : Continuous (fun ω : ℝ => scalar1DAmpFreq P ω) :=
      hA_diff.continuousOn.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
        (fun ω => hU_sub (by simp))
    exact ((continuous_norm.comp hcont).pow 2).measurable
  exact herglotz_tauberian_cesaro_oneSided hmeas (fun ω => sq_nonneg _)
    (fun η hη => (hpart_a.2.2.2 η hη).1) hlorentz_lim

/-- **Theorem 2(a) (Right Lebesgue point specialization).** -/
theorem theorem_wideband_part_a_lebesgue (P : ImpedanceProfile1D) {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    (hLeb : HasRightLebesgueLimit P.Z 0 Z₀) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
      atTop (𝓝 (P.Z_b / Z₀)) :=
  theorem_wideband_part_a P hZ₀ (expAvg_abs_sub_tendsto_zero_of_rightLebesgue P hLeb)

/-! ### Shallow-water travel-time reparametrization helpers for Theorem 2(c) -/

private lemma shallowWater_integrand_bounds (W : ShallowWaterProfile) :
    0 < W.h_max ∧ 0 < W.b_max ∧
    (∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)),
      (W.g * W.h_max) ^ (-(1 / 2 : ℝ)) ≤ (W.g * W.h x) ^ (-(1 / 2 : ℝ)) ∧
      (W.g * W.h x) ^ (-(1 / 2 : ℝ)) ≤ (W.g * W.h_min) ^ (-(1 / 2 : ℝ))) := by
  have hh_max_pos : 0 < W.h_max := lt_of_lt_of_le W.hh_min (le_trans W.hh₀.1 W.hh₀.2)
  have hb_max_pos : 0 < W.b_max := lt_of_lt_of_le W.hb_min (le_trans W.hb₀.1 W.hb₀.2)
  refine ⟨hh_max_pos, hb_max_pos, ?_⟩
  filter_upwards [W.hh_bounds] with x ⟨hlo, hhi⟩
  have hgx_pos : 0 < W.g * W.h x := mul_pos W.hg (lt_of_lt_of_le W.hh_min hlo)
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hgx_pos
      (mul_le_mul_of_nonneg_left hhi (le_of_lt W.hg)) (by norm_num)
  · exact Real.rpow_le_rpow_of_nonpos (mul_pos W.hg W.hh_min)
      (mul_le_mul_of_nonneg_left hlo (le_of_lt W.hg)) (by norm_num)

private lemma shallowWater_travelTime_sub_eq (W : ShallowWaterProfile) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    W.travelTime x₂ - W.travelTime x₁ =
      ∫ x' in Ioc x₁ x₂, (W.g * W.h x') ^ (-(1 / 2 : ℝ)) := by
  rcases shallowWater_integrand_bounds W with ⟨hh_max_pos, _, hbd⟩
  set c_lo : ℝ := (W.g * W.h_max) ^ (-(1 / 2 : ℝ))
  set c_hi : ℝ := (W.g * W.h_min) ^ (-(1 / 2 : ℝ))
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos (mul_pos W.hg hh_max_pos) _
  have hmeas : Measurable (fun x' => (W.g * W.h x') ^ (-(1 / 2 : ℝ))) :=
    (measurable_const.mul W.hh_meas).pow_const _
  have hint_on : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun x' => (W.g * W.h x') ^ (-(1 / 2 : ℝ))) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (integrableOn_const (C := c_hi) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    have hsub : Ioc a b ⊆ Ici (0 : ℝ) := fun x' hx' => le_trans ha (le_of_lt hx'.1)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hbd] with x' ⟨hlo', hhi'⟩
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_lo_pos hlo')]
    exact hhi'
  unfold ShallowWaterProfile.travelTime
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint_on 0 x₁ le_rfl hx₁) (hint_on x₁ x₂ hx₁ hle)
  rw [← intervalIntegral.integral_of_le hle]
  linarith

private lemma shallowWater_travelTime_biLip (W : ShallowWaterProfile) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) :
    (W.g * W.h_max) ^ (-(1 / 2 : ℝ)) * (x₂ - x₁) ≤ W.travelTime x₂ - W.travelTime x₁ ∧
    W.travelTime x₂ - W.travelTime x₁ ≤ (W.g * W.h_min) ^ (-(1 / 2 : ℝ)) * (x₂ - x₁) := by
  rcases shallowWater_integrand_bounds W with ⟨hh_max_pos, _, hbd⟩
  set c_lo : ℝ := (W.g * W.h_max) ^ (-(1 / 2 : ℝ))
  set c_hi : ℝ := (W.g * W.h_min) ^ (-(1 / 2 : ℝ))
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos (mul_pos W.hg hh_max_pos) _
  have hmeas : Measurable (fun x' => (W.g * W.h x') ^ (-(1 / 2 : ℝ))) :=
    (measurable_const.mul W.hh_meas).pow_const _
  rw [shallowWater_travelTime_sub_eq W hx₁ hle]
  have hsub : Ioc x₁ x₂ ⊆ Ici (0 : ℝ) := fun x' hx' => le_trans hx₁ (le_of_lt hx'.1)
  have hsub_ae : ∀ᵐ x' ∂volume.restrict (Ioc x₁ x₂),
      c_lo ≤ (W.g * W.h x') ^ (-(1 / 2 : ℝ)) ∧ (W.g * W.h x') ^ (-(1 / 2 : ℝ)) ≤ c_hi :=
    ae_restrict_of_ae_restrict_of_subset hsub hbd
  have hint_ioc : IntegrableOn (fun x' => (W.g * W.h x') ^ (-(1 / 2 : ℝ))) (Ioc x₁ x₂) volume := by
    refine (integrableOn_const (C := c_hi) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [hsub_ae] with x' ⟨hlo', hhi'⟩
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_lo_pos hlo')]
    exact hhi'
  have hconst_lo : ∫ _ in Ioc x₁ x₂, c_lo = c_lo * (x₂ - x₁) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul, mul_comm]
  have hconst_hi : ∫ _ in Ioc x₁ x₂, c_hi = c_hi * (x₂ - x₁) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul, mul_comm]
  constructor
  · rw [← hconst_lo]
    exact integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_ioc
      (hsub_ae.mono fun _ h => h.1)
  · rw [← hconst_hi]
    exact integral_mono_ae hint_ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hsub_ae.mono fun _ h => h.2)

/-- **Theorem 2(c) (Exact averaged Green's 1838 shoaling law):**
For any uniformly positive, bounded measurable shallow-water channel `(h, b)` on `[0, L]`
matching uniform open ocean `(h₀, b₀)` on `x ≥ L` and admitting right Lebesgue coastal limits
`h(0⁺) = h_c > 0`, `b(0⁺) = b_c > 0`, the bi-Lipschitz travel-time reparametrization
`τ(x) = ∫_0^x (g h(x'))^{-1/2} dx'` produces a valid `ImpedanceProfile1D` with
`Z(τ(x)) = b(x) √(g h(x))` and `Z_b = b₀ √(g h₀)`, obeying Theorem 1 for every `η > 0` and
`lim_{Ω→∞} (1/Ω) ∫_0^Ω |A(ω)|² dω = (b₀ / b_c) √(h₀ / h_c)`
(equivalently `A_RMS = (b₀ / b_c)^{1/2} (h₀ / h_c)^{1/4}`). -/
theorem theorem_wideband_part_c_green (W : ShallowWaterProfile)
    {h_c b_c : ℝ} (hh_c : 0 < h_c) (hb_c : 0 < b_c)
    (hLeb_h : HasRightLebesgueLimit W.h 0 h_c)
    (hLeb_b : HasRightLebesgueLimit W.b 0 b_c) :
    ∃ P : ImpedanceProfile1D,
      P.T = W.travelTime W.L ∧
      P.Z_b = W.b₀ * Real.sqrt (W.g * W.h₀) ∧
      (∀ x : ℝ, 0 ≤ x → P.Z (W.travelTime x) = W.impAtX x) ∧
      Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2))
        atTop (𝓝 ((W.b₀ / b_c) * Real.sqrt (W.h₀ / h_c))) ∧
      Tendsto (fun Ω : ℝ => Real.sqrt (cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2)))
        atTop (𝓝 ((W.b₀ / b_c) ^ (1 / 2 : ℝ) * (W.h₀ / h_c) ^ (1 / 4 : ℝ))) := by
  rcases shallowWater_integrand_bounds W with ⟨hh_max_pos, hb_max_pos, hbd⟩
  set c_lo : ℝ := (W.g * W.h_max) ^ (-(1 / 2 : ℝ))
  set c_hi : ℝ := (W.g * W.h_min) ^ (-(1 / 2 : ℝ))
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos (mul_pos W.hg hh_max_pos) _
  have hc_hi_pos : 0 < c_hi := Real.rpow_pos_of_pos (mul_pos W.hg W.hh_min) _
  have hτ0 : W.travelTime 0 = 0 := by unfold ShallowWaterProfile.travelTime; simp
  have hτ_strictMono : StrictMonoOn W.travelTime (Ici (0 : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hbl := (shallowWater_travelTime_biLip W hx₁ (le_of_lt hlt)).1
    have : 0 < c_lo * (x₂ - x₁) := mul_pos hc_lo_pos (sub_pos.mpr hlt)
    linarith
  have hτ_cont : ContinuousOn W.travelTime (Ici (0 : ℝ)) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / c_hi, by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · have ⟨h1, h2⟩ := shallowWater_travelTime_biLip W hx hle
      rw [abs_of_nonneg (by nlinarith : 0 ≤ W.travelTime y - W.travelTime x)]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
      calc W.travelTime y - W.travelTime x ≤ c_hi * (y - x) := h2
        _ < c_hi * (ε / c_hi) := mul_lt_mul_of_pos_left hxy hc_hi_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hc_hi_pos)
    · have ⟨h1, h2⟩ := shallowWater_travelTime_biLip W hy hle
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith : 0 ≤ W.travelTime x - W.travelTime y)]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
      calc W.travelTime x - W.travelTime y ≤ c_hi * (x - y) := h2
        _ < c_hi * (ε / c_hi) := mul_lt_mul_of_pos_left hxy hc_hi_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hc_hi_pos)
  have hτ_surj : ∀ τ : ℝ, 0 ≤ τ → ∃ x : ℝ, 0 ≤ x ∧ W.travelTime x = τ := by
    intro τ hτ
    have hupper : τ ≤ W.travelTime (τ / c_lo) := by
      have hbl := (shallowWater_travelTime_biLip W le_rfl (div_nonneg hτ (le_of_lt hc_lo_pos))).1
      rw [hτ0, sub_zero, sub_zero, mul_div_cancel₀ _ (ne_of_gt hc_lo_pos)] at hbl
      exact hbl
    have hmem : τ ∈ Icc (W.travelTime 0) (W.travelTime (τ / c_lo)) := ⟨hτ0.symm ▸ hτ, hupper⟩
    have hivt := intermediate_value_Icc (div_nonneg hτ (le_of_lt hc_lo_pos))
      (hτ_cont.mono Icc_subset_Ici_self) hmem
    rcases hivt with ⟨x, hx, hxeq⟩
    exact ⟨x, hx.1, hxeq⟩
  -- Define monotone inverse xOfTau : ℝ → ℝ
  let xOfTau : ℝ → ℝ := fun τ =>
    if 0 ≤ τ then sInf {x : ℝ | 0 ≤ x ∧ τ ≤ W.travelTime x} else 0
  have hxOfTau_spec : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ xOfTau τ ∧ W.travelTime (xOfTau τ) = τ := by
    intro τ hτ
    rcases hτ_surj τ hτ with ⟨x₀, hx₀, hτx₀⟩
    have hset_eq : {x : ℝ | 0 ≤ x ∧ τ ≤ W.travelTime x} = Ici x₀ := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici]
      constructor
      · rintro ⟨hx, hle⟩
        by_contra hlt
        push Not at hlt
        have := hτ_strictMono hx hx₀ hlt
        linarith
      · intro hle
        exact ⟨le_trans hx₀ hle, hτx₀ ▸ hτ_strictMono.monotoneOn hx₀ (le_trans hx₀ hle) hle⟩
    have hval : xOfTau τ = x₀ := by
      simp only [xOfTau, ite_eq_left hτ, hset_eq, csInf_Ici]
    rw [hval]
    exact ⟨hx₀, hτx₀⟩
  have hxOfTau_leftInv : ∀ x : ℝ, 0 ≤ x → xOfTau (W.travelTime x) = x := by
    intro x hx
    have hτ_nonneg : 0 ≤ W.travelTime x := by
      have := (shallowWater_travelTime_biLip W le_rfl hx).1
      rw [hτ0, sub_zero, sub_zero] at this
      linarith [mul_nonneg (le_of_lt hc_lo_pos) hx]
    rcases hxOfTau_spec (W.travelTime x) hτ_nonneg with ⟨hx', hEq⟩
    exact hτ_strictMono.injOn hx' hx hEq
  have hxOfTau_mono : Monotone xOfTau := by
    intro τ₁ τ₂ hle
    by_cases h1 : 0 ≤ τ₁
    · have h2 : 0 ≤ τ₂ := le_trans h1 hle
      rcases hxOfTau_spec τ₁ h1 with ⟨hx₁, hEq₁⟩
      rcases hxOfTau_spec τ₂ h2 with ⟨hx₂, hEq₂⟩
      by_contra hlt
      push Not at hlt
      have := hτ_strictMono hx₂ hx₁ hlt
      linarith
    · by_cases h2 : 0 ≤ τ₂
      · simp only [xOfTau, ite_eq_right h1]
        exact (hxOfTau_spec τ₂ h2).1
      · simp only [xOfTau, ite_eq_right h1, ite_eq_right h2, le_rfl]
  have hxOfTau_meas : Measurable xOfTau := hxOfTau_mono.measurable
  -- Identify pushforward measure μ := map xOfTau (volume.restrict (Ici 0)) with density measure ν
  let μ : Measure ℝ := Measure.map xOfTau (volume.restrict (Ici (0 : ℝ)))
  let ρ : ℝ → ENNReal := fun x => ENNReal.ofReal ((W.g * W.h x) ^ (-(1 / 2 : ℝ)))
  let ν : Measure ℝ := (volume.restrict (Ici (0 : ℝ))).withDensity ρ
  have hρ_meas : Measurable ρ :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul W.hh_meas).pow_const _)
  have hμ_Ioc : ∀ a b : ℝ, a < b → μ (Ioc a b) = ν (Ioc a b) := by
    intro a b hab
    rw [Measure.map_apply hxOfTau_meas measurableSet_Ioc,
      Measure.restrict_apply (hxOfTau_meas measurableSet_Ioc),
      withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    by_cases hb : b ≤ 0
    · have h1 : volume (xOfTau ⁻¹' Ioc a b ∩ Ici (0 : ℝ)) = 0 :=
        measure_mono_null (fun τ ⟨⟨_, hhi⟩, hτ⟩ => by
          have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ
          have hxz : xOfTau τ = 0 := le_antisymm (le_trans hhi hb) hx0
          rw [mem_singleton_iff, ← hEq, hxz, hτ0]) Real.volume_singleton
      have h2 : volume (Ioc a b ∩ Ici (0 : ℝ)) = 0 :=
        measure_mono_null (fun x ⟨⟨_, hhi⟩, hx⟩ =>
          mem_singleton_iff.mpr (le_antisymm (le_trans hhi hb) hx)) Real.volume_singleton
      rw [h1, setLIntegral_measure_zero (Ioc a b ∩ Ici (0 : ℝ)) ρ h2]
    · push Not at hb
      set a' : ℝ := max 0 a
      have ha'_nonneg : 0 ≤ a' := le_max_left 0 a
      have ha'_le_b : a' ≤ b := max_le (le_of_lt hb) (le_of_lt hab)
      have hset_rhs : Ioc a b ∩ Ici (0 : ℝ) =
          if a < 0 then Icc (0 : ℝ) b else Ioc a b := by
        split_ifs with ha
        · ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          constructor
          · rintro ⟨⟨_, hxb⟩, hx0⟩; exact ⟨hx0, hxb⟩
          · rintro ⟨hx0, hxb⟩; exact ⟨⟨lt_of_lt_of_le ha hx0, hxb⟩, hx0⟩
        · push Not at ha
          ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, and_iff_left_iff_imp]
          intro ⟨hax, _⟩; exact le_of_lt (lt_of_le_of_lt ha hax)
      have hvol_lhs : volume (xOfTau ⁻¹' Ioc a b ∩ Ici (0 : ℝ)) =
          ENNReal.ofReal (W.travelTime b - W.travelTime a') := by
        by_cases ha : a < 0
        · have ha'_eq : a' = 0 := max_eq_left (le_of_lt ha)
          have hpre : xOfTau ⁻¹' Ioc a b ∩ Ici (0 : ℝ) = Icc (0 : ℝ) (W.travelTime b) := by
            ext τ; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ici, mem_Icc]
            constructor
            · rintro ⟨⟨_, hxb⟩, hτ0⟩
              refine ⟨hτ0, ?_⟩
              have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ0
              rw [← hEq]
              exact hτ_strictMono.monotoneOn hx0 (le_of_lt hb) hxb
            · rintro ⟨hτ0, hτb⟩
              have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ0
              refine ⟨⟨lt_of_lt_of_le ha hx0, ?_⟩, hτ0⟩
              by_contra hgt; push Not at hgt
              have := hτ_strictMono (le_of_lt hb) hx0 hgt
              linarith
          rw [hpre, Real.volume_Icc, ha'_eq, hτ0, sub_zero]
        · push Not at ha
          have ha'_eq : a' = a := max_eq_right ha
          have hpre : xOfTau ⁻¹' Ioc a b ∩ Ici (0 : ℝ) =
              Ioc (W.travelTime a) (W.travelTime b) := by
            ext τ; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ici]
            constructor
            · rintro ⟨⟨hax, hxb⟩, hτ0⟩
              have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ0
              rw [← hEq]
              exact ⟨hτ_strictMono ha hx0 hax, hτ_strictMono.monotoneOn hx0 (le_of_lt hb) hxb⟩
            · rintro ⟨hτa, hτb⟩
              have hτa_nonneg : 0 ≤ W.travelTime a := by
                have := (shallowWater_travelTime_biLip W le_rfl ha).1
                rw [hτ0, sub_zero, sub_zero] at this
                linarith [mul_nonneg (le_of_lt hc_lo_pos) ha]
              have hτ0 : 0 ≤ τ := le_of_lt (lt_of_le_of_lt hτa_nonneg hτa)
              have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ0
              refine ⟨⟨?_, ?_⟩, hτ0⟩
              · by_contra hle'; push Not at hle'
                have := hτ_strictMono.monotoneOn hx0 ha hle'
                linarith
              · by_contra hgt; push Not at hgt
                have := hτ_strictMono (le_of_lt hb) hx0 hgt
                linarith
          rw [hpre, Real.volume_Ioc, ha'_eq]
      have hlint_rhs : ∫⁻ x in Ioc a b ∩ Ici (0 : ℝ), ρ x =
          ENNReal.ofReal (W.travelTime b - W.travelTime a') := by
        have hIcc_eq_Ioc : ∫⁻ x in Ioc a b ∩ Ici (0 : ℝ), ρ x = ∫⁻ x in Ioc a' b, ρ x := by
          rw [hset_rhs]
          split_ifs with ha
          · have ha'_eq : a' = 0 := max_eq_left (le_of_lt ha)
            rw [ha'_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
          · push Not at ha
            simp only [a', max_eq_right ha]
        rw [hIcc_eq_Ioc, shallowWater_travelTime_sub_eq W ha'_nonneg ha'_le_b]
        have hsub : Ioc a' b ⊆ Ici (0 : ℝ) := fun x' hx' => le_trans ha'_nonneg (le_of_lt hx'.1)
        have hnonneg_ae : ∀ᵐ x' ∂volume.restrict (Ioc a' b),
            0 ≤ (W.g * W.h x') ^ (-(1 / 2 : ℝ)) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hbd] with x' ⟨hlo', _⟩
          exact le_of_lt (lt_of_lt_of_le hc_lo_pos hlo')
        have hint_ioc : IntegrableOn (fun x' => (W.g * W.h x') ^ (-(1 / 2 : ℝ)))
            (Ioc a' b) volume := by
          refine (integrableOn_const (C := c_hi) (hs := measure_Ioc_lt_top.ne)).mono'
            ((measurable_const.mul W.hh_meas).pow_const _).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hbd] with x' ⟨hlo', hhi'⟩
          rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_lo_pos hlo')]
          exact hhi'
        exact (ofReal_integral_eq_lintegral_ofReal hint_ioc hnonneg_ae).symm
      rw [hvol_lhs, hlint_rhs]
  have hμ_locFin : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    calc μ (Ioo (x - 1) (x + 1)) ≤ μ (Ioc (x - 1) (x + 1)) := measure_mono Ioo_subset_Ioc_self
      _ = ν (Ioc (x - 1) (x + 1)) := hμ_Ioc (x - 1) (x + 1) (by linarith)
      _ ≤ (ENNReal.ofReal c_hi • volume.restrict (Ici (0 : ℝ))) (Ioc (x - 1) (x + 1)) := by
          rw [withDensity_apply _ measurableSet_Ioc, smul_apply, smul_eq_mul,
            Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
          have hle_ae : ∀ᵐ t ∂volume.restrict (Ioc (x - 1) (x + 1) ∩ Ici (0 : ℝ)),
              ρ t ≤ ENNReal.ofReal c_hi := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hbd]
              with t ⟨_, hhi'⟩
            exact ENNReal.ofReal_le_ofReal hhi'
          calc ∫⁻ t in Ioc (x - 1) (x + 1) ∩ Ici (0 : ℝ), ρ t
              ≤ ∫⁻ _ in Ioc (x - 1) (x + 1) ∩ Ici (0 : ℝ), ENNReal.ofReal c_hi :=
                lintegral_mono_ae hle_ae
            _ = ENNReal.ofReal c_hi * volume (Ioc (x - 1) (x + 1) ∩ Ici (0 : ℝ)) := by
                rw [setLIntegral_const]
      _ < ⊤ := by
          rw [smul_apply, smul_eq_mul]
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top
  have hμ_eq_ν : μ = ν := Measure.ext_of_Ioc μ ν hμ_Ioc
  have hμ_le : μ ≤ ENNReal.ofReal c_hi • volume.restrict (Ici (0 : ℝ)) := by
    rw [hμ_eq_ν]
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul]
    calc ∫⁻ x in s, ρ x ∂(volume.restrict (Ici (0 : ℝ)))
        ≤ ∫⁻ _ in s, ENNReal.ofReal c_hi ∂(volume.restrict (Ici (0 : ℝ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hbd] with x ⟨_, hhi'⟩
          exact ENNReal.ofReal_le_ofReal hhi'
      _ = ENNReal.ofReal c_hi * (volume.restrict (Ici (0 : ℝ))) s :=
          setLIntegral_const s (ENNReal.ofReal c_hi)
  -- Construct ImpedanceProfile1D from W
  have hT_pos : 0 < W.travelTime W.L := by
    have hbl := (shallowWater_travelTime_biLip W le_rfl (le_of_lt W.hL)).1
    rw [hτ0, sub_zero, sub_zero] at hbl
    have : 0 < c_lo * W.L := mul_pos hc_lo_pos W.hL
    linarith
  have hZmin_pos : 0 < W.b_min * Real.sqrt (W.g * W.h_min) :=
    mul_pos W.hb_min (Real.sqrt_pos.mpr (mul_pos W.hg W.hh_min))
  have hZ_meas : Measurable (fun τ => W.impAtX (xOfTau τ)) :=
    (W.hb_meas.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul W.hh_meas))).comp hxOfTau_meas
  have hZ_bounds : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)),
      W.b_min * Real.sqrt (W.g * W.h_min) ≤ W.impAtX (xOfTau τ) ∧
      W.impAtX (xOfTau τ) ≤ W.b_max * Real.sqrt (W.g * W.h_max) := by
    let Bad : Set ℝ :=
      {x : ℝ | ¬ (W.h_min ≤ W.h x ∧ W.h x ≤ W.h_max ∧ W.b_min ≤ W.b x ∧ W.b x ≤ W.b_max)}
    have hBad_meas : MeasurableSet Bad := by
      have h1 : MeasurableSet {x : ℝ | W.h_min ≤ W.h x} :=
        measurableSet_le measurable_const W.hh_meas
      have h2 : MeasurableSet {x : ℝ | W.h x ≤ W.h_max} :=
        measurableSet_le W.hh_meas measurable_const
      have h3 : MeasurableSet {x : ℝ | W.b_min ≤ W.b x} :=
        measurableSet_le measurable_const W.hb_meas
      have h4 : MeasurableSet {x : ℝ | W.b x ≤ W.b_max} :=
        measurableSet_le W.hb_meas measurable_const
      exact (h1.inter (h2.inter (h3.inter h4))).compl
    have hBad_zero : (volume.restrict (Ici (0 : ℝ))) Bad = 0 := by
      have hae : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)),
          W.h_min ≤ W.h x ∧ W.h x ≤ W.h_max ∧ W.b_min ≤ W.b x ∧ W.b x ≤ W.b_max := by
        filter_upwards [W.hh_bounds, W.hb_bounds] with x ⟨hh1, hh2⟩ ⟨hb1, hb2⟩
        exact ⟨hh1, hh2, hb1, hb2⟩
      exact ae_iff.mp hae
    have hpre_zero : (volume.restrict (Ici (0 : ℝ))) (xOfTau ⁻¹' Bad) = 0 := by
      have h1 : μ Bad ≤ ENNReal.ofReal c_hi * (volume.restrict (Ici (0 : ℝ))) Bad := hμ_le Bad
      rw [hBad_zero, mul_zero, nonpos_iff_eq_zero] at h1
      rwa [Measure.map_apply hxOfTau_meas hBad_meas] at h1
    have hgood : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), xOfTau τ ∉ Bad := by
      rw [ae_iff]
      convert hpre_zero using 2
      ext τ; simp [Bad]
    filter_upwards [hgood] with τ hτ
    have ⟨hh1, hh2, hb1, hb2⟩ := not_not.mp hτ
    unfold ShallowWaterProfile.impAtX
    constructor
    · exact mul_le_mul hb1 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh1 (le_of_lt W.hg)))
        (Real.sqrt_nonneg _) (le_of_lt (lt_of_lt_of_le W.hb_min hb1))
    · exact mul_le_mul hb2 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh2 (le_of_lt W.hg)))
        (Real.sqrt_nonneg _) (le_of_lt hb_max_pos)
  have hZ_base : ∀ τ : ℝ, W.travelTime W.L ≤ τ →
      W.impAtX (xOfTau τ) = W.b₀ * Real.sqrt (W.g * W.h₀) := by
    intro τ hτ
    have hτ_nonneg : 0 ≤ τ := le_trans (le_of_lt hT_pos) hτ
    have ⟨hx_nonneg, hx_eq⟩ := hxOfTau_spec τ hτ_nonneg
    have hL_le : W.L ≤ xOfTau τ := by
      by_contra hlt; push Not at hlt
      have := hτ_strictMono hx_nonneg (le_of_lt W.hL) hlt
      linarith
    unfold ShallowWaterProfile.impAtX
    rw [W.hb_ocean _ hL_le, W.hh_ocean _ hL_le]
  have hZ_b : W.b_min * Real.sqrt (W.g * W.h_min) ≤ W.b₀ * Real.sqrt (W.g * W.h₀) ∧
      W.b₀ * Real.sqrt (W.g * W.h₀) ≤ W.b_max * Real.sqrt (W.g * W.h_max) := by
    constructor
    · exact mul_le_mul W.hb₀.1
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left W.hh₀.1 (le_of_lt W.hg)))
        (Real.sqrt_nonneg _) (le_of_lt (lt_of_lt_of_le W.hb_min W.hb₀.1))
    · exact mul_le_mul W.hb₀.2
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left W.hh₀.2 (le_of_lt W.hg)))
        (Real.sqrt_nonneg _) (le_of_lt hb_max_pos)
  let P : ImpedanceProfile1D := {
    T := W.travelTime W.L
    hT := hT_pos
    Z := fun τ => W.impAtX (xOfTau τ)
    Z_min := W.b_min * Real.sqrt (W.g * W.h_min)
    Z_max := W.b_max * Real.sqrt (W.g * W.h_max)
    Z_b := W.b₀ * Real.sqrt (W.g * W.h₀)
    hZ_min := hZmin_pos
    hZ_meas := hZ_meas
    hZ_bounds := hZ_bounds
    hZ_base := hZ_base
    hZ_b := hZ_b
  }
  -- Show HasRightLebesgueLimit P.Z 0 (b_c * √(W.g * h_c))
  set Z_c : ℝ := b_c * Real.sqrt (W.g * h_c)
  have hZc_pos : 0 < Z_c := mul_pos hb_c (Real.sqrt_pos.mpr (mul_pos W.hg hh_c))
  set C₁ : ℝ := Real.sqrt (W.g * W.h_max)
  set C₂ : ℝ := b_c * W.g / Real.sqrt (W.g * h_c)
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (mul_pos W.hg hh_max_pos)
  have hC₂_pos : 0 < C₂ := div_pos (mul_pos hb_c W.hg) (Real.sqrt_pos.mpr (mul_pos W.hg hh_c))
  have himp_bound_ae : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)),
      |W.impAtX x - Z_c| ≤ C₁ * |W.b x - b_c| + C₂ * |W.h x - h_c| := by
    filter_upwards [W.hh_bounds] with x ⟨hh1, hh2⟩
    have hgx_pos : 0 < W.g * W.h x := mul_pos W.hg (lt_of_lt_of_le W.hh_min hh1)
    have hghc_pos : 0 < W.g * h_c := mul_pos W.hg hh_c
    have hsq_sum_pos : 0 < Real.sqrt (W.g * W.h x) + Real.sqrt (W.g * h_c) := by positivity
    have hsq_diff : |Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c)| ≤
        (W.g / Real.sqrt (W.g * h_c)) * |W.h x - h_c| := by
      have hmul : (Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c)) *
          (Real.sqrt (W.g * W.h x) + Real.sqrt (W.g * h_c)) = W.g * (W.h x - h_c) := by
        have h1 := Real.mul_self_sqrt (le_of_lt hgx_pos)
        have h2 := Real.mul_self_sqrt (le_of_lt hghc_pos)
        nlinarith
      have hdiv : Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c) =
          W.g * (W.h x - h_c) / (Real.sqrt (W.g * W.h x) + Real.sqrt (W.g * h_c)) :=
        eq_div_of_mul_eq (ne_of_gt hsq_sum_pos) hmul
      rw [hdiv, abs_div, abs_mul, abs_of_pos W.hg, abs_of_pos hsq_sum_pos]
      have hden_ge : Real.sqrt (W.g * h_c) ≤ Real.sqrt (W.g * W.h x) + Real.sqrt (W.g * h_c) :=
        le_add_of_nonneg_left (Real.sqrt_nonneg _)
      calc W.g * |W.h x - h_c| / (Real.sqrt (W.g * W.h x) + Real.sqrt (W.g * h_c))
          ≤ W.g * |W.h x - h_c| / Real.sqrt (W.g * h_c) :=
            div_le_div_of_nonneg_left (mul_nonneg (le_of_lt W.hg) (abs_nonneg _))
              (Real.sqrt_pos.mpr hghc_pos) hden_ge
        _ = (W.g / Real.sqrt (W.g * h_c)) * |W.h x - h_c| := by ring
    have hsq_le : Real.sqrt (W.g * W.h x) ≤ C₁ :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh2 (le_of_lt W.hg))
    have hsplit : W.impAtX x - Z_c =
        (W.b x - b_c) * Real.sqrt (W.g * W.h x) +
        b_c * (Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c)) := by
      unfold ShallowWaterProfile.impAtX; ring
    rw [hsplit]
    calc |(W.b x - b_c) * Real.sqrt (W.g * W.h x) +
            b_c * (Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c))|
        ≤ |(W.b x - b_c) * Real.sqrt (W.g * W.h x)| +
          |b_c * (Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c))| := abs_add_le _ _
      _ = |W.b x - b_c| * Real.sqrt (W.g * W.h x) +
          b_c * |Real.sqrt (W.g * W.h x) - Real.sqrt (W.g * h_c)| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos hb_c]
      _ ≤ |W.b x - b_c| * C₁ + b_c * ((W.g / Real.sqrt (W.g * h_c)) * |W.h x - h_c|) := by
            gcongr
      _ = C₁ * |W.b x - b_c| + C₂ * |W.h x - h_c| := by simp only [C₂]; ring
  have hLeb_P : HasRightLebesgueLimit P.Z 0 Z_c := by
    unfold HasRightLebesgueLimit
    have hX_tend : Tendsto xOfTau (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨c_lo * ε, mul_pos hc_lo_pos hε, fun δ hδ hdist => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hdist
        have ⟨hx0, hx_eq⟩ := hxOfTau_spec δ (le_of_lt hδ)
        have hbl := (shallowWater_travelTime_biLip W le_rfl hx0).1
        rw [hx_eq, hτ0, sub_zero, sub_zero] at hbl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
        nlinarith
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ' : 0 < δ := hδ
        have ⟨hx0, hx_eq⟩ := hxOfTau_spec δ (le_of_lt hδ')
        change 0 < xOfTau δ
        by_contra hle; push Not at hle
        have hx_zero : xOfTau δ = 0 := le_antisymm hle hx0
        rw [hx_zero, hτ0] at hx_eq
        linarith
    have hcomb_lim : Tendsto (fun X : ℝ =>
        (c_hi / c_lo) * (C₁ * ((1 / X) * ∫ x in (0 : ℝ)..X, |W.b x - b_c|) +
          C₂ * ((1 / X) * ∫ x in (0 : ℝ)..X, |W.h x - h_c|))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      unfold HasRightLebesgueLimit at hLeb_b hLeb_h
      have h1 : Tendsto (fun X : ℝ => (1 / X) * ∫ x in (0 : ℝ)..X, |W.b x - b_c|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa [zero_add] using hLeb_b
      have h2 : Tendsto (fun X : ℝ => (1 / X) * ∫ x in (0 : ℝ)..X, |W.h x - h_c|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa [zero_add] using hLeb_h
      have h3 := ((h1.const_mul C₁).add (h2.const_mul C₂)).const_mul (c_hi / c_lo)
      simpa using h3
    have hupper_lim : Tendsto (fun δ : ℝ =>
        (c_hi / c_lo) * (C₁ * ((1 / xOfTau δ) * ∫ x in (0 : ℝ)..(xOfTau δ), |W.b x - b_c|) +
          C₂ * ((1 / xOfTau δ) * ∫ x in (0 : ℝ)..(xOfTau δ), |W.h x - h_c|)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := hcomb_lim.comp hX_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      rw [zero_add]
      exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (le_of_lt hδ') fun _ _ => abs_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      rw [zero_add]
      set X : ℝ := xOfTau δ
      have ⟨hX_nonneg, hX_eq⟩ := hxOfTau_spec δ (le_of_lt hδ')
      change 0 ≤ X at hX_nonneg
      change W.travelTime X = δ at hX_eq
      have hX_pos : 0 < X := by
        by_contra hle; push Not at hle
        have : X = 0 := le_antisymm hle hX_nonneg
        rw [this, hτ0] at hX_eq; linarith
      have hX_le : X ≤ δ / c_lo := by
        have hbl := (shallowWater_travelTime_biLip W le_rfl hX_nonneg).1
        rw [hX_eq, hτ0, sub_zero, sub_zero] at hbl
        exact (le_div_iff₀' hc_lo_pos).mpr hbl
      have hpre_Ioc : xOfTau ⁻¹' Ioc (0 : ℝ) X ∩ Ici (0 : ℝ) = Ioc (0 : ℝ) δ := by
        ext τ; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ici]
        constructor
        · rintro ⟨⟨hlo, hhi⟩, hτ0'⟩
          have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ0'
          refine ⟨?_, ?_⟩
          · rw [← hEq, ← hτ0]; exact hτ_strictMono le_rfl hx0 hlo
          · rw [← hEq, ← hX_eq]; exact hτ_strictMono.monotoneOn hx0 hX_nonneg hhi
        · rintro ⟨hlo, hhi⟩
          have hτ0' : 0 ≤ τ := le_of_lt hlo
          have ⟨hx0, hEq⟩ := hxOfTau_spec τ hτ0'
          refine ⟨⟨?_, ?_⟩, hτ0'⟩
          · by_contra hle'; push Not at hle'
            have : xOfTau τ = 0 := le_antisymm hle' hx0
            rw [this, hτ0] at hEq; linarith
          · by_contra hgt'; push Not at hgt'
            have := hτ_strictMono hX_nonneg hx0 hgt'
            linarith
      -- Integrability on Ioc 0 X and Ioc 0 δ
      have hb_int : IntegrableOn (fun x => |W.b x - b_c|) (Ioc (0 : ℝ) X) volume := by
        refine (integrableOn_const (C := W.b_max + |b_c|) (hs := measure_Ioc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp (W.hb_meas.sub measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) W.hb_bounds] with x ⟨hlo, hhi⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        have := abs_sub (W.b x) b_c
        rw [abs_of_nonneg (le_of_lt (lt_of_lt_of_le W.hb_min hlo))] at this
        linarith
      have hh_int : IntegrableOn (fun x => |W.h x - h_c|) (Ioc (0 : ℝ) X) volume := by
        refine (integrableOn_const (C := W.h_max + |h_c|) (hs := measure_Ioc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp (W.hh_meas.sub measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) W.hh_bounds] with x ⟨hlo, hhi⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        have := abs_sub (W.h x) h_c
        rw [abs_of_nonneg (le_of_lt (lt_of_lt_of_le W.hh_min hlo))] at this
        linarith
      have hP_int : IntegrableOn (fun τ => |P.Z τ - Z_c|) (Ioc (0 : ℝ) δ) volume := by
        refine (integrableOn_const (C := P.Z_max + |Z_c|) (hs := measure_Ioc_lt_top.ne)).mono'
          (continuous_abs.measurable.comp (P.hZ_meas.sub measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) P.hZ_bounds] with τ ⟨hlo, hhi⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        have := abs_sub (P.Z τ) Z_c
        rw [abs_of_nonneg (le_of_lt (lt_of_lt_of_le P.hZ_min hlo))] at this
        linarith
      have himp_int : IntegrableOn (fun x => |W.impAtX x - Z_c|) (Ioc (0 : ℝ) X) volume := by
        refine ((hb_int.const_mul C₁).add (hh_int.const_mul C₂)).mono'
          (continuous_abs.measurable.comp
            ((W.hb_meas.mul (Real.continuous_sqrt.measurable.comp
              (measurable_const.mul W.hh_meas))).sub measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) himp_bound_ae] with x hx
        rwa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      -- Compare integrals via lintegral and hμ_le
      have hint_le : ∫ τ in Ioc (0 : ℝ) δ, |P.Z τ - Z_c| ≤
          c_hi * ∫ x in Ioc (0 : ℝ) X, |W.impAtX x - Z_c| := by
        have h_ofReal : ENNReal.ofReal (∫ τ in Ioc (0 : ℝ) δ, |P.Z τ - Z_c|) ≤
            ENNReal.ofReal (c_hi * ∫ x in Ioc (0 : ℝ) X, |W.impAtX x - Z_c|) := by
          rw [ofReal_integral_eq_lintegral_ofReal hP_int (ae_of_all _ fun _ => abs_nonneg _),
            ENNReal.ofReal_mul (le_of_lt hc_hi_pos),
            ofReal_integral_eq_lintegral_ofReal himp_int (ae_of_all _ fun _ => abs_nonneg _)]
          have hmeas_g : Measurable (fun x => ENNReal.ofReal |W.impAtX x - Z_c|) :=
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
              ((W.hb_meas.mul (Real.continuous_sqrt.measurable.comp
                (measurable_const.mul W.hh_meas))).sub measurable_const))
          have hpull : ∫⁻ τ in Ioc (0 : ℝ) δ, ENNReal.ofReal |W.impAtX (xOfTau τ) - Z_c| =
              ∫⁻ x in Ioc (0 : ℝ) X, ENNReal.ofReal |W.impAtX x - Z_c| ∂μ := by
            rw [setLIntegral_map measurableSet_Ioc hmeas_g hxOfTau_meas,
              Measure.restrict_restrict (hxOfTau_meas measurableSet_Ioc), hpre_Ioc]
          rw [hpull]
          calc ∫⁻ x in Ioc (0 : ℝ) X, ENNReal.ofReal |W.impAtX x - Z_c| ∂μ
              ≤ ∫⁻ x in Ioc (0 : ℝ) X, ENNReal.ofReal |W.impAtX x - Z_c|
                  ∂(ENNReal.ofReal c_hi • volume.restrict (Ici (0 : ℝ))) :=
                lintegral_mono' (Measure.restrict_mono (subset_refl _) hμ_le) le_rfl
            _ = ENNReal.ofReal c_hi *
                  ∫⁻ x in Ioc (0 : ℝ) X, ENNReal.ofReal |W.impAtX x - Z_c| := by
                rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
                  Measure.restrict_restrict measurableSet_Ioc,
                  inter_eq_left.mpr (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)]
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_of_lt hc_hi_pos)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _))).mp h_ofReal
      have himp_split_le : ∫ x in Ioc (0 : ℝ) X, |W.impAtX x - Z_c| ≤
          C₁ * (∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
          C₂ * (∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|) := by
        calc ∫ x in Ioc (0 : ℝ) X, |W.impAtX x - Z_c|
            ≤ ∫ x in Ioc (0 : ℝ) X, (C₁ * |W.b x - b_c| + C₂ * |W.h x - h_c|) :=
              integral_mono_ae himp_int ((hb_int.const_mul C₁).add (hh_int.const_mul C₂))
                (ae_restrict_of_ae_restrict_of_subset
                  (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) himp_bound_ae)
          _ = C₁ * (∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
              C₂ * (∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|) := by
              rw [integral_add (hb_int.const_mul C₁) (hh_int.const_mul C₂),
                integral_const_mul, integral_const_mul]
      rw [intervalIntegral.integral_of_le (le_of_lt hδ'),
        intervalIntegral.integral_of_le (le_of_lt hX_pos),
        intervalIntegral.integral_of_le (le_of_lt hX_pos)]
      have hX_over_δ : X / δ ≤ 1 / c_lo := by
        rw [div_le_div_iff₀ hδ' hc_lo_pos]
        have := (le_div_iff₀' hc_lo_pos).mp hX_le
        linarith
      have hnn_rhs : 0 ≤ C₁ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
          C₂ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|) := by
        apply add_nonneg <;>
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _))
      calc (1 / δ) * ∫ τ in Ioc (0 : ℝ) δ, |P.Z τ - Z_c|
          ≤ (1 / δ) * (c_hi * ∫ x in Ioc (0 : ℝ) X, |W.impAtX x - Z_c|) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ ≤ (1 / δ) * (c_hi * (C₁ * (∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
            C₂ * (∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left himp_split_le (le_of_lt hc_hi_pos))
              (by positivity)
        _ = (c_hi * (X / δ)) * (C₁ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
            C₂ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|)) := by
            field_simp
        _ ≤ (c_hi * (1 / c_lo)) * (C₁ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
            C₂ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX_over_δ (le_of_lt hc_hi_pos))
              hnn_rhs
        _ = (c_hi / c_lo) * (C₁ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.b x - b_c|) +
            C₂ * ((1 / X) * ∫ x in Ioc (0 : ℝ) X, |W.h x - h_c|)) := by ring
  -- Apply Theorem 2(a) and simplify Green's law limit + square root
  have hgreen_sq := theorem_wideband_part_a_lebesgue P hZc_pos hLeb_P
  have hratio_eq : P.Z_b / Z_c = (W.b₀ / b_c) * Real.sqrt (W.h₀ / h_c) := by
    have hh₀_pos : 0 < W.h₀ := lt_of_lt_of_le W.hh_min W.hh₀.1
    change W.b₀ * Real.sqrt (W.g * W.h₀) / (b_c * Real.sqrt (W.g * h_c)) =
      W.b₀ / b_c * Real.sqrt (W.h₀ / h_c)
    rw [Real.sqrt_mul (le_of_lt W.hg), Real.sqrt_mul (le_of_lt W.hg),
      Real.sqrt_div (le_of_lt hh₀_pos)]
    have hsg : Real.sqrt W.g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr W.hg)
    have hshc : Real.sqrt h_c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh_c)
    have hbc : b_c ≠ 0 := ne_of_gt hb_c
    field_simp
  rw [hratio_eq] at hgreen_sq
  have hsqrt_eq : Real.sqrt ((W.b₀ / b_c) * Real.sqrt (W.h₀ / h_c)) =
      (W.b₀ / b_c) ^ (1 / 2 : ℝ) * (W.h₀ / h_c) ^ (1 / 4 : ℝ) := by
    have hb₀_pos : 0 < W.b₀ := lt_of_lt_of_le W.hb_min W.hb₀.1
    have hh₀_pos : 0 < W.h₀ := lt_of_lt_of_le W.hh_min W.hh₀.1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hgreen_rms : Tendsto (fun Ω : ℝ => Real.sqrt (cesaroAvg Ω (fun ω => ‖scalar1DAmpFreq P ω‖ ^ 2)))
      atTop (𝓝 ((W.b₀ / b_c) ^ (1 / 2 : ℝ) * (W.h₀ / h_c) ^ (1 / 4 : ℝ))) := by
    rw [← hsqrt_eq]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp hgreen_sq
  exact ⟨P, rfl, rfl, fun x hx => by simp only [P]; rw [hxOfTau_leftInv x hx],
    hgreen_sq, hgreen_rms⟩

end WaveAmp
