-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.CaratheodoryODE
public import WaveAmp.Core.HerglotzPoisson
public import WaveAmp.Core.Tauberian
public import WaveAmp.Proofs.Scalar1DCore
import Mathlib

/-!
# Theorem 3 and Remark 2: Causal Viscoelasticity, Parallel Drag, and Shallow-Water Bottom Friction

Proves:
- **Theorem 3 (`thm:damping`):** Exact finite-bandwidth dissipation chain
  `⟨|A_lossy|²⟩_{L,η} = Z_b Re Y_lossy(η) - Z_b ⟨D⟩_{L,η} ≤ Z_b Re Y_lossy(η) ≤ Z_b Re Y_{elastic,M_R}(η)`
  with `D(ω) ≥ 0`; wide-band unrelaxed cap `limsup ≤ Z_b / Z_U(0⁺)` under `η_KV = 0`, right
  Lebesgue limits for `M_U` and `ρ`, and uniform tightness of `ν_z` near `0`; and wide-band limit
  `0` when `η_KV ≥ η₀ > 0` on `[0, δ]`.
- **Remark 2 (`rem:friction-duality`, also in Abstract):** Linear shallow-water series bottom
  friction satisfies the exact dissipation deficit `⟨|A_friction|²⟩_{L,η} = Z₀ Y_friction(η) - Z₀ ⟨D⟩_{L,η} ≤ Z₀ Y_friction(η)`,
  stays capped by Green's law `Z₀ / Z_c` in the wide-band limit, and reverses the mobility
  inequality `Y_friction(η) ≥ Y_lossless(η)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

/-! ### Private toolbox: scalar algebra -/

private lemma dm_alg_sq {a q v : ℝ} (hq : q ≠ 0) :
    (a + q * v) ^ 2 / q = a ^ 2 / q + 2 * (a * v) + q * v ^ 2 := by
  rw [div_add' _ _ _ hq, div_add' _ _ _ hq]
  congr 1
  ring

private lemma dm_alg_up {Z : ℝ} (hZ : 0 < Z) (g v : ℝ) :
    2 * (g * v) - v * (Z * v) ≤ g ^ 2 / Z := by
  rw [le_div_iff₀ hZ]
  nlinarith [sq_nonneg (g - Z * v)]

private lemma dm_alg_div {Z : ℝ} (hZ : Z ≠ 0) (v : ℝ) : (Z * v) ^ 2 / Z = v * (Z * v) := by
  rw [div_eq_iff hZ]
  ring

private lemma dm_alg_mono {q q' : ℝ} (hq : 0 < q) (hq' : 0 ≤ q') (h : q' ≤ q) (v : ℝ) :
    (-(q' * v)) ^ 2 / q ≤ q' * v ^ 2 := by
  rw [div_le_iff₀ hq]
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg hq' (sq_nonneg v))
  nlinarith

private lemma dm_alg_inv {m₀ a b : ℝ} (h0 : 0 < m₀) (ha : m₀ ≤ a) (hb : 0 < b) :
    1 / a ≤ 1 / b + |a - b| / (m₀ * b) := by
  have ha' : 0 < a := h0.trans_le ha
  have e : 1 / a - 1 / b = (b - a) / (a * b) := by
    rw [div_sub_div _ _ ha'.ne' hb.ne']
    congr 1
    ring
  have h1 : (b - a) / (a * b) ≤ |a - b| / (a * b) :=
    div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _)
      (mul_pos ha' hb).le
  have h2 : |a - b| / (a * b) ≤ |a - b| / (m₀ * b) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos h0 hb)
      (mul_le_mul_of_nonneg_right ha hb.le)
  linarith

private lemma dm_alg_sum {a₁ a₂ a₃ a₄ C x y w t : ℝ} (h1 : a₁ ≤ C) (h2 : a₂ ≤ C) (h3 : a₃ ≤ C)
    (h4 : a₄ ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    a₁ * x + a₂ * y + a₃ * w + a₄ * t ≤ C * (x + y + (w + t)) := by
  have e1 := mul_le_mul_of_nonneg_right h1 hx
  have e2 := mul_le_mul_of_nonneg_right h2 hy
  have e3 := mul_le_mul_of_nonneg_right h3 hw
  have e4 := mul_le_mul_of_nonneg_right h4 ht
  nlinarith

/-! ### Private toolbox: calculus on `[0, H]` -/

private lemma dm_ae_uIoc {H : ℝ} (hH : 0 ≤ H) {P : ℝ → Prop}
    (h : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), P z) :
    ∀ᵐ z ∂volume.restrict (uIoc (0 : ℝ) H), P z := by
  rw [uIoc_of_le hH]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h

private lemma dm_ae_mem {H : ℝ} :
    ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), z ∈ Icc (0 : ℝ) H :=
  ae_restrict_mem measurableSet_Icc

private lemma dm_ae_Ioo {H : ℝ} :
    ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), z ∈ Ioo (0 : ℝ) H := by
  have e : volume.restrict (Ioo (0 : ℝ) H) = volume.restrict (Icc (0 : ℝ) H) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← e]
  exact ae_restrict_mem measurableSet_Ioo

/-- Fundamental theorem of calculus with an a.e. derivative. -/
private lemma dm_ftc {H : ℝ} (hH : 0 ≤ H) {G W : ℝ → ℝ}
    (hG : AbsolutelyContinuousOnInterval G 0 H)
    (hW : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), HasDerivAt G (W z) z) :
    IntervalIntegrable W volume 0 H ∧ ∫ z in (0 : ℝ)..H, W z = G H - G 0 := by
  have h1 : ∀ᵐ z ∂volume.restrict (uIoc (0 : ℝ) H), deriv G z = W z :=
    (dm_ae_uIoc hH hW).mono fun z hz => hz.deriv
  refine ⟨hG.intervalIntegrable_deriv.congr_ae h1, ?_⟩
  rw [← hG.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).1 h1] with z hz hm
  exact (hz hm).symm

/-- Bounded measurable functions are interval integrable. -/
private lemma dm_ii {H : ℝ} (hH : 0 ≤ H) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) H))) {B : ℝ}
    (hb : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), |f z| ≤ B) :
    IntervalIntegrable f volume 0 H := by
  have h0 : IntervalIntegrable (fun _ : ℝ => B) volume 0 H := intervalIntegrable_const
  refine h0.mono_fun' ?_ ?_
  · rw [uIoc_of_le hH]
    exact hf.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · have h1 := dm_ae_uIoc hH hb
    filter_upwards [h1] with z hz
    rw [Real.norm_eq_abs]
    exact hz

private lemma dm_e_cont (c : ℝ) : Continuous fun z : ℝ => Real.exp (-(c * z)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id).neg

private lemma dm_e_le_one {c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z) : Real.exp (-(c * z)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have := mul_nonneg hc hz
  linarith

private lemma dm_iiw {H c : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) H))) {B : ℝ}
    (hb : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), |f z| ≤ B) :
    IntervalIntegrable (fun z => f z * Real.exp (-(c * z))) volume 0 H := by
  refine dm_ii hH (B := B) (hf.mul (dm_e_cont c).aestronglyMeasurable) ?_
  filter_upwards [hb, dm_ae_mem] with z h1 h2
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h3 := dm_e_le_one hc h2.1
  have h4 := abs_nonneg (f z)
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  linarith

private lemma dm_e_deriv (c z : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (-(c * z))) (-(c * Real.exp (-(c * z)))) z := by
  have h1 : HasDerivAt (fun z : ℝ => c * z) (c * 1) z := (hasDerivAt_id' z).const_mul c
  have h2 : HasDerivAt (fun z : ℝ => -(c * z)) (-(c * 1)) z := h1.fun_neg
  exact h2.exp.congr_deriv (by ring)

private lemma dm_e_int (c a b : ℝ) :
    ∫ z in a..b, c * Real.exp (-(c * z)) = Real.exp (-(c * a)) - Real.exp (-(c * b)) := by
  have h1 : ∀ z ∈ uIcc a b, HasDerivAt (fun z : ℝ => -Real.exp (-(c * z)))
      (c * Real.exp (-(c * z))) z := by
    intro z _
    exact (dm_e_deriv c z).fun_neg.congr_deriv (by ring)
  have h2 : IntervalIntegrable (fun z : ℝ => c * Real.exp (-(c * z))) volume a b :=
    (continuous_const.mul (dm_e_cont c)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2]
  ring

private lemma dm_e_ac (a c H : ℝ) :
    AbsolutelyContinuousOnInterval (fun z : ℝ => a * Real.exp (-(c * z))) 0 H := by
  have h1 : ContDiff ℝ 1 (fun z : ℝ => a * Real.exp (-(c * z))) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  exact h1.contDiffOn.absolutelyContinuousOnInterval

/-- The common core of the Thomson and Dirichlet principles for a real pair
`v' = -p f`, `f' = -q v` and a trial function `g`. -/
private lemma dm_trial {H : ℝ} (hH : 0 ≤ H) {p q v f g g' W : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 H) (hf : AbsolutelyContinuousOnInterval f 0 H)
    (hg : AbsolutelyContinuousOnInterval g 0 H)
    (hd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      HasDerivAt v (-(p z * f z)) z ∧ HasDerivAt f (-(q z * v z)) z)
    (hgd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), HasDerivAt g (g' z) z)
    (hpq : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 < p z ∧ 0 < q z)
    (hW : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), g' z ^ 2 / q z + p z * g z ^ 2 ≤ W z)
    (hWi : IntervalIntegrable W volume 0 H) :
    (v H * f H - v 0 * f 0) - 2 * (g H * v H - g 0 * v 0) ≤ ∫ z in (0 : ℝ)..H, W z := by
  have hK : AbsolutelyContinuousOnInterval (fun z => v z * f z - 2 * (g z * v z)) 0 H :=
    (hv.fun_mul hf).fun_sub ((hg.fun_mul hv).const_mul 2)
  have hKd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      HasDerivAt (fun z => v z * f z - 2 * (g z * v z))
        ((-(p z * f z) * f z + v z * -(q z * v z)) -
          2 * (g' z * v z + g z * -(p z * f z))) z := by
    filter_upwards [hd, hgd] with z h1 h2
    exact (h1.1.fun_mul h1.2).fun_sub ((h2.fun_mul h1.1).const_mul 2)
  obtain ⟨hi, he⟩ := dm_ftc hH hK hKd
  have hle : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      ((-(p z * f z) * f z + v z * -(q z * v z)) -
          2 * (g' z * v z + g z * -(p z * f z))) ≤ W z := by
    filter_upwards [hpq, hW] with z h1 h2
    have e1 : 0 ≤ (g' z + q z * v z) ^ 2 / q z := div_nonneg (sq_nonneg _) h1.2.le
    have e2 : (g' z + q z * v z) ^ 2 / q z =
        g' z ^ 2 / q z + 2 * (g' z * v z) + q z * v z ^ 2 := dm_alg_sq h1.2.ne'
    have e3 : 0 ≤ p z * (g z - f z) ^ 2 := mul_nonneg h1.1.le (sq_nonneg _)
    nlinarith
  have hm := intervalIntegral.integral_mono_ae_restrict hH hi hWi hle
  rw [he] at hm
  linarith

private lemma dm_energy_real {H : ℝ} (hH : 0 ≤ H) {p q v f : ℝ → ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 H) (hf : AbsolutelyContinuousOnInterval f 0 H)
    (hd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      HasDerivAt v (-(p z * f z)) z ∧ HasDerivAt f (-(q z * v z)) z) :
    IntervalIntegrable (fun z => q z * v z ^ 2 + p z * f z ^ 2) volume 0 H ∧
    ∫ z in (0 : ℝ)..H, (q z * v z ^ 2 + p z * f z ^ 2) = v 0 * f 0 - v H * f H := by
  have h1 : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      HasDerivAt (fun z => -(v z * f z)) (q z * v z ^ 2 + p z * f z ^ 2) z := by
    filter_upwards [hd] with z h
    exact (h.1.fun_mul h.2).fun_neg.congr_deriv (by ring)
  obtain ⟨hi, he⟩ := dm_ftc hH (hv.fun_mul hf).fun_neg h1
  refine ⟨hi, ?_⟩
  rw [he]
  ring

/-! ### Private toolbox: the complex `2 × 2` system `v' = -p f`, `f' = -q v` -/

private noncomputable def dmMat (p q : ℝ → ℂ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(p z); -(q z), 0]

private lemma dm00 (p q : ℝ → ℂ) (z : ℝ) : dmMat p q z 0 0 = 0 := rfl
private lemma dm01 (p q : ℝ → ℂ) (z : ℝ) : dmMat p q z 0 1 = -(p z) := rfl
private lemma dm10 (p q : ℝ → ℂ) (z : ℝ) : dmMat p q z 1 0 = -(q z) := rfl
private lemma dm11 (p q : ℝ → ℂ) (z : ℝ) : dmMat p q z 1 1 = 0 := rfl

private noncomputable def dmP (p q : ℝ → ℂ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  peanoBaker (dmMat p q) z

private noncomputable def dmD (Z H : ℝ) (p q : ℝ → ℂ) : ℂ :=
  (Z : ℂ) * dmP p q H 0 0 - dmP p q H 1 0

private noncomputable def dmY (Z H : ℝ) (p q : ℝ → ℂ) : ℂ :=
  (dmP p q H 1 1 - (Z : ℂ) * dmP p q H 0 1) / dmD Z H p q

private noncomputable def dmV (Z H : ℝ) (p q : ℝ → ℂ) (z : ℝ) : ℂ :=
  dmP p q z 0 0 * dmY Z H p q + dmP p q z 0 1

private noncomputable def dmF (Z H : ℝ) (p q : ℝ → ℂ) (z : ℝ) : ℂ :=
  dmP p q z 1 0 * dmY Z H p q + dmP p q z 1 1

private noncomputable def dmJ (Z H : ℝ) (p q : ℝ → ℂ) : ℝ :=
  ∫ z in (0 : ℝ)..H, ((p z).re * ‖dmF Z H p q z‖ ^ 2 + (q z).re * ‖dmV Z H p q z‖ ^ 2)

private structure DmCoef (H : ℝ) (p q : ℝ → ℂ) : Prop where
  mp : Measurable p
  mq : Measurable q
  bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), ‖p z‖ ≤ B ∧ ‖q z‖ ≤ B

private lemma dm_term_congr {H : ℝ} {A A' : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), A z = A' z) (n : ℕ) :
    ∀ τ ∈ Icc (0 : ℝ) H, peanoBakerTerm A n τ = peanoBakerTerm A' n τ := by
  induction n with
  | zero => intro τ _; rfl
  | succ n ih =>
    intro τ hτ
    ext i j
    show (∫ u in (0 : ℝ)..τ, (A u * peanoBakerTerm A n u) i j) =
      ∫ u in (0 : ℝ)..τ, (A' u * peanoBakerTerm A' n u) i j
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 h] with u hu hm
    rw [uIoc_of_le hτ.1] at hm
    have hu' : u ∈ Icc (0 : ℝ) H := ⟨hm.1.le, hm.2.trans hτ.2⟩
    rw [hu hu', ih u hu']

private lemma dm_pb_congr {H : ℝ} {A A' : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), A z = A' z) :
    ∀ τ ∈ Icc (0 : ℝ) H, peanoBaker A τ = peanoBaker A' τ := by
  intro τ hτ
  ext i j
  show (∑' n : ℕ, peanoBakerTerm A n τ i j) = ∑' n : ℕ, peanoBakerTerm A' n τ i j
  exact tsum_congr fun n => by rw [dm_term_congr h n τ hτ]

private lemma dm_mat_meas {p q : ℝ → ℂ} (hp : Measurable p) (hq : Measurable q) :
    ∀ i j : Fin 2, Measurable (fun τ => dmMat p q τ i j) := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [dm00]; exact measurable_const
  · simp only [dm01]; exact hp.neg
  · simp only [dm10]; exact hq.neg
  · simp only [dm11]; exact measurable_const

private lemma dm_mat_bd {p q : ℝ → ℂ} {z B : ℝ} (hB : 0 ≤ B) (hp : ‖p z‖ ≤ B) (hq : ‖q z‖ ≤ B) :
    ∀ i j : Fin 2, ‖dmMat p q z i j‖ ≤ B := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [dm00, norm_zero]; exact hB
  · rw [dm01, norm_neg]; exact hp
  · rw [dm10, norm_neg]; exact hq
  · rw [dm11, norm_zero]; exact hB

private lemma dm_ind_bd {E : Set ℝ} {p : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B) {z : ℝ}
    (h : z ∈ E → ‖p z‖ ≤ B) : ‖E.indicator p z‖ ≤ B := by
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz]; exact h hz
  · rw [indicator_of_notMem hz, norm_zero]; exact hB

private lemma dm_ind_congr {H : ℝ} {E : Set ℝ} (hE : E ∈ ae (volume.restrict (Icc (0 : ℝ) H)))
    (p q : ℝ → ℂ) :
    ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      dmMat p q z = dmMat (E.indicator p) (E.indicator q) z := by
  filter_upwards [hE] with z hz
  unfold dmMat
  rw [indicator_of_mem hz, indicator_of_mem hz]

/-- All facts about the fundamental matrix that are needed for one fixed pair of coefficients. -/
private lemma dm_sol {H : ℝ} (hH : 0 < H) {p q : ℝ → ℂ} (hc : DmCoef H p q) :
    dmP p q 0 = 1 ∧
    (∀ i j : Fin 2, AbsolutelyContinuousOnInterval (fun τ => dmP p q τ i j) 0 H) ∧
    (∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) H), ∀ j : Fin 2,
      HasDerivAt (fun t => dmP p q t 0 j) (-(p τ) * dmP p q τ 1 j) τ ∧
      HasDerivAt (fun t => dmP p q t 1 j) (-(q τ) * dmP p q τ 0 j) τ) ∧
    dmP p q H 0 0 * dmP p q H 1 1 - dmP p q H 0 1 * dmP p q H 1 0 = 1 := by
  obtain ⟨B, hB, hb⟩ := hc.bd
  obtain ⟨E, hE, hEm, hEp⟩ := hb.exists_measurable_mem
  have hae := dm_ind_congr hE p q
  have hcg := dm_pb_congr hae
  have hmeas := dm_mat_meas (hc.mp.indicator hEm) (hc.mq.indicator hEm)
  have hbound : ∀ τ ∈ Icc (0 : ℝ) H, ∀ i j : Fin 2,
      ‖dmMat (E.indicator p) (E.indicator q) τ i j‖ ≤ B := fun τ _ =>
    dm_mat_bd hB (dm_ind_bd hB fun h => (hEp τ h).1) (dm_ind_bd hB fun h => (hEp τ h).2)
  obtain ⟨-, -, hac, hder⟩ := peanoBaker_solves_ode hH.le hB hmeas hbound
  refine ⟨peanoBaker_zero _, ?_, ?_, ?_⟩
  · intro i j
    refine (hac i j).congr ?_
    intro τ hτ
    rw [uIcc_of_le hH.le] at hτ
    show peanoBaker _ τ i j = peanoBaker _ τ i j
    rw [hcg τ hτ]
  · filter_upwards [hder, dm_ae_Ioo, hae] with τ h1 h2 h3 j
    have hτ : τ ∈ Icc (0 : ℝ) H := ⟨h2.1.le, h2.2.le⟩
    have hev : ∀ i : Fin 2, (fun t => dmP p q t i j) =ᶠ[𝓝 τ]
        fun t => peanoBaker (dmMat (E.indicator p) (E.indicator q)) t i j := by
      intro i
      filter_upwards [Ioo_mem_nhds h2.1 h2.2] with t ht
      show peanoBaker _ t i j = _
      rw [hcg t ⟨ht.1.le, ht.2.le⟩]
    have e : ∀ i : Fin 2, (dmMat (E.indicator p) (E.indicator q) τ *
        peanoBaker (dmMat (E.indicator p) (E.indicator q)) τ) i j =
        (dmMat p q τ * dmP p q τ) i j := by
      intro i
      rw [← h3, ← hcg τ hτ]
      rfl
    constructor
    · refine ((h1 0 j).congr_of_eventuallyEq (hev 0)).congr_deriv ?_
      rw [e 0, Matrix.mul_apply, Fin.sum_univ_two, dm00, dm01]
      ring
    · refine ((h1 1 j).congr_of_eventuallyEq (hev 1)).congr_deriv ?_
      rw [e 1, Matrix.mul_apply, Fin.sum_univ_two, dm10, dm11]
      ring
  · have hdet := peanoBaker_det_eq_one_two hH.le hB hmeas hbound
      (fun τ _ => by rw [dm00, dm11, add_zero]) (right_mem_Icc.2 hH.le)
    rw [← hcg H (right_mem_Icc.2 hH.le), Matrix.det_fin_two] at hdet
    exact hdet

private def DmSol (H : ℝ) (p q v f : ℝ → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval v 0 H ∧ AbsolutelyContinuousOnInterval f 0 H ∧
  ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) H),
    HasDerivAt v (-(p τ) * f τ) τ ∧ HasDerivAt f (-(q τ) * v τ) τ

private lemma dm_ac_mul_const {H : ℝ} {g : ℝ → ℂ} (h : AbsolutelyContinuousOnInterval g 0 H)
    (c : ℂ) : AbsolutelyContinuousOnInterval (fun x => g x * c) 0 H := by
  refine (h.const_smul c).congr ?_
  intro x _
  show c • g x = g x * c
  rw [smul_eq_mul, mul_comm]

private lemma dm_comb {H : ℝ} (hH : 0 < H) {p q : ℝ → ℂ} (hc : DmCoef H p q) (a b : ℂ) :
    DmSol H p q (fun z => dmP p q z 0 0 * a + dmP p q z 0 1 * b)
      (fun z => dmP p q z 1 0 * a + dmP p q z 1 1 * b) := by
  obtain ⟨-, hac, hd, -⟩ := dm_sol hH hc
  refine ⟨(dm_ac_mul_const (hac 0 0) a).fun_add (dm_ac_mul_const (hac 0 1) b),
    (dm_ac_mul_const (hac 1 0) a).fun_add (dm_ac_mul_const (hac 1 1) b), ?_⟩
  filter_upwards [hd] with τ h
  constructor
  · exact (((h 0).1.mul_const a).fun_add ((h 1).1.mul_const b)).congr_deriv (by ring)
  · exact (((h 0).2.mul_const a).fun_add ((h 1).2.mul_const b)).congr_deriv (by ring)

private lemma dm_hre {v : ℝ → ℂ} {v' : ℂ} {x : ℝ} (h : HasDerivAt v v' x) :
    HasDerivAt (fun t => (v t).re) v'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma dm_him {v : ℝ → ℂ} {v' : ℂ} {x : ℝ} (h : HasDerivAt v v' x) :
    HasDerivAt (fun t => (v t).im) v'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma dm_acre {H : ℝ} {v : ℝ → ℂ} (h : AbsolutelyContinuousOnInterval v 0 H) :
    AbsolutelyContinuousOnInterval (fun t => (v t).re) 0 H :=
  Complex.reCLM.lipschitz.comp_absolutelyContinuousOnInterval h

private lemma dm_acim {H : ℝ} {v : ℝ → ℂ} (h : AbsolutelyContinuousOnInterval v 0 H) :
    AbsolutelyContinuousOnInterval (fun t => (v t).im) 0 H :=
  Complex.imCLM.lipschitz.comp_absolutelyContinuousOnInterval h

private lemma dm_energy_alg (p q v f : ℂ) :
    -(((-p * f).re * f.re + v.re * (-q * v).re) + ((-p * f).im * f.im + v.im * (-q * v).im)) =
      p.re * ‖f‖ ^ 2 + q.re * ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Energy identity. -/
private lemma dm_energy {H : ℝ} (hH : 0 ≤ H) {p q v f : ℝ → ℂ} (h : DmSol H p q v f) :
    ∫ z in (0 : ℝ)..H, ((p z).re * ‖f z‖ ^ 2 + (q z).re * ‖v z‖ ^ 2) =
      ((v 0).re * (f 0).re + (v 0).im * (f 0).im) -
        ((v H).re * (f H).re + (v H).im * (f H).im) := by
  obtain ⟨hv, hf, hd⟩ := h
  have h1 : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      HasDerivAt (fun z => -((v z).re * (f z).re + (v z).im * (f z).im))
        ((p z).re * ‖f z‖ ^ 2 + (q z).re * ‖v z‖ ^ 2) z := by
    filter_upwards [hd] with z h
    exact (((dm_hre h.1).fun_mul (dm_hre h.2)).fun_add
      ((dm_him h.1).fun_mul (dm_him h.2))).fun_neg.congr_deriv (dm_energy_alg _ _ _ _)
  obtain ⟨-, he⟩ := dm_ftc hH
    (((dm_acre hv).fun_mul (dm_acre hf)).fun_add ((dm_acim hv).fun_mul (dm_acim hf))).fun_neg h1
  rw [he]
  ring

/-- No poles: the denominator does not vanish for coefficients with nonnegative real part. -/
private lemma dm_D_ne {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℂ} (hc : DmCoef H p q)
    (hre : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ (p z).re ∧ 0 ≤ (q z).re) :
    dmD Z H p q ≠ 0 := by
  intro h0
  obtain ⟨h1, -, -, hdet⟩ := dm_sol hH hc
  have he := dm_energy hH.le (dm_comb hH hc 1 0)
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..H,
      ((p z).re * ‖dmP p q z 1 0 * 1 + dmP p q z 1 1 * 0‖ ^ 2 +
        (q z).re * ‖dmP p q z 0 0 * 1 + dmP p q z 0 1 * 0‖ ^ 2) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hH.le ?_
    filter_upwards [hre] with z hz
    exact add_nonneg (mul_nonneg hz.1 (sq_nonneg _)) (mul_nonneg hz.2 (sq_nonneg _))
  rw [he] at hnn
  have e10 : dmP p q 0 1 0 = 0 := by rw [h1]; exact Matrix.one_apply_ne (by decide)
  have hP : dmP p q H 1 0 = (Z : ℂ) * dmP p q H 0 0 := (sub_eq_zero.1 h0).symm
  simp only [mul_one, mul_zero, add_zero, e10, hP, Complex.zero_re, Complex.zero_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_sub] at hnn
  have h5 : (dmP p q H 0 0).re ^ 2 + (dmP p q H 0 0).im ^ 2 ≤ 0 := by
    by_contra hh
    have h6 := mul_pos hZ (not_le.1 hh)
    nlinarith
  have hre0 : (dmP p q H 0 0).re = 0 := by
    have : (dmP p q H 0 0).re ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (dmP p q H 0 0).im]) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have him0 : (dmP p q H 0 0).im = 0 := by
    have : (dmP p q H 0 0).im ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (dmP p q H 0 0).re]) (sq_nonneg _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hx : dmP p q H 0 0 = 0 := Complex.ext hre0 him0
  rw [hP, hx] at hdet
  simp at hdet

/-- The forced solution, its boundary values and the energy balance. -/
private lemma dm_main {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℂ} (hc : DmCoef H p q)
    (hre : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ (p z).re ∧ 0 ≤ (q z).re) :
    DmSol H p q (dmV Z H p q) (dmF Z H p q) ∧
    dmV Z H p q 0 = dmY Z H p q ∧ dmF Z H p q 0 = 1 ∧
    dmF Z H p q H = (Z : ℂ) * dmV Z H p q H ∧
    0 ≤ dmJ Z H p q ∧
    ‖(Z : ℂ) / dmD Z H p q‖ ^ 2 = Z * (dmY Z H p q).re - Z * dmJ Z H p q := by
  have hD := dm_D_ne hH hZ hc hre
  obtain ⟨h1, -, -, hdet⟩ := dm_sol hH hc
  have hsol : DmSol H p q (dmV Z H p q) (dmF Z H p q) := by
    have h := dm_comb hH hc (dmY Z H p q) 1
    simp only [mul_one] at h
    exact h
  have hV0 : dmV Z H p q 0 = dmY Z H p q := by
    unfold dmV
    rw [h1, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)]
    ring
  have hF0 : dmF Z H p q 0 = 1 := by
    unfold dmF
    rw [h1, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)]
    ring
  have hVH : dmV Z H p q H = 1 / dmD Z H p q := by
    rw [eq_div_iff hD]
    have e : dmY Z H p q * dmD Z H p q = dmP p q H 1 1 - (Z : ℂ) * dmP p q H 0 1 :=
      div_mul_cancel₀ _ hD
    have e2 : dmD Z H p q = (Z : ℂ) * dmP p q H 0 0 - dmP p q H 1 0 := rfl
    unfold dmV
    linear_combination (dmP p q H 0 0) * e + (dmP p q H 0 1) * e2 + hdet
  have hFH : dmF Z H p q H = (Z : ℂ) * dmV Z H p q H := by
    rw [hVH, mul_one_div, eq_div_iff hD]
    have e : dmY Z H p q * dmD Z H p q = dmP p q H 1 1 - (Z : ℂ) * dmP p q H 0 1 :=
      div_mul_cancel₀ _ hD
    have e2 : dmD Z H p q = (Z : ℂ) * dmP p q H 0 0 - dmP p q H 1 0 := rfl
    unfold dmF
    linear_combination (dmP p q H 1 0) * e + (dmP p q H 1 1) * e2 + (Z : ℂ) * hdet
  have hJ : 0 ≤ dmJ Z H p q := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hH.le ?_
    filter_upwards [hre] with z hz
    exact add_nonneg (mul_nonneg hz.1 (sq_nonneg _)) (mul_nonneg hz.2 (sq_nonneg _))
  have he : dmJ Z H p q = _ := dm_energy hH.le hsol
  rw [hV0, hF0, hFH, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.one_re,
    Complex.one_im] at he
  refine ⟨hsol, hV0, hF0, hFH, hJ, ?_⟩
  have e3 : ‖(Z : ℂ) / dmD Z H p q‖ ^ 2 =
      Z ^ 2 * ((dmV Z H p q H).re * (dmV Z H p q H).re +
        (dmV Z H p q H).im * (dmV Z H p q H).im) := by
    have e4 : (Z : ℂ) / dmD Z H p q = (Z : ℂ) * dmV Z H p q H := by rw [hVH, mul_one_div]
    rw [e4, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
      Complex.normSq_apply]
  rw [e3, he]
  ring

/-! ### Private toolbox: real coefficients and the variational bounds -/

private structure DmReal (H : ℝ) (p q : ℝ → ℝ) : Prop where
  mp : Measurable p
  mq : Measurable q
  bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), |p z| ≤ B ∧ |q z| ≤ B
  pos : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 < p z ∧ 0 < q z

private noncomputable def dmR (Z H : ℝ) (p q : ℝ → ℝ) : ℝ :=
  (dmY Z H (fun z => (p z : ℂ)) (fun z => (q z : ℂ))).re

private lemma dm_real_coef {H : ℝ} {p q : ℝ → ℝ} (hc : DmReal H p q) :
    DmCoef H (fun z => (p z : ℂ)) (fun z => (q z : ℂ)) := by
  obtain ⟨B, hB, h⟩ := hc.bd
  refine ⟨Complex.measurable_ofReal.comp hc.mp, Complex.measurable_ofReal.comp hc.mq, B, hB, ?_⟩
  filter_upwards [h] with z hz
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hz

private lemma dm_realsol {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℝ} (hc : DmReal H p q) :
    ∃ v f : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 H ∧
      AbsolutelyContinuousOnInterval f 0 H ∧
      (∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
        HasDerivAt v (-(p z * f z)) z ∧ HasDerivAt f (-(q z * v z)) z) ∧
      v 0 = dmR Z H p q ∧ f 0 = 1 ∧ f H = Z * v H := by
  have hre : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      0 ≤ ((p z : ℂ)).re ∧ 0 ≤ ((q z : ℂ)).re := by
    filter_upwards [hc.pos] with z hz
    rw [Complex.ofReal_re, Complex.ofReal_re]
    exact ⟨hz.1.le, hz.2.le⟩
  obtain ⟨⟨hv, hf, hd⟩, h0, h1, h2, -, -⟩ := dm_main hH hZ (dm_real_coef hc) hre
  refine ⟨_, _, dm_acre hv, dm_acre hf, ?_, congrArg Complex.re h0, ?_, ?_⟩
  · filter_upwards [hd] with z h
    refine ⟨(dm_hre h.1).congr_deriv ?_, (dm_hre h.2).congr_deriv ?_⟩
    · rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    · rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  · show (dmF Z H _ _ 0).re = 1
    rw [h1, Complex.one_re]
  · show (dmF Z H _ _ H).re = Z * (dmV Z H _ _ H).re
    rw [h2, Complex.re_ofReal_mul]

private lemma dm_R_nonneg {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℝ}
    (hc : DmReal H p q) : 0 ≤ dmR Z H p q := by
  have hre : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      0 ≤ ((p z : ℂ)).re ∧ 0 ≤ ((q z : ℂ)).re := by
    filter_upwards [hc.pos] with z hz
    rw [Complex.ofReal_re, Complex.ofReal_re]
    exact ⟨hz.1.le, hz.2.le⟩
  obtain ⟨-, -, -, -, hJ, he⟩ := dm_main hH hZ (dm_real_coef hc) hre
  have h1 : 0 ≤ Z * dmR Z H p q := by
    have h2 := sq_nonneg ‖(Z : ℂ) / dmD Z H (fun z => (p z : ℂ)) (fun z => (q z : ℂ))‖
    have h3 := mul_nonneg hZ.le hJ
    rw [he] at h2
    unfold dmR
    linarith
  exact nonneg_of_mul_nonneg_right h1 hZ

/-- Thomson principle (upper bound). -/
private lemma dm_upper {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℝ} (hc : DmReal H p q)
    {g g' W : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 H)
    (hgd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), HasDerivAt g (g' z) z)
    (hW : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), g' z ^ 2 / q z + p z * g z ^ 2 ≤ W z)
    (hWi : IntervalIntegrable W volume 0 H) (g0 : g 0 = 1) :
    dmR Z H p q ≤ g H ^ 2 / Z + ∫ z in (0 : ℝ)..H, W z := by
  obtain ⟨v, f, hv, hf, hd, v0, f0, fH⟩ := dm_realsol hH hZ hc
  have h := dm_trial hH.le hv hf hg hd hgd hc.pos hW hWi
  rw [v0, f0, fH, g0] at h
  have h2 := dm_alg_up hZ (g H) (v H)
  linarith

/-- Dirichlet principle (lower bound). -/
private lemma dm_lower {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℝ} (hc : DmReal H p q)
    {g g' W : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 H)
    (hgd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), HasDerivAt g (g' z) z)
    (hW : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), g' z ^ 2 / p z + q z * g z ^ 2 ≤ W z)
    (hWi : IntervalIntegrable W volume 0 H) :
    2 * g 0 - Z * g H ^ 2 - ∫ z in (0 : ℝ)..H, W z ≤ dmR Z H p q := by
  obtain ⟨v, f, hv, hf, hd, v0, f0, fH⟩ := dm_realsol hH hZ hc
  have h := dm_trial hH.le hf hv hg (hd.mono fun z hz => ⟨hz.2, hz.1⟩) hgd
    (hc.pos.mono fun z hz => ⟨hz.2, hz.1⟩) hW hWi
  rw [v0, f0, fH] at h
  have h2 := mul_nonneg hZ.le (sq_nonneg (v H - g H))
  nlinarith
/-- Monotonicity of the mobility in the coefficients. -/
private lemma dm_mono {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q p' q' : ℝ → ℝ}
    (hc : DmReal H p q) (hc' : DmReal H p' q')
    (hle : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), p z ≤ p' z ∧ q' z ≤ q z) :
    dmR Z H p q ≤ dmR Z H p' q' := by
  obtain ⟨v, f, hv, hf, hd, v0, f0, fH⟩ := dm_realsol hH hZ hc'
  obtain ⟨hi, he⟩ := dm_energy_real hH.le hv hf hd
  have h := dm_upper hH hZ hc (g' := fun z => -(q' z * v z)) hf (hd.mono fun z hz => hz.2)
    (W := fun z => q' z * v z ^ 2 + p' z * f z ^ 2) ?_ hi f0
  · rw [he, v0, f0, fH] at h
    have e : (Z * v H) ^ 2 / Z = v H * (Z * v H) := dm_alg_div hZ.ne' (v H)
    rw [e] at h
    linarith
  · filter_upwards [hle, hc.pos, hc'.pos] with z h1 h2 h3
    exact add_le_add (dm_alg_mono h2.2 h3.2.le h1.2 (v z))
      (mul_le_mul_of_nonneg_right h1.1 (sq_nonneg _))

private lemma dm_exp_sq (β z : ℝ) :
    Real.exp (-(β * z)) ^ 2 = Real.exp (-(2 * β * z)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma dm_upper_exp {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℝ}
    (hc : DmReal H p q) (β : ℝ) {w : ℝ → ℝ}
    (hw : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), β ^ 2 / q z + p z ≤ w z)
    (hwi : IntervalIntegrable (fun z => w z * Real.exp (-(2 * β * z))) volume 0 H) :
    dmR Z H p q ≤ Real.exp (-(β * H)) ^ 2 / Z +
      ∫ z in (0 : ℝ)..H, w z * Real.exp (-(2 * β * z)) := by
  have hg : AbsolutelyContinuousOnInterval (fun z : ℝ => Real.exp (-(β * z))) 0 H := by
    have h := dm_e_ac 1 β H
    simp only [one_mul] at h
    exact h
  refine dm_upper hH hZ hc hg (Eventually.of_forall fun z => dm_e_deriv β z) ?_ hwi (by simp)
  filter_upwards [hw] with z hz
  have h1 := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-(2 * β * z))).le
  refine le_trans (le_of_eq ?_) h1
  rw [← dm_exp_sq]
  ring

private lemma dm_lower_exp {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℝ → ℝ}
    (hc : DmReal H p q) (a β : ℝ) {w : ℝ → ℝ}
    (hw : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), β ^ 2 / p z + q z ≤ w z)
    (hwi : IntervalIntegrable (fun z => w z * Real.exp (-(2 * β * z))) volume 0 H) :
    2 * a - Z * (a * Real.exp (-(β * H))) ^ 2 -
      a ^ 2 * ∫ z in (0 : ℝ)..H, w z * Real.exp (-(2 * β * z)) ≤ dmR Z H p q := by
  have h := dm_lower hH hZ hc (dm_e_ac a β H)
    (Eventually.of_forall fun z => (dm_e_deriv β z).const_mul a)
    (W := fun z => a ^ 2 * (w z * Real.exp (-(2 * β * z)))) ?_ (hwi.const_mul (a ^ 2))
  · rw [intervalIntegral.integral_const_mul] at h
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact h
  · filter_upwards [hw] with z hz
    have h1 := mul_le_mul_of_nonneg_right hz (Real.exp_pos (-(2 * β * z))).le
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    refine le_trans (le_of_eq ?_) h2
    rw [← dm_exp_sq]
    ring

/-! ### Private toolbox: limits for `η → ∞` -/

private lemma dm_powexp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1).const_mul ((c ^ n)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  show (c ^ n)⁻¹ * ((c * x) ^ n * Real.exp (-(c * x))) = x ^ n * Real.exp (-(c * x))
  rw [mul_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero n hc.ne')]

private lemma dm_exp0 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (𝓝 0) := by
  refine (dm_powexp 0 hc).congr fun x => ?_
  rw [pow_zero, one_mul]

/-- Approximate identity at a right Lebesgue point. -/
private lemma dm_approx {H B : ℝ} (hH : 0 < H) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Icc (0 : ℝ) H)))
    (hb : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ φ z ∧ φ z ≤ B)
    (hlim : Tendsto (fun h : ℝ => (1 / h) * ∫ τ in (0 : ℝ)..(0 + h), φ τ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun l : ℝ => l * ∫ z in (0 : ℝ)..H, φ z * Real.exp (-(l * z))) atTop (𝓝 0) := by
  have hC : 0 ≤ |B| := abs_nonneg B
  have hb1 : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), |φ z| ≤ |B| := by
    filter_upwards [hb] with z hz
    rw [abs_of_nonneg hz.1]
    exact hz.2.trans (le_abs_self B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun R : ℝ => |B| * Real.exp (-R)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |B|
    rw [mul_zero] at h
    exact h
  obtain ⟨R, hR1, hR2⟩ :=
    ((h1.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop (0 : ℝ))).exists
  have h2 := hlim.eventually_lt_const (show (0 : ℝ) < ε / (2 * R) by positivity)
  have h30 : Tendsto (fun l : ℝ => R / l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun l : ℝ => R / l) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h30, (eventually_gt_atTop (0 : ℝ)).mono fun l hl =>
      div_pos hR2 hl⟩
  filter_upwards [h3.eventually h2, h30.eventually_lt_const hH, eventually_gt_atTop (0 : ℝ)]
    with l e1 e2 e3
  have ht0 : 0 < R / l := div_pos hR2 e3
  have hlt : l * (R / l) = R := mul_div_cancel₀ R e3.ne'
  replace e1 : (1 / (R / l)) * ∫ τ in (0 : ℝ)..(0 + R / l), φ τ < ε / (2 * R) := e1
  replace e2 : R / l < H := e2
  generalize R / l = t at e1 e2 ht0 hlt
  rw [zero_add] at e1
  have hiφ : IntervalIntegrable φ volume 0 H := dm_ii hH.le hφm hb1
  have hie : IntervalIntegrable (fun z => φ z * Real.exp (-(l * z))) volume 0 H :=
    dm_iiw hH.le e3.le hφm hb1
  have hs1 : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht0.le, uIcc_of_le hH.le]
    exact Icc_subset_Icc le_rfl e2.le
  have hs2 : uIcc t H ⊆ uIcc 0 H := by
    rw [uIcc_of_le e2.le, uIcc_of_le hH.le]
    exact Icc_subset_Icc ht0.le le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hie.mono_set hs1) (hie.mono_set hs2)
  have hA : ∫ z in (0 : ℝ)..t, φ z * Real.exp (-(l * z)) ≤ ∫ z in (0 : ℝ)..t, φ z := by
    refine intervalIntegral.integral_mono_ae_restrict ht0.le (hie.mono_set hs1)
      (hiφ.mono_set hs1) ?_
    have hb' : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) t), 0 ≤ φ z ∧ φ z ≤ B :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl e2.le) hb
    filter_upwards [hb', dm_ae_mem] with z h4 h5
    exact mul_le_of_le_one_right h4.1 (dm_e_le_one e3.le h5.1)
  have hB : ∫ z in t..H, φ z * Real.exp (-(l * z)) ≤ ∫ z in t..H, |B| * Real.exp (-(l * z)) := by
    refine intervalIntegral.integral_mono_ae_restrict e2.le (hie.mono_set hs2)
      ((continuous_const.mul (dm_e_cont l)).intervalIntegrable t H) ?_
    have hb' : ∀ᵐ z ∂volume.restrict (Icc t H), |φ z| ≤ |B| :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht0.le le_rfl) hb1
    filter_upwards [hb'] with z h4
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h4) (Real.exp_pos _).le
  have hD := dm_e_int l t H
  rw [intervalIntegral.integral_const_mul] at hB hD
  rw [hlt] at hD
  have h0 : 0 ≤ ∫ z in (0 : ℝ)..H, φ z * Real.exp (-(l * z)) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hH.le ?_
    filter_upwards [hb] with z h4
    exact mul_nonneg h4.1 (Real.exp_pos _).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg e3.le h0), ← hsplit]
  have h6 : l * ∫ z in (0 : ℝ)..t, φ z < ε / 2 := by
    have h7 : l * ∫ z in (0 : ℝ)..t, φ z = R * ((1 / t) * ∫ z in (0 : ℝ)..t, φ z) := by
      rw [← hlt]
      field_simp
    have h8 : R * (ε / (2 * R)) = ε / 2 := by field_simp
    rw [h7, ← h8]
    exact mul_lt_mul_of_pos_left e1 hR2
  have h9 := mul_le_mul_of_nonneg_left hA e3.le
  have h10 := mul_le_mul_of_nonneg_left hB e3.le
  have h11 : l * (|B| * ∫ z in t..H, Real.exp (-(l * z))) =
      |B| * (Real.exp (-R) - Real.exp (-(l * H))) := by
    rw [← hD]
    ring
  have h12 := mul_nonneg hC (Real.exp_pos (-(l * H))).le
  rw [h11] at h10
  rw [mul_add]
  linarith

/-- Weighted integrals of functions that are small near `0` and bounded elsewhere. -/
private lemma dm_tail {H B κ δ : ℝ} (hH : 0 < H) (hκ : 0 < κ) (hδ : 0 < δ) (hB : 0 ≤ B)
    {φ : ℝ → ℝ → ℝ}
    (hm : ∀ η : ℝ, 0 < η → AEStronglyMeasurable (φ η) (volume.restrict (Icc (0 : ℝ) H)))
    (hb : ∀ η : ℝ, 0 < η → ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ φ η z ∧ φ η z ≤ B)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in atTop, ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      z < δ → φ η z ≤ ε) :
    Tendsto (fun η : ℝ => η * ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun η : ℝ => B * H * (η ^ 1 * Real.exp (-(2 * κ * δ * η)))) atTop (𝓝 0) := by
    have h := (dm_powexp 1 (show 0 < 2 * κ * δ by positivity)).const_mul (B * H)
    rw [mul_zero] at h
    exact h
  filter_upwards [hs (ε * κ) (by positivity), h1.eventually_lt_const (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with η e1 e2 e3
  have hl : 0 < 2 * (κ * η) := by positivity
  have hb' : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), |φ η z| ≤ B := by
    filter_upwards [hb η e3] with z hz
    rw [abs_of_nonneg hz.1]
    exact hz.2
  have hie := dm_iiw hH.le hl.le (hm η e3) hb'
  have h0 : 0 ≤ ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hH.le ?_
    filter_upwards [hb η e3] with z h4
    exact mul_nonneg h4.1 (Real.exp_pos _).le
  have hc1 : IntervalIntegrable (fun z : ℝ => (ε * κ) * Real.exp (-(2 * (κ * η) * z)))
      volume 0 H := (continuous_const.mul (dm_e_cont _)).intervalIntegrable 0 H
  have hc2 : IntervalIntegrable (fun _ : ℝ => B * Real.exp (-(2 * (κ * η) * δ)))
      volume 0 H := intervalIntegrable_const
  have hle : ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)) ≤
      ∫ z in (0 : ℝ)..H, ((ε * κ) * Real.exp (-(2 * (κ * η) * z)) +
        B * Real.exp (-(2 * (κ * η) * δ))) := by
    refine intervalIntegral.integral_mono_ae_restrict hH.le hie (hc1.add hc2) ?_
    filter_upwards [hb η e3, e1] with z h4 h5
    show φ η z * Real.exp (-(2 * (κ * η) * z)) ≤ (ε * κ) * Real.exp (-(2 * (κ * η) * z)) +
        B * Real.exp (-(2 * (κ * η) * δ))
    rcases lt_or_ge z δ with h6 | h6
    · have h7 := mul_le_mul_of_nonneg_right (h5 h6) (Real.exp_pos (-(2 * (κ * η) * z))).le
      have h8 := mul_nonneg hB (Real.exp_pos (-(2 * (κ * η) * δ))).le
      linarith
    · have h7 : Real.exp (-(2 * (κ * η) * z)) ≤ Real.exp (-(2 * (κ * η) * δ)) := by
        rw [Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left h6 hl.le
        linarith
      have h8 := mul_le_mul h4.2 h7 (Real.exp_pos _).le hB
      have h9 : 0 ≤ (ε * κ) * Real.exp (-(2 * (κ * η) * z)) := by positivity
      linarith
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have hE := dm_e_int (2 * (κ * η)) 0 H
  rw [intervalIntegral.integral_const_mul, mul_zero, neg_zero, Real.exp_zero] at hE
  have h13 := mul_le_mul_of_nonneg_left hle e3.le
  have h14 : η * (ε * κ * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z))) ≤ ε / 2 := by
    have h15 : η * (ε * κ * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z))) =
        ε / 2 * (2 * (κ * η) * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z))) := by ring
    rw [h15, hE]
    have h16 := (Real.exp_pos (-(2 * (κ * η) * H))).le
    have h17 := mul_nonneg (half_pos hε).le h16
    linarith
  have h18 : η * (H * (B * Real.exp (-(2 * (κ * η) * δ)))) =
      B * H * (η ^ 1 * Real.exp (-(2 * κ * δ * η))) := by
    have : 2 * (κ * η) * δ = 2 * κ * δ * η := by ring
    rw [this]
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg e3.le h0)]
  rw [mul_add, h18] at h13
  linarith

/-- The mobility stays bounded for `η → ∞`. -/
private lemma dm_bdd {H Z c₁ c₂ : ℝ} (hH : 0 < H) (hZ : 0 < Z) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 < c₂) {p q : ℝ → ℝ → ℝ} (hc : ∀ η : ℝ, 0 < η → DmReal H (p η) (q η))
    (hb : ∀ η : ℝ, 1 ≤ η → ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      p η z ≤ c₁ * η ∧ c₂ * η ≤ q η z) :
    ∀ η : ℝ, 1 ≤ η → dmR Z H (p η) (q η) ≤ 1 / Z + (1 / c₂ + c₁) / 2 := by
  intro η h1
  have hη : 0 < η := by linarith
  have h := dm_upper_exp hH hZ (hc η hη) η (w := fun _ => η * (1 / c₂ + c₁)) ?_
    ((continuous_const.mul (dm_e_cont (2 * η))).intervalIntegrable 0 H)
  · have hE := dm_e_int (2 * η) 0 H
    rw [intervalIntegral.integral_const_mul, mul_zero, neg_zero, Real.exp_zero] at hE
    rw [intervalIntegral.integral_const_mul] at h
    have hcs : 0 ≤ 1 / c₂ + c₁ := by positivity
    have h2 : η * (1 / c₂ + c₁) * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * η * z)) =
        (1 / c₂ + c₁) / 2 * (2 * η * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * η * z))) := by ring
    rw [h2, hE] at h
    have h3 : Real.exp (-(η * H)) ^ 2 / Z ≤ 1 / Z := by
      refine div_le_div_of_nonneg_right ?_ hZ.le
      exact pow_le_one₀ (Real.exp_pos _).le (dm_e_le_one hη.le hH.le)
    have h5 := mul_nonneg hcs (Real.exp_pos (-(2 * η * H))).le
    nlinarith
  · filter_upwards [hb η h1] with z hz
    have h2 : η ^ 2 / q η z ≤ η * (1 / c₂) := by
      have h3 : 0 < c₂ * η := by positivity
      refine (div_le_div_of_nonneg_left (sq_nonneg η) h3 hz.2).trans (le_of_eq ?_)
      field_simp
    calc η ^ 2 / q η z + p η z ≤ η * (1 / c₂) + c₁ * η := add_le_add h2 hz.1
      _ = η * (1 / c₂ + c₁) := by ring

private lemma dm_slope {C : ℝ} {y : ℝ → ℝ} (h0 : ∀ η : ℝ, 0 < η → 0 ≤ y η)
    (h1 : ∀ η : ℝ, 1 ≤ η → y η ≤ C) : Tendsto (fun η => y η / η) atTop (𝓝 0) := by
  have h2 : Tendsto (fun η : ℝ => C / η) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    exact div_nonneg (h0 η hη) hη.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
    exact div_le_div_of_nonneg_right (h1 η hη) (by linarith)

/-- High-frequency limit of the real mobility, abstract form. -/
private lemma dm_wide {H Z κ P₀ Q₀ : ℝ} (hH : 0 < H) (hZ : 0 < Z) (hκ : 0 < κ)
    (hκ2 : κ ^ 2 = P₀ * Q₀) {p q φ : ℝ → ℝ → ℝ}
    (hc : ∀ η : ℝ, 0 < η → DmReal H (p η) (q η))
    (hφi : ∀ η : ℝ, 0 < η →
      IntervalIntegrable (fun z => φ η z * Real.exp (-(2 * (κ * η) * z))) volume 0 H)
    (hb : ∀ η : ℝ, 1 ≤ η → ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      (κ * η) ^ 2 / q η z + p η z ≤ η * (2 * P₀ + φ η z) ∧
      (κ * η) ^ 2 / p η z + q η z ≤ η * (2 * Q₀ + φ η z))
    (hφ : Tendsto (fun η : ℝ => η * ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)))
      atTop (𝓝 0)) :
    Tendsto (fun η : ℝ => dmR Z H (p η) (q η)) atTop (𝓝 (P₀ / κ)) := by
  have he : Tendsto (fun η : ℝ => Real.exp (-(κ * H * η))) atTop (𝓝 0) :=
    dm_exp0 (mul_pos hκ hH)
  have hval : ∀ η : ℝ, 0 < η → ∀ c : ℝ,
      IntervalIntegrable (fun z => η * (2 * c + φ η z) * Real.exp (-(2 * (κ * η) * z)))
        volume 0 H ∧
      ∫ z in (0 : ℝ)..H, η * (2 * c + φ η z) * Real.exp (-(2 * (κ * η) * z)) =
        c / κ * (1 - Real.exp (-(κ * H * η)) ^ 2) +
          η * ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)) := by
    intro η hη c
    have i1 : IntervalIntegrable (fun z : ℝ => (2 * η * c) * Real.exp (-(2 * (κ * η) * z)))
        volume 0 H := (continuous_const.mul (dm_e_cont _)).intervalIntegrable 0 H
    have i2 : IntervalIntegrable (fun z => η * (φ η z * Real.exp (-(2 * (κ * η) * z))))
        volume 0 H := (hφi η hη).const_mul η
    have ef : (fun z => η * (2 * c + φ η z) * Real.exp (-(2 * (κ * η) * z))) =
        fun z => (2 * η * c) * Real.exp (-(2 * (κ * η) * z)) +
          η * (φ η z * Real.exp (-(2 * (κ * η) * z))) := by
      funext z
      ring
    have hE := dm_e_int (2 * (κ * η)) 0 H
    rw [intervalIntegral.integral_const_mul, mul_zero, neg_zero, Real.exp_zero] at hE
    have e2 : Real.exp (-(κ * H * η)) ^ 2 = Real.exp (-(2 * (κ * η) * H)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [ef]
    refine ⟨i1.add i2, ?_⟩
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, e2, ← hE]
    have e3 : c / κ * (2 * (κ * η) * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z))) =
        2 * η * c * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z)) := by
      have h := div_mul_cancel₀ c hκ.ne'
      calc c / κ * (2 * (κ * η) * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z)))
          = (c / κ * κ) * (2 * η * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z))) := by ring
        _ = _ := by rw [h]; ring
    rw [e3]
  have hexp : ∀ η : ℝ, Real.exp (-(κ * η * H)) = Real.exp (-(κ * H * η)) := by
    intro η
    congr 1
    ring
  have hU : Tendsto (fun η : ℝ => Real.exp (-(κ * H * η)) ^ 2 / Z +
      (P₀ / κ * (1 - Real.exp (-(κ * H * η)) ^ 2) +
        η * ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)))) atTop (𝓝 (P₀ / κ)) := by
    have h := ((he.pow 2).div_const Z).add
      ((((he.pow 2).const_sub 1).const_mul (P₀ / κ)).add hφ)
    have e : (0 : ℝ) ^ 2 / Z + (P₀ / κ * (1 - 0 ^ 2) + 0) = P₀ / κ := by ring
    rw [e] at h
    exact h
  have hL : Tendsto (fun η : ℝ => 2 * (P₀ / κ) -
      Z * (P₀ / κ * Real.exp (-(κ * H * η))) ^ 2 - (P₀ / κ) ^ 2 *
      (Q₀ / κ * (1 - Real.exp (-(κ * H * η)) ^ 2) +
        η * ∫ z in (0 : ℝ)..H, φ η z * Real.exp (-(2 * (κ * η) * z)))) atTop (𝓝 (P₀ / κ)) := by
    have h := ((tendsto_const_nhds (x := 2 * (P₀ / κ))).sub
      (((he.const_mul (P₀ / κ)).pow 2).const_mul Z)).sub
      (((((he.pow 2).const_sub 1).const_mul (Q₀ / κ)).add hφ).const_mul ((P₀ / κ) ^ 2))
    have e : 2 * (P₀ / κ) - Z * (P₀ / κ * 0) ^ 2 -
        (P₀ / κ) ^ 2 * (Q₀ / κ * (1 - 0 ^ 2) + 0) = P₀ / κ := by
      have e1 : (P₀ / κ) * (Q₀ / κ) = 1 := by
        rw [div_mul_div_comm, ← hκ2, ← sq]
        exact div_self (pow_ne_zero 2 hκ.ne')
      linear_combination (-(P₀ / κ)) * e1
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η h1
    have hη : 0 < η := by linarith
    obtain ⟨i1, i2⟩ := hval η hη Q₀
    have h := dm_lower_exp hH hZ (hc η hη) (P₀ / κ) (κ * η)
      ((hb η h1).mono fun z hz => hz.2) i1
    rw [i2, hexp] at h
    exact h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with η h1
    have hη : 0 < η := by linarith
    obtain ⟨i1, i2⟩ := hval η hη P₀
    have h := dm_upper_exp hH hZ (hc η hη) (κ * η) ((hb η h1).mono fun z hz => hz.1) i1
    rw [i2, hexp] at h
    exact h

/-- High-frequency limit for coefficients with right Lebesgue limits at `0`. -/
private lemma dm_wide_lebesgue {H Z κ P₀ Q₀ B δ C : ℝ} (hH : 0 < H) (hZ : 0 < Z) (hκ : 0 < κ)
    (hκ2 : κ ^ 2 = P₀ * Q₀) (hB : 0 ≤ B) (hδ : 0 < δ) {p q φ₃ : ℝ → ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hc : ∀ η : ℝ, 0 < η → DmReal H (p η) (q η))
    (hm1 : AEStronglyMeasurable φ₁ (volume.restrict (Icc (0 : ℝ) H)))
    (hm2 : AEStronglyMeasurable φ₂ (volume.restrict (Icc (0 : ℝ) H)))
    (hm3 : ∀ η : ℝ, 0 < η → AEStronglyMeasurable (φ₃ η) (volume.restrict (Icc (0 : ℝ) H)))
    (hb1 : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ φ₁ z ∧ φ₁ z ≤ B)
    (hb2 : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ φ₂ z ∧ φ₂ z ≤ B)
    (hb3 : ∀ η : ℝ, 0 < η → ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ φ₃ η z ∧ φ₃ η z ≤ B)
    (hl1 : Tendsto (fun h : ℝ => (1 / h) * ∫ τ in (0 : ℝ)..(0 + h), φ₁ τ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hl2 : Tendsto (fun h : ℝ => (1 / h) * ∫ τ in (0 : ℝ)..(0 + h), φ₂ τ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hs3 : ∀ ε : ℝ, 0 < ε → ∀ᶠ η in atTop, ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      z < δ → φ₃ η z ≤ ε)
    (hb : ∀ η : ℝ, 1 ≤ η → ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
      (κ * η) ^ 2 / q η z + p η z ≤ η * (2 * P₀ + C * (φ₁ z + φ₂ z + (φ₃ η z + 1 / η))) ∧
      (κ * η) ^ 2 / p η z + q η z ≤ η * (2 * Q₀ + C * (φ₁ z + φ₂ z + (φ₃ η z + 1 / η)))) :
    Tendsto (fun η : ℝ => dmR Z H (p η) (q η)) atTop (𝓝 (P₀ / κ)) := by
  have habs : ∀ {f : ℝ → ℝ}, (∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ f z ∧ f z ≤ B) →
      ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), |f z| ≤ B := by
    intro f hf
    filter_upwards [hf] with z hz
    rw [abs_of_nonneg hz.1]
    exact hz.2
  have hcl : ∀ {η : ℝ}, 0 < η → 0 ≤ 2 * (κ * η) := fun {η} hη => by positivity
  have i1 : ∀ η : ℝ, 0 < η →
      IntervalIntegrable (fun z => φ₁ z * Real.exp (-(2 * (κ * η) * z))) volume 0 H :=
    fun η hη => dm_iiw hH.le (hcl hη) hm1 (habs hb1)
  have i2 : ∀ η : ℝ, 0 < η →
      IntervalIntegrable (fun z => φ₂ z * Real.exp (-(2 * (κ * η) * z))) volume 0 H :=
    fun η hη => dm_iiw hH.le (hcl hη) hm2 (habs hb2)
  have i3 : ∀ η : ℝ, 0 < η →
      IntervalIntegrable (fun z => φ₃ η z * Real.exp (-(2 * (κ * η) * z))) volume 0 H :=
    fun η hη => dm_iiw hH.le (hcl hη) (hm3 η hη) (habs (hb3 η hη))
  have i4 : ∀ η : ℝ,
      IntervalIntegrable (fun z : ℝ => (1 / η) * Real.exp (-(2 * (κ * η) * z))) volume 0 H :=
    fun η => (continuous_const.mul (dm_e_cont _)).intervalIntegrable 0 H
  have i12 : ∀ η : ℝ, 0 < η → IntervalIntegrable (fun z =>
      φ₁ z * Real.exp (-(2 * (κ * η) * z)) + φ₂ z * Real.exp (-(2 * (κ * η) * z)))
      volume 0 H := fun η hη => (i1 η hη).add (i2 η hη)
  have i34 : ∀ η : ℝ, 0 < η → IntervalIntegrable (fun z =>
      φ₃ η z * Real.exp (-(2 * (κ * η) * z)) + (1 / η) * Real.exp (-(2 * (κ * η) * z)))
      volume 0 H := fun η hη => (i3 η hη).add (i4 η)
  have i5 : ∀ η : ℝ, 0 < η → IntervalIntegrable (fun z => C *
      ((φ₁ z * Real.exp (-(2 * (κ * η) * z)) + φ₂ z * Real.exp (-(2 * (κ * η) * z))) +
      (φ₃ η z * Real.exp (-(2 * (κ * η) * z)) + (1 / η) * Real.exp (-(2 * (κ * η) * z)))))
      volume 0 H := fun η hη => ((i12 η hη).add (i34 η hη)).const_mul C
  have ef : ∀ η : ℝ, (fun z => C * (φ₁ z + φ₂ z + (φ₃ η z + 1 / η)) *
      Real.exp (-(2 * (κ * η) * z))) = fun z => C *
      ((φ₁ z * Real.exp (-(2 * (κ * η) * z)) + φ₂ z * Real.exp (-(2 * (κ * η) * z))) +
      (φ₃ η z * Real.exp (-(2 * (κ * η) * z)) + (1 / η) * Real.exp (-(2 * (κ * η) * z)))) := by
    intro η
    funext z
    ring
  refine dm_wide hH hZ hκ hκ2 (φ := fun η z => C * (φ₁ z + φ₂ z + (φ₃ η z + 1 / η))) hc ?_ hb ?_
  · intro η hη
    show IntervalIntegrable (fun z => C * (φ₁ z + φ₂ z + (φ₃ η z + 1 / η)) *
      Real.exp (-(2 * (κ * η) * z))) volume 0 H
    rw [ef]
    exact i5 η hη
  · have hatT : Tendsto (fun η : ℝ => 2 * κ * η) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have hscale : ∀ {f : ℝ → ℝ}, Tendsto (fun l : ℝ => l * ∫ z in (0 : ℝ)..H,
        f z * Real.exp (-(l * z))) atTop (𝓝 0) → Tendsto (fun η : ℝ => η * ∫ z in (0 : ℝ)..H,
        f z * Real.exp (-(2 * (κ * η) * z))) atTop (𝓝 0) := by
      intro f hf
      have h := (hf.comp hatT).const_mul ((2 * κ)⁻¹)
      rw [mul_zero] at h
      refine h.congr fun η => ?_
      show (2 * κ)⁻¹ * (2 * κ * η * ∫ z in (0 : ℝ)..H, f z * Real.exp (-(2 * κ * η * z))) = _
      rw [mul_assoc (2 * κ) η, inv_mul_cancel_left₀ (by positivity), mul_assoc 2 κ η]
    have t1 := hscale (dm_approx hH hm1 hb1 hl1)
    have t2 := hscale (dm_approx hH hm2 hb2 hl2)
    have t3 := dm_tail hH hκ hδ hB hm3 hb3 hs3
    have t4 : Tendsto (fun η : ℝ => ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun η : ℝ => (1 : ℝ) / (2 * κ * η)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hatT
      refine squeeze_zero' (Eventually.of_forall fun η => ?_) ?_ h2
      · exact intervalIntegral.integral_nonneg_of_forall hH.le fun z => (Real.exp_pos _).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
        have hE := dm_e_int (2 * (κ * η)) 0 H
        rw [intervalIntegral.integral_const_mul, mul_zero, neg_zero, Real.exp_zero] at hE
        have hpos : 0 < 2 * κ * η := by positivity
        rw [le_div_iff₀ hpos]
        have h3 := (Real.exp_pos (-(2 * (κ * η) * H))).le
        have h4 : (∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z))) * (2 * κ * η) =
            2 * (κ * η) * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z)) := by ring
        rw [h4, hE]
        linarith
    have t := ((t1.add t2).add (t3.add t4)).const_mul C
    have e0 : C * ((0 : ℝ) + 0 + (0 + 0)) = 0 := by ring
    rw [e0] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    show _ = η * ∫ z in (0 : ℝ)..H, C * (φ₁ z + φ₂ z + (φ₃ η z + 1 / η)) *
      Real.exp (-(2 * (κ * η) * z))
    rw [ef, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (i12 η hη) (i34 η hη),
      intervalIntegral.integral_add (i1 η hη) (i2 η hη),
      intervalIntegral.integral_add (i3 η hη) (i4 η), intervalIntegral.integral_const_mul]
    have e1 : η * (1 / η) = 1 := mul_one_div_cancel hη.ne'
    linear_combination (-(C * ∫ z in (0 : ℝ)..H, Real.exp (-(2 * (κ * η) * z)))) * e1

/-! ### Private toolbox: families of coefficients on the closed right half-plane -/

private structure DmFam (H : ℝ) (p q : ℂ → ℝ → ℂ) : Prop where
  mp : ∀ s : ℂ, 0 ≤ s.re → Measurable (p s)
  mq : ∀ s : ℂ, 0 ≤ s.re → Measurable (q s)
  ex : ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H),
    (ContinuousOn (fun s => p s z) {s : ℂ | 0 ≤ s.re} ∧
      ContinuousOn (fun s => q s z) {s : ℂ | 0 ≤ s.re} ∧
      DifferentiableOn ℂ (fun s => p s z) {s : ℂ | 0 < s.re} ∧
      DifferentiableOn ℂ (fun s => q s z) {s : ℂ | 0 < s.re}) ∧
    ∀ s : ℂ, 0 ≤ s.re → (‖p s z‖ ≤ K * (1 + ‖s‖) ∧ ‖q s z‖ ≤ K * (1 + ‖s‖)) ∧
      (0 ≤ (p s z).re ∧ 0 ≤ (q s z).re) ∧
      p (starRingEnd ℂ s) z = starRingEnd ℂ (p s z) ∧
      q (starRingEnd ℂ s) z = starRingEnd ℂ (q s z)

private lemma dm_fam_coef {H : ℝ} {p q : ℂ → ℝ → ℂ} (hF : DmFam H p q) {s : ℂ}
    (hs : 0 ≤ s.re) : DmCoef H (p s) (q s) := by
  obtain ⟨K, hK, h⟩ := hF.ex
  refine ⟨hF.mp s hs, hF.mq s hs, K * (1 + ‖s‖), by positivity, ?_⟩
  filter_upwards [h] with z hz
  exact (hz.2 s hs).1

private lemma dm_fam_re {H : ℝ} {p q : ℂ → ℝ → ℂ} (hF : DmFam H p q) {s : ℂ}
    (hs : 0 ≤ s.re) :
    ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), 0 ≤ (p s z).re ∧ 0 ≤ (q s z).re := by
  obtain ⟨K, hK, h⟩ := hF.ex
  filter_upwards [h] with z hz
  exact (hz.2 s hs).2.1

private lemma dm_ball_norm {s s₀ : ℂ} {r : ℝ} (h : s ∈ Metric.ball s₀ r) :
    ‖s‖ ≤ ‖s₀‖ + r := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have := norm_sub_norm_le s s₀
  linarith
/-- Entries of the fundamental matrix as functions of the parameter. -/
private lemma dm_fam_P {H : ℝ} (hH : 0 < H) {p q : ℂ → ℝ → ℂ} (hF : DmFam H p q) :
    (∀ i j : Fin 2, DifferentiableOn ℂ (fun s => dmP (p s) (q s) H i j) {s : ℂ | 0 < s.re}) ∧
    (∀ i j : Fin 2, ContinuousOn (fun s => dmP (p s) (q s) H i j) {s : ℂ | 0 ≤ s.re}) ∧
    (∀ s : ℂ, 0 ≤ s.re → ∀ i j : Fin 2,
      dmP (p (starRingEnd ℂ s)) (q (starRingEnd ℂ s)) H i j =
        starRingEnd ℂ (dmP (p s) (q s) H i j)) := by
  obtain ⟨K, hK, h⟩ := hF.ex
  obtain ⟨E, hE, hEm, hEp⟩ := h.exists_measurable_mem
  have hH1 : H ∈ Icc (0 : ℝ) H := right_mem_Icc.2 hH.le
  have hcg : ∀ s : ℂ, dmP (p s) (q s) H =
      peanoBaker (dmMat (E.indicator (p s)) (E.indicator (q s))) H := fun s =>
    dm_pb_congr (dm_ind_congr hE (p s) (q s)) H hH1
  have hmeas : ∀ s : ℂ, 0 ≤ s.re → ∀ i j : Fin 2,
      Measurable (fun τ => dmMat (E.indicator (p s)) (E.indicator (q s)) τ i j) := fun s hs =>
    dm_mat_meas ((hF.mp s hs).indicator hEm) ((hF.mq s hs).indicator hEm)
  have hbd : ∀ s : ℂ, 0 ≤ s.re → ∀ M : ℝ, ‖s‖ ≤ M → ∀ τ : ℝ, ∀ i j : Fin 2,
      ‖dmMat (E.indicator (p s)) (E.indicator (q s)) τ i j‖ ≤ K * (1 + M) := by
    intro s hs M hM τ
    have hM0 : 0 ≤ M := (norm_nonneg s).trans hM
    have h1 : K * (1 + ‖s‖) ≤ K * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hK
    exact dm_mat_bd (by positivity)
      (dm_ind_bd (by positivity) fun ht => ((hEp τ ht).2 s hs).1.1.trans h1)
      (dm_ind_bd (by positivity) fun ht => ((hEp τ ht).2 s hs).1.2.trans h1)
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hmain := peanoBaker_differentiableOn_param (T := H) hH.le hopen
      (A := fun s => dmMat (E.indicator (p s)) (E.indicator (q s)))
      (fun s hs => hmeas s (le_of_lt hs)) ?_ ?_ hH1 i j
    · refine hmain.congr fun s _ => ?_
      show dmP (p s) (q s) H i j = _
      rw [hcg s]
    · intro τ _
      refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · simp only [dm00]; exact differentiableOn_const _
      · by_cases ht : τ ∈ E
        · simp only [dm01, indicator_of_mem ht]
          exact (hEp τ ht).1.2.2.1.fun_neg
        · simp only [dm01, indicator_of_notMem ht]
          exact differentiableOn_const _
      · by_cases ht : τ ∈ E
        · simp only [dm10, indicator_of_mem ht]
          exact (hEp τ ht).1.2.2.2.fun_neg
        · simp only [dm10, indicator_of_notMem ht]
          exact differentiableOn_const _
      · simp only [dm11]; exact differentiableOn_const _
    · intro s₀ hs₀
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hopen s₀ hs₀
      exact ⟨r, hr, K * (1 + (‖s₀‖ + r)), by positivity, hrU, fun s hs τ _ =>
        hbd s (le_of_lt (hrU hs)) _ (dm_ball_norm hs) τ⟩
  · intro i j
    have hmain := peanoBaker_continuousOn_param (T := H) hH.le (S := {s : ℂ | 0 ≤ s.re})
      (A := fun s => dmMat (E.indicator (p s)) (E.indicator (q s)))
      (fun s hs => hmeas s hs) ?_ ?_ hH1 i j
    · refine hmain.congr fun s _ => ?_
      show dmP (p s) (q s) H i j = _
      rw [hcg s]
    · intro τ _
      refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · simp only [dm00]; exact continuousOn_const
      · by_cases ht : τ ∈ E
        · simp only [dm01, indicator_of_mem ht]
          exact (hEp τ ht).1.1.neg
        · simp only [dm01, indicator_of_notMem ht]
          exact continuousOn_const
      · by_cases ht : τ ∈ E
        · simp only [dm10, indicator_of_mem ht]
          exact (hEp τ ht).1.2.1.neg
        · simp only [dm10, indicator_of_notMem ht]
          exact continuousOn_const
      · simp only [dm11]; exact continuousOn_const
    · intro s₀ _
      exact ⟨1, one_pos, K * (1 + (‖s₀‖ + 1)), by positivity, fun s hs τ _ =>
        hbd s hs.1 _ (dm_ball_norm hs.2) τ⟩
  · intro s hs i j
    rw [hcg s, hcg (starRingEnd ℂ s)]
    refine peanoBaker_conj (T := H) hH.le (show (0 : ℝ) ≤ K * (1 + ‖s‖) by positivity)
      (hmeas s hs) (fun τ _ => hbd s hs _ le_rfl τ) ?_ hH1 i j
    intro τ _
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [dm00, dm00, map_zero]
    · rw [dm01, dm01, map_neg]
      by_cases ht : τ ∈ E
      · rw [indicator_of_mem ht, indicator_of_mem ht, ((hEp τ ht).2 s hs).2.2.1]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, map_zero]
    · rw [dm10, dm10, map_neg]
      by_cases ht : τ ∈ E
      · rw [indicator_of_mem ht, indicator_of_mem ht, ((hEp τ ht).2 s hs).2.2.2]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, map_zero]
    · rw [dm11, dm11, map_zero]

private lemma dm_sre (ω : ℝ) : (-Complex.I * (ω : ℂ)).re = 0 := by
  rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

private lemma dm_sim (ω : ℝ) : (-Complex.I * (ω : ℂ)).im = -ω := by
  rw [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma dm_sconj (ω : ℝ) :
    -Complex.I * ((-ω : ℝ) : ℂ) = starRingEnd ℂ (-Complex.I * (ω : ℂ)) := by
  rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma dm_scont : Continuous fun ω : ℝ => -Complex.I * (ω : ℂ) :=
  continuous_const.mul Complex.continuous_ofReal

/-- Everything about the family that does not need the behaviour at infinity. -/
private lemma dm_fam_base {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℂ → ℝ → ℂ}
    (hF : DmFam H p q) :
    DifferentiableOn ℂ (fun s => dmY Z H (p s) (q s)) {s : ℂ | 0 < s.re} ∧
    ContinuousOn (fun s => dmY Z H (p s) (q s)) {s : ℂ | 0 ≤ s.re} ∧
    (∀ s : ℂ, 0 ≤ s.re → 0 ≤ (dmY Z H (p s) (q s)).re) ∧
    (∀ ω : ℝ, (dmY Z H (p (-Complex.I * ((-ω : ℝ) : ℂ))) (q (-Complex.I * ((-ω : ℝ) : ℂ)))).re =
      (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re) ∧
    Continuous (fun ω : ℝ =>
      ‖(Z : ℂ) / dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))‖ ^ 2) ∧
    (∀ ω : ℝ, 0 ≤ dmJ Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))) ∧
    (∀ ω : ℝ, ‖(Z : ℂ) / dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))‖ ^ 2 =
      Z * (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re -
        Z * dmJ Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))) := by
  obtain ⟨hd, hc, hj⟩ := dm_fam_P hH hF
  have hne : ∀ s : ℂ, 0 ≤ s.re → dmD Z H (p s) (q s) ≠ 0 := fun s hs =>
    dm_D_ne hH hZ (dm_fam_coef hF hs) (dm_fam_re hF hs)
  have hs0 : ∀ ω : ℝ, 0 ≤ (-Complex.I * (ω : ℂ)).re := fun ω => (dm_sre ω).ge
  have hDc : ContinuousOn (fun s => dmD Z H (p s) (q s)) {s : ℂ | 0 ≤ s.re} :=
    (continuousOn_const.mul (hc 0 0)).sub (hc 1 0)
  have hDd : DifferentiableOn ℂ (fun s => dmD Z H (p s) (q s)) {s : ℂ | 0 < s.re} :=
    ((hd 0 0).const_mul (Z : ℂ)).fun_sub (hd 1 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hd 1 1).fun_sub ((hd 0 1).const_mul (Z : ℂ))).fun_div hDd
      fun s hs => hne s (le_of_lt hs)
  · exact ((hc 1 1).sub (continuousOn_const.mul (hc 0 1))).div₀ hDc fun s hs => hne s hs
  · intro s hs
    obtain ⟨-, -, -, -, hJ, he⟩ := dm_main hH hZ (dm_fam_coef hF hs) (dm_fam_re hF hs)
    have h2 := sq_nonneg ‖(Z : ℂ) / dmD Z H (p s) (q s)‖
    have h3 := mul_nonneg hZ.le hJ
    rw [he] at h2
    exact nonneg_of_mul_nonneg_right (by linarith) hZ
  · intro ω
    rw [dm_sconj]
    have h1 : dmY Z H (p (starRingEnd ℂ (-Complex.I * (ω : ℂ))))
        (q (starRingEnd ℂ (-Complex.I * (ω : ℂ)))) =
        starRingEnd ℂ (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))) := by
      unfold dmY dmD
      rw [hj _ (hs0 ω), hj _ (hs0 ω), hj _ (hs0 ω), hj _ (hs0 ω), map_div₀, map_sub, map_sub,
        map_mul, map_mul, Complex.conj_ofReal]
    rw [h1, Complex.conj_re]
  · have h1 : Continuous fun ω : ℝ =>
        dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ))) :=
      hDc.comp_continuous dm_scont hs0
    exact ((continuous_const.div h1 fun ω => hne _ (hs0 ω)).norm).pow 2
  · intro ω
    exact (dm_main hH hZ (dm_fam_coef hF (hs0 ω)) (dm_fam_re hF (hs0 ω))).2.2.2.2.1
  · intro ω
    exact (dm_main hH hZ (dm_fam_coef hF (hs0 ω)) (dm_fam_re hF (hs0 ω))).2.2.2.2.2

private lemma dm_kernel_cont {η : ℝ} (hη : 0 < η) :
    Continuous fun ω : ℝ => η / (η ^ 2 + ω ^ 2) :=
  continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun ω => by
    have h1 : 0 < η ^ 2 := by positivity
    have h2 := sq_nonneg ω
    show η ^ 2 + ω ^ 2 ≠ 0
    exact ne_of_gt (by linarith)

private lemma dm_lor_abs {Z η : ℝ} (hZ : 0 < Z) (hη : 0 < η) {G A J : ℝ → ℝ}
    (iG : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * G ω) (Ioi (0 : ℝ)) volume)
    (hA : Continuous A) (hA0 : ∀ ω, 0 ≤ A ω) (hJ0 : ∀ ω, 0 ≤ J ω)
    (hid : ∀ ω, A ω = Z * G ω - Z * J ω) :
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * A ω) (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * J ω) (Ioi (0 : ℝ)) volume ∧
    lorentzAvg η A = Z * lorentzAvg η G - Z * lorentzAvg η J ∧
    lorentzAvg η A ≤ Z * lorentzAvg η G := by
  have hk : ∀ ω : ℝ, 0 ≤ η / (η ^ 2 + ω ^ 2) := fun ω => by positivity
  have h1 : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ.ne'
  have iA : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * A ω) (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' (Integrable.const_mul iG Z)
      ((dm_kernel_cont hη).mul hA).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk ω) (hA0 ω)), hid]
    have h1 := mul_nonneg (hk ω) (mul_nonneg hZ.le (hJ0 ω))
    calc η / (η ^ 2 + ω ^ 2) * (Z * G ω - Z * J ω)
        = Z * (η / (η ^ 2 + ω ^ 2) * G ω) - η / (η ^ 2 + ω ^ 2) * (Z * J ω) := by ring
      _ ≤ Z * (η / (η ^ 2 + ω ^ 2) * G ω) := by linarith
  have eJ : (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * J ω) = fun ω : ℝ =>
      (η / (η ^ 2 + ω ^ 2)) * G ω - Z⁻¹ * ((η / (η ^ 2 + ω ^ 2)) * A ω) := by
    funext ω
    rw [hid]
    linear_combination (η / (η ^ 2 + ω ^ 2) * G ω - η / (η ^ 2 + ω ^ 2) * J ω) * h1
  have iZA : IntegrableOn (fun ω : ℝ => Z⁻¹ * ((η / (η ^ 2 + ω ^ 2)) * A ω)) (Ioi (0 : ℝ))
      volume := Integrable.const_mul iA Z⁻¹
  have iJ : IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * J ω) (Ioi (0 : ℝ)) volume := by
    rw [eJ]
    exact Integrable.sub iG iZA
  have hLJ : lorentzAvg η J = lorentzAvg η G - Z⁻¹ * lorentzAvg η A := by
    unfold lorentzAvg
    rw [eJ, integral_sub iG iZA, integral_const_mul]
    ring
  have hLJ0 : 0 ≤ lorentzAvg η J := by
    unfold lorentzAvg
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun ω _ => ?_)
    exact mul_nonneg (hk ω) (hJ0 ω)
  have hfin : lorentzAvg η A = Z * lorentzAvg η G - Z * lorentzAvg η J := by
    rw [hLJ]
    linear_combination (-(lorentzAvg η A)) * h1
  refine ⟨iA, iJ, hfin, ?_⟩
  rw [hfin]
  have := mul_nonneg hZ.le hLJ0
  linarith

/-- Exact finite-bandwidth law for a family with vanishing slope at infinity. -/
private lemma dm_fam_lorentz {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℂ → ℝ → ℂ}
    (hF : DmFam H p q)
    (hslope : Tendsto (fun η : ℝ => (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re / η) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
      (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re) (Ioi (0 : ℝ)) volume ∧
    (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re = lorentzAvg η (fun ω : ℝ =>
      (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re) ∧
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
      ‖(Z : ℂ) / dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))‖ ^ 2)
      (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
      dmJ Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))) (Ioi (0 : ℝ)) volume ∧
    lorentzAvg η (fun ω : ℝ =>
      ‖(Z : ℂ) / dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))‖ ^ 2) =
      Z * (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re - Z * lorentzAvg η (fun ω : ℝ =>
        dmJ Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))) ∧
    lorentzAvg η (fun ω : ℝ =>
      ‖(Z : ℂ) / dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))‖ ^ 2) ≤
      Z * (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := dm_fam_base hH hZ hF
  obtain ⟨g1, g2⟩ := herglotz_halfPlane_poisson_even (Y := fun s => dmY Z H (p s) (q s))
    b1 b2 (fun s hs => b3 s hs.le) hslope b4 hη
  obtain ⟨h1, h2, h3, h4⟩ := dm_lor_abs hZ hη g1 b5 (fun ω => sq_nonneg _) b6 b7
  have g2' : (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re = lorentzAvg η (fun ω : ℝ =>
      (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re) := g2
  rw [← g2'] at h3 h4
  exact ⟨g1, g2', h1, h2, h3, h4⟩

/-- Wide-band consequence: the Cesàro averages of the amplification are asymptotically at most
`Z L` if the real mobility tends to `L`. -/
private lemma dm_fam_cesaro {H Z L : ℝ} (hH : 0 < H) (hZ : 0 < Z) {p q : ℂ → ℝ → ℂ}
    (hF : DmFam H p q)
    (hlim : Tendsto (fun η : ℝ => (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re) atTop (𝓝 L)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (Ω : ℝ) in atTop, cesaroAvg Ω (fun ω : ℝ =>
      ‖(Z : ℂ) / dmD Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))‖ ^ 2) ≤
        Z * L + ε := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := dm_fam_base hH hZ hF
  have hslope : Tendsto (fun η : ℝ => (dmY Z H (p (η : ℂ)) (q (η : ℂ))).re / η) atTop (𝓝 0) :=
    hlim.div_atTop tendsto_id
  have hGc : Continuous fun ω : ℝ =>
      (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re :=
    Complex.continuous_re.comp (b2.comp_continuous dm_scont fun ω => (dm_sre ω).ge)
  have hZG : Continuous fun ω : ℝ =>
      Z * (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re :=
    continuous_const.mul hGc
  have hT := herglotz_tauberian_cesaro_oneSided (L := Z * L) (F := fun ω : ℝ =>
      Z * (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re)
    hZG.measurable (fun ω => mul_nonneg hZ.le (b3 _ (dm_sre ω).ge)) ?_ ?_
  · intro ε hε
    filter_upwards [hT.eventually_lt_const (show Z * L < Z * L + ε by linarith),
      eventually_gt_atTop (0 : ℝ)] with Ω h1 h2
    refine le_trans ?_ h1.le
    unfold cesaroAvg
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on h2.le (b5.intervalIntegrable 0 Ω)
      (hZG.intervalIntegrable 0 Ω) fun ω _ => ?_
    rw [b7 ω]
    have := mul_nonneg hZ.le (b6 ω)
    linarith
  · intro η hη
    have h := Integrable.const_mul (dm_fam_lorentz hH hZ hF hslope hη).1 Z
    refine h.congr (Eventually.of_forall fun ω => ?_)
    show Z * (η / (η ^ 2 + ω ^ 2) * _) = η / (η ^ 2 + ω ^ 2) * (Z * _)
    ring
  · refine (hlim.const_mul Z).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    rw [(dm_fam_lorentz hH hZ hF hslope hη).2.1]
    unfold lorentzAvg
    have e : (fun ω : ℝ => η / (η ^ 2 + ω ^ 2) *
        (Z * (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re)) =
        fun ω : ℝ => Z * (η / (η ^ 2 + ω ^ 2) *
          (dmY Z H (p (-Complex.I * (ω : ℂ))) (q (-Complex.I * (ω : ℂ)))).re) := by
      funext ω
      ring
    rw [e, integral_const_mul]
    ring

/-! ### The relaxation integral -/

private lemma lo_frac {s : ℂ} {γ : ℝ} (hs : 0 ≤ s.re) (hγ : 0 < γ) :
    s + (γ : ℂ) ≠ 0 ∧ ‖s / (s + (γ : ℂ))‖ ≤ 1 ∧ 0 ≤ (s / (s + (γ : ℂ))).re ∧
      0 ≤ (starRingEnd ℂ s * (s / (s + (γ : ℂ)))).re := by
  have e1 : (s + (γ : ℂ)).re = s.re + γ := by rw [Complex.add_re, Complex.ofReal_re]
  have e2 : (s + (γ : ℂ)).im = s.im := by rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have hne : s + (γ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    rw [e1, Complex.zero_re] at h1
    linarith
  refine ⟨hne, ?_, ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 hne)]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, e1, e2]
    nlinarith [mul_nonneg hs hγ.le, sq_nonneg γ]
  · rw [Complex.div_re, e1, e2]
    exact add_nonneg
      (div_nonneg (mul_nonneg hs (by linarith)) (Complex.normSq_nonneg _))
      (div_nonneg (mul_self_nonneg _) (Complex.normSq_nonneg _))
  · rw [← mul_div_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, add_zero, e1]
    exact div_nonneg (mul_nonneg (Complex.normSq_nonneg _) (by linarith))
      (Complex.normSq_nonneg _)

private lemma lo_re_nonneg {μ : Measure ℝ} {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ)) μ)
    (h : ∀ γ ∈ Ioi (0 : ℝ), 0 ≤ (f γ).re) : 0 ≤ (∫ γ in Ioi (0 : ℝ), f γ ∂μ).re := by
  have h1 : ∫ γ in Ioi (0 : ℝ), (f γ).re ∂μ = (∫ γ in Ioi (0 : ℝ), f γ ∂μ).re :=
    Complex.reCLM.integral_comp_comm hf
  rw [← h1]
  exact setIntegral_nonneg measurableSet_Ioi h

private lemma lo_fmeas (s : ℂ) : Measurable fun γ : ℝ => s / (s + (γ : ℂ)) :=
  measurable_const.div (measurable_const.add Complex.measurable_ofReal)

private lemma lo_int {μ : Measure ℝ} (hμ : μ (Ioi (0 : ℝ)) ≠ ⊤) {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun γ : ℝ => s / (s + (γ : ℂ))) (Ioi (0 : ℝ)) μ := by
  refine IntegrableOn.of_bound (lt_top_iff_ne_top.2 hμ) (lo_fmeas s).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
  exact (lo_frac hs hγ).2.1

private lemma lo_rel {μ : Measure ℝ} (hμ : μ (Ioi (0 : ℝ)) ≠ ⊤) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂μ‖ ≤ (μ (Ioi (0 : ℝ))).toReal ∧
    0 ≤ (∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂μ).re ∧
    0 ≤ (starRingEnd ℂ s * ∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂μ).re := by
  have hi := lo_int hμ hs
  refine ⟨?_, lo_re_nonneg hi fun γ hγ => (lo_frac hs hγ).2.2.1, ?_⟩
  · have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (lt_top_iff_ne_top.2 hμ)
      (fun γ (hγ : γ ∈ Ioi (0 : ℝ)) => (lo_frac hs hγ).2.1)
    rw [one_mul] at h
    exact h
  · rw [← integral_const_mul]
    exact lo_re_nonneg (Integrable.const_mul hi _) fun γ hγ => (lo_frac hs hγ).2.2.2

private lemma lo_rel_conj (μ : Measure ℝ) (s : ℂ) :
    ∫ γ in Ioi (0 : ℝ), starRingEnd ℂ s / (starRingEnd ℂ s + (γ : ℂ)) ∂μ =
      starRingEnd ℂ (∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂μ) := by
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  show starRingEnd ℂ s / (starRingEnd ℂ s + (γ : ℂ)) = starRingEnd ℂ (s / (s + (γ : ℂ)))
  rw [map_div₀, map_add, Complex.conj_ofReal]

private lemma lo_rel_cont {μ : Measure ℝ} (hμ : μ (Ioi (0 : ℝ)) ≠ ⊤) :
    ContinuousOn (fun s : ℂ => ∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂μ) {s : ℂ | 0 ≤ s.re} := by
  have hfin : IsFiniteMeasure (μ.restrict (Ioi (0 : ℝ))) := isFiniteMeasure_restrict.2 hμ
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    (fun s _ => (lo_fmeas s).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    exact (lo_frac hs hγ).2.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    exact continuousOn_id.div₀ (continuousOn_id.add continuousOn_const)
      fun s hs => (lo_frac hs hγ).1

private lemma lo_rel_diff {μ : Measure ℝ} (hμ : μ (Ioi (0 : ℝ)) ≠ ⊤) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ γ in Ioi (0 : ℝ), s / (s + (γ : ℂ)) ∂μ)
      {s : ℂ | 0 < s.re} := by
  have hfin : IsFiniteMeasure (μ.restrict (Ioi (0 : ℝ))) := isFiniteMeasure_restrict.2 hμ
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hball : ∀ s ∈ Metric.ball s₀ (s₀.re / 2), s₀.re / 2 < s.re := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt hs
    rw [Complex.sub_re] at h1
    have h2 := (abs_lt.1 h1).1
    linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict (Ioi (0 : ℝ)))
    (F := fun (s : ℂ) (γ : ℝ) => s / (s + (γ : ℂ)))
    (F' := fun (s : ℂ) (γ : ℝ) => (γ : ℂ) / (s + (γ : ℂ)) ^ 2)
    (bound := fun _ => 2 / s₀.re) (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ (half_pos hs₀'))
    (Eventually.of_forall fun s => (lo_fmeas s).aestronglyMeasurable) (lo_int hμ hs₀'.le)
    (Complex.measurable_ofReal.div
      ((measurable_const.add Complex.measurable_ofReal).pow_const 2)).aestronglyMeasurable
    ?_ (integrable_const _) ?_
  · exact h.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ s hs
    have hγ' : 0 < γ := hγ
    have h1 := hball s hs
    have h2 : s.re + γ ≤ ‖s + (γ : ℂ)‖ := by
      have h3 := Complex.re_le_norm (s + (γ : ℂ))
      rw [Complex.add_re, Complex.ofReal_re] at h3
      exact h3
    have h4 : s₀.re / 2 + γ ≤ ‖s + (γ : ℂ)‖ := by linarith
    have h5 : 0 < ‖s + (γ : ℂ)‖ := by linarith
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ',
      div_le_div_iff₀ (by positivity) hs₀']
    have h6 : (s₀.re / 2 + γ) ^ 2 ≤ ‖s + (γ : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (s₀.re / 2), sq_nonneg γ, mul_pos hs₀' hγ']
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ s hs
    have hsre : 0 ≤ s.re := by linarith [hball s hs]
    have hne := (lo_frac hsre hγ).1
    have h1 : HasDerivAt (fun s : ℂ => s + (γ : ℂ)) 1 s := (hasDerivAt_id' s).add_const (γ : ℂ)
    exact ((hasDerivAt_id' s).fun_div h1 hne).congr_deriv (by ring)

/-! ### The viscoelastic family -/

private noncomputable def loP (V : ViscoelasticProfile) (s : ℂ) (z : ℝ) : ℂ :=
  s / boltzmannModulus V z s

private noncomputable def loQ (V : ViscoelasticProfile) (s : ℂ) (z : ℝ) : ℂ :=
  s * (V.ρ z : ℂ) + (V.r z : ℂ)

private noncomputable def loM (V : ViscoelasticProfile) (η z : ℝ) : ℝ :=
  V.M_R z + V.η_KV z * η + ∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂(V.ν z)

private lemma lo_M_meas (V : ViscoelasticProfile) {s : ℂ} (hs : 0 ≤ s.re) :
    Measurable fun z => boltzmannModulus V z s :=
  ((Complex.measurable_ofReal.comp V.hMR_meas).add
    ((Complex.measurable_ofReal.comp V.hKV_meas).mul_const s)).add (V.hν_meas s hs)

private lemma lo_M_re (V : ViscoelasticProfile) {z : ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hμ : V.ν z (Ioi (0 : ℝ)) ≠ ⊤) (hMR : V.M_min ≤ V.M_R z) (hKV : 0 ≤ V.η_KV z) :
    V.M_min ≤ (boltzmannModulus V z s).re ∧
      0 ≤ s.re * (boltzmannModulus V z s).re + s.im * (boltzmannModulus V z s).im := by
  obtain ⟨-, h2, h3⟩ := lo_rel hμ hs
  have hMR0 : 0 ≤ V.M_R z := V.hM_min.le.trans hMR
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h3
  unfold boltzmannModulus
  rw [Complex.add_re, Complex.add_re, Complex.add_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor
  · have := mul_nonneg hKV hs
    linarith
  · have h4 := mul_nonneg hs hMR0
    have h5 := mul_nonneg hKV (add_nonneg (mul_self_nonneg s.re) (mul_self_nonneg s.im))
    nlinarith

private lemma lo_fam (V : ViscoelasticProfile) : DmFam V.H (loP V) (loQ V) := by
  refine ⟨fun s hs => measurable_const.div (lo_M_meas V hs), fun s _ =>
    ((Complex.measurable_ofReal.comp V.hρ_meas).const_mul s).add
      (Complex.measurable_ofReal.comp V.hr_meas), ?_⟩
  have hm := V.hM_min
  refine ⟨1 / V.M_min + |V.ρ_max| + |V.r_max|, by positivity, ?_⟩
  filter_upwards [V.hρ_bounds, V.hr_bounds, V.hMR_bounds, V.hKV_bounds, V.hν_bound]
    with z h1 h2 h3 h4 h5
  have hre : ∀ s : ℂ, 0 ≤ s.re → V.M_min ≤ (boltzmannModulus V z s).re ∧
      0 ≤ s.re * (boltzmannModulus V z s).re + s.im * (boltzmannModulus V z s).im :=
    fun s hs => lo_M_re V hs h5.2 h3.1 h4.1
  have hne : ∀ s : ℂ, 0 ≤ s.re → boltzmannModulus V z s ≠ 0 := by
    intro s hs h
    have h6 := (hre s hs).1
    rw [h, Complex.zero_re] at h6
    linarith
  have hMc : ContinuousOn (fun s => boltzmannModulus V z s) {s : ℂ | 0 ≤ s.re} :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add (lo_rel_cont h5.2)
  have hMd : DifferentiableOn ℂ (fun s => boltzmannModulus V z s) {s : ℂ | 0 < s.re} :=
    ((differentiableOn_const _).fun_add (differentiableOn_id.const_mul _)).fun_add
      (lo_rel_diff h5.2)
  have hρ0 : 0 ≤ V.ρ z := V.hρ_min.le.trans h1.1
  refine ⟨⟨continuousOn_id.div₀ hMc fun s hs => hne s hs,
    (continuousOn_id.mul continuousOn_const).add continuousOn_const,
    differentiableOn_id.fun_div hMd fun s hs => hne s (le_of_lt hs),
    (differentiableOn_id.mul_const _).fun_add (differentiableOn_const _)⟩, ?_⟩
  intro s hs
  have hn := norm_nonneg s
  have a1 : 0 ≤ 1 / V.M_min := by positivity
  have a2 := abs_nonneg V.ρ_max
  have a3 := abs_nonneg V.r_max
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold loP
    have h6 : V.M_min ≤ ‖boltzmannModulus V z s‖ := (hre s hs).1.trans (Complex.re_le_norm _)
    rw [norm_div]
    calc ‖s‖ / ‖boltzmannModulus V z s‖ ≤ ‖s‖ / V.M_min := div_le_div_of_nonneg_left hn hm h6
      _ = 1 / V.M_min * ‖s‖ := by ring
      _ ≤ (1 / V.M_min + |V.ρ_max| + |V.r_max|) * (1 + ‖s‖) := by
        nlinarith [mul_nonneg a2 hn, mul_nonneg a3 hn]
  · unfold loQ
    have h7 : ‖s * (V.ρ z : ℂ)‖ ≤ ‖s‖ * |V.ρ_max| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact mul_le_mul_of_nonneg_left (h1.2.trans (le_abs_self _)) hn
    have h8 : ‖(V.r z : ℂ)‖ ≤ |V.r_max| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2.1]
      exact h2.2.trans (le_abs_self _)
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_nonneg a1 hn, mul_nonneg a3 hn]
  · unfold loP
    rw [Complex.div_re, ← add_div]
    exact div_nonneg (hre s hs).2 (Complex.normSq_nonneg _)
  · unfold loQ
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hs hρ0) h2.1
  · unfold loP boltzmannModulus
    rw [lo_rel_conj, map_div₀, map_add, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
  · unfold loQ
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

private lemma lo_M_real (V : ViscoelasticProfile) (η z : ℝ) :
    boltzmannModulus V z (η : ℂ) = ((loM V η z : ℝ) : ℂ) := by
  have h : ∫ γ in Ioi (0 : ℝ), (η : ℂ) / ((η : ℂ) + (γ : ℂ)) ∂(V.ν z) =
      ((∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂(V.ν z) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_div, Complex.ofReal_add]
  unfold boltzmannModulus loM
  rw [h, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul]

private lemma lo_M_real_meas (V : ViscoelasticProfile) {η : ℝ} (hη : 0 ≤ η) :
    Measurable fun z => loM V η z := by
  have h := Complex.measurable_re.comp
    (lo_M_meas V (s := (η : ℂ)) (by rw [Complex.ofReal_re]; exact hη))
  have e : (Complex.re ∘ fun z => boltzmannModulus V z (η : ℂ)) = fun z => loM V η z := by
    funext z
    show (boltzmannModulus V z (η : ℂ)).re = loM V η z
    rw [lo_M_real, Complex.ofReal_re]
  rw [e] at h
  exact h
private lemma lo_rel_real {μ : Measure ℝ} (hμ : μ (Ioi (0 : ℝ)) ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun γ : ℝ => η / (η + γ)) (Ioi (0 : ℝ)) μ ∧
    0 ≤ ∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂μ ∧
    ∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂μ ≤ (μ (Ioi (0 : ℝ))).toReal := by
  have hb : ∀ γ ∈ Ioi (0 : ℝ), 0 ≤ η / (η + γ) ∧ η / (η + γ) ≤ 1 := by
    intro γ hγ
    have hγ' : 0 < γ := hγ
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hbn : ∀ γ ∈ Ioi (0 : ℝ), ‖η / (η + γ)‖ ≤ 1 := by
    intro γ hγ
    rw [Real.norm_eq_abs, abs_of_nonneg (hb γ hγ).1]
    exact (hb γ hγ).2
  refine ⟨?_, setIntegral_nonneg measurableSet_Ioi fun γ hγ => (hb γ hγ).1, ?_⟩
  · refine IntegrableOn.of_bound (lt_top_iff_ne_top.2 hμ)
      (measurable_const.div (measurable_const.add measurable_id)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    exact hbn γ hγ
  · have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (lt_top_iff_ne_top.2 hμ) hbn
    rw [one_mul] at h
    exact (Real.le_norm_self _).trans h

/-- Bounds for the modulus on the positive real axis. -/
private lemma lo_M_bounds (V : ViscoelasticProfile) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) V.H),
      V.M_min ≤ V.M_R z ∧ V.M_R z ≤ loM V η z ∧ V.η_KV z * η ≤ loM V η z ∧
      loM V η z ≤ unrelaxedModulus V z + V.η_KV z * η := by
  filter_upwards [V.hMR_bounds, V.hKV_bounds, V.hν_bound] with z h1 h2 h3
  obtain ⟨-, h4, h5⟩ := lo_rel_real h3.2 hη
  have h6 := mul_nonneg h2.1 hη.le
  have h7 := V.hM_min
  unfold loM unrelaxedModulus
  refine ⟨h1.1, by linarith, by linarith [h1.1], by linarith⟩

private lemma lo_real (V : ViscoelasticProfile) {η : ℝ} (hη : 0 < η) :
    DmReal V.H (fun z => η / loM V η z) (fun z => η * V.ρ z + V.r z) := by
  have hm := V.hM_min
  refine ⟨measurable_const.div (lo_M_real_meas V hη.le),
    (V.hρ_meas.const_mul η).add V.hr_meas,
    ⟨η / V.M_min + (η * |V.ρ_max| + |V.r_max|), by positivity, ?_⟩, ?_⟩
  · filter_upwards [lo_M_bounds V hη, V.hρ_bounds, V.hr_bounds] with z h1 h2 h3
    have hM : V.M_min ≤ loM V η z := h1.1.trans h1.2.1
    have hρ0 : 0 ≤ V.ρ z := V.hρ_min.le.trans h2.1
    have a1 : 0 ≤ η / V.M_min := by positivity
    have a2 : 0 ≤ η * |V.ρ_max| := by positivity
    have a3 := abs_nonneg V.r_max
    constructor
    · rw [abs_of_nonneg (div_nonneg hη.le (hm.le.trans hM))]
      have h4 := div_le_div_of_nonneg_left hη.le hm hM
      linarith
    · rw [abs_of_nonneg (add_nonneg (mul_nonneg hη.le hρ0) h3.1)]
      have h4 := mul_le_mul_of_nonneg_left (h2.2.trans (le_abs_self _)) hη.le
      have h5 := h3.2.trans (le_abs_self _)
      linarith
  · filter_upwards [lo_M_bounds V hη, V.hρ_bounds, V.hr_bounds] with z h1 h2 h3
    have hM : 0 < loM V η z := hm.trans_le (h1.1.trans h1.2.1)
    have hρ0 : 0 < V.ρ z := V.hρ_min.trans_le h2.1
    exact ⟨div_pos hη hM, add_pos_of_pos_of_nonneg (mul_pos hη hρ0) h3.1⟩

private lemma lo_Y_real (V : ViscoelasticProfile) (η : ℝ) :
    (dmY V.Z_b V.H (loP V (η : ℂ)) (loQ V (η : ℂ))).re =
      dmR V.Z_b V.H (fun z => η / loM V η z) (fun z => η * V.ρ z + V.r z) := by
  have e1 : loP V (η : ℂ) = fun z => ((η / loM V η z : ℝ) : ℂ) := by
    funext z
    unfold loP
    rw [lo_M_real, Complex.ofReal_div]
  have e2 : loQ V (η : ℂ) = fun z => ((η * V.ρ z + V.r z : ℝ) : ℂ) := by
    funext z
    unfold loQ
    rw [Complex.ofReal_add, Complex.ofReal_mul]
  rw [e1, e2]
  rfl

private lemma lo_mob (V : ViscoelasticProfile) (s : ℂ) :
    lossyMobility V s = dmY V.Z_b V.H (loP V s) (loQ V s) := rfl

private lemma lo_amp (V : ViscoelasticProfile) (s : ℂ) :
    lossyAmp V s = (V.Z_b : ℂ) / dmD V.Z_b V.H (loP V s) (loQ V s) := rfl

private lemma lo_diss (V : ViscoelasticProfile) (ω : ℝ) :
    lossyDissipation V ω =
      dmJ V.Z_b V.H (loP V (-Complex.I * (ω : ℂ))) (loQ V (-Complex.I * (ω : ℂ))) := by
  have e1 : ∀ z : ℝ, ω * (-(boltzmannModulus V z (-Complex.I * (ω : ℂ))).im) /
      ‖boltzmannModulus V z (-Complex.I * (ω : ℂ))‖ ^ 2 =
      (loP V (-Complex.I * (ω : ℂ)) z).re := by
    intro z
    unfold loP
    rw [Complex.div_re, dm_sre, dm_sim, Complex.sq_norm]
    ring
  have e2 : ∀ z : ℝ, V.r z = (loQ V (-Complex.I * (ω : ℂ)) z).re := by
    intro z
    unfold loQ
    rw [Complex.add_re, Complex.mul_re, dm_sre, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  unfold dmJ
  show (∫ z in (0 : ℝ)..V.H,
    ((ω * (-(boltzmannModulus V z (-Complex.I * (ω : ℂ))).im) /
      ‖boltzmannModulus V z (-Complex.I * (ω : ℂ))‖ ^ 2) *
      ‖lossyForcedF V (-Complex.I * (ω : ℂ)) z‖ ^ 2 +
    V.r z * ‖lossyForcedV V (-Complex.I * (ω : ℂ)) z‖ ^ 2)) = _
  refine intervalIntegral.integral_congr fun z _ => ?_
  show (ω * (-(boltzmannModulus V z (-Complex.I * (ω : ℂ))).im) /
      ‖boltzmannModulus V z (-Complex.I * (ω : ℂ))‖ ^ 2) *
      ‖lossyForcedF V (-Complex.I * (ω : ℂ)) z‖ ^ 2 +
    V.r z * ‖lossyForcedV V (-Complex.I * (ω : ℂ)) z‖ ^ 2 =
    (loP V (-Complex.I * (ω : ℂ)) z).re * ‖lossyForcedF V (-Complex.I * (ω : ℂ)) z‖ ^ 2 +
    (loQ V (-Complex.I * (ω : ℂ)) z).re * ‖lossyForcedV V (-Complex.I * (ω : ℂ)) z‖ ^ 2
  rw [e1 z, ← e2 z]

private lemma lo_bdd (V : ViscoelasticProfile) : ∃ C : ℝ, ∀ η : ℝ, 1 ≤ η →
    dmR V.Z_b V.H (fun z => η / loM V η z) (fun z => η * V.ρ z + V.r z) ≤ C := by
  have hm := V.hM_min
  refine ⟨_, dm_bdd (c₁ := 1 / V.M_min) (c₂ := V.ρ_min) V.hH V.hZb (by positivity) V.hρ_min
    (p := fun η z => η / loM V η z) (q := fun η z => η * V.ρ z + V.r z)
    (fun η hη => lo_real V hη) ?_⟩
  intro η h1
  have hη : 0 < η := by linarith
  filter_upwards [lo_M_bounds V hη, V.hρ_bounds, V.hr_bounds] with z h2 h3 h4
  constructor
  · have h5 := div_le_div_of_nonneg_left hη.le hm (h2.1.trans h2.2.1)
    refine h5.trans (le_of_eq ?_)
    ring
  · have h5 := mul_le_mul_of_nonneg_left h3.1 hη.le
    linarith [h4.1]

private lemma lo_slope (V : ViscoelasticProfile) :
    Tendsto (fun η : ℝ => (dmY V.Z_b V.H (loP V (η : ℂ)) (loQ V (η : ℂ))).re / η)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := lo_bdd V
  simp only [lo_Y_real]
  exact dm_slope (y := fun η =>
    dmR V.Z_b V.H (fun z => η / loM V η z) (fun z => η * V.ρ z + V.r z))
    (fun η hη => dm_R_nonneg V.hH V.hZb (lo_real V hη)) hC

private lemma lo_relaxed_M (V : ViscoelasticProfile) (η z : ℝ) :
    loM V.relaxedElastic η z = V.M_R z := by
  show V.M_R z + 0 * η + ∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂(0 : Measure ℝ) = V.M_R z
  rw [Measure.restrict_zero, integral_zero_measure]
  ring

private lemma lo_mono (V : ViscoelasticProfile) {η : ℝ} (hη : 0 < η) :
    (lossyMobility V (η : ℂ)).re ≤ (lossyMobility V.relaxedElastic (η : ℂ)).re := by
  rw [lo_mob, lo_mob, lo_Y_real, lo_Y_real]
  refine dm_mono V.hH V.hZb (lo_real V hη) (lo_real V.relaxedElastic hη) ?_
  filter_upwards [lo_M_bounds V hη, V.hr_bounds] with z h1 h2
  constructor
  · rw [lo_relaxed_M]
    exact div_le_div_of_nonneg_left hη.le (V.hM_min.trans_le h1.1) h1.2.1
  · show η * V.ρ z + 0 ≤ η * V.ρ z + V.r z
    linarith [h2.1]

/-- Kelvin–Voigt damping near the surface: the real mobility tends to `0`. -/
private lemma lo_kv (V : ViscoelasticProfile) {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hKV : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) δ), η₀ ≤ V.η_KV z) :
    Tendsto (fun η : ℝ => dmR V.Z_b V.H (fun z => η / loM V η z)
      (fun z => η * V.ρ z + V.r z)) atTop (𝓝 0) := by
  have hm := V.hM_min
  have hρm := V.hρ_min
  have hH := V.hH
  have hZ := V.hZb
  have hKV' : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) V.H), z ∈ Icc (0 : ℝ) δ → η₀ ≤ V.η_KV z :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).1 hKV)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / V.ρ_min + 1 / η₀ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hlim : Tendsto (fun x : ℝ => Real.exp (-(V.H * x)) ^ 2 / V.Z_b + c * (1 / (2 * x)) +
      V.H / V.M_min * (x ^ 2 * Real.exp (-(2 * δ * x)))) atTop (𝓝 0) := by
    have t1 := ((dm_exp0 hH).pow 2).div_const V.Z_b
    have t2 : Tendsto (fun x : ℝ => (1 : ℝ) / (2 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    have t3 := (dm_powexp 2 (show 0 < 2 * δ by positivity)).const_mul (V.H / V.M_min)
    have t := (t1.add (t2.const_mul c)).add t3
    have e : (0 : ℝ) ^ 2 / V.Z_b + c * 0 + V.H / V.M_min * 0 = 0 := by ring
    rw [e] at t
    exact t
  refine squeeze_zero' ?_ ?_ (hlim.comp Real.tendsto_sqrt_atTop)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    exact dm_R_nonneg hH hZ (lo_real V hη)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    show _ ≤ Real.exp (-(V.H * Real.sqrt η)) ^ 2 / V.Z_b + c * (1 / (2 * Real.sqrt η)) +
      V.H / V.M_min * (Real.sqrt η ^ 2 * Real.exp (-(2 * δ * Real.sqrt η)))
    have hx : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
    have hx2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
    generalize Real.sqrt η = x at hx hx2
    have ef : (fun z : ℝ => (c + η / V.M_min * Real.exp (2 * x * z - 2 * x * δ)) *
        Real.exp (-(2 * x * z))) = fun z : ℝ => c * Real.exp (-(2 * x * z)) +
          η / V.M_min * Real.exp (-(2 * δ * x)) := by
      funext z
      have e1 : Real.exp (2 * x * z - 2 * x * δ) * Real.exp (-(2 * x * z)) =
          Real.exp (-(2 * δ * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← e1]
      ring
    have i1 : IntervalIntegrable (fun z : ℝ => c * Real.exp (-(2 * x * z))) volume 0 V.H :=
      (continuous_const.mul (dm_e_cont _)).intervalIntegrable 0 V.H
    have i2 : IntervalIntegrable (fun _ : ℝ => η / V.M_min * Real.exp (-(2 * δ * x)))
        volume 0 V.H := intervalIntegrable_const
    have h := dm_upper_exp hH hZ (lo_real V hη) x
      (w := fun z => c + η / V.M_min * Real.exp (2 * x * z - 2 * x * δ)) ?_
      (by rw [ef]; exact i1.add i2)
    · rw [ef, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
      have hE := dm_e_int (2 * x) 0 V.H
      rw [intervalIntegral.integral_const_mul, mul_zero, neg_zero, Real.exp_zero] at hE
      have h3 : ∫ z in (0 : ℝ)..V.H, Real.exp (-(2 * x * z)) ≤ 1 / (2 * x) := by
        rw [le_div_iff₀ (by positivity), mul_comm, hE]
        linarith [Real.exp_pos (-(2 * x * V.H))]
      have h4 := mul_le_mul_of_nonneg_left h3 hc0
      have e4 : V.H * (η / V.M_min * Real.exp (-(2 * δ * x))) =
          V.H / V.M_min * (x ^ 2 * Real.exp (-(2 * δ * x))) := by
        rw [hx2]
        ring
      rw [e4, mul_comm x V.H] at h
      linarith
    · filter_upwards [lo_M_bounds V hη, V.hρ_bounds, V.hr_bounds, hKV', dm_ae_mem]
        with z h1 h2 h3 h4 h5
      have hM : V.M_min ≤ loM V η z := h1.1.trans h1.2.1
      have a1 : x ^ 2 / (η * V.ρ z + V.r z) ≤ 1 / V.ρ_min := by
        rw [hx2]
        have h6 : η * V.ρ_min ≤ η * V.ρ z + V.r z := by
          have := mul_le_mul_of_nonneg_left h2.1 hη.le
          linarith [h3.1]
        refine (div_le_div_of_nonneg_left hη.le (by positivity) h6).trans (le_of_eq ?_)
        field_simp
      have a2 : 0 ≤ η / V.M_min := by positivity
      have a3 : η / loM V η z ≤
          1 / η₀ + η / V.M_min * Real.exp (2 * x * z - 2 * x * δ) := by
        rcases le_total z δ with h7 | h7
        · have h8 := h4 ⟨h5.1, h7⟩
          have h9 : η * η₀ ≤ loM V η z := by
            have := mul_le_mul_of_nonneg_right h8 hη.le
            linarith [h1.2.2.1]
          have h10 : η / loM V η z ≤ 1 / η₀ := by
            refine (div_le_div_of_nonneg_left hη.le (by positivity) h9).trans (le_of_eq ?_)
            field_simp
          have h11 := mul_nonneg a2 (Real.exp_pos (2 * x * z - 2 * x * δ)).le
          linarith
        · have h8 := div_le_div_of_nonneg_left hη.le hm hM
          have h9 : 1 ≤ Real.exp (2 * x * z - 2 * x * δ) := by
            rw [Real.one_le_exp_iff]
            have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * x by positivity)
            linarith
          have h10 := mul_le_mul_of_nonneg_left h9 a2
          have h11 : 0 ≤ 1 / η₀ := by positivity
          linarith
      show x ^ 2 / (η * V.ρ z + V.r z) + η / loM V η z ≤
        c + η / V.M_min * Real.exp (2 * x * z - 2 * x * δ)
      rw [hcdef]
      linarith

private lemma lo_tail {μ : Measure ℝ} (hμ : μ (Ioi (0 : ℝ)) ≠ ⊤) {η R : ℝ} (hη : 0 < η)
    (hR : 0 < R) :
    (μ (Ioi (0 : ℝ))).toReal - ∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂μ ≤
      R / η * (μ (Ioi (0 : ℝ))).toReal + (μ (Ici R)).toReal := by
  have hfin : IsFiniteMeasure (μ.restrict (Ioi (0 : ℝ))) := isFiniteMeasure_restrict.2 hμ
  have i0 : Integrable (fun _ : ℝ => (1 : ℝ)) (μ.restrict (Ioi (0 : ℝ))) := integrable_const _
  have i1 : Integrable (fun γ : ℝ => η / (η + γ)) (μ.restrict (Ioi (0 : ℝ))) :=
    (lo_rel_real hμ hη).1
  have i2 : Integrable ((Ici R).indicator fun _ : ℝ => (1 : ℝ)) (μ.restrict (Ioi (0 : ℝ))) :=
    i0.indicator measurableSet_Ici
  have i3 : Integrable (fun _ : ℝ => R / η * (1 : ℝ)) (μ.restrict (Ioi (0 : ℝ))) :=
    i0.const_mul _
  have em : ∫ _ in Ioi (0 : ℝ), (1 : ℝ) ∂μ = (μ (Ioi (0 : ℝ))).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have e2 : ∫ γ in Ioi (0 : ℝ), (Ici R).indicator (fun _ : ℝ => (1 : ℝ)) γ ∂μ =
      (μ (Ici R)).toReal := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Ici,
      inter_eq_left.2 (fun γ (hγ : γ ∈ Ici R) => (hR.trans_le hγ : γ ∈ Ioi (0 : ℝ)))]
    rfl
  have hle : ∫ γ in Ioi (0 : ℝ), ((1 : ℝ) - η / (η + γ)) ∂μ ≤
      ∫ γ in Ioi (0 : ℝ), (R / η * (1 : ℝ) + (Ici R).indicator (fun _ : ℝ => (1 : ℝ)) γ) ∂μ := by
    refine setIntegral_mono_on (i0.sub i1) (i3.add i2) measurableSet_Ioi fun γ hγ => ?_
    have hγ' : 0 < γ := hγ
    have hpos : 0 < η + γ := by linarith
    have e : (1 : ℝ) - η / (η + γ) = γ / (η + γ) := by
      rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    rw [e, mul_one]
    by_cases h : γ ∈ Ici R
    · rw [indicator_of_mem h]
      have h1 : γ / (η + γ) ≤ 1 := (div_le_one hpos).2 (by linarith)
      have h2 : 0 ≤ R / η := by positivity
      linarith
    · rw [indicator_of_notMem h, add_zero]
      have h1 : γ ≤ R := (not_le.1 h).le
      exact div_le_div₀ hR.le h1 hη (by linarith)
  rw [integral_sub i0 i1, integral_add i3 i2, integral_const_mul, em, e2] at hle
  exact hle

private lemma lo_U_meas (V : ViscoelasticProfile) (hKV0 : ∀ z : ℝ, V.η_KV z = 0) :
    AEStronglyMeasurable (unrelaxedModulus V) (volume.restrict (Icc (0 : ℝ) V.H)) := by
  refine AEMeasurable.aestronglyMeasurable ?_
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
    (f := fun (n : ℕ) (z : ℝ) => loM V ((n : ℝ) + 1) z)
    (fun n => (lo_M_real_meas V (by positivity)).aemeasurable) ?_
  filter_upwards [V.hν_bound] with z hz
  have hfin : IsFiniteMeasure ((V.ν z).restrict (Ioi (0 : ℝ))) :=
    isFiniteMeasure_restrict.2 hz.2
  have hT : Tendsto (fun n : ℕ => ∫ γ in Ioi (0 : ℝ), ((n : ℝ) + 1) / ((n : ℝ) + 1 + γ) ∂(V.ν z))
      atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (1 : ℝ) ∂(V.ν z))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (measurable_const.div
        (measurable_const.add measurable_id)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
      have hγ' : 0 < γ := hγ
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      show ‖((n : ℝ) + 1) / ((n : ℝ) + 1 + γ)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).2 (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
      have hγ' : 0 < γ := hγ
      have t0 : Tendsto (fun n : ℕ => (n : ℝ) + 1 + γ) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have t1 : Tendsto (fun n : ℕ => γ / ((n : ℝ) + 1 + γ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop t0
      have t2 := t1.const_sub 1
      rw [sub_zero] at t2
      refine t2.congr fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 + γ := by positivity
      rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']
      ring
  have em : ∫ _ in Ioi (0 : ℝ), (1 : ℝ) ∂(V.ν z) = (V.ν z (Ioi (0 : ℝ))).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [em] at hT
  refine (hT.const_add (V.M_R z)).congr fun n => ?_
  unfold loM
  rw [hKV0 z, zero_mul, add_zero]

/-- The elementary bounds behind the unrelaxed limit at one depth. -/
private lemma lo_alg {η κ ρ ρ₀ ρm r rm m U U₀ Mm C : ℝ} (hη : 1 ≤ η) (hρ₀ : 0 < ρ₀)
    (hρm : 0 < ρm) (hU₀ : 0 < U₀) (hMm : 0 < Mm) (hκ2 : κ ^ 2 = 1 / U₀ * ρ₀)
    (h1 : ρm ≤ ρ) (h2 : 0 ≤ r) (h3 : r ≤ rm) (h4 : Mm ≤ m) (h5 : m ≤ U)
    (c1 : κ ^ 2 / (ρm * ρ₀) ≤ C) (c2 : 1 / (Mm * U₀) ≤ C) (c3 : κ ^ 2 ≤ C) (c4 : 1 ≤ C)
    (c5 : rm ≤ C) :
    (κ * η) ^ 2 / (η * ρ + r) + η / m ≤
      η * (2 * (1 / U₀) + C * (|ρ - ρ₀| + |U - U₀| + ((U - m) + 1 / η))) ∧
    (κ * η) ^ 2 / (η / m) + (η * ρ + r) ≤
      η * (2 * ρ₀ + C * (|ρ - ρ₀| + |U - U₀| + ((U - m) + 1 / η))) := by
  have hη0 : 0 < η := by linarith
  have hρ : 0 < ρ := hρm.trans_le h1
  have hm : 0 < m := hMm.trans_le h4
  have x1 := abs_nonneg (ρ - ρ₀)
  have x2 := abs_nonneg (U - U₀)
  have x3 : 0 ≤ U - m := by linarith
  have x4 : 0 ≤ 1 / η := by positivity
  have hC : 0 ≤ C := by linarith
  have k2 := sq_nonneg κ
  have e1 : η * (1 / η) = 1 := mul_one_div_cancel hη0.ne'
  constructor
  · have a1 : (κ * η) ^ 2 / (η * ρ + r) ≤ η * (κ ^ 2 * (1 / ρ)) := by
      refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hη0 hρ)
        (by linarith : η * ρ ≤ η * ρ + r)).trans (le_of_eq ?_)
      field_simp
    have a2 := mul_le_mul_of_nonneg_left (dm_alg_inv hρm h1 hρ₀) k2
    have a3 : κ ^ 2 * (1 / ρ₀ + |ρ - ρ₀| / (ρm * ρ₀)) =
        1 / U₀ + κ ^ 2 / (ρm * ρ₀) * |ρ - ρ₀| := by
      have : κ ^ 2 * (1 / ρ₀) = 1 / U₀ := by
        rw [hκ2]
        field_simp
      rw [mul_add, this]
      ring
    rw [a3] at a2
    have a4 := dm_alg_inv hMm h4 hU₀
    have a5 : |m - U₀| ≤ |U - U₀| + (U - m) := by
      rw [abs_le]
      have h6 := neg_abs_le (U - U₀)
      have h7 := le_abs_self (U - U₀)
      constructor <;> linarith
    have a6 : |m - U₀| / (Mm * U₀) ≤ 1 / (Mm * U₀) * (|U - U₀| + (U - m)) := by
      have h6 : 0 ≤ 1 / (Mm * U₀) := by positivity
      have h7 := mul_le_mul_of_nonneg_left a5 h6
      refine (le_of_eq ?_).trans h7
      ring
    have a7 := dm_alg_sum c1 c2 c2 hC x1 x2 x3 x4
    have a8 : η / m = η * (1 / m) := by ring
    have a9 : κ ^ 2 * (1 / ρ) + 1 / m ≤
        2 * (1 / U₀) + C * (|ρ - ρ₀| + |U - U₀| + ((U - m) + 1 / η)) := by
      linarith
    have a10 := mul_le_mul_of_nonneg_left a9 hη0.le
    rw [a8]
    linarith
  · have a1 : (κ * η) ^ 2 / (η / m) = η * (κ ^ 2 * m) := by
      field_simp
    have a2 : m ≤ U₀ + |U - U₀| := by linarith [le_abs_self (U - U₀)]
    have a3 := mul_le_mul_of_nonneg_left a2 k2
    have a4 : κ ^ 2 * U₀ = ρ₀ := by
      rw [hκ2]
      field_simp
    rw [mul_add, a4] at a3
    have a5 : ρ ≤ ρ₀ + |ρ - ρ₀| := by linarith [le_abs_self (ρ - ρ₀)]
    have a6 : r ≤ η * (rm * (1 / η)) := by
      have : η * (rm * (1 / η)) = rm := by
        calc η * (rm * (1 / η)) = rm * (η * (1 / η)) := by ring
          _ = rm := by rw [e1, mul_one]
      linarith
    have a7 := dm_alg_sum c4 c3 hC c5 x1 x2 x3 x4
    have a8 : κ ^ 2 * m + ρ + rm * (1 / η) ≤
        2 * ρ₀ + C * (|ρ - ρ₀| + |U - U₀| + ((U - m) + 1 / η)) := by
      linarith
    have a9 := mul_le_mul_of_nonneg_left a8 hη0.le
    rw [a1]
    linarith

private lemma lo_unrelaxed (V : ViscoelasticProfile) (hKV0 : ∀ z : ℝ, V.η_KV z = 0)
    {U₀ ρ₀ : ℝ} (hU₀ : 0 < U₀) (hρ₀ : 0 < ρ₀)
    (hLU : HasRightLebesgueLimit (unrelaxedModulus V) 0 U₀)
    (hLρ : HasRightLebesgueLimit V.ρ 0 ρ₀) (htight : IsUniformlyTightNearZero V) :
    Tendsto (fun η : ℝ => dmR V.Z_b V.H (fun z => η / loM V η z)
      (fun z => η * V.ρ z + V.r z)) atTop (𝓝 (1 / U₀ / (Real.sqrt (ρ₀ * U₀) / U₀))) := by
  obtain ⟨δ, hδ, -, ht⟩ := htight
  have hm := V.hM_min
  have hρm := V.hρ_min
  have hν0 := V.hν_mass_nonneg
  have hS : 0 < Real.sqrt (ρ₀ * U₀) := Real.sqrt_pos.2 (mul_pos hρ₀ hU₀)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = Real.sqrt (ρ₀ * U₀) / U₀ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos hS hU₀
  have hκ2 : κ ^ 2 = 1 / U₀ * ρ₀ := by
    rw [hκdef, div_pow, Real.sq_sqrt (mul_pos hρ₀ hU₀).le]
    field_simp
  rw [← hκdef]
  have hbU : ∀ η : ℝ, 0 < η → ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) V.H),
      V.M_min ≤ loM V η z ∧ loM V η z ≤ unrelaxedModulus V z ∧
      unrelaxedModulus V z - loM V η z ≤ V.ν_mass_max ∧
      0 ≤ unrelaxedModulus V z ∧ unrelaxedModulus V z ≤ |V.M_max| + V.ν_mass_max := by
    intro η hη
    filter_upwards [lo_M_bounds V hη, V.hν_bound, V.hMR_bounds] with z h1 h2 h3
    have h4 := h1.2.2.2
    rw [hKV0 z, zero_mul, add_zero] at h4
    have h5 : V.M_min ≤ loM V η z := h1.1.trans h1.2.1
    have h6 : unrelaxedModulus V z = V.M_R z + (V.ν z (Ioi (0 : ℝ))).toReal := rfl
    have h7 := le_abs_self V.M_max
    exact ⟨h5, h4, by linarith [h1.2.1, h2.1], by linarith, by linarith [h2.1, h3.2]⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = |V.ρ_max| + ρ₀ + (|V.M_max| + V.ν_mass_max + U₀) := ⟨_, rfl⟩
  have b1 := abs_nonneg V.ρ_max
  have b2 := abs_nonneg V.M_max
  have b3 := abs_nonneg V.r_max
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = κ ^ 2 / (V.ρ_min * ρ₀) + 1 / (V.M_min * U₀) + κ ^ 2 + 1 +
      |V.r_max| := ⟨_, rfl⟩
  have d1 : 0 ≤ κ ^ 2 / (V.ρ_min * ρ₀) := by positivity
  have d2 : 0 ≤ 1 / (V.M_min * U₀) := by positivity
  have d3 := sq_nonneg κ
  refine dm_wide_lebesgue (B := B) (δ := δ) (C := C) (P₀ := 1 / U₀) (Q₀ := ρ₀) V.hH V.hZb hκ hκ2
    (by rw [hBdef]; linarith) hδ
    (p := fun η z => η / loM V η z) (q := fun η z => η * V.ρ z + V.r z)
    (φ₁ := fun z => |V.ρ z - ρ₀|) (φ₂ := fun z => |unrelaxedModulus V z - U₀|)
    (φ₃ := fun η z => unrelaxedModulus V z - loM V η z)
    (fun η hη => lo_real V hη) ?_ ?_ ?_ ?_ ?_ ?_ hLρ hLU ?_ ?_
  · have h : AEStronglyMeasurable (fun z => V.ρ z - ρ₀) (volume.restrict (Icc (0 : ℝ) V.H)) :=
      (V.hρ_meas.sub_const ρ₀).aestronglyMeasurable
    exact h.norm
  · have h : AEStronglyMeasurable (fun z => unrelaxedModulus V z - U₀)
      (volume.restrict (Icc (0 : ℝ) V.H)) := (lo_U_meas V hKV0).sub aestronglyMeasurable_const
    exact h.norm
  · intro η hη
    exact (lo_U_meas V hKV0).sub (lo_M_real_meas V hη.le).aestronglyMeasurable
  · filter_upwards [V.hρ_bounds] with z h1
    refine ⟨abs_nonneg _, ?_⟩
    have h2 := le_abs_self V.ρ_max
    rw [hBdef, abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · filter_upwards [hbU 1 one_pos] with z h1
    refine ⟨abs_nonneg _, ?_⟩
    rw [hBdef, abs_le]
    constructor <;> linarith [h1.2.2.2.1, h1.2.2.2.2]
  · intro η hη
    filter_upwards [hbU η hη] with z h1
    refine ⟨sub_nonneg.2 h1.2.1, ?_⟩
    rw [hBdef]
    linarith [h1.2.2.1]
  · intro ε hε
    obtain ⟨R, hR, hν⟩ := ht (ε / 2) (half_pos hε)
    have hν' : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) V.H),
        z ∈ Ioo (0 : ℝ) δ → (V.ν z (Ici R)).toReal ≤ ε / 2 :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hν)
    have hsm : Tendsto (fun η : ℝ => R * V.ν_mass_max / η) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [hsm.eventually_lt_const (half_pos hε), eventually_gt_atTop (0 : ℝ)]
      with η h1 hη
    filter_upwards [hν', dm_ae_Ioo, V.hν_bound] with z h2 h3 h4 h5
    have h6 := h2 ⟨h3.1, h5⟩
    have h7 := lo_tail h4.2 hη hR
    have h8 : R / η * (V.ν z (Ioi (0 : ℝ))).toReal ≤ R * V.ν_mass_max / η := by
      have h9 : 0 ≤ R / η := by positivity
      refine (mul_le_mul_of_nonneg_left h4.1 h9).trans (le_of_eq ?_)
      ring
    show V.M_R z + (V.ν z (Ioi (0 : ℝ))).toReal -
      (V.M_R z + V.η_KV z * η + ∫ γ in Ioi (0 : ℝ), η / (η + γ) ∂(V.ν z)) ≤ ε
    rw [hKV0 z, zero_mul, add_zero]
    linarith
  · intro η h1
    have hη : 0 < η := by linarith
    filter_upwards [hbU η hη, V.hρ_bounds, V.hr_bounds] with z h2 h3 h4
    have h5 := h4.2.trans (le_abs_self V.r_max)
    exact lo_alg h1 hρ₀ hρm hU₀ hm hκ2 h3.1 h4.1 h5 h2.1 h2.2.1
      (by rw [hCdef]; linarith) (by rw [hCdef]; linarith) (by rw [hCdef]; linarith)
      (by rw [hCdef]; linarith) (by rw [hCdef]; linarith)

/-! ### The shallow-water friction family -/

private noncomputable def frP (W : ShallowWaterFrictionProfile) (s : ℂ) (x : ℝ) : ℂ :=
  (s + (W.r x : ℂ)) / ((W.g * W.b x * W.h x : ℝ) : ℂ)

private noncomputable def frQ (W : ShallowWaterFrictionProfile) (s : ℂ) (x : ℝ) : ℂ :=
  s * (W.b x : ℂ)

private lemma fr_Z_pos (W : ShallowWaterFrictionProfile) : 0 < frictionOceanZ W :=
  mul_pos (W.hb_min.trans_le W.hb₀.1)
    (Real.sqrt_pos.2 (mul_pos W.hg (W.hh_min.trans_le W.hh₀.1)))

private lemma fr_bounds (W : ShallowWaterFrictionProfile) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) W.L),
      (W.h_min ≤ W.h x ∧ W.h x ≤ W.h_max) ∧ (W.b_min ≤ W.b x ∧ W.b x ≤ W.b_max) ∧
      (0 ≤ W.r x ∧ W.r x ≤ W.r_max) ∧
      W.g * W.b_min * W.h_min ≤ W.g * W.b x * W.h x := by
  have h1 := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Ici_self : Icc (0 : ℝ) W.L ⊆ Ici 0) W.hh_bounds
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Ici_self : Icc (0 : ℝ) W.L ⊆ Ici 0) W.hb_bounds
  have hg := W.hg
  have hb := W.hb_min
  have hh := W.hh_min
  filter_upwards [h1, h2, W.hr_bounds] with x a1 a2 a3
  refine ⟨a1, a2, a3, ?_⟩
  have a4 : 0 < W.b x := hb.trans_le a2.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left a2.1 hg.le) a1.1 hh.le (mul_pos hg a4).le

private lemma fr_c_meas (W : ShallowWaterFrictionProfile) :
    Measurable fun x => W.g * W.b x * W.h x := (W.hb_meas.const_mul W.g).mul W.hh_meas
private lemma fr_fam (W : ShallowWaterFrictionProfile) : DmFam W.L (frP W) (frQ W) := by
  have hm : 0 < W.g * W.b_min * W.h_min := mul_pos (mul_pos W.hg W.hb_min) W.hh_min
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = W.g * W.b_min * W.h_min := ⟨_, rfl⟩
  rw [← hmdef] at hm
  refine ⟨fun s _ => (measurable_const.add (Complex.measurable_ofReal.comp W.hr_meas)).div
      (Complex.measurable_ofReal.comp (fr_c_meas W)),
    fun s _ => (Complex.measurable_ofReal.comp W.hb_meas).const_mul s,
    (1 + |W.r_max|) / m + |W.b_max|, by positivity, ?_⟩
  filter_upwards [fr_bounds W] with x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  rw [← hmdef] at h4
  have hc : 0 < W.g * W.b x * W.h x := hm.trans_le h4
  have hb0 : 0 ≤ W.b x := W.hb_min.le.trans h2.1
  refine ⟨⟨(continuousOn_id.add continuousOn_const).div_const _,
    continuousOn_id.mul continuousOn_const,
    (differentiableOn_id.fun_add (differentiableOn_const _)).div_const _,
    differentiableOn_id.mul_const _⟩, ?_⟩
  intro s hs
  have hn := norm_nonneg s
  have a2 := abs_nonneg W.r_max
  have a3 := abs_nonneg W.b_max
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold frP
    have h5 : ‖s + (W.r x : ℂ)‖ ≤ (1 + |W.r_max|) * (1 + ‖s‖) := by
      have h6 : ‖(W.r x : ℂ)‖ ≤ |W.r_max| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3.1]
        exact h3.2.trans (le_abs_self _)
      refine (norm_add_le _ _).trans ?_
      nlinarith [mul_nonneg a2 hn]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have h7 : 0 ≤ |W.b_max| * (1 + ‖s‖) := by positivity
    calc ‖s + (W.r x : ℂ)‖ / (W.g * W.b x * W.h x)
        ≤ ‖s + (W.r x : ℂ)‖ / m := div_le_div_of_nonneg_left (norm_nonneg _) hm h4
      _ ≤ (1 + |W.r_max|) * (1 + ‖s‖) / m := div_le_div_of_nonneg_right h5 hm.le
      _ = (1 + |W.r_max|) / m * (1 + ‖s‖) := by ring
      _ ≤ ((1 + |W.r_max|) / m + |W.b_max|) * (1 + ‖s‖) := by linarith
  · unfold frQ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
    have h5 := mul_le_mul_of_nonneg_left (h2.2.trans (le_abs_self _)) hn
    have h6 : 0 ≤ (1 + |W.r_max|) / m * (1 + ‖s‖) := by positivity
    nlinarith
  · unfold frP
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]
    exact div_nonneg (add_nonneg hs h3.1) hc.le
  · unfold frQ
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hs hb0
  · unfold frP
    rw [map_div₀, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
  · unfold frQ
    rw [map_mul, Complex.conj_ofReal]

private lemma fr_real (W : ShallowWaterFrictionProfile) {η : ℝ} (hη : 0 < η) :
    DmReal W.L (fun x => (η + W.r x) / (W.g * W.b x * W.h x)) (fun x => η * W.b x) := by
  have hm : 0 < W.g * W.b_min * W.h_min := mul_pos (mul_pos W.hg W.hb_min) W.hh_min
  refine ⟨(measurable_const.add W.hr_meas).div (fr_c_meas W), W.hb_meas.const_mul η,
    ⟨(η + |W.r_max|) / (W.g * W.b_min * W.h_min) + η * |W.b_max|, by positivity, ?_⟩, ?_⟩
  · filter_upwards [fr_bounds W] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have hc : 0 < W.g * W.b x * W.h x := hm.trans_le h4
    have hb0 : 0 ≤ W.b x := W.hb_min.le.trans h2.1
    have hn : 0 ≤ η + W.r x := add_nonneg hη.le h3.1
    have a1 : 0 ≤ (η + |W.r_max|) / (W.g * W.b_min * W.h_min) := by positivity
    have a2 : 0 ≤ η * |W.b_max| := by positivity
    constructor
    · rw [abs_of_nonneg (div_nonneg hn hc.le)]
      have h5 := div_le_div_of_nonneg_left hn hm h4
      have h6 : (η + W.r x) / (W.g * W.b_min * W.h_min) ≤
          (η + |W.r_max|) / (W.g * W.b_min * W.h_min) :=
        div_le_div_of_nonneg_right (by linarith [h3.2, le_abs_self W.r_max]) hm.le
      linarith
    · rw [abs_of_nonneg (mul_nonneg hη.le hb0)]
      have h5 := mul_le_mul_of_nonneg_left (h2.2.trans (le_abs_self _)) hη.le
      linarith
  · filter_upwards [fr_bounds W] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact ⟨div_pos (add_pos_of_pos_of_nonneg hη h3.1) (hm.trans_le h4),
      mul_pos hη (W.hb_min.trans_le h2.1)⟩

private lemma fr_Y_real (W : ShallowWaterFrictionProfile) (η : ℝ) :
    (dmY (frictionOceanZ W) W.L (frP W (η : ℂ)) (frQ W (η : ℂ))).re =
      dmR (frictionOceanZ W) W.L (fun x => (η + W.r x) / (W.g * W.b x * W.h x))
        (fun x => η * W.b x) := by
  have e1 : frP W (η : ℂ) = fun x => (((η + W.r x) / (W.g * W.b x * W.h x) : ℝ) : ℂ) := by
    funext x
    unfold frP
    rw [Complex.ofReal_div, Complex.ofReal_add]
  have e2 : frQ W (η : ℂ) = fun x => ((η * W.b x : ℝ) : ℂ) := by
    funext x
    unfold frQ
    rw [Complex.ofReal_mul]
  rw [e1, e2]
  rfl

private lemma fr_mob (W : ShallowWaterFrictionProfile) (s : ℂ) :
    frictionMobility W s = dmY (frictionOceanZ W) W.L (frP W s) (frQ W s) := rfl

private lemma fr_diss (W : ShallowWaterFrictionProfile) (ω : ℝ) :
    frictionDissipation W ω = dmJ (frictionOceanZ W) W.L
      (frP W (-Complex.I * (ω : ℂ))) (frQ W (-Complex.I * (ω : ℂ))) := by
  have e1 : ∀ x : ℝ, W.r x / (W.g * W.b x * W.h x) = (frP W (-Complex.I * (ω : ℂ)) x).re := by
    intro x
    unfold frP
    rw [Complex.div_ofReal_re, Complex.add_re, dm_sre, Complex.ofReal_re, zero_add]
  have e2 : ∀ x : ℝ, (frQ W (-Complex.I * (ω : ℂ)) x).re = 0 := by
    intro x
    unfold frQ
    rw [Complex.mul_re, dm_sre, Complex.ofReal_im]
    ring
  unfold dmJ
  show (∫ x in (0 : ℝ)..W.L, (W.r x / (W.g * W.b x * W.h x)) *
    ‖frictionForcedQ W (-Complex.I * (ω : ℂ)) x‖ ^ 2) = _
  refine intervalIntegral.integral_congr fun x _ => ?_
  show (W.r x / (W.g * W.b x * W.h x)) * ‖frictionForcedQ W (-Complex.I * (ω : ℂ)) x‖ ^ 2 =
    (frP W (-Complex.I * (ω : ℂ)) x).re * ‖frictionForcedQ W (-Complex.I * (ω : ℂ)) x‖ ^ 2 +
    (frQ W (-Complex.I * (ω : ℂ)) x).re *
      ‖dmV (frictionOceanZ W) W.L (frP W (-Complex.I * (ω : ℂ)))
        (frQ W (-Complex.I * (ω : ℂ))) x‖ ^ 2
  rw [← e1 x, e2 x, zero_mul, add_zero]

private lemma fr_slope (W : ShallowWaterFrictionProfile) :
    Tendsto (fun η : ℝ =>
      (dmY (frictionOceanZ W) W.L (frP W (η : ℂ)) (frQ W (η : ℂ))).re / η) atTop (𝓝 0) := by
  have hm : 0 < W.g * W.b_min * W.h_min := mul_pos (mul_pos W.hg W.hb_min) W.hh_min
  simp only [fr_Y_real]
  refine dm_slope (y := fun η => dmR (frictionOceanZ W) W.L
      (fun x => (η + W.r x) / (W.g * W.b x * W.h x)) (fun x => η * W.b x))
    (fun η hη => dm_R_nonneg W.hL (fr_Z_pos W) (fr_real W hη))
    (dm_bdd (c₁ := (1 + |W.r_max|) / (W.g * W.b_min * W.h_min)) (c₂ := W.b_min)
      W.hL (fr_Z_pos W) (by positivity) W.hb_min
      (p := fun η x => (η + W.r x) / (W.g * W.b x * W.h x)) (q := fun η x => η * W.b x)
      (fun η hη => fr_real W hη) ?_)
  intro η h1
  have hη : 0 < η := by linarith
  filter_upwards [fr_bounds W] with x hx
  obtain ⟨-, h2, h3, h4⟩ := hx
  constructor
  · have h5 := div_le_div_of_nonneg_left (add_nonneg hη.le h3.1) hm h4
    have h6 : η + W.r x ≤ (1 + |W.r_max|) * η := by
      have h7 := h3.2.trans (le_abs_self W.r_max)
      have h8 := mul_le_mul_of_nonneg_left h1 (abs_nonneg W.r_max)
      linarith
    refine h5.trans ((div_le_div_of_nonneg_right h6 hm.le).trans (le_of_eq ?_))
    ring
  · have h5 := mul_le_mul_of_nonneg_left h2.1 hη.le
    linarith

private lemma fr_mono (W W₀ : ShallowWaterFrictionProfile)
    (hsame : W₀.toShallowWaterProfile = W.toShallowWaterProfile)
    (hr0 : ∀ x : ℝ, W₀.r x = 0) {η : ℝ} (hη : 0 < η) :
    (frictionMobility W₀ (η : ℂ)).re ≤ (frictionMobility W (η : ℂ)).re := by
  rw [fr_mob, fr_mob, fr_Y_real, fr_Y_real]
  have hc0 := fr_real W₀ hη
  have hc := fr_real W hη
  have hb := fr_bounds W
  have hm : 0 < W.g * W.b_min * W.h_min := mul_pos (mul_pos W.hg W.hb_min) W.hh_min
  have eZ : frictionOceanZ W₀ = frictionOceanZ W := by
    unfold frictionOceanZ
    rw [hsame]
  have ep : (fun x => (η + W₀.r x) / (W₀.g * W₀.b x * W₀.h x)) =
      fun x => η / (W.g * W.b x * W.h x) := by
    funext x
    rw [hr0 x, add_zero, hsame]
  have eq : (fun x => η * W₀.b x) = fun x => η * W.b x := by
    rw [hsame]
  rw [ep, eq, hsame] at hc0
  rw [ep, eq, eZ, hsame]
  refine dm_mono W.hL (fr_Z_pos W) hc0 hc ?_
  filter_upwards [hb] with x hx
  exact ⟨div_le_div_of_nonneg_right (by linarith [hx.2.2.1.1]) (hm.trans_le hx.2.2.2).le, le_rfl⟩

/-- The elementary bounds behind the wide-band friction limit at one point. -/
private lemma fr_alg {η κ g b b₀ bm h h₀ hm hM r rm C : ℝ} (hη : 1 ≤ η) (hg : 0 < g)
    (hb₀ : 0 < b₀) (hbm : 0 < bm) (hh₀ : 0 < h₀) (hhm : 0 < hm)
    (hκ2 : κ ^ 2 = 1 / (g * b₀ * h₀) * b₀) (h1 : bm ≤ b) (h2 : hm ≤ h) (h3 : h ≤ hM)
    (h4 : 0 ≤ r) (h5 : r ≤ rm) (hrm : 0 ≤ rm)
    (c1 : κ ^ 2 / (bm * b₀) + g * hM / (g * bm * hm * (g * b₀ * h₀)) ≤ C)
    (c2 : g * b₀ / (g * bm * hm * (g * b₀ * h₀)) ≤ C) (c3 : rm / (g * bm * hm) ≤ C)
    (c4 : κ ^ 2 * (g * hM) + 1 ≤ C) (c5 : κ ^ 2 * (g * b₀) ≤ C) :
    (κ * η) ^ 2 / (η * b) + (η + r) / (g * b * h) ≤
      η * (2 * (1 / (g * b₀ * h₀)) + C * (|b - b₀| + |h - h₀| + (0 + 1 / η))) ∧
    (κ * η) ^ 2 / ((η + r) / (g * b * h)) + η * b ≤
      η * (2 * b₀ + C * (|b - b₀| + |h - h₀| + (0 + 1 / η))) := by
  have hη0 : 0 < η := by linarith
  have hb : 0 < b := hbm.trans_le h1
  have hh : 0 < h := hhm.trans_le h2
  have hhM : 0 < hM := hh.trans_le h3
  have hc : 0 < g * b * h := by positivity
  have hc₀ : 0 < g * b₀ * h₀ := by positivity
  have hcm : 0 < g * bm * hm := by positivity
  have hcle : g * bm * hm ≤ g * b * h :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hg.le) h2 hhm.le (mul_pos hg hb).le
  have x1 := abs_nonneg (b - b₀)
  have x2 := abs_nonneg (h - h₀)
  have x4 : 0 ≤ 1 / η := by positivity
  have k2 := sq_nonneg κ
  have hC : 0 ≤ C := by
    have : 0 ≤ rm / (g * bm * hm) := by positivity
    linarith
  have e1 : η * (1 / η) = 1 := mul_one_div_cancel hη0.ne'
  have hdiff : |g * b * h - g * b₀ * h₀| ≤ g * hM * |b - b₀| + g * b₀ * |h - h₀| := by
    have e2 : g * b * h - g * b₀ * h₀ = g * h * (b - b₀) + g * b₀ * (h - h₀) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (g * h) (b - b₀), abs_mul (g * b₀) (h - h₀), abs_of_pos (mul_pos hg hh),
      abs_of_pos (mul_pos hg hb₀)]
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hg.le) x1
    linarith
  constructor
  · have a1 : (κ * η) ^ 2 / (η * b) = η * (κ ^ 2 * (1 / b)) := by field_simp
    have a2 := mul_le_mul_of_nonneg_left (dm_alg_inv hbm h1 hb₀) k2
    have a3 : κ ^ 2 * (1 / b₀ + |b - b₀| / (bm * b₀)) =
        1 / (g * b₀ * h₀) + κ ^ 2 / (bm * b₀) * |b - b₀| := by
      have : κ ^ 2 * (1 / b₀) = 1 / (g * b₀ * h₀) := by
        rw [hκ2, mul_assoc, mul_one_div_cancel hb₀.ne', mul_one]
      rw [mul_add, this]
      ring
    rw [a3] at a2
    have a4 := dm_alg_inv hcm hcle hc₀
    have hd : 0 < g * bm * hm * (g * b₀ * h₀) := mul_pos hcm hc₀
    have a5 : |g * b * h - g * b₀ * h₀| / (g * bm * hm * (g * b₀ * h₀)) ≤
        g * hM / (g * bm * hm * (g * b₀ * h₀)) * |b - b₀| +
        g * b₀ / (g * bm * hm * (g * b₀ * h₀)) * |h - h₀| := by
      refine (div_le_div_of_nonneg_right hdiff hd.le).trans (le_of_eq ?_)
      ring
    have a6 : (η + r) / (g * b * h) ≤
        η * (1 / (g * b * h) + rm / (g * bm * hm) * (1 / η)) := by
      have h6 : r / (g * b * h) ≤ rm / (g * bm * hm) :=
        (div_le_div_of_nonneg_right h5 hc.le).trans (div_le_div_of_nonneg_left hrm hcm hcle)
      have h7 : η * (1 / (g * b * h) + rm / (g * bm * hm) * (1 / η)) =
          η / (g * b * h) + rm / (g * bm * hm) := by
        linear_combination (rm / (g * bm * hm)) * e1
      rw [h7, add_div]
      linarith
    have a7 := dm_alg_sum c1 c2 hC c3 x1 x2 (le_refl (0 : ℝ)) x4
    have a8 : κ ^ 2 * (1 / b) + (1 / (g * b * h) + rm / (g * bm * hm) * (1 / η)) ≤
        2 * (1 / (g * b₀ * h₀)) + C * (|b - b₀| + |h - h₀| + (0 + 1 / η)) := by
      linarith
    have a9 := mul_le_mul_of_nonneg_left a8 hη0.le
    rw [a1]
    linarith
  · have hr : 0 < η + r := by linarith
    have a1 : (κ * η) ^ 2 / ((η + r) / (g * b * h)) ≤ η * (κ ^ 2 * (g * b * h)) := by
      have h6 : η / (g * b * h) ≤ (η + r) / (g * b * h) :=
        div_le_div_of_nonneg_right (by linarith) hc.le
      refine (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos hη0 hc) h6).trans (le_of_eq ?_)
      field_simp
    have a2 : g * b * h ≤ g * b₀ * h₀ + (g * hM * |b - b₀| + g * b₀ * |h - h₀|) := by
      linarith [le_abs_self (g * b * h - g * b₀ * h₀)]
    have a3 := mul_le_mul_of_nonneg_left a2 k2
    have a4 : κ ^ 2 * (g * b₀ * h₀) = b₀ := by
      rw [hκ2]
      field_simp
    rw [mul_add, a4] at a3
    have a5 : b ≤ b₀ + |b - b₀| := by linarith [le_abs_self (b - b₀)]
    have a7 := dm_alg_sum c4 c5 hC hC x1 x2 (le_refl (0 : ℝ)) x4
    have x5 := mul_nonneg hC x4
    have a7' := dm_alg_sum c4 c5 hC hC x1 x2 (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    have a8 : κ ^ 2 * (g * b * h) + b ≤
        2 * b₀ + C * (|b - b₀| + |h - h₀| + (0 + 1 / η)) := by
      nlinarith
    have a9 := mul_le_mul_of_nonneg_left a8 hη0.le
    linarith

private lemma fr_wide (W : ShallowWaterFrictionProfile) {h₀ b₀ : ℝ} (hh₀ : 0 < h₀)
    (hb₀ : 0 < b₀) (hLh : HasRightLebesgueLimit W.h 0 h₀)
    (hLb : HasRightLebesgueLimit W.b 0 b₀) :
    Tendsto (fun η : ℝ => dmR (frictionOceanZ W) W.L
      (fun x => (η + W.r x) / (W.g * W.b x * W.h x)) (fun x => η * W.b x)) atTop
      (𝓝 (1 / (W.g * b₀ * h₀) / (1 / Real.sqrt (W.g * h₀)))) := by
  have hg := W.hg
  have hbm := W.hb_min
  have hhm := W.hh_min
  have hhM : 0 < W.h_max := hhm.trans_le (W.hh₀.1.trans W.hh₀.2)
  have hbM : 0 < W.b_max := hbm.trans_le (W.hb₀.1.trans W.hb₀.2)
  have hS : 0 < Real.sqrt (W.g * h₀) := Real.sqrt_pos.2 (mul_pos hg hh₀)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 / Real.sqrt (W.g * h₀) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact one_div_pos.2 hS
  have hκ2 : κ ^ 2 = 1 / (W.g * b₀ * h₀) * b₀ := by
    rw [hκdef, div_pow, Real.sq_sqrt (mul_pos hg hh₀).le]
    field_simp
  rw [← hκdef]
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = κ ^ 2 / (W.b_min * b₀) +
    W.g * W.h_max / (W.g * W.b_min * W.h_min * (W.g * b₀ * h₀)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c =
    W.g * b₀ / (W.g * W.b_min * W.h_min * (W.g * b₀ * h₀)) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = |W.r_max| / (W.g * W.b_min * W.h_min) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c : ℝ, c = κ ^ 2 * (W.g * W.h_max) + 1 := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ c : ℝ, c = κ ^ 2 * (W.g * b₀) := ⟨_, rfl⟩
  have d1 : 0 ≤ c1 := by rw [hc1]; positivity
  have d2 : 0 ≤ c2 := by rw [hc2]; positivity
  have d3 : 0 ≤ c3 := by rw [hc3]; positivity
  have d4 : 0 ≤ c4 := by rw [hc4]; positivity
  have d5 : 0 ≤ c5 := by rw [hc5]; positivity
  refine dm_wide_lebesgue (B := W.b_max + b₀ + (W.h_max + h₀)) (δ := 1)
    (C := c1 + c2 + c3 + c4 + c5) (P₀ := 1 / (W.g * b₀ * h₀)) (Q₀ := b₀) W.hL (fr_Z_pos W)
    hκ hκ2 (by positivity) one_pos
    (p := fun η x => (η + W.r x) / (W.g * W.b x * W.h x)) (q := fun η x => η * W.b x)
    (φ₁ := fun x => |W.b x - b₀|) (φ₂ := fun x => |W.h x - h₀|) (φ₃ := fun _ _ => 0)
    (fun η hη => fr_real W hη) ?_ ?_ ?_ ?_ ?_ ?_ hLb hLh ?_ ?_
  · have h : AEStronglyMeasurable (fun x => W.b x - b₀) (volume.restrict (Icc (0 : ℝ) W.L)) :=
      (W.hb_meas.sub_const b₀).aestronglyMeasurable
    exact h.norm
  · have h : AEStronglyMeasurable (fun x => W.h x - h₀) (volume.restrict (Icc (0 : ℝ) W.L)) :=
      (W.hh_meas.sub_const h₀).aestronglyMeasurable
    exact h.norm
  · intro η _
    exact aestronglyMeasurable_const
  · filter_upwards [fr_bounds W] with x hx
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hx.2.1.1, hx.2.1.2]
  · filter_upwards [fr_bounds W] with x hx
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    constructor <;> linarith [hx.1.1, hx.1.2]
  · intro η _
    exact Eventually.of_forall fun x => ⟨le_rfl, by positivity⟩
  · intro ε hε
    exact Eventually.of_forall fun η => Eventually.of_forall fun x _ => hε.le
  · intro η h1
    filter_upwards [fr_bounds W] with x hx
    obtain ⟨h2, h3, h4, -⟩ := hx
    exact fr_alg h1 hg hb₀ hbm hh₀ hhm hκ2 h3.1 h2.1 h2.2 h4.1
      (h4.2.trans (le_abs_self W.r_max)) (abs_nonneg _)
      (by rw [← hc1]; linarith) (by rw [← hc2]; linarith) (by rw [← hc3]; linarith)
      (by rw [← hc4]; linarith) (by rw [← hc5]; linarith)

private lemma fr_const (W : ShallowWaterFrictionProfile) {h₀ b₀ : ℝ} (hh₀ : 0 < h₀)
    (hb₀ : 0 < b₀) :
    frictionOceanZ W * (1 / (W.g * b₀ * h₀) / (1 / Real.sqrt (W.g * h₀))) =
      (W.b₀ / b₀) * Real.sqrt (W.h₀ / h₀) := by
  have hg := W.hg
  have hh1 : 0 < W.h₀ := W.hh_min.trans_le W.hh₀.1
  have hp : 0 < W.g * h₀ := mul_pos hg hh₀
  have hS : 0 < Real.sqrt (W.g * h₀) := Real.sqrt_pos.2 hp
  have e1 : W.h₀ / h₀ = (W.g * W.h₀) / (W.g * h₀) := by field_simp
  have e2 : W.g * b₀ * h₀ = b₀ * Real.sqrt (W.g * h₀) ^ 2 := by
    rw [Real.sq_sqrt hp.le]
    ring
  unfold frictionOceanZ
  rw [e1, Real.sqrt_div (mul_pos hg hh1).le, e2]
  field_simp

/-- **Theorem 3 (Finite-bandwidth causal viscoelastic and parallel-drag ceiling):**
For any passive Boltzmann viscoelastic profile `V` and every `η > 0`:
`D(ω) ≥ 0`, `⟨|A_lossy|²⟩_{L,η} = Z_b Re Y_lossy(η) - Z_b ⟨D⟩_{L,η} ≤ Z_b Re Y_lossy(η) ≤ Z_b Re Y_{elastic,M_R}(η)`. -/
theorem theorem_damping_finite_bandwidth (V : ViscoelasticProfile) :
    (∀ ω : ℝ, 0 ≤ lossyDissipation V ω) ∧
    (∀ η : ℝ, 0 < η →
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2)
        (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * lossyDissipation V ω)
        (Ioi (0 : ℝ)) volume ∧
      lorentzAvg η (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) =
        V.Z_b * (lossyMobility V (η : ℂ)).re - V.Z_b * lorentzAvg η (lossyDissipation V) ∧
      lorentzAvg η (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
        V.Z_b * (lossyMobility V (η : ℂ)).re ∧
      V.Z_b * (lossyMobility V (η : ℂ)).re ≤
        V.Z_b * (lossyMobility V.relaxedElastic (η : ℂ)).re) := by
  refine ⟨fun ω => ?_, fun η hη => ?_⟩
  · rw [lo_diss]
    exact (dm_fam_base V.hH V.hZb (lo_fam V)).2.2.2.2.2.1 ω
  · obtain ⟨-, -, h1, h2, h3, h4⟩ :=
      dm_fam_lorentz V.hH V.hZb (lo_fam V) (lo_slope V) hη
    have eJ : lossyDissipation V = fun ω : ℝ =>
        dmJ V.Z_b V.H (loP V (-Complex.I * (ω : ℂ))) (loQ V (-Complex.I * (ω : ℂ))) :=
      funext (lo_diss V)
    rw [eJ]
    exact ⟨h1, h2, h3, h4, mul_le_mul_of_nonneg_left (lo_mono V hη) V.hZb.le⟩

/-- **Theorem 3 (Wide-band unrelaxed cap when `η_KV ≡ 0`):**
If `η_KV = 0`, `M_U` and `ρ` have positive right Lebesgue limits `M_U0, ρ_0` at `z = 0⁺`, and
`ν_z` is uniformly tight near `0`, then
`limsup_{Ω→∞} (1/Ω) ∫_0^Ω |A_lossy(-iω)|² dω ≤ Z_b / √(ρ_0 M_U0)`
(stated equivalently as: for every `ε > 0`, eventually `(1/Ω) ∫_0^Ω |A_lossy|² ≤ Z_b / √(ρ_0 M_U0) + ε`). -/
theorem theorem_damping_wideband_unrelaxed (V : ViscoelasticProfile)
    (hKV_zero : ∀ z : ℝ, V.η_KV z = 0)
    {M_U0 ρ_0 : ℝ} (hMU0 : 0 < M_U0) (hρ0 : 0 < ρ_0)
    (hLeb_MU : HasRightLebesgueLimit (unrelaxedModulus V) 0 M_U0)
    (hLeb_ρ : HasRightLebesgueLimit V.ρ 0 ρ_0)
    (htight : IsUniformlyTightNearZero V) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (Ω : ℝ) in atTop,
        cesaroAvg Ω (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
          V.Z_b / Real.sqrt (ρ_0 * M_U0) + ε := by
  have h := lo_unrelaxed V hKV_zero hMU0 hρ0 hLeb_MU hLeb_ρ htight
  have h1 : Tendsto (fun η : ℝ => (dmY V.Z_b V.H (loP V (η : ℂ)) (loQ V (η : ℂ))).re) atTop
      (𝓝 (1 / M_U0 / (Real.sqrt (ρ_0 * M_U0) / M_U0))) := by
    simp only [lo_Y_real]
    exact h
  have hS : 0 < Real.sqrt (ρ_0 * M_U0) := Real.sqrt_pos.2 (mul_pos hρ0 hMU0)
  have e : V.Z_b * (1 / M_U0 / (Real.sqrt (ρ_0 * M_U0) / M_U0)) =
      V.Z_b / Real.sqrt (ρ_0 * M_U0) := by
    generalize Real.sqrt (ρ_0 * M_U0) = S at hS
    field_simp
  have h2 := dm_fam_cesaro V.hH V.hZb (lo_fam V) h1
  rw [e] at h2
  exact h2

/-- **Theorem 3 (Wide-band Kelvin–Voigt vanishing limit):**
If `η_KV(z) ≥ η₀ > 0` on `[0, δ]` (`0 < δ ≤ H`), then
`lim_{Ω→∞} (1/Ω) ∫_0^Ω |A_lossy(-iω)|² dω = 0`. -/
theorem theorem_damping_wideband_kelvin_voigt (V : ViscoelasticProfile)
    {δ η₀ : ℝ} (hδ : 0 < δ) (hδH : δ ≤ V.H) (hη₀ : 0 < η₀)
    (hKV_pos : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) δ), η₀ ≤ V.η_KV z) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ => (dmY V.Z_b V.H (loP V (η : ℂ)) (loQ V (η : ℂ))).re) atTop
      (𝓝 0) := by
    simp only [lo_Y_real]
    exact lo_kv V hδ hη₀ hKV_pos
  have h2 := dm_fam_cesaro V.hH V.hZb (lo_fam V) h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h2 (ε / 2) (half_pos hε), eventually_gt_atTop (0 : ℝ)] with Ω h3 h4
  have h5 : cesaroAvg Ω (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
      V.Z_b * 0 + ε / 2 := h3
  have h6 : 0 ≤ cesaroAvg Ω (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) := by
    unfold cesaroAvg
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall h4.le fun ω => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h6]
  linarith

/-- **Remark 2 (Shallow-water series bottom friction duality):**
For any shallow-water profile `W` with bounded linear bottom friction `r ≥ 0`:
1. `D_friction(ω) ≥ 0` and `⟨|A_friction|²⟩_{L,η} = Z₀ Y_friction(η) - Z₀ ⟨D_friction⟩_{L,η} ≤ Z₀ Y_friction(η)`.
2. Mobility inequality reverses relative to lossless (`r = 0`): `Y_lossless(η) ≤ Y_friction(η)`.
3. Wide-band cap by Green's law `(b₀ / b_c) √(h₀ / h_c)` whenever `h, b` have positive right
   Lebesgue coastal limits `(h_c, b_c)`. -/
theorem remark_shallow_water_friction (W : ShallowWaterFrictionProfile)
    (W_lossless : ShallowWaterFrictionProfile)
    (hsame : W_lossless.toShallowWaterProfile = W.toShallowWaterProfile)
    (hr0 : ∀ x : ℝ, W_lossless.r x = 0) :
    (∀ ω : ℝ, 0 ≤ frictionDissipation W ω) ∧
    (∀ η : ℝ, 0 < η →
      lorentzAvg η (fun ω => ‖frictionAmp W (-Complex.I * (ω : ℂ))‖ ^ 2) =
        frictionOceanZ W * (frictionMobility W (η : ℂ)).re -
          frictionOceanZ W * lorentzAvg η (frictionDissipation W) ∧
      lorentzAvg η (fun ω => ‖frictionAmp W (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
        frictionOceanZ W * (frictionMobility W (η : ℂ)).re ∧
      (frictionMobility W_lossless (η : ℂ)).re ≤ (frictionMobility W (η : ℂ)).re) ∧
    (∀ (h_c b_c : ℝ), 0 < h_c → 0 < b_c →
      HasRightLebesgueLimit W.h 0 h_c →
      HasRightLebesgueLimit W.b 0 b_c →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ (Ω : ℝ) in atTop,
          cesaroAvg Ω (fun ω => ‖frictionAmp W (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
            (W.b₀ / b_c) * Real.sqrt (W.h₀ / h_c) + ε) := by
  refine ⟨fun ω => ?_, fun η hη => ?_, fun h_c b_c hh hb hLh hLb => ?_⟩
  · rw [fr_diss]
    exact (dm_fam_base W.hL (fr_Z_pos W) (fr_fam W)).2.2.2.2.2.1 ω
  · obtain ⟨-, -, -, -, h3, h4⟩ :=
      dm_fam_lorentz W.hL (fr_Z_pos W) (fr_fam W) (fr_slope W) hη
    have eJ : frictionDissipation W = fun ω : ℝ => dmJ (frictionOceanZ W) W.L
        (frP W (-Complex.I * (ω : ℂ))) (frQ W (-Complex.I * (ω : ℂ))) :=
      funext (fr_diss W)
    rw [eJ]
    exact ⟨h3, h4, fr_mono W W_lossless hsame hr0 hη⟩
  · have h1 : Tendsto (fun η : ℝ =>
        (dmY (frictionOceanZ W) W.L (frP W (η : ℂ)) (frQ W (η : ℂ))).re) atTop
        (𝓝 (1 / (W.g * b_c * h_c) / (1 / Real.sqrt (W.g * h_c)))) := by
      simp only [fr_Y_real]
      exact fr_wide W hh hb hLh hLb
    have h2 := dm_fam_cesaro W.hL (fr_Z_pos W) (fr_fam W) h1
    rw [fr_const W hh hb] at h2
    exact h2

end WaveAmp
