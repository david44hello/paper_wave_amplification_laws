-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Elementary Herglotz–Tauberian and Karamata–Laplace Tauberian Theorems

Proves:
1. One-sided and two-sided Herglotz–Tauberian Cesàro convergence (Theorem 2(a) Steps 2–5),
   using uniform density of rational resolvent kernels `h_c(t) = c / (1 + (c² - 1) t)` in
   `C([0, 1])` via Weierstrass polynomial approximation.
2. Karamata's Tauberian theorem for Laplace transforms of nonnegative Borel measures with power-law
   scaling `t^ρ ∫ e^{-t λ} dμ(λ) → C` (`ρ > 0`), used in Theorem 5(b).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

/-! ### Pointwise algebra -/

private lemma res_point {lam u : ℝ} (hl : 0 < lam) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    |u ^ k - ((-lam) ^ k)⁻¹ *
      ((1 + lam * |u|)⁻¹ - ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j)| ≤ lam := by
  have hlu : 0 ≤ lam * u := mul_nonneg hl.le hu0
  have hd : 0 < 1 + lam * u := by linarith
  have hg : (1 + lam * u) * ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j
      = 1 - (-lam) ^ k * u ^ k := by
    have h := mul_neg_geom_sum (-lam * u) k
    simp only [mul_pow] at h
    linear_combination h
  have hp : (-lam) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hl.ne')
  rw [abs_of_nonneg hu0]
  have h2 : (1 + lam * u)⁻¹ - ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j
      = (-lam) ^ k * u ^ k / (1 + lam * u) := by
    rw [eq_div_iff hd.ne', sub_mul, inv_mul_cancel₀ hd.ne']
    linear_combination -hg
  have e : u ^ k - ((-lam) ^ k)⁻¹ *
      ((1 + lam * u)⁻¹ - ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j)
      = u ^ k * (lam * u) / (1 + lam * u) := by
    rw [h2, mul_div_assoc, inv_mul_cancel_left₀ hp, eq_div_iff hd.ne', sub_mul,
      div_mul_cancel₀ _ hd.ne']
    ring
  have h3 : u ^ k ≤ 1 := pow_le_one₀ hu0 hu1
  have h30 : 0 ≤ u ^ k := pow_nonneg hu0 k
  rw [e, abs_of_nonneg (div_nonneg (mul_nonneg h30 hlu) hd.le), div_le_iff₀ hd]
  have h4 := mul_le_mul_of_nonneg_right h3 hlu
  have h5 : lam * u ≤ lam * 1 := mul_le_mul_of_nonneg_left hu1 hl.le
  have h6 : 0 ≤ lam * (lam * u) := mul_nonneg hl.le hlu
  linarith

private lemma lor_alg {c Ω ω f q lam : ℝ} (hc : 0 < c) (hΩ : 0 < Ω) (h : c ^ 2 = 1 + lam) :
    q * (Ω / (Ω ^ 2 + ω ^ 2) * f) * (1 + lam * |Ω ^ 2 / (Ω ^ 2 + ω ^ 2)|)⁻¹
      = c⁻¹ * (q * (c * Ω / ((c * Ω) ^ 2 + ω ^ 2) * f)) := by
  have hD : 0 < Ω ^ 2 + ω ^ 2 := by positivity
  have hE : 0 < (c * Ω) ^ 2 + ω ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (sq_nonneg Ω) hD.le)]
  have e1 : 1 + lam * (Ω ^ 2 / (Ω ^ 2 + ω ^ 2))
      = ((c * Ω) ^ 2 + ω ^ 2) / (Ω ^ 2 + ω ^ 2) := by
    rw [eq_div_iff hD.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hD.ne', mul_pow, h]
    ring
  rw [e1, inv_div]
  generalize Ω ^ 2 + ω ^ 2 = D at *
  generalize (c * Ω) ^ 2 + ω ^ 2 = E at *
  have h1 := hD.ne'
  have h2 := hE.ne'
  have h3 := hc.ne'
  field_simp

private lemma cut_alg {Ω D f q : ℝ} (hΩ : Ω ≠ 0) (hD : D ≠ 0) :
    q * (Ω / D * f) * (Ω ^ 2 / D)⁻¹ = q * (1 / Ω * f) := by
  rw [inv_div]
  field_simp

private lemma cancel_alg {c E p : ℝ} (hE : E ≠ 0) : c * (E * p) * E⁻¹ = c * p := by
  rw [mul_comm E p, ← mul_assoc, mul_assoc, mul_inv_cancel₀ hE, mul_one]

private lemma gam_alg {C G a : ℝ} (hG : G ≠ 0) : C / G * (a * G) = a * C := by
  rw [mul_comm a G, ← mul_assoc, div_mul_cancel₀ _ hG, mul_comm]

private lemma eps_alg {ε K M A B A' B' : ℝ} (hK : 0 < K) (hε : 0 < ε) (hMK : M ≤ K)
    {N : ℝ} (hNK : N ≤ K)
    (h1 : |A - B| ≤ ε / (4 * K) * M) (h2 : |A' - B'| ≤ ε / (4 * K) * N)
    (h3 : |B - B'| < ε / 4) : |A - A'| < ε := by
  have hd : 0 ≤ ε / (4 * K) := (div_pos hε (by linarith)).le
  have e : ε / (4 * K) * K = ε / 4 := by
    have := hK.ne'
    field_simp
  have h4 := mul_le_mul_of_nonneg_left hMK hd
  have h5 := mul_le_mul_of_nonneg_left hNK hd
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_lt.1 h3
  exact abs_lt.2 ⟨by linarith, by linarith⟩

private noncomputable def cutf (a u : ℝ) : ℝ := if a ≤ u then u⁻¹ else 0

private noncomputable def up (a : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  (max u a)⁻¹ * max 0 (min 1 (1 + (j : ℝ) * (u - a)))

private noncomputable def lo (a : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  (max u a)⁻¹ * max 0 (min 1 ((j : ℝ) * (u - a)))

private lemma fac_bd {a : ℝ} (ha : 0 < a) (u x : ℝ) :
    0 ≤ (max u a)⁻¹ * max 0 (min 1 x) ∧ (max u a)⁻¹ * max 0 (min 1 x) ≤ (max u a)⁻¹ ∧
      (max u a)⁻¹ ≤ a⁻¹ := by
  have h1 : 0 < max u a := lt_of_lt_of_le ha (le_max_right _ _)
  have h2 : (max u a)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (le_max_right _ _)
  have h3 : 0 ≤ max 0 (min 1 x) := le_max_left _ _
  have h4 : max 0 (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h5 : 0 ≤ (max u a)⁻¹ := (inv_pos.2 h1).le
  refine ⟨mul_nonneg h5 h3, ?_, h2⟩
  have h6 := mul_le_mul_of_nonneg_left h4 h5
  rwa [mul_one] at h6

private lemma up_of_ge {a u : ℝ} (h : a ≤ u) (j : ℕ) : up a j u = u⁻¹ := by
  have h1 : (0 : ℝ) ≤ (j : ℝ) * (u - a) := mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.2 h)
  have h2 : (1 : ℝ) ≤ 1 + (j : ℝ) * (u - a) := by linarith
  rw [up, max_eq_left h, min_eq_left h2, max_eq_right zero_le_one, mul_one]

private lemma up_of_lt {a u : ℝ} (h : u < a) {j : ℕ} (hj : (a - u)⁻¹ ≤ (j : ℝ)) :
    up a j u = 0 := by
  have h1 : 1 ≤ (j : ℝ) * (a - u) := (inv_le_iff_one_le_mul₀ (sub_pos.2 h)).1 hj
  have h2 : min 1 (1 + (j : ℝ) * (u - a)) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [up, max_eq_left h2, mul_zero]

private lemma lo_of_le {a u : ℝ} (h : u ≤ a) (j : ℕ) : lo a j u = 0 := by
  have h1 : (0 : ℝ) ≤ (j : ℝ) * (a - u) := mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.2 h)
  have h2 : min 1 ((j : ℝ) * (u - a)) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [lo, max_eq_left h2, mul_zero]

private lemma lo_of_gt {a u : ℝ} (h : a < u) {j : ℕ} (hj : (u - a)⁻¹ ≤ (j : ℝ)) :
    lo a j u = u⁻¹ := by
  have h1 : 1 ≤ (j : ℝ) * (u - a) := (inv_le_iff_one_le_mul₀ (sub_pos.2 h)).1 hj
  rw [lo, max_eq_left h.le, min_eq_left h1, max_eq_right zero_le_one, mul_one]

private lemma cutf_bd {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 ≤ cutf a u ∧ cutf a u ≤ a⁻¹ := by
  by_cases h : a ≤ u
  · rw [cutf, if_pos h]
    exact ⟨(inv_pos.2 (ha.trans_le h)).le, inv_anti₀ ha h⟩
  · rw [cutf, if_neg h]
    exact ⟨le_rfl, (inv_pos.2 ha).le⟩

private lemma cutf_le_up {a : ℝ} (ha : 0 < a) (j : ℕ) (u : ℝ) : cutf a u ≤ up a j u := by
  by_cases h : a ≤ u
  · rw [cutf, if_pos h, up_of_ge h]
  · rw [cutf, if_neg h]
    exact (fac_bd ha u _).1

private lemma lo_le_cutf {a : ℝ} (ha : 0 < a) (j : ℕ) (u : ℝ) : lo a j u ≤ cutf a u := by
  by_cases h : a ≤ u
  · rw [cutf, if_pos h]
    have h1 := (fac_bd ha u ((j : ℝ) * (u - a))).2.1
    rw [max_eq_left h] at h1
    rw [lo, max_eq_left h]
    exact h1
  · rw [cutf, if_neg h, lo_of_le (not_le.1 h).le]

private lemma half_iff {Ω ω : ℝ} (hΩ : 0 < Ω) (hω : 0 < ω) :
    1 / 2 ≤ Ω ^ 2 / (Ω ^ 2 + ω ^ 2) ↔ ω ≤ Ω := by
  have hD : 0 < Ω ^ 2 + ω ^ 2 := by positivity
  rw [le_div_iff₀ hD]
  constructor
  · intro h
    by_contra hc
    have hc' : Ω < ω := not_le.1 hc
    nlinarith [mul_pos hΩ hω]
  · intro h
    nlinarith

private lemma phi_mem {Ω : ℝ} (hΩ : 0 < Ω) (ω : ℝ) :
    0 ≤ Ω ^ 2 / (Ω ^ 2 + ω ^ 2) ∧ Ω ^ 2 / (Ω ^ 2 + ω ^ 2) ≤ 1 := by
  have hD : 0 < Ω ^ 2 + ω ^ 2 := by positivity
  refine ⟨div_nonneg (sq_nonneg Ω) hD.le, ?_⟩
  rw [div_le_one hD]
  linarith [sq_nonneg ω]

private lemma half_ne {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    (1 : ℝ) ^ 2 / (1 ^ 2 + x ^ 2) ≠ 1 / 2 := by
  intro h
  have hD : (1 : ℝ) ^ 2 + x ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hD two_ne_zero] at h
  have h2 : (x - 1) * (x + 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h1 (by linarith)
  · linarith

private lemma loc_alg {Ω ω f : ℝ} (hΩ : 0 < Ω) (h1 : -Ω ≤ ω) (h2 : ω ≤ Ω) (hf : 0 ≤ f) :
    f ≤ 2 * Ω * (Ω / (Ω ^ 2 + ω ^ 2) * f) := by
  have hD : 0 < Ω ^ 2 + ω ^ 2 := by positivity
  have hs : ω ^ 2 ≤ Ω ^ 2 := by nlinarith
  have hco : 1 ≤ 2 * Ω * (Ω / (Ω ^ 2 + ω ^ 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hD]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hco hf
  rwa [one_mul, mul_assoc] at h3

private lemma const_alg {c L ω : ℝ} (hc : 0 < c) :
    c / (c ^ 2 + ω ^ 2) * L = c⁻¹ * L * (1 + (c⁻¹ * ω) ^ 2)⁻¹ := by
  have hD : 0 < c ^ 2 + ω ^ 2 := by positivity
  have e : 1 + (c⁻¹ * ω) ^ 2 = (c ^ 2 + ω ^ 2) / c ^ 2 := by
    have := hc.ne'
    field_simp
  rw [e, inv_div]
  have h1 := hD.ne'
  have h2 := hc.ne'
  field_simp

/-! ### Finite measures carried by the unit interval -/

private def Nice (m : Measure ℝ) : Prop :=
  IsFiniteMeasure m ∧ ∀ᵐ u ∂m, u ∈ Icc (0 : ℝ) 1

private lemma nice_int {m : Measure ℝ} (hm : Nice m) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f m := by
  haveI := hm.1
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable B (hm.2.mono fun u hu => hB u hu)

private lemma nice_sub {m : Measure ℝ} (hm : Nice m) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {δ : ℝ} (h : ∀ u ∈ Icc (0 : ℝ) 1, |f u - g u| ≤ δ) :
    |(∫ u, f u ∂m) - ∫ u, g u ∂m| ≤ δ * ∫ _u, (1 : ℝ) ∂m := by
  have h0 : Integrable (fun _ : ℝ => δ * (1 : ℝ)) m := nice_int hm continuous_const
  have h1 : ∀ᵐ u ∂m, ‖f u - g u‖ ≤ δ * (1 : ℝ) := hm.2.mono fun u hu => by
    rw [Real.norm_eq_abs, mul_one]
    exact h u hu
  have h2 := norm_integral_le_of_norm_le h0 h1
  rw [Real.norm_eq_abs, integral_sub (nice_int hm hf) (nice_int hm hg),
    integral_const_mul] at h2
  exact h2

private lemma nice_poly {m : Measure ℝ} (hm : Nice m) (s : Finset ℕ) (c : ℕ → ℝ) :
    ∫ u, (∑ k ∈ s, c k * u ^ k) ∂m = ∑ k ∈ s, c k * ∫ u, u ^ k ∂m := by
  have h := integral_finsetSum (μ := m) s (f := fun k u => c k * u ^ k)
    (fun k _ => nice_int hm (continuous_const.mul (continuous_pow k)))
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact integral_const_mul _ _

section limits

variable {ι : Type*} {l : Filter ι} {m : ι → Measure ℝ} {n : Measure ℝ}

private lemma tend_approx (hm : ∀ᶠ i in l, Nice (m i)) (hn : Nice n)
    (h1 : Tendsto (fun i => ∫ _u, (1 : ℝ) ∂m i) l (𝓝 (∫ _u, (1 : ℝ) ∂n)))
    {f : ℝ → ℝ} (hf : Continuous f)
    (H : ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |f u - g u| ≤ ε) ∧
      Tendsto (fun i => ∫ u, g u ∂m i) l (𝓝 (∫ u, g u ∂n))) :
    Tendsto (fun i => ∫ u, f u ∂m i) l (𝓝 (∫ u, f u ∂n)) := by
  have hM : 0 ≤ ∫ _u, (1 : ℝ) ∂n := integral_nonneg fun _ => zero_le_one
  have hK : 0 < (∫ _u, (1 : ℝ) ∂n) + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg, hgt⟩ := H (ε / (4 * ((∫ _u, (1 : ℝ) ∂n) + 1)))
    (div_pos hε (by linarith))
  have h2 := h1.eventually_lt_const (lt_add_one (∫ _u, (1 : ℝ) ∂n))
  have h3 := (Metric.tendsto_nhds.1 hgt) (ε / 4) (by linarith)
  filter_upwards [hm, h2, h3] with i hi hi2 hi3
  rw [Real.dist_eq] at hi3 ⊢
  exact eps_alg hK hε hi2.le (lt_add_one _).le (nice_sub hi hf hg hfg)
    (nice_sub hn hf hg hfg) hi3

private lemma tend_cont (hm : ∀ᶠ i in l, Nice (m i)) (hn : Nice n)
    (hk : ∀ k : ℕ, Tendsto (fun i => ∫ u, u ^ k ∂m i) l (𝓝 (∫ u, u ^ k ∂n)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ u, f u ∂m i) l (𝓝 (∫ u, f u ∂n)) := by
  have h1 : Tendsto (fun i => ∫ _u, (1 : ℝ) ∂m i) l (𝓝 (∫ _u, (1 : ℝ) ∂n)) := by
    have h := hk 0
    simp only [pow_zero] at h
    exact h
  refine tend_approx hm hn h1 hf fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
  refine ⟨fun u => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * u ^ k,
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k),
    fun u hu => ?_, ?_⟩
  · have h := hp u hu
    rw [Polynomial.eval_eq_sum_range, abs_sub_comm] at h
    exact h.le
  · have e : ∀ m' : Measure ℝ, Nice m' →
        ∫ u, (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * u ^ k) ∂m'
          = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ u, u ^ k ∂m' :=
      fun m' h' => nice_poly h' _ fun k => p.coeff k
    have h2 := tendsto_finsetSum (Finset.range (p.natDegree + 1))
      fun k _ => (hk k).const_mul (p.coeff k)
    rw [← e n hn] at h2
    refine h2.congr' ?_
    filter_upwards [hm] with i hi
    exact (e _ hi).symm

private lemma res_cont {lam : ℝ} (hl : 0 < lam) :
    Continuous fun u : ℝ => (1 + lam * |u|)⁻¹ := by
  refine Continuous.inv₀ (by fun_prop) fun u => ?_
  have := mul_nonneg hl.le (abs_nonneg u)
  exact ne_of_gt (by linarith)

private lemma tend_res (hm : ∀ᶠ i in l, Nice (m i)) (hn : Nice n)
    (h1 : Tendsto (fun i => ∫ _u, (1 : ℝ) ∂m i) l (𝓝 (∫ _u, (1 : ℝ) ∂n)))
    (hr : ∀ lam : ℝ, 0 < lam → Tendsto (fun i => ∫ u, (1 + lam * |u|)⁻¹ ∂m i) l
      (𝓝 (∫ u, (1 + lam * |u|)⁻¹ ∂n))) (k : ℕ) :
    Tendsto (fun i => ∫ u, u ^ k ∂m i) l (𝓝 (∫ u, u ^ k ∂n)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine tend_approx hm hn h1 (continuous_pow k) fun lam hl => ?_
    have hS : Continuous fun u : ℝ => ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)
    refine ⟨fun u => ((-lam) ^ k)⁻¹ *
      ((1 + lam * |u|)⁻¹ - ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j),
      continuous_const.mul ((res_cont hl).sub hS),
      fun u hu => res_point hl hu.1 hu.2 k, ?_⟩
    have e : ∀ m' : Measure ℝ, Nice m' →
        ∫ u, ((-lam) ^ k)⁻¹ *
          ((1 + lam * |u|)⁻¹ - ∑ j ∈ Finset.range k, (-lam) ^ j * u ^ j) ∂m'
        = ((-lam) ^ k)⁻¹ * ((∫ u, (1 + lam * |u|)⁻¹ ∂m')
          - ∑ j ∈ Finset.range k, (-lam) ^ j * ∫ u, u ^ j ∂m') := by
      intro m' h'
      rw [integral_const_mul, integral_sub (nice_int h' (res_cont hl)) (nice_int h' hS),
        nice_poly h' (Finset.range k) fun j => (-lam) ^ j]
    have h2 := ((hr lam hl).sub (tendsto_finsetSum (Finset.range k)
      fun j hj => (ih j (Finset.mem_range.1 hj)).const_mul ((-lam) ^ j))).const_mul
        ((-lam) ^ k)⁻¹
    rw [← e n hn] at h2
    refine h2.congr' ?_
    filter_upwards [hm] with i hi
    exact (e _ hi).symm

private lemma up_cont {a : ℝ} (ha : 0 < a) (j : ℕ) : Continuous (up a j) := by
  show Continuous fun u : ℝ => (max u a)⁻¹ * max 0 (min 1 (1 + (j : ℝ) * (u - a)))
  have h1 : Continuous fun u : ℝ => (max u a)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u => (lt_of_lt_of_le ha (le_max_right u a)).ne'
  exact h1.mul (by fun_prop)

private lemma lo_cont {a : ℝ} (ha : 0 < a) (j : ℕ) : Continuous (lo a j) := by
  show Continuous fun u : ℝ => (max u a)⁻¹ * max 0 (min 1 ((j : ℝ) * (u - a)))
  have h1 : Continuous fun u : ℝ => (max u a)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u => (lt_of_lt_of_le ha (le_max_right u a)).ne'
  exact h1.mul (by fun_prop)

private lemma cutf_meas (a : ℝ) : Measurable (cutf a) := by
  show Measurable fun u : ℝ => if a ≤ u then u⁻¹ else 0
  exact Measurable.ite measurableSet_Ici measurable_inv measurable_const

private lemma up_lim {a u : ℝ} (h : u ≠ a) :
    Tendsto (fun j : ℕ => up a j u) atTop (𝓝 (cutf a u)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [cutf, if_neg (not_le.2 h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (a - u)⁻¹]
      with j hj
    exact (up_of_lt h hj).symm
  · rw [cutf, if_pos (le_of_lt h)]
    exact tendsto_const_nhds.congr fun j => (up_of_ge (le_of_lt h) j).symm

private lemma lo_lim {a u : ℝ} (h : u ≠ a) :
    Tendsto (fun j : ℕ => lo a j u) atTop (𝓝 (cutf a u)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [cutf, if_neg (not_le.2 h)]
    exact tendsto_const_nhds.congr fun j => (lo_of_le h.le j).symm
  · rw [cutf, if_pos (le_of_lt h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (u - a)⁻¹]
      with j hj
    exact (lo_of_gt h hj).symm

private lemma tend_cut (hm : ∀ᶠ i in l, Nice (m i)) (hn : Nice n)
    (hk : ∀ k : ℕ, Tendsto (fun i => ∫ u, u ^ k ∂m i) l (𝓝 (∫ u, u ^ k ∂n)))
    {a : ℝ} (ha : 0 < a) (hna : ∀ᵐ u ∂n, u ≠ a) :
    Tendsto (fun i => ∫ u, cutf a u ∂m i) l (𝓝 (∫ u, cutf a u ∂n)) := by
  have hψ : ∀ m' : Measure ℝ, Nice m' → Integrable (cutf a) m' := fun m' h' => by
    haveI := h'.1
    refine Integrable.of_bound (cutf_meas a).aestronglyMeasurable a⁻¹
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cutf_bd ha u).1]
    exact (cutf_bd ha u).2
  haveI := hn.1
  have U : Tendsto (fun j : ℕ => ∫ u, up a j u ∂n) atTop (𝓝 (∫ u, cutf a u ∂n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => a⁻¹)
      (fun j => (up_cont ha j).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun u => ?_) (hna.mono fun u hu => up_lim hu)
    have h := fac_bd ha u (1 + (j : ℝ) * (u - a))
    show ‖up a j u‖ ≤ a⁻¹
    rw [Real.norm_eq_abs, up, abs_of_nonneg h.1]
    exact h.2.1.trans h.2.2
  have V : Tendsto (fun j : ℕ => ∫ u, lo a j u ∂n) atTop (𝓝 (∫ u, cutf a u ∂n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => a⁻¹)
      (fun j => (lo_cont ha j).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun u => ?_) (hna.mono fun u hu => lo_lim hu)
    have h := fac_bd ha u ((j : ℝ) * (u - a))
    show ‖lo a j u‖ ≤ a⁻¹
    rw [Real.norm_eq_abs, lo, abs_of_nonneg h.1]
    exact h.2.1.trans h.2.2
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨j, hj⟩ := (V.eventually_const_lt hb).exists
    filter_upwards [hm, (tend_cont hm hn hk (lo_cont ha j)).eventually_const_lt hj] with i hi h2
    exact h2.trans_le (integral_mono_ae (nice_int hi (lo_cont ha j)) (hψ _ hi)
      (Eventually.of_forall fun u => lo_le_cutf ha j u))
  · intro b hb
    obtain ⟨j, hj⟩ := (U.eventually_lt_const hb).exists
    filter_upwards [hm, (tend_cont hm hn hk (up_cont ha j)).eventually_lt_const hj] with i hi h2
    exact lt_of_le_of_lt (integral_mono_ae (hψ _ hi) (nice_int hi (up_cont ha j))
      (Eventually.of_forall fun u => cutf_le_up ha j u)) h2

end limits

/-! ### Weighted push-forwards -/

private noncomputable def pm (μ : Measure ℝ) (φ w : ℝ → ℝ) : Measure ℝ :=
  Measure.map φ (μ.withDensity fun x => ENNReal.ofReal (w x))

section push

variable {μ : Measure ℝ} {φ w : ℝ → ℝ}

private lemma pm_ae (hφ : Measurable φ) (p : ℝ → Prop) (hp : MeasurableSet {u | p u})
    (h : ∀ᵐ x ∂μ, p (φ x)) : ∀ᵐ u ∂pm μ φ w, p u :=
  (ae_map_iff hφ.aemeasurable hp).2 ((withDensity_absolutelyContinuous μ _).ae_le h)

private lemma pm_int (hφ : Measurable φ) (hw : Measurable w) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f u ∂pm μ φ w = ∫ x, w x * f (φ x) ∂μ := by
  have h1 : ∫ u, f u ∂pm μ φ w
      = ∫ x, f (φ x) ∂(μ.withDensity fun x => ENNReal.ofReal (w x)) :=
    integral_map hφ.aemeasurable hf.aestronglyMeasurable
  have h2 := integral_withDensity_eq_integral_toReal_smul (μ := μ) hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => f (φ x))
  rw [h1, h2]
  refine integral_congr_ae (hw0.mono fun x hx => ?_)
  show (ENNReal.ofReal (w x)).toReal • f (φ x) = w x * f (φ x)
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

private lemma pm_integrable (hφ : Measurable φ) (hw : Measurable w)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) {f : ℝ → ℝ} (hf : Measurable f)
    (h : Integrable (fun x => w x * f (φ x)) μ) : Integrable f (pm μ φ w) := by
  refine (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).2 ?_
  refine (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2 ?_
  refine h.congr (hw0.mono fun x hx => ?_)
  show w x * f (φ x) = (ENNReal.ofReal (w x)).toReal • f (φ x)
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

private lemma pm_nice (hφ : Measurable φ) (hwi : Integrable w μ)
    (h : ∀ᵐ x ∂μ, φ x ∈ Icc (0 : ℝ) 1) : Nice (pm μ φ w) := by
  haveI : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (w x)) :=
    isFiniteMeasure_withDensity_ofReal hwi.2
  exact ⟨Measure.isFiniteMeasure_map _ φ,
    pm_ae hφ (fun u => u ∈ Icc (0 : ℝ) 1) measurableSet_Icc h⟩

end push

/-! ### The Lorentzian case -/

private noncomputable def hz (Ω : ℝ) (F : ℝ → ℝ) : Measure ℝ :=
  pm (volume.restrict (Ioi (0 : ℝ))) (fun ω => Ω ^ 2 / (Ω ^ 2 + ω ^ 2))
    (fun ω => 2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω))

section herglotz

variable {F : ℝ → ℝ} {Ω : ℝ}

private lemma hz_phi (Ω : ℝ) : Measurable fun ω : ℝ => Ω ^ 2 / (Ω ^ 2 + ω ^ 2) :=
  measurable_const.div (measurable_const.add (measurable_id.pow_const 2))

private lemma hz_w (Ω : ℝ) (hF : Measurable F) :
    Measurable fun ω : ℝ => 2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω) :=
  measurable_const.mul
    ((measurable_const.div (measurable_const.add (measurable_id.pow_const 2))).mul hF)

private lemma hz_nonneg (hΩ : 0 < Ω) (hF0 : ∀ ω, 0 ≤ F ω) (ω : ℝ) :
    0 ≤ 2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω) :=
  mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
    (mul_nonneg (div_nonneg hΩ.le (by positivity)) (hF0 ω))

private lemma hz_int (hΩ : 0 < Ω) (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f u ∂(hz Ω F) = ∫ ω in Ioi (0 : ℝ),
      2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω) * f (Ω ^ 2 / (Ω ^ 2 + ω ^ 2)) :=
  pm_int (hz_phi Ω) (hz_w Ω hF) (Eventually.of_forall (hz_nonneg hΩ hF0)) hf

private lemma hz_nice (hΩ : 0 < Ω)
    (hi : IntegrableOn (fun ω : ℝ => (Ω / (Ω ^ 2 + ω ^ 2)) * F ω) (Ioi (0 : ℝ)) volume) :
    Nice (hz Ω F) :=
  pm_nice (hz_phi Ω) (Integrable.const_mul hi _) (Eventually.of_forall fun ω => phi_mem hΩ ω)

private lemma hz_one (hΩ : 0 < Ω) (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω) :
    ∫ _u, (1 : ℝ) ∂(hz Ω F) = lorentzAvg Ω F := by
  have h := hz_int hΩ hF hF0 (f := fun _ => (1 : ℝ)) measurable_const
  rw [h, lorentzAvg]
  simp only [mul_one]
  rw [integral_const_mul]

private lemma hz_res (hΩ : 0 < Ω) (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω) {lam : ℝ}
    (hl : 0 < lam) :
    ∫ u, (1 + lam * |u|)⁻¹ ∂(hz Ω F)
      = (Real.sqrt (1 + lam))⁻¹ * lorentzAvg (Real.sqrt (1 + lam) * Ω) F := by
  have h1 : 0 < 1 + lam := by linarith
  have h := hz_int hΩ hF hF0 (res_cont hl).measurable
  rw [h, lorentzAvg]
  have e : ∀ ω : ℝ, 2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω)
        * (1 + lam * |Ω ^ 2 / (Ω ^ 2 + ω ^ 2)|)⁻¹
      = (Real.sqrt (1 + lam))⁻¹ * (2 / Real.pi * (Real.sqrt (1 + lam) * Ω /
        ((Real.sqrt (1 + lam) * Ω) ^ 2 + ω ^ 2) * F ω)) :=
    fun ω => lor_alg (Real.sqrt_pos.2 h1) hΩ (Real.sq_sqrt h1.le)
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  rw [integral_const_mul, integral_const_mul]

private lemma hz_cut (hΩ : 0 < Ω) (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω) :
    ∫ u, cutf (1 / 2) u ∂(hz Ω F) = 2 / Real.pi * cesaroAvg Ω F := by
  rw [hz_int hΩ hF hF0 (cutf_meas _), cesaroAvg]
  have e : EqOn (fun ω : ℝ => 2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω)
        * cutf (1 / 2) (Ω ^ 2 / (Ω ^ 2 + ω ^ 2)))
      ((Iic Ω).indicator fun ω => 2 / Real.pi * (1 / Ω * F ω)) (Ioi (0 : ℝ)) := by
    intro ω hω
    have hω' : 0 < ω := hω
    have hD : Ω ^ 2 + ω ^ 2 ≠ 0 := by positivity
    show 2 / Real.pi * (Ω / (Ω ^ 2 + ω ^ 2) * F ω)
        * cutf (1 / 2) (Ω ^ 2 / (Ω ^ 2 + ω ^ 2)) = _
    by_cases h : ω ≤ Ω
    · rw [cutf, if_pos ((half_iff hΩ hω').2 h), indicator_of_mem (show ω ∈ Iic Ω from h)]
      exact cut_alg hΩ.ne' hD
    · rw [cutf, if_neg (mt (half_iff hΩ hω').1 h),
        indicator_of_notMem (show ω ∉ Iic Ω from h), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, integral_const_mul, integral_const_mul, intervalIntegral.integral_of_le hΩ.le]

private lemma lor_const {c : ℝ} (hc : 0 < c) (L : ℝ) : lorentzAvg c (fun _ => L) = L := by
  have h1 : ∫ ω in Ioi (0 : ℝ), (1 + (c⁻¹ * ω) ^ 2)⁻¹ = c * (Real.pi / 2) := by
    have h := integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 (inv_pos.2 hc)
    rw [mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, inv_inv,
      smul_eq_mul] at h
    exact h
  have h2 : ∫ ω in Ioi (0 : ℝ), c / (c ^ 2 + ω ^ 2) * L
      = ∫ ω in Ioi (0 : ℝ), c⁻¹ * L * (1 + (c⁻¹ * ω) ^ 2)⁻¹ :=
    integral_congr_ae (Eventually.of_forall fun ω => const_alg hc)
  have h3 := hc.ne'
  have h4 := Real.pi_pos.ne'
  rw [lorentzAvg, h2, integral_const_mul, h1]
  field_simp

private lemma ces_const (L : ℝ) : cesaroAvg 1 (fun _ => L) = L := by
  rw [cesaroAvg, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma int_const (L : ℝ) :
    IntegrableOn (fun ω : ℝ => ((1 : ℝ) / (1 ^ 2 + ω ^ 2)) * L) (Ioi (0 : ℝ)) volume := by
  have e : (fun ω : ℝ => ((1 : ℝ) / (1 ^ 2 + ω ^ 2)) * L) = fun ω => (1 + ω ^ 2)⁻¹ * L := by
    funext ω
    rw [one_pow, one_div]
  rw [e]
  exact (integrable_inv_one_add_sq.mul_const L).integrableOn

end herglotz

/-- Elementary one-sided Herglotz–Tauberian theorem: if `F ≥ 0` on `(0, ∞)` and its Lorentzian
averages converge to `L ≥ 0` as `η → ∞`, then its unweighted Cesàro averages converge to `L`. -/
theorem herglotz_tauberian_cesaro_oneSided {F : ℝ → ℝ} {L : ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ ω : ℝ, 0 ≤ F ω)
    (hF_int : ∀ η : ℝ, 0 < η →
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F ω) (Ioi (0 : ℝ)) volume)
    (hlim : Tendsto (fun η : ℝ => lorentzAvg η F) atTop (𝓝 L)) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω F) atTop (𝓝 L) := by
  have hpos : ∀ᶠ Ω : ℝ in atTop, 0 < Ω := eventually_gt_atTop 0
  have hL : 0 ≤ L := by
    refine ge_of_tendsto hlim (hpos.mono fun η hη => ?_)
    rw [← hz_one hη hF_meas hF_nonneg]
    exact integral_nonneg fun _ => zero_le_one
  have hc : Measurable fun _ : ℝ => L := measurable_const
  have hc0 : ∀ _ω : ℝ, 0 ≤ L := fun _ => hL
  have hm : ∀ᶠ Ω : ℝ in atTop, Nice (hz Ω F) := hpos.mono fun Ω hΩ => hz_nice hΩ (hF_int Ω hΩ)
  have hn : Nice (hz 1 (fun _ => L)) := hz_nice one_pos (int_const L)
  have h1 : Tendsto (fun Ω : ℝ => ∫ _u, (1 : ℝ) ∂(hz Ω F)) atTop
      (𝓝 (∫ _u, (1 : ℝ) ∂(hz 1 (fun _ => L)))) := by
    rw [hz_one one_pos hc hc0, lor_const one_pos]
    exact hlim.congr' (hpos.mono fun Ω hΩ => (hz_one hΩ hF_meas hF_nonneg).symm)
  have hr : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun Ω : ℝ => ∫ u, (1 + lam * |u|)⁻¹ ∂(hz Ω F)) atTop
      (𝓝 (∫ u, (1 + lam * |u|)⁻¹ ∂(hz 1 (fun _ => L)))) := by
    intro lam hl
    have hs : 0 < Real.sqrt (1 + lam) := Real.sqrt_pos.2 (by linarith)
    rw [hz_res one_pos hc hc0 hl, lor_const (mul_pos hs one_pos)]
    have ht : Tendsto (fun Ω : ℝ => Real.sqrt (1 + lam) * Ω) atTop atTop :=
      Tendsto.const_mul_atTop hs tendsto_id
    have h2 := (hlim.comp ht).const_mul (Real.sqrt (1 + lam))⁻¹
    exact h2.congr' (hpos.mono fun Ω hΩ => (hz_res hΩ hF_meas hF_nonneg hl).symm)
  have hna : ∀ᵐ u ∂(hz 1 (fun _ => L)), u ≠ 1 / 2 := by
    refine pm_ae (hz_phi 1) (fun u => u ≠ 1 / 2) (measurableSet_singleton (1 / 2 : ℝ)).compl ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx hx1
    exact half_ne hx hx1
  have key := tend_cut hm hn (tend_res hm hn h1 hr) one_half_pos hna
  rw [hz_cut one_pos hc hc0, ces_const] at key
  have hpi := Real.pi_pos.ne'
  have e : ∀ x : ℝ, Real.pi / 2 * (2 / Real.pi * x) = x := fun x => by field_simp
  have key2 := key.const_mul (Real.pi / 2)
  rw [e] at key2
  refine key2.congr' (hpos.mono fun Ω hΩ => ?_)
  show Real.pi / 2 * ∫ u, cutf (1 / 2) u ∂(hz Ω F) = cesaroAvg Ω F
  rw [hz_cut hΩ hF_meas hF_nonneg, e]

/-! ### The two-sided case -/

private lemma comp_neg_int {F : ℝ → ℝ} {η : ℝ}
    (h : Integrable (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F ω) volume) :
    Integrable (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F (-ω)) volume := by
  have h1 := h.comp_neg
  simp only [neg_sq] at h1
  exact h1

private lemma loc_int {F : ℝ → ℝ} {Ω : ℝ} (hΩ : 0 < Ω) (hF : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω)
    (h : Integrable (fun ω : ℝ => (Ω / (Ω ^ 2 + ω ^ 2)) * F ω) volume) :
    IntervalIntegrable F volume 0 Ω := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΩ.le]
  have h1 : Integrable (fun ω : ℝ => 2 * Ω * ((Ω / (Ω ^ 2 + ω ^ 2)) * F ω))
      (volume.restrict (Ioc 0 Ω)) := (h.const_mul (2 * Ω)).integrableOn
  refine Integrable.mono' h1 hF.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun ω hω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]
  exact loc_alg hΩ (by linarith [hω.1]) hω.2 (hF0 ω)

private lemma half_line {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ x in Ioi (0 : ℝ), (f x + f (-x)) := by
  have h1 : Integrable f (volume.restrict (Ioi (0 : ℝ))) := hf.integrableOn
  have h2 : Integrable (fun x => f (-x)) (volume.restrict (Ioi (0 : ℝ))) :=
    hf.comp_neg.integrableOn
  have h3 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) (μ := volume)
    hf.integrableOn hf.integrableOn
  have h4 := integral_comp_neg_Ioi 0 f
  rw [neg_zero] at h4
  rw [integral_add h1 h2, h4, ← h3, add_comm]

private lemma lor_two {F : ℝ → ℝ} {η : ℝ}
    (h : Integrable (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F ω) volume) :
    lorentzAvg η (fun ω => (F ω + F (-ω)) / 2) = lorentzAvgTwoSided η 0 F := by
  have h1 : ∫ ω : ℝ, (η / (η ^ 2 + (0 - ω) ^ 2)) * F ω
      = ∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) * F ω :=
    integral_congr_ae (Eventually.of_forall fun ω => by
      show (η / (η ^ 2 + (0 - ω) ^ 2)) * F ω = (η / (η ^ 2 + ω ^ 2)) * F ω
      rw [zero_sub, neg_sq])
  have h2 : ∫ ω in Ioi (0 : ℝ), ((η / (η ^ 2 + ω ^ 2)) * F ω
        + (η / (η ^ 2 + (-ω) ^ 2)) * F (-ω))
      = ∫ ω in Ioi (0 : ℝ), 2 * ((η / (η ^ 2 + ω ^ 2)) * ((F ω + F (-ω)) / 2)) :=
    integral_congr_ae (Eventually.of_forall fun ω => by
      show (η / (η ^ 2 + ω ^ 2)) * F ω + (η / (η ^ 2 + (-ω) ^ 2)) * F (-ω)
        = 2 * ((η / (η ^ 2 + ω ^ 2)) * ((F ω + F (-ω)) / 2))
      rw [neg_sq]
      ring)
  have h3 : ∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) * F ω
      = ∫ ω in Ioi (0 : ℝ), ((η / (η ^ 2 + ω ^ 2)) * F ω
        + (η / (η ^ 2 + (-ω) ^ 2)) * F (-ω)) := half_line h
  rw [lorentzAvg, lorentzAvgTwoSided, h1, h3, h2, integral_const_mul]
  ring

private lemma ces_two {F : ℝ → ℝ} {Ω : ℝ} (hΩ : 0 < Ω) (hF : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω)
    (h : Integrable (fun ω : ℝ => (Ω / (Ω ^ 2 + ω ^ 2)) * F ω) volume) :
    cesaroAvg Ω (fun ω => (F ω + F (-ω)) / 2) = cesaroAvgTwoSided Ω F := by
  have h1 : IntervalIntegrable F volume 0 Ω := loc_int hΩ hF hF0 h
  have h2 : IntervalIntegrable (fun ω => F (-ω)) volume 0 Ω :=
    loc_int hΩ (hF.comp measurable_neg) (fun ω => hF0 (-ω)) (comp_neg_int h)
  have h3 : IntervalIntegrable F volume (-Ω) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have h4 : Integrable (fun ω : ℝ => 2 * Ω * ((Ω / (Ω ^ 2 + ω ^ 2)) * F ω))
        (volume.restrict (Ioc (-Ω) 0)) := (h.const_mul (2 * Ω)).integrableOn
    refine Integrable.mono' h4 hF.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]
    exact loc_alg hΩ (le_of_lt hω.1) (by linarith [hω.2]) (hF0 ω)
  have h5 : ∫ ω in (0 : ℝ)..Ω, F (-ω) = ∫ ω in (-Ω)..0, F ω := by
    have h6 := intervalIntegral.integral_comp_neg (a := 0) (b := Ω) F
    rw [neg_zero] at h6
    exact h6
  rw [cesaroAvg, cesaroAvgTwoSided, intervalIntegral.integral_div,
    intervalIntegral.integral_add h1 h2, h5,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h1]
  ring

/-- Elementary two-sided Herglotz–Tauberian theorem: if `F ≥ 0` on `ℝ` and its centered two-sided
Lorentzian averages converge to `L` as `η → ∞`, then its two-sided Cesàro averages converge to `L`. -/
theorem herglotz_tauberian_cesaro_twoSided {F : ℝ → ℝ} {L : ℝ}
    (hF_meas : Measurable F) (hF_nonneg : ∀ ω : ℝ, 0 ≤ F ω)
    (hF_int : ∀ η : ℝ, 0 < η →
      Integrable (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F ω) volume)
    (hlim : Tendsto (fun η : ℝ => lorentzAvgTwoSided η 0 F) atTop (𝓝 L)) :
    Tendsto (fun Ω : ℝ => cesaroAvgTwoSided Ω F) atTop (𝓝 L) := by
  have hpos : ∀ᶠ Ω : ℝ in atTop, 0 < Ω := eventually_gt_atTop 0
  have hG : Measurable fun ω : ℝ => (F ω + F (-ω)) / 2 :=
    (hF_meas.add (hF_meas.comp measurable_neg)).div_const 2
  have hG0 : ∀ ω : ℝ, 0 ≤ (F ω + F (-ω)) / 2 := fun ω =>
    div_nonneg (add_nonneg (hF_nonneg ω) (hF_nonneg (-ω))) zero_le_two
  have hGi : ∀ η : ℝ, 0 < η → IntegrableOn
      (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * ((F ω + F (-ω)) / 2)) (Ioi (0 : ℝ)) volume := by
    intro η hη
    have h1 := ((hF_int η hη).add (comp_neg_int (hF_int η hη))).const_mul (1 / 2)
    have h2 : Integrable
        (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * ((F ω + F (-ω)) / 2)) volume := by
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      show 1 / 2 * ((η / (η ^ 2 + ω ^ 2)) * F ω + (η / (η ^ 2 + ω ^ 2)) * F (-ω))
        = (η / (η ^ 2 + ω ^ 2)) * ((F ω + F (-ω)) / 2)
      ring
    exact h2.integrableOn
  have h := herglotz_tauberian_cesaro_oneSided hG hG0 hGi
    (hlim.congr' (hpos.mono fun η hη => (lor_two (hF_int η hη)).symm))
  exact h.congr' (hpos.mono fun Ω hΩ => ces_two hΩ hF_meas hF_nonneg (hF_int Ω hΩ))

/-! ### The Laplace case -/

section karamata

variable {μ : Measure ℝ} {ρ C : ℝ}

private noncomputable def kz (μ : Measure ℝ) (ρ t : ℝ) : Measure ℝ :=
  pm (μ.restrict (Ici (0 : ℝ))) (fun x => Real.exp (-t * x))
    (fun x => t ^ ρ * Real.exp (-t * x))

private noncomputable def gz (ρ C : ℝ) : Measure ℝ :=
  pm (volume.restrict (Ioi (0 : ℝ))) (fun x => Real.exp (-x))
    (fun x => C / Real.Gamma ρ * (Real.exp (-x) * x ^ (ρ - 1)))

private lemma exp_meas (t : ℝ) : Measurable fun x : ℝ => Real.exp (-t * x) := by
  have h : Continuous fun x : ℝ => Real.exp (-t * x) := by fun_prop
  exact h.measurable

private lemma kz_int {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f u ∂(kz μ ρ t) = ∫ x in Ici (0 : ℝ),
      t ^ ρ * Real.exp (-t * x) * f (Real.exp (-t * x)) ∂μ :=
  pm_int (exp_meas t) (measurable_const.mul (exp_meas t))
    (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg ht.le ρ) (Real.exp_pos _).le) hf

private lemma kz_mom {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ u, u ^ k ∂(kz μ ρ t)
      = t ^ ρ * ∫ x in Ici (0 : ℝ), Real.exp (-(((k : ℝ) + 1) * t) * x) ∂μ := by
  rw [kz_int ht (continuous_pow k).measurable, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show t ^ ρ * Real.exp (-t * x) * Real.exp (-t * x) ^ k
    = t ^ ρ * Real.exp (-(((k : ℝ) + 1) * t) * x)
  have e : -(((k : ℝ) + 1) * t) * x = -t * x + (k : ℝ) * (-t * x) := by ring
  rw [e, Real.exp_add, Real.exp_nat_mul, mul_assoc]

private lemma kz_nice {t : ℝ} (ht : 0 < t)
    (h : IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ) :
    Nice (kz μ ρ t) := by
  refine pm_nice (exp_meas t) (Integrable.const_mul h _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
  have := mul_nonneg ht.le hx0
  linarith

private lemma kz_cut {R : ℝ} (hR : 0 < R) :
    ∫ u, cutf (Real.exp (-1)) u ∂(kz μ ρ R⁻¹) = R ^ (-ρ) * (μ (Icc (0 : ℝ) R)).toReal := by
  rw [kz_int (inv_pos.2 hR) (cutf_meas _)]
  have e : ∀ x : ℝ, R⁻¹ ^ ρ * Real.exp (-R⁻¹ * x) * cutf (Real.exp (-1)) (Real.exp (-R⁻¹ * x))
      = (Iic R).indicator (fun _ => R⁻¹ ^ ρ) x := by
    intro x
    have hiff : Real.exp (-1) ≤ Real.exp (-R⁻¹ * x) ↔ x ≤ R := by
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, inv_mul_le_iff₀ hR, mul_one]
    by_cases h : x ≤ R
    · rw [cutf, if_pos (hiff.2 h), indicator_of_mem (show x ∈ Iic R from h), mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    · rw [cutf, if_neg (mt hiff.1 h), indicator_of_notMem (show x ∉ Iic R from h), mul_zero]
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  have hreal : (μ (Icc (0 : ℝ) R)).toReal = μ.real (Icc (0 : ℝ) R) := rfl
  rw [setIntegral_indicator measurableSet_Iic, Ici_inter_Iic, setIntegral_const, smul_eq_mul,
    hreal, Real.inv_rpow hR.le, Real.rpow_neg hR.le, mul_comm]

private lemma gz_phi : Measurable fun x : ℝ => Real.exp (-x) := by
  have h : Continuous fun x : ℝ => Real.exp (-x) := by fun_prop
  exact h.measurable

private lemma gz_int (hρ : 0 < ρ) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f u ∂(gz ρ C) = ∫ x in Ioi (0 : ℝ),
      C / Real.Gamma ρ * (Real.exp (-x) * x ^ (ρ - 1)) * f (Real.exp (-x)) := by
  refine pm_int gz_phi (measurable_const.mul (gz_phi.mul (measurable_id.pow_const (ρ - 1)))) ?_ hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  exact mul_nonneg (div_nonneg hC (Real.Gamma_pos_of_pos hρ).le)
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))

private lemma gz_nice (hρ : 0 < ρ) : Nice (gz ρ C) := by
  refine pm_nice gz_phi (Integrable.const_mul (Real.GammaIntegral_convergent hρ) _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

private lemma gz_mom (hρ : 0 < ρ) (hC : 0 ≤ C) (k : ℕ) :
    ∫ u, u ^ k ∂(gz ρ C) = ((k : ℝ) + 1) ^ (-ρ) * C := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hG : Real.Gamma ρ ≠ 0 := (Real.Gamma_pos_of_pos hρ).ne'
  rw [gz_int hρ hC (continuous_pow k).measurable]
  have e : ∀ x : ℝ, C / Real.Gamma ρ * (Real.exp (-x) * x ^ (ρ - 1)) * Real.exp (-x) ^ k
      = C / Real.Gamma ρ * (x ^ (ρ - 1) * Real.exp (-(((k : ℝ) + 1) * x))) := by
    intro x
    have e1 : -(((k : ℝ) + 1) * x) = -x + (k : ℝ) * (-x) := by ring
    rw [e1, Real.exp_add, Real.exp_nat_mul]
    ring
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hk, one_div,
    Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
  exact gam_alg hG

private lemma gz_cut (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∫ u, cutf (Real.exp (-1)) u ∂(gz ρ C) = C / Real.Gamma (ρ + 1) := by
  rw [gz_int hρ hC (cutf_meas _)]
  have e : ∀ x : ℝ, C / Real.Gamma ρ * (Real.exp (-x) * x ^ (ρ - 1))
        * cutf (Real.exp (-1)) (Real.exp (-x))
      = (Iic (1 : ℝ)).indicator (fun x => C / Real.Gamma ρ * x ^ (ρ - 1)) x := by
    intro x
    have hiff : Real.exp (-1) ≤ Real.exp (-x) ↔ x ≤ 1 := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
    by_cases h : x ≤ 1
    · rw [cutf, if_pos (hiff.2 h), indicator_of_mem (show x ∈ Iic (1 : ℝ) from h)]
      exact cancel_alg (Real.exp_pos _).ne'
    · rw [cutf, if_neg (mt hiff.1 h), indicator_of_notMem (show x ∉ Iic (1 : ℝ) from h),
        mul_zero]
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  have h1 : ∫ x in Ioc (0 : ℝ) 1, x ^ (ρ - 1) = 1 / ρ := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.one_rpow, Real.zero_rpow hρ.ne', sub_zero]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_const_mul, h1,
    Real.Gamma_add_one hρ.ne', div_mul_div_comm, mul_one, mul_comm ρ]

end karamata

/-- Karamata's Tauberian theorem for Laplace transforms of nonnegative Borel measures on `[0, ∞)`:
if `t^ρ ∫_{[0, ∞)} e^{-t λ} dμ(λ) → C` as `t → 0⁺` (`ρ > 0`), then
`R^{-ρ} μ([0, R]) → C / Γ(ρ + 1)` as `R → ∞`. -/
theorem karamata_laplace_tauberian {μ : Measure ℝ} {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hint : ∀ t : ℝ, 0 < t → IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ)
    (hlim : Tendsto (fun t : ℝ => t ^ ρ * ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 C)) :
    Tendsto (fun R : ℝ => R ^ (-ρ) * (μ (Icc (0 : ℝ) R)).toReal)
      atTop (𝓝 (C / Real.Gamma (ρ + 1))) := by
  have hpos : ∀ᶠ R : ℝ in atTop, 0 < R := eventually_gt_atTop 0
  have hm : ∀ᶠ R : ℝ in atTop, Nice (kz μ ρ R⁻¹) :=
    hpos.mono fun R hR => kz_nice (inv_pos.2 hR) (hint _ (inv_pos.2 hR))
  have hk : ∀ k : ℕ, Tendsto (fun R : ℝ => ∫ u, u ^ k ∂(kz μ ρ R⁻¹)) atTop
      (𝓝 (∫ u, u ^ k ∂(gz ρ C))) := by
    intro k
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hT : Tendsto (fun R : ℝ => ((k : ℝ) + 1) * R⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos.mono fun R hR => mul_pos hk0 (inv_pos.2 hR)⟩
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((k : ℝ) + 1)
      rw [mul_zero] at h
      exact h
    have h := (hlim.comp hT).const_mul (((k : ℝ) + 1) ^ (-ρ))
    rw [gz_mom hρ hC]
    refine h.congr' (hpos.mono fun R hR => ?_)
    have hR' := inv_pos.2 hR
    refine Eq.trans ?_ (kz_mom (μ := μ) (ρ := ρ) hR' k).symm
    show ((k : ℝ) + 1) ^ (-ρ) * ((((k : ℝ) + 1) * R⁻¹) ^ ρ *
      ∫ lam in Ici (0 : ℝ), Real.exp (-(((k : ℝ) + 1) * R⁻¹) * lam) ∂μ) = _
    rw [Real.mul_rpow hk0.le hR'.le, Real.rpow_neg hk0.le, mul_assoc,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hk0 ρ).ne']
  have hna : ∀ᵐ u ∂(gz ρ C), u ≠ Real.exp (-1) := by
    refine pm_ae gz_phi (fun u => u ≠ Real.exp (-1))
      (measurableSet_singleton (Real.exp (-1))).compl ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx h
    have h1 := Real.exp_injective h
    exact hx (by linarith)
  have key := tend_cut hm (gz_nice hρ) hk (Real.exp_pos (-1)) hna
  rw [gz_cut hρ hC] at key
  exact key.congr' (hpos.mono fun R hR => kz_cut hR)

/-- Integral-form Karamata Tauberian corollary for a nonnegative measurable density `g` on `(0, ∞)`
with `t^ρ ∫_0^∞ e^{-t ω²} ω^{d-1} g(ω) dω → C` (`ρ = d/2`). -/
theorem karamata_gaussian_tauberian {g : ℝ → ℝ} {d : ℕ} {C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hg_meas : Measurable g) (hg_nonneg : ∀ ω : ℝ, 0 ≤ g ω)
    (hint : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun ω : ℝ => Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * g ω) (Ioi (0 : ℝ)) volume)
    (hlim : Tendsto (fun t : ℝ =>
        t ^ ((d : ℝ) / 2) * ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * g ω)
      (𝓝[>] (0 : ℝ)) (𝓝 C)) :
    Tendsto (fun Ω : ℝ => (1 / Ω ^ d) * ∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * g ω)
      atTop (𝓝 (C / Real.Gamma ((d : ℝ) / 2 + 1))) := by
  have hφ : Measurable fun ω : ℝ => ω ^ 2 := (continuous_pow 2).measurable
  have hw : Measurable fun ω : ℝ => ω ^ (d - 1) * g ω :=
    (continuous_pow (d - 1)).measurable.mul hg_meas
  have hw0 : ∀ᵐ ω ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ ω ^ (d - 1) * g ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    have hω0 : (0 : ℝ) < ω := hω
    exact mul_nonneg (pow_nonneg hω0.le _) (hg_nonneg ω)
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = pm (volume.restrict (Ioi (0 : ℝ)))
    (fun ω : ℝ => ω ^ 2) (fun ω : ℝ => ω ^ (d - 1) * g ω) := ⟨_, rfl⟩
  have hres : μ.restrict (Ici (0 : ℝ)) = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [hμ]
    exact pm_ae hφ (fun u => u ∈ Ici (0 : ℝ)) measurableSet_Ici
      (Eventually.of_forall fun ω => sq_nonneg ω)
  have hcomm : ∀ t ω : ℝ, Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * g ω
      = ω ^ (d - 1) * g ω * Real.exp (-t * ω ^ 2) := fun t ω => by ring
  have hintμ : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun lam : ℝ => Real.exp (-t * lam)) (Ici (0 : ℝ)) μ := by
    intro t ht
    show Integrable (fun lam : ℝ => Real.exp (-t * lam)) (μ.restrict (Ici (0 : ℝ)))
    rw [hres, hμ]
    refine pm_integrable hφ hw hw0 (exp_meas t) ?_
    exact Integrable.congr (hint t ht) (Eventually.of_forall fun ω => hcomm t ω)
  have hlap : ∀ t : ℝ, ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ
      = ∫ ω in Ioi (0 : ℝ), Real.exp (-t * ω ^ 2) * ω ^ (d - 1) * g ω := by
    intro t
    rw [hres, hμ, pm_int hφ hw hw0 (exp_meas t)]
    exact integral_congr_ae (Eventually.of_forall fun ω => (hcomm t ω).symm)
  have hd2 : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.2 hd) two_pos
  have hlimμ : Tendsto (fun t : ℝ =>
      t ^ ((d : ℝ) / 2) * ∫ lam in Ici (0 : ℝ), Real.exp (-t * lam) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 C) :=
    hlim.congr fun t => by rw [hlap t]
  have key := (karamata_laplace_tauberian hd2 hC hintμ hlimμ).comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  refine key.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun Ω hΩ => ?_)
  show (Ω ^ 2) ^ (-((d : ℝ) / 2)) * (μ (Icc (0 : ℝ) (Ω ^ 2))).toReal = _
  have hpw : (Ω ^ 2) ^ (-((d : ℝ) / 2)) = 1 / Ω ^ d := by
    have e : ((2 : ℕ) : ℝ) * (-((d : ℝ) / 2)) = -(d : ℝ) := by
      push_cast
      ring
    rw [← Real.rpow_natCast Ω 2, ← Real.rpow_mul hΩ.le, e, Real.rpow_neg hΩ.le,
      Real.rpow_natCast, one_div]
  have hmass : (μ (Icc (0 : ℝ) (Ω ^ 2))).toReal = ∫ ω in (0 : ℝ)..Ω, ω ^ (d - 1) * g ω := by
    have h1 : ∫ u, (Icc (0 : ℝ) (Ω ^ 2)).indicator (1 : ℝ → ℝ) u ∂μ
        = (μ (Icc (0 : ℝ) (Ω ^ 2))).toReal := integral_indicator_one measurableSet_Icc
    have hind : Measurable ((Icc (0 : ℝ) (Ω ^ 2)).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator measurableSet_Icc
    rw [← h1, hμ, pm_int hφ hw hw0 hind]
    have e : EqOn (fun ω : ℝ => ω ^ (d - 1) * g ω *
          (Icc (0 : ℝ) (Ω ^ 2)).indicator (1 : ℝ → ℝ) (ω ^ 2))
        ((Iic Ω).indicator fun ω => ω ^ (d - 1) * g ω) (Ioi (0 : ℝ)) := by
      intro ω hω
      have hω0 : (0 : ℝ) < ω := hω
      show ω ^ (d - 1) * g ω * (Icc (0 : ℝ) (Ω ^ 2)).indicator (1 : ℝ → ℝ) (ω ^ 2) = _
      by_cases h : ω ≤ Ω
      · have h2 : ω ^ 2 ∈ Icc (0 : ℝ) (Ω ^ 2) :=
          ⟨sq_nonneg ω, pow_le_pow_left₀ hω0.le h 2⟩
        rw [indicator_of_mem h2, indicator_of_mem (show ω ∈ Iic Ω from h), Pi.one_apply, mul_one]
      · have h2 : ω ^ 2 ∉ Icc (0 : ℝ) (Ω ^ 2) := fun h3 =>
          absurd h3.2 (not_le.2 (pow_lt_pow_left₀ (not_le.1 h) hΩ.le two_ne_zero))
        rw [indicator_of_notMem h2, indicator_of_notMem (show ω ∉ Iic Ω from h), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, intervalIntegral.integral_of_le hΩ.le]
  rw [hpw, hmass]

end WaveAmp
