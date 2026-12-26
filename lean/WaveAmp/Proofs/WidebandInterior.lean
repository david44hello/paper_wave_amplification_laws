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
# Theorem 2(b): Interior Depths, Interfaces, Basement Contact, and Goto's Problem 7.6

Proves part (b) of Theorem 2 (`thm:wideband`):
- At any depth `τ₀ ∈ (0, T]` with left and right Lebesgue limits `Z₋, Z₊ > 0` (`Z₊ = Z_b` at `τ₀ = T`),
  `lim_{Ω→∞} (1/Ω) ∫_0^Ω |v₂(τ₀, ω)|² dω = Z_b / (Z₋ + Z₊)` and
  `lim_{Ω→∞} (1/Ω) ∫_0^Ω |f₂(τ₀, ω)|² dω = Z_b Z₋ Z₊ / (Z₋ + Z₊)`.
- Unconditional Normalized Energy Density (NED) conservation for arbitrary `n`-layer stacks
  with arbitrary positive travel times `(τ₁, ..., τ_n) ∈ (0, ∞)^n` (all rational-dependence
  dimensions `1 ≤ d ≤ n`, resolving Goto Problem 7.6).
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace WaveAmp

/-! ### Private algebra -/

private lemma wb_alg_a (a b N D : ℂ) :
    (a * N / (D * a + N * b)).re =
      (normSq a * (starRingEnd ℂ N * D).re + normSq N * (starRingEnd ℂ a * b).re) /
        normSq (D * a + N * b) := by
  rw [Complex.div_re, ← add_div]
  congr 1
  simp only [normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma wb_alg_b (a b N D : ℂ) :
    (b * D / (D * a + N * b)).re =
      (normSq D * (starRingEnd ℂ a * b).re + normSq b * (starRingEnd ℂ N * D).re) /
        normSq (D * a + N * b) := by
  rw [Complex.div_re, ← add_div]
  congr 1
  simp only [normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma wb_flux_re (s v f : ℂ) (z : ℝ) :
    (starRingEnd ℂ (s / (z : ℂ) * f) * f + starRingEnd ℂ v * (s * (z : ℂ) * v)).re =
      s.re * (normSq f / z + z * normSq v) := by
  have e : starRingEnd ℂ (s / (z : ℂ) * f) * f + starRingEnd ℂ v * (s * (z : ℂ) * v) =
      starRingEnd ℂ s * ((normSq f / z : ℝ) : ℂ) + s * ((z * normSq v : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self]
    simp only [map_mul, map_div₀, Complex.conj_ofReal]
    ring
  rw [e, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.conj_re]
  ring

private lemma wb_sq_re_v (η z : ℝ) (v f : ℂ) :
    (starRingEnd ℂ ((η : ℂ) / (z : ℂ) * f) * v + starRingEnd ℂ v * ((η : ℂ) / (z : ℂ) * f)).re =
      2 * (η / z) * (starRingEnd ℂ v * f).re := by
  have e : ((η : ℂ) / (z : ℂ)) = ((η / z : ℝ) : ℂ) := (Complex.ofReal_div η z).symm
  rw [e]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma wb_sq_re_f (η z : ℝ) (v f : ℂ) :
    (starRingEnd ℂ ((η : ℂ) * (z : ℂ) * v) * f + starRingEnd ℂ f * ((η : ℂ) * (z : ℂ) * v)).re =
      2 * (η * z) * (starRingEnd ℂ v * f).re := by
  have e : ((η : ℂ) * (z : ℂ)) = ((η * z : ℝ) : ℂ) := (Complex.ofReal_mul η z).symm
  rw [e]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma wb_conj_mul_re (v : ℂ) : (starRingEnd ℂ v * v).re = normSq v := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private lemma wb_G_alg (E η z L v f : ℂ) (hz : z ≠ 0) :
    η * E * (f + -L * v) + E * (η * z * v + -L * (η / z * f)) =
      E * (η * ((z - L) * (v + f / z))) := by
  field_simp
  ring

/-- Real arithmetic of the final limit. -/
private lemma wb_eps {x L m θ ε a b r : ℝ} (hx : 0 ≤ x) (hL : 0 < L) (hm : 0 < m)
    (hθ : 0 < θ) (_ha0 : 0 ≤ a) (ha : a ≤ θ) (hb0 : 0 ≤ b) (hb : b ≤ θ) (hr0 : 0 ≤ r)
    (hr : r ≤ L + x)
    (h1 : θ * (1 + 1 / m) ≤ 1 / 4) (h2 : θ * (2 * L + 1 + L / m) ≤ ε / 4) (hε : 0 < ε)
    (h : x ≤ a * (r + L) + (1 + r / m) * b) : x < ε := by
  have i1 : a * (r + L) ≤ θ * (2 * L + x) := by
    have : a * (r + L) ≤ θ * (r + L) := mul_le_mul_of_nonneg_right ha (by linarith)
    have : θ * (r + L) ≤ θ * (2 * L + x) := mul_le_mul_of_nonneg_left (by linarith) hθ.le
    linarith
  have hrm : r / m ≤ (L + x) / m := (div_le_div_iff_of_pos_right hm).2 hr
  have hrm0 : 0 ≤ r / m := div_nonneg hr0 hm.le
  have i2 : (1 + r / m) * b ≤ (1 + (L + x) / m) * θ :=
    mul_le_mul (by linarith) hb hb0 (by linarith)
  have e : θ * (2 * L + x) + (1 + (L + x) / m) * θ =
      θ * (2 * L + 1 + L / m) + (θ * (1 + 1 / m)) * x := by
    field_simp
    ring
  have i3 : (θ * (1 + 1 / m)) * x ≤ 1 / 4 * x := mul_le_mul_of_nonneg_right h1 hx
  linarith

private lemma wb_window_alg {e₁ e₂ g A B : ℝ} (h1 : 0 < e₁) (h : e₁ * g ≤ e₂ * A + e₁ * B) :
    g ≤ e₂ / e₁ * A + B := by
  have : g = (e₁ * g) / e₁ := by field_simp
  rw [this, div_le_iff₀ h1]
  have e : (e₂ / e₁ * A + B) * e₁ = e₂ * A + e₁ * B := by field_simp
  rw [e]
  exact h

private lemma wb_mob (v f w g : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    v * w / (g * v + w * f) = 1 / (g / w + f / v) := by
  have e : g / w + f / v = (g * v + w * f) / (v * w) := by field_simp
  rw [e, one_div_div]

private lemma wb_imp (v f w g : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    f * g / (g * v + w * f) = (f / v * (g / w)) * (1 / (g / w + f / v)) := by
  rw [← wb_mob v f w g hv hw]
  field_simp

private lemma wb_ned_alg {Z b : ℝ} (hZ : 0 < Z) :
    Z * ((1 / 2) * (b / (Z + Z)) + 1 / (2 * Z ^ 2) * (b * Z * Z / (Z + Z))) = b / 2 := by
  field_simp

/-! ### Primitives of integrable functions -/

/-- `p` is a primitive of the integrable function `p'` on `[0, ℓ]`. -/
private structure WbPrim (ℓ : ℝ) (p p' : ℝ → ℂ) : Prop where
  int : IntervalIntegrable p' volume 0 ℓ
  eq : ∀ t ∈ Icc (0 : ℝ) ℓ, p t = p 0 + ∫ x in (0 : ℝ)..t, p' x

private lemma wb_ac {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, f t) a b := by
  have hr : IntervalIntegrable (fun x => Complex.reCLM (f x)) volume a b :=
    ⟨Complex.reCLM.integrable_comp h.1, Complex.reCLM.integrable_comp h.2⟩
  have hi : IntervalIntegrable (fun x => Complex.imCLM (f x)) volume a b :=
    ⟨Complex.imCLM.integrable_comp h.1, Complex.imCLM.integrable_comp h.2⟩
  have h1 := Complex.isometry_ofReal.lipschitz.comp_absolutelyContinuousOnInterval
    (hr.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have h2 := Complex.isometry_ofReal.lipschitz.comp_absolutelyContinuousOnInterval
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have h3 := h1.add (h2.const_smul Complex.I)
  refine h3.congr (fun x hx => ?_)
  have hsub : IntervalIntegrable f volume a x :=
    h.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  have e1 := Complex.reCLM.intervalIntegral_comp_comm hsub
  have e2 := Complex.imCLM.intervalIntegral_comp_comm hsub
  change ((∫ t in a..x, Complex.reCLM (f t) : ℝ) : ℂ) +
    Complex.I * ((∫ t in a..x, Complex.imCLM (f t) : ℝ) : ℂ) = ∫ t in a..x, f t
  rw [e1, e2, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I]
  exact Complex.re_add_im _

private lemma wb_prim_ac {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') :
    AbsolutelyContinuousOnInterval (fun x => p 0 + ∫ t in (0 : ℝ)..x, p' t) 0 ℓ := by
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => p 0) 0 ℓ :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have h1 := h0.add (wb_ac h.int)
  exact h1

private lemma wb_prim_cont {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') :
    ContinuousOn p (uIcc 0 ℓ) :=
  (wb_prim_ac h).continuousOn.congr (fun x hx => h.eq x (by rwa [uIcc_of_le hℓ] at hx))

private lemma wb_prim_congr {ℓ : ℝ} {p p' q q' : ℝ → ℂ} (h : WbPrim ℓ p p')
    (h1 : ∀ x, p x = q x) (h2 : ∀ x, p' x = q' x) : WbPrim ℓ q q' := by
  obtain rfl : p = q := funext h1
  obtain rfl : p' = q' := funext h2
  exact h

private lemma wb_prim_mul {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {p p' q q' : ℝ → ℂ}
    (hp : WbPrim ℓ p p') (hq : WbPrim ℓ q q') :
    WbPrim ℓ (fun t => p t * q t) (fun t => p' t * q t + p t * q' t) := by
  have hint : IntervalIntegrable (fun t => p' t * q t + p t * q' t) volume 0 ℓ :=
    (hp.int.mul_continuousOn (wb_prim_cont hℓ hq)).add
      (hq.int.continuousOn_mul (wb_prim_cont hℓ hp))
  refine ⟨hint, fun t ht => ?_⟩
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 ℓ := by
    rw [uIcc_of_le ht.1, uIcc_of_le hℓ]
    exact Icc_subset_Icc_right ht.2
  have hR0 := (((wb_prim_ac hp).smul (wb_prim_ac hq)).sub (wb_ac hint)).mono hsub
  have hR : AbsolutelyContinuousOnInterval
      (fun x => (p 0 + ∫ u in (0 : ℝ)..x, p' u) * (q 0 + ∫ u in (0 : ℝ)..x, q' u) -
        ∫ u in (0 : ℝ)..x, (p' u * q u + p u * q' u)) 0 t :=
    hR0.congr (fun x _ => rfl)
  have hd : ∀ᵐ x, x ∈ uIcc (0 : ℝ) t → HasDerivAt
      (fun x => (p 0 + ∫ u in (0 : ℝ)..x, p' u) * (q 0 + ∫ u in (0 : ℝ)..x, q' u) -
        ∫ u in (0 : ℝ)..x, (p' u * q u + p u * q' u)) 0 x := by
    filter_upwards [hp.int.ae_hasDerivAt_integral, hq.int.ae_hasDerivAt_integral,
      hint.ae_hasDerivAt_integral] with x h1 h2 h3 hx
    have hx' := hsub hx
    have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) ℓ := left_mem_uIcc
    have hxI : x ∈ Icc (0 : ℝ) ℓ := by rwa [uIcc_of_le hℓ] at hx'
    have d1 : HasDerivAt (fun x => p 0 + ∫ u in (0 : ℝ)..x, p' u) (p' x) x :=
      (h1 hx' 0 h0).const_add (p 0)
    have d2 : HasDerivAt (fun x => q 0 + ∫ u in (0 : ℝ)..x, q' u) (q' x) x :=
      (h2 hx' 0 h0).const_add (q 0)
    have key : p' x * (q 0 + ∫ u in (0 : ℝ)..x, q' u) + (p 0 + ∫ u in (0 : ℝ)..x, p' u) * q' x -
        (p' x * q x + p x * q' x) = 0 := by
      rw [← hp.eq x hxI, ← hq.eq x hxI]
      ring
    exact HasDerivAt.congr_deriv ((d1.mul d2).sub (h3 hx' 0 h0)) key
  obtain ⟨C, hC⟩ := hR.const_of_ae_hasDerivAt_zero hd
  have e1 : (p 0 + ∫ u in (0 : ℝ)..t, p' u) * (q 0 + ∫ u in (0 : ℝ)..t, q' u) -
      ∫ u in (0 : ℝ)..t, (p' u * q u + p u * q' u) = C := hC t right_mem_uIcc
  have e0 : (p 0 + ∫ u in (0 : ℝ)..(0 : ℝ), p' u) * (q 0 + ∫ u in (0 : ℝ)..(0 : ℝ), q' u) -
      ∫ u in (0 : ℝ)..(0 : ℝ), (p' u * q u + p u * q' u) = C := hC 0 left_mem_uIcc
  rw [intervalIntegral.integral_same, intervalIntegral.integral_same,
    intervalIntegral.integral_same, add_zero, add_zero, sub_zero] at e0
  rw [← hp.eq t ht, ← hq.eq t ht] at e1
  change p t * q t = p 0 * q 0 + ∫ u in (0 : ℝ)..t, (p' u * q u + p u * q' u)
  linear_combination e1 - e0

private lemma wb_prim_int {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) : IntervalIntegrable p' volume a b := by
  refine h.int.mono_set ?_
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

private lemma wb_prim_sub {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) : p b = p a + ∫ x in a..b, p' x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (wb_prim_int h le_rfl ha (hab.trans hb)) (wb_prim_int h ha hab hb)
  rw [h.eq b ⟨ha.trans hab, hb⟩, h.eq a ⟨ha, hab.trans hb⟩, ← h1]
  ring

private lemma wb_prim_re {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) :
    (p b).re = (p a).re + ∫ x in a..b, (p' x).re := by
  have e := Complex.reCLM.intervalIntegral_comp_comm (wb_prim_int h ha hab hb)
  have e' : ∫ x in a..b, (p' x).re = (∫ x in a..b, p' x).re := e
  rw [e', wb_prim_sub h ha hab hb, Complex.add_re]

private lemma wb_prim_re_mono {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p')
    (h0 : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ (p' x).re) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) : (p a).re ≤ (p b).re := by
  have h1 : 0 ≤ ∫ x in a..b, (p' x).re :=
    intervalIntegral.integral_nonneg hab (fun x hx => h0 x ⟨ha.trans hx.1, hx.2.trans hb⟩)
  rw [wb_prim_re h ha hab hb]
  linarith

private lemma wb_prim_re_lt {ℓ : ℝ} (hℓ : 0 < ℓ) {p p' : ℝ → ℂ} (h : WbPrim ℓ p p')
    (h0 : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < (p' x).re) : (p 0).re < (p ℓ).re := by
  have hi : IntervalIntegrable (fun x => (p' x).re) volume 0 ℓ :=
    ⟨Complex.reCLM.integrable_comp h.int.1, Complex.reCLM.integrable_comp h.int.2⟩
  have h1 : 0 < ∫ x in (0 : ℝ)..ℓ, (p' x).re :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hi
      (fun x hx => h0 x ⟨hx.1.le, hx.2.le⟩) hℓ
  rw [wb_prim_re h le_rfl hℓ.le le_rfl]
  linarith

private lemma wb_prim_conj {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') :
    WbPrim ℓ (fun t => starRingEnd ℂ (p t)) (fun t => starRingEnd ℂ (p' t)) := by
  have hi : IntervalIntegrable (fun t => starRingEnd ℂ (p' t)) volume 0 ℓ :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.int.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp h.int.2⟩
  refine ⟨hi, fun t ht => ?_⟩
  have e := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (wb_prim_int h le_rfl ht.1 ht.2)
  have e' : ∫ x in (0 : ℝ)..t, starRingEnd ℂ (p' x) =
    starRingEnd ℂ (∫ x in (0 : ℝ)..t, p' x) := e
  change starRingEnd ℂ (p t) = starRingEnd ℂ (p 0) + ∫ x in (0 : ℝ)..t, starRingEnd ℂ (p' x)
  rw [e', ← map_add, ← h.eq t ht]

private lemma wb_prim_const_mul {ℓ : ℝ} {p p' : ℝ → ℂ} (c : ℂ) (h : WbPrim ℓ p p') :
    WbPrim ℓ (fun t => c * p t) (fun t => c * p' t) := by
  refine ⟨h.int.const_mul c, fun t ht => ?_⟩
  change c * p t = c * p 0 + ∫ x in (0 : ℝ)..t, c * p' x
  rw [intervalIntegral.integral_const_mul, ← mul_add, ← h.eq t ht]

private lemma wb_prim_add {ℓ : ℝ} {p p' q q' : ℝ → ℂ} (hp : WbPrim ℓ p p')
    (hq : WbPrim ℓ q q') : WbPrim ℓ (fun t => p t + q t) (fun t => p' t + q' t) := by
  refine ⟨hp.int.add hq.int, fun t ht => ?_⟩
  change p t + q t = p 0 + q 0 + ∫ x in (0 : ℝ)..t, (p' x + q' x)
  rw [intervalIntegral.integral_add (wb_prim_int hp le_rfl ht.1 ht.2)
    (wb_prim_int hq le_rfl ht.1 ht.2)]
  linear_combination hp.eq t ht + hq.eq t ht

private lemma wb_prim_rev {ℓ : ℝ} {p p' : ℝ → ℂ} (h : WbPrim ℓ p p') :
    WbPrim ℓ (fun t => p (ℓ - t)) (fun t => -p' (ℓ - t)) := by
  have hi := h.int.comp_sub_left ℓ
  rw [sub_zero, sub_self] at hi
  refine ⟨hi.symm.neg, fun t ht => ?_⟩
  have e : ∫ x in (0 : ℝ)..t, -p' (ℓ - x) = -∫ x in (ℓ - t)..ℓ, p' x := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left p' ℓ, sub_zero]
  have e2 := wb_prim_sub h (a := ℓ - t) (b := ℓ) (by linarith [ht.2]) (by linarith [ht.1]) le_rfl
  change p (ℓ - t) = p (ℓ - 0) + ∫ x in (0 : ℝ)..t, -p' (ℓ - x)
  rw [e, sub_zero]
  linear_combination (-1 : ℂ) * e2

private lemma wb_prim_exp (η ℓ : ℝ) :
    WbPrim ℓ (fun t => ((Real.exp (η * t) : ℝ) : ℂ))
      (fun t => (η : ℂ) * ((Real.exp (η * t) : ℝ) : ℂ)) := by
  have hc : Continuous (fun t : ℝ => (η : ℂ) * ((Real.exp (η * t) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => ((Real.exp (η * t) : ℝ) : ℂ))
      ((η : ℂ) * ((Real.exp (η * x) : ℝ) : ℂ)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (η * t)) (Real.exp (η * x) * (η * 1)) x :=
      ((hasDerivAt_id' x).const_mul η).exp
    refine h1.ofReal_comp.congr_deriv ?_
    rw [mul_one, Complex.ofReal_mul, mul_comm]
  refine ⟨hc.intervalIntegrable 0 ℓ, fun t _ => ?_⟩
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => hder x) (hc.intervalIntegrable 0 t)
  change ((Real.exp (η * t) : ℝ) : ℂ) = ((Real.exp (η * 0) : ℝ) : ℂ) +
    ∫ x in (0 : ℝ)..t, (η : ℂ) * ((Real.exp (η * x) : ℝ) : ℂ)
  rw [e]
  ring

/-! ### The increasing first-order system -/

/-- `v' = (s / z) f`, `f' = s z v` on `[0, ℓ]`. -/
private structure WbSys (z : ℝ → ℝ) (s : ℂ) (ℓ : ℝ) (v f : ℝ → ℂ) : Prop where
  hv : WbPrim ℓ v (fun t => s / (z t : ℂ) * f t)
  hf : WbPrim ℓ f (fun t => s * (z t : ℂ) * v t)

/-- Uniform two-sided bounds, valid everywhere. -/
private structure WbZ (z : ℝ → ℝ) (m M : ℝ) : Prop where
  hm : 0 < m
  meas : Measurable z
  lo : ∀ t, m ≤ z t
  hi : ∀ t, z t ≤ M

private lemma wb_z_pos {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (t : ℝ) : 0 < z t :=
  hz.hm.trans_le (hz.lo t)

private lemma wb_flux_zero {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {s : ℂ} (hs : s.re = 0)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {v f : ℝ → ℂ} (h : WbSys z s ℓ v f) :
    (starRingEnd ℂ (v ℓ) * f ℓ).re = (starRingEnd ℂ (v 0) * f 0).re := by
  have hp := wb_prim_re (wb_prim_mul hℓ (wb_prim_conj h.hv) h.hf) le_rfl hℓ le_rfl
  have e : ∀ x : ℝ, (starRingEnd ℂ (s / (z x : ℂ) * f x) * f x +
      starRingEnd ℂ (v x) * (s * (z x : ℂ) * v x)).re = 0 := by
    intro x
    rw [wb_flux_re, hs, zero_mul]
  simp only [e, intervalIntegral.integral_zero, add_zero] at hp
  exact hp

private lemma wb_flux_mono {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {s : ℂ} (hs : 0 ≤ s.re)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {v f : ℝ → ℂ} (h : WbSys z s ℓ v f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ℓ) :
    (starRingEnd ℂ (v 0) * f 0).re ≤ (starRingEnd ℂ (v t) * f t).re := by
  have hn : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ (starRingEnd ℂ (s / (z x : ℂ) * f x) * f x +
      starRingEnd ℂ (v x) * (s * (z x : ℂ) * v x)).re := by
    intro x _
    rw [wb_flux_re]
    exact mul_nonneg hs (add_nonneg (div_nonneg (normSq_nonneg _) (wb_z_pos hz x).le)
      (mul_nonneg (wb_z_pos hz x).le (normSq_nonneg _)))
  have H := wb_prim_re_mono (wb_prim_mul hℓ (wb_prim_conj h.hv) h.hf) hn
    (a := 0) (b := t) le_rfl ht.1 ht.2
  exact H

private lemma wb_flux_lt {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {s : ℂ} (hs : 0 < s.re)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {v f : ℝ → ℂ} (h : WbSys z s ℓ v f)
    (hne : ∀ t ∈ Icc (0 : ℝ) ℓ, ¬ (v t = 0 ∧ f t = 0)) :
    (starRingEnd ℂ (v 0) * f 0).re < (starRingEnd ℂ (v ℓ) * f ℓ).re := by
  have hn : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < (starRingEnd ℂ (s / (z x : ℂ) * f x) * f x +
      starRingEnd ℂ (v x) * (s * (z x : ℂ) * v x)).re := by
    intro x hx
    rw [wb_flux_re]
    have hzx := wb_z_pos hz x
    refine mul_pos hs ?_
    by_cases hv : v x = 0
    · have hf : f x ≠ 0 := fun hf => hne x hx ⟨hv, hf⟩
      exact add_pos_of_pos_of_nonneg (div_pos (normSq_pos.2 hf) hzx)
        (mul_nonneg hzx.le (normSq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (div_nonneg (normSq_nonneg _) hzx.le)
        (mul_pos hzx (normSq_pos.2 hv))
  have H := wb_prim_re_lt hℓ (wb_prim_mul hℓ.le (wb_prim_conj h.hv) h.hf) hn
  exact H

private lemma wb_norm_le_of_re {a b : ℂ}
    (h : (starRingEnd ℂ a * a).re ≤ (starRingEnd ℂ b * b).re) : ‖a‖ ≤ ‖b‖ := by
  rw [wb_conj_mul_re, wb_conj_mul_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- On the real axis both `‖v‖` and `‖f‖` are nondecreasing. -/
private lemma wb_sys_mono {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {η : ℝ} (hη : 0 < η)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {v f : ℝ → ℂ} (h : WbSys z (η : ℂ) ℓ v f)
    (h0 : 0 ≤ (starRingEnd ℂ (v 0) * f 0).re) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) ℓ) :
    ‖v a‖ ≤ ‖v ℓ‖ ∧ ‖f a‖ ≤ ‖f ℓ‖ := by
  have hη' : 0 ≤ ((η : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact hη.le
  have hfl : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ (starRingEnd ℂ (v x) * f x).re :=
    fun x hx => h0.trans (wb_flux_mono hz hη' hℓ h hx)
  have hn1 : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ (starRingEnd ℂ ((η : ℂ) / (z x : ℂ) * f x) * v x +
      starRingEnd ℂ (v x) * ((η : ℂ) / (z x : ℂ) * f x)).re := by
    intro x hx
    rw [wb_sq_re_v]
    exact mul_nonneg (mul_nonneg zero_le_two (div_nonneg hη.le (wb_z_pos hz x).le)) (hfl x hx)
  have hn2 : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ (starRingEnd ℂ ((η : ℂ) * (z x : ℂ) * v x) * f x +
      starRingEnd ℂ (f x) * ((η : ℂ) * (z x : ℂ) * v x)).re := by
    intro x hx
    rw [wb_sq_re_f]
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hη.le (wb_z_pos hz x).le)) (hfl x hx)
  have H1 := wb_prim_re_mono (wb_prim_mul hℓ (wb_prim_conj h.hv) h.hv) hn1
    (a := a) (b := ℓ) ha.1 ha.2 le_rfl
  have H2 := wb_prim_re_mono (wb_prim_mul hℓ (wb_prim_conj h.hf) h.hf) hn2
    (a := a) (b := ℓ) ha.1 ha.2 le_rfl
  exact ⟨wb_norm_le_of_re H1, wb_norm_le_of_re H2⟩

private lemma wb_bdd_int {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (h : ∀ t, ‖g t‖ ≤ C)
    (a b : ℝ) : IntervalIntegrable g volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
    hg.aestronglyMeasurable (Eventually.of_forall h)

private lemma wb_abs_int {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (L a b : ℝ) :
    IntervalIntegrable (fun t => |z t - L|) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => M + |L|) intervalIntegrable_const
    (continuous_abs.measurable.comp (hz.meas.sub_const L)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  change ‖|z t - L|‖ ≤ M + |L|
  have h1 := wb_z_pos hz t
  have h2 := hz.hi t
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  constructor
  · linarith [le_abs_self L]
  · linarith [neg_abs_le L]

/-- Window estimate for `f - L v` at the right end point. -/
private lemma wb_window {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {η L : ℝ} (hη : 0 < η)
    (hL : 0 < L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {v f : ℝ → ℂ} (h : WbSys z (η : ℂ) ℓ v f)
    (h0 : 0 ≤ (starRingEnd ℂ (v 0) * f 0).re) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) ℓ) :
    ‖f ℓ + -(L : ℂ) * v ℓ‖ ≤ Real.exp (η * a) / Real.exp (η * ℓ) * (‖f ℓ‖ + L * ‖v ℓ‖) +
      η * (‖v ℓ‖ + ‖f ℓ‖ / m) * ∫ t in a..ℓ, |z t - L| := by
  have hG := wb_prim_mul hℓ (wb_prim_exp η ℓ)
    (wb_prim_add h.hf (wb_prim_const_mul (-(L : ℂ)) h.hv))
  have hGa := wb_prim_sub hG ha.1 ha.2 le_rfl
  have hnL : ‖-(L : ℂ)‖ = L := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hnE : ∀ t : ℝ, ‖((Real.exp (η * t) : ℝ) : ℂ)‖ = Real.exp (η * t) := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hvf := wb_sys_mono hz hη hℓ h h0 ha
  have b1 : ‖((Real.exp (η * a) : ℝ) : ℂ) * (f a + -(L : ℂ) * v a)‖ ≤
      Real.exp (η * a) * (‖f ℓ‖ + L * ‖v ℓ‖) := by
    rw [norm_mul, hnE]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnL]
    exact add_le_add hvf.2 (mul_le_mul_of_nonneg_left hvf.1 hL.le)
  have b2 : ‖∫ t in a..ℓ, ((η : ℂ) * ((Real.exp (η * t) : ℝ) : ℂ) * (f t + -(L : ℂ) * v t) +
      ((Real.exp (η * t) : ℝ) : ℂ) * ((η : ℂ) * (z t : ℂ) * v t +
        -(L : ℂ) * ((η : ℂ) / (z t : ℂ) * f t)))‖ ≤
      ∫ t in a..ℓ, Real.exp (η * ℓ) * (η * (‖v ℓ‖ + ‖f ℓ‖ / m)) * |z t - L| := by
    refine intervalIntegral.norm_integral_le_of_norm_le ha.2 (Eventually.of_forall fun t ht => ?_)
      ((wb_abs_int hz L a ℓ).const_mul _)
    have hzt := wb_z_pos hz t
    have htI : t ∈ Icc (0 : ℝ) ℓ := ⟨ha.1.trans ht.1.le, ht.2⟩
    have hvt := wb_sys_mono hz hη hℓ h h0 htI
    try dsimp only
    rw [wb_G_alg _ _ _ _ _ _ (Complex.ofReal_ne_zero.2 hzt.ne'), norm_mul, norm_mul, norm_mul,
      hnE, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have c1 : ‖v t + f t / (z t : ℂ)‖ ≤ ‖v ℓ‖ + ‖f ℓ‖ / m := by
      refine (norm_add_le _ _).trans (add_le_add hvt.1 ?_)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzt]
      exact div_le_div₀ (norm_nonneg _) hvt.2 hz.hm (hz.lo t)
    have c2 : Real.exp (η * t) ≤ Real.exp (η * ℓ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hη.le)
    have c3 : η * (|z t - L| * ‖v t + f t / (z t : ℂ)‖) ≤
        η * (|z t - L| * (‖v ℓ‖ + ‖f ℓ‖ / m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 (abs_nonneg _)) hη.le
    calc Real.exp (η * t) * (η * (|z t - L| * ‖v t + f t / (z t : ℂ)‖))
        ≤ Real.exp (η * ℓ) * (η * (|z t - L| * (‖v ℓ‖ + ‖f ℓ‖ / m))) :=
          mul_le_mul c2 c3 (mul_nonneg hη.le (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
            (Real.exp_pos _).le
      _ = Real.exp (η * ℓ) * (η * (‖v ℓ‖ + ‖f ℓ‖ / m)) * |z t - L| := by ring
  rw [intervalIntegral.integral_const_mul] at b2
  refine wb_window_alg (Real.exp_pos (η * ℓ)) ?_
  have e : Real.exp (η * ℓ) * ‖f ℓ + -(L : ℂ) * v ℓ‖ =
      ‖((Real.exp (η * ℓ) : ℝ) : ℂ) * (f ℓ + -(L : ℂ) * v ℓ)‖ := by rw [norm_mul, hnE]
  rw [e]
  have hGa' : ((Real.exp (η * ℓ) : ℝ) : ℂ) * (f ℓ + -(L : ℂ) * v ℓ) =
      ((Real.exp (η * a) : ℝ) : ℂ) * (f a + -(L : ℂ) * v a) +
      ∫ t in a..ℓ, ((η : ℂ) * ((Real.exp (η * t) : ℝ) : ℂ) * (f t + -(L : ℂ) * v t) +
      ((Real.exp (η * t) : ℝ) : ℂ) * ((η : ℂ) * (z t : ℂ) * v t +
        -(L : ℂ) * ((η : ℂ) / (z t : ℂ) * f t))) := hGa
  rw [hGa']
  refine (norm_add_le _ _).trans (add_le_add b1 (b2.trans (le_of_eq ?_)))
  ring
/-- High-frequency limit of the impedance `f / v` at a Lebesgue point. -/
private lemma wb_ratio_lim {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {L b ℓ : ℝ} (hL : 0 < L)
    (hb : 0 ≤ b) (hℓ : 0 < ℓ) {v f : ℝ → ℝ → ℂ}
    (h : ∀ η : ℝ, WbSys z (η : ℂ) ℓ (v η) (f η)) (hv0 : ∀ η, v η 0 = 1)
    (hf0 : ∀ η, f η 0 = (b : ℂ))
    (hleb : Tendsto (fun h : ℝ => (1 / h) * ∫ t in (ℓ - h)..ℓ, |z t - L|)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun η : ℝ => f η ℓ / v η ℓ) atTop (𝓝 (L : ℂ)) := by
  have hm := hz.hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hκ : 0 < 1 + 1 / m := by positivity
  have hK : 0 < 2 * L + 1 + L / m := by positivity
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ * (1 + 1 / m) ≤ 1 / 4 ∧
      θ * (2 * L + 1 + L / m) ≤ ε / 4 := by
    refine ⟨min (1 / 4 / (1 + 1 / m)) (ε / 4 / (2 * L + 1 + L / m)),
      lt_min (by positivity) (by positivity), ?_, ?_⟩
    · exact (le_div_iff₀ hκ).1 (min_le_left _ _)
    · exact (le_div_iff₀ hK).1 (min_le_right _ _)
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, Real.exp (-R) < θ ∧ 0 < R :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hθ)).and
      (eventually_gt_atTop (0 : ℝ))).exists
  have hh0 : Tendsto (fun η : ℝ => R / η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh : Tendsto (fun η : ℝ => R / η) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hh0, (eventually_gt_atTop (0 : ℝ)).mono
      (fun η hη => div_pos hR2 hη)⟩
  have hd := (hleb.comp hh).eventually (Iio_mem_nhds (div_pos hθ hR2))
  filter_upwards [hd, hh0.eventually (Iio_mem_nhds hℓ), eventually_gt_atTop (0 : ℝ)]
    with η hη1 hη2 hη
  have hη1' : (1 / (R / η)) * ∫ t in (ℓ - R / η)..ℓ, |z t - L| < θ / R := hη1
  have hη2' : R / η < ℓ := hη2
  have hRη : 0 < R / η := div_pos hR2 hη
  have h0 : 0 ≤ (starRingEnd ℂ (v η 0) * f η 0).re := by
    rw [hv0, hf0, map_one, one_mul, Complex.ofReal_re]
    exact hb
  have ha : ℓ - R / η ∈ Icc (0 : ℝ) ℓ := ⟨by linarith, by linarith⟩
  have hw := wb_window hz hη hL hℓ.le (h η) h0 ha
  have hv1 : 1 ≤ ‖v η ℓ‖ := by
    have := (wb_sys_mono hz hη hℓ.le (h η) h0 (a := 0) ⟨le_rfl, hℓ.le⟩).1
    rwa [hv0, norm_one] at this
  have hvp : 0 < ‖v η ℓ‖ := lt_of_lt_of_le one_pos hv1
  have hvne : v η ℓ ≠ 0 := norm_pos_iff.1 hvp
  set I : ℝ := ∫ t in (ℓ - R / η)..ℓ, |z t - L| with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ha.2 (fun _ _ => abs_nonneg _)
  have hexp : Real.exp (η * (ℓ - R / η)) / Real.exp (η * ℓ) = Real.exp (-R) := by
    rw [← Real.exp_sub]
    congr 1
    have e : η * (R / η) = R := mul_div_cancel₀ R hη.ne'
    linear_combination (-1 : ℝ) * e
  rw [hexp] at hw
  have hbI : η * I ≤ θ := by
    have e : η * I = R * ((1 / (R / η)) * I) := by
      rw [one_div_div, ← mul_assoc, mul_div_cancel₀ _ hR2.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left hη1'.le hR2.le
    rwa [mul_div_cancel₀ _ hR2.ne'] at this
  have ex : f η ℓ / v η ℓ - (L : ℂ) = (f η ℓ + -(L : ℂ) * v η ℓ) / v η ℓ := by
    rw [eq_div_iff hvne, sub_mul, div_mul_cancel₀ _ hvne]
    ring
  have hx : ‖f η ℓ / v η ℓ - (L : ℂ)‖ ≤
      Real.exp (-R) * (‖f η ℓ / v η ℓ‖ + L) + (1 + ‖f η ℓ / v η ℓ‖ / m) * (η * I) := by
    rw [ex, norm_div, div_le_iff₀ hvp, norm_div]
    refine hw.trans (le_of_eq ?_)
    have hq : ‖f η ℓ‖ = ‖f η ℓ‖ / ‖v η ℓ‖ * ‖v η ℓ‖ := (div_mul_cancel₀ _ hvp.ne').symm
    generalize ‖f η ℓ‖ / ‖v η ℓ‖ = q at hq ⊢
    rw [hq]
    ring
  rw [dist_eq_norm]
  have hr : ‖f η ℓ / v η ℓ‖ ≤ L + ‖f η ℓ / v η ℓ - (L : ℂ)‖ := by
    have := norm_add_le (L : ℂ) (f η ℓ / v η ℓ - (L : ℂ))
    rwa [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL] at this
  exact wb_eps (norm_nonneg _) hL hm hθ (Real.exp_pos _).le hR1.le (mul_nonneg hη.le hI0) hbI
    (norm_nonneg _) hr hθ1 hθ2 hε hx

/-! ### Fundamental matrices -/

private noncomputable def wbM (z : ℝ → ℝ) (s : ℂ) (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(s / (z τ : ℂ)); -(s * (z τ : ℂ)), 0]

private lemma wbM_00 (z : ℝ → ℝ) (s : ℂ) (τ : ℝ) : wbM z s τ 0 0 = 0 := by simp [wbM]
private lemma wbM_01 (z : ℝ → ℝ) (s : ℂ) (τ : ℝ) : wbM z s τ 0 1 = -(s / (z τ : ℂ)) := by
  simp [wbM]
private lemma wbM_10 (z : ℝ → ℝ) (s : ℂ) (τ : ℝ) : wbM z s τ 1 0 = -(s * (z τ : ℂ)) := by
  simp [wbM]
private lemma wbM_11 (z : ℝ → ℝ) (s : ℂ) (τ : ℝ) : wbM z s τ 1 1 = 0 := by simp [wbM]

private lemma wb_fin2 {p : Fin 2 → Fin 2 → Prop} (h00 : p 0 0) (h01 : p 0 1) (h10 : p 1 0)
    (h11 : p 1 1) : ∀ i j, p i j :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩, Fin.forall_fin_two.2 ⟨h10, h11⟩⟩

private lemma wbM_meas {z : ℝ → ℝ} (hz : Measurable z) (s : ℂ) :
    ∀ i j : Fin 2, Measurable (fun τ => wbM z s τ i j) := by
  have hc : Measurable (fun τ => (z τ : ℂ)) := Complex.measurable_ofReal.comp hz
  refine wb_fin2 (p := fun i j => Measurable (fun τ => wbM z s τ i j)) ?_ ?_ ?_ ?_
  · simp only [wbM_00]
    exact measurable_const
  · simp only [wbM_01]
    exact (measurable_const.div hc).neg
  · simp only [wbM_10]
    exact (measurable_const.mul hc).neg
  · simp only [wbM_11]
    exact measurable_const

private lemma wb_bd_nonneg {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) :
    0 ≤ ‖s‖ / m ∧ 0 ≤ ‖s‖ * M :=
  ⟨div_nonneg (norm_nonneg _) hz.hm.le,
    mul_nonneg (norm_nonneg _) (hz.hm.le.trans ((hz.lo 0).trans (hz.hi 0)))⟩

private lemma wbM_bound {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) (τ : ℝ) :
    ∀ i j : Fin 2, ‖wbM z s τ i j‖ ≤ ‖s‖ / m + ‖s‖ * M := by
  obtain ⟨h1, h2⟩ := wb_bd_nonneg hz s
  have hzt := wb_z_pos hz τ
  have hn : ‖(z τ : ℂ)‖ = z τ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzt]
  refine wb_fin2 (p := fun i j => ‖wbM z s τ i j‖ ≤ ‖s‖ / m + ‖s‖ * M) ?_ ?_ ?_ ?_
  · rw [wbM_00, norm_zero]
    exact add_nonneg h1 h2
  · rw [wbM_01, norm_neg, norm_div, hn]
    have := div_le_div_of_nonneg_left (norm_nonneg s) hz.hm (hz.lo τ)
    linarith
  · rw [wbM_10, norm_neg, norm_mul, hn]
    have := mul_le_mul_of_nonneg_left (hz.hi τ) (norm_nonneg s)
    linarith
  · rw [wbM_11, norm_zero]
    exact add_nonneg h1 h2

private lemma wb_pb_prim {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (j : Fin 2) :
    WbPrim ℓ (fun t => peanoBaker (wbM z s) t 0 j)
      (fun t => -(s / (z t : ℂ)) * peanoBaker (wbM z s) t 1 j) ∧
    WbPrim ℓ (fun t => peanoBaker (wbM z s) t 1 j)
      (fun t => -(s * (z t : ℂ)) * peanoBaker (wbM z s) t 0 j) := by
  obtain ⟨h1, h2⟩ := wb_bd_nonneg hz s
  obtain ⟨-, hvol, hac, -⟩ := peanoBaker_solves_ode hℓ (add_nonneg h1 h2)
    (wbM_meas hz.meas s) (fun τ _ => wbM_bound hz s τ)
  have m01 : Measurable (fun t => -(s / (z t : ℂ))) := by
    simpa only [wbM_01] using wbM_meas hz.meas s 0 1
  have m10 : Measurable (fun t => -(s * (z t : ℂ))) := by
    simpa only [wbM_10] using wbM_meas hz.meas s 1 0
  have b01 : ∀ t, ‖-(s / (z t : ℂ))‖ ≤ ‖s‖ / m + ‖s‖ * M := fun t => by
    simpa only [wbM_01] using wbM_bound hz s t 0 1
  have b10 : ∀ t, ‖-(s * (z t : ℂ))‖ ≤ ‖s‖ / m + ‖s‖ * M := fun t => by
    simpa only [wbM_10] using wbM_bound hz s t 1 0
  constructor
  · refine ⟨(wb_bdd_int m01 b01 0 ℓ).mul_continuousOn (hac 1 j).continuousOn, fun t ht => ?_⟩
    have e := hvol t ht 0 j
    have e0 : ∀ u, (wbM z s u * peanoBaker (wbM z s) u) 0 j =
        -(s / (z u : ℂ)) * peanoBaker (wbM z s) u 1 j := by
      intro u
      rw [Matrix.mul_apply, Fin.sum_univ_two, wbM_00, wbM_01, zero_mul, zero_add]
    simp only [e0] at e
    change peanoBaker (wbM z s) t 0 j = peanoBaker (wbM z s) 0 0 j + _
    rw [peanoBaker_zero]
    exact e
  · refine ⟨(wb_bdd_int m10 b10 0 ℓ).mul_continuousOn (hac 0 j).continuousOn, fun t ht => ?_⟩
    have e := hvol t ht 1 j
    have e0 : ∀ u, (wbM z s u * peanoBaker (wbM z s) u) 1 j =
        -(s * (z u : ℂ)) * peanoBaker (wbM z s) u 0 j := by
      intro u
      rw [Matrix.mul_apply, Fin.sum_univ_two, wbM_10, wbM_11, zero_mul, add_zero]
    simp only [e0] at e
    change peanoBaker (wbM z s) t 1 j = peanoBaker (wbM z s) 0 1 j + _
    rw [peanoBaker_zero]
    exact e

private lemma wb_pb_det {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    peanoBaker (wbM z s) t 0 0 * peanoBaker (wbM z s) t 1 1 -
      peanoBaker (wbM z s) t 0 1 * peanoBaker (wbM z s) t 1 0 = 1 := by
  obtain ⟨h1, h2⟩ := wb_bd_nonneg hz s
  have h := peanoBaker_det_eq_one_two ht (add_nonneg h1 h2)
    (wbM_meas hz.meas s) (fun τ _ => wbM_bound hz s τ)
    (fun τ _ => by rw [wbM_00, wbM_11, add_zero]) (τ := t) ⟨ht, le_rfl⟩
  rwa [Matrix.det_fin_two] at h

private lemma wb_pb_diff {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (i j : Fin 2) : Differentiable ℂ (fun s => peanoBaker (wbM z s) ℓ i j) := by
  rw [← differentiableOn_univ]
  refine peanoBaker_differentiableOn_param (A := fun s => wbM z s) hℓ isOpen_univ
    (fun s _ => wbM_meas hz.meas s)
    (fun τ _ => ?_) (fun s₀ _ => ?_) ⟨hℓ, le_rfl⟩ i j
  · refine wb_fin2 (p := fun i j => DifferentiableOn ℂ (fun s => wbM z s τ i j) univ) ?_ ?_ ?_ ?_
    · simp only [wbM_00]
      exact differentiableOn_const 0
    · simp only [wbM_01]
      exact (differentiableOn_id.div_const _).neg
    · simp only [wbM_10]
      exact (differentiableOn_id.mul_const _).neg
    · simp only [wbM_11]
      exact differentiableOn_const 0
  · have hM : 0 ≤ M := hz.hm.le.trans ((hz.lo 0).trans (hz.hi 0))
    have hm := hz.hm
    refine ⟨1, one_pos, (‖s₀‖ + 1) / m + (‖s₀‖ + 1) * M,
      add_nonneg (div_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hm.le)
        (mul_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hM), subset_univ _,
      fun s hs τ _ i j => (wbM_bound hz s τ i j).trans ?_⟩
    have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have h1 : ‖s - s₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hs
      have h2 := norm_add_le s₀ (s - s₀)
      rw [add_sub_cancel] at h2
      linarith
    exact add_le_add ((div_le_div_iff_of_pos_right hm).2 hs') (mul_le_mul_of_nonneg_right hs' hM)

private lemma wb_pb_conj {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (i j : Fin 2) : peanoBaker (wbM z (starRingEnd ℂ s)) ℓ i j =
      starRingEnd ℂ (peanoBaker (wbM z s) ℓ i j) := by
  obtain ⟨h1, h2⟩ := wb_bd_nonneg hz s
  refine peanoBaker_conj hℓ (add_nonneg h1 h2) (wbM_meas hz.meas s)
    (fun τ _ => wbM_bound hz s τ) (fun τ _ => ?_) ⟨hℓ, le_rfl⟩ i j
  refine wb_fin2 (p := fun i j => wbM z (starRingEnd ℂ s) τ i j =
    starRingEnd ℂ (wbM z s τ i j)) ?_ ?_ ?_ ?_
  · rw [wbM_00, wbM_00, map_zero]
  · rw [wbM_01, wbM_01, map_neg, map_div₀, Complex.conj_ofReal]
  · rw [wbM_10, wbM_10, map_neg, map_mul, Complex.conj_ofReal]
  · rw [wbM_11, wbM_11, map_zero]

/-- The Peano–Baker series ignores null sets. -/
private lemma wb_pb_congr {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ᵐ t : ℝ, 0 ≤ t → A t = B t) {τ : ℝ} (hτ : 0 ≤ τ) : peanoBaker A τ = peanoBaker B τ := by
  have key : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → peanoBakerTerm A n t = peanoBakerTerm B n t := by
    intro n
    induction n with
    | zero =>
      intro t _
      rfl
    | succ n ih =>
      intro t ht
      ext i j
      change (∫ u in (0 : ℝ)..t, (A u * peanoBakerTerm A n u) i j) =
        ∫ u in (0 : ℝ)..t, (B u * peanoBakerTerm B n u) i j
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h] with u hu hmem
      rw [uIoc_of_le ht] at hmem
      rw [hu hmem.1.le, ih u hmem.1.le]
  ext i j
  change (∑' n : ℕ, peanoBakerTerm A n τ i j) = ∑' n : ℕ, peanoBakerTerm B n τ i j
  simp only [key _ τ hτ]

/-! ### Clamped impedance -/

private noncomputable def wbCl (P : ImpedanceProfile1D) (t : ℝ) : ℝ :=
  max P.Z_min (min P.Z_max (P.Z t))

private lemma wb_cl_Z (P : ImpedanceProfile1D) : WbZ (wbCl P) P.Z_min P.Z_max where
  hm := P.hZ_min
  meas := measurable_const.max (measurable_const.min P.hZ_meas)
  lo := fun _ => le_max_left _ _
  hi := fun _ => max_le (P.hZ_b.1.trans P.hZ_b.2) (min_le_left _ _)

private lemma wb_shift_Z {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (c : ℝ) :
    WbZ (fun t => z (c + t)) m M where
  hm := hz.hm
  meas := hz.meas.comp (measurable_const.add measurable_id)
  lo := fun _ => hz.lo _
  hi := fun _ => hz.hi _

private lemma wb_refl_Z {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (c : ℝ) :
    WbZ (fun t => z (c - t)) m M where
  hm := hz.hm
  meas := hz.meas.comp (measurable_const.sub measurable_id)
  lo := fun _ => hz.lo _
  hi := fun _ => hz.hi _

private lemma wb_cl_ae (P : ImpedanceProfile1D) : ∀ᵐ t : ℝ, 0 ≤ t → P.Z t = wbCl P t := by
  have h := (ae_restrict_iff' measurableSet_Ici).1 P.hZ_bounds
  filter_upwards [h] with t ht h0
  obtain ⟨h1, h2⟩ := ht h0
  rw [wbCl, min_eq_right h2, max_eq_right h1]

private lemma wb_fm (P : ImpedanceProfile1D) (s : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    scalar1DFundMat P s τ = peanoBaker (wbM (wbCl P) s) τ := by
  refine wb_pb_congr ?_ hτ
  filter_upwards [wb_cl_ae P] with t ht h0
  rw [scalar1DMatrix, wbM, ht h0]

private lemma wb_fmFrom (P : ImpedanceProfile1D) (s : ℂ) {τ₀ u : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hu : 0 ≤ u) : scalar1DFundMatFrom P τ₀ s u =
      peanoBaker (wbM (fun t => wbCl P (τ₀ + t)) s) u := by
  refine wb_pb_congr ?_ hu
  have h := (measurePreserving_add_left (volume : Measure ℝ) τ₀).quasiMeasurePreserving.ae
    (wb_cl_ae P)
  filter_upwards [h] with t ht h0
  change scalar1DMatrix P s (τ₀ + t) = wbM (fun t => wbCl P (τ₀ + t)) s t
  rw [scalar1DMatrix, wbM, ht (add_nonneg hτ₀ h0)]

/-! ### The two half solutions -/

private lemma wb_one_00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by simp
private lemma wb_one_01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp
private lemma wb_one_10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp
private lemma wb_one_11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simp

private lemma wb_up {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∃ v f : ℝ → ℂ, WbSys z s ℓ v f ∧ v 0 = 1 ∧ f 0 = 0 ∧
      v ℓ = peanoBaker (wbM z s) ℓ 0 0 ∧ f ℓ = -peanoBaker (wbM z s) ℓ 1 0 ∧
      ∀ t ∈ Icc (0 : ℝ) ℓ, ¬ (v t = 0 ∧ f t = 0) := by
  obtain ⟨h1, h2⟩ := wb_pb_prim hz s hℓ 0
  refine ⟨fun t => peanoBaker (wbM z s) t 0 0, fun t => -1 * peanoBaker (wbM z s) t 1 0,
    ⟨?_, ?_⟩, ?_, ?_, rfl, ?_, ?_⟩
  · exact wb_prim_congr h1 (fun _ => rfl) (fun x => by
      try dsimp only
      ring)
  · exact wb_prim_congr (wb_prim_const_mul (-1) h2) (fun _ => rfl) (fun x => by
      try dsimp only
      ring)
  · change peanoBaker (wbM z s) 0 0 0 = 1
    rw [peanoBaker_zero, wb_one_00]
  · change -1 * peanoBaker (wbM z s) 0 1 0 = 0
    rw [peanoBaker_zero, wb_one_10, mul_zero]
  · change -1 * peanoBaker (wbM z s) ℓ 1 0 = -peanoBaker (wbM z s) ℓ 1 0
    ring
  · rintro t ht ⟨hv, hf⟩
    have hv' : peanoBaker (wbM z s) t 0 0 = 0 := hv
    have hf' : -1 * peanoBaker (wbM z s) t 1 0 = 0 := hf
    have hf'' : peanoBaker (wbM z s) t 1 0 = 0 := by linear_combination (-1 : ℂ) * hf'
    have hd := wb_pb_det hz s ht.1
    rw [hv', hf'', zero_mul, mul_zero, sub_zero] at hd
    exact zero_ne_one hd

private lemma wb_dn {z : ℝ → ℝ} {m M : ℝ} (hz : WbZ z m M) (s : ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (b : ℂ) :
    ∃ w g : ℝ → ℂ, WbSys (fun t => z (ℓ - t)) s ℓ w g ∧ w 0 = 1 ∧ g 0 = b ∧
      w ℓ = peanoBaker (wbM z s) ℓ 1 1 - b * peanoBaker (wbM z s) ℓ 0 1 ∧
      g ℓ = b * peanoBaker (wbM z s) ℓ 0 0 - peanoBaker (wbM z s) ℓ 1 0 := by
  obtain ⟨a1, a2⟩ := wb_pb_prim hz s hℓ 0
  obtain ⟨b1, b2⟩ := wb_pb_prim hz s hℓ 1
  have hd := wb_pb_det hz s hℓ
  set N : ℂ := peanoBaker (wbM z s) ℓ 1 1 - b * peanoBaker (wbM z s) ℓ 0 1 with hN
  set D : ℂ := b * peanoBaker (wbM z s) ℓ 0 0 - peanoBaker (wbM z s) ℓ 1 0 with hD
  have hV := wb_prim_rev (wb_prim_add (wb_prim_const_mul N a1) (wb_prim_const_mul D b1))
  have hF := wb_prim_rev (wb_prim_add (wb_prim_const_mul N a2) (wb_prim_const_mul D b2))
  refine ⟨fun t => N * peanoBaker (wbM z s) (ℓ - t) 0 0 + D * peanoBaker (wbM z s) (ℓ - t) 0 1,
    fun t => N * peanoBaker (wbM z s) (ℓ - t) 1 0 + D * peanoBaker (wbM z s) (ℓ - t) 1 1,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact wb_prim_congr hV (fun _ => rfl) (fun x => by
      try dsimp only
      ring)
  · exact wb_prim_congr hF (fun _ => rfl) (fun x => by
      try dsimp only
      ring)
  · change N * peanoBaker (wbM z s) (ℓ - 0) 0 0 + D * peanoBaker (wbM z s) (ℓ - 0) 0 1 = 1
    rw [sub_zero, hN, hD]
    linear_combination hd
  · change N * peanoBaker (wbM z s) (ℓ - 0) 1 0 + D * peanoBaker (wbM z s) (ℓ - 0) 1 1 = b
    rw [sub_zero, hN, hD]
    linear_combination b * hd
  · change N * peanoBaker (wbM z s) (ℓ - ℓ) 0 0 + D * peanoBaker (wbM z s) (ℓ - ℓ) 0 1 = N
    rw [sub_self, peanoBaker_zero, wb_one_00, wb_one_01]
    ring
  · change N * peanoBaker (wbM z s) (ℓ - ℓ) 1 0 + D * peanoBaker (wbM z s) (ℓ - ℓ) 1 1 = D
    rw [sub_self, peanoBaker_zero, wb_one_10, wb_one_11]
    ring

private lemma wb_denom (P : ImpedanceProfile1D) {τ₀ : ℝ} (h0 : 0 < τ₀) (h1 : τ₀ ≤ P.T) (s : ℂ) :
    scalar1DDenom P s =
      ((P.Z_b : ℂ) * scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 0 0 -
        scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 1 0) * scalar1DFundMat P s τ₀ 0 0 +
      (scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 1 1 -
        (P.Z_b : ℂ) * scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 0 1) *
        (-scalar1DFundMat P s τ₀ 1 0) := by
  have hz := wb_cl_Z P
  obtain ⟨b1, b2⟩ := wb_bd_nonneg hz s
  have hs := peanoBaker_split P.hT.le (add_nonneg b1 b2) (⟨h0.le, h1⟩ : τ₀ ∈ Icc (0 : ℝ) P.T)
    (wbM_meas hz.meas s) (fun τ _ => wbM_bound hz s τ)
  have hs' : scalar1DFundMat P s P.T =
      scalar1DFundMatFrom P τ₀ s (P.T - τ₀) * scalar1DFundMat P s τ₀ := by
    rw [wb_fm P s P.hT.le, wb_fm P s h0.le, wb_fmFrom P s h0.le (sub_nonneg.2 h1)]
    exact hs
  rw [scalar1DDenom, hs', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Everything needed about one frequency `s` at depth `τ₀`. -/
private lemma wb_core (P : ImpedanceProfile1D) {τ₀ : ℝ} (h0 : 0 < τ₀) (h1 : τ₀ ≤ P.T) (s : ℂ) :
    ∃ v f w g : ℝ → ℂ,
      (WbSys (wbCl P) s τ₀ v f ∧ v 0 = 1 ∧ f 0 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) τ₀, ¬ (v t = 0 ∧ f t = 0)) ∧
      (WbSys (fun t => wbCl P (P.T - t)) s (P.T - τ₀) w g ∧ w 0 = 1 ∧ g 0 = (P.Z_b : ℂ)) ∧
      scalar1DFundMat P s τ₀ 0 0 = v τ₀ ∧ scalar1DFundMat P s τ₀ 1 0 = -f τ₀ ∧
      scalar1DDenom P s = g (P.T - τ₀) * v τ₀ + w (P.T - τ₀) * f τ₀ ∧
      scalar1DInteriorMobility P τ₀ s = v τ₀ * w (P.T - τ₀) / scalar1DDenom P s ∧
      scalar1DInteriorImpedance P τ₀ s = f τ₀ * g (P.T - τ₀) / scalar1DDenom P s := by
  have hz := wb_cl_Z P
  have hℓ : 0 ≤ P.T - τ₀ := sub_nonneg.2 h1
  obtain ⟨v, f, hS, hv0, hf0, hv, hf, hne⟩ := wb_up hz s h0.le
  obtain ⟨w, g, hS', hw0, hg0, hw, hg⟩ := wb_dn (wb_shift_Z hz τ₀) s hℓ (P.Z_b : ℂ)
  have ez : (fun t => wbCl P (τ₀ + (P.T - τ₀ - t))) = fun t => wbCl P (P.T - t) := by
    funext t
    congr 1
    ring
  rw [← wb_fm P s h0.le] at hv hf
  rw [← wb_fmFrom P s h0.le hℓ] at hw hg
  have hS'' : WbSys (fun t => wbCl P (P.T - t)) s (P.T - τ₀) w g := by
    rw [← ez]
    exact hS'
  refine ⟨v, f, w, g, ⟨hS, hv0, hf0, hne⟩, ⟨hS'', hw0, hg0⟩, hv.symm, ?_, ?_, ?_, ?_⟩
  · rw [hf, neg_neg]
  · rw [wb_denom P h0 h1 s, hv, hf, hw, hg]
  · rw [hv, hw]
    rfl
  · rw [hf, hg, neg_mul]
    rfl
/-- Pointwise reciprocity–flux identities for the interior traction-jump mobility `Y_{τ₀}` and
velocity-jump transfer impedance `Z_int(τ₀)` at any `τ₀ ∈ (0, T]`. -/
theorem interior_reciprocity_flux (P : ImpedanceProfile1D) {τ₀ : ℝ}
    (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ P.T) :
    (∀ s : ℂ, 0 < s.re →
      0 < (scalar1DInteriorMobility P τ₀ s).re ∧
      0 < (scalar1DInteriorImpedance P τ₀ s).re) ∧
    (∀ ω : ℝ,
      ‖scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2 =
        P.Z_b * (scalar1DInteriorMobility P τ₀ (-Complex.I * (ω : ℂ))).re ∧
      ‖scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2 =
        P.Z_b * (scalar1DInteriorImpedance P τ₀ (-Complex.I * (ω : ℂ))).re) := by
  have hz := wb_cl_Z P
  have hℓ : 0 ≤ P.T - τ₀ := sub_nonneg.2 hτ₀_le
  have hZb : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  constructor
  · intro s hs
    obtain ⟨v, f, w, g, ⟨hS, hv0, hf0, hne⟩, ⟨hS', hw0, hg0⟩, -, -, hD, hY, hI⟩ :=
      wb_core P hτ₀_pos hτ₀_le s
    have hD0 := scalar1DDenom_ne_zero P hs.le
    have F1 := wb_flux_lt hz hs hτ₀_pos hS hne
    rw [hv0, hf0, mul_zero, Complex.zero_re] at F1
    have F2 := wb_flux_mono (wb_refl_Z hz P.T) hs.le hℓ hS' (t := P.T - τ₀) ⟨hℓ, le_rfl⟩
    rw [hw0, hg0, map_one, one_mul, Complex.ofReal_re] at F2
    have F2' : 0 < (starRingEnd ℂ (w (P.T - τ₀)) * g (P.T - τ₀)).re := hZb.trans_le F2
    have hw : w (P.T - τ₀) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul, Complex.zero_re] at F2'
      exact lt_irrefl _ F2'
    have hg : g (P.T - τ₀) ≠ 0 := by
      intro h
      rw [h, mul_zero, Complex.zero_re] at F2'
      exact lt_irrefl _ F2'
    rw [hD] at hD0 hY hI
    have hn := normSq_pos.2 hD0
    constructor
    · rw [hY, wb_alg_a]
      exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (normSq_nonneg _) F2'.le)
        (mul_pos (normSq_pos.2 hw) F1)) hn
    · rw [hI, wb_alg_b]
      exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (normSq_pos.2 hg) F1)
        (mul_nonneg (normSq_nonneg _) F2'.le)) hn
  · intro ω
    have hs : (-Complex.I * (ω : ℂ)).re = 0 := by simp
    generalize -Complex.I * (ω : ℂ) = s at hs ⊢
    obtain ⟨v, f, w, g, ⟨hS, hv0, hf0, -⟩, ⟨hS', hw0, hg0⟩, ha, hc, hD, hY, hI⟩ :=
      wb_core P hτ₀_pos hτ₀_le s
    have F1 := wb_flux_zero hz hs hτ₀_pos.le hS
    rw [hv0, hf0, mul_zero, Complex.zero_re] at F1
    have F2 := wb_flux_zero (wb_refl_Z hz P.T) hs hℓ hS'
    rw [hw0, hg0, map_one, one_mul, Complex.ofReal_re] at F2
    have hb2 : normSq (P.Z_b : ℂ) = P.Z_b * P.Z_b := Complex.normSq_ofReal _
    constructor
    · rw [scalar1DScattV, scalar1DAmp, ha, hY, hD, wb_alg_a, F1, F2, ← Complex.normSq_eq_norm_sq,
        map_mul, map_div₀, hb2]
      ring
    · rw [scalar1DScattF, scalar1DAmp, hc, hI, hD, wb_alg_b, F1, F2, ← Complex.normSq_eq_norm_sq,
        map_mul, map_div₀, normSq_neg, hb2]
      ring

/-! ### High-frequency limits on the real axis -/

private lemma wb_leb_left (P : ImpedanceProfile1D) {τ₀ L : ℝ} (h0 : 0 < τ₀)
    (h : HasLeftLebesgueLimit P.Z τ₀ L) :
    Tendsto (fun h : ℝ => (1 / h) * ∫ t in (τ₀ - h)..τ₀, |wbCl P t - L|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Tendsto.congr' ?_ h
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < τ₀ :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds h0)
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
  have hx0' : 0 < x := hx0
  change (1 / x) * ∫ t in (τ₀ - x)..τ₀, |P.Z t - L| =
    (1 / x) * ∫ t in (τ₀ - x)..τ₀, |wbCl P t - L|
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [wb_cl_ae P] with t ht hmem
  rw [uIoc_of_le (by linarith)] at hmem
  rw [ht (by linarith [hmem.1])]

private lemma wb_leb_right (P : ImpedanceProfile1D) {τ₀ L : ℝ} (h0 : 0 < τ₀)
    (h : HasRightLebesgueLimit P.Z τ₀ L) :
    Tendsto (fun h : ℝ => (1 / h) * ∫ t in (P.T - τ₀ - h)..(P.T - τ₀), |wbCl P (P.T - t) - L|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with x hx0
  have hx0' : 0 < x := hx0
  change (1 / x) * ∫ t in τ₀..(τ₀ + x), |P.Z t - L| =
    (1 / x) * ∫ t in (P.T - τ₀ - x)..(P.T - τ₀), |wbCl P (P.T - t) - L|
  congr 1
  have e := intervalIntegral.integral_comp_sub_left (a := P.T - τ₀ - x) (b := P.T - τ₀)
    (fun t => |wbCl P t - L|) P.T
  have e1 : P.T - (P.T - τ₀) = τ₀ := by ring
  have e2 : P.T - (P.T - τ₀ - x) = τ₀ + x := by ring
  rw [e1, e2] at e
  refine Eq.trans ?_ e.symm
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [wb_cl_ae P] with t ht hmem
  rw [uIoc_of_le (by linarith)] at hmem
  rw [ht (by linarith [hmem.1])]

private lemma wb_base_eq (P : ImpedanceProfile1D) {L : ℝ}
    (h : HasRightLebesgueLimit P.Z P.T L) : L = P.Z_b := by
  have h1 : Tendsto (fun _ : ℝ => |P.Z_b - L|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with x hx0
    have hx0' : 0 < x := hx0
    have e : ∫ t in P.T..(P.T + x), |P.Z t - L| = ∫ _t in P.T..(P.T + x), |P.Z_b - L| := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (by linarith)] at ht
      change |P.Z t - L| = |P.Z_b - L|
      rw [P.hZ_base t ht.1]
    change (1 / x) * ∫ t in P.T..(P.T + x), |P.Z t - L| = |P.Z_b - L|
    have e2 : P.T + x - P.T = x := by ring
    rw [e, intervalIntegral.integral_const, smul_eq_mul, e2, one_div,
      inv_mul_cancel_left₀ hx0'.ne']
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith [abs_eq_zero.1 h2.symm]

private lemma wb_real_limits (P : ImpedanceProfile1D) {τ₀ Zm Zp : ℝ}
    (h0 : 0 < τ₀) (h1 : τ₀ ≤ P.T) (hm : 0 < Zm) (hp : 0 < Zp)
    (hl : HasLeftLebesgueLimit P.Z τ₀ Zm) (hr : HasRightLebesgueLimit P.Z τ₀ Zp) :
    Tendsto (fun η : ℝ => scalar1DInteriorMobility P τ₀ (η : ℂ)) atTop
      (𝓝 ((1 / (Zm + Zp) : ℝ) : ℂ)) ∧
    Tendsto (fun η : ℝ => scalar1DInteriorImpedance P τ₀ (η : ℂ)) atTop
      (𝓝 ((Zm * Zp / (Zm + Zp) : ℝ) : ℂ)) := by
  have hz := wb_cl_Z P
  have hℓ : 0 ≤ P.T - τ₀ := sub_nonneg.2 h1
  have hZb : 0 < P.Z_b := P.hZ_min.trans_le P.hZ_b.1
  choose v f w g hup hdn _ _ hD hY hI using fun η : ℝ => wb_core P h0 h1 (η : ℂ)
  have hA : Tendsto (fun η : ℝ => f η τ₀ / v η τ₀) atTop (𝓝 (Zm : ℂ)) :=
    wb_ratio_lim (b := 0) hz hm le_rfl h0 (fun η => (hup η).1) (fun η => (hup η).2.1)
      (fun η => by rw [(hup η).2.2.1, Complex.ofReal_zero]) (wb_leb_left P h0 hl)
  have hB : Tendsto (fun η : ℝ => g η (P.T - τ₀) / w η (P.T - τ₀)) atTop (𝓝 (Zp : ℂ)) := by
    rcases hℓ.eq_or_lt with h | h
    · have hT : τ₀ = P.T := by linarith
      have e : Zp = P.Z_b := by
        rw [hT] at hr
        exact wb_base_eq P hr
      refine tendsto_const_nhds.congr (fun η => ?_)
      rw [← h, (hdn η).2.1, (hdn η).2.2, div_one, e]
    · exact wb_ratio_lim (wb_refl_Z hz P.T) hp hZb.le h (fun η => (hdn η).1)
        (fun η => (hdn η).2.1) (fun η => (hdn η).2.2) (wb_leb_right P h0 hr)
  have hne : ∀ η : ℝ, 0 < η → v η τ₀ ≠ 0 ∧ w η (P.T - τ₀) ≠ 0 := by
    intro η hη
    constructor
    · have h2 := (wb_sys_mono hz hη h0.le (hup η).1
        (le_of_eq (by rw [(hup η).2.1, (hup η).2.2.1, mul_zero, Complex.zero_re]))
        (a := 0) ⟨le_rfl, h0.le⟩).1
      rw [(hup η).2.1, norm_one] at h2
      exact norm_pos_iff.1 (lt_of_lt_of_le one_pos h2)
    · have h2 := (wb_sys_mono (wb_refl_Z hz P.T) hη hℓ (hdn η).1
        (by
          rw [(hdn η).2.1, (hdn η).2.2, map_one, one_mul, Complex.ofReal_re]
          exact hZb.le)
        (a := 0) ⟨le_rfl, hℓ⟩).1
      rw [(hdn η).2.1, norm_one] at h2
      exact norm_pos_iff.1 (lt_of_lt_of_le one_pos h2)
  have hsum : (Zp : ℂ) + (Zm : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.2 (by linarith)
  have hC : Tendsto (fun η : ℝ => 1 / (g η (P.T - τ₀) / w η (P.T - τ₀) + f η τ₀ / v η τ₀)) atTop
      (𝓝 (1 / ((Zp : ℂ) + (Zm : ℂ)))) := tendsto_const_nhds.div (hB.add hA) hsum
  constructor
  · have e : ((1 / (Zm + Zp) : ℝ) : ℂ) = 1 / ((Zp : ℂ) + (Zm : ℂ)) := by
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, add_comm]
    rw [e]
    refine Tendsto.congr' ?_ hC
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    try dsimp only
    rw [hY η, hD η, wb_mob _ _ _ _ (hne η hη).1 (hne η hη).2]
  · have e : ((Zm * Zp / (Zm + Zp) : ℝ) : ℂ) =
        (Zm : ℂ) * (Zp : ℂ) * (1 / ((Zp : ℂ) + (Zm : ℂ))) := by
      rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, add_comm, mul_one_div]
    rw [e]
    refine Tendsto.congr' ?_ ((hA.mul hB).mul hC)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    try dsimp only
    rw [hI η, hD η, wb_imp _ _ _ _ (hne η hη).1 (hne η hη).2]

/-! ### From Herglotz functions to Cesàro means -/

private lemma wb_cesaro {Y : ℂ → ℂ} (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ Y s)
    (hpos : ∀ s : ℂ, 0 < s.re → 0 ≤ (Y s).re)
    (hconj : ∀ s : ℂ, Y (starRingEnd ℂ s) = starRingEnd ℂ (Y s)) {L b : ℝ}
    (hlim : Tendsto (fun η : ℝ => Y (η : ℂ)) atTop (𝓝 (L : ℂ))) {F : ℝ → ℝ}
    (hF0 : ∀ ω, 0 ≤ F ω) (hF : ∀ ω : ℝ, F ω = b * (Y (-Complex.I * (ω : ℂ))).re) :
    Continuous F ∧ Tendsto (fun Ω : ℝ => cesaroAvg Ω F) atTop (𝓝 (b * L)) := by
  have hFe : F = fun ω : ℝ => b * (Y (-Complex.I * (ω : ℂ))).re := funext hF
  have hFc : Continuous F := by
    rw [hFe]
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    refine continuous_iff_continuousAt.2 (fun ω => ?_)
    have h1 : ContinuousAt Y (-Complex.I * (ω : ℂ)) :=
      (hd (-Complex.I * (ω : ℂ)) (by simp)).continuousAt
    have h2 : Continuous (fun ω : ℝ => -Complex.I * (ω : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    exact ContinuousAt.comp (f := fun ω : ℝ => -Complex.I * (ω : ℂ)) h1 h2.continuousAt
  refine ⟨hFc, ?_⟩
  have hre : Tendsto (fun η : ℝ => (Y (η : ℂ)).re) atTop (𝓝 L) := by
    have h := (Complex.continuous_re.tendsto (L : ℂ)).comp hlim
    rw [Complex.ofReal_re] at h
    exact h
  have hslope : Tendsto (fun η : ℝ => (Y (η : ℂ)).re / η) atTop (𝓝 0) :=
    hre.div_atTop tendsto_id
  have heven : ∀ ω : ℝ, (Y (-Complex.I * ((-ω : ℝ) : ℂ))).re = (Y (-Complex.I * (ω : ℂ))).re := by
    intro ω
    have e : -Complex.I * ((-ω : ℝ) : ℂ) = starRingEnd ℂ (-Complex.I * (ω : ℂ)) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [e, hconj, Complex.conj_re]
  have hH : ∀ η : ℝ, 0 < η →
      IntegrableOn (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re)
        (Ioi (0 : ℝ)) volume ∧
      (Y (η : ℂ)).re = lorentzAvg η (fun ω => (Y (-Complex.I * (ω : ℂ))).re) := fun η hη =>
    herglotz_halfPlane_poisson_even
      (fun s hs => (hd s (le_of_lt hs)).differentiableWithinAt)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hpos hslope heven hη
  have hker : ∀ η : ℝ, (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F ω) =
      fun ω : ℝ => b * ((η / (η ^ 2 + ω ^ 2)) * (Y (-Complex.I * (ω : ℂ))).re) := by
    intro η
    funext ω
    rw [hF ω]
    ring
  refine herglotz_tauberian_cesaro_oneSided hFc.measurable hF0 (fun η hη => ?_) ?_
  · rw [hker η]
    exact Integrable.const_mul (hH η hη).1 b
  · refine Tendsto.congr' ?_ (hre.const_mul b)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    rw [(hH η hη).2, lorentzAvg, lorentzAvg, hker η, integral_const_mul b]
    ring

private lemma wb_reg (P : ImpedanceProfile1D) {τ₀ : ℝ} (h0 : 0 < τ₀) (h1 : τ₀ ≤ P.T) :
    ((∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (scalar1DInteriorMobility P τ₀) s) ∧
      ∀ s : ℂ, scalar1DInteriorMobility P τ₀ (starRingEnd ℂ s) =
        starRingEnd ℂ (scalar1DInteriorMobility P τ₀ s)) ∧
    ((∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (scalar1DInteriorImpedance P τ₀) s) ∧
      ∀ s : ℂ, scalar1DInteriorImpedance P τ₀ (starRingEnd ℂ s) =
        starRingEnd ℂ (scalar1DInteriorImpedance P τ₀ s)) := by
  have hz := wb_cl_Z P
  have hℓ : 0 ≤ P.T - τ₀ := sub_nonneg.2 h1
  have dA : ∀ τ : ℝ, 0 ≤ τ → ∀ i j, Differentiable ℂ (fun s => scalar1DFundMat P s τ i j) := by
    intro τ hτ i j
    have e : (fun s => scalar1DFundMat P s τ i j) =
        fun s => peanoBaker (wbM (wbCl P) s) τ i j := by
      funext s
      rw [wb_fm P s hτ]
    rw [e]
    exact wb_pb_diff hz hτ i j
  have dB : ∀ i j, Differentiable ℂ (fun s => scalar1DFundMatFrom P τ₀ s (P.T - τ₀) i j) := by
    intro i j
    have e : (fun s => scalar1DFundMatFrom P τ₀ s (P.T - τ₀) i j) =
        fun s => peanoBaker (wbM (fun t => wbCl P (τ₀ + t)) s) (P.T - τ₀) i j := by
      funext s
      rw [wb_fmFrom P s h0.le hℓ]
    rw [e]
    exact wb_pb_diff (wb_shift_Z hz τ₀) hℓ i j
  have cA : ∀ τ : ℝ, 0 ≤ τ → ∀ (s : ℂ) (i j : Fin 2),
      scalar1DFundMat P (starRingEnd ℂ s) τ i j = starRingEnd ℂ (scalar1DFundMat P s τ i j) := by
    intro τ hτ s i j
    rw [wb_fm P _ hτ, wb_fm P s hτ]
    exact wb_pb_conj hz s hτ i j
  have cB : ∀ (s : ℂ) (i j : Fin 2), scalar1DFundMatFrom P τ₀ (starRingEnd ℂ s) (P.T - τ₀) i j =
      starRingEnd ℂ (scalar1DFundMatFrom P τ₀ s (P.T - τ₀) i j) := by
    intro s i j
    rw [wb_fmFrom P _ h0.le hℓ, wb_fmFrom P s h0.le hℓ]
    exact wb_pb_conj (wb_shift_Z hz τ₀) s hℓ i j
  have dD : Differentiable ℂ (fun s => (P.Z_b : ℂ) * scalar1DFundMat P s P.T 0 0 -
      scalar1DFundMat P s P.T 1 0) :=
    ((dA P.T P.hT.le 0 0).const_mul _).sub (dA P.T P.hT.le 1 0)
  have cD : ∀ s : ℂ, scalar1DDenom P (starRingEnd ℂ s) = starRingEnd ℂ (scalar1DDenom P s) := by
    intro s
    simp only [scalar1DDenom, cA P.T P.hT.le, map_sub, map_mul, Complex.conj_ofReal]
  have dN : Differentiable ℂ (fun s => scalar1DFundMat P s τ₀ 0 0 *
      (scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 1 1 -
        (P.Z_b : ℂ) * scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 0 1)) :=
    (dA τ₀ h0.le 0 0).mul ((dB 1 1).sub ((dB 0 1).const_mul _))
  have dI : Differentiable ℂ (fun s => -(scalar1DFundMat P s τ₀ 1 0 *
      ((P.Z_b : ℂ) * scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 0 0 -
        scalar1DFundMatFrom P τ₀ s (P.T - τ₀) 1 0))) :=
    ((dA τ₀ h0.le 1 0).mul (((dB 0 0).const_mul _).sub (dB 1 0))).neg
  refine ⟨⟨fun s hs => ?_, fun s => ?_⟩, ⟨fun s hs => ?_, fun s => ?_⟩⟩
  · exact (dN s).div (dD s) (scalar1DDenom_ne_zero P hs)
  · simp only [scalar1DInteriorMobility, cA τ₀ h0.le, cB, cD, map_sub, map_mul, map_div₀,
      Complex.conj_ofReal]
  · exact (dI s).div (dD s) (scalar1DDenom_ne_zero P hs)
  · simp only [scalar1DInteriorImpedance, cA τ₀ h0.le, cB, cD, map_sub, map_mul, map_div₀, map_neg,
      Complex.conj_ofReal]

private lemma wb_interface (P : ImpedanceProfile1D) {τ₀ Zm Zp : ℝ}
    (h0 : 0 < τ₀) (h1 : τ₀ ≤ P.T) (hm : 0 < Zm) (hp : 0 < Zp)
    (hl : HasLeftLebesgueLimit P.Z τ₀ Zm) (hr : HasRightLebesgueLimit P.Z τ₀ Zp) :
    (Continuous (fun ω : ℝ => ‖scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2) ∧
      Tendsto (fun Ω : ℝ => cesaroAvg Ω
        (fun ω => ‖scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2))
        atTop (𝓝 (P.Z_b * (1 / (Zm + Zp))))) ∧
    (Continuous (fun ω : ℝ => ‖scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2) ∧
      Tendsto (fun Ω : ℝ => cesaroAvg Ω
        (fun ω => ‖scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2))
        atTop (𝓝 (P.Z_b * (Zm * Zp / (Zm + Zp))))) := by
  obtain ⟨hpos, hflux⟩ := interior_reciprocity_flux P h0 h1
  obtain ⟨⟨d1, c1⟩, ⟨d2, c2⟩⟩ := wb_reg P h0 h1
  obtain ⟨l1, l2⟩ := wb_real_limits P h0 h1 hm hp hl hr
  exact ⟨wb_cesaro d1 (fun s hs => (hpos s hs).1.le) c1 l1 (fun _ => sq_nonneg _)
      (fun ω => (hflux ω).1),
    wb_cesaro d2 (fun s hs => (hpos s hs).2.le) c2 l2 (fun _ => sq_nonneg _)
      (fun ω => (hflux ω).2)⟩

/-- **Theorem 2(b) (Interior, interface, and basement Cesàro laws):**
At any depth `τ₀ ∈ (0, T]` where `Z` has positive left and right Lebesgue limits `Z₋, Z₊ > 0`
(with `Z₊ = Z_b` at the basement interface `τ₀ = T`), the free-surface scattering solution
`(v₂, f₂)` (normalized to `2 v_↑ = 1`) satisfies:
`lim_{Ω→∞} (1/Ω) ∫_0^Ω |v₂(τ₀, -iω)|² dω = Z_b / (Z₋ + Z₊)` and
`lim_{Ω→∞} (1/Ω) ∫_0^Ω |f₂(τ₀, -iω)|² dω = Z_b Z₋ Z₊ / (Z₋ + Z₊)`. -/
theorem theorem_wideband_part_b_interface (P : ImpedanceProfile1D) {τ₀ Z_minus Z_plus : ℝ}
    (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ P.T)
    (hZm_pos : 0 < Z_minus) (hZp_pos : 0 < Z_plus)
    (hLeb_left : HasLeftLebesgueLimit P.Z τ₀ Z_minus)
    (hLeb_right : HasRightLebesgueLimit P.Z τ₀ Z_plus) :
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2))
      atTop (𝓝 (P.Z_b / (Z_minus + Z_plus))) ∧
    Tendsto (fun Ω : ℝ => cesaroAvg Ω (fun ω => ‖scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2))
      atTop (𝓝 (P.Z_b * Z_minus * Z_plus / (Z_minus + Z_plus))) := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ :=
    wb_interface P hτ₀_pos hτ₀_le hZm_pos hZp_pos hLeb_left hLeb_right
  have e1 : P.Z_b * (1 / (Z_minus + Z_plus)) = P.Z_b / (Z_minus + Z_plus) := by ring
  have e2 : P.Z_b * (Z_minus * Z_plus / (Z_minus + Z_plus)) =
      P.Z_b * Z_minus * Z_plus / (Z_minus + Z_plus) := by ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-! ### Layered stacks -/

private lemma wb_cum_mono {n : ℕ} (S : LayeredStack n) {a b : ℕ} (h : a ≤ b) :
    S.cumDepth a ≤ S.cumDepth b := by
  unfold LayeredStack.cumDepth
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hk := (S.hthick k).le
  by_cases h1 : (k : ℕ) < a
  · rw [ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 h)]
  · rw [ite_eq_right h1]
    by_cases h2 : (k : ℕ) < b
    · rw [ite_eq_left h2]
      exact hk
    · rw [ite_eq_right h2]

private lemma wb_cum_zero {n : ℕ} (S : LayeredStack n) : S.cumDepth 0 = 0 := by
  unfold LayeredStack.cumDepth
  exact Finset.sum_eq_zero (fun k _ => ite_eq_right (Nat.not_lt_zero _))

private lemma wb_cum_pos {n : ℕ} (S : LayeredStack n) : 0 < S.cumDepth n := by
  unfold LayeredStack.cumDepth
  refine Finset.sum_pos (fun k _ => ?_) ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
  rw [ite_eq_left k.isLt]
  exact S.hthick k

private lemma wb_layer_unique {n : ℕ} (S : LayeredStack n) {τ : ℝ} {j k : Fin n}
    (hj : S.cumDepth j.val ≤ τ ∧ τ < S.cumDepth (j.val + 1))
    (hk : S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1)) : j = k := by
  apply Fin.ext
  rcases lt_trichotomy j.val k.val with h | h | h
  · have := wb_cum_mono S (Nat.succ_le_of_lt h)
    exact absurd (lt_of_lt_of_le hj.2 (this.trans hk.1)) (lt_irrefl _)
  · exact h
  · have := wb_cum_mono S (Nat.succ_le_of_lt h)
    exact absurd (lt_of_lt_of_le hk.2 (this.trans hj.1)) (lt_irrefl _)

private lemma wb_Zfun_layer {n : ℕ} (S : LayeredStack n) {τ : ℝ} {k : Fin n}
    (hk : S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1)) : S.Zfun τ = S.imp k := by
  have h : ∃ k : Fin n, S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1) := ⟨k, hk⟩
  unfold LayeredStack.Zfun
  rw [dite_eq_left h, wb_layer_unique S (Classical.choose_spec h) hk]

private lemma wb_Zfun_none {n : ℕ} (S : LayeredStack n) {τ : ℝ}
    (h : ¬ ∃ k : Fin n, S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1)) :
    S.Zfun τ = S.Z_b := by
  unfold LayeredStack.Zfun
  rw [dite_eq_right h]

private lemma wb_Zfun_meas {n : ℕ} (S : LayeredStack n) : Measurable S.Zfun := by
  have e : S.Zfun = fun τ => S.Z_b + ∑ k : Fin n,
      if S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1) then S.imp k - S.Z_b else 0 := by
    funext τ
    by_cases h : ∃ k : Fin n, S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1)
    · obtain ⟨k, hk⟩ := h
      rw [wb_Zfun_layer S hk, Finset.sum_eq_single k]
      · rw [ite_eq_left hk]
        ring
      · intro j _ hj
        exact ite_eq_right (fun hm => hj (wb_layer_unique S hm hk))
      · intro hk'
        exact absurd (Finset.mem_univ k) hk'
    · rw [wb_Zfun_none S h, Finset.sum_eq_zero, add_zero]
      intro j _
      exact ite_eq_right (fun hm => h ⟨j, hm⟩)
  rw [e]
  exact measurable_const.add (Finset.measurable_fun_sum _
    (fun k _ => Measurable.ite measurableSet_Ico measurable_const measurable_const))

private lemma wb_zero_lim {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, 0 < x → x < c → F x = 0) : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < c :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds hc)
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
  exact (h x hx0 hx).symm

private lemma wb_layer_leb {n : ℕ} (S : LayeredStack n) (k : Fin n) {τ₀ : ℝ}
    (h1 : S.cumDepth k.val < τ₀) (h2 : τ₀ < S.cumDepth (k.val + 1)) :
    HasLeftLebesgueLimit S.Zfun τ₀ (S.imp k) ∧ HasRightLebesgueLimit S.Zfun τ₀ (S.imp k) := by
  have key : ∀ a b : ℝ, a ≤ b → S.cumDepth k.val < a → b < S.cumDepth (k.val + 1) →
      ∫ t in a..b, |S.Zfun t - S.imp k| = 0 := by
    intro a b hab ha hb
    have e : ∫ t in a..b, |S.Zfun t - S.imp k| = ∫ _t in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le hab] at ht
      change |S.Zfun t - S.imp k| = 0
      rw [wb_Zfun_layer S ⟨ha.le.trans ht.1, lt_of_le_of_lt ht.2 hb⟩, sub_self, abs_zero]
    rw [e, intervalIntegral.integral_zero]
  constructor
  · unfold HasLeftLebesgueLimit
    refine wb_zero_lim (sub_pos.2 h1) (fun x hx0 hx => ?_)
    try dsimp only
    rw [key (τ₀ - x) τ₀ (by linarith) (by linarith) h2, mul_zero]
  · unfold HasRightLebesgueLimit
    refine wb_zero_lim (sub_pos.2 h2) (fun x hx0 hx => ?_)
    try dsimp only
    rw [key τ₀ (τ₀ + x) (by linarith) h1 (by linarith), mul_zero]

private lemma wb_bounds {n : ℕ} (S : LayeredStack n) :
    ∃ m M : ℝ, 0 < m ∧ (∀ k, m ≤ S.imp k ∧ S.imp k ≤ M) ∧ m ≤ S.Z_b ∧ S.Z_b ≤ M := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, S.hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ S.imp hne
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ S.imp hne
  exact ⟨min S.Z_b (S.imp i), max S.Z_b (S.imp j), lt_min S.hZb (S.himp i),
    fun k => ⟨(min_le_right _ _).trans (hi k (Finset.mem_univ _)),
      (hj k (Finset.mem_univ _)).trans (le_max_right _ _)⟩, min_le_left _ _, le_max_left _ _⟩

private lemma wb_parallelogram (v f : ℂ) {Z : ℝ} (hZ : 0 < Z) :
    ‖(1 / 2 : ℂ) * (v - f / (Z : ℂ))‖ ^ 2 + ‖(1 / 2 : ℂ) * (v + f / (Z : ℂ))‖ ^ 2 =
      (1 / 2) * ‖v‖ ^ 2 + 1 / (2 * Z ^ 2) * ‖f‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℝ v (f / (Z : ℂ))
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h3 : ‖f / (Z : ℂ)‖ = ‖f‖ / Z := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  rw [h3] at h
  rw [norm_mul, norm_mul, h2]
  have e : 1 / (2 * Z ^ 2) * ‖f‖ ^ 2 = (1 / 2) * (‖f‖ / Z * (‖f‖ / Z)) := by
    field_simp
  rw [e]
  linear_combination (1 / 4 : ℝ) * h

private lemma wb_cesaro_comb {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (a b Ω : ℝ) :
    cesaroAvg Ω (fun ω => a * F ω + b * G ω) = a * cesaroAvg Ω F + b * cesaroAvg Ω G := by
  unfold cesaroAvg
  have h1 : IntervalIntegrable (fun ω => a * F ω) volume 0 Ω :=
    (continuous_const.mul hF).intervalIntegrable 0 Ω
  have h2 : IntervalIntegrable (fun ω => b * G ω) volume 0 Ω :=
    (continuous_const.mul hG).intervalIntegrable 0 Ω
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- **Theorem 2(b) (Unconditional `n`-layer NED conservation — Goto Problem 7.6):**
For any `n`-layer stack `S` with arbitrary positive travel times `(τ₁, ..., τ_n)` and impedances
`(Z₁, ..., Z_n)`, its induced `ImpedanceProfile1D` satisfies exact Normalized Energy Density
conservation at every interior point `τ₀` of every layer `k`:
`Z_k * lim_{Ω→∞} (1/Ω) ∫_0^Ω (|v_k⁺(ω)|² + |v_k⁻(ω)|²) dω = Z_b / 2`
(where `v_k± = (1/2) (v₂ ∓ f₂ / Z_k)` and `Z_b (|v_↑|² + |v_↓|²) = Z_b / 2` under `2 v_↑ = 1`). -/
theorem theorem_wideband_part_b_ned {n : ℕ} (S : LayeredStack n) :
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
  obtain ⟨m, M, hm, hk, hb1, hb2⟩ := wb_bounds S
  have hbd : ∀ τ : ℝ, m ≤ S.Zfun τ ∧ S.Zfun τ ≤ M := by
    intro τ
    by_cases h : ∃ k : Fin n, S.cumDepth k.val ≤ τ ∧ τ < S.cumDepth (k.val + 1)
    · obtain ⟨k, hk'⟩ := h
      rw [wb_Zfun_layer S hk']
      exact hk k
    · rw [wb_Zfun_none S h]
      exact ⟨hb1, hb2⟩
  have hbase : ∀ τ : ℝ, S.cumDepth n ≤ τ → S.Zfun τ = S.Z_b := by
    intro τ hτ
    refine wb_Zfun_none S ?_
    rintro ⟨k, -, h2⟩
    exact absurd (lt_of_lt_of_le h2 ((wb_cum_mono S (Nat.succ_le_of_lt k.isLt)).trans hτ))
      (lt_irrefl _)
  let P : ImpedanceProfile1D :=
    { T := S.cumDepth n
      hT := wb_cum_pos S
      Z := S.Zfun
      Z_min := m
      Z_max := M
      Z_b := S.Z_b
      hZ_min := hm
      hZ_meas := wb_Zfun_meas S
      hZ_bounds := Eventually.of_forall hbd
      hZ_base := hbase
      hZ_b := ⟨hb1, hb2⟩ }
  refine ⟨P, rfl, rfl, rfl, fun k τ₀ h1 h2 => ?_⟩
  have hZ := S.himp k
  have h0 : 0 < τ₀ := by
    have h := wb_cum_mono S (Nat.zero_le k.val)
    rw [wb_cum_zero] at h
    exact lt_of_le_of_lt h h1
  have hT : τ₀ ≤ P.T := h2.le.trans (wb_cum_mono S (Nat.succ_le_of_lt k.isLt))
  obtain ⟨hl, hr⟩ := wb_layer_leb S k h1 h2
  obtain ⟨⟨c1, l1⟩, ⟨c2, l2⟩⟩ := wb_interface P h0 hT hZ hZ hl hr
  have hlim := ((l1.const_mul (1 / 2)).add (l2.const_mul (1 / (2 * S.imp k ^ 2)))).const_mul
    (S.imp k)
  have hval : S.imp k * ((1 / 2) * (P.Z_b * (1 / (S.imp k + S.imp k))) +
      1 / (2 * S.imp k ^ 2) * (P.Z_b * (S.imp k * S.imp k / (S.imp k + S.imp k)))) =
      S.Z_b / 2 := by
    have h := wb_ned_alg (b := S.Z_b) hZ
    rw [← h]
    change S.imp k * ((1 / 2) * (S.Z_b * (1 / (S.imp k + S.imp k))) +
      1 / (2 * S.imp k ^ 2) * (S.Z_b * (S.imp k * S.imp k / (S.imp k + S.imp k)))) = _
    ring
  rw [hval] at hlim
  have hfun : (fun ω : ℝ => (1 / 2) * ‖scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2 +
      1 / (2 * S.imp k ^ 2) * ‖scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀‖ ^ 2) =
      fun ω : ℝ => ‖(1 / 2 : ℂ) * (scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀ -
        scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀ / (S.imp k : ℂ))‖ ^ 2 +
      ‖(1 / 2 : ℂ) * (scalar1DScattV P (-Complex.I * (ω : ℂ)) τ₀ +
        scalar1DScattF P (-Complex.I * (ω : ℂ)) τ₀ / (S.imp k : ℂ))‖ ^ 2 := by
    funext ω
    exact (wb_parallelogram _ _ hZ).symm
  refine hlim.congr (fun Ω => ?_)
  have hc := wb_cesaro_comb c1 c2 (1 / 2) (1 / (2 * S.imp k ^ 2)) Ω
  have hc' := (congrArg (cesaroAvg Ω) hfun).symm.trans hc
  exact congrArg (fun x : ℝ => S.imp k * x) hc'.symm

end WaveAmp
