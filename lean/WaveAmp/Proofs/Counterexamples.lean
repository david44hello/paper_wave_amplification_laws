-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.CaratheodoryODE
public import WaveAmp.Proofs.Damping
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Propositions 1 and 2: Dispersion and Fast-Layer Sharpness Counterexamples

Proves both explicit sharpness counterexamples in Section 2:
- **Proposition 1 (`prop:unrelaxed`):** Single-layer Zener solid (`h = 0.5`, `ρ₁ = 1.8`, `M_R = 1`,
  `M_U = 4`, `γ = 50`, `Z_b = 10`, `η = 1`) exceeding the unrelaxed elastic value while obeying
  Theorem 3.
- **Proposition 2 (`prop:fastlayer`):** Fast-layer sharpness for (i) oblique SH and (ii) 3-layer
  coupled 2D P–SV.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology

namespace WaveAmp

/-! ## Shared Series and Finite-Sum Helpers -/

private lemma factorial_ratio_le_half_pow (N m : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrN : 2 * r ≤ (N : ℝ) + 1) :
    r ^ (m + N) / ((m + N).factorial : ℝ) ≤
      (r ^ N / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ m := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hstep : k + 1 + N = k + N + 1 := by omega
    rw [hstep]
    have hden_pos : (0 : ℝ) < (k : ℝ) + (N : ℝ) + 1 := by positivity
    have hratio : r / ((k : ℝ) + (N : ℝ) + 1) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have heq : r ^ (k + N + 1) / (((k + N + 1).factorial : ℕ) : ℝ) =
        (r ^ (k + N) / ((k + N).factorial : ℝ)) * (r / ((k : ℝ) + (N : ℝ) + 1)) := by
      have hden_ne : (k : ℝ) + (N : ℝ) + 1 ≠ 0 := hden_pos.ne'
      have hfac_ne : ((k + N).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (k + N)).ne'
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp <;> ring
    rw [heq, pow_succ ((1 : ℝ) / 2) k, ← mul_assoc]
    exact mul_le_mul ih hratio (div_nonneg hr0 hden_pos.le) (by positivity)

private lemma tsum_sub_sum_range_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {C r : ℝ} (N : ℕ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hrN : 2 * r ≤ (N : ℝ) + 1)
    (hf_bound : ∀ n : ℕ, ‖f n‖ ≤ C * (r ^ n / (n.factorial : ℝ))) :
    ‖(∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n‖ ≤
      2 * C * (r ^ N / (N.factorial : ℝ)) := by
  have hf_sum : Summable f :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial r).mul_left C) hf_bound
  have hsplit : (∑' n : ℕ, f n) - ∑ n ∈ Finset.range N, f n = ∑' m : ℕ, f (m + N) := by
    rw [← hf_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [hsplit]
  have hhas : HasSum (fun m : ℕ => (C * (r ^ N / (N.factorial : ℝ))) * ((1 : ℝ) / 2) ^ m)
      ((C * (r ^ N / (N.factorial : ℝ))) * 2) :=
    hasSum_geometric_two.mul_left (C * (r ^ N / (N.factorial : ℝ)))
  calc
    ‖∑' m : ℕ, f (m + N)‖ ≤ (C * (r ^ N / (N.factorial : ℝ))) * 2 := by
      refine tsum_of_norm_bounded hhas fun m => ?_
      calc
        ‖f (m + N)‖ ≤ C * (r ^ (m + N) / ((m + N).factorial : ℝ)) := hf_bound (m + N)
        _ ≤ C * ((r ^ N / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ m) :=
            mul_le_mul_of_nonneg_left (factorial_ratio_le_half_pow N m hr0 hrN) hC
        _ = (C * (r ^ N / (N.factorial : ℝ))) * ((1 : ℝ) / 2) ^ m := by ring
    _ = 2 * C * (r ^ N / (N.factorial : ℝ)) := by ring

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ n ∈ Finset.range (2 * K), f n = ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma sum_range_3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.range 3, f k = f 0 + f 1 + f 2 := by
  have h : (3 : ℕ) = 0 + 1 + 1 + 1 := rfl
  rw [h]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_4 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.range 4, f k = f 0 + f 1 + f 2 + f 3 := by
  have h : (4 : ℕ) = 0 + 1 + 1 + 1 + 1 := rfl
  rw [h]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_14 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.range 14, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  have h : (14 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_16 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.range 16, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have h : (16 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_19 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.range 19, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 := by
  have h : (19 : ℕ) =
      0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_30 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.range 30, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 +
      f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 := by
  have h : (30 : ℕ) =
      0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  rw [h]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

/-! ## Helpers for Proposition 1 (`proposition_unrelaxed_counterexample`) -/

private lemma peanoBakerTerm_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (n : ℕ) (z : ℝ) :
    peanoBakerTerm (fun _ => C) n z = (((z ^ n / (n.factorial : ℝ) : ℝ) : ℂ)) • (C ^ n) := by
  induction n generalizing z with
  | zero =>
    simp [peanoBakerTerm]
  | succ k ih =>
    ext i j
    simp only [peanoBakerTerm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hfun : (fun u : ℝ => (C * peanoBakerTerm (fun _ => C) k u) i j) =
        fun u : ℝ => ((C ^ (k + 1)) i j / ((k.factorial : ℝ) : ℂ)) * ((u ^ k : ℝ) : ℂ) := by
      funext u
      rw [ih u, mul_smul_comm, ← pow_succ', Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_pow]
    rw [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
    push_cast
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp <;> ring

private lemma antiDiag_sq (a b : ℂ) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 =
      (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma antiDiag_pow_even (a b : ℂ) (k : ℕ) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ (2 * k) =
      (a * b) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, ih, antiDiag_sq, smul_mul_smul_comm, one_mul, pow_succ]

private lemma antiDiag_pow_odd (a b : ℂ) (k : ℕ) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ (2 * k + 1) =
      (a * b) ^ k • (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pow_succ, antiDiag_pow_even, smul_mul_assoc, one_mul]

private lemma antiDiag_term_even_diag (a b : ℂ) (z : ℝ) (k : ℕ) :
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k) z 0 0 =
      (a * b * (z : ℂ) ^ 2) ^ k / ((2 * k).factorial : ℂ) ∧
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k) z 1 1 =
      (a * b * (z : ℂ) ^ 2) ^ k / ((2 * k).factorial : ℂ) ∧
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k) z 0 1 = 0 ∧
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k) z 1 0 = 0 := by
  have hpow : (z : ℂ) ^ (2 * k) * (a * b) ^ k = (a * b * (z : ℂ) ^ 2) ^ k := by
    rw [pow_mul (z : ℂ) 2 k, ← mul_pow, mul_comm ((z : ℂ) ^ 2) (a * b)]
  rw [peanoBakerTerm_const, antiDiag_pow_even]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (((z ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * 1)) = _
    push_cast
    rw [mul_one, div_mul_eq_mul_div, hpow]
  · change (((z ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * 1)) = _
    push_cast
    rw [mul_one, div_mul_eq_mul_div, hpow]
  · change (((z ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * 0)) = 0
    simp
  · change (((z ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * 0)) = 0
    simp

private lemma antiDiag_term_odd_offdiag (a b : ℂ) (z : ℝ) (k : ℕ) :
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k + 1) z 0 0 = 0 ∧
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k + 1) z 1 1 = 0 ∧
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k + 1) z 0 1 =
      (a * (z : ℂ)) * (a * b * (z : ℂ) ^ 2) ^ k / ((2 * k + 1).factorial : ℂ) ∧
    peanoBakerTerm (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (2 * k + 1) z 1 0 =
      (b * (z : ℂ)) * (a * b * (z : ℂ) ^ 2) ^ k / ((2 * k + 1).factorial : ℂ) := by
  have hpow : (z : ℂ) ^ (2 * k) * (a * b) ^ k = (a * b * (z : ℂ) ^ 2) ^ k := by
    rw [pow_mul (z : ℂ) 2 k, ← mul_pow, mul_comm ((z : ℂ) ^ 2) (a * b)]
  rw [peanoBakerTerm_const, antiDiag_pow_odd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (((z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * 0)) = 0
    simp
  · change (((z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * 0)) = 0
    simp
  · change (((z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * a)) = _
    push_cast
    rw [pow_succ (z : ℂ) (2 * k)]
    have hmul : (((z : ℂ) ^ (2 * k) * (z : ℂ)) / ((2 * k + 1).factorial : ℂ)) * ((a * b) ^ k * a) =
        ((a * (z : ℂ)) * ((z : ℂ) ^ (2 * k) * (a * b) ^ k)) / ((2 * k + 1).factorial : ℂ) := by
      ring
    rw [hmul, hpow]
  · change (((z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * ((a * b) ^ k * b)) = _
    push_cast
    rw [pow_succ (z : ℂ) (2 * k)]
    have hmul : (((z : ℂ) ^ (2 * k) * (z : ℂ)) / ((2 * k + 1).factorial : ℂ)) * ((a * b) ^ k * b) =
        ((b * (z : ℂ)) * ((z : ℂ) ^ (2 * k) * (a * b) ^ k)) / ((2 * k + 1).factorial : ℂ) := by
      ring
    rw [hmul, hpow]

private lemma antiDiag_peanoBaker_bounds (a b : ℂ) (z r Ca Cb : ℝ) (K : ℕ)
    (hr0 : 0 ≤ r) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hrK : 2 * r ≤ (2 * K : ℕ) + 1)
    (hζ : ‖a * b * (z : ℂ) ^ 2‖ ≤ r ^ 2)
    (haz : ‖a * (z : ℂ)‖ ≤ Ca * r) (hbz : ‖b * (z : ℂ)‖ ≤ Cb * r) :
    let P := peanoBaker (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) z
    let ζ := a * b * (z : ℂ) ^ 2
    let C_K := ∑ k ∈ Finset.range K, ζ ^ k / ((2 * k).factorial : ℂ)
    let S_K := ∑ k ∈ Finset.range K, ζ ^ k / ((2 * k + 1).factorial : ℂ)
    ‖P 0 0 - C_K‖ ≤ 2 * (r ^ (2 * K) / ((2 * K).factorial : ℝ)) ∧
    ‖P 1 1 - C_K‖ ≤ 2 * (r ^ (2 * K) / ((2 * K).factorial : ℝ)) ∧
    ‖P 0 1 - (a * (z : ℂ)) * S_K‖ ≤ 2 * Ca * (r ^ (2 * K) / ((2 * K).factorial : ℝ)) ∧
    ‖P 1 0 - (b * (z : ℂ)) * S_K‖ ≤ 2 * Cb * (r ^ (2 * K) / ((2 * K).factorial : ℝ)) := by
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, a; b, 0]
  set ζ : ℂ := a * b * (z : ℂ) ^ 2
  have hsum00 : ∑ n ∈ Finset.range (2 * K), peanoBakerTerm A n z 0 0 =
      ∑ k ∈ Finset.range K, ζ ^ k / ((2 * k).factorial : ℂ) := by
    rw [sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(antiDiag_term_even_diag a b z k).1, (antiDiag_term_odd_offdiag a b z k).1, add_zero]
  have hsum11 : ∑ n ∈ Finset.range (2 * K), peanoBakerTerm A n z 1 1 =
      ∑ k ∈ Finset.range K, ζ ^ k / ((2 * k).factorial : ℂ) := by
    rw [sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(antiDiag_term_even_diag a b z k).2.1, (antiDiag_term_odd_offdiag a b z k).2.1, add_zero]
  have hsum01 : ∑ n ∈ Finset.range (2 * K), peanoBakerTerm A n z 0 1 =
      (a * (z : ℂ)) * ∑ k ∈ Finset.range K, ζ ^ k / ((2 * k + 1).factorial : ℂ) := by
    rw [sum_range_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(antiDiag_term_even_diag a b z k).2.2.1, (antiDiag_term_odd_offdiag a b z k).2.2.1,
      zero_add, mul_div_assoc]
  have hsum10 : ∑ n ∈ Finset.range (2 * K), peanoBakerTerm A n z 1 0 =
      (b * (z : ℂ)) * ∑ k ∈ Finset.range K, ζ ^ k / ((2 * k + 1).factorial : ℂ) := by
    rw [sum_range_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(antiDiag_term_even_diag a b z k).2.2.2, (antiDiag_term_odd_offdiag a b z k).2.2.2,
      zero_add, mul_div_assoc]
  have hb00 : ∀ n : ℕ, ‖peanoBakerTerm A n z 0 0‖ ≤ 1 * (r ^ n / (n.factorial : ℝ)) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [(antiDiag_term_even_diag a b z k).1, norm_div, norm_pow, Complex.norm_natCast, one_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [pow_mul r 2 k]
      exact pow_le_pow_left₀ (norm_nonneg _) hζ k
    · rw [(antiDiag_term_odd_offdiag a b z k).1, norm_zero]
      positivity
  have hb11 : ∀ n : ℕ, ‖peanoBakerTerm A n z 1 1‖ ≤ 1 * (r ^ n / (n.factorial : ℝ)) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [(antiDiag_term_even_diag a b z k).2.1, norm_div, norm_pow, Complex.norm_natCast, one_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [pow_mul r 2 k]
      exact pow_le_pow_left₀ (norm_nonneg _) hζ k
    · rw [(antiDiag_term_odd_offdiag a b z k).2.1, norm_zero]
      positivity
  have hb01 : ∀ n : ℕ, ‖peanoBakerTerm A n z 0 1‖ ≤ Ca * (r ^ n / (n.factorial : ℝ)) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [(antiDiag_term_even_diag a b z k).2.2.1, norm_zero]
      positivity
    · rw [(antiDiag_term_odd_offdiag a b z k).2.2.1, norm_div, norm_mul, norm_pow,
        Complex.norm_natCast, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hk : ‖ζ‖ ^ k ≤ r ^ (2 * k) := by
        rw [pow_mul r 2 k]
        exact pow_le_pow_left₀ (norm_nonneg _) hζ k
      calc
        ‖a * (z : ℂ)‖ * ‖ζ‖ ^ k ≤ (Ca * r) * r ^ (2 * k) :=
          mul_le_mul haz hk (by positivity) (mul_nonneg hCa hr0)
        _ = Ca * (r * r ^ (2 * k)) := by ring
        _ = Ca * r ^ (2 * k + 1) := by rw [← pow_succ' r (2 * k)]
  have hb10 : ∀ n : ℕ, ‖peanoBakerTerm A n z 1 0‖ ≤ Cb * (r ^ n / (n.factorial : ℝ)) := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [(antiDiag_term_even_diag a b z k).2.2.2, norm_zero]
      positivity
    · rw [(antiDiag_term_odd_offdiag a b z k).2.2.2, norm_div, norm_mul, norm_pow,
        Complex.norm_natCast, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hk : ‖ζ‖ ^ k ≤ r ^ (2 * k) := by
        rw [pow_mul r 2 k]
        exact pow_le_pow_left₀ (norm_nonneg _) hζ k
      calc
        ‖b * (z : ℂ)‖ * ‖ζ‖ ^ k ≤ (Cb * r) * r ^ (2 * k) :=
          mul_le_mul hbz hk (by positivity) (mul_nonneg hCb hr0)
        _ = Cb * (r * r ^ (2 * k)) := by ring
        _ = Cb * r ^ (2 * k + 1) := by rw [← pow_succ' r (2 * k)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [peanoBaker, Matrix.of_apply, hsum00, mul_one] using
      tsum_sub_sum_range_le (2 * K) zero_le_one hr0 hrK hb00
  · simpa only [peanoBaker, Matrix.of_apply, hsum11, mul_one] using
      tsum_sub_sum_range_le (2 * K) zero_le_one hr0 hrK hb11
  · simpa only [peanoBaker, Matrix.of_apply, hsum01] using
      tsum_sub_sum_range_le (2 * K) hCa hr0 hrK hb01
  · simpa only [peanoBaker, Matrix.of_apply, hsum10] using
      tsum_sub_sum_range_le (2 * K) hCb hr0 hrK hb10

private lemma boltzmannModulus_zener (h ρ₁ M_R M_U γ Z_b : ℝ)
    (hh : 0 < h) (hρ : 0 < ρ₁) (hMR : 0 < M_R) (hMU : M_R ≤ M_U) (hγ : 0 < γ) (hZb : 0 < Z_b)
    (z : ℝ) (s : ℂ) :
    boltzmannModulus (zenerLayerProfile h ρ₁ M_R M_U γ Z_b hh hρ hMR hMU hγ hZb) z s =
      (M_R : ℂ) + ((M_U - M_R : ℝ) : ℂ) * (s / (s + (γ : ℂ))) := by
  classical
  simp only [boltzmannModulus, zenerLayerProfile, Complex.ofReal_zero, zero_mul, add_zero]
  rw [Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hMU), Complex.real_smul, setIntegral_dirac,
    if_pos (mem_Ioi.mpr hγ)]

private lemma lossyMatrix_zener (h ρ₁ M_R M_U γ Z_b : ℝ)
    (hh : 0 < h) (hρ : 0 < ρ₁) (hMR : 0 < M_R) (hMU : M_R ≤ M_U) (hγ : 0 < γ) (hZb : 0 < Z_b)
    (s : ℂ) :
    lossyMatrix (zenerLayerProfile h ρ₁ M_R M_U γ Z_b hh hρ hMR hMU hγ hZb) s =
      fun _ => !![0, -(s / ((M_R : ℂ) + ((M_U - M_R : ℝ) : ℂ) * (s / (s + (γ : ℂ)))));
                  -(s * (ρ₁ : ℂ)), 0] := by
  funext z
  simp only [lossyMatrix, boltzmannModulus_zener]
  simp [zenerLayerProfile]

private lemma prop1_VU_upper_bound
    (hh : (0 : ℝ) < 1 / 2) (hρ : (0 : ℝ) < 9 / 5) (hM4 : (0 : ℝ) < 4)
    (hγ : (0 : ℝ) < 50) (hZb : (0 : ℝ) < 10) :
    let V_U := zenerLayerProfile (1 / 2) (9 / 5) 4 4 50 10 hh hρ hM4 le_rfl hγ hZb
    lorentzAvg 1 (fun ω => ‖lossyAmp V_U (-Complex.I * (ω : ℂ))‖ ^ 2) < 204 / 100 := by
  set V_U := zenerLayerProfile (1 / 2) (9 / 5) 4 4 50 10 hh hρ hM4 le_rfl hγ hZb
  have hd := ((theorem_damping_finite_bandwidth V_U).2 1 (by norm_num)).2.2.2.1
  have h1c : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  rw [h1c] at hd
  have hmat : lossyMatrix V_U 1 = fun _ =>
      (!![0, -(1 / 4 : ℂ); -(9 / 5 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [lossyMatrix_zener]
    funext _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  set a : ℂ := -(1 / 4 : ℂ)
  set b : ℂ := -(9 / 5 : ℂ)
  have hζ_val : a * b * (((1 / 2 : ℝ) : ℂ) ^ 2) = (9 / 80 : ℂ) := by
    simp only [a, b]; push_cast; norm_num
  have hζ_norm : ‖a * b * (((1 / 2 : ℝ) : ℂ) ^ 2)‖ ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [hζ_val]; norm_num
  have haz_norm : ‖a * ((1 / 2 : ℝ) : ℂ)‖ ≤ (1 / 4 : ℝ) * (1 / 2) := by
    simp only [a]; push_cast; norm_num
  have hbz_norm : ‖b * ((1 / 2 : ℝ) : ℂ)‖ ≤ (9 / 5 : ℝ) * (1 / 2) := by
    simp only [b]; push_cast; norm_num
  have hbnds := antiDiag_peanoBaker_bounds a b (1 / 2) (1 / 2) (1 / 4) (9 / 5) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hζ_norm haz_norm hbz_norm
  have hP_eq : lossyFundMat V_U 1 V_U.H =
      peanoBaker (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (1 / 2) := by
    change peanoBaker (lossyMatrix V_U 1) (1 / 2) = _
    rw [hmat]
  set ζ : ℂ := a * b * (((1 / 2 : ℝ) : ℂ) ^ 2)
  have hC3 : ∑ k ∈ Finset.range 3, ζ ^ k / ((2 * k).factorial : ℂ) =
      ((54107 / 51200 : ℝ) : ℂ) := by
    rw [sum_range_3, show ζ = (9 / 80 : ℂ) from hζ_val]
    push_cast
    norm_num
  have haS3 : (a * ((1 / 2 : ℝ) : ℂ)) *
      (∑ k ∈ Finset.range 3, ζ ^ k / ((2 * k + 1).factorial : ℂ)) =
      ((-260827 / 2048000 : ℝ) : ℂ) := by
    rw [sum_range_3, show ζ = (9 / 80 : ℂ) from hζ_val]
    simp only [a]
    push_cast
    norm_num
  have hbS3 : (b * ((1 / 2 : ℝ) : ℂ)) *
      (∑ k ∈ Finset.range 3, ζ ^ k / ((2 * k + 1).factorial : ℂ)) =
      ((-2347443 / 2560000 : ℝ) : ℂ) := by
    rw [sum_range_3, show ζ = (9 / 80 : ℂ) from hζ_val]
    simp only [b]
    push_cast
    norm_num
  have herr00 : ‖lossyFundMat V_U 1 V_U.H 0 0 - ((54107 / 51200 : ℝ) : ℂ)‖ ≤ 1 / 11520 := by
    calc
      ‖lossyFundMat V_U 1 V_U.H 0 0 - ((54107 / 51200 : ℝ) : ℂ)‖ ≤
          2 * ((1 / 2 : ℝ) ^ (2 * 3) / ((2 * 3).factorial : ℝ)) := by
        rw [hP_eq, ← hC3]; exact hbnds.1
      _ ≤ 1 / 11520 := by norm_num
  have herr11 : ‖lossyFundMat V_U 1 V_U.H 1 1 - ((54107 / 51200 : ℝ) : ℂ)‖ ≤ 1 / 11520 := by
    calc
      ‖lossyFundMat V_U 1 V_U.H 1 1 - ((54107 / 51200 : ℝ) : ℂ)‖ ≤
          2 * ((1 / 2 : ℝ) ^ (2 * 3) / ((2 * 3).factorial : ℝ)) := by
        rw [hP_eq, ← hC3]; exact hbnds.2.1
      _ ≤ 1 / 11520 := by norm_num
  have herr01 : ‖lossyFundMat V_U 1 V_U.H 0 1 - ((-260827 / 2048000 : ℝ) : ℂ)‖ ≤ 1 / 11520 := by
    calc
      ‖lossyFundMat V_U 1 V_U.H 0 1 - ((-260827 / 2048000 : ℝ) : ℂ)‖ ≤
          2 * (1 / 4) * ((1 / 2 : ℝ) ^ (2 * 3) / ((2 * 3).factorial : ℝ)) := by
        rw [hP_eq, ← haS3]; exact hbnds.2.2.1
      _ ≤ 1 / 11520 := by norm_num
  have herr10 : ‖lossyFundMat V_U 1 V_U.H 1 0 - ((-2347443 / 2560000 : ℝ) : ℂ)‖ ≤ 1 / 11520 := by
    calc
      ‖lossyFundMat V_U 1 V_U.H 1 0 - ((-2347443 / 2560000 : ℝ) : ℂ)‖ ≤
          2 * (9 / 5) * ((1 / 2 : ℝ) ^ (2 * 3) / ((2 * 3).factorial : ℝ)) := by
        rw [hP_eq, ← hbS3]; exact hbnds.2.2.2
      _ ≤ 1 / 11520 := by norm_num
  set Nc : ℂ := lossyFundMat V_U 1 V_U.H 1 1 - (V_U.Z_b : ℂ) * lossyFundMat V_U 1 V_U.H 0 1
  set Dc : ℂ := lossyDenom V_U 1
  have hZb_eq : (V_U.Z_b : ℂ) = 10 := by change ((10 : ℝ) : ℂ) = 10; norm_num
  have hNc_bound : ‖Nc‖ ≤ 95451 / 40960 + 11 / 11520 := by
    have hsplit : Nc = ((95451 / 40960 : ℝ) : ℂ) +
        ((lossyFundMat V_U 1 V_U.H 1 1 - ((54107 / 51200 : ℝ) : ℂ)) -
          10 * (lossyFundMat V_U 1 V_U.H 0 1 - ((-260827 / 2048000 : ℝ) : ℂ))) := by
      simp only [Nc, hZb_eq]; push_cast; ring
    rw [hsplit]
    calc
      ‖((95451 / 40960 : ℝ) : ℂ) +
          ((lossyFundMat V_U 1 V_U.H 1 1 - ((54107 / 51200 : ℝ) : ℂ)) -
            10 * (lossyFundMat V_U 1 V_U.H 0 1 - ((-260827 / 2048000 : ℝ) : ℂ)))‖ ≤
        ‖((95451 / 40960 : ℝ) : ℂ)‖ +
          (‖lossyFundMat V_U 1 V_U.H 1 1 - ((54107 / 51200 : ℝ) : ℂ)‖ +
            ‖(10 : ℂ) * (lossyFundMat V_U 1 V_U.H 0 1 - ((-260827 / 2048000 : ℝ) : ℂ))‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ 95451 / 40960 + (1 / 11520 + 10 * (1 / 11520)) := by
        rw [norm_mul]
        have h1 : ‖((95451 / 40960 : ℝ) : ℂ)‖ = 95451 / 40960 := by norm_num
        have h2 : ‖(10 : ℂ)‖ = 10 := by norm_num
        rw [h1, h2]
        linarith
      _ = 95451 / 40960 + 11 / 11520 := by norm_num
  have hDc_bound : 29400943 / 2560000 - 11 / 11520 ≤ ‖Dc‖ := by
    have herrD : ‖Dc - ((29400943 / 2560000 : ℝ) : ℂ)‖ ≤ 11 / 11520 := by
      have hsplit : Dc - ((29400943 / 2560000 : ℝ) : ℂ) =
          10 * (lossyFundMat V_U 1 V_U.H 0 0 - ((54107 / 51200 : ℝ) : ℂ)) -
            (lossyFundMat V_U 1 V_U.H 1 0 - ((-2347443 / 2560000 : ℝ) : ℂ)) := by
        simp only [Dc, lossyDenom, hZb_eq]; push_cast; ring
      rw [hsplit]
      calc
        ‖(10 : ℂ) * (lossyFundMat V_U 1 V_U.H 0 0 - ((54107 / 51200 : ℝ) : ℂ)) -
            (lossyFundMat V_U 1 V_U.H 1 0 - ((-2347443 / 2560000 : ℝ) : ℂ))‖ ≤
          ‖(10 : ℂ) * (lossyFundMat V_U 1 V_U.H 0 0 - ((54107 / 51200 : ℝ) : ℂ))‖ +
            ‖lossyFundMat V_U 1 V_U.H 1 0 - ((-2347443 / 2560000 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 10 * (1 / 11520) + 1 / 11520 := by
          rw [norm_mul]
          have h2 : ‖(10 : ℂ)‖ = 10 := by norm_num
          rw [h2]
          linarith
        _ = 11 / 11520 := by norm_num
    have htri : ‖((29400943 / 2560000 : ℝ) : ℂ)‖ ≤
        ‖Dc‖ + ‖Dc - ((29400943 / 2560000 : ℝ) : ℂ)‖ := by
      calc
        ‖((29400943 / 2560000 : ℝ) : ℂ)‖ = ‖Dc - (Dc - ((29400943 / 2560000 : ℝ) : ℂ))‖ :=
          congrArg norm (by ring)
        _ ≤ ‖Dc‖ + ‖Dc - ((29400943 / 2560000 : ℝ) : ℂ)‖ := norm_sub_le _ _
    have h0 : ‖((29400943 / 2560000 : ℝ) : ℂ)‖ = 29400943 / 2560000 := by norm_num
    linarith
  have hDc_pos : (0 : ℝ) < 29400943 / 2560000 - 11 / 11520 := by norm_num
  have hY_le : (lossyMobility V_U 1).re ≤
      (95451 / 40960 + 11 / 11520) / (29400943 / 2560000 - 11 / 11520) := by
    calc
      (lossyMobility V_U 1).re ≤ ‖lossyMobility V_U 1‖ := Complex.re_le_norm _
      _ = ‖Nc‖ / ‖Dc‖ := norm_div Nc Dc
      _ ≤ (95451 / 40960 + 11 / 11520) / ‖Dc‖ :=
          div_le_div_of_nonneg_right hNc_bound (norm_nonneg Dc)
      _ ≤ (95451 / 40960 + 11 / 11520) / (29400943 / 2560000 - 11 / 11520) :=
          div_le_div_of_nonneg_left (by norm_num) hDc_pos hDc_bound
  have hZb_real : V_U.Z_b = 10 := rfl
  calc
    lorentzAvg 1 (fun ω => ‖lossyAmp V_U (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
        V_U.Z_b * (lossyMobility V_U 1).re := hd
    _ ≤ 10 * ((95451 / 40960 + 11 / 11520) / (29400943 / 2560000 - 11 / 11520)) := by
        rw [hZb_real]; linarith
    _ < 204 / 100 := by norm_num

private noncomputable def prop1Rpoly (ω : ℝ) : ℝ :=
  10 - (1329 / 500) * ω ^ 2 + (592929 / 5000000) * ω ^ 4 -
    (352053 / 200000000) * ω ^ 6 + (712233 / 280000000000) * ω ^ 8 -
    (729 / 5600000000000) * ω ^ 10

private noncomputable def prop1Jpoly (ω : ℝ) : ℝ :=
  -(33 / 10) * ω + (4949 / 10000) * ω ^ 3 - (50319 / 4000000) * ω ^ 5 +
    (562113 / 5600000000) * ω ^ 7 - (3321 / 112000000000) * ω ^ 9

private noncomputable def prop1MajorantH (u : ℝ) : ℝ :=
  100 - (4227 / 100) * u + (308517 / 50000) * u ^ 2 - (263793 / 781250) * u ^ 3 +
    (103572 / 10000000) * u ^ 4 - (17321 / 100000000) * u ^ 5 +
    (115 / 100000000) * u ^ 6 + (2 / 1000000000) * u ^ 7

private lemma prop1_poly_le_majorantH {ω : ℝ} (hω0 : 0 ≤ ω) (hω3 : ω ≤ 3) :
    prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2 ≤ prop1MajorantH (ω ^ 2) := by
  set u : ℝ := ω ^ 2
  have hu0 : 0 ≤ u := sq_nonneg ω
  have hu9 : u ≤ 9 := by nlinarith
  have hu2 : u ^ 2 ≤ 81 := by nlinarith
  have hu3 : u ^ 3 ≤ 729 := by nlinarith
  have hring : prop1MajorantH u - (prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2) =
      (1 / 78125000) * u ^ 3 + (16167213 / 175000000000000) * u ^ 4 +
      (6127661 / 14000000000000000) * u ^ 5 + (1593759073 / 700000000000000000) * u ^ 6 +
      u ^ 7 * (128872619543 / 784000000000000000000 -
        (76512057219 / 78400000000000000000000) * u -
        (340194411 / 1568000000000000000000000) * u ^ 2 -
        (531441 / 31360000000000000000000000) * u ^ 3) := by
    simp only [u, prop1MajorantH, prop1Rpoly, prop1Jpoly]
    ring
  have hbrack : (0 : ℝ) ≤ 128872619543 / 784000000000000000000 -
      (76512057219 / 78400000000000000000000) * u -
      (340194411 / 1568000000000000000000000) * u ^ 2 -
      (531441 / 31360000000000000000000000) * u ^ 3 := by
    linarith
  have hdiff : 0 ≤ prop1MajorantH u - (prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2) := by
    rw [hring]
    positivity
  linarith

private lemma prop1_poly_ge_three {ω : ℝ} (hω0 : 0 ≤ ω) (hω3 : ω ≤ 3) :
    3 ≤ prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2 := by
  set u : ℝ := ω ^ 2
  have hu0 : 0 ≤ u := sq_nonneg ω
  have hu9 : u ≤ 9 := by nlinarith
  have hring : prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2 - 3 =
      (8798 / 1000000) * (u ^ 2 - (1919 / 100) * u + 61) ^ 2 +
      (185 / 100) * (u - 583 / 100) ^ 2 +
      (1383177 / 1000000 - (2532459 / 25000000) * u) +
      (35334161 / 5000000000) * u ^ 2 + (7617 / 625000000) * u ^ 3 +
      u ^ 4 * (272843832787 / 175000000000000 - (2424946127661 / 14000000000000000) * u) +
      (803406240927 / 700000000000000000) * u ^ 6 +
      (1439127380457 / 784000000000000000000) * u ^ 7 +
      (76512057219 / 78400000000000000000000) * u ^ 8 +
      (340194411 / 1568000000000000000000000) * u ^ 9 +
      (531441 / 31360000000000000000000000) * u ^ 10 := by
    simp only [u, prop1Rpoly, prop1Jpoly]
    ring
  have h1 : (0 : ℝ) ≤ 1383177 / 1000000 - (2532459 / 25000000) * u := by linarith
  have h2 : (0 : ℝ) ≤
      272843832787 / 175000000000000 - (2424946127661 / 14000000000000000) * u := by linarith
  have hdiff : 0 ≤ prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2 - 3 := by
    rw [hring]
    positivity
  linarith

private lemma prop1MajorantH_convex_max {a u b M : ℝ}
    (ha0 : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) (hb9 : b ≤ 9)
    (hHa : prop1MajorantH a ≤ M) (hHb : prop1MajorantH b ≤ M) :
    prop1MajorantH u ≤ M := by
  rcases eq_or_lt_of_le (hau.trans hub) with hab_eq | hab_lt
  · have hua : u = a := le_antisymm (hub.trans hab_eq.symm.le) hau
    rwa [hua]
  · set e1 : ℝ := a + u + b
    set h2 : ℝ := a ^ 2 + u ^ 2 + b ^ 2 + a * u + u * b + b * a
    set h3 : ℝ := a ^ 3 + u ^ 3 + b ^ 3 + a ^ 2 * u + a ^ 2 * b + u ^ 2 * a + u ^ 2 * b +
      b ^ 2 * a + b ^ 2 * u + a * u * b
    set h4 : ℝ := a ^ 4 + a ^ 3 * (u + b) + a ^ 2 * (u ^ 2 + u * b + b ^ 2) +
      a * (u ^ 3 + u ^ 2 * b + u * b ^ 2 + b ^ 3) +
      (u ^ 4 + u ^ 3 * b + u ^ 2 * b ^ 2 + u * b ^ 3 + b ^ 4)
    set h5 : ℝ := a ^ 5 + a ^ 4 * (u + b) + a ^ 3 * (u ^ 2 + u * b + b ^ 2) +
      a ^ 2 * (u ^ 3 + u ^ 2 * b + u * b ^ 2 + b ^ 3) +
      a * (u ^ 4 + u ^ 3 * b + u ^ 2 * b ^ 2 + u * b ^ 3 + b ^ 4) +
      (u ^ 5 + u ^ 4 * b + u ^ 3 * b ^ 2 + u ^ 2 * b ^ 3 + u * b ^ 4 + b ^ 5)
    set K : ℝ := (308517 / 50000) - (263793 / 781250) * e1 + (103572 / 10000000) * h2 -
      (17321 / 100000000) * h3 + (115 / 100000000) * h4 + (2 / 1000000000) * h5
    have hident : ((b - u) * prop1MajorantH a + (u - a) * prop1MajorantH b) -
        (b - a) * prop1MajorantH u = (b - a) * (u - a) * (b - u) * K := by
      simp only [prop1MajorantH, K, e1, h2, h3, h4, h5]
      ring
    have hh2_ge : (2 / 3 : ℝ) * e1 ^ 2 ≤ h2 := by
      have hsq : h2 - (2 / 3 : ℝ) * e1 ^ 2 =
          (1 / 6 : ℝ) * ((a - u) ^ 2 + (u - b) ^ 2 + (b - a) ^ 2) := by
        simp only [h2, e1]; ring
      have hnn : (0 : ℝ) ≤ (1 / 6 : ℝ) * ((a - u) ^ 2 + (u - b) ^ 2 + (b - a) ^ 2) := by
        positivity
      linarith
    have hquad_ge : (2 : ℝ) ≤
        (308517 / 50000) - (263793 / 781250) * e1 + (103572 / 10000000) * ((2 / 3) * e1 ^ 2) := by
      nlinarith [sq_nonneg (e1 - 351724 / 14385)]
    have hu0 : 0 ≤ u := ha0.trans hau
    have hb0 : 0 ≤ b := hu0.trans hub
    have hmono : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ 9 → 0 ≤ y → y ≤ 9 → 0 ≤ z → z ≤ 9 →
        x * y * z ≤ 729 := by
      intro x y z hx0 hx9 hy0 hy9 hz0 hz9
      have hxy : x * y ≤ 81 := by nlinarith
      nlinarith
    have ha9 : a ≤ 9 := (hau.trans hub).trans hb9
    have hu9 : u ≤ 9 := hub.trans hb9
    have hh3_le : h3 ≤ 7290 := by
      have m1 := hmono ha0 ha9 ha0 ha9 ha0 ha9
      have m2 := hmono hu0 hu9 hu0 hu9 hu0 hu9
      have m3 := hmono hb0 hb9 hb0 hb9 hb0 hb9
      have m4 := hmono ha0 ha9 ha0 ha9 hu0 hu9
      have m5 := hmono ha0 ha9 ha0 ha9 hb0 hb9
      have m6 := hmono hu0 hu9 hu0 hu9 ha0 ha9
      have m7 := hmono hu0 hu9 hu0 hu9 hb0 hb9
      have m8 := hmono hb0 hb9 hb0 hb9 ha0 ha9
      have m9 := hmono hb0 hb9 hb0 hb9 hu0 hu9
      have m10 := hmono ha0 ha9 hu0 hu9 hb0 hb9
      simp only [h3]
      linarith
    have hh4_nn : 0 ≤ h4 := by simp only [h4]; positivity
    have hh5_nn : 0 ≤ h5 := by simp only [h5]; positivity
    have hK_nn : 0 ≤ K := by simp only [K]; linarith
    have hconv_nn : 0 ≤ (b - a) * (u - a) * (b - u) * K :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab_lt.le) (sub_nonneg.mpr hau))
        (sub_nonneg.mpr hub)) hK_nn
    have hsec : (b - a) * prop1MajorantH u ≤ (b - a) * M := by
      calc
        (b - a) * prop1MajorantH u ≤
            (b - u) * prop1MajorantH a + (u - a) * prop1MajorantH b := by linarith
        _ ≤ (b - u) * M + (u - a) * M :=
            add_le_add (mul_le_mul_of_nonneg_left hHa (sub_nonneg.mpr hub))
              (mul_le_mul_of_nonneg_left hHb (sub_nonneg.mpr hau))
        _ = (b - a) * M := by ring
    exact le_of_mul_le_mul_left hsec (sub_pos.mpr hab_lt)

private lemma prop1_denom_bound
    (hh : (0 : ℝ) < 1 / 2) (hρ : (0 : ℝ) < 9 / 5) (hMR : (0 : ℝ) < 1)
    (hMU : (1 : ℝ) ≤ 4) (hγ : (0 : ℝ) < 50) (hZb : (0 : ℝ) < 10)
    {a_grid b_grid ω : ℝ}
    (ha0 : 0 ≤ a_grid) (haω : a_grid ≤ ω) (hωb : ω ≤ b_grid)
    (hb3 : b_grid ≤ 3) (hb_pos : 0 < b_grid) :
    let V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
    let s : ℂ := -Complex.I * (ω : ℂ)
    0 < ‖lossyDenom V s‖ ∧
    ‖lossyDenom V s‖ ≤
      Real.sqrt (prop1MajorantH (ω ^ 2)) /
          Real.sqrt ((1 + 16 * a_grid ^ 2 / 2500) ^ 3) +
        (158 / 7 : ℝ) * (((7 / 10 : ℝ) * b_grid) ^ 8 / 40320) := by
  set V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
  set s : ℂ := -Complex.I * (ω : ℂ)
  have hω0 : 0 ≤ ω := ha0.trans haω
  have hω3 : ω ≤ 3 := hωb.trans hb3
  set P1 : ℂ := (50 : ℂ) - Complex.I * (ω : ℂ)
  set Q : ℂ := (50 : ℂ) - 4 * Complex.I * (ω : ℂ)
  have hP1_sq : ‖P1‖ ^ 2 = 2500 + ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [P1] <;> ring
  have hQ_sq : ‖Q‖ ^ 2 = 2500 + 16 * ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Q] <;> ring
  have hP1_pos : 0 < ‖P1‖ := by
    by_contra! hle
    have h0 : ‖P1‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ω, hP1_sq, h0]
  have hQ_pos : 0 < ‖Q‖ := by
    by_contra! hle
    have h0 : ‖Q‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ω, hQ_sq, h0]
  have hP1_ne : P1 ≠ 0 := norm_ne_zero_iff.mp hP1_pos.ne'
  have hQ_ne : Q ≠ 0 := norm_ne_zero_iff.mp hQ_pos.ne'
  have hM_val : (1 : ℂ) + ((4 - 1 : ℝ) : ℂ) * (s / (s + (50 : ℂ))) = Q / P1 := by
    have hs50 : s + (50 : ℂ) = P1 := by simp only [s, P1]; ring
    rw [hs50, eq_div_iff hP1_ne, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hP1_ne]
    simp only [s, P1, Q]
    push_cast
    ring
  set a : ℂ := -(s / (Q / P1))
  set b : ℂ := -(s * ((9 / 5 : ℝ) : ℂ))
  have hmat : lossyMatrix V s = fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [lossyMatrix_zener]
    simp only [Complex.ofReal_one, Complex.ofReal_ofNat, hM_val]
    rfl
  have hP_eq : lossyFundMat V s V.H =
      peanoBaker (fun _ => (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ)) (1 / 2) := by
    change peanoBaker (lossyMatrix V s) (1 / 2) = _
    rw [hmat]
  set ζ : ℂ := a * b * (((1 / 2 : ℝ) : ℂ) ^ 2)
  have hζ_eq : ζ = -(9 / 20 : ℂ) * (ω : ℂ) ^ 2 * P1 / Q := by
    simp only [ζ, a, b, s]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [div_div_eq_mul_div]
    push_cast
    calc
      -((-Complex.I * (ω : ℂ) * P1) / Q) * -(-Complex.I * (ω : ℂ) * (9 / 5)) * (1 / 2) ^ 2 =
          ((9 / 20 : ℂ) * (Complex.I * Complex.I) * (ω : ℂ) ^ 2 * P1) / Q := by ring
      _ = -(9 / 20 : ℂ) * (ω : ℂ) ^ 2 * P1 / Q := by rw [hI2]; ring
  have hratio_le : ‖P1‖ / ‖Q‖ ≤ 1 := by
    rw [div_le_one₀ hQ_pos]
    refine (sq_le_sq₀ (norm_nonneg P1) (norm_nonneg Q)).mp ?_
    linarith [sq_nonneg ω, hP1_sq, hQ_sq]
  set r : ℝ := (7 / 10) * b_grid
  have hr_pos : 0 < r := by positivity
  have hrK : 2 * r ≤ (2 * 4 : ℕ) + 1 := by simp only [r]; push_cast; linarith
  have hζ_norm : ‖ζ‖ ≤ r ^ 2 := by
    rw [hζ_eq, norm_div, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hω0]
    have h920 : ‖(9 / 20 : ℂ)‖ = 9 / 20 := by norm_num
    rw [h920, mul_div_assoc]
    calc
      (9 / 20 : ℝ) * ω ^ 2 * (‖P1‖ / ‖Q‖) ≤ (9 / 20 : ℝ) * ω ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ ≤ (9 / 20 : ℝ) * b_grid ^ 2 := by nlinarith
      _ ≤ ((7 / 10 : ℝ) * b_grid) ^ 2 := by nlinarith
  have haz_norm : ‖a * ((1 / 2 : ℝ) : ℂ)‖ ≤ 1 * r := by
    have ha_eq : a * ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) * Complex.I * (ω : ℂ) * P1 / Q := by
      simp only [a, s]
      rw [div_div_eq_mul_div]
      push_cast
      ring
    rw [ha_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hω0, mul_div_assoc]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12, mul_one]
    calc
      (1 / 2 : ℝ) * ω * (‖P1‖ / ‖Q‖) ≤ (1 / 2 : ℝ) * ω * 1 :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ ≤ 1 * ((7 / 10 : ℝ) * b_grid) := by linarith
  have hbz_norm : ‖b * ((1 / 2 : ℝ) : ℂ)‖ ≤ (9 / 7) * r := by
    have hb_eq : b * ((1 / 2 : ℝ) : ℂ) = (9 / 10 : ℂ) * Complex.I * (ω : ℂ) := by
      simp only [b, s]; push_cast; ring
    rw [hb_eq, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hω0]
    have h910 : ‖(9 / 10 : ℂ)‖ = 9 / 10 := by norm_num
    rw [h910]
    simp only [r]
    linarith
  have hbnds := antiDiag_peanoBaker_bounds a b (1 / 2) r 1 (9 / 7) 4
    hr_pos.le zero_le_one (by norm_num) hrK hζ_norm haz_norm hbz_norm
  set C4 : ℂ := ∑ k ∈ Finset.range 4, ζ ^ k / ((2 * k).factorial : ℂ)
  set S4 : ℂ := ∑ k ∈ Finset.range 4, ζ ^ k / ((2 * k + 1).factorial : ℂ)
  set D3 : ℂ := (10 : ℂ) * C4 - (b * ((1 / 2 : ℝ) : ℂ)) * S4
  have hZb_eq : (V.Z_b : ℂ) = 10 := by change ((10 : ℝ) : ℂ) = 10; norm_num
  have hD_diff : ‖lossyDenom V s - D3‖ ≤ (158 / 7 : ℝ) * (r ^ 8 / 40320) := by
    have hsplit : lossyDenom V s - D3 =
        (10 : ℂ) * (lossyFundMat V s V.H 0 0 - C4) -
          (lossyFundMat V s V.H 1 0 - (b * ((1 / 2 : ℝ) : ℂ)) * S4) := by
      simp only [lossyDenom, D3, hZb_eq]; ring
    rw [hsplit]
    have h00 : ‖lossyFundMat V s V.H 0 0 - C4‖ ≤ 2 * (r ^ (2 * 4) / ((2 * 4).factorial : ℝ)) := by
      rw [hP_eq]; exact hbnds.1
    have h10 : ‖lossyFundMat V s V.H 1 0 - (b * ((1 / 2 : ℝ) : ℂ)) * S4‖ ≤
        2 * (9 / 7) * (r ^ (2 * 4) / ((2 * 4).factorial : ℝ)) := by
      rw [hP_eq]; exact hbnds.2.2.2
    calc
      ‖(10 : ℂ) * (lossyFundMat V s V.H 0 0 - C4) -
          (lossyFundMat V s V.H 1 0 - (b * ((1 / 2 : ℝ) : ℂ)) * S4)‖ ≤
        ‖(10 : ℂ)‖ * ‖lossyFundMat V s V.H 0 0 - C4‖ +
          ‖lossyFundMat V s V.H 1 0 - (b * ((1 / 2 : ℝ) : ℂ)) * S4‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 10 * (2 * (r ^ (2 * 4) / ((2 * 4).factorial : ℝ))) +
          2 * (9 / 7) * (r ^ (2 * 4) / ((2 * 4).factorial : ℝ)) := by
        have h10c : ‖(10 : ℂ)‖ = 10 := by norm_num
        rw [h10c]
        linarith
      _ = (158 / 7 : ℝ) * (r ^ 8 / 40320) := by
        rw [show (2 * 4 : ℕ) = 8 from rfl, show ((8 : ℕ).factorial : ℝ) = 40320 by norm_num]
        ring
  have hQ3_D3 : (Q / (50 : ℂ)) ^ 3 * D3 =
      (prop1Rpoly ω : ℂ) + (prop1Jpoly ω : ℂ) * Complex.I := by
    have hζQ : ζ * Q = -(9 / 20 : ℂ) * (ω : ℂ) ^ 2 * P1 := by
      rw [hζ_eq, div_mul_cancel₀ _ hQ_ne]
    have h1 : Q ^ 3 * ζ = Q ^ 2 * (ζ * Q) := by ring
    have h2 : Q ^ 3 * ζ ^ 2 = Q * (ζ * Q) ^ 2 := by ring
    have h3 : Q ^ 3 * ζ ^ 3 = (ζ * Q) ^ 3 := by ring
    have hbh : b * ((1 / 2 : ℝ) : ℂ) = (9 / 10 : ℂ) * Complex.I * (ω : ℂ) := by
      simp only [b, s]; push_cast; ring
    have hexp : Q ^ 3 * D3 =
        (10 : ℂ) * (Q ^ 3 + (Q ^ 3 * ζ) / 2 + (Q ^ 3 * ζ ^ 2) / 24 + (Q ^ 3 * ζ ^ 3) / 720) -
        ((9 / 10 : ℂ) * Complex.I * (ω : ℂ)) *
          (Q ^ 3 + (Q ^ 3 * ζ) / 6 + (Q ^ 3 * ζ ^ 2) / 120 + (Q ^ 3 * ζ ^ 3) / 5040) := by
      simp only [D3, C4, S4, hbh, sum_range_4]
      norm_num <;> ring
    have h50_3 : (50 : ℂ) ^ 3 = 125000 := by norm_num
    rw [div_pow, h50_3, div_mul_eq_mul_div, hexp, h1, h2, h3, hζQ]
    apply Complex.ext
    · simp [Q, P1, prop1Rpoly, pow_succ] <;> ring
    · simp [Q, P1, prop1Jpoly, pow_succ] <;> ring
  have hQ50_sq : ‖Q / (50 : ℂ)‖ ^ 2 = 1 + 16 * ω ^ 2 / 2500 := by
    rw [norm_div, div_pow, hQ_sq]
    have h50 : ‖(50 : ℂ)‖ = 50 := by norm_num
    rw [h50]
    ring
  have hQ50_pos : 0 < ‖Q / (50 : ℂ)‖ := by
    rw [norm_div]
    exact div_pos hQ_pos (by norm_num)
  have hD3_sq : ‖D3‖ ^ 2 =
      (prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2) / (1 + 16 * ω ^ 2 / 2500) ^ 3 := by
    have hn : ‖(Q / (50 : ℂ)) ^ 3 * D3‖ ^ 2 = prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2 := by
      rw [hQ3_D3, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [norm_mul, norm_pow, mul_pow] at hn
    have hpow6 : (‖Q / (50 : ℂ)‖ ^ 3) ^ 2 = (1 + 16 * ω ^ 2 / 2500) ^ 3 := by
      calc
        (‖Q / (50 : ℂ)‖ ^ 3) ^ 2 = (‖Q / (50 : ℂ)‖ ^ 2) ^ 3 := by ring
        _ = (1 + 16 * ω ^ 2 / 2500) ^ 3 := by rw [hQ50_sq]
    rw [hpow6] at hn
    have hden_pos : (0 : ℝ) < (1 + 16 * ω ^ 2 / 2500) ^ 3 := by positivity
    rw [eq_div_iff hden_pos.ne', mul_comm]
    exact hn
  have hD3_gt1 : 1 < ‖D3‖ := by
    refine (sq_lt_sq₀ zero_le_one (norm_nonneg D3)).mp ?_
    rw [hD3_sq, one_pow, lt_div_iff₀ (by positivity)]
    have hge3 := prop1_poly_ge_three hω0 hω3
    have hden_lt : (1 + 16 * ω ^ 2 / 2500) ^ 3 < 3 := by
      have h1 : 1 + 16 * ω ^ 2 / 2500 ≤ 1 + 16 * 9 / 2500 := by nlinarith
      calc
        (1 + 16 * ω ^ 2 / 2500) ^ 3 ≤ (1 + 16 * 9 / 2500 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
        _ < 3 := by norm_num
    linarith
  have htail_lt : (158 / 7 : ℝ) * (r ^ 8 / 40320) < 1 / 4 := by
    have hr_le : r ≤ 21 / 10 := by simp only [r]; linarith
    calc
      (158 / 7 : ℝ) * (r ^ 8 / 40320) ≤ (158 / 7 : ℝ) * ((21 / 10 : ℝ) ^ 8 / 40320) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le 8) (by norm_num))
          (by norm_num)
      _ < 1 / 4 := by norm_num
  have hD_pos : 0 < ‖lossyDenom V s‖ := by
    have htri : ‖D3‖ ≤ ‖lossyDenom V s‖ + ‖lossyDenom V s - D3‖ := by
      calc
        ‖D3‖ = ‖lossyDenom V s - (lossyDenom V s - D3)‖ := congrArg norm (by ring)
        _ ≤ ‖lossyDenom V s‖ + ‖lossyDenom V s - D3‖ := norm_sub_le _ _
    linarith
  have hD3_le : ‖D3‖ ≤
      Real.sqrt (prop1MajorantH (ω ^ 2)) / Real.sqrt ((1 + 16 * a_grid ^ 2 / 2500) ^ 3) := by
    have hH := prop1_poly_le_majorantH hω0 hω3
    have hH_nn : 0 ≤ prop1MajorantH (ω ^ 2) :=
      le_trans (by positivity) hH
    have ha_le_w : (1 + 16 * a_grid ^ 2 / 2500) ^ 3 ≤ (1 + 16 * ω ^ 2 / 2500) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have hsq_le : ‖D3‖ ^ 2 ≤
        (Real.sqrt (prop1MajorantH (ω ^ 2)) /
          Real.sqrt ((1 + 16 * a_grid ^ 2 / 2500) ^ 3)) ^ 2 := by
      rw [hD3_sq, div_pow, Real.sq_sqrt hH_nn, Real.sq_sqrt (by positivity)]
      calc
        (prop1Rpoly ω ^ 2 + prop1Jpoly ω ^ 2) / (1 + 16 * ω ^ 2 / 2500) ^ 3 ≤
            prop1MajorantH (ω ^ 2) / (1 + 16 * ω ^ 2 / 2500) ^ 3 :=
          div_le_div_of_nonneg_right hH (by positivity)
        _ ≤ prop1MajorantH (ω ^ 2) / (1 + 16 * a_grid ^ 2 / 2500) ^ 3 :=
          div_le_div_of_nonneg_left hH_nn (by positivity) ha_le_w
    exact (sq_le_sq₀ (norm_nonneg D3) (by positivity)).mp hsq_le
  have hD_le : ‖lossyDenom V s‖ ≤
      Real.sqrt (prop1MajorantH (ω ^ 2)) / Real.sqrt ((1 + 16 * a_grid ^ 2 / 2500) ^ 3) +
        (158 / 7 : ℝ) * (r ^ 8 / 40320) := by
    have htri : ‖lossyDenom V s‖ ≤ ‖D3‖ + ‖lossyDenom V s - D3‖ := by
      calc
        ‖lossyDenom V s‖ = ‖D3 + (lossyDenom V s - D3)‖ := congrArg norm (by ring)
        _ ≤ ‖D3‖ + ‖lossyDenom V s - D3‖ := norm_add_le _ _
    linarith
  exact ⟨hD_pos, hD_le⟩

private lemma prop1_grid_lower_bound
    (hh : (0 : ℝ) < 1 / 2) (hρ : (0 : ℝ) < 9 / 5) (hMR : (0 : ℝ) < 1)
    (hMU : (1 : ℝ) ≤ 4) (hγ : (0 : ℝ) < 50) (hZb : (0 : ℝ) < 10)
    (k : ℕ) (M_G Q_lb tail D_ub c : ℝ)
    (ha0 : 0 ≤ ((k : ℕ) : ℝ) / 10 := by norm_num)
    (hab : ((k : ℕ) : ℝ) / 10 ≤ ((k + 1 : ℕ) : ℝ) / 10 := by norm_num)
    (hb3 : ((k + 1 : ℕ) : ℝ) / 10 ≤ 3 := by norm_num)
    (hb_pos : 0 < ((k + 1 : ℕ) : ℝ) / 10 := by norm_num)
    (hHa : prop1MajorantH ((((k : ℕ) : ℝ) / 10) ^ 2) ≤ M_G := by norm_num [prop1MajorantH])
    (hHb : prop1MajorantH ((((k + 1 : ℕ) : ℝ) / 10) ^ 2) ≤ M_G := by norm_num [prop1MajorantH])
    (hQ_pos : 0 < Q_lb := by norm_num)
    (hQ_sq : Q_lb ^ 2 ≤ (1 + 16 * (((k : ℕ) : ℝ) / 10) ^ 2 / 2500) ^ 3 := by norm_num)
    (htail : (158 / 7 : ℝ) * (((7 / 10 : ℝ) * (((k + 1 : ℕ) : ℝ) / 10)) ^ 8 / 40320) ≤ tail := by
      norm_num)
    (hD_gt : tail < D_ub := by norm_num)
    (hD_sq : M_G ≤ (Q_lb * (D_ub - tail)) ^ 2 := by norm_num)
    (hc : c ≤ (1 / (1 + (((k + 1 : ℕ) : ℝ) / 10) ^ 2)) * (100 / D_ub ^ 2) := by norm_num) :
    let V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
    c * (1 / 10) ≤ ∫ ω in (((k : ℕ) : ℝ) / 10)..(((k + 1 : ℕ) : ℝ) / 10),
      (1 / (1 ^ 2 + ω ^ 2)) * ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2 := by
  set V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
  set a : ℝ := ((k : ℕ) : ℝ) / 10
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / 10
  set g : ℝ → ℝ := fun ω => (1 / (1 ^ 2 + ω ^ 2)) * ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2
  have h_int_Ioi := ((theorem_damping_finite_bandwidth V).2 1 (by norm_num)).1
  have hg_int : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact h_int_Ioi.mono_set (fun ω hω => lt_of_le_of_lt ha0 hω.1)
  have hpt : ∀ ω ∈ Icc a b, c ≤ g ω := by
    intro ω ⟨haω, hωb⟩
    have hden := prop1_denom_bound hh hρ hMR hMU hγ hZb ha0 haω hωb hb3 hb_pos
    have hHu : prop1MajorantH (ω ^ 2) ≤ M_G :=
      prop1MajorantH_convex_max (sq_nonneg a) (by nlinarith) (by nlinarith) (by nlinarith) hHa hHb
    have hsqrtH : Real.sqrt (prop1MajorantH (ω ^ 2)) ≤ Q_lb * (D_ub - tail) := by
      rw [← Real.sqrt_sq (mul_nonneg hQ_pos.le (sub_nonneg.mpr hD_gt.le))]
      exact Real.sqrt_le_sqrt (hHu.trans hD_sq)
    have hsqrtQ : Q_lb ≤ Real.sqrt ((1 + 16 * a ^ 2 / 2500) ^ 3) := by
      rw [← Real.sqrt_sq hQ_pos.le]
      exact Real.sqrt_le_sqrt hQ_sq
    have hquot : Real.sqrt (prop1MajorantH (ω ^ 2)) /
        Real.sqrt ((1 + 16 * a ^ 2 / 2500) ^ 3) ≤ D_ub - tail := by
      calc
        Real.sqrt (prop1MajorantH (ω ^ 2)) / Real.sqrt ((1 + 16 * a ^ 2 / 2500) ^ 3) ≤
            (Q_lb * (D_ub - tail)) / Real.sqrt ((1 + 16 * a ^ 2 / 2500) ^ 3) :=
          div_le_div_of_nonneg_right hsqrtH (Real.sqrt_nonneg _)
        _ ≤ (Q_lb * (D_ub - tail)) / Q_lb :=
          div_le_div_of_nonneg_left (mul_nonneg hQ_pos.le (sub_nonneg.mpr hD_gt.le))
            hQ_pos hsqrtQ
        _ = D_ub - tail := mul_div_cancel_left₀ _ hQ_pos.ne'
    have hD_le : ‖lossyDenom V (-Complex.I * (ω : ℂ))‖ ≤ D_ub := by
      calc
        ‖lossyDenom V (-Complex.I * (ω : ℂ))‖ ≤
            Real.sqrt (prop1MajorantH (ω ^ 2)) /
                Real.sqrt ((1 + 16 * a ^ 2 / 2500) ^ 3) +
              (158 / 7 : ℝ) * (((7 / 10 : ℝ) * b) ^ 8 / 40320) := hden.2
        _ ≤ (D_ub - tail) + tail := add_le_add hquot htail
        _ = D_ub := sub_add_cancel D_ub tail
    have hD_sq_le : ‖lossyDenom V (-Complex.I * (ω : ℂ))‖ ^ 2 ≤ D_ub ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hD_le 2
    have hD_sq_pos : 0 < ‖lossyDenom V (-Complex.I * (ω : ℂ))‖ ^ 2 := pow_pos hden.1 2
    have hamp_eq : ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2 =
        100 / ‖lossyDenom V (-Complex.I * (ω : ℂ))‖ ^ 2 := by
      simp only [lossyAmp, norm_div, div_pow]
      have hZb_n : ‖(V.Z_b : ℂ)‖ ^ 2 = 100 := by
        change ‖((10 : ℝ) : ℂ)‖ ^ 2 = 100
        norm_num
      rw [hZb_n]
    have hw_le : 1 / (1 + b ^ 2) ≤ 1 / (1 ^ 2 + ω ^ 2) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    have ha_le : 100 / D_ub ^ 2 ≤ ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2 := by
      rw [hamp_eq]
      exact div_le_div_of_nonneg_left (by norm_num) hD_sq_pos hD_sq_le
    calc
      c ≤ (1 / (1 + b ^ 2)) * (100 / D_ub ^ 2) := hc
      _ ≤ (1 / (1 ^ 2 + ω ^ 2)) * ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2 :=
          mul_le_mul hw_le ha_le (by positivity) (by positivity)
  have hba : b - a = 1 / 10 := by
    simp only [a, b]
    push_cast
    ring
  calc
    c * (1 / 10) = (b - a) • c := by rw [hba, smul_eq_mul, mul_comm]
    _ = ∫ _ in a..b, c := (intervalIntegral.integral_const c).symm
    _ ≤ ∫ ω in a..b, g ω :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const hg_int hpt

private lemma prop1_V_lower_bound
    (hh : (0 : ℝ) < 1 / 2) (hρ : (0 : ℝ) < 9 / 5) (hMR : (0 : ℝ) < 1)
    (hMU : (1 : ℝ) ≤ 4) (hγ : (0 : ℝ) < 50) (hZb : (0 : ℝ) < 10) :
    let V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
    (205 / 100 : ℝ) < lorentzAvg 1 (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) := by
  set V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
  set g : ℝ → ℝ := fun ω => (1 / (1 ^ 2 + ω ^ 2)) * ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2
  have h_int_Ioi := ((theorem_damping_finite_bandwidth V).2 1 (by norm_num)).1
  set f : ℕ → ℝ := fun k => ∫ ω in (((k : ℕ) : ℝ) / 10)..(((k + 1 : ℕ) : ℝ) / 10), g ω
  have h0 : (9897 / 10000 : ℝ) * (1 / 10) ≤ f 0 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 0 (1000001 / 10000) 1 (1 / 50000) (5001 / 500) (9897 / 10000)
  have h1 : (9653 / 10000 : ℝ) * (1 / 10) ≤ f 1 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 1 (995781 / 10000) 1 (1 / 50000) (499 / 50) (9653 / 10000)
  have h2 : (4667 / 5000 : ℝ) * (1 / 10) ≤ f 2 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 2 (122899 / 1250) (10003 / 10000) (1 / 50000) (4957 / 500) (4667 / 5000)
  have h3 : (1121 / 1250 : ℝ) * (1 / 10) ≤ f 3 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 3 (120307 / 1250) (1251 / 1250) (1 / 50000) (2451 / 250) (1121 / 1250)
  have h4 : (8589 / 10000 : ℝ) * (1 / 10) ≤ f 4 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 4 (186787 / 2000) (2003 / 2000) (1 / 50000) (9651 / 1000) (8589 / 10000)
  have h5 : (8223 / 10000 : ℝ) * (1 / 10) ≤ f 5 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 5 (898131 / 10000) (1253 / 1250) (1 / 50000) (1182 / 125) (8223 / 10000)
  have h6 : (3947 / 5000 : ℝ) * (1 / 10) ≤ f 6 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 6 (85567 / 1000) (5017 / 5000) (1 / 50000) (461 / 50) (3947 / 5000)
  have h7 : (3811 / 5000 : ℝ) * (1 / 10) ≤ f 7 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 7 (403651 / 5000) (10047 / 10000) (1 / 50000) (1118 / 125) (3811 / 5000)
  have h8 : (3707 / 5000 : ℝ) * (1 / 10) ≤ f 8 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 8 (753879 / 10000) (10061 / 10000) (3 / 100000) (1079 / 125) (3707 / 5000)
  have h9 : (7287 / 10000 : ℝ) * (1 / 10) ≤ f 9 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 9 (174087 / 2500) (10077 / 10000) (1 / 20000) (8283 / 1000) (7287 / 10000)
  have h10 : (1813 / 2500 : ℝ) * (1 / 10) ≤ f 10 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 10 (63573 / 1000) (631 / 625) (1 / 12500) (7899 / 1000) (1813 / 2500)
  have h11 : (1463 / 2000 : ℝ) * (1 / 10) ≤ f 11 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 11 (57311 / 1000) (2529 / 2500) (3 / 20000) (1497 / 200) (1463 / 2000)
  have h12 : (3747 / 5000 : ℝ) * (1 / 10) ≤ f 12 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 12 (254807 / 5000) (5069 / 5000) (7 / 25000) (7043 / 1000) (3747 / 5000)
  have h13 : (781 / 1000 : ℝ) * (1 / 10) ≤ f 13 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 13 (446393 / 10000) (5081 / 5000) (49 / 100000) (6577 / 1000) (781 / 1000)
  have h14 : (1037 / 1250 : ℝ) * (1 / 10) ≤ f 14 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 14 (96151 / 2500) (2547 / 2500) (21 / 25000) (609 / 100) (1037 / 1250)
  have h15 : (4499 / 5000 : ℝ) * (1 / 10) ≤ f 15 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 15 (65079 / 2000) (1277 / 1250) (7 / 5000) (5587 / 1000) (4499 / 5000)
  have h16 : (1997 / 2000 : ℝ) * (1 / 10) ≤ f 16 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 16 (269881 / 10000) (5123 / 5000) (227 / 100000) (2537 / 500) (1997 / 2000)
  have h17 : (5671 / 5000 : ℝ) * (1 / 10) ≤ f 17 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 17 (54783 / 2500) (5139 / 5000) (357 / 100000) (114 / 25) (5671 / 5000)
  have h18 : (6599 / 5000 : ℝ) * (1 / 10) ≤ f 18 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 18 (43539 / 2500) (1289 / 1250) (11 / 2000) (2027 / 500) (6599 / 5000)
  have h19 : (7837 / 5000 : ℝ) * (1 / 10) ≤ f 19 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 19 (3397 / 250) (2587 / 2500) (207 / 25000) (893 / 250) (7837 / 5000)
  have h20 : (3759 / 2000 : ℝ) * (1 / 10) ≤ f 20 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 20 (21029 / 2000) (5193 / 5000) (611 / 50000) (392 / 125) (3759 / 2000)
  have h21 : (5551 / 2500 : ℝ) * (1 / 10) ≤ f 21 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 21 (16537 / 2000) (5213 / 5000) (443 / 25000) (2777 / 1000) (5551 / 2500)
  have h22 : (24681 / 10000 : ℝ) * (1 / 10) ≤ f 22 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 22 (17281 / 2500) (2617 / 2500) (2529 / 100000) (1269 / 500) (24681 / 10000)
  have h23 : (5621 / 2500 : ℝ) * (1 / 10) ≤ f 23 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 23 (70601 / 10000) (657 / 625) (1777 / 50000) (513 / 200) (5621 / 2500)
  have h24 : (3437 / 2000 : ℝ) * (1 / 10) ≤ f 24 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 24 (3451 / 400) (5279 / 5000) (2463 / 50000) (2833 / 1000) (3437 / 2000)
  have h25 : (6191 / 5000 : ℝ) * (1 / 10) ≤ f 25 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 25 (56061 / 5000) (2121 / 2000) (6741 / 100000) (1613 / 500) (6191 / 5000)
  have h26 : (8787 / 10000 : ℝ) * (1 / 10) ≤ f 26 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 26 (148149 / 10000) (2131 / 2000) (2279 / 25000) (741 / 200) (8787 / 10000)
  have h27 : (1573 / 2500 : ℝ) * (1 / 10) ≤ f 27 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 27 (194243 / 10000) (10707 / 10000) (6097 / 50000) (106 / 25) (1573 / 2500)
  have h28 : (4591 / 10000 : ℝ) * (1 / 10) ≤ f 28 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 28 (250181 / 10000) (5381 / 5000) (3229 / 20000) (4811 / 1000) (4591 / 10000)
  have h29 : (171 / 500 : ℝ) * (1 / 10) ≤ f 29 :=
    prop1_grid_lower_bound hh hρ hMR hMU hγ hZb 29 (78909 / 2500) (5409 / 5000) (847 / 4000) (5407 / 1000) (171 / 500)
  have hadj : ∑ k ∈ Finset.range 30, f k =
        ∫ ω in (((0 : ℕ) : ℝ) / 10)..(((30 : ℕ) : ℝ) / 10), g ω := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun k _ => ?_
    have hab_k : ((k : ℕ) : ℝ) / 10 ≤ ((k + 1 : ℕ) : ℝ) / 10 := by
      push_cast; linarith
    have ha0_k : (0 : ℝ) ≤ ((k : ℕ) : ℝ) / 10 := by positivity
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab_k]
    exact h_int_Ioi.mono_set (fun ω hω => lt_of_le_of_lt ha0_k hω.1)
  have hsum_ge : (161533 / 50000 : ℝ) ≤ ∑ k ∈ Finset.range 30, f k := by
    rw [sum_range_30]
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]
  have hint_03 : (161533 / 50000 : ℝ) ≤ ∫ ω in (0 : ℝ)..3, g ω := by
    have h0eq : (((0 : ℕ) : ℝ) / 10) = 0 := by norm_num
    have h30eq : (((30 : ℕ) : ℝ) / 10) = 3 := by norm_num
    rw [hadj, h0eq, h30eq] at hsum_ge
    exact hsum_ge
  have hint_Ioi : ∫ ω in (0 : ℝ)..3, g ω ≤ ∫ ω in Ioi (0 : ℝ), g ω := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact setIntegral_mono_set h_int_Ioi
      (ae_of_all _ fun ω => by simp only [g]; positivity)
      (ae_of_all _ Ioc_subset_Ioi_self)
  have hpi_lt : Real.pi < 31416 / 10000 := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    exact h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_gt : (2 / (31416 / 10000 : ℝ)) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
    linarith
  calc
    (205 / 100 : ℝ) < (2 / (31416 / 10000 : ℝ)) * (161533 / 50000) := by norm_num
    _ < (2 / Real.pi) * (161533 / 50000) := by nlinarith
    _ ≤ (2 / Real.pi) * ∫ ω in Ioi (0 : ℝ), g ω :=
        mul_le_mul_of_nonneg_left (hint_03.trans hint_Ioi) (by positivity)
    _ = lorentzAvg 1 (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) := rfl

/-- **Proposition 1 (`prop:unrelaxed`):**
For the single-layer Zener solid (`h = 0.5, ρ₁ = 1.8, M_R = 1.0, M_U = 4.0, γ = 50.0, Z_b = 10.0`)
at `η = 1.0`, the lossy Lorentzian mean strictly exceeds the unrelaxed elastic Lorentzian mean
`Z_b Y_{elastic,M_U}(1)` while strictly obeying Theorem 3's relaxed-modulus chain. -/
theorem proposition_unrelaxed_counterexample
    (hh : (0 : ℝ) < 1 / 2) (hρ : (0 : ℝ) < 9 / 5) (hMR : (0 : ℝ) < 1)
    (hMU : (1 : ℝ) ≤ 4) (hM4 : (0 : ℝ) < 4) (hγ : (0 : ℝ) < 50) (hZb : (0 : ℝ) < 10) :
    let V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
    let V_U := zenerLayerProfile (1 / 2) (9 / 5) 4 4 50 10 hh hρ hM4 le_rfl hγ hZb
    lorentzAvg 1 (fun ω => ‖lossyAmp V_U (-Complex.I * (ω : ℂ))‖ ^ 2) <
      lorentzAvg 1 (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ∧
    lorentzAvg 1 (fun ω => ‖lossyAmp V (-Complex.I * (ω : ℂ))‖ ^ 2) ≤
      V.Z_b * (lossyMobility V 1).re ∧
    V.Z_b * (lossyMobility V 1).re ≤
      V.Z_b * (lossyMobility V.relaxedElastic 1).re := by
  set V := zenerLayerProfile (1 / 2) (9 / 5) 1 4 50 10 hh hρ hMR hMU hγ hZb
  have hd := (theorem_damping_finite_bandwidth V).2 1 (by norm_num)
  have h1c : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  have hVU := prop1_VU_upper_bound hh hρ hM4 hγ hZb
  have hV := prop1_V_lower_bound hh hρ hMR hMU hγ hZb
  refine ⟨by linarith, ?_, ?_⟩
  · simpa only [h1c] using hd.2.2.2.1
  · simpa only [h1c] using hd.2.2.2.2

/-! ## Proposition 2(i) (`proposition_fastlayer_sh`) -/

/-- **Proposition 2(i) (Oblique SH fast surface layer counterexample):**
For `ρ₁ = 3, β₁ = 7, h₁ = 2, ρ_b = 2.8, β_b = 3.5, p = 0.20`, the oblique-SH denominator
vanishes at the exact positive real sequence `s_k = (h₁ κ₁)⁻¹ (arctan(Z_b / (μ₁ κ₁)) + k π)`
for all `k : ℕ`, with `s_0 > 0`, and `Y(2, p) < 0`. -/
theorem proposition_fastlayer_sh :
    let ρ₁ : ℝ := 3
    let β₁ : ℝ := 7
    let h₁ : ℝ := 2
    let ρ_b : ℝ := 14 / 5
    let β_b : ℝ := 7 / 2
    let p : ℝ := 1 / 5
    let κ₁ := Real.sqrt (p ^ 2 - β₁⁻¹ ^ 2)
    let μ₁ := ρ₁ * β₁ ^ 2
    let Z_b := ρ_b * β_b * Real.sqrt (1 - p ^ 2 * β_b ^ 2)
    (∀ k : ℕ,
      let s_k := (h₁ * κ₁)⁻¹ * (Real.arctan (Z_b / (μ₁ * κ₁)) + (k : ℝ) * Real.pi)
      0 < s_k ∧ supercriticalSHDenom ρ₁ β₁ h₁ ρ_b β_b p s_k = 0) ∧
    supercriticalSHMobility ρ₁ β₁ h₁ ρ_b β_b p 2 < 0 := by
  set κ₁ : ℝ := Real.sqrt ((1 / 5 : ℝ) ^ 2 - (7 : ℝ)⁻¹ ^ 2)
  set μ₁ : ℝ := (3 : ℝ) * (7 : ℝ) ^ 2
  set Z_b : ℝ := (14 / 5 : ℝ) * (7 / 2 : ℝ) * Real.sqrt (1 - (1 / 5 : ℝ) ^ 2 * (7 / 2 : ℝ) ^ 2)
  have hκ₁_pos : 0 < κ₁ := Real.sqrt_pos.mpr (by norm_num)
  have hκ₁_sq : κ₁ ^ 2 = 24 / 1225 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hμ₁_pos : 0 < μ₁ := by norm_num [μ₁]
  have hZb_pos : 0 < Z_b := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hZb_sq : Z_b ^ 2 = 122451 / 2500 := by
    simp only [Z_b, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (1 / 5) ^ 2 * (7 / 2) ^ 2)]
    norm_num
  have hr_pos : 0 < Z_b / (μ₁ * κ₁) := div_pos hZb_pos (mul_pos hμ₁_pos hκ₁_pos)
  refine ⟨fun k => ?_, ?_⟩
  · set r : ℝ := Z_b / (μ₁ * κ₁)
    set s_k : ℝ := ((2 : ℝ) * κ₁)⁻¹ * (Real.arctan r + (k : ℝ) * Real.pi)
    have harctan_pos : 0 < Real.arctan r := Real.arctan_pos.mpr hr_pos
    have hkpi_nn : 0 ≤ (k : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le
    have hsk_pos : 0 < s_k :=
      mul_pos (inv_pos.mpr (mul_pos (by norm_num) hκ₁_pos))
        (add_pos_of_pos_of_nonneg harctan_pos hkpi_nn)
    refine ⟨hsk_pos, ?_⟩
    change Z_b * Real.cos (s_k * 2 * κ₁) - μ₁ * κ₁ * Real.sin (s_k * 2 * κ₁) = 0
    have hθ : s_k * 2 * κ₁ = Real.arctan r + (k : ℝ) * Real.pi := by
      have h2κ : (2 : ℝ) * κ₁ ≠ 0 := (mul_pos (by norm_num) hκ₁_pos).ne'
      calc
        s_k * 2 * κ₁ =
            (Real.arctan r + (k : ℝ) * Real.pi) * (((2 : ℝ) * κ₁)⁻¹ * ((2 : ℝ) * κ₁)) := by
          simp only [s_k]; ring
        _ = Real.arctan r + (k : ℝ) * Real.pi := by rw [inv_mul_cancel₀ h2κ, mul_one]
    rw [hθ, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, Real.cos_arctan, Real.sin_arctan]
    have hμκ_r : μ₁ * κ₁ * r = Z_b := mul_div_cancel₀ Z_b (mul_pos hμ₁_pos hκ₁_pos).ne'
    calc
      Z_b * ((-1) ^ k * (1 / Real.sqrt (1 + r ^ 2))) -
          μ₁ * κ₁ * ((-1) ^ k * (r / Real.sqrt (1 + r ^ 2))) =
        (Z_b - μ₁ * κ₁ * r) * ((-1) ^ k * (1 / Real.sqrt (1 + r ^ 2))) := by ring
      _ = 0 := by rw [hμκ_r, sub_self, zero_mul]
  · set θ : ℝ := (2 : ℝ) * 2 * κ₁
    have hθ_pos : 0 < θ := by positivity
    have hθ_sq : θ ^ 2 = 384 / 1225 := by
      calc
        θ ^ 2 = 16 * κ₁ ^ 2 := by simp only [θ]; ring
        _ = 384 / 1225 := by rw [hκ₁_sq]; norm_num
    have hθ_gt : (11 / 20 : ℝ) < θ := by
      refine (sq_lt_sq₀ (by norm_num) hθ_pos.le).mp ?_
      rw [hθ_sq]
      norm_num
    have hθ_lt : θ < 3 / 5 := by
      refine (sq_lt_sq₀ hθ_pos.le (by norm_num)).mp ?_
      rw [hθ_sq]
      norm_num
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      linarith [Real.pi_gt_three]
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], hθ_lt_pi2⟩
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_gt_three])
    have hr_lt : Z_b / (μ₁ * κ₁) < 2 / 5 := by
      refine (sq_lt_sq₀ hr_pos.le (by norm_num)).mp ?_
      calc
        (Z_b / (μ₁ * κ₁)) ^ 2 = Z_b ^ 2 / (μ₁ ^ 2 * κ₁ ^ 2) := by ring
        _ = (122451 / 2500) / ((3 * 7 ^ 2) ^ 2 * (24 / 1225)) := by rw [hZb_sq, hκ₁_sq]
        _ < (2 / 5) ^ 2 := by norm_num
    have htan_gt : Z_b / (μ₁ * κ₁) < Real.tan θ := by
      have hlt := Real.lt_tan hθ_pos hθ_lt_pi2
      linarith
    rw [Real.tan_eq_sin_div_cos] at htan_gt
    have hden_neg : supercriticalSHDenom 3 7 2 (14 / 5) (7 / 2) (1 / 5) 2 < 0 := by
      change Z_b * Real.cos θ - μ₁ * κ₁ * Real.sin θ < 0
      rw [div_lt_div_iff₀ (mul_pos hμ₁_pos hκ₁_pos) hcos_pos,
        mul_comm (Real.sin θ) (μ₁ * κ₁)] at htan_gt
      linarith
    have hnum_pos : 0 < μ₁ * κ₁ * Real.cos θ + Z_b * Real.sin θ := by positivity
    change (μ₁ * κ₁ * Real.cos θ + Z_b * Real.sin θ) /
        (μ₁ * κ₁ * supercriticalSHDenom 3 7 2 (14 / 5) (7 / 2) (1 / 5) 2) < 0
    exact div_neg_of_pos_of_neg hnum_pos (mul_neg_of_pos_of_neg (mul_pos hμ₁_pos hκ₁_pos) hden_neg)

/-! ## Helpers for Proposition 2(ii) (`proposition_fastlayer_psv`) -/

private structure LayerProjectorData
    (M E₁ E₁M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (α β : ℝ) : Prop where
  hM_E1 : M * E₁ = E₁M
  hM_E1M : M * E₁M = α • E₁
  hM2 : M * M = α • E₁ + β • (1 - E₁)

private lemma LayerProjectorData.pow_even_odd
    {M E₁ E₁M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {α β : ℝ}
    (hP : LayerProjectorData M E₁ E₁M α β) (k : ℕ) :
    M ^ (2 * k) = α ^ k • E₁ + β ^ k • (1 - E₁) ∧
    M ^ (2 * k + 1) = α ^ k • E₁M + β ^ k • (M - E₁M) := by
  induction k with
  | zero =>
    constructor
    · simp [add_sub_cancel]
    · simp [add_sub_cancel]
  | succ m ih =>
    have hodd : M ^ (2 * m + 1) = α ^ m • E₁M + β ^ m • (M - E₁M) := ih.2
    have heven_next : M ^ (2 * (m + 1)) = α ^ (m + 1) • E₁ + β ^ (m + 1) • (1 - E₁) := by
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hidx, pow_succ', hodd, mul_add, mul_smul_comm, mul_smul_comm, hP.hM_E1M, mul_sub,
        hP.hM2, hP.hM_E1M, add_sub_cancel_left, smul_smul, smul_smul, ← pow_succ, ← pow_succ]
    have hodd_next : M ^ (2 * (m + 1) + 1) = α ^ (m + 1) • E₁M + β ^ (m + 1) • (M - E₁M) := by
      rw [pow_succ', heven_next, mul_add, mul_smul_comm, mul_smul_comm, hP.hM_E1, mul_sub,
        Matrix.mul_one, hP.hM_E1]
    exact ⟨heven_next, hodd_next⟩

private lemma LayerProjectorData.smul_pow_even
    {M E₁ E₁M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {α β : ℝ}
    (hP : LayerProjectorData M E₁ E₁M α β) (t : ℝ) (k : ℕ) :
    (t • M) ^ (2 * k) = (t ^ 2 * α) ^ k • E₁ + (t ^ 2 * β) ^ k • (1 - E₁) := by
  rw [smul_pow, (hP.pow_even_odd k).1, smul_add, smul_smul, smul_smul, pow_mul t 2 k,
    mul_pow, mul_pow]

private lemma LayerProjectorData.smul_pow_odd
    {M E₁ E₁M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {α β : ℝ}
    (hP : LayerProjectorData M E₁ E₁M α β) (t : ℝ) (k : ℕ) :
    (t • M) ^ (2 * k + 1) = (t * (t ^ 2 * α) ^ k) • E₁M + (t * (t ^ 2 * β) ^ k) • (M - E₁M) := by
  rw [smul_pow, (hP.pow_even_odd k).2, smul_add, smul_smul, smul_smul, pow_succ' t (2 * k),
    pow_mul t 2 k, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]

private lemma LayerProjectorData.term_abs_le
    {M E₁ E₁M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {α β t r C : ℝ}
    (hP : LayerProjectorData M E₁ E₁M α β)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hα : |t ^ 2 * α| ≤ r ^ 2) (hβ : |t ^ 2 * β| ≤ r ^ 2)
    (heven : ∀ i j, |E₁ i j| + |(1 - E₁) i j| ≤ C)
    (hodd : ∀ i j, (|t| / r) * (|E₁M i j| + |(M - E₁M) i j|) ≤ C)
    (n : ℕ) (i j : Fin 2 ⊕ Fin 2) :
    |((n.factorial : ℝ)⁻¹ * ((t • M) ^ n) i j)| ≤ C * (r ^ n / (n.factorial : ℝ)) := by
  rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [hP.smul_pow_even t k, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hkα : |t ^ 2 * α| ^ k ≤ r ^ (2 * k) := by
      rw [pow_mul r 2 k]; exact pow_le_pow_left₀ (abs_nonneg _) hα k
    have hkβ : |t ^ 2 * β| ^ k ≤ r ^ (2 * k) := by
      rw [pow_mul r 2 k]; exact pow_le_pow_left₀ (abs_nonneg _) hβ k
    calc
      |(t ^ 2 * α) ^ k * E₁ i j + (t ^ 2 * β) ^ k * (1 - E₁) i j| ≤
          |(t ^ 2 * α) ^ k * E₁ i j| + |(t ^ 2 * β) ^ k * (1 - E₁) i j| :=
        abs_add_le _ _
      _ = |t ^ 2 * α| ^ k * |E₁ i j| + |t ^ 2 * β| ^ k * |(1 - E₁) i j| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
      _ ≤ r ^ (2 * k) * |E₁ i j| + r ^ (2 * k) * |(1 - E₁) i j| :=
          add_le_add (mul_le_mul_of_nonneg_right hkα (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hkβ (abs_nonneg _))
      _ = (|E₁ i j| + |(1 - E₁) i j|) * r ^ (2 * k) := by ring
      _ ≤ C * r ^ (2 * k) := mul_le_mul_of_nonneg_right (heven i j) (by positivity)
  · rw [hP.smul_pow_odd t k, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hkα : |t ^ 2 * α| ^ k ≤ r ^ (2 * k) := by
      rw [pow_mul r 2 k]; exact pow_le_pow_left₀ (abs_nonneg _) hα k
    have hkβ : |t ^ 2 * β| ^ k ≤ r ^ (2 * k) := by
      rw [pow_mul r 2 k]; exact pow_le_pow_left₀ (abs_nonneg _) hβ k
    calc
      |(t * (t ^ 2 * α) ^ k) * E₁M i j + (t * (t ^ 2 * β) ^ k) * (M - E₁M) i j| ≤
          |(t * (t ^ 2 * α) ^ k) * E₁M i j| + |(t * (t ^ 2 * β) ^ k) * (M - E₁M) i j| :=
        abs_add_le _ _
      _ = |t| * |t ^ 2 * α| ^ k * |E₁M i j| + |t| * |t ^ 2 * β| ^ k * |(M - E₁M) i j| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
      _ ≤ |t| * r ^ (2 * k) * |E₁M i j| + |t| * r ^ (2 * k) * |(M - E₁M) i j| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkα (abs_nonneg t))
              (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkβ (abs_nonneg t))
              (abs_nonneg _))
      _ = ((|t| / r) * (|E₁M i j| + |(M - E₁M) i j|)) * (r * r ^ (2 * k)) := by
          have hr_ne : r ≠ 0 := hr.ne'
          field_simp <;> ring
      _ ≤ C * (r * r ^ (2 * k)) :=
          mul_le_mul_of_nonneg_right (hodd i j) (by positivity)
      _ = C * r ^ (2 * k + 1) := by rw [← pow_succ' r (2 * k)]

private lemma LayerProjectorData.continuousOn_matrixExp
    {M E₁ E₁M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} {α β h r : ℝ}
    (hP : LayerProjectorData M E₁ E₁M α β)
    (hh : 0 < h) (hr : 0 < r)
    (hα : ((31 / 2 : ℝ) * h) ^ 2 * |α| ≤ r ^ 2)
    (hβ : ((31 / 2 : ℝ) * h) ^ 2 * |β| ≤ r ^ 2)
    (heven : ∀ i j, |E₁ i j| + |(1 - E₁) i j| ≤ 15)
    (hodd : ∀ i j, (((31 / 2 : ℝ) * h) / r) * (|E₁M i j| + |(M - E₁M) i j|) ≤ 15)
    (i j : Fin 2 ⊕ Fin 2) :
    ContinuousOn (fun s : ℝ => matrixExp ((s * h) • M) i j) (Icc (61 / 4) (31 / 2)) := by
  simp only [matrixExp, Matrix.of_apply]
  refine continuousOn_tsum (u := fun n : ℕ => (15 : ℝ) * (r ^ n / (n.factorial : ℝ)))
    (fun n => ?_) ((Real.summable_pow_div_factorial r).mul_left 15) (fun n s hs => ?_)
  · have hfn : (fun s : ℝ => (n.factorial : ℝ)⁻¹ * (((s * h) • M) ^ n) i j) =
        fun s : ℝ => (n.factorial : ℝ)⁻¹ * ((s * h) ^ n * (M ^ n) i j) := by
      funext s
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    exact (continuous_const.mul (((continuous_id.mul continuous_const).pow n).mul
      continuous_const)).continuousOn
  · rw [Real.norm_eq_abs]
    have hs0 : 0 ≤ s * h := mul_nonneg (by linarith [hs.1]) hh.le
    have hst : s * h ≤ (31 / 2) * h := mul_le_mul_of_nonneg_right hs.2 hh.le
    have hsq : (s * h) ^ 2 ≤ ((31 / 2) * h) ^ 2 := pow_le_pow_left₀ hs0 hst 2
    refine hP.term_abs_le hr (by norm_num) ?_ ?_ heven (fun p q => ?_) n i j
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hsq (abs_nonneg α)).trans hα
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hsq (abs_nonneg β)).trans hβ
    · rw [abs_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hst hr.le)
        (by positivity)).trans (hodd p q)

private noncomputable def cPart (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ((2 * k).factorial : ℝ)⁻¹ * x ^ k

private noncomputable def sPart (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ((2 * k + 1).factorial : ℝ)⁻¹ * x ^ k

private lemma LayerProjectorData.matrixExp_approx
    {M E₁ E₁M F_app : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    {α β t r ca_r sa_r cb_r sb_r : ℝ} {K : ℕ}
    (hP : LayerProjectorData M E₁ E₁M α β)
    (hr : 0 < r) (hrK : 2 * r ≤ (2 * K : ℕ) + 1)
    (hα : |t ^ 2 * α| ≤ r ^ 2) (hβ : |t ^ 2 * β| ≤ r ^ 2)
    (heven : ∀ i j, |E₁ i j| + |(1 - E₁) i j| ≤ 15)
    (hodd : ∀ i j, (|t| / r) * (|E₁M i j| + |(M - E₁M) i j|) ≤ 15)
    (hsum_b : ∀ i j, |E₁ i j| + |E₁M i j| + |(1 - E₁) i j| + |(M - E₁M) i j| ≤ 9)
    (htail : 2 * (15 : ℝ) * (r ^ (2 * K) / ((2 * K).factorial : ℝ)) ≤ 1 / 10 ^ 10)
    (hca : |cPart K (t ^ 2 * α) - ca_r| ≤ 1 / 10 ^ 11)
    (hsa : |t * sPart K (t ^ 2 * α) - sa_r| ≤ 1 / 10 ^ 11)
    (hcb : |cPart K (t ^ 2 * β) - cb_r| ≤ 1 / 10 ^ 11)
    (hsb : |t * sPart K (t ^ 2 * β) - sb_r| ≤ 1 / 10 ^ 11)
    (hF : ∀ i j, |(ca_r * E₁ i j + sa_r * E₁M i j + cb_r * (1 - E₁) i j +
        sb_r * (M - E₁M) i j) - F_app i j| ≤ 1 / 10 ^ 10)
    (i j : Fin 2 ⊕ Fin 2) :
    |matrixExp (t • M) i j - F_app i j| ≤ 3 / 10 ^ 10 := by
  have hpart : ∑ n ∈ Finset.range (2 * K), ((n.factorial : ℝ)⁻¹ * ((t • M) ^ n) i j) =
      cPart K (t ^ 2 * α) * E₁ i j + (t * sPart K (t ^ 2 * α)) * E₁M i j +
      cPart K (t ^ 2 * β) * (1 - E₁) i j + (t * sPart K (t ^ 2 * β)) * (M - E₁M) i j := by
    rw [sum_range_two_mul]
    simp only [cPart, sPart, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP.smul_pow_even t k, hP.smul_pow_odd t k]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htsum : |matrixExp (t • M) i j -
      (cPart K (t ^ 2 * α) * E₁ i j + (t * sPart K (t ^ 2 * α)) * E₁M i j +
        cPart K (t ^ 2 * β) * (1 - E₁) i j + (t * sPart K (t ^ 2 * β)) * (M - E₁M) i j)| ≤
      1 / 10 ^ 10 := by
    simp only [matrixExp, Matrix.of_apply]
    have hb := tsum_sub_sum_range_le (E := ℝ) (2 * K) (C := 15) (r := r)
      (by norm_num) hr.le hrK fun n => by
        rw [Real.norm_eq_abs]
        exact hP.term_abs_le hr (by norm_num) hα hβ heven hodd n i j
    rw [Real.norm_eq_abs, hpart] at hb
    exact hb.trans htail
  have hsc : |(cPart K (t ^ 2 * α) * E₁ i j + (t * sPart K (t ^ 2 * α)) * E₁M i j +
      cPart K (t ^ 2 * β) * (1 - E₁) i j + (t * sPart K (t ^ 2 * β)) * (M - E₁M) i j) -
      (ca_r * E₁ i j + sa_r * E₁M i j + cb_r * (1 - E₁) i j + sb_r * (M - E₁M) i j)| ≤
      1 / 10 ^ 10 := by
    have hrew : (cPart K (t ^ 2 * α) * E₁ i j + (t * sPart K (t ^ 2 * α)) * E₁M i j +
        cPart K (t ^ 2 * β) * (1 - E₁) i j + (t * sPart K (t ^ 2 * β)) * (M - E₁M) i j) -
        (ca_r * E₁ i j + sa_r * E₁M i j + cb_r * (1 - E₁) i j + sb_r * (M - E₁M) i j) =
        ((cPart K (t ^ 2 * α) - ca_r) * E₁ i j + ((t * sPart K (t ^ 2 * α)) - sa_r) * E₁M i j) +
        ((cPart K (t ^ 2 * β) - cb_r) * (1 - E₁) i j +
          ((t * sPart K (t ^ 2 * β)) - sb_r) * (M - E₁M) i j) := by ring
    rw [hrew]
    calc
      |((cPart K (t ^ 2 * α) - ca_r) * E₁ i j + ((t * sPart K (t ^ 2 * α)) - sa_r) * E₁M i j) +
          ((cPart K (t ^ 2 * β) - cb_r) * (1 - E₁) i j +
            ((t * sPart K (t ^ 2 * β)) - sb_r) * (M - E₁M) i j)| ≤
        (|cPart K (t ^ 2 * α) - ca_r| * |E₁ i j| +
            |(t * sPart K (t ^ 2 * α)) - sa_r| * |E₁M i j|) +
          (|cPart K (t ^ 2 * β) - cb_r| * |(1 - E₁) i j| +
            |(t * sPart K (t ^ 2 * β)) - sb_r| * |(M - E₁M) i j|) := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        · rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ((1 / 10 ^ 11 : ℝ) * |E₁ i j| + (1 / 10 ^ 11) * |E₁M i j|) +
          ((1 / 10 ^ 11) * |(1 - E₁) i j| + (1 / 10 ^ 11) * |(M - E₁M) i j|) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right hca (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hsa (abs_nonneg _)))
            (add_le_add (mul_le_mul_of_nonneg_right hcb (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hsb (abs_nonneg _)))
      _ = (1 / 10 ^ 11 : ℝ) *
          (|E₁ i j| + |E₁M i j| + |(1 - E₁) i j| + |(M - E₁M) i j|) := by ring
      _ ≤ (1 / 10 ^ 11 : ℝ) * 9 :=
          mul_le_mul_of_nonneg_left (hsum_b i j) (by norm_num)
      _ ≤ 1 / 10 ^ 10 := by norm_num
  have hFij := hF i j
  rw [abs_le] at htsum hsc hFij ⊢
  constructor <;> linarith

private lemma mul_entry_err_term {x x₀ y y₀ eX eY mX mY : ℝ}
    (hx : |x - x₀| ≤ eX) (hy : |y - y₀| ≤ eY)
    (hmX : |x₀| ≤ mX) (hmY : |y₀| ≤ mY)
    (heX : 0 ≤ eX) (heY : 0 ≤ eY) :
    |x * y - x₀ * y₀| ≤ mX * eY + eX * mY + eX * eY := by
  have hrew : x * y - x₀ * y₀ =
      (x₀ * (y - y₀) + (x - x₀) * y₀) + (x - x₀) * (y - y₀) := by ring
  rw [hrew]
  have hmX0 : 0 ≤ mX := (abs_nonneg x₀).trans hmX
  have hmY0 : 0 ≤ mY := (abs_nonneg y₀).trans hmY
  calc
    |(x₀ * (y - y₀) + (x - x₀) * y₀) + (x - x₀) * (y - y₀)| ≤
        (|x₀| * |y - y₀| + |x - x₀| * |y₀|) + |x - x₀| * |y - y₀| := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ (by rw [abs_mul]))
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (mX * eY + eX * mY) + eX * eY :=
        add_le_add
          (add_le_add (mul_le_mul hmX hy (abs_nonneg _) hmX0)
            (mul_le_mul hx hmY (abs_nonneg _) heX))
          (mul_le_mul hx hy (abs_nonneg _) heX)
    _ = mX * eY + eX * mY + eX * eY := by ring

private lemma mat4_mul_approx
    {X X₀ Y Y₀ Z₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    {eX eY mX mY eZ err : ℝ}
    (heX : 0 ≤ eX) (heY : 0 ≤ eY)
    (hX : ∀ i j, |X i j - X₀ i j| ≤ eX)
    (hY : ∀ i j, |Y i j - Y₀ i j| ≤ eY)
    (hmX : ∀ i j, |X₀ i j| ≤ mX)
    (hmY : ∀ i j, |Y₀ i j| ≤ mY)
    (hZ : ∀ i j, |(X₀ * Y₀) i j - Z₀ i j| ≤ eZ)
    (herr : 4 * (mX * eY + eX * mY + eX * eY) + eZ ≤ err) :
    ∀ i j, |(X * Y) i j - Z₀ i j| ≤ err := by
  intro i j
  have hprod : |(X * Y) i j - (X₀ * Y₀) i j| ≤ 4 * (mX * eY + eX * mY + eX * eY) := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    calc
      |∑ k : Fin 2 ⊕ Fin 2, (X i k * Y k j - X₀ i k * Y₀ k j)| ≤
          ∑ k : Fin 2 ⊕ Fin 2, |X i k * Y k j - X₀ i k * Y₀ k j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 2 ⊕ Fin 2, (mX * eY + eX * mY + eX * eY) :=
        Finset.sum_le_sum fun k _ =>
          mul_entry_err_term (hX i k) (hY k j) (hmX i k) (hmY k j) heX heY
      _ = 4 * (mX * eY + eX * mY + eX * eY) := by
        simp [Finset.sum_const, Fintype.card_sum] <;> ring
  have hzij := hZ i j
  rw [abs_le] at hprod hzij ⊢
  constructor <;> linarith

private lemma mat2_DN_approx
    {Z Z₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {Φ Φ₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    {eZ eΦ mZ mΦ err : ℝ}
    (heZ : 0 ≤ eZ) (heΦ : 0 ≤ eΦ)
    (hZ : ∀ i j, |Z i j - Z₀ i j| ≤ eZ)
    (hΦ : ∀ i j, |Φ i j - Φ₀ i j| ≤ eΦ)
    (hmZ : ∀ i j, |Z₀ i j| ≤ mZ)
    (hmΦ : ∀ i j, |Φ₀ i j| ≤ mΦ)
    (herr : 2 * (mZ * eΦ + eZ * mΦ + eZ * eΦ) + eΦ ≤ err) :
    (∀ i j, |(Z * Φ.toBlocks₁₁ - Φ.toBlocks₂₁) i j -
        (Z₀ * Φ₀.toBlocks₁₁ - Φ₀.toBlocks₂₁) i j| ≤ err) ∧
    (∀ i j, |(Φ.toBlocks₂₂ - Z * Φ.toBlocks₁₂) i j -
        (Φ₀.toBlocks₂₂ - Z₀ * Φ₀.toBlocks₁₂) i j| ≤ err) := by
  constructor
  · intro i j
    have hmul : |(Z * Φ.toBlocks₁₁) i j - (Z₀ * Φ₀.toBlocks₁₁) i j| ≤
        2 * (mZ * eΦ + eZ * mΦ + eZ * eΦ) := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, Matrix.toBlocks₁₁, Matrix.of_apply]
      calc
        |∑ k : Fin 2, (Z i k * Φ (Sum.inl k) (Sum.inl j) -
            Z₀ i k * Φ₀ (Sum.inl k) (Sum.inl j))| ≤
          ∑ k : Fin 2, |Z i k * Φ (Sum.inl k) (Sum.inl j) -
            Z₀ i k * Φ₀ (Sum.inl k) (Sum.inl j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 2, (mZ * eΦ + eZ * mΦ + eZ * eΦ) :=
          Finset.sum_le_sum fun k _ =>
            mul_entry_err_term (hZ i k) (hΦ (Sum.inl k) (Sum.inl j))
              (hmZ i k) (hmΦ (Sum.inl k) (Sum.inl j)) heZ heΦ
        _ = 2 * (mZ * eΦ + eZ * mΦ + eZ * eΦ) := by simp [Finset.sum_const] <;> ring
    have hsub : |Φ.toBlocks₂₁ i j - Φ₀.toBlocks₂₁ i j| ≤ eΦ := hΦ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply]
    rw [abs_le] at hmul hsub ⊢
    constructor <;> linarith
  · intro i j
    have hmul : |(Z * Φ.toBlocks₁₂) i j - (Z₀ * Φ₀.toBlocks₁₂) i j| ≤
        2 * (mZ * eΦ + eZ * mΦ + eZ * eΦ) := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, Matrix.toBlocks₁₂, Matrix.of_apply]
      calc
        |∑ k : Fin 2, (Z i k * Φ (Sum.inl k) (Sum.inr j) -
            Z₀ i k * Φ₀ (Sum.inl k) (Sum.inr j))| ≤
          ∑ k : Fin 2, |Z i k * Φ (Sum.inl k) (Sum.inr j) -
            Z₀ i k * Φ₀ (Sum.inl k) (Sum.inr j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 2, (mZ * eΦ + eZ * mΦ + eZ * eΦ) :=
          Finset.sum_le_sum fun k _ =>
            mul_entry_err_term (hZ i k) (hΦ (Sum.inl k) (Sum.inr j))
              (hmZ i k) (hmΦ (Sum.inl k) (Sum.inr j)) heZ heΦ
        _ = 2 * (mZ * eΦ + eZ * mΦ + eZ * eΦ) := by simp [Finset.sum_const] <;> ring
    have hsub : |Φ.toBlocks₂₂ i j - Φ₀.toBlocks₂₂ i j| ≤ eΦ := hΦ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply]
    rw [abs_le] at hmul hsub ⊢
    constructor <;> linarith

private lemma det2_approx {D D₀ : Matrix (Fin 2) (Fin 2) ℝ} {eD mD : ℝ}
    (heD : 0 ≤ eD) (hD : ∀ i j, |D i j - D₀ i j| ≤ eD) (hmD : ∀ i j, |D₀ i j| ≤ mD) :
    |D.det - D₀.det| ≤ 2 * (2 * mD * eD + eD ^ 2) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  have h1 := mul_entry_err_term (hD 0 0) (hD 1 1) (hmD 0 0) (hmD 1 1) heD heD
  have h2 := mul_entry_err_term (hD 0 1) (hD 1 0) (hmD 0 1) (hmD 1 0) heD heD
  have hrew : mD * eD + eD * mD + eD * eD = 2 * mD * eD + eD ^ 2 := by ring
  rw [hrew] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma numY11_approx {D D₀ N N₀ : Matrix (Fin 2) (Fin 2) ℝ} {eD mD mN : ℝ}
    (heD : 0 ≤ eD)
    (hD : ∀ i j, |D i j - D₀ i j| ≤ eD) (hN : ∀ i j, |N i j - N₀ i j| ≤ eD)
    (hmD : ∀ i j, |D₀ i j| ≤ mD) (hmN : ∀ i j, |N₀ i j| ≤ mN) :
    |((-D 1 0) * N 0 1 + D 0 0 * N 1 1) - ((-D₀ 1 0) * N₀ 0 1 + D₀ 0 0 * N₀ 1 1)| ≤
      2 * (mD * eD + eD * mN + eD ^ 2) := by
  have h1 := mul_entry_err_term (hD 1 0) (hN 0 1) (hmD 1 0) (hmN 0 1) heD heD
  have h2 := mul_entry_err_term (hD 0 0) (hN 1 1) (hmD 0 0) (hmN 1 1) heD heD
  rw [neg_mul, neg_mul, sq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private noncomputable def psvM1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  isotropicPSVStrohMatrix (19 / 10) (11 / 5) (9 / 10) (3 / 20)

private noncomputable def psvM2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  isotropicPSVStrohMatrix 3 7 4 (3 / 20)

private noncomputable def psvM3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  isotropicPSVStrohMatrix (23 / 10) (19 / 5) (9 / 5) (3 / 20)

private noncomputable def psvE1_1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(729 / 20000), 0; 0, (19271 / 20000)]
    !![0, (3 / 38); (3 / 38), 0]
    !![0, (88974207 / 200000000); (88974207 / 200000000), 0]
    !![(729 / 20000), 0; 0, (19271 / 20000)]

private noncomputable def psvE1M_1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![0, (-57813 / 400000); (-2165373 / 48400000), 0]
    !![(-9 / 760), 0; 0, (-469 / 4840)]
    !![(-9997527141 / 484000000000), 0; 0, (-7056057379 / 4000000000)]
    !![0, (-2165373 / 48400000); (-57813 / 400000), 0]

private noncomputable def psvE1_2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(18 / 25), 0; 0, (7 / 25)]
    !![0, (1 / 20); (1 / 20), 0]
    !![0, (504 / 125); (504 / 125), 0]
    !![(18 / 25), 0; 0, (7 / 25)]

private noncomputable def psvE1M_2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![0, (-21 / 500); (123 / 12250), 0]
    !![(-3 / 400), 0; 0, (41 / 58800)]
    !![(4428 / 30625), 0; 0, (-147 / 625)]
    !![0, (123 / 12250); (-21 / 500), 0]

private noncomputable def psvE1_3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(729 / 5000), 0; 0, (4271 / 5000)]
    !![0, (3 / 46); (3 / 46), 0]
    !![0, (23870619 / 12500000); (23870619 / 12500000), 0]
    !![(729 / 5000), 0; 0, (4271 / 5000)]

private noncomputable def psvE1M_3 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![0, (-12813 / 100000); (-1640493 / 36100000), 0]
    !![(-9 / 920), 0; 0, (-6751 / 332120)]
    !![(-9168715377 / 90250000000), 0; 0, (-419553143 / 250000000)]
    !![0, (-1640493 / 36100000); (-12813 / 100000), 0]

private lemma psvLayer1_proj :
    LayerProjectorData psvM1 psvE1_1 psvE1M_1 (8911 / 48400) (39271 / 32400) where
  hM_E1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM1, psvE1_1, psvE1M_1, isotropicPSVStrohMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  hM_E1M := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM1, psvE1_1, psvE1M_1, isotropicPSVStrohMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  hM2 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM1, psvE1_1, isotropicPSVStrohMatrix, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma psvLayer2_proj :
    LayerProjectorData psvM2 psvE1_2 psvE1M_2 (-41 / 19600) (1 / 25) where
  hM_E1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM2, psvE1_2, psvE1M_2, isotropicPSVStrohMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  hM_E1M := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM2, psvE1_2, psvE1M_2, isotropicPSVStrohMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  hM2 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM2, psvE1_2, isotropicPSVStrohMatrix, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private lemma psvLayer3_proj :
    LayerProjectorData psvM3 psvE1_3 psvE1M_3 (6751 / 144400) (9271 / 32400) where
  hM_E1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM3, psvE1_3, psvE1M_3, isotropicPSVStrohMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  hM_E1M := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM3, psvE1_3, psvE1M_3, isotropicPSVStrohMatrix, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  hM2 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM3, psvE1_3, isotropicPSVStrohMatrix, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

private noncomputable def psvZdnApp : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(202574393 / 40000000), (-66637773 / 400000000);
     (66637773 / 400000000), (169516777207 / 10000000000)]

private lemma psvZdn_approx :
    let Zdn := isotropicPSVBsmtZdn (14 / 5) 6 (7 / 2) (3 / 20)
    (∀ i j, |Zdn i j - psvZdnApp i j| ≤ 2 / 10 ^ 9) ∧
    (∀ i j, |psvZdnApp i j| ≤ 20) := by
  refine ⟨?_, ?_⟩
  · set qP : ℝ := Real.sqrt ((6 : ℝ)⁻¹ ^ 2 - (3 / 20 : ℝ) ^ 2)
    set qS : ℝ := Real.sqrt ((7 / 2 : ℝ)⁻¹ ^ 2 - (3 / 20 : ℝ) ^ 2)
    set qP_lo : ℝ := 217944947177 / 3000000000000
    set qP_hi : ℝ := 217944947178 / 3000000000000
    set qS_lo : ℝ := 3404408906109 / 14000000000000
    set qS_hi : ℝ := 3404408906110 / 14000000000000
    have hqP_lo : qP_lo ≤ qP := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ qP_lo)]
      exact Real.sqrt_le_sqrt (by norm_num [qP_lo])
    have hqP_hi : qP ≤ qP_hi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ qP_hi)]
      exact Real.sqrt_le_sqrt (by norm_num [qP_hi])
    have hqS_lo : qS_lo ≤ qS := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ qS_lo)]
      exact Real.sqrt_le_sqrt (by norm_num [qS_lo])
    have hqS_hi : qS ≤ qS_hi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ qS_hi)]
      exact Real.sqrt_le_sqrt (by norm_num [qS_hi])
    set denom : ℝ := qP * qS + (3 / 20 : ℝ) ^ 2
    set den_lo : ℝ := qP_lo * qS_lo + (3 / 20 : ℝ) ^ 2
    set den_hi : ℝ := qP_hi * qS_hi + (3 / 20 : ℝ) ^ 2
    have hqP0 : 0 ≤ qP_lo := by norm_num [qP_lo]
    have hqS0 : 0 ≤ qS_lo := by norm_num [qS_lo]
    have hden_lo : den_lo ≤ denom :=
      add_le_add (mul_le_mul hqP_lo hqS_lo hqS0 (hqP0.trans hqP_lo)) le_rfl
    have hden_hi : denom ≤ den_hi :=
      add_le_add (mul_le_mul hqP_hi hqS_hi (hqS0.trans hqS_lo) (by norm_num [qP_hi])) le_rfl
    have hden_lo_pos : 0 < den_lo := by norm_num [den_lo, qP_lo, qS_lo]
    have hden_pos : 0 < denom := hden_lo_pos.trans_le hden_lo
    have h00_lo : (202574393 / 40000000 : ℝ) - 2 / 10 ^ 9 ≤ (14 / 5 : ℝ) * qP / denom := by
      rw [le_div_iff₀ hden_pos]
      have h1 : ((202574393 / 40000000 : ℝ) - 2 / 10 ^ 9) * denom ≤
          ((202574393 / 40000000 : ℝ) - 2 / 10 ^ 9) * den_hi :=
        mul_le_mul_of_nonneg_left hden_hi (by norm_num)
      have h2 : ((202574393 / 40000000 : ℝ) - 2 / 10 ^ 9) * den_hi ≤ (14 / 5 : ℝ) * qP_lo := by
        norm_num [den_hi, qP_hi, qS_hi, qP_lo]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hqP_lo (by norm_num)))
    have h00_hi : (14 / 5 : ℝ) * qP / denom ≤ (202574393 / 40000000 : ℝ) + 2 / 10 ^ 9 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : ((202574393 / 40000000 : ℝ) + 2 / 10 ^ 9) * den_lo ≤
          ((202574393 / 40000000 : ℝ) + 2 / 10 ^ 9) * denom :=
        mul_le_mul_of_nonneg_left hden_lo (by norm_num)
      have h2 : (14 / 5 : ℝ) * qP_hi ≤ ((202574393 / 40000000 : ℝ) + 2 / 10 ^ 9) * den_lo := by
        norm_num [den_lo, qP_lo, qS_lo, qP_hi]
      exact (mul_le_mul_of_nonneg_left hqP_hi (by norm_num)).trans (h2.trans h1)
    have h11_lo : (169516777207 / 10000000000 : ℝ) - 2 / 10 ^ 9 ≤ (14 / 5 : ℝ) * qS / denom := by
      rw [le_div_iff₀ hden_pos]
      have h1 : ((169516777207 / 10000000000 : ℝ) - 2 / 10 ^ 9) * denom ≤
          ((169516777207 / 10000000000 : ℝ) - 2 / 10 ^ 9) * den_hi :=
        mul_le_mul_of_nonneg_left hden_hi (by norm_num)
      have h2 : ((169516777207 / 10000000000 : ℝ) - 2 / 10 ^ 9) * den_hi ≤
          (14 / 5 : ℝ) * qS_lo := by
        norm_num [den_hi, qP_hi, qS_hi, qS_lo]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hqS_lo (by norm_num)))
    have h11_hi : (14 / 5 : ℝ) * qS / denom ≤ (169516777207 / 10000000000 : ℝ) + 2 / 10 ^ 9 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : ((169516777207 / 10000000000 : ℝ) + 2 / 10 ^ 9) * den_lo ≤
          ((169516777207 / 10000000000 : ℝ) + 2 / 10 ^ 9) * denom :=
        mul_le_mul_of_nonneg_left hden_lo (by norm_num)
      have h2 : (14 / 5 : ℝ) * qS_hi ≤
          ((169516777207 / 10000000000 : ℝ) + 2 / 10 ^ 9) * den_lo := by
        norm_num [den_lo, qP_lo, qS_lo, qS_hi]
      exact (mul_le_mul_of_nonneg_left hqS_hi (by norm_num)).trans (h2.trans h1)
    have hinv_lo : (14 / 5 : ℝ) / den_hi ≤ (14 / 5 : ℝ) / denom :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos hden_hi
    have hinv_hi : (14 / 5 : ℝ) / denom ≤ (14 / 5 : ℝ) / den_lo :=
      div_le_div_of_nonneg_left (by norm_num) hden_lo_pos hden_lo
    have h10_lo : (66637773 / 400000000 : ℝ) - 2 / 10 ^ 9 ≤
        (3 / 20 : ℝ) * ((14 / 5 : ℝ) / den_hi - 2 * ((14 / 5 : ℝ) * (7 / 2 : ℝ) ^ 2)) := by
      norm_num [den_hi, qP_hi, qS_hi]
    have h10_hi : (3 / 20 : ℝ) * ((14 / 5 : ℝ) / den_lo - 2 * ((14 / 5 : ℝ) * (7 / 2 : ℝ) ^ 2)) ≤
        (66637773 / 400000000 : ℝ) + 2 / 10 ^ 9 := by
      norm_num [den_lo, qP_lo, qS_lo]
    intro i j
    fin_cases i <;> fin_cases j
    · change |(14 / 5 : ℝ) * qP / denom - (202574393 / 40000000)| ≤ 2 / 10 ^ 9
      rw [abs_le]; constructor <;> linarith
    · change |-((3 / 20 : ℝ) * ((14 / 5 : ℝ) / denom - 2 * ((14 / 5 : ℝ) * (7 / 2 : ℝ) ^ 2))) -
          (-66637773 / 400000000)| ≤ 2 / 10 ^ 9
      rw [abs_le]; constructor <;> linarith
    · change |(3 / 20 : ℝ) * ((14 / 5 : ℝ) / denom - 2 * ((14 / 5 : ℝ) * (7 / 2 : ℝ) ^ 2)) -
          (66637773 / 400000000)| ≤ 2 / 10 ^ 9
      rw [abs_le]; constructor <;> linarith
    · change |(14 / 5 : ℝ) * qS / denom - (169516777207 / 10000000000)| ≤ 2 / 10 ^ 9
      rw [abs_le]; constructor <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [psvZdnApp] <;> norm_num

private noncomputable def F1_s1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(40183207449 / 1250000000), (80626046399 / 10000000000); (10267949013 / 2500000000), (18898228239 / 5000000000)]
    !![(-48331875327 / 2500000000), (-24155902371 / 10000000000); (-24155902371 / 10000000000), (-2288320367 / 2500000000)]
    !![(-66737012207 / 1250000000), (-68059654831 / 5000000000); (-68059654831 / 5000000000), (-142593707807 / 10000000000)]
    !![(40183207449 / 1250000000), (10267949013 / 2500000000); (80626046399 / 10000000000), (18898228239 / 5000000000)]

private noncomputable def F2_s1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(312731740419 / 5000000000), (1065532549999 / 5000000000); (235154905887 / 5000000000), (802792918837 / 5000000000)]
    !![(-9389565641 / 625000000), (-2227550811 / 200000000); (-2227550811 / 200000000), (-83447806617 / 10000000000)]
    !![(-647626195493 / 2500000000), (-2245371217479 / 2500000000); (-2245371217479 / 2500000000), (-30868166052631 / 10000000000)]
    !![(312731740419 / 5000000000), (235154905887 / 5000000000); (1065532549999 / 5000000000), (802792918837 / 5000000000)]

private noncomputable def F3_s1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(57339666807 / 5000000000), (57539792307 / 10000000000); (6899586483 / 2500000000), (7237834461 / 2000000000)]
    !![(-15562556729 / 5000000000), (-3613017761 / 5000000000); (-3613017761 / 5000000000), (-4017733211 / 10000000000)]
    !![(-208710667601 / 5000000000), (-211587660741 / 10000000000); (-211587660741 / 10000000000), (-35797332449 / 1250000000)]
    !![(57339666807 / 5000000000), (6899586483 / 2500000000); (57539792307 / 10000000000), (7237834461 / 2000000000)]

private noncomputable def F32_s1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(61079887 / 25000), (2098446003 / 250000); (890861699 / 1000000), (305839279 / 100000)]
    !![(-292520203 / 500000), (-438147381 / 1000000); (-212585171 / 1000000), (-159430339 / 1000000)]
    !![(-9055450427 / 1000000), (-31111752157 / 1000000); (-7411166589 / 1000000), (-5089197507 / 200000)]
    !![(2168182007 / 1000000), (1623942171 / 1000000); (1767941313 / 1000000), (1326301357 / 1000000)]

private noncomputable def Phi_s1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(75107117 / 500), (16408821 / 250); (547195069 / 10000), (239093777 / 10000)]
    !![(-224623199 / 2500), (-88218669 / 5000); (-163649687 / 5000), (-12854211 / 2000)]
    !![(-1391866421 / 2500), (-1216357263 / 5000); (-4551980159 / 10000), (-1989074401 / 10000)]
    !![(832532037 / 2500), (65394759 / 1000); (680679991 / 2500), (534679719 / 10000)]

private noncomputable def F1_s2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(43038676357 / 1250000000), (17344151263 / 2000000000); (44106734307 / 10000000000), (2456696011 / 625000000)]
    !![(-103537942737 / 5000000000), (-3246565493 / 1250000000); (-3246565493 / 1250000000), (-2392878379 / 2500000000)]
    !![(-142973234583 / 2500000000), (-73178016187 / 5000000000); (-73178016187 / 5000000000), (-148494503983 / 10000000000)]
    !![(43038676357 / 1250000000), (44106734307 / 10000000000); (17344151263 / 2000000000), (2456696011 / 625000000)]

private noncomputable def F2_s2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(345474266573 / 5000000000), (2356109858267 / 10000000000); (519554086481 / 10000000000), (88716523919 / 500000000)]
    !![(-165869682051 / 10000000000), (-61555792343 / 5000000000); (-61555792343 / 5000000000), (-92239389393 / 10000000000)]
    !![(-716527099899 / 2500000000), (-2481929547263 / 2500000000); (-2481929547263 / 2500000000), (-34109497913317 / 10000000000)]
    !![(345474266573 / 5000000000), (519554086481 / 10000000000); (2356109858267 / 10000000000), (88716523919 / 500000000)]

private noncomputable def F3_s2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(30214559503 / 2500000000), (30509172809 / 5000000000); (7307083059 / 2500000000), (18779517577 / 5000000000)]
    !![(-16408394947 / 5000000000), (-7668770057 / 10000000000); (-7668770057 / 10000000000), (-1047576759 / 2500000000)]
    !![(-220089824213 / 5000000000), (-224551500217 / 10000000000); (-224551500217 / 10000000000), (-298128622529 / 10000000000)]
    !![(30214559503 / 2500000000), (7307083059 / 2500000000); (30509172809 / 5000000000), (18779517577 / 5000000000)]

private noncomputable def F32_s2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(1426995091 / 500000), (4901978673 / 500000); (1032889371 / 1000000), (886424899 / 250000)]
    !![(-683019603 / 1000000), (-511643739 / 1000000); (-246435957 / 1000000), (-184820991 / 1000000)]
    !![(-10573715887 / 1000000), (-36323504451 / 1000000); (-1072260229 / 125000), (-7362348689 / 250000)]
    !![(1265146667 / 500000), (379113639 / 200000); (81841249 / 40000), (95930353 / 62500)]

private noncomputable def Phi_s2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(376114491 / 2000), (202201499 / 2500); (680007411 / 10000), (58491307 / 2000)]
    !![(-112516627 / 1000), (-218201053 / 10000); (-101713821 / 2500), (-3155949 / 400)]
    !![(-6967225777 / 10000), (-2996538727 / 10000); (-1129436303 / 2000), (-2428840209 / 10000)]
    !![(260535224 / 625), (101051167 / 1250); (3378763251 / 10000), (655245431 / 10000)]

private lemma psv_basis_bounds :
    (∀ i j, |psvE1_1 i j| + |(1 - psvE1_1) i j| ≤ 15) ∧
    (∀ i j, (((31 / 2 : ℝ) * (1 / 4)) / 5) * (|psvE1M_1 i j| + |(psvM1 - psvE1M_1) i j|) ≤ 15) ∧
    (∀ i j, |psvE1_1 i j| + |psvE1M_1 i j| + |(1 - psvE1_1) i j| + |(psvM1 - psvE1M_1) i j| ≤ 9) ∧
    (∀ i j, |psvE1_2 i j| + |(1 - psvE1_2) i j| ≤ 15) ∧
    (∀ i j, (((31 / 2 : ℝ) * 2) / 7) * (|psvE1M_2 i j| + |(psvM2 - psvE1M_2) i j|) ≤ 15) ∧
    (∀ i j, |psvE1_2 i j| + |psvE1M_2 i j| + |(1 - psvE1_2) i j| + |(psvM2 - psvE1M_2) i j| ≤ 9) ∧
    (∀ i j, |psvE1_3 i j| + |(1 - psvE1_3) i j| ≤ 15) ∧
    (∀ i j, (((31 / 2 : ℝ) * (2 / 5)) / 4) * (|psvE1M_3 i j| + |(psvM3 - psvE1M_3) i j|) ≤ 15) ∧
    (∀ i j, |psvE1_3 i j| + |psvE1M_3 i j| + |(1 - psvE1_3) i j| + |(psvM3 - psvE1M_3) i j| ≤ 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [psvM1, psvE1_1, psvE1M_1, psvM2, psvE1_2, psvE1M_2, psvM3, psvE1_3, psvE1M_3,
        isotropicPSVStrohMatrix, Matrix.one_apply] <;> norm_num

private lemma psvPropagator_continuousOn (i j : Fin 2 ⊕ Fin 2) :
    ContinuousOn (fun s : ℝ => psvCounterexamplePropagator s i j) (Icc (61 / 4) (31 / 2)) := by
  have hb := psv_basis_bounds
  have hc1 : ∀ p q, ContinuousOn (fun s : ℝ => matrixExp ((s * (1 / 4)) • psvM1) p q)
      (Icc (61 / 4) (31 / 2)) :=
    psvLayer1_proj.continuousOn_matrixExp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb.1 hb.2.1
  have hc2 : ∀ p q, ContinuousOn (fun s : ℝ => matrixExp ((s * 2) • psvM2) p q)
      (Icc (61 / 4) (31 / 2)) :=
    psvLayer2_proj.continuousOn_matrixExp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb.2.2.2.1 hb.2.2.2.2.1
  have hc3 : ∀ p q, ContinuousOn (fun s : ℝ => matrixExp ((s * (2 / 5)) • psvM3) p q)
      (Icc (61 / 4) (31 / 2)) :=
    psvLayer3_proj.continuousOn_matrixExp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
  have hc32 : ∀ p q, ContinuousOn
      (fun s : ℝ => (matrixExp ((s * (2 / 5)) • psvM3) * matrixExp ((s * 2) • psvM2)) p q)
      (Icc (61 / 4) (31 / 2)) := by
    intro p q
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    exact (((hc3 p (Sum.inl 0)).mul (hc2 (Sum.inl 0) q)).add
      ((hc3 p (Sum.inl 1)).mul (hc2 (Sum.inl 1) q))).add
      (((hc3 p (Sum.inr 0)).mul (hc2 (Sum.inr 0) q)).add
        ((hc3 p (Sum.inr 1)).mul (hc2 (Sum.inr 1) q)))
  change ContinuousOn (fun s : ℝ =>
      ∑ k : Fin 2 ⊕ Fin 2,
        (matrixExp ((s * (2 / 5)) • psvM3) * matrixExp ((s * 2) • psvM2)) i k *
        matrixExp ((s * (1 / 4)) • psvM1) k j) (Icc (61 / 4) (31 / 2))
  exact continuousOn_finsetSum Finset.univ fun k _ => (hc32 i k).mul (hc1 k j)

private lemma psvPropagator_s1_approx :
    (∀ i j, |psvCounterexamplePropagator (61 / 4) i j - Phi_s1 i j| ≤ 2 / 1000) ∧
    (∀ i j, |Phi_s1 i j| ≤ 700000) := by
  have hb := psv_basis_bounds
  have hF1 : ∀ i j, |matrixExp (((61 / 4 : ℝ) * (1 / 4)) • psvM1) i j - F1_s1 i j| ≤
      3 / 10 ^ 10 := by
    intro i j
    refine psvLayer1_proj.matrixExp_approx (K := 16) (r := 5)
      (ca_r := 266436763531 / 100000000000) (sa_r := 575550730359 / 100000000000)
      (cb_r := 332618439717 / 10000000000) (sb_r := 3019857740391 / 100000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb.1
      (fun p q => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (hb.2.1 p q))
      hb.2.2.1 (by norm_num)
      (by unfold cPart; rw [sum_range_16]; norm_num)
      (by unfold sPart; rw [sum_range_16]; norm_num)
      (by unfold cPart; rw [sum_range_16]; norm_num)
      (by unfold sPart; rw [sum_range_16]; norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [psvM1, psvE1_1, psvE1M_1, F1_s1, isotropicPSVStrohMatrix, Matrix.one_apply] <;>
          norm_num) i j
  have hF2 : ∀ i j, |matrixExp (((61 / 4 : ℝ) * 2) • psvM2) i j - F2_s1 i j| ≤ 3 / 10 ^ 10 := by
    intro i j
    refine psvLayer2_proj.matrixExp_approx (K := 19) (r := 7)
      (ca_r := 17492537601 / 100000000000) (sa_r := 2152721579283 / 100000000000)
      (cb_r := 2786625080939 / 12500000000) (sb_r := 111463881803699 / 100000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb.2.2.2.1
      (fun p q => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (hb.2.2.2.2.1 p q))
      hb.2.2.2.2.2.1 (by norm_num)
      (by unfold cPart; rw [sum_range_19]; norm_num)
      (by unfold sPart; rw [sum_range_19]; norm_num)
      (by unfold cPart; rw [sum_range_19]; norm_num)
      (by unfold sPart; rw [sum_range_19]; norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [psvM2, psvE1_2, psvE1M_2, F2_s1, isotropicPSVStrohMatrix, Matrix.one_apply] <;>
          norm_num) i j
  have hF3 : ∀ i j, |matrixExp (((61 / 4 : ℝ) * (2 / 5)) • psvM3) i j - F3_s1 i j| ≤
      3 / 10 ^ 10 := by
    intro i j
    refine psvLayer3_proj.matrixExp_approx (K := 14) (r := 4)
      (ca_r := 100173236463 / 50000000000) (sa_r := 401450377953 / 50000000000)
      (cb_r := 327084646567 / 25000000000) (sb_r := 2438692686607 / 100000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb.2.2.2.2.2.2.1
      (fun p q => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (hb.2.2.2.2.2.2.2.1 p q))
      hb.2.2.2.2.2.2.2.2 (by norm_num)
      (by unfold cPart; rw [sum_range_14]; norm_num)
      (by unfold sPart; rw [sum_range_14]; norm_num)
      (by unfold cPart; rw [sum_range_14]; norm_num)
      (by unfold sPart; rw [sum_range_14]; norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [psvM3, psvE1_3, psvE1M_3, F3_s1, isotropicPSVStrohMatrix, Matrix.one_apply] <;>
          norm_num) i j
  have hF32 : ∀ i j,
      |(matrixExp (((61 / 4 : ℝ) * (2 / 5)) • psvM3) *
        matrixExp (((61 / 4 : ℝ) * 2) • psvM2)) i j - F32_s1 i j| ≤ 6 / 10 ^ 6 :=
    mat4_mul_approx (mX := 45) (mY := 3500) (eZ := 1 / 10 ^ 6)
      (by norm_num) (by norm_num) hF3 hF2
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F3_s1] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F2_s1] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F3_s1, F2_s1, F32_s1, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
          norm_num)
      (by norm_num)
  have hPhi : ∀ i j, |psvCounterexamplePropagator (61 / 4) i j - Phi_s1 i j| ≤ 2 / 1000 :=
    mat4_mul_approx (mX := 37000) (mY := 60) (eZ := 1 / 10 ^ 4)
      (by norm_num) (by norm_num) hF32 hF1
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F32_s1] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F1_s1] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F32_s1, F1_s1, Phi_s1, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two] <;> norm_num)
      (by norm_num)
  refine ⟨hPhi, ?_⟩
  intro p q; rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [Phi_s1] <;> norm_num

private lemma psvPropagator_s2_approx :
    (∀ i j, |psvCounterexamplePropagator (31 / 2) i j - Phi_s2 i j| ≤ 2 / 1000) ∧
    (∀ i j, |Phi_s2 i j| ≤ 700000) := by
  have hb := psv_basis_bounds
  have hF1 : ∀ i j, |matrixExp (((31 / 2 : ℝ) * (1 / 4)) • psvM1) i j - F1_s2 i j| ≤
      3 / 10 ^ 10 := by
    intro i j
    refine psvLayer1_proj.matrixExp_approx (K := 16) (r := 5)
      (ca_r := 273156218711 / 100000000000) (sa_r := 296206000267 / 50000000000)
      (cb_r := 356300925161 / 10000000000) (sb_r := 1617530069893 / 50000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb.1
      (fun p q => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (hb.2.1 p q))
      hb.2.2.1 (by norm_num)
      (by unfold cPart; rw [sum_range_16]; norm_num)
      (by unfold sPart; rw [sum_range_16]; norm_num)
      (by unfold cPart; rw [sum_range_16]; norm_num)
      (by unfold sPart; rw [sum_range_16]; norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [psvM1, psvE1_1, psvE1M_1, F1_s2, isotropicPSVStrohMatrix, Matrix.one_apply] <;>
          norm_num) i j
  have hF2 : ∀ i j, |matrixExp (((31 / 2 : ℝ) * 2) • psvM2) i j - F2_s2 i j| ≤ 3 / 10 ^ 10 := by
    intro i j
    refine psvLayer2_proj.matrixExp_approx (K := 19) (r := 7)
      (ca_r := 15236589061 / 100000000000) (sa_r := 43218084351 / 2000000000)
      (cb_r := 4927510705239 / 20000000000) (sb_r := 24637350583131 / 20000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb.2.2.2.1
      (fun p q => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (hb.2.2.2.2.1 p q))
      hb.2.2.2.2.2.1 (by norm_num)
      (by unfold cPart; rw [sum_range_19]; norm_num)
      (by unfold sPart; rw [sum_range_19]; norm_num)
      (by unfold cPart; rw [sum_range_19]; norm_num)
      (by unfold sPart; rw [sum_range_19]; norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [psvM2, psvE1_2, psvE1M_2, F2_s2, isotropicPSVStrohMatrix, Matrix.one_apply] <;>
          norm_num) i j
  have hF3 : ∀ i j, |matrixExp (((31 / 2 : ℝ) * (2 / 5)) • psvM3) i j - F3_s2 i j| ≤
      3 / 10 ^ 10 := by
    intro i j
    refine psvLayer3_proj.matrixExp_approx (K := 14) (r := 4)
      (ca_r := 204147328159 / 100000000000) (sa_r := 823124658041 / 100000000000)
      (cb_r := 345006350877 / 25000000000) (sb_r := 2573078843023 / 100000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb.2.2.2.2.2.2.1
      (fun p q => le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (hb.2.2.2.2.2.2.2.1 p q))
      hb.2.2.2.2.2.2.2.2 (by norm_num)
      (by unfold cPart; rw [sum_range_14]; norm_num)
      (by unfold sPart; rw [sum_range_14]; norm_num)
      (by unfold cPart; rw [sum_range_14]; norm_num)
      (by unfold sPart; rw [sum_range_14]; norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [psvM3, psvE1_3, psvE1M_3, F3_s2, isotropicPSVStrohMatrix, Matrix.one_apply] <;>
          norm_num) i j
  have hF32 : ∀ i j,
      |(matrixExp (((31 / 2 : ℝ) * (2 / 5)) • psvM3) *
        matrixExp (((31 / 2 : ℝ) * 2) • psvM2)) i j - F32_s2 i j| ≤ 6 / 10 ^ 6 :=
    mat4_mul_approx (mX := 45) (mY := 3500) (eZ := 1 / 10 ^ 6)
      (by norm_num) (by norm_num) hF3 hF2
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F3_s2] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F2_s2] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F3_s2, F2_s2, F32_s2, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
          norm_num)
      (by norm_num)
  have hPhi : ∀ i j, |psvCounterexamplePropagator (31 / 2) i j - Phi_s2 i j| ≤ 2 / 1000 :=
    mat4_mul_approx (mX := 37000) (mY := 60) (eZ := 1 / 10 ^ 4)
      (by norm_num) (by norm_num) hF32 hF1
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F32_s2] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F1_s2] <;> norm_num)
      (fun p q => by
        rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
          simp [F32_s2, F1_s2, Phi_s2, Matrix.mul_apply, Fintype.sum_sum_type,
            Fin.sum_univ_two] <;> norm_num)
      (by norm_num)
  refine ⟨hPhi, ?_⟩
  intro p q; rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
    simp [Phi_s2] <;> norm_num

/-- **Proposition 2(ii) (Coupled 2D P–SV supercritical middle-layer counterexample):**
The three-layer stack `(0.25, 1.9, 2.2, 0.9)`, `(2.0, 3.0, 7.0, 4.0)`, `(0.4, 2.3, 3.8, 1.8)`
over basement `(2.8, 6.0, 3.5)` at `p = 0.15` has a positive real right-half-plane pole
`s_* ∈ (15.25, 15.5)` where `det(Z_{b,dn} P₁₁(s_*) - P₂₁(s_*)) = 0`, and satisfies
`(Y(15.25))_{zz} < 0`. -/
theorem proposition_fastlayer_psv :
    let Zdn := isotropicPSVBsmtZdn (14 / 5) 6 (7 / 2) (3 / 20)
    let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
      let Φ := psvCounterexamplePropagator s
      Zdn * Φ.toBlocks₁₁ - Φ.toBlocks₂₁
    let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
      let Φ := psvCounterexamplePropagator s
      (D s)⁻¹ * (Φ.toBlocks₂₂ - Zdn * Φ.toBlocks₁₂)
    (∃ s_star : ℝ, 61 / 4 < s_star ∧ s_star < 31 / 2 ∧ (D s_star).det = 0) ∧
    (Y (61 / 4)) 1 1 < 0 := by
  set Zdn := isotropicPSVBsmtZdn (14 / 5) 6 (7 / 2) (3 / 20)
  set D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    Zdn * (psvCounterexamplePropagator s).toBlocks₁₁ - (psvCounterexamplePropagator s).toBlocks₂₁
  set Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s =>
    (D s)⁻¹ * ((psvCounterexamplePropagator s).toBlocks₂₂ -
      Zdn * (psvCounterexamplePropagator s).toBlocks₁₂)
  have hZ := psvZdn_approx
  have hPs1 := psvPropagator_s1_approx
  have hPs2 := psvPropagator_s2_approx
  set D0_s1 : Matrix (Fin 2) (Fin 2) ℝ := psvZdnApp * Phi_s1.toBlocks₁₁ - Phi_s1.toBlocks₂₁
  set N0_s1 : Matrix (Fin 2) (Fin 2) ℝ := Phi_s1.toBlocks₂₂ - psvZdnApp * Phi_s1.toBlocks₁₂
  set D0_s2 : Matrix (Fin 2) (Fin 2) ℝ := psvZdnApp * Phi_s2.toBlocks₁₁ - Phi_s2.toBlocks₂₁
  have hDN_s1 := mat2_DN_approx (eZ := 2 / 10 ^ 9) (eΦ := 2 / 1000) (mZ := 20) (mΦ := 700000)
    (err := 9 / 100) (by norm_num) (by norm_num) hZ.1 hPs1.1 hZ.2 hPs1.2 (by norm_num)
  have hDN_s2 := mat2_DN_approx (eZ := 2 / 10 ^ 9) (eΦ := 2 / 1000) (mZ := 20) (mΦ := 700000)
    (err := 9 / 100) (by norm_num) (by norm_num) hZ.1 hPs2.1 hZ.2 hPs2.2 (by norm_num)
  have hmD_s1 : ∀ i j, |D0_s1 i j| ≤ 1800000 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [D0_s1, psvZdnApp, Phi_s1] <;> norm_num
  have hmN_s1 : ∀ i j, |N0_s1 i j| ≤ 900000 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [N0_s1, psvZdnApp, Phi_s1] <;> norm_num
  have hmD_s2 : ∀ i j, |D0_s2 i j| ≤ 1800000 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [D0_s2, psvZdnApp, Phi_s2] <;> norm_num
  have hdet_s1_pos : 0 < (D (61 / 4)).det := by
    have herr : |(D (61 / 4)).det - D0_s1.det| ≤ 700000 :=
      (det2_approx (D := D (61 / 4)) (D₀ := D0_s1) (eD := 9 / 100) (mD := 1800000)
        (by norm_num) hDN_s1.1 hmD_s1).trans (by norm_num)
    have hval : (8000000 : ℝ) < D0_s1.det := by
      simp [D0_s1, psvZdnApp, Phi_s1, Matrix.det_fin_two]; norm_num
    rw [abs_le] at herr
    linarith
  have hdet_s2_neg : (D (31 / 2)).det < 0 := by
    have herr : |(D (31 / 2)).det - D0_s2.det| ≤ 700000 :=
      (det2_approx (D := D (31 / 2)) (D₀ := D0_s2) (eD := 9 / 100) (mD := 1800000)
        (by norm_num) hDN_s2.1 hmD_s2).trans (by norm_num)
    have hval : D0_s2.det < -7000000 := by
      simp [D0_s2, psvZdnApp, Phi_s2, Matrix.det_fin_two]; norm_num
    rw [abs_le] at herr
    linarith
  have hD_cont : ∀ i j : Fin 2, ContinuousOn (fun s : ℝ => D s i j) (Icc (61 / 4) (31 / 2)) := by
    intro i j
    simp only [D, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₁, Matrix.of_apply]
    exact ((continuousOn_const.mul (psvPropagator_continuousOn (Sum.inl 0) (Sum.inl j))).add
      (continuousOn_const.mul (psvPropagator_continuousOn (Sum.inl 1) (Sum.inl j)))).sub
      (psvPropagator_continuousOn (Sum.inr i) (Sum.inl j))
  have hdet_cont : ContinuousOn (fun s : ℝ => (D s).det) (Icc (61 / 4) (31 / 2)) := by
    have hfn : (fun s : ℝ => (D s).det) =
        fun s : ℝ => D s 0 0 * D s 1 1 - D s 0 1 * D s 1 0 := by
      funext s; exact Matrix.det_fin_two (D s)
    rw [hfn]
    exact ((hD_cont 0 0).mul (hD_cont 1 1)).sub ((hD_cont 0 1).mul (hD_cont 1 0))
  refine ⟨?_, ?_⟩
  · have hivt : (0 : ℝ) ∈ (fun s : ℝ => (D s).det) '' Ioo (61 / 4) (31 / 2) :=
      intermediate_value_Ioo' (by norm_num : (61 / 4 : ℝ) ≤ 31 / 2) hdet_cont
        ⟨hdet_s2_neg, hdet_s1_pos⟩
    rcases hivt with ⟨s_star, ⟨hs1, hs2⟩, hzero⟩
    exact ⟨s_star, hs1, hs2, hzero⟩
  · set N_s1 : Matrix (Fin 2) (Fin 2) ℝ :=
      (psvCounterexamplePropagator (61 / 4)).toBlocks₂₂ -
        Zdn * (psvCounterexamplePropagator (61 / 4)).toBlocks₁₂
    have hnum_neg : (-D (61 / 4) 1 0) * N_s1 0 1 + D (61 / 4) 0 0 * N_s1 1 1 < 0 := by
      have herr : |((-D (61 / 4) 1 0) * N_s1 0 1 + D (61 / 4) 0 0 * N_s1 1 1) -
          ((-D0_s1 1 0) * N0_s1 0 1 + D0_s1 0 0 * N0_s1 1 1)| ≤ 500000 :=
        (numY11_approx (D := D (61 / 4)) (D₀ := D0_s1) (N := N_s1) (N₀ := N0_s1)
          (eD := 9 / 100) (mD := 1800000) (mN := 900000)
          (by norm_num) hDN_s1.1 hDN_s1.2 hmD_s1 hmN_s1).trans (by norm_num)
      have hval : (-D0_s1 1 0) * N0_s1 0 1 + D0_s1 0 0 * N0_s1 1 1 < -1000000 := by
        simp [D0_s1, N0_s1, psvZdnApp, Phi_s1]; norm_num
      rw [abs_le] at herr
      linarith
    have hY_eq : (Y (61 / 4)) 1 1 =
        (D (61 / 4)).det⁻¹ * ((-D (61 / 4) 1 0) * N_s1 0 1 + D (61 / 4) 0 0 * N_s1 1 1) := by
      change ((D (61 / 4))⁻¹ * N_s1) 1 1 = _
      rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul,
        Matrix.adjugate_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    change (Y (61 / 4)) 1 1 < 0
    rw [hY_eq]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hdet_s1_pos) hnum_neg

end WaveAmp
