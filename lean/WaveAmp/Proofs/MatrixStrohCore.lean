-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.CaratheodoryODE
public import WaveAmp.Core.HerglotzPoisson
import Mathlib

/-!
# Theorem 4(a) and Basement Impedances: Coupled P–SV and 3D Anisotropic Matrix Law

Proves Steps 1–4 of Theorem 4 (`thm:matrix`):
- Uniform positive definiteness of the `2m × 2m` Stroh energy-density matrix `Q(z, p)`.
- Existence and uniqueness of the real downgoing and upgoing basement impedance matrices
  `Z_{b,dn}(p)` and `Z_{b,up}(p)` with `Herm(Z_{b,dn}) > 0` and `Herm(Z_{b,up}) > 0`.
- Holomorphicity of `Y(s, p)` on an open neighborhood of `overline(ℂ₊)`, `Herm Y(s, p) > 0` on
  `ℂ₊`, `±p` symplectic reciprocity `Y(s, -p) = Y(s, p)ᵀ`, pointwise matrix identity
  `A(ω, p) Herm(Z_{b,dn}⁻¹) A(ω, p)ᴴ = Herm Y(-iω, p)`, and the exact finite-bandwidth matrix
  Poisson law (2.19).
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate ComplexOrder Topology

namespace WaveAmp

/-! ### Auxiliary lemmas: real quadratic forms -/

private lemma ms_dot_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma ms_dot_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (h : x ⬝ᵥ x ≤ 0) : x = 0 := by
  funext i
  have h1 : x i * x i ≤ x ⬝ᵥ x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  have h2 : x i * x i = 0 := le_antisymm (h1.trans h) (mul_self_nonneg _)
  simpa using h2

private lemma ms_psd_dot {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (h : M.PosSemidef)
    (x : ι → ℝ) : 0 ≤ x ⬝ᵥ M *ᵥ x := by
  have h1 := h.dotProduct_mulVec_nonneg x
  rwa [star_trivial] at h1

private lemma ms_pd_dot {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (h : M.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ M *ᵥ x := by
  have h1 := h.dotProduct_mulVec_pos hx
  rwa [star_trivial] at h1

private lemma ms_herm {ι : Type*} {M : Matrix ι ι ℝ} (h : Mᵀ = M) : M.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, h]

private lemma ms_tr {ι : Type*} {M : Matrix ι ι ℝ} (h : M.IsHermitian) : Mᵀ = M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

private lemma ms_pd_of {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (h : Mᵀ = M)
    (h2 : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ms_herm h) fun x hx => ?_
  rw [star_trivial]
  exact h2 x hx

private lemma ms_psd_of {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (h : Mᵀ = M)
    (h2 : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ M *ᵥ x) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ms_herm h) fun x => ?_
  rw [star_trivial]
  exact h2 x

private lemma ms_sq_add {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (a i - b i)]

private lemma ms_young {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 < κ) (a b : ι → ℝ) :
    2 * (a ⬝ᵥ b) ≤ κ⁻¹ * (a ⬝ᵥ a) + κ * (b ⬝ᵥ b) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ κ⁻¹ * (a i - κ * b i) ^ 2 := mul_nonneg (inv_nonneg.mpr hκ.le) (sq_nonneg _)
  have h2 : κ⁻¹ * (a i - κ * b i) ^ 2
      = κ⁻¹ * (a i * a i) + κ * (b i * b i) - 2 * (a i * b i) := by
    field_simp
    ring
  linarith

private lemma ms_mulVec_bound {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (hM : ∀ i j, |M i j| ≤ c) (x : Fin m → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ((m : ℝ) * c) ^ 2 * (x ⬝ᵥ x) := by
  have h1 : ∀ i : Fin m, (M *ᵥ x) i * (M *ᵥ x) i ≤ ((m : ℝ) * c ^ 2) * (x ⬝ᵥ x) := by
    intro i
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun j => M i j) x
    have h3 : ∑ j : Fin m, (M i j) ^ 2 ≤ (m : ℝ) * c ^ 2 := by
      have h4 : ∑ j : Fin m, (M i j) ^ 2 ≤ ∑ _j : Fin m, c ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
      simpa using h4
    have h5 : ∑ j : Fin m, (x j) ^ 2 = x ⬝ᵥ x := by
      simp only [dotProduct, sq]
    rw [h5] at h2
    have h6 : (M *ᵥ x) i * (M *ᵥ x) i = (∑ j : Fin m, M i j * x j) ^ 2 := by
      rw [sq]
      rfl
    rw [h6]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (ms_dot_nonneg x))
  have h7 : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ∑ _i : Fin m, ((m : ℝ) * c ^ 2) * (x ⬝ᵥ x) :=
    Finset.sum_le_sum fun i _ => h1 i
  refine h7.trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `x ⬝ M x` is bounded by a multiple of `x ⬝ x`. -/
private lemma ms_upper {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Fin m → ℝ, x ⬝ᵥ M *ᵥ x ≤ K * (x ⬝ᵥ x) := by
  have hc : ∀ i j, |M i j| ≤ ∑ i, ∑ j, |M i j| := by
    intro i j
    have h1 : |M i j| ≤ ∑ j, |M i j| :=
      Finset.single_le_sum (f := fun j => |M i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, |M i j| ≤ ∑ i, ∑ j, |M i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  refine ⟨1 + ((m : ℝ) * ∑ i, ∑ j, |M i j|) ^ 2, by positivity, fun x => ?_⟩
  have h1 := ms_young one_pos x (M *ᵥ x)
  have h2 := ms_mulVec_bound hc x
  have h3 := ms_dot_nonneg x
  have h4 := ms_dot_nonneg (M *ᵥ x)
  rw [inv_one, one_mul, one_mul] at h1
  nlinarith

private lemma ms_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.PosDef) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp h.isUnit

/-- A positive definite form is bounded below by a multiple of `x ⬝ x`. -/
private lemma ms_lower {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : Fin m → ℝ, κ * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  obtain ⟨K, hK, hKx⟩ := ms_upper M⁻¹
  refine ⟨K⁻¹, inv_pos.mpr hK, fun x => ?_⟩
  have hs : Mᵀ = M := ms_tr hM.isHermitian
  have h1 := ms_psd_dot hM.posSemidef (x - K⁻¹ • (M⁻¹ *ᵥ x))
  have h2 : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (ms_unit hM), Matrix.one_mulVec]
  have h3 : (M⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, h2]
  have h6 : (M⁻¹ *ᵥ x) ⬝ᵥ x = x ⬝ᵥ M⁻¹ *ᵥ x := dotProduct_comm _ _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h2] at h1
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    h3, h6] at h1
  have h4 := mul_le_mul_of_nonneg_left (hKx x) (mul_nonneg (inv_pos.mpr hK).le (inv_pos.mpr hK).le)
  have h5 : K⁻¹ * K⁻¹ * (K * (x ⬝ᵥ x)) = K⁻¹ * (x ⬝ᵥ x) := by
    field_simp
  linarith

/-! ### Step 1: the energy-density matrix -/

private lemma ms_T {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    IsUnit (P.Tmat z).det ∧ ∀ x : Fin m → ℝ, P.c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P.Tmat z) *ᵥ x := by
  have h1 : ∀ x : Fin m → ℝ, P.c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P.Tmat z) *ᵥ x := by
    intro x
    have h2 := ms_psd_dot (P.hT_pos z) x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h2
    linarith
  refine ⟨ms_unit (ms_pd_of (P.hT_symm z) fun x hx => ?_), h1⟩
  have h3 : 0 < x ⬝ᵥ x := by
    by_contra h
    exact hx (ms_dot_eq_zero (not_lt.mp h))
  exact lt_of_lt_of_le (mul_pos P.hc_min h3) (h1 x)

private lemma ms_S_symm {m : ℕ} (P : StrohProfile m) (z : ℝ) : (P.Sblock z)ᵀ = P.Sblock z := by
  unfold StrohProfile.Sblock
  rw [Matrix.transpose_nonsing_inv, (P.hT_symm z).eq]

private lemma ms_B_tr {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (P.Bblock z)ᵀ = (P.Rmat z)ᵀ * P.Sblock z := by
  have h := ms_S_symm P z
  unfold StrohProfile.Sblock at h
  unfold StrohProfile.Bblock StrohProfile.Sblock
  rw [Matrix.transpose_mul, h]

private lemma ms_A_symm {m : ℕ} (P : StrohProfile m) (z : ℝ) : (P.Ablock z)ᵀ = P.Ablock z := by
  have h := ms_S_symm P z
  unfold StrohProfile.Sblock at h
  unfold StrohProfile.Ablock
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    (P.hΓ_symm z).eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.mul_assoc]

private lemma ms_Q_symm {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (P.energyMatrix z)ᵀ = P.energyMatrix z := by
  unfold StrohProfile.energyMatrix
  rw [Matrix.fromBlocks_transpose, ms_A_symm, ms_S_symm, Matrix.transpose_neg,
    Matrix.transpose_neg, Matrix.transpose_transpose]

/-- Completing the square: with `T g = f - R v` one has `Q[v, f] = v (ρ - Γ) v + (T g) g`. -/
private lemma ms_Q_square {m : ℕ} (P : StrohProfile m) (z : ℝ) (v f : Fin m → ℝ) :
    ∃ g : Fin m → ℝ, f = (P.Tmat z) *ᵥ g + (P.Rmat z) *ᵥ v ∧
      Sum.elim v f ⬝ᵥ (P.energyMatrix z) *ᵥ (Sum.elim v f) =
        v ⬝ᵥ (P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - P.Γmat z) *ᵥ v
          + g ⬝ᵥ (P.Tmat z) *ᵥ g := by
  have hT : (P.Tmat z) * (P.Tmat z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (ms_T P z).1
  have h1 : (P.Tmat z) *ᵥ ((P.Tmat z)⁻¹ *ᵥ (f - (P.Rmat z) *ᵥ v)) = f - (P.Rmat z) *ᵥ v := by
    rw [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  refine ⟨(P.Tmat z)⁻¹ *ᵥ (f - (P.Rmat z) *ᵥ v), by rw [h1, sub_add_cancel], ?_⟩
  rw [h1]
  set g := (P.Tmat z)⁻¹ *ᵥ (f - (P.Rmat z) *ᵥ v) with hg
  have hS : -(P.Bblock z) *ᵥ v + (P.Sblock z) *ᵥ f = g := by
    rw [hg]
    unfold StrohProfile.Bblock StrohProfile.Sblock
    rw [Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    abel
  have hA : (P.Ablock z) *ᵥ v + -(P.Bblock z)ᵀ *ᵥ f
      = (P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - P.Γmat z) *ᵥ v - (P.Rmat z)ᵀ *ᵥ g := by
    rw [hg, ms_B_tr]
    unfold StrohProfile.Ablock StrohProfile.Sblock
    rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.neg_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  unfold StrohProfile.energyMatrix
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hS, hA,
    sumElim_dotProduct_sumElim, dotProduct_sub]
  have h2 : v ⬝ᵥ (P.Rmat z)ᵀ *ᵥ g = ((P.Rmat z) *ᵥ v) ⬝ᵥ g := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h2, dotProduct_comm g, sub_dotProduct]
  ring

/-- **Theorem 4 (Energy-density matrix SPD via Schur complement):**
Under layer-by-layer subcriticality `ρ(z) I - Γ(p, z) ⪰ δ₀ I`, the symmetric `2m × 2m`
Stroh energy-density matrix `Q(z, p) = [[A, -Bᵀ], [-B, S]]` is uniformly positive definite on
`[0, ∞)`. -/
theorem stroh_energyMatrix_uniform_posDef {m : ℕ} (P : StrohProfile m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z : ℝ,
        loewnerLeReal (c₁ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) (P.energyMatrix z) ∧
        loewnerLeReal (P.energyMatrix z) (c₂ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) := by
  have hc := P.hc_min
  have hδ := P.hδ₀
  have hcm : P.c_min ≤ P.c_max := (P.hbounds 0).1.trans (P.hbounds 0).2.1
  set K : ℝ := ((m : ℝ) * P.c_max) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  set μ : ℝ := min P.δ₀ P.c_min with hμ
  have hμ0 : 0 < μ := lt_min hδ hc
  have hμ1 : μ ≤ P.δ₀ := min_le_left _ _
  have hμ2 : μ ≤ P.c_min := min_le_right _ _
  have hd : 0 < 1 + 2 * K := by linarith
  have hi : 0 < P.c_min⁻¹ := inv_pos.mpr hc
  have hsymm : ∀ (z c : ℝ), (P.energyMatrix z - c • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))ᵀ
      = P.energyMatrix z - c • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) := by
    intro z c
    rw [Matrix.transpose_sub, ms_Q_symm, Matrix.transpose_smul, Matrix.transpose_one]
  refine ⟨μ / (1 + 2 * K), P.c_max + (2 + 2 * K) * P.c_min⁻¹, div_pos hμ0 hd, ?_, fun z => ?_⟩
  · have h1 : μ / (1 + 2 * K) ≤ μ := div_le_self hμ0.le (by linarith)
    have h2 : 0 ≤ (2 + 2 * K) * P.c_min⁻¹ := by positivity
    linarith
  have hTb := ms_mulVec_bound (fun i j => ((P.hbounds z).2.2 i j).1)
  have hRb := ms_mulVec_bound (fun i j => ((P.hbounds z).2.2 i j).2.1)
  rw [← hK] at hTb hRb
  constructor
  · refine ms_psd_of (hsymm z _) fun w => ?_
    obtain ⟨v, f, rfl⟩ : ∃ v f : Fin m → ℝ, w = Sum.elim v f :=
      ⟨w ∘ Sum.inl, w ∘ Sum.inr, (Sum.elim_comp_inl_inr w).symm⟩
    obtain ⟨g, hf, hQ⟩ := ms_Q_square P z v f
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, hQ,
      dotProduct_smul, smul_eq_mul, sumElim_dotProduct_sumElim]
    have h1 := ms_psd_dot (P.hsubcrit z) v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h1
    have h2 := (ms_T P z).2 g
    have h3 := ms_sq_add ((P.Tmat z) *ᵥ g) ((P.Rmat z) *ᵥ v)
    rw [← hf] at h3
    have h4 := hTb g
    have h5 := hRb v
    have hv := ms_dot_nonneg v
    have hg := ms_dot_nonneg g
    have h6 : v ⬝ᵥ v + f ⬝ᵥ f ≤ (1 + 2 * K) * (v ⬝ᵥ v + g ⬝ᵥ g) := by nlinarith
    have h7 : μ / (1 + 2 * K) * (v ⬝ᵥ v + f ⬝ᵥ f) ≤ μ * (v ⬝ᵥ v + g ⬝ᵥ g) := by
      have h8 := mul_le_mul_of_nonneg_left h6 (div_pos hμ0 hd).le
      have h9 : μ / (1 + 2 * K) * ((1 + 2 * K) * (v ⬝ᵥ v + g ⬝ᵥ g)) = μ * (v ⬝ᵥ v + g ⬝ᵥ g) := by
        field_simp
      linarith
    have h10 := mul_le_mul_of_nonneg_right hμ1 hv
    have h11 := mul_le_mul_of_nonneg_right hμ2 hg
    linarith
  · refine ms_psd_of ?_ fun w => ?_
    · rw [← neg_sub, Matrix.transpose_neg, hsymm]
    obtain ⟨v, f, rfl⟩ : ∃ v f : Fin m → ℝ, w = Sum.elim v f :=
      ⟨w ∘ Sum.inl, w ∘ Sum.inr, (Sum.elim_comp_inl_inr w).symm⟩
    obtain ⟨g, hf, hQ⟩ := ms_Q_square P z v f
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, hQ,
      dotProduct_smul, smul_eq_mul, sumElim_dotProduct_sumElim]
    have h1 := ms_psd_dot (P.hΓ_nonneg z) v
    have h2 := (ms_T P z).2 g
    have hh : (P.Tmat z) *ᵥ g = f + -((P.Rmat z) *ᵥ v) := by rw [hf]; abel
    have h3 := ms_sq_add f (-((P.Rmat z) *ᵥ v))
    rw [← hh, neg_dotProduct_neg] at h3
    have h5 := hRb v
    have h6 := ms_young hc ((P.Tmat z) *ᵥ g) g
    rw [dotProduct_comm ((P.Tmat z) *ᵥ g) g] at h6
    have hv := ms_dot_nonneg v
    have hff := ms_dot_nonneg f
    have h7 : g ⬝ᵥ (P.Tmat z) *ᵥ g ≤ P.c_min⁻¹ * (2 * (f ⬝ᵥ f) + 2 * (K * (v ⬝ᵥ v))) := by
      have h8 : ((P.Tmat z) *ᵥ g) ⬝ᵥ ((P.Tmat z) *ᵥ g) ≤ 2 * (f ⬝ᵥ f) + 2 * (K * (v ⬝ᵥ v)) := by
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hi.le
      linarith
    have h9 : v ⬝ᵥ (P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - P.Γmat z) *ᵥ v
        ≤ P.c_max * (v ⬝ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_right (P.hbounds z).2.1 hv
      linarith
    have h10 : 0 ≤ P.c_max * (f ⬝ᵥ f) := mul_nonneg (hc.le.trans hcm) hff
    have h11 : 0 ≤ P.c_min⁻¹ * (v ⬝ᵥ v) := mul_nonneg hi.le hv
    have h12 : 0 ≤ P.c_min⁻¹ * (K * (f ⬝ᵥ f)) := mul_nonneg hi.le (mul_nonneg hK0 hff)
    nlinarith

/-! ### Step 2: the algebra of the basement impedance -/

open scoped MatrixOrder in
private lemma ms_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosDef) : ∃ R : Matrix ι ι ℝ, R.PosDef ∧ R * R = Q := by
  have h0 : (0 : Matrix ι ι ℝ) ≤ Q := hQ.posSemidef.nonneg
  have h1 : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q h0
  have h2 : (CFC.sqrt Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  refine ⟨CFC.sqrt Q, ?_, h1⟩
  refine h2.posDef_iff_isUnit.mpr ?_
  rw [Matrix.isUnit_iff_isUnit_det]
  have h3 := ms_unit hQ
  rw [← h1, Matrix.det_mul] at h3
  exact isUnit_of_mul_isUnit_left h3

open scoped MatrixOrder in
private lemma ms_sqrt_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A * A = B * B) : A = B := by
  exact (CFC.mul_self_eq_mul_self_iff A B hA.posSemidef.nonneg hB.posSemidef.nonneg).mp h

private lemma ms_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {M B : Matrix ι ι ℝ}
    (hM : M.PosDef) (hB : IsUnit B.det) : (Bᵀ * M * B).PosDef := by
  have h := hM.conjTranspose_mul_mul_same (B := B)
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det B).mpr hB))
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The geometric mean of `Q⁻¹` and `J Q J`. -/
private lemma ms_mean {ι : Type*} [Fintype ι] [DecidableEq ι] {Q J : Matrix ι ι ℝ}
    (hQ : Q.PosDef) (hJ : J * J = 1) (hJs : Jᵀ = J) :
    ∃ N : Matrix ι ι ℝ, N.PosDef ∧ N * J * N = J ∧ N * Q = J * Q * N * J := by
  have hJu : IsUnit J.det := by
    have h : J.det * J.det = 1 := by rw [← Matrix.det_mul, hJ, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ h
  have hJJ : ∀ X : Matrix ι ι ℝ, J * (J * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  obtain ⟨R, hR, hRR⟩ := ms_sqrt hQ
  have hRs : Rᵀ = R := ms_tr hR.isHermitian
  have hRu := ms_unit hR
  have hR1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
  have hR2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hRu
  have hR1' : ∀ X : Matrix ι ι ℝ, R * (R⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hR1, Matrix.one_mul]
  have hR2' : ∀ X : Matrix ι ι ℝ, R⁻¹ * (R * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
  have hK : (R * (J * Q * J) * R).PosDef := by
    have h := ms_congr (ms_congr hQ hJu) hRu
    rwa [hRs, hJs] at h
  obtain ⟨L, hL, hLL⟩ := ms_sqrt hK
  have hRiu : IsUnit (R⁻¹).det := ms_unit hR.inv
  have hRis : (R⁻¹)ᵀ = R⁻¹ := ms_tr hR.inv.isHermitian
  have hN : (R⁻¹ * L * R⁻¹).PosDef := by
    have h := ms_congr hL hRiu
    rwa [hRis] at h
  set N := R⁻¹ * L * R⁻¹ with hNdef
  have hRNR : R * N * R = L := by
    rw [hNdef]
    simp only [Matrix.mul_assoc, hR1', hR2, Matrix.mul_one]
  have hNQN : N * Q * N = J * Q * J := by
    have h1 : N * Q * N = R⁻¹ * (L * L) * R⁻¹ := by
      rw [hNdef, ← hRR]
      simp only [Matrix.mul_assoc, hR1', hR2']
    rw [h1, hLL]
    simp only [Matrix.mul_assoc, hR2', hR1, Matrix.mul_one]
  have hNu := ms_unit hN
  have hN1 : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ hNu
  have hN2 : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul _ hNu
  have hN2' : ∀ X : Matrix ι ι ℝ, N⁻¹ * (N * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hN2, Matrix.one_mul]
  have hN' : (J * N⁻¹ * J).PosDef := by
    have h := ms_congr hN.inv hJu
    rwa [hJs] at h
  have hN'Q : (J * N⁻¹ * J) * Q * (J * N⁻¹ * J) = J * Q * J := by
    have h1 : (J * N⁻¹ * J) * Q * (J * N⁻¹ * J) = J * (N⁻¹ * (J * Q * J) * N⁻¹) * J := by
      simp only [Matrix.mul_assoc]
    have h2 : N⁻¹ * (J * Q * J) * N⁻¹ = Q := by
      rw [← hNQN]
      simp only [Matrix.mul_assoc, hN2', hN1, Matrix.mul_one]
    rw [h1, h2]
  have hP2 : (R * (J * N⁻¹ * J) * R).PosDef := by
    have h := ms_congr hN' hRu
    rwa [hRs] at h
  have hP1 : (R * N * R).PosDef := by rw [hRNR]; exact hL
  have hEq : R * N * R = R * (J * N⁻¹ * J) * R := by
    refine ms_sqrt_unique hP1 hP2 ?_
    have h1 : ∀ X : Matrix ι ι ℝ, R * X * R * (R * X * R) = R * (X * Q * X) * R := by
      intro X
      rw [← hRR]
      simp only [Matrix.mul_assoc]
    rw [h1, h1, hNQN, hN'Q]
  have hNN : N = J * N⁻¹ * J := by
    have h1 : ∀ X : Matrix ι ι ℝ, R⁻¹ * (R * X * R) * R⁻¹ = X := by
      intro X
      simp only [Matrix.mul_assoc, hR2', hR1, Matrix.mul_one]
    calc N = R⁻¹ * (R * N * R) * R⁻¹ := (h1 N).symm
      _ = R⁻¹ * (R * (J * N⁻¹ * J) * R) * R⁻¹ := by rw [hEq]
      _ = J * N⁻¹ * J := h1 _
  have hNJ : N * J = J * N⁻¹ := by
    conv_lhs => rw [hNN]
    rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hNJN : N * J * N = J := by
    rw [hNJ, Matrix.mul_assoc, hN2, Matrix.mul_one]
  refine ⟨N, hN, hNJN, ?_⟩
  have h2 : N * Q * N * N⁻¹ = N * Q := by
    rw [Matrix.mul_assoc, hN1, Matrix.mul_one]
  rw [← h2, hNQN, Matrix.mul_assoc, ← hNJ, ← Matrix.mul_assoc]

private lemma ms_J_sq {m : ℕ} :
    (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
      * Matrix.fromBlocks 0 1 1 0 = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp

/-- A solution of the Riccati equation with positive definite symmetric part. -/
private lemma ms_riccati {m : ℕ} {S B A : Matrix (Fin m) (Fin m) ℝ}
    (hQ : (Matrix.fromBlocks A (-Bᵀ) (-B) S).PosDef) :
    ∃ Z : Matrix (Fin m) (Fin m) ℝ, Z * S * Z - Z * B + Bᵀ * Z - A = 0 ∧ (symPart Z).PosDef := by
  obtain ⟨N, hN, h1, h2⟩ := ms_mean hQ ms_J_sq
    (by rw [Matrix.fromBlocks_transpose]; simp)
  obtain ⟨X, Y, Y', U, rfl⟩ : ∃ X Y Y' U, N = Matrix.fromBlocks X Y Y' U :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks N).symm⟩
  have hs := ms_tr hN.isHermitian
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj] at hs
  obtain ⟨hXs, hY', -, -⟩ := hs
  have hX : X.PosDef := by
    refine ms_pd_of hXs fun x hx => ?_
    have h3 : Sum.elim x (0 : Fin m → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext i
      simpa using congrFun h (Sum.inl i)
    have h4 := ms_pd_dot hN h3
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, zero_dotProduct, add_zero] at h4
    exact h4
  have hY'' : Y' = Yᵀ := by rw [← hY', Matrix.transpose_transpose]
  subst hY''
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul] at h1 h2
  obtain ⟨e1, e2, -, -⟩ := h1
  obtain ⟨a, b, -, -⟩ := h2
  simp only [neg_zero, zero_add] at a b
  have hXu := ms_unit hX
  have hX1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ hXu
  have hX2 : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul _ hXu
  have hcan : ∀ V W : Matrix (Fin m) (Fin m) ℝ, X * V = X * W → V = W := by
    intro V W h
    rw [← Matrix.one_mul V, ← hX2, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hX2, Matrix.one_mul]
  set Z := X⁻¹ * (1 - Y) with hZ
  have hXZ : X * Z = 1 - Y := by
    rw [hZ, ← Matrix.mul_assoc, hX1, Matrix.one_mul]
  have e1' : X * Yᵀ = -(Y * X) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e1
  have e2' : X * U = 1 - Y * Y := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact e2
  have hU : Yᵀ * Z + U = Z := by
    apply hcan
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e1', Matrix.neg_mul, Matrix.mul_assoc, hXZ, e2']
    noncomm_ring
  have hZt : Zᵀ * X = 1 - Yᵀ := by
    have h := congrArg Matrix.transpose hXZ
    rwa [Matrix.transpose_mul, hXs, Matrix.transpose_sub, Matrix.transpose_one] at h
  refine ⟨Z, ?_, ?_⟩
  · have hD : -A + Bᵀ * Z = Z * (B - S * Z) := by
      apply hcan
      have b' : X * Bᵀ = B * X + Y * S - S * Yᵀ := by
        have b1 : -(X * Bᵀ) + Y * S = -(B * X) + S * Yᵀ := b
        have b2 : X * Bᵀ = Y * S - (-(X * Bᵀ) + Y * S) := by abel
        rw [b2, b1]
        abel
      have a' : X * A = Y * B - B * Y + S * U := by
        have a1 : X * A + -(Y * B) = -(B * Y) + S * U := a
        have a2 : X * A = (X * A + -(Y * B)) + Y * B := by abel
        rw [a2, a1]
        abel
      have hSU : S * U = S * Z - S * (Yᵀ * Z) := by
        rw [← Matrix.mul_sub]
        congr 1
        rw [eq_sub_iff_add_eq, add_comm]
        exact hU
      calc X * (-A + Bᵀ * Z) = -(X * A) + (X * Bᵀ) * Z := by noncomm_ring
        _ = -(Y * B - B * Y + (S * Z - S * (Yᵀ * Z)))
              + (B * (X * Z) + Y * S * Z - S * (Yᵀ * Z)) := by
            rw [a', b', hSU]; noncomm_ring
        _ = (1 - Y) * (B - S * Z) := by rw [hXZ]; noncomm_ring
        _ = X * (Z * (B - S * Z)) := by rw [← hXZ, Matrix.mul_assoc]
    have h3 : Z * S * Z - Z * B + Bᵀ * Z - A = (-A + Bᵀ * Z) - Z * (B - S * Z) := by
      noncomm_ring
    rw [h3, hD, sub_self]
  · have h4 : Z + Zᵀ = (2 : ℝ) • X⁻¹ := by
      apply hcan
      have h5 : ∀ V W : Matrix (Fin m) (Fin m) ℝ, V * X = W * X → V = W := by
        intro V W h
        rw [← Matrix.mul_one V, ← hX1, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hX1,
          Matrix.mul_one]
      apply h5
      rw [Matrix.mul_smul, hX1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, hXZ,
        Matrix.add_mul, Matrix.mul_assoc X, hZt, two_smul, Matrix.mul_sub, e1']
      noncomm_ring
    unfold symPart
    rw [h4, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact hX.inv

/-- The energy identity `d/dz (v ⬝ f) = - y ⬝ Q y`, in polarized form. -/
private lemma ms_energy_alg {m : ℕ} (S B A : Matrix (Fin m) (Fin m) ℝ) (_hS : Sᵀ = S)
    (v₁ f₁ v₂ f₂ : Fin m → ℝ) :
    (B *ᵥ v₂ - S *ᵥ f₂) ⬝ᵥ f₁ + v₁ ⬝ᵥ (-(A *ᵥ v₂) + Bᵀ *ᵥ f₂) =
      -(Sum.elim v₁ f₁ ⬝ᵥ (Matrix.fromBlocks A (-Bᵀ) (-B) S) *ᵥ (Sum.elim v₂ f₂)) := by
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Matrix.neg_mulVec, dotProduct_add, dotProduct_neg, sub_dotProduct]
  rw [dotProduct_comm (B *ᵥ v₂) f₁, dotProduct_comm (S *ᵥ f₂) f₁]
  ring

private lemma ms_symPart_dot {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ (symPart Z) *ᵥ x = x ⬝ᵥ Z *ᵥ x := by
  unfold symPart
  have h : x ⬝ᵥ Zᵀ *ᵥ x = x ⬝ᵥ Z *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

private lemma ms_det_of_symPart {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (h : (symPart Z).PosDef) : IsUnit Z.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hZx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := ms_pd_dot h hx
  rw [ms_symPart_dot, hZx, dotProduct_zero] at h1
  exact lt_irrefl _ h1

/-! ### Step 2: the flow of the basement -/

/-- Entrywise derivative of the matrix exponential. -/
private lemma ms_exp {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    matrixExp ((0 : ℝ) • C) = 1 ∧ ∀ (z : ℝ) (i j : Fin m),
      HasDerivAt (fun u : ℝ => matrixExp (u • C) i j) ((C * matrixExp (z • C)) i j) z := by
  let : NormedRing (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedAlgebra
  have hexp : ∀ X : Matrix (Fin m) (Fin m) ℝ, matrixExp X = NormedSpace.exp X := by
    intro X
    ext i j
    have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
    have h2 : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • X ^ n) i j)
        (NormedSpace.exp X i j) :=
      h1.map (Matrix.entryLinearMap ℝ ℝ i j)
        (LinearMap.continuous_of_finiteDimensional (Matrix.entryLinearMap ℝ ℝ i j))
    exact h2.tsum_eq
  refine ⟨by rw [hexp, zero_smul, NormedSpace.exp_zero], fun z i j => ?_⟩
  have h3 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • C)) (C * NormedSpace.exp (z • C)) z :=
    hasDerivAt_exp_smul_const' C z
  have h4 := (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt z h3
  simp only [hexp]
  exact h4

private lemma ms_dot_deriv {ι : Type*} [Fintype ι] {a b : ℝ → ι → ℝ} {a' b' : ι → ℝ} {z : ℝ}
    (ha : ∀ i, HasDerivAt (fun u => a u i) (a' i) z)
    (hb : ∀ i, HasDerivAt (fun u => b u i) (b' i) z) :
    HasDerivAt (fun u => a u ⬝ᵥ b u) (a' ⬝ᵥ b z + a z ⬝ᵥ b') z := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (ha i).mul (hb i)

private lemma ms_mulVec_deriv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {a : ℝ → Fin m → ℝ}
    {a' : Fin m → ℝ} {z : ℝ} (ha : ∀ i, HasDerivAt (fun u => a u i) (a' i) z) (i : Fin m) :
    HasDerivAt (fun u => (M *ᵥ a u) i) ((M *ᵥ a') i) z := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (ha j).const_mul (M i j)

/-- The flow `x(z) = exp(z C) v`. -/
private lemma ms_flow {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    matrixExp ((0 : ℝ) • C) *ᵥ v = v ∧ ∀ (z : ℝ) (i : Fin m),
      HasDerivAt (fun u : ℝ => (matrixExp (u • C) *ᵥ v) i)
        ((C *ᵥ (matrixExp (z • C) *ᵥ v)) i) z := by
  refine ⟨by rw [(ms_exp C).1, Matrix.one_mulVec], fun z i => ?_⟩
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => ((ms_exp C).2 z i j).mul_const (v j)

private lemma ms_riccati_f {m : ℕ} {S B A Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : Z * S * Z - Z * B + Bᵀ * Z - A = 0) (x : Fin m → ℝ) :
    Z *ᵥ ((B - S * Z) *ᵥ x) = -(A *ᵥ x) + Bᵀ *ᵥ (Z *ᵥ x) := by
  have h : Z * (B - S * Z) = -A + Bᵀ * Z := by
    have h1 : Z * (B - S * Z) = (-A + Bᵀ * Z) - (Z * S * Z - Z * B + Bᵀ * Z - A) := by
      noncomm_ring
    rw [h1, hZ, sub_zero]
  rw [Matrix.mulVec_mulVec, h, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

private lemma ms_riccati_v {m : ℕ} (S B Z : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (B - S * Z) *ᵥ x = B *ᵥ x - S *ᵥ (Z *ᵥ x) := by
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- Lyapunov: a Riccati solution with positive definite symmetric part gives a decaying flow. -/
private lemma ms_decay {m : ℕ} {S B A Z : Matrix (Fin m) (Fin m) ℝ} (hS : Sᵀ = S)
    (hQ : (Matrix.fromBlocks A (-Bᵀ) (-B) S).PosDef)
    (hZ : Z * S * Z - Z * B + Bᵀ * Z - A = 0) (hZs : (symPart Z).PosDef) (i j : Fin m) :
    Tendsto (fun z : ℝ => matrixExp (z • (B - S * Z)) i j) atTop (𝓝 0) := by
  -- a lower bound for the dissipation in terms of `x ⬝ x`
  set W : Matrix (Fin m) (Fin m) ℝ := A + -Bᵀ * Z + Zᵀ * (-B + S * Z) with hW
  have hWx : ∀ x : Fin m → ℝ, x ⬝ᵥ (symPart W) *ᵥ x =
      Sum.elim x (Z *ᵥ x) ⬝ᵥ (Matrix.fromBlocks A (-Bᵀ) (-B) S) *ᵥ (Sum.elim x (Z *ᵥ x)) := by
    intro x
    have e : W *ᵥ x = (A *ᵥ x + -Bᵀ *ᵥ (Z *ᵥ x)) + Zᵀ *ᵥ (-B *ᵥ x + S *ᵥ (Z *ᵥ x)) := by
      rw [hW]
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_add]
    rw [ms_symPart_dot, e, dotProduct_add, Matrix.dotProduct_mulVec x Zᵀ, Matrix.vecMul_transpose,
      Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hWs : (symPart W)ᵀ = symPart W := by
    unfold symPart
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hWp : (symPart W).PosDef := by
    refine ms_pd_of hWs fun x hx => ?_
    rw [hWx]
    refine ms_pd_dot hQ fun h => hx ?_
    funext k
    simpa using congrFun h (Sum.inl k)
  obtain ⟨c, hc, hcx⟩ := ms_lower hWp
  obtain ⟨K, hK, hKx⟩ := ms_upper Z
  obtain ⟨κ, hκ, hκx⟩ := ms_lower hZs
  set x : ℝ → Fin m → ℝ := fun z => matrixExp (z • (B - S * Z)) *ᵥ (Pi.single j 1) with hx
  have hx' : ∀ (z : ℝ) (k : Fin m), HasDerivAt (fun u => x u k) (((B - S * Z) *ᵥ x z) k) z :=
    (ms_flow (B - S * Z) (Pi.single j 1)).2
  set φ : ℝ → ℝ := fun z => x z ⬝ᵥ Z *ᵥ x z with hφ
  have hφ' : ∀ z, HasDerivAt φ (-(x z ⬝ᵥ (symPart W) *ᵥ x z)) z := by
    intro z
    have h1 := ms_dot_deriv (hx' z) (ms_mulVec_deriv Z (hx' z))
    rw [ms_riccati_f hZ, ms_riccati_v, ms_energy_alg S B A hS, ← hWx] at h1
    exact h1
  have hμ : 0 < c / K := div_pos hc hK
  have hψ : Antitone fun z => Real.exp (c / K * z) * φ z := by
    refine antitone_of_hasDerivAt_nonpos
      (f' := fun z => Real.exp (c / K * z) * (c / K) * φ z
        + Real.exp (c / K * z) * (-(x z ⬝ᵥ (symPart W) *ᵥ x z))) (fun z => ?_) (fun z => ?_)
    · have h1 : HasDerivAt (fun u : ℝ => c / K * u) (c / K) z := by
        simpa using (hasDerivAt_id z).const_mul (c / K)
      exact h1.exp.mul (hφ' z)
    · have h1 : c / K * φ z ≤ c * (x z ⬝ᵥ x z) := by
        have h2 := mul_le_mul_of_nonneg_left (hKx (x z)) hμ.le
        have h3 : c / K * (K * (x z ⬝ᵥ x z)) = c * (x z ⬝ᵥ x z) := by field_simp
        rw [h3] at h2
        exact h2
      have h4 := hcx (x z)
      have h5 : 0 ≤ Real.exp (c / K * z) * ((x z ⬝ᵥ (symPart W) *ᵥ x z) - c / K * φ z) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      show Real.exp (c / K * z) * (c / K) * φ z
        + Real.exp (c / K * z) * (-(x z ⬝ᵥ (symPart W) *ᵥ x z)) ≤ 0
      nlinarith
  have hb : ∀ z : ℝ, 0 ≤ z → κ * (x z ⬝ᵥ x z) ≤ φ 0 * Real.exp (-(c / K * z)) := by
    intro z hz
    have h1 : Real.exp (c / K * z) * φ z ≤ Real.exp (c / K * 0) * φ 0 := hψ hz
    rw [mul_zero, Real.exp_zero, one_mul] at h1
    have h2 := hκx (x z)
    rw [ms_symPart_dot] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c / K * z))).le
    have h4 : Real.exp (c / K * z) * φ z * Real.exp (-(c / K * z)) = φ z := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h4] at h3
    exact h2.trans h3
  have hlim : Tendsto (fun z : ℝ => κ⁻¹ * (φ 0 * Real.exp (-(c / K * z)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => c / K * z) atTop atTop :=
      tendsto_id.const_mul_atTop hμ
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (φ 0)).const_mul κ⁻¹
    simpa [Function.comp_def] using h2
  have hsq : Tendsto (fun z : ℝ => (x z i) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun z => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have h1 : x z i * x z i ≤ x z ⬝ᵥ x z :=
      Finset.single_le_sum (f := fun k => x z k * x z k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_left (hb z hz) (inv_pos.mpr hκ).le
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h2
    rw [sq]
    exact h1.trans h2
  have hxi : Tendsto (fun z : ℝ => x z i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => |x z i|) atTop (𝓝 0) := by
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h1
  have hent : ∀ z : ℝ, matrixExp (z • (B - S * Z)) i j = x z i := by
    intro z
    exact (congrFun (Matrix.mulVec_single_one (matrixExp (z • (B - S * Z))) j) i).symm
  simp only [hent]
  exact hxi

private lemma ms_down_unique {m : ℕ} {S B A Z₁ Z₂ : Matrix (Fin m) (Fin m) ℝ} (hS : Sᵀ = S)
    (hQ : (Matrix.fromBlocks A (-Bᵀ) (-B) S).PosDef)
    (h₁ : IsDowngoingImpedance S B A Z₁) (h₂ : IsDowngoingImpedance S B A Z₂) : Z₁ = Z₂ := by
  have key : ∀ v : Fin m → ℝ, Z₁ *ᵥ v = Z₂ *ᵥ v := by
    intro v
    set x : ℝ → Fin m → ℝ := fun z => matrixExp (z • (B - S * Z₁)) *ᵥ v with hx
    set y : ℝ → Fin m → ℝ := fun z => matrixExp (z • (B - S * Z₂)) *ᵥ v with hy
    have hx0 : x 0 = v := (ms_flow (B - S * Z₁) v).1
    have hy0 : y 0 = v := (ms_flow (B - S * Z₂) v).1
    have hx' : ∀ (z : ℝ) (k : Fin m), HasDerivAt (fun u => x u k) (((B - S * Z₁) *ᵥ x z) k) z :=
      (ms_flow (B - S * Z₁) v).2
    have hy' : ∀ (z : ℝ) (k : Fin m), HasDerivAt (fun u => y u k) (((B - S * Z₂) *ᵥ y z) k) z :=
      (ms_flow (B - S * Z₂) v).2
    have hflow : ∀ C : Matrix (Fin m) (Fin m) ℝ,
        (∀ i j : Fin m, Tendsto (fun z : ℝ => matrixExp (z • C) i j) atTop (𝓝 0)) →
        ∀ k, Tendsto (fun z : ℝ => (matrixExp (z • C) *ᵥ v) k) atTop (𝓝 0) := by
      intro C hC k
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin m))
        fun j _ => (hC k j).mul_const (v j)
      simpa [Matrix.mulVec, dotProduct] using h
    have hxl : ∀ k, Tendsto (fun z => x z k) atTop (𝓝 0) := hflow _ h₁.2
    have hyl : ∀ k, Tendsto (fun z => y z k) atTop (𝓝 0) := hflow _ h₂.2
    have hmul : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (w : ℝ → Fin m → ℝ),
        (∀ k, Tendsto (fun z => w z k) atTop (𝓝 0)) →
        ∀ k, Tendsto (fun z => (M *ᵥ w z) k) atTop (𝓝 0) := by
      intro M w hw k
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin m))
        fun j _ => (hw j).const_mul (M k j)
      simpa [Matrix.mulVec, dotProduct] using h
    set a : ℝ → Fin m → ℝ := fun z => x z - y z with ha
    set b : ℝ → Fin m → ℝ := fun z => Z₁ *ᵥ x z - Z₂ *ᵥ y z with hb
    set φ : ℝ → ℝ := fun z => a z ⬝ᵥ b z with hφ
    set q : ℝ → ℝ := fun z =>
      Sum.elim (a z) (b z) ⬝ᵥ (Matrix.fromBlocks A (-Bᵀ) (-B) S) *ᵥ (Sum.elim (a z) (b z)) with hq
    have ha' : ∀ (z : ℝ) (k : Fin m),
        HasDerivAt (fun u => a u k) ((B *ᵥ a z - S *ᵥ b z) k) z := by
      intro z k
      have h := (hx' z k).sub (hy' z k)
      have e : (B *ᵥ a z - S *ᵥ b z) k
          = ((B - S * Z₁) *ᵥ x z) k - ((B - S * Z₂) *ᵥ y z) k := by
        rw [ms_riccati_v, ms_riccati_v, ha, hb]
        simp only [Matrix.mulVec_sub, Pi.sub_apply]
        ring
      rw [e]
      exact h
    have hb' : ∀ (z : ℝ) (k : Fin m),
        HasDerivAt (fun u => b u k) ((-(A *ᵥ a z) + Bᵀ *ᵥ b z) k) z := by
      intro z k
      have h := (ms_mulVec_deriv Z₁ (hx' z) k).sub (ms_mulVec_deriv Z₂ (hy' z) k)
      have e : (-(A *ᵥ a z) + Bᵀ *ᵥ b z) k
          = (Z₁ *ᵥ ((B - S * Z₁) *ᵥ x z)) k - (Z₂ *ᵥ ((B - S * Z₂) *ᵥ y z)) k := by
        rw [ms_riccati_f h₁.1, ms_riccati_f h₂.1, ha, hb]
        simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        ring
      rw [e]
      exact h
    have hφ' : ∀ z, HasDerivAt φ (-(q z)) z := by
      intro z
      have h := ms_dot_deriv (ha' z) (hb' z)
      rw [ms_energy_alg S B A hS] at h
      exact h
    have hq0 : ∀ z, 0 ≤ q z := fun z => ms_psd_dot hQ.posSemidef _
    have hanti : Antitone φ :=
      antitone_of_hasDerivAt_nonpos hφ' fun z => neg_nonpos.mpr (hq0 z)
    have hlim : Tendsto φ atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun k _ =>
        ((hxl k).sub (hyl k)).mul ((hmul Z₁ x hxl k).sub (hmul Z₂ y hyl k))
      have e : φ = fun z => ∑ k : Fin m,
          (x z k - y z k) * ((Z₁ *ᵥ x z) k - (Z₂ *ᵥ y z) k) := rfl
      rw [e]
      simpa only [sub_zero, mul_zero, Finset.sum_const_zero] using h
    have ha0 : a 0 = 0 := by
      show x 0 - y 0 = 0
      rw [hx0, hy0, sub_self]
    have hφ0 : φ 0 = 0 := by
      show a 0 ⬝ᵥ b 0 = 0
      rw [ha0, zero_dotProduct]
    have hmin : IsLocalMin φ 0 := by
      refine Eventually.of_forall fun z => ?_
      show φ 0 ≤ φ z
      rw [hφ0]
      exact hanti.le_of_tendsto hlim z
    have hq00 : q 0 = 0 := by
      have h := hmin.hasDerivAt_eq_zero (hφ' 0)
      linarith
    have hw : Sum.elim (a 0) (b 0) = 0 := by
      by_contra hne
      exact (ms_pd_dot hQ hne).ne' hq00
    have hb0 : b 0 = 0 := by
      funext k
      simpa using congrFun hw (Sum.inr k)
    have h3 : Z₁ *ᵥ x 0 - Z₂ *ᵥ y 0 = 0 := hb0
    rw [hx0, hy0] at h3
    exact sub_eq_zero.mp h3
  ext i j
  have h := congrFun (key (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  exact h

private lemma ms_down {m : ℕ} {S B A : Matrix (Fin m) (Fin m) ℝ} (hS : Sᵀ = S)
    (hQ : (Matrix.fromBlocks A (-Bᵀ) (-B) S).PosDef) :
    (∃! Z, IsDowngoingImpedance S B A Z) ∧
      ∀ Z, IsDowngoingImpedance S B A Z → (symPart Z).PosDef ∧ IsUnit Z.det := by
  obtain ⟨Z, hZ, hZs⟩ := ms_riccati hQ
  have hD : IsDowngoingImpedance S B A Z := ⟨hZ, ms_decay hS hQ hZ hZs⟩
  refine ⟨⟨Z, hD, fun Z' hZ' => ms_down_unique hS hQ hZ' hD⟩, fun Z' hZ' => ?_⟩
  rw [ms_down_unique hS hQ hZ' hD]
  exact ⟨hZs, ms_det_of_symPart hZs⟩

private lemma ms_up_iff {m : ℕ} (S B A Z : Matrix (Fin m) (Fin m) ℝ) :
    IsUpgoingImpedance S B A Z ↔ IsDowngoingImpedance S (-B) A Z := by
  unfold IsUpgoingImpedance IsDowngoingImpedance
  have h1 : Z * S * Z - Z * -B + (-B)ᵀ * Z - A = Z * S * Z + Z * B - Bᵀ * Z - A := by
    rw [Matrix.transpose_neg]
    noncomm_ring
  have h2 : ∀ z : ℝ, z • (-B - S * Z) = (-z) • (B + S * Z) := by
    intro z
    rw [neg_smul, ← smul_neg, neg_add, sub_eq_add_neg]
  rw [h1]
  simp only [h2]

private lemma ms_Q_pd {m : ℕ} (P : StrohProfile m) (z : ℝ) : (P.energyMatrix z).PosDef := by
  obtain ⟨c₁, c₂, hc₁, -, h⟩ := stroh_energyMatrix_uniform_posDef P
  refine ms_pd_of (ms_Q_symm P z) fun x hx => ?_
  have h1 := ms_psd_dot (h z).1 x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h1
  have h3 : 0 < x ⬝ᵥ x := by
    by_contra h
    exact hx (ms_dot_eq_zero (not_lt.mp h))
  have := mul_pos hc₁ h3
  linarith

private lemma ms_neg_S {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    P.negSlowness.Sblock z = P.Sblock z := rfl

private lemma ms_neg_B {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    P.negSlowness.Bblock z = -P.Bblock z := by
  show (P.Tmat z)⁻¹ * -(P.Rmat z) = -((P.Tmat z)⁻¹ * P.Rmat z)
  rw [Matrix.mul_neg]

private lemma ms_neg_A {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    P.negSlowness.Ablock z = P.Ablock z := by
  show P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - P.Γmat z
      + (-(P.Rmat z))ᵀ * (P.Tmat z)⁻¹ * -(P.Rmat z)
    = P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ) - P.Γmat z + (P.Rmat z)ᵀ * (P.Tmat z)⁻¹ * P.Rmat z
  rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private lemma ms_Q_pd_neg {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (Matrix.fromBlocks (P.Ablock z) (-(-P.Bblock z)ᵀ) (-(-P.Bblock z)) (P.Sblock z)).PosDef := by
  have h := ms_Q_pd P.negSlowness z
  unfold StrohProfile.energyMatrix at h
  rwa [ms_neg_A, ms_neg_B, ms_neg_S] at h

/-- **Theorem 4 (Basement impedance existence, uniqueness, and strict passivity):**
Under subcriticality, there exist unique real `m × m` downgoing and upgoing basement impedance
matrices `Z_dn` and `Z_up` with strictly positive-definite symmetric parts (`Sym Z_dn > 0`,
`Sym Z_up > 0`), and `Z_dn`, `Z_up`, `Z_dn + Z_up` are invertible. -/
theorem stroh_basement_impedances_existsUnique {m : ℕ} (P : StrohProfile m) :
    (∃! Z_dn : Matrix (Fin m) (Fin m) ℝ,
      IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn) ∧
    (∃! Z_up : Matrix (Fin m) (Fin m) ℝ,
      IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up) ∧
    (∀ Z_dn : Matrix (Fin m) (Fin m) ℝ,
      IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn →
      (symPart Z_dn).PosDef ∧ IsUnit Z_dn.det) ∧
    (∀ Z_up : Matrix (Fin m) (Fin m) ℝ,
      IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up →
      (symPart Z_up).PosDef ∧ IsUnit Z_up.det) := by
  have hd := ms_down (ms_S_symm P P.H) (ms_Q_pd P P.H)
  have hu := ms_down (ms_S_symm P P.H) (ms_Q_pd_neg P P.H)
  simp only [ms_up_iff]
  exact ⟨hd.1, hu.1, hd.2, hu.2⟩

/-! ### Steps 3 and 4: the matrix law -/

private lemma ms_symPart_tr {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) : symPart Zᵀ = symPart Z := by
  unfold symPart
  rw [Matrix.transpose_transpose, add_comm]

/-- `Z_dn(-p) = Z_dn(p)ᵀ`. -/
private lemma ms_neg_impedance {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z) :
    IsDowngoingImpedance (P.negSlowness.Sblock P.H) (P.negSlowness.Bblock P.H)
      (P.negSlowness.Ablock P.H) Zᵀ := by
  have hZs := ((stroh_basement_impedances_existsUnique P).2.2.1 Z hZ).1
  rw [ms_neg_S, ms_neg_B, ms_neg_A]
  have h1 := congrArg Matrix.transpose hZ.1
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_zero, ms_S_symm, ms_A_symm] at h1
  have h2 : Zᵀ * P.Sblock P.H * Zᵀ - Zᵀ * -P.Bblock P.H + (-P.Bblock P.H)ᵀ * Zᵀ - P.Ablock P.H
      = 0 := by
    rw [← h1, Matrix.transpose_neg]
    noncomm_ring
  refine ⟨h2, ms_decay (ms_S_symm P P.H) (ms_Q_pd_neg P P.H) h2 ?_⟩
  rw [ms_symPart_tr]
  exact hZs

/-! ### Helpers for Steps 3 and 4: Carathéodory ODE, energy dissipation, and Herglotz -/

private lemma ms_ac_sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℂ} {a b : ℝ}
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

private lemma ms_ac_re {f : ℝ → ℂ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
  Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma ms_ac_conj {f : ℝ → ℂ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => star (f x)) a b :=
  Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval hf

private lemma ms_ac_mul_c {f g : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => f x * g x) a b :=
  hf.smul hg

private lemma ms_ac_eq_of_ae_deriv_zero {f : ℝ → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hf : AbsolutelyContinuousOnInterval f 0 H)
    (hd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), HasDerivAt f 0 z) :
    f H = f 0 := by
  have hd' : ∀ᵐ z, z ∈ uIcc (0 : ℝ) H → HasDerivAt f 0 z := by
    rw [Set.uIcc_of_le hH, ← ae_restrict_iff' measurableSet_Icc]
    exact hd
  obtain ⟨C, hC⟩ := hf.const_of_ae_hasDerivAt_zero hd'
  rw [hC H (by rw [Set.uIcc_of_le hH]; exact right_mem_Icc.2 hH),
      hC 0 (by rw [Set.uIcc_of_le hH]; exact left_mem_Icc.2 hH)]

private lemma ms_ac_le_of_ae_deriv_nonneg {f : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : AbsolutelyContinuousOnInterval f 0 H)
    (hd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) H), ∃ d : ℝ, HasDerivAt f d z ∧ 0 ≤ d) :
    f 0 ≤ f H := by
  have hsub := hf.integral_deriv_eq_sub
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..H, deriv f z := by
    rw [intervalIntegral.integral_of_le hH]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hd] with z hz
    obtain ⟨d, hfd, hd0⟩ := hz
    simpa [hfd.deriv] using hd0
  linarith

private lemma ms_hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun t => star (f t)) (star f') z := by
  simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hf

private lemma ms_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun t => (f t).re) f'.re z := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hf

private lemma ms_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable (fun z => M z i j)) :
    Measurable (fun z => (M z).det) := by
  have hfun : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M z (σ i) i := by
    funext z
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine Finset.measurable_sum _ fun σ _ => Measurable.const_mul ?_ _
  exact Finset.measurable_prod _ fun i _ => hM (σ i) i

private lemma ms_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℝ}
    (hM : ∀ i j, Measurable (fun z => M z i j)) (i j : ι) :
    Measurable (fun z => (M z)⁻¹ i j) := by
  have hfun : (fun z => (M z)⁻¹ i j) =
      fun z => (M z).det⁻¹ * (M z).adjugate i j := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  refine (ms_meas_det hM).inv.mul ?_
  have hadj : (fun z => (M z).adjugate i j) =
      fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
    funext z
    exact Matrix.adjugate_apply (M z) i j
  rw [hadj]
  refine ms_meas_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne ha]
    exact hM a b

private lemma ms_M_meas {m : ℕ} (P : StrohProfile m) (i j : Fin m ⊕ Fin m) :
    Measurable (fun z => P.strohMatrix z i j) := by
  have hS : ∀ a b, Measurable (fun z => P.Sblock z a b) := fun a b => ms_meas_inv P.hT_meas a b
  have hB : ∀ a b, Measurable (fun z => P.Bblock z a b) := fun a b => by
    show Measurable (fun z => ∑ k, P.Sblock z a k * P.Rmat z k b)
    exact Finset.measurable_sum _ fun k _ => (hS a k).mul (P.hR_meas k b)
  have hA : ∀ a b, Measurable (fun z => P.Ablock z a b) := fun a b => by
    have h1 : Measurable (fun z => (P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ)) a b) := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact P.hρ_meas.mul measurable_const
    have h2 : ∀ a b, Measurable (fun z => ((P.Rmat z)ᵀ * P.Sblock z) a b) := fun a b => by
      show Measurable (fun z => ∑ k, P.Rmat z k a * P.Sblock z k b)
      exact Finset.measurable_sum _ fun k _ => (P.hR_meas k a).mul (hS k b)
    have h3 : Measurable (fun z => ((P.Rmat z)ᵀ * P.Sblock z * P.Rmat z) a b) := by
      show Measurable (fun z => ∑ k, ((P.Rmat z)ᵀ * P.Sblock z) a k * P.Rmat z k b)
      exact Finset.measurable_sum _ fun k _ => (h2 a k).mul (P.hR_meas k b)
    show Measurable (fun z => (P.ρ z • (1 : Matrix (Fin m) (Fin m) ℝ)) a b - P.Γmat z a b +
        ((P.Rmat z)ᵀ * P.Sblock z * P.Rmat z) a b)
    exact (h1.sub (P.hΓ_meas a b)).add h3
  cases i with
  | inl a =>
    cases j with
    | inl b => exact hB a b
    | inr b => exact (hS a b).neg
  | inr a =>
    cases j with
    | inl b => exact (hA a b).neg
    | inr b => exact hB b a

private lemma ms_J_mul_M {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (Matrix.fromBlocks 0 1 1 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) * P.strohMatrix z =
      -(P.energyMatrix z) := by
  unfold StrohProfile.strohMatrix StrohProfile.energyMatrix
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  simp

private lemma ms_Q_entry_bound {m : ℕ} {Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} {c₂ : ℝ}
    (hQs : Qᵀ = Q) (hQ0 : Q.PosSemidef)
    (hQ2 : loewnerLeReal Q (c₂ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)))
    (i j : Fin m ⊕ Fin m) : |Q i j| ≤ c₂ := by
  have hdiag : ∀ k : Fin m ⊕ Fin m, Q k k ≤ c₂ := by
    intro k
    have h1 := ms_psd_dot hQ2 (Pi.single k (1 : ℝ))
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Matrix.mulVec_single_one, single_dotProduct,
      single_dotProduct, one_mul, one_mul] at h1
    simp only [Pi.single_eq_same, Matrix.col_apply] at h1
    linarith
  have hquad : ∀ s : ℝ, 0 ≤ Q i i + s ^ 2 * Q j j + 2 * s * Q i j := by
    intro s
    have h1 := ms_psd_dot hQ0 (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ))
    have hji : Q j i = Q i j := by
      have := congrFun (congrFun hQs i) j
      simpa using this
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, single_dotProduct, single_dotProduct,
      single_dotProduct, single_dotProduct] at h1
    simp only [Matrix.col_apply, one_mul, smul_eq_mul, hji] at h1
    linarith
  have hp := hquad 1
  have hm := hquad (-1)
  have hi := hdiag i
  have hj := hdiag j
  rw [abs_le]
  constructor <;> linarith

private lemma ms_M_bound {m : ℕ} (P : StrohProfile m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ z : ℝ,
        loewnerLeReal (c₁ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) (P.energyMatrix z) ∧
        loewnerLeReal (P.energyMatrix z) (c₂ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))) ∧
      (∀ z : ℝ, ∀ i j : Fin m ⊕ Fin m, |P.strohMatrix z i j| ≤ c₂) := by
  obtain ⟨c₁, c₂, hc₁, hle, hQ⟩ := stroh_energyMatrix_uniform_posDef P
  refine ⟨c₁, c₂, hc₁, hle, hQ, fun z i j => ?_⟩
  have hQ0 : (P.energyMatrix z).PosSemidef := (ms_Q_pd P z).posSemidef
  have hb := ms_Q_entry_bound (ms_Q_symm P z) hQ0 (hQ z).2
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have : P.strohMatrix z (Sum.inl a) (Sum.inl b) = -(P.energyMatrix z (Sum.inr a) (Sum.inl b)) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [this, abs_neg]; exact hb (Sum.inr a) (Sum.inl b)
    | inr b =>
      have : P.strohMatrix z (Sum.inl a) (Sum.inr b) = -(P.energyMatrix z (Sum.inr a) (Sum.inr b)) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [this, abs_neg]; exact hb (Sum.inr a) (Sum.inr b)
  | inr a =>
    cases j with
    | inl b =>
      have : P.strohMatrix z (Sum.inr a) (Sum.inl b) = -(P.energyMatrix z (Sum.inl a) (Sum.inl b)) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [this, abs_neg]; exact hb (Sum.inl a) (Sum.inl b)
    | inr b =>
      have : P.strohMatrix z (Sum.inr a) (Sum.inr b) = -(P.energyMatrix z (Sum.inl a) (Sum.inr b)) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [this, abs_neg]; exact hb (Sum.inl a) (Sum.inr b)

private lemma ms_re_star_dot_real {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (y : ι → ℂ) :
    (star y ⬝ᵥ (M.map Complex.ofReal) *ᵥ y).re =
      (fun k => (y k).re) ⬝ᵥ M *ᵥ (fun k => (y k).re) +
      (fun k => (y k).im) ⬝ᵥ M *ᵥ (fun k => (y k).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
    Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma ms_ode_props {m : ℕ} (P : StrohProfile m) (s : ℂ) :
    (∀ i j : Fin m ⊕ Fin m,
      Measurable (fun u => (s • (P.strohMatrix u).map Complex.ofReal) i j)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) P.H, ∀ i j : Fin m ⊕ Fin m,
      ‖(s • (P.strohMatrix u).map Complex.ofReal) i j‖ ≤ M := by
  obtain ⟨c₁, c₂, hc₁, hle, -, hMb⟩ := ms_M_bound P
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hle
  refine ⟨fun i j => ?_, ‖s‖ * c₂, mul_nonneg (norm_nonneg _) hc₂, fun u _ i j => ?_⟩
  · show Measurable (fun u => s * ((P.strohMatrix u i j : ℝ) : ℂ))
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (ms_M_meas P i j))
  · show ‖s * ((P.strohMatrix u i j : ℝ) : ℂ)‖ ≤ ‖s‖ * c₂
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMb u i j) (norm_nonneg s)

private lemma ms_sol_ac_deriv {m : ℕ} (P : StrohProfile m) (s : ℂ) (y₀ : Fin m ⊕ Fin m → ℂ) :
    let y : ℝ → Fin m ⊕ Fin m → ℂ := fun z => P.fundMat s z *ᵥ y₀
    (∀ k, AbsolutelyContinuousOnInterval (fun z => y z k) 0 P.H) ∧
    (∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) P.H), ∀ k,
      HasDerivAt (fun t => y t k) (((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) k) z) := by
  obtain ⟨hmeas, M, hM, hbd⟩ := ms_ode_props P s
  obtain ⟨-, -, hPac, hPd⟩ := peanoBaker_solves_ode P.hH.le hM hmeas hbd
  refine ⟨fun k => ?_, ?_⟩
  · change AbsolutelyContinuousOnInterval
      (fun z => ∑ j, P.fundMat s z k j * y₀ j) 0 P.H
    refine ms_ac_sum _ fun j _ => ?_
    have h := (hPac k j).const_smul (y₀ j)
    simpa only [StrohProfile.fundMat, smul_eq_mul, mul_comm (y₀ j)] using h
  · filter_upwards [hPd] with z hz k
    change HasDerivAt (fun t => ∑ j, P.fundMat s t k j * y₀ j) _ z
    have hmul : ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ (P.fundMat s z *ᵥ y₀)) k =
        ∑ j, ((s • (P.strohMatrix z).map Complex.ofReal) * P.fundMat s z) k j * y₀ j := by
      rw [Matrix.mulVec_mulVec]; rfl
    rw [hmul]
    exact HasDerivAt.fun_sum fun j _ => (hz k j).mul_const (y₀ j)

/-- Exact energy dissipation identity along any solution `y(z) = Φ(z, s) y₀` on `[0, H]`. -/
private lemma ms_energy_deriv {m : ℕ} (P : StrohProfile m) (s : ℂ) (y₀ : Fin m ⊕ Fin m → ℂ) :
    let y : ℝ → Fin m ⊕ Fin m → ℂ := fun z => P.fundMat s z *ᵥ y₀
    let E : ℝ → ℝ := fun z => (star (y z ∘ Sum.inl) ⬝ᵥ (y z ∘ Sum.inr)).re
    AbsolutelyContinuousOnInterval E 0 P.H ∧
    (∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) P.H),
      HasDerivAt E (-s.re * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z).re) z) := by
  intro y E
  obtain ⟨hyac, hyd⟩ := ms_sol_ac_deriv P s y₀
  set Jc : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 1 0
  have hE_eq : ∀ z, 2 * E z = (star (y z) ⬝ᵥ Jc *ᵥ y z).re := by
    intro z
    have h1 : star (y z) ⬝ᵥ Jc *ᵥ y z =
        star (y z ∘ Sum.inl) ⬝ᵥ (y z ∘ Sum.inr) + star (y z ∘ Sum.inr) ⬝ᵥ (y z ∘ Sum.inl) := by
      simp [Jc, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.one_apply]
    have h2 : star (y z ∘ Sum.inr) ⬝ᵥ (y z ∘ Sum.inl) =
        star (star (y z ∘ Sum.inl) ⬝ᵥ (y z ∘ Sum.inr)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
    rw [h1, h2, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hEac : AbsolutelyContinuousOnInterval E 0 P.H := by
    refine ms_ac_re (ms_ac_sum _ fun k _ => ?_)
    exact ms_ac_mul_c (ms_ac_conj (hyac (Sum.inl k))) (hyac (Sum.inr k))
  refine ⟨hEac, ?_⟩
  filter_upwards [hyd] with z hz
  have hJcM : Jc * (P.strohMatrix z).map Complex.ofReal = -((P.energyMatrix z).map Complex.ofReal) := by
    ext i j
    have hreal := congrFun (congrFun (ms_J_mul_M P z) i) j
    have hc := congrArg Complex.ofReal hreal
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_neg] at hc ⊢
    convert hc using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases i <;> cases k <;> simp [Jc, Matrix.one_apply] <;> split_ifs <;> simp
  have hQhc : ((P.energyMatrix z).map Complex.ofReal)ᴴ = (P.energyMatrix z).map Complex.ofReal := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    have := congrFun (congrFun (ms_Q_symm P z) i) j
    exact congrArg Complex.ofReal this
  have hJhc : Jcᴴ = Jc := by
    ext i j; cases i <;> cases j <;> simp [Jc, Matrix.one_apply, eq_comm]
  have hder : HasDerivAt (fun t => star (y t) ⬝ᵥ Jc *ᵥ y t)
      (-(2 * (s.re : ℂ)) * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z)) z := by
    have hsum : HasDerivAt (fun t => ∑ i, star (y t i) * (Jc *ᵥ y t) i)
        (∑ i, (star (((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) i) * (Jc *ᵥ y z) i +
          star (y z i) * (Jc *ᵥ ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)) i)) z := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h1 := ms_hasDerivAt_conj (hz i)
      have h2 : HasDerivAt (fun t => (Jc *ᵥ y t) i)
          ((Jc *ᵥ ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)) i) z := by
        simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun j _ => (hz j).const_mul (Jc i j)
      exact h1.mul h2
    have hval : (∑ i, (star (((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) i) * (Jc *ᵥ y z) i +
          star (y z i) * (Jc *ᵥ ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)) i)) =
        -(2 * (s.re : ℂ)) * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z) := by
      rw [Finset.sum_add_distrib]
      have t1 : (∑ i, star (((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) i) * (Jc *ᵥ y z) i) =
          -(star s) * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z) := by
        change star ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) ⬝ᵥ (Jc *ᵥ y z) = _
        rw [Matrix.smul_mulVec, Pi.star_def,
          show (fun i => star ((s • ((P.strohMatrix z).map Complex.ofReal *ᵥ y z)) i)) =
            star s • star ((P.strohMatrix z).map Complex.ofReal *ᵥ y z) by
            ext i; simp [star_mul'],
          smul_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        have hMhcJ : ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jc =
            -((P.energyMatrix z).map Complex.ofReal) := by
          calc ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jc
              = ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jcᴴ := by rw [hJhc]
            _ = (Jc * (P.strohMatrix z).map Complex.ofReal)ᴴ := (Matrix.conjTranspose_mul _ _).symm
            _ = (-((P.energyMatrix z).map Complex.ofReal))ᴴ := by rw [hJcM]
            _ = -((P.energyMatrix z).map Complex.ofReal) := by rw [Matrix.conjTranspose_neg, hQhc]
        rw [hMhcJ, Matrix.neg_mulVec, dotProduct_neg, smul_eq_mul]
        ring
      have t2 : (∑ i, star (y z i) * (Jc *ᵥ ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)) i) =
          -s * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z) := by
        change star (y z) ⬝ᵥ (Jc *ᵥ ((s • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)) = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_smul, hJcM, Matrix.smul_mulVec, Matrix.neg_mulVec,
          dotProduct_smul, dotProduct_neg, smul_eq_mul]
        ring
      rw [t1, t2]
      have hss : star s + s = 2 * (s.re : ℂ) := by
        rw [Complex.star_def, add_comm, Complex.add_conj]; push_cast; ring
      linear_combination -(star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z) * hss
    rw [hval] at hsum
    exact hsum
  have hre := (ms_hasDerivAt_re hder).const_mul (1 / 2 : ℝ)
  have hfeq : (fun t => (1 / 2 : ℝ) * (star (y t) ⬝ᵥ Jc *ᵥ y t).re) = E := by
    funext t; rw [← hE_eq t]; ring
  rw [hfeq] at hre
  have hval_re : (1 / 2 : ℝ) * (-(2 * (s.re : ℂ)) *
      (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z)).re =
      -s.re * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z).re := by
    have h2s : (-(2 * (s.re : ℂ))) = (((-2 * s.re : ℝ) : ℂ)) := by push_cast; ring
    rw [h2s, Complex.re_ofReal_mul]
    ring
  rwa [hval_re] at hre

/-- `E(H) ≤ E(0)` whenever `Re s ≥ 0`. -/
private lemma ms_energy_mono {m : ℕ} (P : StrohProfile m) {s : ℂ} (hs : 0 ≤ s.re)
    (y₀ : Fin m ⊕ Fin m → ℂ) :
    let y : ℝ → Fin m ⊕ Fin m → ℂ := fun z => P.fundMat s z *ᵥ y₀
    (star (y P.H ∘ Sum.inl) ⬝ᵥ (y P.H ∘ Sum.inr)).re ≤
      (star (y 0 ∘ Sum.inl) ⬝ᵥ (y 0 ∘ Sum.inr)).re := by
  intro y
  obtain ⟨hEac, hEd⟩ := ms_energy_deriv P s y₀
  have h := ms_ac_le_of_ae_deriv_nonneg P.hH.le hEac.neg ?_
  · simp only [Pi.neg_apply, neg_le_neg_iff] at h
    exact h
  · filter_upwards [hEd] with z hz
    refine ⟨s.re * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z).re, ?_, ?_⟩
    · convert hz.neg using 1
      ring
    · rw [ms_re_star_dot_real]
      exact mul_nonneg hs (add_nonneg (ms_psd_dot (ms_Q_pd P z).posSemidef _)
        (ms_psd_dot (ms_Q_pd P z).posSemidef _))

/-- If `v(H) = 0` and `f(H) = 0` for `y(z) = Φ(z, s) y₀`, then `y₀ = 0`. -/
private lemma ms_sol_zero_of_end {m : ℕ} (P : StrohProfile m) (s : ℂ) {y₀ : Fin m ⊕ Fin m → ℂ}
    (hH : P.fundMat s P.H *ᵥ y₀ = 0) : y₀ = 0 := by
  obtain ⟨hmeas, M, hM, hbd⟩ := ms_ode_props P s
  obtain ⟨hyac, hyd⟩ := ms_sol_ac_deriv P s y₀
  have hy_sol : IsLinearCaratheodorySol P.H (fun u => s • (P.strohMatrix u).map Complex.ofReal)
      (fun z => P.fundMat s z *ᵥ y₀) := ⟨hyac, hyd⟩
  have h0_sol : IsLinearCaratheodorySol P.H (fun u => s • (P.strohMatrix u).map Complex.ofReal)
      (fun _ => 0) := by
    refine ⟨fun _ => ((LipschitzWith.const (0 : ℂ)).lipschitzOnWith).absolutelyContinuousOnInterval,
      ae_of_all _ fun _ _ => by simpa using hasDerivAt_const _ (0 : ℂ)⟩
  have h := isLinearCaratheodorySol_unique P.hH.le hM hmeas hbd hy_sol h0_sol
    (right_mem_Icc.2 P.hH.le) hH 0 (left_mem_Icc.2 P.hH.le)
  simpa [StrohProfile.fundMat, peanoBaker_zero] using h

/-- `D(s) = Z_dn P₁₁(H, s) - P₂₁(H, s)` is invertible for all `Re s ≥ 0`. -/
private lemma ms_D_unit {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z)
    {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (Z.map Complex.ofReal * (P.fundMat s P.H).toBlocks₁₁ -
      (P.fundMat s P.H).toBlocks₂₁).det := by
  have hZs := ((stroh_basement_impedances_existsUnique P).2.2.1 Z hZ).1
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu, hDu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set y₀ : Fin m ⊕ Fin m → ℂ := Sum.elim u 0
  set y : ℝ → Fin m ⊕ Fin m → ℂ := fun z => P.fundMat s z *ᵥ y₀
  have h0 : y 0 = y₀ := by simp [y, StrohProfile.fundMat, peanoBaker_zero]
  have hE0 : (star (y 0 ∘ Sum.inl) ⬝ᵥ (y 0 ∘ Sum.inr)).re = 0 := by
    rw [h0]
    simp [y₀]
  have hH_inl : y P.H ∘ Sum.inl = (P.fundMat s P.H).toBlocks₁₁ *ᵥ u := by
    ext i
    simp [y, y₀, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₁]
  have hH_inr : y P.H ∘ Sum.inr = (P.fundMat s P.H).toBlocks₂₁ *ᵥ u := by
    ext i
    simp [y, y₀, Matrix.mulVec, dotProduct, Matrix.toBlocks₂₁]
  have hfH : y P.H ∘ Sum.inr = Z.map Complex.ofReal *ᵥ (y P.H ∘ Sum.inl) := by
    rw [hH_inl, hH_inr, Matrix.mulVec_mulVec]
    have h1 : (Z.map Complex.ofReal * (P.fundMat s P.H).toBlocks₁₁) *ᵥ u -
        (P.fundMat s P.H).toBlocks₂₁ *ᵥ u = 0 := by
      simpa [Matrix.sub_mulVec] using hDu
    exact (sub_eq_zero.mp h1).symm
  have hEH : (star (y P.H ∘ Sum.inl) ⬝ᵥ (y P.H ∘ Sum.inr)).re ≤ 0 := by
    have := ms_energy_mono P hs y₀
    linarith
  rw [hfH, ms_re_star_dot_real] at hEH
  simp only [Function.comp_apply] at hEH
  have hre0 : (fun k => (y P.H (Sum.inl k)).re) = 0 := by
    by_contra hne
    have h1 := ms_pd_dot hZs hne
    have h2 := ms_psd_dot hZs.posSemidef (fun k => (y P.H (Sum.inl k)).im)
    rw [ms_symPart_dot] at h1 h2
    linarith
  have him0 : (fun k => (y P.H (Sum.inl k)).im) = 0 := by
    by_contra hne
    have h1 := ms_pd_dot hZs hne
    have h2 := ms_psd_dot hZs.posSemidef (fun k => (y P.H (Sum.inl k)).re)
    rw [ms_symPart_dot] at h1 h2
    linarith
  have hvH : y P.H ∘ Sum.inl = 0 := by
    ext k
    exact Complex.ext (congrFun hre0 k) (congrFun him0 k)
  have hyH : y P.H = 0 := by
    ext k; cases k with
    | inl i => exact congrFun hvH i
    | inr i =>
      have := congrFun hfH i
      simp [hvH] at this
      exact this
  have hy0 : y₀ = 0 := ms_sol_zero_of_end P s hyH
  apply hu
  ext i
  exact congrFun hy0 (Sum.inl i)

/-- Every entry of `s ↦ P.fundMat s P.H` is entire (`DifferentiableOn ℂ _ Set.univ`). -/
private lemma ms_fundMat_entire {m : ℕ} (P : StrohProfile m) (i j : Fin m ⊕ Fin m) :
    DifferentiableOn ℂ (fun s => P.fundMat s P.H i j) Set.univ := by
  obtain ⟨c₁, c₂, hc₁, hle, -, hMb⟩ := ms_M_bound P
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hle
  refine peanoBaker_differentiableOn_param P.hH.le isOpen_univ
    (A := fun s u => s • (P.strohMatrix u).map Complex.ofReal)
    (fun s _ a b => (ms_ode_props P s).1 a b)
    (fun u _ a b => by
      change DifferentiableOn ℂ (fun s => s * ((P.strohMatrix u a b : ℝ) : ℂ)) Set.univ
      exact differentiableOn_id.mul (differentiableOn_const _))
    (fun s₀ _ => ⟨1, one_pos, (‖s₀‖ + 1) * c₂, by positivity, Set.subset_univ _,
      fun s hs u _ a b => by
        show ‖s * ((P.strohMatrix u a b : ℝ) : ℂ)‖ ≤ (‖s₀‖ + 1) * c₂
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hs' : ‖s‖ ≤ ‖s₀‖ + 1 := by
          have hd : dist s s₀ < 1 := Metric.mem_ball.mp hs
          rw [dist_eq_norm] at hd
          have := norm_sub_norm_le s s₀
          linarith
        exact mul_le_mul hs' (hMb u a b) (abs_nonneg _) (by positivity)⟩)
    (right_mem_Icc.2 P.hH.le) i j

/-- Holomorphy of the mobility near the closed right half-plane. -/
private lemma ms_mobility_holo {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z) :
    ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 0 ≤ s.re} ⊆ U ∧
      ∀ i j : Fin m, DifferentiableOn ℂ (fun s => P.mobility Z s i j) U := by
  set D : ℂ → Matrix (Fin m) (Fin m) ℂ := fun s =>
    Z.map Complex.ofReal * (P.fundMat s P.H).toBlocks₁₁ - (P.fundMat s P.H).toBlocks₂₁
  set N : ℂ → Matrix (Fin m) (Fin m) ℂ := fun s =>
    (P.fundMat s P.H).toBlocks₂₂ - Z.map Complex.ofReal * (P.fundMat s P.H).toBlocks₁₂
  have hD_ent : ∀ i j : Fin m, DifferentiableOn ℂ (fun s => D s i j) Set.univ := fun i j => by
    change DifferentiableOn ℂ (fun s =>
      (∑ k, ((Z i k : ℝ) : ℂ) * P.fundMat s P.H (Sum.inl k) (Sum.inl j)) -
        P.fundMat s P.H (Sum.inr i) (Sum.inl j)) Set.univ
    refine (DifferentiableOn.fun_sum fun k _ =>
      (differentiableOn_const _).mul (ms_fundMat_entire P _ _)).sub (ms_fundMat_entire P _ _)
  have hN_ent : ∀ i j : Fin m, DifferentiableOn ℂ (fun s => N s i j) Set.univ := fun i j => by
    change DifferentiableOn ℂ (fun s =>
      P.fundMat s P.H (Sum.inr i) (Sum.inr j) -
        ∑ k, ((Z i k : ℝ) : ℂ) * P.fundMat s P.H (Sum.inl k) (Sum.inr j)) Set.univ
    refine (ms_fundMat_entire P _ _).sub
      (DifferentiableOn.fun_sum fun k _ =>
        (differentiableOn_const _).mul (ms_fundMat_entire P _ _))
  have hdet_ent_of : ∀ {M : ℂ → Matrix (Fin m) (Fin m) ℂ},
      (∀ i j, DifferentiableOn ℂ (fun s => M s i j) Set.univ) →
      DifferentiableOn ℂ (fun s => (M s).det) Set.univ := by
    intro M hM
    have hfun : (fun s => (M s).det) =
        fun s => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, M s (σ i) i := by
      funext s
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    refine DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul ?_
    have hprod : ∀ (s : Finset (Fin m)),
        DifferentiableOn ℂ (fun z => ∏ i ∈ s, M z (σ i) i) Set.univ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hM (σ a) a).mul ih
    exact hprod Finset.univ
  have hdet_ent : DifferentiableOn ℂ (fun s => (D s).det) Set.univ := hdet_ent_of hD_ent
  have hadj_ent : ∀ i j : Fin m, DifferentiableOn ℂ (fun s => (D s).adjugate i j) Set.univ := by
    intro i j
    have hfun : (fun s => (D s).adjugate i j) =
        fun s => (Matrix.updateRow (D s) j (Pi.single i 1)).det := by
      funext s; exact Matrix.adjugate_apply (D s) i j
    rw [hfun]
    refine hdet_ent_of fun a b => ?_
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]; exact differentiableOn_const _
    · simp only [Matrix.updateRow_ne ha]; exact hD_ent a b
  set U : Set ℂ := {s : ℂ | (D s).det ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun (continuousOn_univ.mp hdet_ent.continuousOn) continuous_const
  have hU_sub : {s : ℂ | 0 ≤ s.re} ⊆ U := fun s hs =>
    isUnit_iff_ne_zero.mp (ms_D_unit P hZ hs)
  refine ⟨U, hU_open, hU_sub, fun i j => ?_⟩
  have hmob : ∀ s ∈ U, P.mobility Z s i j =
      ∑ k, ((D s).det⁻¹ * (D s).adjugate i k) * N s k j := by
    intro s _
    change ((D s)⁻¹ * N s) i j = _
    rw [Matrix.mul_apply, Matrix.inv_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine (DifferentiableOn.fun_sum fun k _ => ?_).congr hmob
  refine (((hdet_ent.mono (Set.subset_univ U)).inv fun s hs => hs).mul
    ((hadj_ent i k).mono (Set.subset_univ U))).mul ((hN_ent k j).mono (Set.subset_univ U))

private lemma ms_hermPart_isHerm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (hermPart M).IsHermitian := by
  unfold hermPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
  simp

private lemma ms_hermPart_quad {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℂ) :
    star u ⬝ᵥ (hermPart M) *ᵥ u = ((star u ⬝ᵥ M *ᵥ u).re : ℂ) := by
  unfold hermPart
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  have h1 : star u ⬝ᵥ Mᴴ *ᵥ u = star (star u ⬝ᵥ M *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, Finset.mul_sum,
      star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- Strict passivity of the mobility on the closed (hence open) right half-plane. -/
private lemma ms_mobility_pos_closed {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z)
    {s : ℂ} (hs : 0 ≤ s.re) : (hermPart (P.mobility Z s)).PosDef := by
  have hZs := ((stroh_basement_impedances_existsUnique P).2.2.1 Z hZ).1
  have hDu := ms_D_unit P hZ hs
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (ms_hermPart_isHerm _) fun u hu => ?_
  rw [ms_hermPart_quad]
  have hreal_pos : 0 < (star u ⬝ᵥ P.mobility Z s *ᵥ u).re := by
    set Y := P.mobility Z s
    set y₀ : Fin m ⊕ Fin m → ℂ := Sum.elim (Y *ᵥ u) u
    set y : ℝ → Fin m ⊕ Fin m → ℂ := fun z => P.fundMat s z *ᵥ y₀
    have h0 : y 0 = y₀ := by simp [y, StrohProfile.fundMat, peanoBaker_zero]
    have hE0 : (star (y 0 ∘ Sum.inl) ⬝ᵥ (y 0 ∘ Sum.inr)).re = (star u ⬝ᵥ Y *ᵥ u).re := by
      rw [h0]
      have h1 : star (Y *ᵥ u) ⬝ᵥ u = star (star u ⬝ᵥ Y *ᵥ u) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      change (star (Y *ᵥ u) ⬝ᵥ u).re = _
      rw [h1, Complex.star_def, Complex.conj_re]
    have hH_inl : y P.H ∘ Sum.inl =
        (P.fundMat s P.H).toBlocks₁₁ *ᵥ (Y *ᵥ u) + (P.fundMat s P.H).toBlocks₁₂ *ᵥ u := by
      ext i
      simp only [Function.comp_apply, y, y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Pi.add_apply]
      rfl
    have hH_inr : y P.H ∘ Sum.inr =
        (P.fundMat s P.H).toBlocks₂₁ *ᵥ (Y *ᵥ u) + (P.fundMat s P.H).toBlocks₂₂ *ᵥ u := by
      ext i
      simp only [Function.comp_apply, y, y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Pi.add_apply]
      rfl
    have hDY : (Z.map Complex.ofReal * (P.fundMat s P.H).toBlocks₁₁ -
        (P.fundMat s P.H).toBlocks₂₁) * Y =
        (P.fundMat s P.H).toBlocks₂₂ - Z.map Complex.ofReal * (P.fundMat s P.H).toBlocks₁₂ := by
      change _ * ((_ )⁻¹ * _) = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mul]
    have hfH : y P.H ∘ Sum.inr = Z.map Complex.ofReal *ᵥ (y P.H ∘ Sum.inl) := by
      rw [hH_inl, hH_inr, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 := congrArg (fun M => M *ᵥ u) hDY
      simp only [Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mul_assoc] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mul_assoc] at hi ⊢
      linear_combination -hi
    have hmono : (star (y P.H ∘ Sum.inl) ⬝ᵥ (y P.H ∘ Sum.inr)).re ≤ (star u ⬝ᵥ Y *ᵥ u).re := by
      rw [← hE0]; exact ms_energy_mono P hs y₀
    rw [hfH, ms_re_star_dot_real] at hmono
    simp only [Function.comp_apply] at hmono
    have hv_ne : y P.H ∘ Sum.inl ≠ 0 := by
      intro hv0
      have hyH : y P.H = 0 := by
        ext k; cases k with
        | inl i => exact congrFun hv0 i
        | inr i =>
          have := congrFun hfH i
          simp [hv0] at this
          exact this
      have hy0 := ms_sol_zero_of_end P s hyH
      apply hu
      ext i
      exact congrFun hy0 (Sum.inr i)
    by_cases hre : (fun k => (y P.H (Sum.inl k)).re) = 0
    · have him : (fun k => (y P.H (Sum.inl k)).im) ≠ 0 := by
        intro him0
        apply hv_ne; ext k
        exact Complex.ext (congrFun hre k) (congrFun him0 k)
      have h1 := ms_pd_dot hZs him
      have h2 := ms_psd_dot hZs.posSemidef (fun k => (y P.H (Sum.inl k)).re)
      rw [ms_symPart_dot] at h1 h2
      linarith
    · have h1 := ms_pd_dot hZs hre
      have h2 := ms_psd_dot hZs.posSemidef (fun k => (y P.H (Sum.inl k)).im)
      rw [ms_symPart_dot] at h1 h2
      linarith
  exact_mod_cast hreal_pos

/-- Strict passivity of the mobility on the open right half-plane. -/
private lemma ms_mobility_pos {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z)
    (s : ℂ) (hs : 0 < s.re) : (hermPart (P.mobility Z s)).PosDef :=
  ms_mobility_pos_closed P hZ hs.le

/-- Reciprocity `Y(s, -p) = Y(s, p)ᵀ`. -/
private lemma ms_mobility_recip {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z)
    (s : ℂ) (hs : 0 ≤ s.re) : P.negSlowness.mobility Zᵀ s = (P.mobility Z s)ᵀ := by
  have hZneg := ms_neg_impedance P hZ
  have hDp := ms_D_unit P hZ hs
  have hDm := ms_D_unit P.negSlowness hZneg hs
  set K : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  have hMK : ∀ z : ℝ, ((P.strohMatrix z).map Complex.ofReal)ᵀ * K +
      K * (P.negSlowness.strohMatrix z).map Complex.ofReal = 0 := by
    intro z
    have hreal : (P.strohMatrix z)ᵀ *
        (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) +
        (Matrix.fromBlocks 0 1 (-1) 0) * P.negSlowness.strohMatrix z = 0 := by
      unfold StrohProfile.strohMatrix
      rw [ms_neg_S, ms_neg_B, ms_neg_A, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
        Matrix.transpose_neg, Matrix.transpose_transpose, ms_S_symm, ms_A_symm,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      simp [Matrix.transpose_neg]
    ext i j
    have hreal_ij := congrFun (congrFun hreal i) j
    have hc := congrArg Complex.ofReal hreal_ij
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_zero] at hc ⊢
    convert hc using 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      cases k <;> cases j <;> simp [K, Matrix.one_apply] <;> split_ifs <;> simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      cases i <;> cases k <;> simp [K, Matrix.one_apply] <;> split_ifs <;> simp
  obtain ⟨hmeas1, M1, hM1, hbd1⟩ := ms_ode_props P s
  obtain ⟨hmeas2, M2, hM2, hbd2⟩ := ms_ode_props P.negSlowness s
  obtain ⟨-, -, hPac1, hPd1⟩ := peanoBaker_solves_ode P.hH.le hM1 hmeas1 hbd1
  obtain ⟨-, -, hPac2, hPd2⟩ := peanoBaker_solves_ode P.hH.le hM2 hmeas2 hbd2
  have hPhiK : (P.fundMat s P.H)ᵀ * K * P.negSlowness.fundMat s P.H = K := by
    ext i j
    set g : ℝ → ℂ := fun z => ((P.fundMat s z)ᵀ * K * P.negSlowness.fundMat s z) i j
    have hg0 : g 0 = K i j := by
      simp [g, StrohProfile.fundMat, peanoBaker_zero]
    have hgac : AbsolutelyContinuousOnInterval g 0 P.H := by
      change AbsolutelyContinuousOnInterval
        (fun z => ∑ a, (∑ b, P.fundMat s z b i * K b a) * P.negSlowness.fundMat s z a j) 0 P.H
      refine ms_ac_sum _ fun a _ => ms_ac_mul_c (ms_ac_sum _ fun b _ => ?_) (hPac2 a j)
      have h := (hPac1 b i).const_smul (K b a)
      simpa only [StrohProfile.fundMat, smul_eq_mul, mul_comm (K b a)] using h
    have hgd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) P.H), HasDerivAt g 0 z := by
      filter_upwards [hPd1, hPd2] with z hz1 hz2
      have hder : HasDerivAt g
          (((s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)ᵀ * K *
              P.negSlowness.fundMat s z +
            (P.fundMat s z)ᵀ * K *
              (s • (P.negSlowness.strohMatrix z).map Complex.ofReal *
                P.negSlowness.fundMat s z)) i j) z := by
        change HasDerivAt
          (fun t => ∑ a, (∑ b, P.fundMat s t b i * K b a) * P.negSlowness.fundMat s t a j) _ z
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
          (HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
            (hz1 b i).mul_const (K b a)).mul (hz2 a j)).congr_deriv ?_
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
        rfl
      have hzero : (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)ᵀ * K *
            P.negSlowness.fundMat s z +
          (P.fundMat s z)ᵀ * K *
            (s • (P.negSlowness.strohMatrix z).map Complex.ofReal *
              P.negSlowness.fundMat s z) = 0 := by
        have h1 : (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)ᵀ * K *
              P.negSlowness.fundMat s z =
            s • ((P.fundMat s z)ᵀ * ((P.strohMatrix z).map Complex.ofReal)ᵀ * K *
              P.negSlowness.fundMat s z) := by
          rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.transpose_mul]
        have h2 : (P.fundMat s z)ᵀ * K *
              (s • (P.negSlowness.strohMatrix z).map Complex.ofReal *
                P.negSlowness.fundMat s z) =
            s • ((P.fundMat s z)ᵀ * K * ((P.negSlowness.strohMatrix z).map Complex.ofReal *
              P.negSlowness.fundMat s z)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
        rw [h1, h2, ← smul_add]
        have hmid : (P.fundMat s z)ᵀ * ((P.strohMatrix z).map Complex.ofReal)ᵀ * K *
              P.negSlowness.fundMat s z +
            (P.fundMat s z)ᵀ * K * ((P.negSlowness.strohMatrix z).map Complex.ofReal *
              P.negSlowness.fundMat s z) =
            (P.fundMat s z)ᵀ *
              (((P.strohMatrix z).map Complex.ofReal)ᵀ * K +
                K * (P.negSlowness.strohMatrix z).map Complex.ofReal) *
              P.negSlowness.fundMat s z := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        rw [hmid, hMK z, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      rw [hzero, Matrix.zero_apply] at hder
      exact hder
    have heq := ms_ac_eq_of_ae_deriv_zero P.hH.le hgac hgd
    simpa [g, hg0] using heq
  -- Multiply `(Φ₊)ᵀ K Φ₋ = K` on the left by `[Y₊ᵀ, 1]` and right by `[Y₋; 1]`
  set Yp := P.mobility Z s
  set Ym := P.negSlowness.mobility Zᵀ s
  set Φp := P.fundMat s P.H
  set Φm := P.negSlowness.fundMat s P.H
  have hDpY : (Z.map Complex.ofReal * Φp.toBlocks₁₁ - Φp.toBlocks₂₁) * Yp =
      Φp.toBlocks₂₂ - Z.map Complex.ofReal * Φp.toBlocks₁₂ := by
    change _ * ((_)⁻¹ * _) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDp, Matrix.one_mul]
  have hDmY : (Zᵀ.map Complex.ofReal * Φm.toBlocks₁₁ - Φm.toBlocks₂₁) * Ym =
      Φm.toBlocks₂₂ - Zᵀ.map Complex.ofReal * Φm.toBlocks₁₂ := by
    have hDm' : IsUnit (Zᵀ.map Complex.ofReal * Φm.toBlocks₁₁ - Φm.toBlocks₂₁).det := hDm
    have hYm_def : Ym = (Zᵀ.map Complex.ofReal * Φm.toBlocks₁₁ - Φm.toBlocks₂₁)⁻¹ *
        (Φm.toBlocks₂₂ - Zᵀ.map Complex.ofReal * Φm.toBlocks₁₂) := rfl
    rw [hYm_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDm', Matrix.one_mul]
  set Vp := Φp.toBlocks₁₁ * Yp + Φp.toBlocks₁₂
  set Fp := Φp.toBlocks₂₁ * Yp + Φp.toBlocks₂₂
  set Vm := Φm.toBlocks₁₁ * Ym + Φm.toBlocks₁₂
  set Fm := Φm.toBlocks₂₁ * Ym + Φm.toBlocks₂₂
  have hFp : Fp = Z.map Complex.ofReal * Vp := by
    simp only [Fp, Vp, Matrix.mul_add, ← Matrix.mul_assoc]
    have h1 : Z.map Complex.ofReal * Φp.toBlocks₁₁ * Yp - Φp.toBlocks₂₁ * Yp =
        Φp.toBlocks₂₂ - Z.map Complex.ofReal * Φp.toBlocks₁₂ := by
      simpa [Matrix.sub_mul] using hDpY
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linear_combination -hij
  have hFm : Fm = (Z.map Complex.ofReal)ᵀ * Vm := by
    have hZt : Zᵀ.map Complex.ofReal = (Z.map Complex.ofReal)ᵀ := by ext i j; rfl
    rw [hZt] at hDmY
    simp only [Fm, Vm, Matrix.mul_add, ← Matrix.mul_assoc]
    have h1 : (Z.map Complex.ofReal)ᵀ * Φm.toBlocks₁₁ * Ym - Φm.toBlocks₂₁ * Ym =
        Φm.toBlocks₂₂ - (Z.map Complex.ofReal)ᵀ * Φm.toBlocks₁₂ := by
      simpa [Matrix.sub_mul] using hDmY
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linear_combination -hij
  -- Evaluate block-by-block: `(Φp * [Yp; 1])ᵀ * K * (Φm * [Ym; 1]) = [Ypᵀ, 1] * K * [Ym; 1]`
  set Lp : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks Yp 0 1 0
  set Rm : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks Ym 0 1 0
  have hprod : (Φp * Lp)ᵀ * K * (Φm * Rm) = Lpᵀ * K * Rm := by
    rw [Matrix.transpose_mul]
    calc Lpᵀ * Φpᵀ * K * (Φm * Rm) = Lpᵀ * (Φpᵀ * K * Φm) * Rm := by
          simp only [Matrix.mul_assoc]
      _ = Lpᵀ * K * Rm := by rw [hPhiK]
  have hΦpLp : Φp * Lp = Matrix.fromBlocks Vp 0 Fp 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Φp]
    simp [Lp, Vp, Fp, Matrix.fromBlocks_multiply]
  have hΦmRm : Φm * Rm = Matrix.fromBlocks Vm 0 Fm 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Φm]
    simp [Rm, Vm, Fm, Matrix.fromBlocks_multiply]
  rw [hΦpLp, hΦmRm] at hprod
  have htop := congrArg Matrix.toBlocks₁₁ hprod
  simp only [Lp, Rm, K, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add] at htop
  rw [hFp, hFm, Matrix.transpose_mul, Matrix.mul_assoc, neg_add_cancel] at htop
  ext i j
  have hij := congrFun (congrFun htop i) j
  simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.neg_apply] at hij
  linear_combination hij

/-- The pointwise identity on the imaginary axis. -/
private lemma ms_pointwise {m : ℕ} (P : StrohProfile m) {Z_dn Z_up : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    (hZup : IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up) (ω : ℝ) :
    P.ampMatrix Z_dn Z_up ω * hermPart (Z_dn.map Complex.ofReal)⁻¹
        * (P.ampMatrix Z_dn Z_up ω)ᴴ =
      hermPart (P.mobility Z_dn (-Complex.I * (ω : ℂ))) := by
  set s : ℂ := -Complex.I * (ω : ℂ)
  have hs0 : s.re = 0 := by simp [s]
  have hDu := ms_D_unit P hZdn (le_of_eq hs0.symm)
  have hZdn_u := ((stroh_basement_impedances_existsUnique P).2.2.1 Z_dn hZdn).2
  have hZdn_s := ((stroh_basement_impedances_existsUnique P).2.2.1 Z_dn hZdn).1
  have hZup_s := ((stroh_basement_impedances_existsUnique P).2.2.2 Z_up hZup).1
  have hZsum_s : (symPart (Z_dn + Z_up)).PosDef := by
    have h1 : symPart (Z_dn + Z_up) = symPart Z_dn + symPart Z_up := by
      unfold symPart; rw [Matrix.transpose_add, ← smul_add]; congr 1; abel
    rw [h1]
    exact hZdn_s.add hZup_s
  have hZsum_u : IsUnit (Z_dn + Z_up).det := ms_det_of_symPart hZsum_s
  set Zc : Matrix (Fin m) (Fin m) ℂ := Z_dn.map Complex.ofReal
  set Zsumc : Matrix (Fin m) (Fin m) ℂ := (Z_dn + Z_up).map Complex.ofReal
  have hZc_u : IsUnit Zc.det := by
    have hdet : Zc.det = ((Z_dn.det : ℝ) : ℂ) := by
      simpa [Zc] using (RingHom.map_det (algebraMap ℝ ℂ) Z_dn).symm
    rw [hdet, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hZdn_u)
  have hZsumc_u : IsUnit Zsumc.det := by
    have hdet : Zsumc.det = (((Z_dn + Z_up).det : ℝ) : ℂ) := by
      simpa [Zsumc] using (RingHom.map_det (algebraMap ℝ ℂ) (Z_dn + Z_up)).symm
    rw [hdet, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hZsum_u)
  set Φ := P.fundMat s P.H
  set D : Matrix (Fin m) (Fin m) ℂ := Zc * Φ.toBlocks₁₁ - Φ.toBlocks₂₁
  set N : Matrix (Fin m) (Fin m) ℂ := Φ.toBlocks₂₂ - Zc * Φ.toBlocks₁₂
  -- Simplify `ampMatrix = D⁻¹ * Zc`
  have hamp : P.ampMatrix Z_dn Z_up ω = D⁻¹ * Zc := by
    unfold StrohProfile.ampMatrix StrohProfile.surfaceTransfer bareRockTransfer
    have hsum_eq : Z_dn.map Complex.ofReal + Z_up.map Complex.ofReal = Zsumc := by
      ext i j; simp [Zsumc]
    have hbare_inv : (Zc⁻¹ * Zsumc)⁻¹ = Zsumc⁻¹ * Zc := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hZc_u]
    change (D⁻¹ * (Z_dn.map Complex.ofReal + Z_up.map Complex.ofReal)) * (Zc⁻¹ * Zsumc)⁻¹ = _
    rw [hsum_eq, hbare_inv, Matrix.mul_assoc, ← Matrix.mul_assoc Zsumc,
      Matrix.mul_nonsing_inv _ hZsumc_u, Matrix.one_mul]
  -- Simplify `Zc * hermPart (Zc⁻¹) * Zcᴴ = hermPart Zc`
  have hZherm : Zc * hermPart (Zc⁻¹) * Zcᴴ = hermPart Zc := by
    unfold hermPart
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_nonsing_inv _ hZc_u, Matrix.one_mul, Matrix.conjTranspose_nonsing_inv,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by
        rw [Matrix.det_conjTranspose]; exact hZc_u.star), Matrix.mul_one, add_comm]
  -- Prove `Φᴴ * J * Φ = J` at `s = -I * ω`, hence `Φ * J * Φᴴ = J`
  set Jc : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 1 0
  have hJsq : Jc * Jc = 1 := by rw [Matrix.fromBlocks_multiply]; simp
  have hJhc : Jcᴴ = Jc := by ext i j; cases i <;> cases j <;> simp [Jc, Matrix.one_apply, eq_comm]
  obtain ⟨hmeas, M, hM, hbd⟩ := ms_ode_props P s
  obtain ⟨-, -, hPac, hPd⟩ := peanoBaker_solves_ode P.hH.le hM hmeas hbd
  have hPhiJ : Φᴴ * Jc * Φ = Jc := by
    ext i j
    set g : ℝ → ℂ := fun z => ((P.fundMat s z)ᴴ * Jc * P.fundMat s z) i j
    have hg0 : g 0 = Jc i j := by simp [g, StrohProfile.fundMat, peanoBaker_zero]
    have hgac : AbsolutelyContinuousOnInterval g 0 P.H := by
      change AbsolutelyContinuousOnInterval
        (fun z => ∑ a, (∑ b, star (P.fundMat s z b i) * Jc b a) * P.fundMat s z a j) 0 P.H
      refine ms_ac_sum _ fun a _ => ms_ac_mul_c (ms_ac_sum _ fun b _ => ?_) (hPac a j)
      have h := (ms_ac_conj (hPac b i)).const_smul (Jc b a)
      simpa only [StrohProfile.fundMat, smul_eq_mul, mul_comm (Jc b a)] using h
    have hgd : ∀ᵐ z ∂volume.restrict (Icc (0 : ℝ) P.H), HasDerivAt g 0 z := by
      filter_upwards [hPd] with z hz
      have hJcM : Jc * (P.strohMatrix z).map Complex.ofReal =
          -((P.energyMatrix z).map Complex.ofReal) := by
        ext a b
        have hc := congrArg Complex.ofReal (congrFun (congrFun (ms_J_mul_M P z) a) b)
        simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_neg] at hc ⊢
        convert hc using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        cases a <;> cases k <;> simp [Jc, Matrix.one_apply] <;> split_ifs <;> simp
      have hQhc : ((P.energyMatrix z).map Complex.ofReal)ᴴ = (P.energyMatrix z).map Complex.ofReal := by
        ext a b
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
        exact congrArg Complex.ofReal (congrFun (congrFun (ms_Q_symm P z) a) b)
      have hder : HasDerivAt g
          (((s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)ᴴ * Jc * P.fundMat s z +
            (P.fundMat s z)ᴴ * Jc *
              (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)) i j) z := by
        change HasDerivAt
          (fun t => ∑ a, (∑ b, star (P.fundMat s t b i) * Jc b a) * P.fundMat s t a j) _ z
        refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
          (HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
            (ms_hasDerivAt_conj (hz b i)).mul_const (Jc b a)).mul (hz a j)).congr_deriv ?_
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
        rfl
      have hzero : (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)ᴴ * Jc * P.fundMat s z +
          (P.fundMat s z)ᴴ * Jc *
            (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z) = 0 := by
        have hMhcJ : ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jc =
            -((P.energyMatrix z).map Complex.ofReal) := by
          calc ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jc
              = ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jcᴴ := by rw [hJhc]
            _ = (Jc * (P.strohMatrix z).map Complex.ofReal)ᴴ := (Matrix.conjTranspose_mul _ _).symm
            _ = (-((P.energyMatrix z).map Complex.ofReal))ᴴ := by rw [hJcM]
            _ = -((P.energyMatrix z).map Complex.ofReal) := by rw [Matrix.conjTranspose_neg, hQhc]
        have hss : star s + s = 0 := by
          rw [Complex.star_def, add_comm, Complex.add_conj, hs0]; simp
        have h1 : (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z)ᴴ * Jc * P.fundMat s z =
            star s • (-((P.fundMat s z)ᴴ * (P.energyMatrix z).map Complex.ofReal * P.fundMat s z)) := by
          rw [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.conjTranspose_mul]
          congr 1
          calc (P.fundMat s z)ᴴ * ((P.strohMatrix z).map Complex.ofReal)ᴴ * Jc * P.fundMat s z
              = (P.fundMat s z)ᴴ * (((P.strohMatrix z).map Complex.ofReal)ᴴ * Jc) * P.fundMat s z := by
                simp only [Matrix.mul_assoc]
            _ = -((P.fundMat s z)ᴴ * (P.energyMatrix z).map Complex.ofReal * P.fundMat s z) := by
                rw [hMhcJ]; simp
        have h2 : (P.fundMat s z)ᴴ * Jc *
              (s • (P.strohMatrix z).map Complex.ofReal * P.fundMat s z) =
            s • (-((P.fundMat s z)ᴴ * (P.energyMatrix z).map Complex.ofReal * P.fundMat s z)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
          congr 1
          calc (P.fundMat s z)ᴴ * Jc * ((P.strohMatrix z).map Complex.ofReal * P.fundMat s z)
              = (P.fundMat s z)ᴴ * (Jc * (P.strohMatrix z).map Complex.ofReal) * P.fundMat s z := by
                simp only [Matrix.mul_assoc]
            _ = -((P.fundMat s z)ᴴ * (P.energyMatrix z).map Complex.ofReal * P.fundMat s z) := by
                rw [hJcM]; simp
        rw [h1, h2, ← add_smul, hss, zero_smul]
      rw [hzero, Matrix.zero_apply] at hder
      exact hder
    have heq := ms_ac_eq_of_ae_deriv_zero P.hH.le hgac hgd
    simpa [g, hg0] using heq
  have hPhiJ' : Φ * Jc * Φᴴ = Jc := by
    have hleft : (Jc * Φᴴ * Jc) * Φ = 1 := by
      calc Jc * Φᴴ * Jc * Φ = Jc * (Φᴴ * Jc * Φ) := by simp only [Matrix.mul_assoc]
        _ = Jc * Jc := by rw [hPhiJ]
        _ = 1 := hJsq
    have hdetu : IsUnit Φ.det := by
      have hd := congrArg Matrix.det hleft
      rw [Matrix.det_mul, Matrix.det_one] at hd
      exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
    have hinv : Jc * Φᴴ * Jc = Φ⁻¹ := by
      calc Jc * Φᴴ * Jc = (Jc * Φᴴ * Jc) * (Φ * Φ⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdetu, Matrix.mul_one]
        _ = ((Jc * Φᴴ * Jc) * Φ) * Φ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Φ⁻¹ := by rw [hleft, Matrix.one_mul]
    have hright : Φ * (Jc * Φᴴ * Jc) = 1 := by
      rw [hinv, Matrix.mul_nonsing_inv _ hdetu]
    calc Φ * Jc * Φᴴ = (Φ * (Jc * Φᴴ * Jc)) * Jc := by simp only [Matrix.mul_assoc, hJsq, Matrix.mul_one]
      _ = Jc := by rw [hright, Matrix.one_mul]
  -- Apply `L = [[Zc, -1], [0, 0]]` on left and `Lᴴ` on right to `Φ * Jc * Φᴴ = Jc`
  set L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks Zc (-1) 0 0
  have hLΦ : L * Φ = Matrix.fromBlocks D (-N) 0 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Φ]
    simp [L, D, N, Matrix.fromBlocks_multiply, sub_eq_add_neg]
  have hDN : D * Nᴴ + N * Dᴴ = Zc + Zcᴴ := by
    have h1 : (L * Φ) * Jc * (L * Φ)ᴴ = L * Jc * Lᴴ := by
      rw [Matrix.conjTranspose_mul]
      calc L * Φ * Jc * (Φᴴ * Lᴴ) = L * (Φ * Jc * Φᴴ) * Lᴴ := by simp only [Matrix.mul_assoc]
        _ = L * Jc * Lᴴ := by rw [hPhiJ']
    rw [hLΦ] at h1
    have htop := congrArg Matrix.toBlocks₁₁ h1
    simp only [L, Jc, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add] at htop
    ext i j
    have hij := congrFun (congrFun htop i) j
    simp only [Matrix.add_apply, Matrix.neg_apply] at hij ⊢
    linear_combination -hij
  -- Conclude: `D⁻¹ * hermPart Zc * (D⁻¹)ᴴ = hermPart (D⁻¹ * N)`
  rw [hamp, Matrix.conjTranspose_mul]
  have hassoc : D⁻¹ * Zc * hermPart Zc⁻¹ * (Zcᴴ * (D⁻¹)ᴴ) =
      D⁻¹ * (Zc * hermPart Zc⁻¹ * Zcᴴ) * (D⁻¹)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hZherm]
  change D⁻¹ * hermPart Zc * (D⁻¹)ᴴ = hermPart (D⁻¹ * N)
  unfold hermPart
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hDhu : IsUnit Dᴴ.det := by rw [Matrix.det_conjTranspose]; exact hDu.star
  calc D⁻¹ * (Zc + Zcᴴ) * (D⁻¹)ᴴ
      = D⁻¹ * (D * Nᴴ + N * Dᴴ) * (D⁻¹)ᴴ := by rw [← hDN]
    _ = (D⁻¹ * D * Nᴴ) * (D⁻¹)ᴴ + D⁻¹ * N * (Dᴴ * (D⁻¹)ᴴ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Nᴴ * (D⁻¹)ᴴ + D⁻¹ * N := by
        rw [Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul, Matrix.conjTranspose_nonsing_inv,
          Matrix.mul_nonsing_inv _ hDhu, Matrix.mul_one]
    _ = D⁻¹ * N + (D⁻¹ * N)ᴴ := by
        rw [Matrix.conjTranspose_mul, add_comm]

/-- Uniform bound on `(uᴴ Y(η) u).re` for `η ≥ 1`, giving vanishing linear growth slope. -/
private lemma ms_real_mobility_bound {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z)
    (u : Fin m → ℂ) :
    ∃ K₀ : ℝ, ∀ η : ℝ, 1 ≤ η → (star u ⬝ᵥ P.mobility Z (η : ℂ) *ᵥ u).re ≤ K₀ := by
  obtain ⟨c₁, c₂, hc₁, hle, hQ, hMb⟩ := ms_M_bound P
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hle
  have hZs := ((stroh_basement_impedances_existsUnique P).2.2.1 Z hZ).1
  set U2 : ℝ := ∑ k : Fin m, ‖u k‖ ^ 2
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  set C₁ : ℝ := 1 + P.H⁻¹ + (2 * (m : ℝ) * c₂)
  have hC₁ : 0 < C₁ := by
    have : 0 ≤ 2 * (m : ℝ) * c₂ := by positivity
    have : 0 < P.H⁻¹ := inv_pos.mpr P.hH
    linarith
  refine ⟨C₁ ^ 2 * U2 / (2 * c₁), fun η hη1 => ?_⟩
  have hη : 0 < η := lt_of_lt_of_le one_pos hη1
  have hDu := ms_D_unit P hZ (show 0 ≤ (η : ℂ).re by simp [hη.le])
  set Y := P.mobility Z (η : ℂ)
  set y₀ : Fin m ⊕ Fin m → ℂ := Sum.elim (Y *ᵥ u) u
  set y : ℝ → Fin m ⊕ Fin m → ℂ := fun z => P.fundMat (η : ℂ) z *ᵥ y₀
  set E : ℝ → ℝ := fun z => (star (y z ∘ Sum.inl) ⬝ᵥ (y z ∘ Sum.inr)).re
  set ψ : ℝ → ℝ := fun z => Real.exp (-η * z) * (1 - z / P.H)
  set K : ℝ := C₁ ^ 2 * U2 / (4 * c₁)
  set h : ℝ → ℝ := fun z =>
    ψ z * (star u ⬝ᵥ (y z ∘ Sum.inl)).re - (1 / 2 : ℝ) * E z + K * (1 - Real.exp (-2 * η * z))
  obtain ⟨hyac, hyd⟩ := ms_sol_ac_deriv P (η : ℂ) y₀
  obtain ⟨hEac, hEd⟩ := ms_energy_deriv P (η : ℂ) y₀
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 P.H := by
    have hd : ContDiffOn ℝ 1 ψ (uIcc (0 : ℝ) P.H) := by
      have : ContDiff ℝ 1 ψ := by
        unfold ψ
        fun_prop
      exact this.contDiffOn
    exact hd.absolutelyContinuousOnInterval
  have hexp_ac : AbsolutelyContinuousOnInterval (fun z => K * (1 - Real.exp (-2 * η * z))) 0 P.H := by
    have hd : ContDiffOn ℝ 1 (fun z => K * (1 - Real.exp (-2 * η * z))) (uIcc (0 : ℝ) P.H) := by
      have : ContDiff ℝ 1 (fun z => K * (1 - Real.exp (-2 * η * z))) := by fun_prop
      exact this.contDiffOn
    exact hd.absolutelyContinuousOnInterval
  have huv_ac : AbsolutelyContinuousOnInterval (fun z => (star u ⬝ᵥ (y z ∘ Sum.inl)).re) 0 P.H := by
    refine ms_ac_re (ms_ac_sum _ fun k _ => ?_)
    have h1 := (hyac (Sum.inl k)).const_smul (star (u k))
    simpa only [Function.comp_apply, Pi.star_apply, smul_eq_mul] using h1
  have hh_ac : AbsolutelyContinuousOnInterval h 0 P.H :=
    ((hψ_ac.mul huv_ac).sub (hEac.const_mul (1 / 2 : ℝ))).add hexp_ac
  have hh_le : h 0 ≤ h P.H := by
    refine ms_ac_le_of_ae_deriv_nonneg P.hH.le hh_ac ?_
    filter_upwards [hyd, hEd, ae_restrict_mem measurableSet_Icc] with z hzy hze hzIcc
    set ψ' : ℝ := Real.exp (-η * z) * (-η * (1 - z / P.H) - P.H⁻¹)
    have hψd : HasDerivAt ψ ψ' z := by
      have h1 : HasDerivAt (fun t => Real.exp (-η * t)) (Real.exp (-η * z) * (-η)) z := by
        simpa using ((hasDerivAt_id z).const_mul (-η)).exp
      have h2 : HasDerivAt (fun t => 1 - t / P.H) (-(P.H⁻¹)) z := by
        have := ((hasDerivAt_id z).div_const P.H).const_sub (1 : ℝ)
        simpa [one_div] using this
      convert h1.mul h2 using 1
      simp only [ψ']; ring
    have huvd : HasDerivAt (fun t => (star u ⬝ᵥ (y t ∘ Sum.inl)).re)
        (star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) (Sum.inl k))).re z := by
      have h1 : HasDerivAt (fun t => ∑ k : Fin m, star (u k) * y t (Sum.inl k))
          (∑ k : Fin m, star (u k) *
            (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) (Sum.inl k)) z :=
        HasDerivAt.fun_sum fun k _ => (hzy (Sum.inl k)).const_mul (star (u k))
      exact ms_hasDerivAt_re h1
    have hexpd : HasDerivAt (fun t => K * (1 - Real.exp (-2 * η * t)))
        (2 * η * K * Real.exp (-2 * η * z)) z := by
      have h1 : HasDerivAt (fun t => Real.exp (-2 * η * t)) (Real.exp (-2 * η * z) * (-2 * η)) z := by
        simpa using ((hasDerivAt_id z).const_mul (-2 * η)).exp
      convert (h1.const_sub 1).const_mul K using 1
      ring
    set d : ℝ := ψ' * (star u ⬝ᵥ (y z ∘ Sum.inl)).re +
      ψ z * (star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z) (Sum.inl k))).re -
      (1 / 2 : ℝ) * (-(η : ℂ).re * (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z).re) +
      2 * η * K * Real.exp (-2 * η * z)
    refine ⟨d, ((hψd.mul huvd).sub (hze.const_mul (1 / 2 : ℝ))).add hexpd, ?_⟩
    -- Lower bound the dissipation term by `(1/2) * c₁ * η * Y2`
    set Y2 : ℝ := ∑ k : Fin m ⊕ Fin m, ‖y z k‖ ^ 2
    have hY2 : 0 ≤ Y2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hQ_lb : c₁ * Y2 ≤ (star (y z) ⬝ᵥ ((P.energyMatrix z).map Complex.ofReal) *ᵥ y z).re := by
      rw [ms_re_star_dot_real]
      have h1 := ms_psd_dot (hQ z).1 (fun k => (y z k).re)
      have h2 := ms_psd_dot (hQ z).1 (fun k => (y z k).im)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at h1 h2
      have hsum : (fun k => (y z k).re) ⬝ᵥ (fun k => (y z k).re) +
          (fun k => (y z k).im) ⬝ᵥ (fun k => (y z k).im) = Y2 := by
        simp only [Y2, dotProduct, ← Finset.sum_add_distrib, Complex.sq_norm, Complex.normSq_apply]
      rw [← hsum]
      nlinarith
    -- Upper bound `|ψ'| ≤ (η + H⁻¹) e^{-ηz}` and `|ψ| ≤ e^{-ηz}` on `[0, H]`
    have hHinv : 0 < P.H⁻¹ := inv_pos.mpr P.hH
    have h1z : 0 ≤ 1 - z / P.H := sub_nonneg.mpr ((div_le_one P.hH).mpr hzIcc.2)
    have h1z1 : 1 - z / P.H ≤ 1 := by
      have : 0 ≤ z / P.H := div_nonneg hzIcc.1 P.hH.le
      linarith
    have hψ_abs : |ψ z| ≤ Real.exp (-η * z) := by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1z)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le h1z1
    have hψ'_abs : |ψ'| ≤ (η + P.H⁻¹) * Real.exp (-η * z) := by
      have hpos : 0 ≤ Real.exp (-η * z) * (η * (1 - z / P.H) + P.H⁻¹) :=
        mul_nonneg (Real.exp_pos _).le (by nlinarith)
      rw [show ψ' = -(Real.exp (-η * z) * (η * (1 - z / P.H) + P.H⁻¹)) by simp only [ψ']; ring,
        abs_neg, abs_of_nonneg hpos]
      have hstep : η * (1 - z / P.H) ≤ η := mul_le_of_le_one_right hη.le h1z1
      nlinarith [Real.exp_pos (-η * z), hstep]
    -- Cauchy-Schwarz bounds on the two inner products
    have hcs1 : |(star u ⬝ᵥ (y z ∘ Sum.inl)).re| ≤ Real.sqrt U2 * Real.sqrt Y2 := by
      have h1 : |(star u ⬝ᵥ (y z ∘ Sum.inl)).re| ≤ ‖star u ⬝ᵥ (y z ∘ Sum.inl)‖ :=
        Complex.abs_re_le_norm _
      have h2 : ‖star u ⬝ᵥ (y z ∘ Sum.inl)‖ ≤ ∑ k : Fin m, ‖u k‖ * ‖y z (Sum.inl k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        simp
      have h3 : (∑ k : Fin m, ‖u k‖ * ‖y z (Sum.inl k)‖) ^ 2 ≤ U2 * Y2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun k => ‖u k‖) (fun k => ‖y z (Sum.inl k)‖)
        have hsub : ∑ k : Fin m, ‖y z (Sum.inl k)‖ ^ 2 ≤ Y2 := by
          simp only [Y2, Fintype.sum_sum_type]
          have hnn : 0 ≤ ∑ k : Fin m, ‖y z (Sum.inr k)‖ ^ 2 :=
            Finset.sum_nonneg fun k _ => sq_nonneg ‖y z (Sum.inr k)‖
          linarith
        exact hcs.trans (mul_le_mul_of_nonneg_left hsub hU2)
      have h4 : ∑ k : Fin m, ‖u k‖ * ‖y z (Sum.inl k)‖ ≤ Real.sqrt U2 * Real.sqrt Y2 := by
        rw [← Real.sqrt_mul hU2]
        exact Real.le_sqrt_of_sq_le h3
      exact h1.trans (h2.trans h4)
    have hcs2 : |(star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
          (Sum.inl k))).re| ≤ η * (2 * (m : ℝ) * c₂) * (Real.sqrt U2 * Real.sqrt Y2) := by
      have h1 : |(star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
            (Sum.inl k))).re| ≤
          ‖star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
            (Sum.inl k))‖ := Complex.abs_re_le_norm _
      have hrow : ∀ k : Fin m, ‖(((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
            (Sum.inl k)‖ ≤ η * c₂ * ∑ j : Fin m ⊕ Fin m, ‖y z j‖ := by
        intro k
        show ‖∑ j, ((η : ℂ) * ((P.strohMatrix z (Sum.inl k) j : ℝ) : ℂ)) * y z j‖ ≤ _
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hη.le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hMb z (Sum.inl k) j) hη.le) (norm_nonneg _)
      have hY1 : ∑ j : Fin m ⊕ Fin m, ‖y z j‖ ≤ Real.sqrt (2 * (m : ℝ)) * Real.sqrt Y2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m ⊕ Fin m))
          (fun _ => (1 : ℝ)) (fun j => ‖y z j‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add] at hcs
        rw [← two_mul] at hcs
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
        exact Real.le_sqrt_of_sq_le hcs
      have hU1 : ∑ k : Fin m, ‖u k‖ ≤ Real.sqrt (m : ℝ) * Real.sqrt U2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ => (1 : ℝ)) (fun k => ‖u k‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs
        rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
        exact Real.le_sqrt_of_sq_le hcs
      have hprod_sqrt : Real.sqrt (m : ℝ) * Real.sqrt (2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [← Real.sqrt_mul hm0]
        have hsq : (m : ℝ) * (2 * (m : ℝ)) ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      have h2 : ‖star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
            (Sum.inl k))‖ ≤
          (∑ k : Fin m, ‖u k‖) * (η * c₂ * ∑ j : Fin m ⊕ Fin m, ‖y z j‖) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        exact mul_le_mul_of_nonneg_left (hrow k) (norm_nonneg _)
      have hc₂ : 0 ≤ c₂ := hc₁.le.trans hle
      have h3 : (∑ k : Fin m, ‖u k‖) * (η * c₂ * ∑ j : Fin m ⊕ Fin m, ‖y z j‖) ≤
          (Real.sqrt (m : ℝ) * Real.sqrt U2) * (η * c₂ * (Real.sqrt (2 * (m : ℝ)) * Real.sqrt Y2)) := by
        refine mul_le_mul hU1 (mul_le_mul_of_nonneg_left hY1 (mul_nonneg hη.le hc₂))
          (by positivity) (by positivity)
      have h4 : (Real.sqrt (m : ℝ) * Real.sqrt U2) *
            (η * c₂ * (Real.sqrt (2 * (m : ℝ)) * Real.sqrt Y2)) =
          η * c₂ * (Real.sqrt (m : ℝ) * Real.sqrt (2 * (m : ℝ))) *
            (Real.sqrt U2 * Real.sqrt Y2) := by ring
      have h5 : η * c₂ * (Real.sqrt (m : ℝ) * Real.sqrt (2 * (m : ℝ))) *
            (Real.sqrt U2 * Real.sqrt Y2) ≤
          η * (2 * (m : ℝ) * c₂) * (Real.sqrt U2 * Real.sqrt Y2) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_sqrt (mul_nonneg hη.le hc₂)) (by positivity : 0 ≤ Real.sqrt U2 * Real.sqrt Y2)
        linarith
      exact h1.trans (h2.trans (h3.trans (by rw [h4]; exact h5)))
    -- Combine by completing the square!
    have hlin : |ψ' * (star u ⬝ᵥ (y z ∘ Sum.inl)).re +
        ψ z * (star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
          (Sum.inl k))).re| ≤
        C₁ * η * Real.exp (-η * z) * Real.sqrt U2 * Real.sqrt Y2 := by
      have h1 : |ψ' * (star u ⬝ᵥ (y z ∘ Sum.inl)).re| ≤
          (η + P.H⁻¹) * Real.exp (-η * z) * (Real.sqrt U2 * Real.sqrt Y2) := by
        rw [abs_mul]
        exact mul_le_mul hψ'_abs hcs1 (abs_nonneg _) (by positivity)
      have h2 : |ψ z * (star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
            (Sum.inl k))).re| ≤
          Real.exp (-η * z) * (η * (2 * (m : ℝ) * c₂) * (Real.sqrt U2 * Real.sqrt Y2)) := by
        rw [abs_mul]
        exact mul_le_mul hψ_abs hcs2 (abs_nonneg _) (Real.exp_pos _).le
      have hHη : P.H⁻¹ ≤ P.H⁻¹ * η := by
        have := mul_le_mul_of_nonneg_left hη1 (inv_pos.mpr P.hH).le
        linarith
      have hcoef : (η + P.H⁻¹) + η * (2 * (m : ℝ) * c₂) ≤ C₁ * η := by
        simp only [C₁]; nlinarith
      have htri := abs_add_le
        (ψ' * (star u ⬝ᵥ (y z ∘ Sum.inl)).re)
        (ψ z * (star u ⬝ᵥ (fun k => (((η : ℂ) • (P.strohMatrix z).map Complex.ofReal) *ᵥ y z)
          (Sum.inl k))).re)
      have hnn : 0 ≤ Real.exp (-η * z) * (Real.sqrt U2 * Real.sqrt Y2) := by positivity
      have hstep := mul_le_mul_of_nonneg_right hcoef hnn
      linarith
    have hsq : 0 ≤ (1 / 2 : ℝ) * c₁ * η * (Real.sqrt Y2 - (C₁ / c₁) * Real.exp (-η * z) * Real.sqrt U2) ^ 2 := by
      positivity
    have hexp2 : Real.exp (-η * z) ^ 2 = Real.exp (-2 * η * z) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq_exp : (1 / 2 : ℝ) * c₁ * η * (Real.sqrt Y2 - (C₁ / c₁) * Real.exp (-η * z) * Real.sqrt U2) ^ 2 =
        (1 / 2 : ℝ) * c₁ * η * Y2 - C₁ * η * Real.exp (-η * z) * Real.sqrt U2 * Real.sqrt Y2 +
        2 * η * K * Real.exp (-2 * η * z) := by
      simp only [K]
      rw [sub_sq, Real.sq_sqrt hY2, mul_pow, mul_pow, hexp2, Real.sq_sqrt hU2]
      field_simp
      ring
    have hre_eta : ((η : ℂ).re) = η := Complex.ofReal_re η
    rw [abs_le] at hlin
    simp only [d, hre_eta]
    nlinarith
  -- Evaluate `h 0` and `h P.H`
  have hy0 : y 0 = y₀ := by simp [y, StrohProfile.fundMat, peanoBaker_zero]
  have hE0 : E 0 = (star u ⬝ᵥ Y *ᵥ u).re := by
    simp only [E, hy0, y₀, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h1 : star (Y *ᵥ u) ⬝ᵥ u = star (star u ⬝ᵥ Y *ᵥ u) := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [h1, Complex.star_def, Complex.conj_re]
  have hh0 : h 0 = (1 / 2 : ℝ) * (star u ⬝ᵥ Y *ᵥ u).re := by
    simp only [h, ψ, hy0, y₀, Sum.elim_comp_inl, hE0]
    simp only [mul_zero, Real.exp_zero, zero_div, sub_zero, one_mul, sub_self]
    ring
  have hEH : 0 ≤ E P.H := by
    have hH_inl : y P.H ∘ Sum.inl =
        (P.fundMat (η : ℂ) P.H).toBlocks₁₁ *ᵥ (Y *ᵥ u) + (P.fundMat (η : ℂ) P.H).toBlocks₁₂ *ᵥ u := by
      ext i
      simp only [Function.comp_apply, y, y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Pi.add_apply]
      rfl
    have hH_inr : y P.H ∘ Sum.inr =
        (P.fundMat (η : ℂ) P.H).toBlocks₂₁ *ᵥ (Y *ᵥ u) + (P.fundMat (η : ℂ) P.H).toBlocks₂₂ *ᵥ u := by
      ext i
      simp only [Function.comp_apply, y, y₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Pi.add_apply]
      rfl
    have hDY : (Z.map Complex.ofReal * (P.fundMat (η : ℂ) P.H).toBlocks₁₁ -
        (P.fundMat (η : ℂ) P.H).toBlocks₂₁) * Y =
        (P.fundMat (η : ℂ) P.H).toBlocks₂₂ - Z.map Complex.ofReal * (P.fundMat (η : ℂ) P.H).toBlocks₁₂ := by
      change _ * ((_)⁻¹ * _) = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mul]
    have hfH : y P.H ∘ Sum.inr = Z.map Complex.ofReal *ᵥ (y P.H ∘ Sum.inl) := by
      rw [hH_inl, hH_inr, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h1 := congrArg (fun M => M *ᵥ u) hDY
      simp only [Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mul_assoc] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mul_assoc] at hi ⊢
      linear_combination -hi
    simp only [E, hfH, ms_re_star_dot_real]
    have h1 := ms_psd_dot hZs.posSemidef (fun k => ((y P.H ∘ Sum.inl) k).re)
    have h2 := ms_psd_dot hZs.posSemidef (fun k => ((y P.H ∘ Sum.inl) k).im)
    rw [ms_symPart_dot] at h1 h2
    exact add_nonneg h1 h2
  have hhH : h P.H ≤ K := by
    have hψH : ψ P.H = 0 := by
      simp only [ψ, div_self P.hH.ne', sub_self, mul_zero]
    have hK0 : 0 ≤ K := by positivity
    have hexp_pos : 0 < Real.exp (-2 * η * P.H) := Real.exp_pos _
    simp only [h, hψH, zero_mul, zero_sub]
    nlinarith
  have h2K : 2 * K = C₁ ^ 2 * U2 / (2 * c₁) := by simp only [K]; ring
  linarith

/-- The entrywise Poisson law for the Hermitian part of the mobility. -/
private lemma ms_poisson {m : ℕ} (P : StrohProfile m) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z)
    (η : ℝ) (hη : 0 < η) (i j : Fin m) :
    Integrable (fun ω : ℝ => ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) *
        hermPart (P.mobility Z (-Complex.I * (ω : ℂ))) i j) volume ∧
      ((1 / Real.pi : ℝ) : ℂ) *
        (∫ ω : ℝ, ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) *
          hermPart (P.mobility Z (-Complex.I * (ω : ℂ))) i j) =
        hermPart (P.mobility Z (η : ℂ)) i j := by
  obtain ⟨U, hUopen, hUsub, hUholo⟩ := ms_mobility_holo P hZ
  have hvec : ∀ u : Fin m → ℂ,
      Integrable (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
        (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re) volume ∧
      (1 / Real.pi) * (∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) *
        (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re) =
        (star u ⬝ᵥ P.mobility Z (η : ℂ) *ᵥ u).re := by
    intro u
    set q : ℂ → ℂ := fun s => star u ⬝ᵥ P.mobility Z s *ᵥ u
    have hq_holoU : DifferentiableOn ℂ q U := by
      change DifferentiableOn ℂ (fun s => ∑ a, star (u a) * ∑ b, P.mobility Z s a b * u b) U
      refine DifferentiableOn.fun_sum fun a _ => (differentiableOn_const _).mul ?_
      exact DifferentiableOn.fun_sum fun b _ => (hUholo a b).mul (differentiableOn_const _)
    have hq_holo : DifferentiableOn ℂ q {s : ℂ | 0 < s.re} :=
      hq_holoU.mono fun s (hs : 0 < s.re) => hUsub (show 0 ≤ s.re from hs.le)
    have hq_cont : ContinuousOn q {s : ℂ | 0 ≤ s.re} :=
      (hq_holoU.mono hUsub).continuousOn
    have hq_pos : ∀ s : ℂ, 0 < s.re → 0 ≤ (q s).re := fun s hs => by
      have hpd := (ms_mobility_pos P hZ s hs).posSemidef.dotProduct_mulVec_nonneg u
      rw [ms_hermPart_quad] at hpd
      exact_mod_cast hpd
    have hq_slope : Tendsto (fun t : ℝ => (q (t : ℂ)).re / t) atTop (𝓝 0) := by
      obtain ⟨K₀, hK₀⟩ := ms_real_mobility_bound P hZ u
      have hlim : Tendsto (fun t : ℝ => K₀ * t⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul K₀
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact div_nonneg (hq_pos (t : ℂ) (by simpa using ht)) ht.le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (hK₀ t ht) (inv_nonneg.mpr ht0.le)
    obtain ⟨hint, hrep⟩ := herglotz_halfPlane_poisson_continuous hq_holo hq_cont hq_pos hq_slope
      (ξ := 0) hη
    simp only [sub_zero, zero_sub, even_two.neg_pow, Complex.ofReal_zero, mul_zero] at hint hrep
    refine ⟨hint, ?_⟩
    simpa [lorentzAvgTwoSided, zero_sub, even_two.neg_pow] using hrep.symm
  -- Polarization of the Hermitian matrix `H(s) = hermPart (P.mobility Z s)`
  set ei : Fin m → ℂ := Pi.single i 1
  set ej : Fin m → ℂ := Pi.single j 1
  set u₁ : Fin m → ℂ := ei + ej
  set u₂ : Fin m → ℂ := ei - ej
  set u₃ : Fin m → ℂ := ei + Complex.I • ej
  set u₄ : Fin m → ℂ := ei - Complex.I • ej
  have hpol : ∀ s : ℂ, hermPart (P.mobility Z s) i j =
      (1 / 4 : ℂ) * (((star u₁ ⬝ᵥ P.mobility Z s *ᵥ u₁).re : ℂ) -
        ((star u₂ ⬝ᵥ P.mobility Z s *ᵥ u₂).re : ℂ) -
        Complex.I * (((star u₃ ⬝ᵥ P.mobility Z s *ᵥ u₃).re : ℂ) -
          ((star u₄ ⬝ᵥ P.mobility Z s *ᵥ u₄).re : ℂ))) := by
    intro s
    set M := hermPart (P.mobility Z s)
    simp only [← ms_hermPart_quad (P.mobility Z s)]
    have heval : ∀ (a b : ℂ),
        star (ei + a • ej) ⬝ᵥ M *ᵥ (ei + b • ej) =
          M i i + b * M i j + star a * M j i + star a * b * M j j := by
      intro a b
      have hst : star (ei + a • ej) = ei + star a • ej := by
        ext k; simp [ei, ej, Pi.single_apply]
      rw [hst, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one,
        single_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct]
      simp only [Matrix.col_apply, one_mul, smul_eq_mul]
      ring
    have h1 := heval 1 1
    have h2 := heval (-1) (-1)
    have h3 := heval Complex.I Complex.I
    have h4 := heval (-Complex.I) (-Complex.I)
    simp only [one_smul, neg_smul, ← sub_eq_add_neg, star_one, star_neg, Complex.star_def,
      Complex.conj_I] at h1 h2 h3 h4
    change M i j = (1 / 4 : ℂ) * (star u₁ ⬝ᵥ M *ᵥ u₁ - star u₂ ⬝ᵥ M *ᵥ u₂ -
      Complex.I * (star u₃ ⬝ᵥ M *ᵥ u₃ - star u₄ ⬝ᵥ M *ᵥ u₄))
    rw [show u₁ = ei + ej from rfl, show u₂ = ei - ej from rfl,
        show u₃ = ei + Complex.I • ej from rfl, show u₄ = ei - Complex.I • ej from rfl,
        h1, h2, h3, h4]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((M i j - M j i) / 2) * hI2
  obtain ⟨hi1, hr1⟩ := hvec u₁
  obtain ⟨hi2, hr2⟩ := hvec u₂
  obtain ⟨hi3, hr3⟩ := hvec u₃
  obtain ⟨hi4, hr4⟩ := hvec u₄
  have hlft : ∀ u : Fin m → ℂ,
      Integrable (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) *
        (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re) volume →
      (1 / Real.pi) * (∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) *
        (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re) =
        (star u ⬝ᵥ P.mobility Z (η : ℂ) *ᵥ u).re →
      Integrable (fun ω : ℝ => ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) *
        ((star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re : ℂ)) volume ∧
      ((1 / Real.pi : ℝ) : ℂ) * (∫ ω : ℝ, ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) *
        ((star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re : ℂ)) =
        ((star u ⬝ᵥ P.mobility Z (η : ℂ) *ᵥ u).re : ℂ) := by
    intro u hiu hru
    have hfun : (fun ω : ℝ => ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) *
        ((star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re : ℂ)) =
        fun ω : ℝ => (((η / (η ^ 2 + ω ^ 2)) *
          (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re : ℝ) : ℂ) := by
      funext ω; rw [← Complex.ofReal_mul]
    rw [hfun]
    refine ⟨Complex.ofRealCLM.integrable_comp hiu, ?_⟩
    have hint_eq := Complex.ofRealCLM.integral_comp_comm hiu
    change ((1 / Real.pi : ℝ) : ℂ) * (∫ ω : ℝ, Complex.ofRealCLM ((η / (η ^ 2 + ω ^ 2)) *
      (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re)) = _
    rw [hint_eq]
    change ((1 / Real.pi : ℝ) : ℂ) * ((∫ ω : ℝ, (η / (η ^ 2 + ω ^ 2)) *
      (star u ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u).re : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, hru]
  obtain ⟨ci1, cr1⟩ := hlft u₁ hi1 hr1
  obtain ⟨ci2, cr2⟩ := hlft u₂ hi2 hr2
  obtain ⟨ci3, cr3⟩ := hlft u₃ hi3 hr3
  obtain ⟨ci4, cr4⟩ := hlft u₄ hi4 hr4
  have hfun_pol : (fun ω : ℝ => ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) *
      hermPart (P.mobility Z (-Complex.I * (ω : ℂ))) i j) =
      fun ω => (1 / 4 : ℂ) * (
        (((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₁ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₁).re : ℂ) -
         ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₂ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₂).re : ℂ)) -
        Complex.I * (
         ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₃ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₃).re : ℂ) -
         ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₄ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₄).re : ℂ))) := by
    funext ω
    rw [hpol]
    ring
  rw [hfun_pol]
  have hint_sub1 : Integrable (fun ω =>
      ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₁ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₁).re : ℂ) -
      ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₂ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₂).re : ℂ)) volume :=
    ci1.sub ci2
  have hint_sub2 : Integrable (fun ω =>
      ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₃ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₃).re : ℂ) -
      ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * ((star u₄ ⬝ᵥ P.mobility Z (-Complex.I * (ω : ℂ)) *ᵥ u₄).re : ℂ)) volume :=
    ci3.sub ci4
  refine ⟨(hint_sub1.sub (hint_sub2.const_mul Complex.I)).const_mul (1 / 4 : ℂ), ?_⟩
  rw [integral_const_mul, integral_sub hint_sub1 (hint_sub2.const_mul Complex.I),
    integral_const_mul, integral_sub ci1 ci2, integral_sub ci3 ci4, hpol (η : ℂ)]
  linear_combination (1 / 4 : ℂ) * (cr1 - cr2 - Complex.I * (cr3 - cr4))

/-- **Theorem 4(a) (Exact finite-bandwidth matrix amplification law):**
For any subcritical Stroh profile `P` with downgoing/upgoing basement impedances `Z_dn, Z_up`:
1. `Y(s, p)` is holomorphic on an open neighborhood of `overline(ℂ₊)` and `Herm Y(s, p) > 0` on `ℂ₊`.
2. `±p` symplectic reciprocity holds: `Z_dn(-p) = Z_dn(p)ᵀ` and `Y(s, -p) = Y(s, p)ᵀ`.
3. Pointwise matrix identity:
   `A(ω, p) Herm(Z_dn⁻¹) A(ω, p)ᴴ = Herm Y(-iω, p)` for all `ω : ℝ`.
4. Exact finite-bandwidth matrix law for every `η > 0` and entries `i, j : Fin m`:
   `(1/π) ∫_{-∞}^∞ (η / (η² + ω²)) (A(ω, p) Herm(Z_dn⁻¹) A(ω, p)ᴴ)_{ij} dω = (Herm Y(η, p))_{ij}`. -/
theorem theorem_matrix_part_a {m : ℕ} (P : StrohProfile m)
    {Z_dn Z_up : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    (hZup : IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up) :
    (∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | 0 ≤ s.re} ⊆ U ∧
      ∀ i j : Fin m, DifferentiableOn ℂ (fun s => P.mobility Z_dn s i j) U) ∧
    (∀ s : ℂ, 0 < s.re → (hermPart (P.mobility Z_dn s)).PosDef) ∧
    (IsDowngoingImpedance (P.negSlowness.Sblock P.H) (P.negSlowness.Bblock P.H)
        (P.negSlowness.Ablock P.H) Z_dnᵀ ∧
      ∀ s : ℂ, 0 ≤ s.re → P.negSlowness.mobility Z_dnᵀ s = (P.mobility Z_dn s)ᵀ) ∧
    (∀ ω : ℝ,
      let ZinvC := (Z_dn.map Complex.ofReal)⁻¹
      P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ =
        hermPart (P.mobility Z_dn (-Complex.I * (ω : ℂ)))) ∧
    (∀ (η : ℝ), 0 < η → ∀ (i j : Fin m),
      let ZinvC := (Z_dn.map Complex.ofReal)⁻¹
      let F : ℝ → ℂ := fun ω =>
        (P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ) i j
      Integrable (fun ω : ℝ => ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * F ω) volume ∧
      ((1 / Real.pi : ℝ) : ℂ) *
        (∫ ω : ℝ, ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * F ω) =
        hermPart (P.mobility Z_dn (η : ℂ)) i j) := by
  refine ⟨ms_mobility_holo P hZdn, ms_mobility_pos P hZdn,
    ⟨ms_neg_impedance P hZdn, ms_mobility_recip P hZdn⟩, ms_pointwise P hZdn hZup, ?_⟩
  intro η hη i j
  have h := ms_poisson P hZdn η hη i j
  simp only [← ms_pointwise P hZdn hZup] at h
  exact h

end WaveAmp
