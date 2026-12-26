-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WaveAmp.Defs
public import WaveAmp.DefsInternal
public import WaveAmp.Core.Tauberian
public import WaveAmp.Proofs.MatrixStrohCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Theorem 4(b)–(c): Cherkaev–Gibiansky Loewner Bounds and Wide-Band Layer-Independence

Proves parts (c) and (b) of Theorem 4 (`thm:matrix`):
- (c) Exact Cherkaev–Gibiansky variational characterizations for `(Herm Y(η, p))⁻¹` and
  `Herm Y(η, p)` via `cgDirichlet` and `cgThomson`, and the closed-form two-sided Loewner
  bracket (2.24) for matrix trial fields `V, F` with `V(0) = F(0) = I_m`.
- (b) Wide-band layer-independence: when `ρ` and `(T, R, Γ)` are right-continuous at `z = 0⁺`,
  the two-sided Cesàro average of `A(ω, p) Herm(Z_{b,dn}⁻¹) A(ω, p)ᴴ` converges to
  `Herm(Z_surf(p)⁻¹)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Matrix ComplexConjugate ComplexOrder Topology

namespace WaveAmp

/-! ## Private Section 1: Matrix Algebra, Loewner Order, and Measurability/Continuity -/

private lemma symPart_isSymm {ι : Type*} (M : Matrix ι ι ℝ) : (symPart M).IsSymm := by
  ext i j
  simp only [symPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma symPart_isHermitian {ι : Type*} (M : Matrix ι ι ℝ) : (symPart M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (symPart_isSymm M)

private lemma hermPart_isHermitian {ι : Type*} (M : Matrix ι ι ℂ) : (hermPart M).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [hermPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, star_mul', star_add, star_star, star_div₀, star_one, star_ofNat]
  ring

private lemma map_ofReal_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal)⁻¹ = (M⁻¹).map Complex.ofReal := by
  have hmap : ∀ X : Matrix ι ι ℝ, Complex.ofRealHom.mapMatrix X = X.map Complex.ofReal :=
    fun _ => rfl
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by
    rw [← hmap M, ← Complex.ofRealHom.map_det M, Complex.ofRealHom_eq_coe]
  have hadj : (M.map Complex.ofReal).adjugate = M.adjugate.map Complex.ofReal := by
    rw [← hmap M, ← Complex.ofRealHom.map_adjugate M, hmap]
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv, hdet, hadj]
  ext i j
  simp [Complex.ofReal_inv]

private lemma hermPart_map_ofReal {ι : Type*} (M : Matrix ι ι ℝ) :
    hermPart (M.map Complex.ofReal) = (symPart M).map Complex.ofReal := by
  ext i j
  simp [hermPart, symPart, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  ring

private lemma posDef_of_map_ofReal {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hS : M.IsSymm) (hP : (M.map Complex.ofReal).PosDef) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS)
    fun x hx => ?_
  let xc : Fin m → ℂ := fun i => (x i : ℂ)
  have hxc : xc ≠ 0 := by
    intro h
    apply hx
    ext i
    exact Complex.ofReal_eq_zero.mp (congrFun h i)
  have hpos := hP.dotProduct_mulVec_pos hxc
  have heq : star xc ⬝ᵥ ((M.map Complex.ofReal) *ᵥ xc) = ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
    simp [xc, dotProduct, Matrix.mulVec]
  rw [heq] at hpos
  exact Complex.zero_lt_real.mp hpos

private lemma dotProduct_mulVec_symm_comm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  rw [hij]
  ring

private lemma quad_add_symm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (A *ᵥ (a + b)) =
      a ⬝ᵥ (A *ᵥ a) + 2 * (b ⬝ᵥ (A *ᵥ a)) + b ⬝ᵥ (A *ᵥ b) := by
  have hcomm : a ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ a) := dotProduct_mulVec_symm_comm hA a b
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  linarith

private lemma legendre_posDef_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (w v : ι → ℝ) :
    2 * (w ⬝ᵥ v) - w ⬝ᵥ (A *ᵥ w) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let u : ι → ℝ := A⁻¹ *ᵥ v
  have hAu : A *ᵥ u = v := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hnonneg : 0 ≤ (w - u) ⬝ᵥ (A *ᵥ (w - u)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (w - u)
  have huw : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ v := by
    rw [dotProduct_mulVec_symm_comm hA_symm u w, hAu]
  have huv : u ⬝ᵥ v = v ⬝ᵥ (A⁻¹ *ᵥ v) := dotProduct_comm u v
  have hexp : (w - u) ⬝ᵥ (A *ᵥ (w - u)) =
      w ⬝ᵥ (A *ᵥ w) - w ⬝ᵥ v - u ⬝ᵥ (A *ᵥ w) + u ⬝ᵥ v := by
    rw [Matrix.mulVec_sub, hAu, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  linarith

private lemma loewnerLeReal_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : loewnerLeReal A B) :
    loewnerLeReal B⁻¹ A⁻¹ := by
  have hB : B.PosDef := by
    have hsum : (A + (B - A)).PosDef := hA.add_posSemidef hAB
    simpa only [add_sub_cancel] using hsum
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hA_symm.inv.sub hB_symm.inv)) fun v => ?_
  let w : ι → ℝ := B⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det, Matrix.one_mulVec]
  have hBAw : 0 ≤ w ⬝ᵥ v - w ⬝ᵥ (A *ᵥ w) := by
    have h1 : 0 ≤ w ⬝ᵥ ((B - A) *ᵥ w) := by simpa using hAB.dotProduct_mulVec_nonneg w
    rwa [Matrix.sub_mulVec, dotProduct_sub, hBw] at h1
  have hleg := legendre_posDef_le hA w v
  have hwv : w ⬝ᵥ v = v ⬝ᵥ (B⁻¹ *ᵥ v) := dotProduct_comm w v
  have hgoal : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) - v ⬝ᵥ (B⁻¹ *ᵥ v) := by linarith
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using hgoal

private lemma single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (p q : ι) :
    (Pi.single p (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single q (1 : ℝ)) = M p q := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma entry_abs_le_of_loewner_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {c : ℝ} (hQ_psd : Q.PosSemidef)
    (hQc : loewnerLeReal Q (c • (1 : Matrix ι ι ℝ))) (p q : ι) :
    |Q p q| ≤ c := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  let ep : ι → ℝ := Pi.single p 1
  let eq : ι → ℝ := Pi.single q 1
  have hpp : Q p p ≤ c := by
    have h1 : 0 ≤ ep ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - Q) *ᵥ ep) := by
      simpa using hQc.dotProduct_mulVec_nonneg ep
    have h2 : ep ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - Q) *ᵥ ep) = c - Q p p := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, single_dotProduct_mulVec_single]
      simp [ep, dotProduct, Pi.single_apply]
    linarith
  have hqq : Q q q ≤ c := by
    have h1 : 0 ≤ eq ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - Q) *ᵥ eq) := by
      simpa using hQc.dotProduct_mulVec_nonneg eq
    have h2 : eq ⬝ᵥ ((c • (1 : Matrix ι ι ℝ) - Q) *ᵥ eq) = c - Q q q := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, single_dotProduct_mulVec_single]
      simp [eq, dotProduct, Pi.single_apply]
    linarith
  have hplus : 0 ≤ Q p p + 2 * Q p q + Q q q := by
    have h1 : 0 ≤ (ep + eq) ⬝ᵥ (Q *ᵥ (ep + eq)) := by
      simpa using hQ_psd.dotProduct_mulVec_nonneg (ep + eq)
    rw [quad_add_symm hQ_symm ep eq, single_dotProduct_mulVec_single,
      single_dotProduct_mulVec_single, single_dotProduct_mulVec_single] at h1
    have hqp : Q q p = Q p q := congrFun (congrFun hQ_symm p) q
    linarith
  have hminus : 0 ≤ Q p p - 2 * Q p q + Q q q := by
    have h1 : 0 ≤ (ep + (-eq)) ⬝ᵥ (Q *ᵥ (ep + (-eq))) := by
      simpa using hQ_psd.dotProduct_mulVec_nonneg (ep + (-eq))
    rw [quad_add_symm hQ_symm ep (-eq)] at h1
    have hneg1 : (-eq) ⬝ᵥ (Q *ᵥ ep) = - Q p q := by
      rw [neg_dotProduct, single_dotProduct_mulVec_single]
      have hqp : Q q p = Q p q := congrFun (congrFun hQ_symm p) q
      rw [hqp]
    have hneg2 : (-eq) ⬝ᵥ (Q *ᵥ (-eq)) = Q q q := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
        single_dotProduct_mulVec_single]
    rw [single_dotProduct_mulVec_single, hneg1, hneg2] at h1
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma scalar_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  have hmul : (c • (1 : Matrix ι ι ℝ)) * (c⁻¹ • (1 : Matrix ι ι ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]
  have hdet : IsUnit (c • (1 : Matrix ι ι ℝ)).det := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨(c⁻¹ • (1 : Matrix ι ι ℝ)).det, hd⟩
  calc (c • (1 : Matrix ι ι ℝ))⁻¹
      = (c • (1 : Matrix ι ι ℝ))⁻¹ * ((c • (1 : Matrix ι ι ℝ)) * (c⁻¹ • (1 : Matrix ι ι ℝ))) := by
        rw [hmul, Matrix.mul_one]
    _ = ((c • (1 : Matrix ι ι ℝ))⁻¹ * (c • (1 : Matrix ι ι ℝ))) * (c⁻¹ • (1 : Matrix ι ι ℝ)) := by
        rw [Matrix.mul_assoc]
    _ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma measurable_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} (hM : ∀ i j, Measurable (fun z => M z i j)) :
    Measurable (fun z => (M z).det) := by
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  exact measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => hM (σ i) i)

private lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} (hM : ∀ i j, Measurable (fun z => M z i j)) (i k : ι) :
    Measurable (fun z => (M z)⁻¹ i k) := by
  have hadj : Measurable (fun z => (M z).adjugate i k) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_matrix_det fun p q => ?_
    by_cases hp : p = k
    · subst hp
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simp only [Matrix.updateRow_ne hp]
      exact hM p q
  have hdet : Measurable (fun z => ((M z).det)⁻¹) := (measurable_matrix_det hM).inv
  have heq : (fun z => (M z)⁻¹ i k) = fun z => ((M z).det)⁻¹ * (M z).adjugate i k := by
    ext z
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet.mul hadj

private lemma continuousWithinAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {z₀ : ℝ}
    (hM : ∀ i j, ContinuousWithinAt (fun z => M z i j) s z₀) :
    ContinuousWithinAt (fun z => (M z).det) s z₀ := by
  unfold ContinuousWithinAt at hM ⊢
  simp_rw [Matrix.det_apply']
  refine tendsto_finsetSum Finset.univ fun σ _ => ?_
  exact tendsto_const_nhds.mul (tendsto_finsetProd Finset.univ fun i _ => hM (σ i) i)

private lemma continuousWithinAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {s : Set ℝ} {z₀ : ℝ}
    (hM : ∀ i j, ContinuousWithinAt (fun z => M z i j) s z₀)
    (hdet₀ : (M z₀).det ≠ 0) (i k : ι) :
    ContinuousWithinAt (fun z => (M z)⁻¹ i k) s z₀ := by
  have hadj : ContinuousWithinAt (fun z => (M z).adjugate i k) s z₀ := by
    have h1 : ContinuousWithinAt
        (fun z => ((M z).updateRow k (Pi.single i (1 : ℝ))).det) s z₀ := by
      refine continuousWithinAt_matrix_det fun p q => ?_
      by_cases hp : p = k
      · subst hp
        simp only [Matrix.updateRow_self]
        exact continuousWithinAt_const
      · simp only [Matrix.updateRow_ne hp]
        exact hM p q
    simpa only [Matrix.adjugate_apply] using h1
  have hdet : ContinuousWithinAt (fun z => ((M z).det)⁻¹) s z₀ :=
    (continuousWithinAt_matrix_det hM).inv₀ hdet₀
  have heq : (fun z => (M z)⁻¹ i k) = fun z => ((M z).det)⁻¹ * (M z).adjugate i k := by
    ext z
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet.mul hadj

/-! ## Private Section 2: Stroh Block Properties and Uniform Bounds -/

private lemma stroh_Sblock_isSymm {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (P.Sblock z).IsSymm :=
  (P.hT_symm z).inv

private lemma stroh_Ablock_isSymm {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (P.Ablock z).IsSymm := by
  unfold StrohProfile.Ablock Matrix.IsSymm
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    (P.hΓ_symm z).eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ((P.hT_symm z).inv).eq, Matrix.mul_assoc]

private lemma stroh_energyMatrix_isSymm {m : ℕ} (P : StrohProfile m) (z : ℝ) :
    (P.energyMatrix z).IsSymm := by
  unfold StrohProfile.energyMatrix Matrix.IsSymm
  rw [Matrix.fromBlocks_transpose, (stroh_Ablock_isSymm P z).eq, (stroh_Sblock_isSymm P z).eq,
    Matrix.transpose_neg, Matrix.transpose_neg, Matrix.transpose_transpose]

private lemma stroh_blocks_measurable {m : ℕ} (P : StrohProfile m) :
    (∀ i j : Fin m, Measurable (fun z => P.Sblock z i j)) ∧
    (∀ i j : Fin m, Measurable (fun z => P.Bblock z i j)) ∧
    (∀ i j : Fin m, Measurable (fun z => P.Ablock z i j)) ∧
    (∀ p q : Fin m ⊕ Fin m, Measurable (fun z => P.energyMatrix z p q)) ∧
    (∀ p q : Fin m ⊕ Fin m, Measurable (fun z => (P.energyMatrix z)⁻¹ p q)) ∧
    (∀ p q : Fin m ⊕ Fin m, Measurable (fun z => P.strohMatrix z p q)) := by
  have hS : ∀ i j : Fin m, Measurable (fun z => P.Sblock z i j) :=
    fun i j => measurable_matrix_inv P.hT_meas i j
  have hB : ∀ i j : Fin m, Measurable (fun z => P.Bblock z i j) := by
    intro i j
    simp only [StrohProfile.Bblock, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ => (hS i k).mul (P.hR_meas k j)
  have hA : ∀ i j : Fin m, Measurable (fun z => P.Ablock z i j) := by
    intro i j
    simp only [StrohProfile.Ablock, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    refine ((P.hρ_meas.mul measurable_const).sub (P.hΓ_meas i j)).add ?_
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    refine (Finset.measurable_sum Finset.univ fun l _ =>
      (P.hR_meas l i).mul (hS l k)).mul (P.hR_meas k j)
  have hQ : ∀ p q : Fin m ⊕ Fin m, Measurable (fun z => P.energyMatrix z p q) := by
    intro p q
    rcases p with i | i <;> rcases q with j | j
    · exact hA i j
    · simp only [StrohProfile.energyMatrix, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.transpose_apply]
      exact (hB j i).neg
    · simp only [StrohProfile.energyMatrix, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      exact (hB i j).neg
    · exact hS i j
  have hQinv : ∀ p q : Fin m ⊕ Fin m, Measurable (fun z => (P.energyMatrix z)⁻¹ p q) :=
    fun p q => measurable_matrix_inv hQ p q
  have hM : ∀ p q : Fin m ⊕ Fin m, Measurable (fun z => P.strohMatrix z p q) := by
    intro p q
    rcases p with i | i <;> rcases q with j | j
    · exact hB i j
    · simp only [StrohProfile.strohMatrix, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
      exact (hS i j).neg
    · simp only [StrohProfile.strohMatrix, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      exact (hA i j).neg
    · simp only [StrohProfile.strohMatrix, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
      exact hB j i
  exact ⟨hS, hB, hA, hQ, hQinv, hM⟩

private lemma stroh_uniform_bounds {m : ℕ} (P : StrohProfile m) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z : ℝ,
        loewnerLeReal (c₁ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) (P.energyMatrix z) ∧
        loewnerLeReal (P.energyMatrix z) (c₂ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
        loewnerLeReal (c₂⁻¹ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))
          ((P.energyMatrix z)⁻¹) ∧
        loewnerLeReal ((P.energyMatrix z)⁻¹)
          (c₁⁻¹ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
        (P.energyMatrix z).PosDef ∧
        ((P.energyMatrix z)⁻¹).PosDef ∧
        (∀ p q : Fin m ⊕ Fin m, |P.energyMatrix z p q| ≤ c₂) ∧
        (∀ p q : Fin m ⊕ Fin m, |(P.energyMatrix z)⁻¹ p q| ≤ c₁⁻¹) ∧
        (∀ p q : Fin m ⊕ Fin m, |P.strohMatrix z p q| ≤ c₂) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hQ⟩ := stroh_energyMatrix_uniform_posDef P
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun z => ?_⟩
  obtain ⟨hQ1, hQ2⟩ := hQ z
  have hc1_pd : (c₁ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hc₁
  have hQ_pd : (P.energyMatrix z).PosDef := by
    have hsum := hc1_pd.add_posSemidef hQ1
    simpa only [add_sub_cancel] using hsum
  have hQinv_pd : ((P.energyMatrix z)⁻¹).PosDef := hQ_pd.inv
  have hQinv1 : loewnerLeReal (c₂⁻¹ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ))
      ((P.energyMatrix z)⁻¹) := by
    have h := loewnerLeReal_inv_of_posDef hQ_pd hQ2
    rwa [scalar_one_inv hc₂.ne'] at h
  have hQinv2 : loewnerLeReal ((P.energyMatrix z)⁻¹)
      (c₁⁻¹ • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) := by
    have h := loewnerLeReal_inv_of_posDef hc1_pd hQ1
    rwa [scalar_one_inv hc₁.ne'] at h
  have hQbdd : ∀ p q, |P.energyMatrix z p q| ≤ c₂ :=
    entry_abs_le_of_loewner_upper hQ_pd.posSemidef hQ2
  have hQinvbdd : ∀ p q, |(P.energyMatrix z)⁻¹ p q| ≤ c₁⁻¹ :=
    entry_abs_le_of_loewner_upper hQinv_pd.posSemidef hQinv2
  have hMbdd : ∀ p q, |P.strohMatrix z p q| ≤ c₂ := by
    intro p q
    rcases p with i | i <;> rcases q with j | j
    · have h : P.strohMatrix z (Sum.inl i) (Sum.inl j) =
          - P.energyMatrix z (Sum.inr i) (Sum.inl j) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [h, abs_neg]
      exact hQbdd _ _
    · have h : P.strohMatrix z (Sum.inl i) (Sum.inr j) =
          - P.energyMatrix z (Sum.inr i) (Sum.inr j) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [h, abs_neg]
      exact hQbdd _ _
    · have h : P.strohMatrix z (Sum.inr i) (Sum.inl j) =
          - P.energyMatrix z (Sum.inl i) (Sum.inl j) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [h, abs_neg]
      exact hQbdd _ _
    · have h : P.strohMatrix z (Sum.inr i) (Sum.inr j) =
          - P.energyMatrix z (Sum.inl i) (Sum.inr j) := by
        simp [StrohProfile.strohMatrix, StrohProfile.energyMatrix]
      rw [h, abs_neg]
      exact hQbdd _ _
  exact ⟨hQ1, hQ2, hQinv1, hQinv2, hQ_pd, hQinv_pd, hQbdd, hQinvbdd, hMbdd⟩

/-! ## Private Section 3: Matrix Exponential via Peano–Baker and Exponential Decay -/

private lemma peanoBakerTerm_const_ofReal {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    ∀ (n : ℕ) (t : ℝ) (i j : Fin m),
      peanoBakerTerm (fun _ => K.map Complex.ofReal) n t i j =
        (((n.factorial : ℝ)⁻¹ * ((t • K) ^ n) i j : ℝ) : ℂ)
  | 0, t, i, j => by
      by_cases h : i = j
      · subst h; simp [peanoBakerTerm, Matrix.one_apply]
      · simp [peanoBakerTerm, Matrix.one_apply, h]
  | n + 1, t, i, j => by
      simp only [peanoBakerTerm, Matrix.of_apply]
      have hint : (fun u : ℝ => ((K.map Complex.ofReal) *
            peanoBakerTerm (fun _ => K.map Complex.ofReal) n u) i j) =
          fun u : ℝ => ((((n.factorial : ℝ)⁻¹ * (K ^ (n + 1)) i j : ℝ) : ℂ)) * ((u ^ n : ℝ) : ℂ) := by
        ext u
        rw [Matrix.mul_apply, pow_succ', Matrix.mul_apply]
        simp_rw [Matrix.map_apply, peanoBakerTerm_const_ofReal K n u _ j, smul_pow,
          Matrix.smul_apply, smul_eq_mul]
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hreal : (n.factorial : ℝ)⁻¹ * (K ^ (n + 1)) i j * (t ^ (n + 1) / ((n : ℝ) + 1)) =
          (((n : ℝ) + 1) * (n.factorial : ℝ))⁻¹ * (t ^ (n + 1) * (K ^ (n + 1)) i j) := by
        field_simp
      rw [← Complex.ofReal_mul, hreal]

private lemma peanoBaker_const_ofReal {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (i j : Fin m) :
    peanoBaker (fun _ => K.map Complex.ofReal) t i j = ((matrixExp (t • K) i j : ℝ) : ℂ) := by
  simp only [peanoBaker, matrixExp, Matrix.of_apply, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  exact peanoBakerTerm_const_ofReal K n t i j

private lemma matrixExp_zero {m : ℕ} :
    matrixExp (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  have h0 := peanoBaker_const_ofReal (0 : Matrix (Fin m) (Fin m) ℝ) 0 i j
  rw [peanoBaker_zero, zero_smul] at h0
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) i j = (((1 : Matrix (Fin m) (Fin m) ℝ) i j : ℝ) : ℂ) := by
    by_cases h : i = j
    · subst h; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, h]
  rw [h1] at h0
  exact Complex.ofReal_inj.mp h0.symm

private lemma const_bound_aux {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ (∑ p : Fin m, ∑ q : Fin m, |K p q|) ∧
    ∀ (τ : ℝ) (i j : Fin m),
      ‖(K.map Complex.ofReal) i j‖ ≤ ∑ p : Fin m, ∑ q : Fin m, |K p q| := by
  refine ⟨Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _, fun _ i j => ?_⟩
  rw [Matrix.map_apply, Complex.norm_real]
  refine le_trans (Finset.single_le_sum (fun q _ => abs_nonneg (K i q)) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum
    (fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg (K p q)) (Finset.mem_univ i)

private lemma matrixExp_continuousOn_Icc {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (i j : Fin m) :
    ContinuousOn (fun t : ℝ => matrixExp (t • K) i j) (Icc (0 : ℝ) T) := by
  obtain ⟨hM0, hMb⟩ := const_bound_aux K
  obtain ⟨_, _, hac, _⟩ := peanoBaker_solves_ode (A := fun _ => K.map Complex.ofReal) hT hM0
    (fun _ _ => measurable_const) (fun τ _ p q => hMb τ p q)
  have hcont_c : ContinuousOn (fun t : ℝ => peanoBaker (fun _ => K.map Complex.ofReal) t i j)
      (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using (hac i j).continuousOn
  have hcont_re : ContinuousOn
      (fun t : ℝ => (peanoBaker (fun _ => K.map Complex.ofReal) t i j).re) (Icc (0 : ℝ) T) :=
    Complex.continuous_re.comp_continuousOn hcont_c
  refine hcont_re.congr fun t _ => ?_
  have hval : (peanoBaker (fun _ => K.map Complex.ofReal) t i j).re = matrixExp (t • K) i j := by
    rw [peanoBaker_const_ofReal, Complex.ofReal_re]
  exact hval.symm

private lemma matrixExp_continuousOn {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ContinuousOn (fun t : ℝ => matrixExp (t • K) i j) (Ici (0 : ℝ)) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hc := matrixExp_continuousOn_Icc K hT i j t ⟨ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
    refine mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1)))) ?_
    intro y hy
    exact ⟨hy.1, le_of_lt hy.2⟩
  exact hc.mono_of_mem_nhdsWithin hmem

private lemma matrixExp_sub_eq_integral {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i j : Fin m) :
    matrixExp (b • K) i j - matrixExp (a • K) i j =
      ∫ u in a..b, (K * matrixExp (u • K)) i j := by
  have hb : 0 ≤ b := le_trans ha hab
  obtain ⟨hM0, hMb⟩ := const_bound_aux K
  obtain ⟨_, hvol, _, _⟩ := peanoBaker_solves_ode (A := fun _ => K.map Complex.ofReal) hb hM0
    (fun _ _ => measurable_const) (fun τ _ p q => hMb τ p q)
  have hIntEq : ∀ t ∈ Icc (0 : ℝ) b,
      matrixExp (t • K) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j +
        ∫ u in (0 : ℝ)..t, (K * matrixExp (u • K)) i j := by
    intro t ht
    have hv := hvol t ht i j
    rw [peanoBaker_const_ofReal] at hv
    have hint_eq : (fun u : ℝ => ((K.map Complex.ofReal) *
          peanoBaker (fun _ => K.map Complex.ofReal) u) i j) =
        fun u : ℝ => (((K * matrixExp (u • K)) i j : ℝ) : ℂ) := by
      ext u
      simp [Matrix.mul_apply, peanoBaker_const_ofReal]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) i j =
        (((1 : Matrix (Fin m) (Fin m) ℝ) i j : ℝ) : ℂ) := by
      by_cases h : i = j
      · subst h; simp [Matrix.one_apply]
      · simp [Matrix.one_apply, h]
    rw [hint_eq, intervalIntegral.integral_ofReal, h1, ← Complex.ofReal_add] at hv
    exact Complex.ofReal_inj.mp hv
  have hcont_prod : ContinuousOn (fun u : ℝ => (K * matrixExp (u • K)) i j) (Icc (0 : ℝ) b) := by
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum Finset.univ fun k _ =>
      continuousOn_const.mul (matrixExp_continuousOn_Icc K hb k j)
  have hint_b : IntervalIntegrable (fun u : ℝ => (K * matrixExp (u • K)) i j) volume 0 b :=
    (hcont_prod.mono (by rw [uIcc_of_le hb])).intervalIntegrable
  have hint_a : IntervalIntegrable (fun u : ℝ => (K * matrixExp (u • K)) i j) volume 0 a :=
    (hcont_prod.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right hab)).intervalIntegrable
  rw [hIntEq b ⟨hb, le_rfl⟩, hIntEq a ⟨ha, hab⟩]
  have hsub := intervalIntegral.integral_interval_sub_left hint_b hint_a
  linarith

private lemma matrixExp_add_nonneg {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    matrixExp ((s + t) • K) = matrixExp (t • K) * matrixExp (s • K) := by
  obtain ⟨hM0, hMb⟩ := const_bound_aux K
  have hst : 0 ≤ s + t := add_nonneg hs ht
  have hsp := peanoBaker_split (A := fun _ => K.map Complex.ofReal) hst hM0
    (show s ∈ Icc (0 : ℝ) (s + t) from ⟨hs, by linarith⟩)
    (fun _ _ => measurable_const) (fun τ _ p q => hMb τ p q)
  rw [add_sub_cancel_left] at hsp
  ext i j
  have hij := congrFun (congrFun hsp i) j
  rw [peanoBaker_const_ofReal, Matrix.mul_apply] at hij
  have hrhs : (∑ k : Fin m, peanoBaker (fun _ => K.map Complex.ofReal) t i k *
        peanoBaker (fun _ => K.map Complex.ofReal) s k j) =
      (((matrixExp (t • K) * matrixExp (s • K)) i j : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, peanoBaker_const_ofReal]
  rw [hrhs] at hij
  exact Complex.ofReal_inj.mp hij

private lemma exp_pow_nat (a : ℝ) : ∀ k : ℕ, (Real.exp a) ^ k = Real.exp ((k : ℝ) * a)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, exp_pow_nat a k, ← Real.exp_add]
      push_cast
      ring_nf

private lemma tendsto_neg_mul_atTop_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (fun z : ℝ => (- α) * z) atTop atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop ((- b) / α)] with z hz
  have hmul := mul_le_mul_of_nonneg_right hz hα.le
  rw [div_mul_cancel₀ _ hα.ne'] at hmul
  linarith

private lemma matrixExp_exp_decay {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ}
    (htend : ∀ i j : Fin m, Tendsto (fun t : ℝ => matrixExp (t • K) i j) atTop (𝓝 0)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin m, |matrixExp (t • K) i j| ≤ C * Real.exp (- γ * t) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let ε₀ : ℝ := 1 / (2 * (m : ℝ))
  have hε₀ : 0 < ε₀ := by positivity
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i j : Fin m, |matrixExp (t • K) i j| ≤ ε₀ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h1 : Tendsto (fun t : ℝ => |matrixExp (t • K) i j|) atTop (𝓝 0) := by
      simpa using (htend i j).norm
    filter_upwards [h1.eventually (gt_mem_nhds hε₀)] with t ht
    exact le_of_lt ht
  obtain ⟨T₀, hT₀_small, hT₀_ge⟩ := (hev.and (eventually_ge_atTop (1 : ℝ))).exists
  have hT₀ : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀_ge
  have hbnd : ∀ i j : Fin m, ∃ B : ℝ, ∀ r ∈ Icc (0 : ℝ) T₀, |matrixExp (r • K) i j| ≤ B := by
    intro i j
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (matrixExp_continuousOn_Icc K hT₀.le i j)
    exact ⟨B, fun r hr => by simpa only [Real.norm_eq_abs] using hB r hr⟩
  let Bfun : Fin m → Fin m → ℝ := fun i j => Classical.choose (hbnd i j)
  have hBfun : ∀ (i j : Fin m), ∀ r ∈ Icc (0 : ℝ) T₀, |matrixExp (r • K) i j| ≤ Bfun i j :=
    fun i j => Classical.choose_spec (hbnd i j)
  let C₀ : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, |Bfun i j|
  have hC₀_pos : 0 < C₀ := by
    have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, |Bfun i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hC₀_bdd : ∀ r ∈ Icc (0 : ℝ) T₀, ∀ i j : Fin m, |matrixExp (r • K) i j| ≤ C₀ := by
    intro r hr i j
    have h1 : |matrixExp (r • K) i j| ≤ |Bfun i j| :=
      le_trans (hBfun i j r hr) (le_abs_self _)
    have h2 : |Bfun i j| ≤ ∑ q : Fin m, |Bfun i q| :=
      Finset.single_le_sum (f := fun q => |Bfun i q|)
        (fun q _ => abs_nonneg (Bfun i q)) (Finset.mem_univ j)
    have h3 : ∑ q : Fin m, |Bfun i q| ≤ ∑ p : Fin m, ∑ q : Fin m, |Bfun p q| :=
      Finset.single_le_sum (f := fun p => ∑ q : Fin m, |Bfun p q|)
        (fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg (Bfun p q)) (Finset.mem_univ i)
    dsimp only [C₀]
    linarith
  have hstep : ∀ (k : ℕ), ∀ r ∈ Icc (0 : ℝ) T₀, ∀ i j : Fin m,
      |matrixExp (((k : ℝ) * T₀ + r) • K) i j| ≤ C₀ * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        intro r hr i j
        simpa using hC₀_bdd r hr i j
    | succ k ih =>
        intro r hr i j
        have hs_nonneg : 0 ≤ (k : ℝ) * T₀ + r := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hr0 : 0 ≤ r := hr.1
          nlinarith
        have hsplit : (((k + 1 : ℕ) : ℝ) * T₀ + r) = ((k : ℝ) * T₀ + r) + T₀ := by
          push_cast; ring
        rw [hsplit, matrixExp_add_nonneg K hs_nonneg hT₀.le, Matrix.mul_apply]
        calc |∑ l : Fin m, matrixExp (T₀ • K) i l * matrixExp (((k : ℝ) * T₀ + r) • K) l j|
            ≤ ∑ l : Fin m, |matrixExp (T₀ • K) i l * matrixExp (((k : ℝ) * T₀ + r) • K) l j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l : Fin m, |matrixExp (T₀ • K) i l| * |matrixExp (((k : ℝ) * T₀ + r) • K) l j| := by
              simp_rw [abs_mul]
          _ ≤ ∑ _l : Fin m, ε₀ * (C₀ * (1 / 2 : ℝ) ^ k) := by
              refine Finset.sum_le_sum fun l _ => ?_
              exact mul_le_mul (hT₀_small i l) (ih r hr l j) (abs_nonneg _) hε₀.le
          _ = C₀ * (1 / 2 : ℝ) ^ (k + 1) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ε₀, pow_succ]
              have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
              field_simp
  let γ : ℝ := Real.log 2 / T₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ : 0 < γ := div_pos hlog2 hT₀
  refine ⟨2 * C₀, γ, by positivity, hγ, fun t ht i j => ?_⟩
  let k : ℕ := ⌊t / T₀⌋₊
  let r : ℝ := t - (k : ℝ) * T₀
  have ht_div : 0 ≤ t / T₀ := div_nonneg ht hT₀.le
  have hk_le : (k : ℝ) ≤ t / T₀ := Nat.floor_le ht_div
  have hlt_k : t / T₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T₀)
  have hkT : (k : ℝ) * T₀ ≤ t := by
    have h := mul_le_mul_of_nonneg_right hk_le hT₀.le
    rwa [div_mul_cancel₀ _ hT₀.ne'] at h
  have htK : t < ((k : ℝ) + 1) * T₀ := by
    have h := mul_lt_mul_of_pos_right hlt_k hT₀
    rwa [div_mul_cancel₀ _ hT₀.ne'] at h
  have hr_mem : r ∈ Icc (0 : ℝ) T₀ := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hdecomp : (k : ℝ) * T₀ + r = t := by dsimp [r]; ring
  have h1 := hstep k r hr_mem i j
  rw [hdecomp] at h1
  have hhalf : (1 / 2 : ℝ) = Real.exp (- Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two]
    norm_num
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (- γ * t) := by
    rw [hhalf, exp_pow_nat]
    have hexp_ineq : (k : ℝ) * (- Real.log 2) ≤ Real.log 2 + (- γ * t) := by
      have hk_gt : t / T₀ - 1 < (k : ℝ) := by linarith [hlt_k]
      have hmul := mul_lt_mul_of_pos_right hk_gt hlog2
      have hγt : - γ * t = - (t / T₀ * Real.log 2) := by
        dsimp only [γ]; ring
      linarith
    calc Real.exp ((k : ℝ) * (- Real.log 2))
        ≤ Real.exp (Real.log 2 + (- γ * t)) := Real.exp_le_exp.mpr hexp_ineq
      _ = Real.exp (Real.log 2) * Real.exp (- γ * t) := Real.exp_add _ _
      _ = 2 * Real.exp (- γ * t) := by rw [Real.exp_log zero_lt_two]
  calc |matrixExp (t • K) i j|
      ≤ C₀ * (1 / 2 : ℝ) ^ k := h1
    _ ≤ C₀ * (2 * Real.exp (- γ * t)) := mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le
    _ = (2 * C₀) * Real.exp (- γ * t) := by ring

/-! ## Private Section 4: Trial Fields, Integration by Parts, and CG Saddle Optimality -/

private lemma intervalIntegrable_of_L2 {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hg_meas : Measurable g)
    (hg_sq : IntegrableOn (fun z => (g z) ^ 2) (Ioi (0 : ℝ)) volume) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h1 : IntegrableOn (fun z => (g z) ^ 2) (Ioc a b) volume :=
    hg_sq.mono_set fun z hz => lt_of_le_of_lt ha hz.1
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) volume := integrableOn_const
  refine (h1.add h2).mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (g z), sq_abs (g z), sq_nonneg (|g z| - 1)]

private lemma l2_and_tendsto_of_tail_exp {g : ℝ → ℝ} {H α M₀ : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α) (hM₀ : 0 ≤ M₀)
    (hg_meas : Measurable g)
    (hg_head : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Ioc (0 : ℝ) H, |g z| ≤ B)
    (hg_tail : ∀ z : ℝ, H ≤ z → |g z| ≤ M₀ * Real.exp ((- α) * z)) :
    IntegrableOn (fun z => (g z) ^ 2) (Ioi (0 : ℝ)) volume ∧ Tendsto g atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := hg_head
  have hint_head : IntegrableOn (fun z => (g z) ^ 2) (Ioc (0 : ℝ) H) volume := by
    have hdom : IntegrableOn (fun _ : ℝ => B ^ 2) (Ioc (0 : ℝ) H) volume := integrableOn_const
    refine hdom.mono' (hg_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z hz) 2
  have hint_tail : IntegrableOn (fun z => (g z) ^ 2) (Ioi H) volume := by
    have hdom : IntegrableOn (fun z => M₀ ^ 2 * Real.exp ((- (2 * α)) * z)) (Ioi H) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : - (2 * α) < 0) H).const_mul (M₀ ^ 2)
    refine hdom.mono' (hg_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle := pow_le_pow_left₀ (abs_nonneg _) (hg_tail z (le_of_lt hz)) 2
    have hexp2 : (M₀ * Real.exp ((- α) * z)) ^ 2 = M₀ ^ 2 * Real.exp ((- (2 * α)) * z) := by
      rw [mul_pow, exp_pow_nat]
      congr 1
      push_cast
      ring_nf
    rwa [hexp2] at hle
  have hu : Ioc (0 : ℝ) H ∪ Ioi H = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hH
  have hint : IntegrableOn (fun z => (g z) ^ 2) (Ioi (0 : ℝ)) volume := by
    rw [← hu]
    exact hint_head.union hint_tail
  have htend_exp : Tendsto (fun z : ℝ => M₀ * Real.exp ((- α) * z)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atTop_atBot hα)))
  have htend_abs : Tendsto (fun z : ℝ => |g z|) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ htend_exp
    filter_upwards [eventually_ge_atTop H] with z hz
    exact hg_tail z hz
  have htend : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using htend_abs
  exact ⟨hint, htend⟩

private lemma isTrialField_zero {m : ℕ} :
    IsTrialField (fun _ (_ : Fin m) => (0 : ℝ)) (fun _ (_ : Fin m) => (0 : ℝ)) := by
  refine ⟨fun _ => continuousOn_const, fun _ => measurable_const, fun _ _ _ _ _ => by simp,
    fun _ => ?_, fun _ => ?_, fun _ => tendsto_const_nhds⟩
  · simpa using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi 0) volume)
  · simpa using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi 0) volume)

private lemma isTrialField_add {m : ℕ} {u u' v v' : ℝ → Fin m → ℝ}
    (hu : IsTrialField u u') (hv : IsTrialField v v') :
    IsTrialField (fun z i => u z i + v z i) (fun z i => u' z i + v' z i) := by
  refine ⟨fun i => (hu.1 i).add (hv.1 i), fun i => (hu.2.1 i).add (hv.2.1 i), ?_, ?_, ?_, ?_⟩
  · intro a b ha hab i
    have hiu := intervalIntegrable_of_L2 ha hab (hu.2.1 i) (hu.2.2.2.2.1 i)
    have hiv := intervalIntegrable_of_L2 ha hab (hv.2.1 i) (hv.2.2.2.2.1 i)
    rw [intervalIntegral.integral_add hiu hiv, ← hu.2.2.1 a b ha hab i, ← hv.2.2.1 a b ha hab i]
    ring
  · intro i
    have hdom := ((hu.2.2.2.1 i).const_mul 2).add ((hv.2.2.2.1 i).const_mul 2)
    have hmeas : AEStronglyMeasurable (fun z => (u z i + v z i) ^ 2)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable
        (((hu.1 i).add (hv.1 i)).pow 2 |>.mono Ioi_subset_Ici_self) measurableSet_Ioi
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (u z i + v z i))]
    nlinarith [sq_nonneg (u z i - v z i)]
  · intro i
    have hdom := ((hu.2.2.2.2.1 i).const_mul 2).add ((hv.2.2.2.2.1 i).const_mul 2)
    have hmeas : AEStronglyMeasurable (fun z => (u' z i + v' z i) ^ 2)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((hu.2.1 i).add (hv.2.1 i)).pow_const 2).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (u' z i + v' z i))]
    nlinarith [sq_nonneg (u' z i - v' z i)]
  · intro i
    simpa using (hu.2.2.2.2.2 i).add (hv.2.2.2.2.2 i)

private lemma isTrialField_const_mul {m : ℕ} (c : ℝ) {u u' : ℝ → Fin m → ℝ}
    (hu : IsTrialField u u') :
    IsTrialField (fun z i => c * u z i) (fun z i => c * u' z i) := by
  refine ⟨fun i => continuousOn_const.mul (hu.1 i), fun i => measurable_const.mul (hu.2.1 i),
    ?_, ?_, ?_, ?_⟩
  · intro a b ha hab i
    rw [intervalIntegral.integral_const_mul, ← hu.2.2.1 a b ha hab i]
    ring
  · intro i
    have heq : (fun z => (c * u z i) ^ 2) = fun z => c ^ 2 * (u z i) ^ 2 := by ext z; ring
    rw [heq]
    exact (hu.2.2.2.1 i).const_mul (c ^ 2)
  · intro i
    have heq : (fun z => (c * u' z i) ^ 2) = fun z => c ^ 2 * (u' z i) ^ 2 := by ext z; ring
    rw [heq]
    exact (hu.2.2.2.2.1 i).const_mul (c ^ 2)
  · intro i
    simpa using (tendsto_const_nhds.mul (hu.2.2.2.2.2 i))

private lemma isTrialField_sub {m : ℕ} {u u' v v' : ℝ → Fin m → ℝ}
    (hu : IsTrialField u u') (hv : IsTrialField v v') :
    IsTrialField (fun z i => u z i - v z i) (fun z i => u' z i - v' z i) := by
  have h := isTrialField_add hu (isTrialField_const_mul (-1) hv)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

private lemma isTrialField_finsetSum {m : ℕ} {ι : Type*} (s : Finset ι)
    {u u' : ι → ℝ → Fin m → ℝ} (hu : ∀ j ∈ s, IsTrialField (u j) (u' j)) :
    IsTrialField (fun z i => ∑ j ∈ s, u j z i) (fun z i => ∑ j ∈ s, u' j z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrialField_zero
  | insert j₀ s' hj₀ ih =>
      simp_rw [Finset.sum_insert hj₀]
      exact isTrialField_add (hu j₀ (Finset.mem_insert_self j₀ s'))
        (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_mul_bdd_L2 {a g₁ g₂ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ioi (0 : ℝ))))
    (ha_bdd : ∀ z ∈ Ioi (0 : ℝ), |a z| ≤ C)
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioi (0 : ℝ))))
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioi (0 : ℝ))))
    (hg₁_sq : IntegrableOn (fun z => (g₁ z) ^ 2) (Ioi (0 : ℝ)) volume)
    (hg₂_sq : IntegrableOn (fun z => (g₂ z) ^ 2) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun z => g₁ z * a z * g₂ z) (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun z => C * ((g₁ z) ^ 2 + (g₂ z) ^ 2)) (Ioi (0 : ℝ)) volume :=
    (hg₁_sq.add hg₂_sq).const_mul C
  refine hdom.mono' ((hg₁_meas.mul ha_meas).mul hg₂_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hprod : |g₁ z| * |g₂ z| ≤ (g₁ z) ^ 2 + (g₂ z) ^ 2 := by
    nlinarith [abs_nonneg (g₁ z), abs_nonneg (g₂ z), sq_abs (g₁ z), sq_abs (g₂ z),
      sq_nonneg (|g₁ z| - |g₂ z|)]
  calc |g₁ z| * |a z| * |g₂ z|
      = |a z| * (|g₁ z| * |g₂ z|) := by ring
    _ ≤ C * ((g₁ z) ^ 2 + (g₂ z) ^ 2) :=
        mul_le_mul (ha_bdd z hz) hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC

private lemma isTrialField_ibp_coord {m : ℕ} {u u' v v' : ℝ → Fin m → ℝ}
    (hu : IsTrialField u u') (hv : IsTrialField v v') (i : Fin m) :
    IntegrableOn (fun z => u' z i * v z i + u z i * v' z i) (Ioi (0 : ℝ)) volume ∧
    ∫ z in Ioi (0 : ℝ), (u' z i * v z i + u z i * v' z i) = - (u 0 i * v 0 i) := by
  have hu_ae : AEStronglyMeasurable (fun z => u z i) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable ((hu.1 i).mono Ioi_subset_Ici_self) measurableSet_Ioi
  have hv_ae : AEStronglyMeasurable (fun z => v z i) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable ((hv.1 i).mono Ioi_subset_Ici_self) measurableSet_Ioi
  have hint1 : IntegrableOn (fun z => u' z i * v z i) (Ioi (0 : ℝ)) volume := by
    simpa only [mul_one] using integrableOn_mul_bdd_L2 (a := fun _ => 1) zero_le_one
      aestronglyMeasurable_const (fun _ _ => by norm_num)
      (hu.2.1 i).aestronglyMeasurable hv_ae (hu.2.2.2.2.1 i) (hv.2.2.2.1 i)
  have hint2 : IntegrableOn (fun z => u z i * v' z i) (Ioi (0 : ℝ)) volume := by
    simpa only [mul_one] using integrableOn_mul_bdd_L2 (a := fun _ => 1) zero_le_one
      aestronglyMeasurable_const (fun _ _ => by norm_num)
      hu_ae (hv.2.1 i).aestronglyMeasurable (hu.2.2.2.1 i) (hv.2.2.2.2.1 i)
  have hint : IntegrableOn (fun z => u' z i * v z i + u z i * v' z i) (Ioi (0 : ℝ)) volume :=
    hint1.add hint2
  refine ⟨hint, ?_⟩
  have hfin : ∀ b : ℝ, 0 < b →
      ∫ z in (0 : ℝ)..b, (u' z i * v z i + u z i * v' z i) = u b i * v b i - u 0 i * v 0 i := by
    intro b hb
    let f : ℝ → ℝ := fun z => u z i
    let g : ℝ → ℝ := fun z => v z i
    have hiu := intervalIntegrable_of_L2 le_rfl hb.le (hu.2.1 i) (hu.2.2.2.2.1 i)
    have hiv := intervalIntegrable_of_L2 le_rfl hb.le (hv.2.1 i) (hv.2.2.2.2.1 i)
    have hfeq : ∀ x ∈ Icc (0 : ℝ) b, f x = u 0 i + ∫ z in (0 : ℝ)..x, u' z i := by
      intro x hx
      have h := hu.2.2.1 0 x le_rfl hx.1 i
      dsimp only [f]
      linarith
    have hgeq : ∀ x ∈ Icc (0 : ℝ) b, g x = v 0 i + ∫ z in (0 : ℝ)..x, v' z i := by
      intro x hx
      have h := hv.2.2.1 0 x le_rfl hx.1 i
      dsimp only [g]
      linarith
    have hf_ac : AbsolutelyContinuousOnInterval f 0 b := by
      have hac1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u 0 i) 0 b :=
        (LipschitzWith.const (u 0 i)).lipschitzOnWith.absolutelyContinuousOnInterval
      have hac2 : AbsolutelyContinuousOnInterval (fun x : ℝ => ∫ z in (0 : ℝ)..x, u' z i) 0 b :=
        hiu.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
      refine (hac1.add hac2).congr ?_
      rw [uIcc_of_le hb.le]
      intro x hx
      exact (hfeq x hx).symm
    have hg_ac : AbsolutelyContinuousOnInterval g 0 b := by
      have hac1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => v 0 i) 0 b :=
        (LipschitzWith.const (v 0 i)).lipschitzOnWith.absolutelyContinuousOnInterval
      have hac2 : AbsolutelyContinuousOnInterval (fun x : ℝ => ∫ z in (0 : ℝ)..x, v' z i) 0 b :=
        hiv.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
      refine (hac1.add hac2).congr ?_
      rw [uIcc_of_le hb.le]
      intro x hx
      exact (hgeq x hx).symm
    have hne_b : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
    have hae_deriv : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (0 : ℝ) b →
        u' x i * g x + f x * v' x i = deriv f x * g x + f x * deriv g x := by
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hiu,
        IntervalIntegrable.ae_hasDerivAt_integral hiv, hne_b]
        with x hdu hdv hxb hx_mem
      rw [uIoc_of_le hb.le] at hx_mem
      have hx_lt : x < b := lt_of_le_of_ne hx_mem.2 hxb
      have hx_uIcc : x ∈ uIcc (0 : ℝ) b := by
        rw [uIcc_of_le hb.le]; exact ⟨hx_mem.1.le, hx_mem.2⟩
      have h0_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) b := by
        rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩
      have hdu0 : HasDerivAt (fun t => u 0 i + ∫ z in (0 : ℝ)..t, u' z i) (u' x i) x := by
        simpa using (hdu hx_uIcc 0 h0_uIcc).const_add (u 0 i)
      have hdf : HasDerivAt f (u' x i) x := by
        refine hdu0.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx_mem.1 hx_lt] with t ht
        exact hfeq t ⟨ht.1.le, ht.2.le⟩
      have hdv0 : HasDerivAt (fun t => v 0 i + ∫ z in (0 : ℝ)..t, v' z i) (v' x i) x := by
        simpa using (hdv hx_uIcc 0 h0_uIcc).const_add (v 0 i)
      have hdg : HasDerivAt g (v' x i) x := by
        refine hdv0.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx_mem.1 hx_lt] with t ht
        exact hgeq t ⟨ht.1.le, ht.2.le⟩
      rw [hdf.deriv, hdg.deriv]
    rw [intervalIntegral.integral_congr_ae hae_deriv, hf_ac.integral_deriv_mul_eq_sub hg_ac]
  have htend1 : Tendsto (fun b : ℝ => ∫ z in (0 : ℝ)..b, (u' z i * v z i + u z i * v' z i))
      atTop (𝓝 (∫ z in Ioi (0 : ℝ), (u' z i * v z i + u z i * v' z i))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have htend2 : Tendsto (fun b : ℝ => u b i * v b i - u 0 i * v 0 i)
      atTop (𝓝 (- (u 0 i * v 0 i))) := by
    simpa using ((hu.2.2.2.2.2 i).mul (hv.2.2.2.2.2 i)).sub_const (u 0 i * v 0 i)
  have htend1' : Tendsto (fun b : ℝ => ∫ z in (0 : ℝ)..b, (u' z i * v z i + u z i * v' z i))
      atTop (𝓝 (- (u 0 i * v 0 i))) := by
    refine htend2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact (hfin b hb).symm
  exact tendsto_nhds_unique htend1 htend1'

private lemma cg_quad_integrableOn {m : ℕ}
    {A : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA_meas : ∀ p q, Measurable (fun z => A z p q))
    (hA_bdd : ∀ z p q, |A z p q| ≤ C)
    {w₁ w₂ : ℝ → Fin m ⊕ Fin m → ℝ}
    (hw₁_meas : ∀ p, AEStronglyMeasurable (fun z => w₁ z p) (volume.restrict (Ioi (0 : ℝ))))
    (hw₂_meas : ∀ p, AEStronglyMeasurable (fun z => w₂ z p) (volume.restrict (Ioi (0 : ℝ))))
    (hw₁_sq : ∀ p, IntegrableOn (fun z => (w₁ z p) ^ 2) (Ioi (0 : ℝ)) volume)
    (hw₂_sq : ∀ p, IntegrableOn (fun z => (w₂ z p) ^ 2) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun z => (w₁ z) ⬝ᵥ ((A z) *ᵥ (w₂ z))) (Ioi (0 : ℝ)) volume := by
  have heq : (fun z => (w₁ z) ⬝ᵥ ((A z) *ᵥ (w₂ z))) =
      fun z => ∑ p : Fin m ⊕ Fin m, ∑ q : Fin m ⊕ Fin m, w₁ z p * A z p q * w₂ z q := by
    ext z
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [heq]
  refine integrable_finsetSum Finset.univ fun p _ => ?_
  refine integrable_finsetSum Finset.univ fun q _ => ?_
  exact integrableOn_mul_bdd_L2 hC (hA_meas p q).aestronglyMeasurable
    (fun z _ => hA_bdd z p q) (hw₁_meas p) (hw₂_meas q) (hw₁_sq p) (hw₂_sq q)

private lemma sum_elim_trial_meas_sq {m : ℕ} {u u' v v' : ℝ → Fin m → ℝ}
    (hu : IsTrialField u u') (hv : IsTrialField v v') :
    (∀ p : Fin m ⊕ Fin m,
      AEStronglyMeasurable (fun z => Sum.elim (u z) (v z) p) (volume.restrict (Ioi (0 : ℝ)))) ∧
    (∀ p : Fin m ⊕ Fin m,
      IntegrableOn (fun z => (Sum.elim (u z) (v z) p) ^ 2) (Ioi (0 : ℝ)) volume) ∧
    (∀ p : Fin m ⊕ Fin m,
      AEStronglyMeasurable (fun z => Sum.elim (u' z) (v' z) p) (volume.restrict (Ioi (0 : ℝ)))) ∧
    (∀ p : Fin m ⊕ Fin m,
      IntegrableOn (fun z => (Sum.elim (u' z) (v' z) p) ^ 2) (Ioi (0 : ℝ)) volume) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact ContinuousOn.aestronglyMeasurable ((hu.1 i).mono Ioi_subset_Ici_self) measurableSet_Ioi
    · exact ContinuousOn.aestronglyMeasurable ((hv.1 i).mono Ioi_subset_Ici_self) measurableSet_Ioi
  · rintro (i | i)
    · exact hu.2.2.2.1 i
    · exact hv.2.2.2.1 i
  · rintro (i | i)
    · exact (hu.2.1 i).aestronglyMeasurable
    · exact (hv.2.1 i).aestronglyMeasurable
  · rintro (i | i)
    · exact hu.2.2.2.2.1 i
    · exact hv.2.2.2.2.1 i

private lemma cg_saddle_optimality {m : ℕ} (P : StrohProfile m)
    {η : ℝ} (hη : 0 < η)
    {v_e f_o v_e' f_o' f_e v_o f_e' v_o' : ℝ → Fin m → ℝ}
    (hve : IsTrialField v_e v_e') (hfo : IsTrialField f_o f_o')
    (hfe : IsTrialField f_e f_e') (hvo : IsTrialField v_o v_o')
    (hfo0 : f_o 0 = 0)
    (hcg1 : ∀ z : ℝ, 0 < z →
      Sum.elim (f_o' z) (v_e' z) = - (η • (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))))
    (hcg2 : ∀ z : ℝ, 0 < z →
      Sum.elim (f_e' z) (v_o' z) = - (η • (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z)))) :
    cgDirichlet P η v_e f_o v_e' f_o' = (v_e 0) ⬝ᵥ (f_e 0) ∧
    cgThomson P η f_e v_o f_e' v_o' = (v_e 0) ⬝ᵥ (f_e 0) ∧
    (∀ v_e1 f_o1 v_e1' f_o1' : ℝ → Fin m → ℝ,
      IsTrialField v_e1 v_e1' → IsTrialField f_o1 f_o1' →
      v_e1 0 = v_e 0 → f_o1 0 = 0 →
      (v_e 0) ⬝ᵥ (f_e 0) ≤ cgDirichlet P η v_e1 f_o1 v_e1' f_o1') ∧
    (∀ f_e1 v_o1 f_e1' v_o1' : ℝ → Fin m → ℝ,
      IsTrialField f_e1 f_e1' → IsTrialField v_o1 v_o1' →
      f_e1 0 = f_e 0 →
      (v_e 0) ⬝ᵥ (f_e 0) ≤ cgThomson P η f_e1 v_o1 f_e1' v_o1') := by
  obtain ⟨_, _, _, hQ_meas, hQinv_meas, _⟩ := stroh_blocks_measurable P
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hQ_props⟩ := stroh_uniform_bounds P
  have hc₂_nonneg : 0 ≤ c₂ := le_of_lt (lt_of_lt_of_le hc₁ hc₁₂)
  have hc₁inv_nonneg : 0 ≤ c₁⁻¹ := inv_nonneg.mpr hc₁.le
  obtain ⟨hwD_m, hwD_sq, _, _⟩ := sum_elim_trial_meas_sq hve hfo
  obtain ⟨_, _, hwDp_m, hwDp_sq⟩ := sum_elim_trial_meas_sq hfo hve
  obtain ⟨hwT_m, hwT_sq, _, _⟩ := sum_elim_trial_meas_sq hvo hfe
  obtain ⟨_, _, hwTp_m, hwTp_sq⟩ := sum_elim_trial_meas_sq hfe hvo
  have hQinv_wDp : ∀ z : ℝ, 0 < z →
      (P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z) = - (η • Sum.elim (v_o z) (f_e z)) := by
    intro z hz
    have hdet : IsUnit (P.energyMatrix z).det :=
      (Matrix.isUnit_iff_isUnit_det (P.energyMatrix z)).mp (hQ_props z).2.2.2.2.1.isUnit
    rw [hcg1 z hz, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hQinv_wTp : ∀ z : ℝ, 0 < z →
      (P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_e' z) (v_o' z) = - (η • Sum.elim (v_e z) (f_o z)) := by
    intro z hz
    have hdet : IsUnit (P.energyMatrix z).det :=
      (Matrix.isUnit_iff_isUnit_det (P.energyMatrix z)).mp (hQ_props z).2.2.2.2.1.isUnit
    rw [hcg2 z hz, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hibp_sum : ∀ {a a' b b' c c' d d' : ℝ → Fin m → ℝ}
      (ha : IsTrialField a a') (hb : IsTrialField b b')
      (hc : IsTrialField c c') (hd : IsTrialField d d'),
      IntegrableOn (fun z => - (∑ i : Fin m, (a' z i * b z i + a z i * b' z i) +
        ∑ i : Fin m, (c' z i * d z i + c z i * d' z i))) (Ioi (0 : ℝ)) volume ∧
      ∫ z in Ioi (0 : ℝ), (- (∑ i : Fin m, (a' z i * b z i + a z i * b' z i) +
        ∑ i : Fin m, (c' z i * d z i + c z i * d' z i))) =
        (a 0) ⬝ᵥ (b 0) + (c 0) ⬝ᵥ (d 0) := by
    intro a a' b b' c c' d d' ha hb hc hd
    have h1 : IntegrableOn (fun z => ∑ i : Fin m, (a' z i * b z i + a z i * b' z i))
        (Ioi (0 : ℝ)) volume :=
      integrable_finsetSum Finset.univ fun i _ => (isTrialField_ibp_coord ha hb i).1
    have h2 : IntegrableOn (fun z => ∑ i : Fin m, (c' z i * d z i + c z i * d' z i))
        (Ioi (0 : ℝ)) volume :=
      integrable_finsetSum Finset.univ fun i _ => (isTrialField_ibp_coord hc hd i).1
    refine ⟨(h1.add h2).neg, ?_⟩
    rw [integral_neg, integral_add h1 h2,
      integral_finsetSum Finset.univ (fun i _ => (isTrialField_ibp_coord ha hb i).1),
      integral_finsetSum Finset.univ (fun i _ => (isTrialField_ibp_coord hc hd i).1)]
    simp_rw [(isTrialField_ibp_coord ha hb _).2, (isTrialField_ibp_coord hc hd _).2,
      Finset.sum_neg_distrib, dotProduct]
    ring
  have hvalD : cgDirichlet P η v_e f_o v_e' f_o' = (v_e 0) ⬝ᵥ (f_e 0) := by
    unfold cgDirichlet
    have hcongr : EqOn
        (fun z =>
          let Q := P.energyMatrix z
          let Qinv := Q⁻¹
          let w := Sum.elim (v_e z) (f_o z)
          let w' := Sum.elim (f_o' z) (v_e' z)
          η * (w ⬝ᵥ (Q *ᵥ w)) + (1 / η) * (w' ⬝ᵥ (Qinv *ᵥ w')))
        (fun z => - (∑ i : Fin m, (v_e' z i * f_e z i + v_e z i * f_e' z i) +
          ∑ i : Fin m, (v_o' z i * f_o z i + v_o z i * f_o' z i)))
        (Ioi (0 : ℝ)) := by
      intro z hz
      dsimp only
      have ht1 : η * (Sum.elim (v_e z) (f_o z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) =
          - (v_e z ⬝ᵥ f_e' z + f_o z ⬝ᵥ v_o' z) := by
        have h2 : η • (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z)) =
            - Sum.elim (f_e' z) (v_o' z) := by
          rw [hcg2 z hz, neg_neg]
        calc η * (Sum.elim (v_e z) (f_o z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z)))
            = Sum.elim (v_e z) (f_o z) ⬝ᵥ (η • (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) := by
              rw [dotProduct_smul, smul_eq_mul]
          _ = Sum.elim (v_e z) (f_o z) ⬝ᵥ (- Sum.elim (f_e' z) (v_o' z)) := by rw [h2]
          _ = - (v_e z ⬝ᵥ f_e' z + f_o z ⬝ᵥ v_o' z) := by
              rw [dotProduct_neg, Matrix.dotProduct_block]; rfl
      have ht2 : (1 / η) * (Sum.elim (f_o' z) (v_e' z) ⬝ᵥ
            ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z))) =
          - (f_o' z ⬝ᵥ v_o z + v_e' z ⬝ᵥ f_e z) := by
        rw [hQinv_wDp z hz, dotProduct_neg, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_block]
        have hη_ne : η ≠ 0 := hη.ne'
        have hsimp : Sum.elim (f_o' z) (v_e' z) ∘ Sum.inl = f_o' z := rfl
        have hsimp2 : Sum.elim (f_o' z) (v_e' z) ∘ Sum.inr = v_e' z := rfl
        have hsimp3 : Sum.elim (v_o z) (f_e z) ∘ Sum.inl = v_o z := rfl
        have hsimp4 : Sum.elim (v_o z) (f_e z) ∘ Sum.inr = f_e z := rfl
        rw [hsimp, hsimp2, hsimp3, hsimp4]
        field_simp
      rw [ht1, ht2, ← neg_add]
      congr 1
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, (hibp_sum hve hfe hvo hfo).2,
      hfo0, dotProduct_zero, add_zero]
  have hvalT : cgThomson P η f_e v_o f_e' v_o' = (v_e 0) ⬝ᵥ (f_e 0) := by
    unfold cgThomson
    have hcongr : EqOn
        (fun z =>
          let Q := P.energyMatrix z
          let Qinv := Q⁻¹
          let w := Sum.elim (v_o z) (f_e z)
          let w' := Sum.elim (f_e' z) (v_o' z)
          η * (w ⬝ᵥ (Q *ᵥ w)) + (1 / η) * (w' ⬝ᵥ (Qinv *ᵥ w')))
        (fun z => - (∑ i : Fin m, (v_e' z i * f_e z i + v_e z i * f_e' z i) +
          ∑ i : Fin m, (v_o' z i * f_o z i + v_o z i * f_o' z i)))
        (Ioi (0 : ℝ)) := by
      intro z hz
      dsimp only
      have ht1 : η * (Sum.elim (v_o z) (f_e z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) =
          - (v_o z ⬝ᵥ f_o' z + f_e z ⬝ᵥ v_e' z) := by
        have h1 : η • (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z)) =
            - Sum.elim (f_o' z) (v_e' z) := by
          rw [hcg1 z hz, neg_neg]
        calc η * (Sum.elim (v_o z) (f_e z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z)))
            = Sum.elim (v_o z) (f_e z) ⬝ᵥ (η • (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) := by
              rw [dotProduct_smul, smul_eq_mul]
          _ = Sum.elim (v_o z) (f_e z) ⬝ᵥ (- Sum.elim (f_o' z) (v_e' z)) := by rw [h1]
          _ = - (v_o z ⬝ᵥ f_o' z + f_e z ⬝ᵥ v_e' z) := by
              rw [dotProduct_neg, Matrix.dotProduct_block]; rfl
      have ht2 : (1 / η) * (Sum.elim (f_e' z) (v_o' z) ⬝ᵥ
            ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_e' z) (v_o' z))) =
          - (f_e' z ⬝ᵥ v_e z + v_o' z ⬝ᵥ f_o z) := by
        rw [hQinv_wTp z hz, dotProduct_neg, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_block]
        have hη_ne : η ≠ 0 := hη.ne'
        have hsimp : Sum.elim (f_e' z) (v_o' z) ∘ Sum.inl = f_e' z := rfl
        have hsimp2 : Sum.elim (f_e' z) (v_o' z) ∘ Sum.inr = v_o' z := rfl
        have hsimp3 : Sum.elim (v_e z) (f_o z) ∘ Sum.inl = v_e z := rfl
        have hsimp4 : Sum.elim (v_e z) (f_o z) ∘ Sum.inr = f_o z := rfl
        rw [hsimp, hsimp2, hsimp3, hsimp4]
        field_simp
      rw [ht1, ht2, ← neg_add]
      congr 1
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, (hibp_sum hve hfe hvo hfo).2,
      hfo0, dotProduct_zero, add_zero]
  refine ⟨hvalD, hvalT, ?_, ?_⟩
  · intro v_e1 f_o1 v_e1' f_o1' hve1 hfo1 hve1_0 hfo1_0
    let δv : ℝ → Fin m → ℝ := fun z i => v_e1 z i - v_e z i
    let δv' : ℝ → Fin m → ℝ := fun z i => v_e1' z i - v_e' z i
    let δf : ℝ → Fin m → ℝ := fun z i => f_o1 z i - f_o z i
    let δf' : ℝ → Fin m → ℝ := fun z i => f_o1' z i - f_o' z i
    have hδv : IsTrialField δv δv' := isTrialField_sub hve1 hve
    have hδf : IsTrialField δf δf' := isTrialField_sub hfo1 hfo
    have hδv0 : δv 0 = 0 := by ext i; simp [δv, hve1_0]
    have hδf0 : δf 0 = 0 := by ext i; simp [δf, hfo1_0, hfo0]
    obtain ⟨hδw_m, hδw_sq, _, _⟩ := sum_elim_trial_meas_sq hδv hδf
    obtain ⟨_, _, hδwp_m, hδwp_sq⟩ := sum_elim_trial_meas_sq hδf hδv
    let ID0 : ℝ → ℝ := fun z =>
      η * (Sum.elim (v_e z) (f_o z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) +
      (1 / η) * (Sum.elim (f_o' z) (v_e' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z)))
    let ID_cross : ℝ → ℝ := fun z =>
      2 * (η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) +
      (1 / η) * (Sum.elim (δf' z) (δv' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z))))
    let ID_δ : ℝ → ℝ := fun z =>
      η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (δv z) (δf z))) +
      (1 / η) * (Sum.elim (δf' z) (δv' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (δf' z) (δv' z)))
    have hint_ID0 : IntegrableOn ID0 (Ioi (0 : ℝ)) volume :=
      ((cg_quad_integrableOn hc₂_nonneg hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
        hwD_m hwD_m hwD_sq hwD_sq).const_mul η).add
      ((cg_quad_integrableOn hc₁inv_nonneg hQinv_meas (fun z => (hQ_props z).2.2.2.2.2.2.2.1)
        hwDp_m hwDp_m hwDp_sq hwDp_sq).const_mul (1 / η))
    have hint_cross : IntegrableOn ID_cross (Ioi (0 : ℝ)) volume :=
      (((cg_quad_integrableOn hc₂_nonneg hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
        hδw_m hwD_m hδw_sq hwD_sq).const_mul η).add
      ((cg_quad_integrableOn hc₁inv_nonneg hQinv_meas (fun z => (hQ_props z).2.2.2.2.2.2.2.1)
        hδwp_m hwDp_m hδwp_sq hwDp_sq).const_mul (1 / η))).const_mul 2
    have hint_δ : IntegrableOn ID_δ (Ioi (0 : ℝ)) volume :=
      ((cg_quad_integrableOn hc₂_nonneg hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
        hδw_m hδw_m hδw_sq hδw_sq).const_mul η).add
      ((cg_quad_integrableOn hc₁inv_nonneg hQinv_meas (fun z => (hQ_props z).2.2.2.2.2.2.2.1)
        hδwp_m hδwp_m hδwp_sq hδwp_sq).const_mul (1 / η))
    have hexpand : cgDirichlet P η v_e1 f_o1 v_e1' f_o1' =
        (∫ z in Ioi (0 : ℝ), ID0 z) + (∫ z in Ioi (0 : ℝ), ID_cross z) +
          (∫ z in Ioi (0 : ℝ), ID_δ z) := by
      unfold cgDirichlet
      have hint_0c : IntegrableOn (fun z => ID0 z + ID_cross z) (Ioi (0 : ℝ)) volume :=
        hint_ID0.add hint_cross
      rw [← integral_add hint_ID0 hint_cross, ← integral_add hint_0c hint_δ]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      dsimp only [ID0, ID_cross, ID_δ]
      have hw_split : Sum.elim (v_e1 z) (f_o1 z) =
          Sum.elim (v_e z) (f_o z) + Sum.elim (δv z) (δf z) := by
        ext (i | i) <;> simp [δv, δf] <;> ring
      have hwp_split : Sum.elim (f_o1' z) (v_e1' z) =
          Sum.elim (f_o' z) (v_e' z) + Sum.elim (δf' z) (δv' z) := by
        ext (i | i) <;> simp [δv', δf'] <;> ring
      have hQ_symm : (P.energyMatrix z).IsSymm := stroh_energyMatrix_isSymm P z
      rw [hw_split, hwp_split, quad_add_symm hQ_symm, quad_add_symm hQ_symm.inv]
      ring
    have hcross_zero : ∫ z in Ioi (0 : ℝ), ID_cross z = 0 := by
      have hcongr : EqOn ID_cross
          (fun z => 2 * (- (∑ i : Fin m, (δv' z i * f_e z i + δv z i * f_e' z i) +
            ∑ i : Fin m, (δf' z i * v_o z i + δf z i * v_o' z i)))) (Ioi (0 : ℝ)) := by
        intro z hz
        dsimp only [ID_cross]
        congr 1
        have ht1 : η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) =
            - (δv z ⬝ᵥ f_e' z + δf z ⬝ᵥ v_o' z) := by
          have h2 : η • (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z)) =
              - Sum.elim (f_e' z) (v_o' z) := by
            rw [hcg2 z hz, neg_neg]
          calc η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z)))
              = Sum.elim (δv z) (δf z) ⬝ᵥ
                  (η • (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) := by
                rw [dotProduct_smul, smul_eq_mul]
            _ = Sum.elim (δv z) (δf z) ⬝ᵥ (- Sum.elim (f_e' z) (v_o' z)) := by rw [h2]
            _ = - (δv z ⬝ᵥ f_e' z + δf z ⬝ᵥ v_o' z) := by
                rw [dotProduct_neg, Matrix.dotProduct_block]; rfl
        have ht2 : (1 / η) * (Sum.elim (δf' z) (δv' z) ⬝ᵥ
              ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z))) =
            - (δf' z ⬝ᵥ v_o z + δv' z ⬝ᵥ f_e z) := by
          rw [hQinv_wDp z hz, dotProduct_neg, dotProduct_smul, smul_eq_mul,
            Matrix.dotProduct_block]
          have hη_ne : η ≠ 0 := hη.ne'
          have hsimp : Sum.elim (δf' z) (δv' z) ∘ Sum.inl = δf' z := rfl
          have hsimp2 : Sum.elim (δf' z) (δv' z) ∘ Sum.inr = δv' z := rfl
          have hsimp3 : Sum.elim (v_o z) (f_e z) ∘ Sum.inl = v_o z := rfl
          have hsimp4 : Sum.elim (v_o z) (f_e z) ∘ Sum.inr = f_e z := rfl
          rw [hsimp, hsimp2, hsimp3, hsimp4]
          field_simp
        rw [ht1, ht2, ← neg_add]
        congr 1
        simp only [dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        (hibp_sum hδv hfe hδf hvo).2, hδv0, hδf0, zero_dotProduct, zero_dotProduct]
      ring
    have hδ_nonneg : 0 ≤ ∫ z in Ioi (0 : ℝ), ID_δ z := by
      refine setIntegral_nonneg measurableSet_Ioi fun z _ => ?_
      dsimp only [ID_δ]
      have h1 : 0 ≤ Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (δv z) (δf z)) := by
        simpa using (hQ_props z).2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 ≤ Sum.elim (δf' z) (δv' z) ⬝ᵥ
          ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (δf' z) (δv' z)) := by
        simpa using (hQ_props z).2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      positivity
    have hID0_eq : ∫ z in Ioi (0 : ℝ), ID0 z = (v_e 0) ⬝ᵥ (f_e 0) := hvalD
    linarith
  · intro f_e1 v_o1 f_e1' v_o1' hfe1 hvo1 hfe1_0
    let δf : ℝ → Fin m → ℝ := fun z i => f_e1 z i - f_e z i
    let δf' : ℝ → Fin m → ℝ := fun z i => f_e1' z i - f_e' z i
    let δv : ℝ → Fin m → ℝ := fun z i => v_o1 z i - v_o z i
    let δv' : ℝ → Fin m → ℝ := fun z i => v_o1' z i - v_o' z i
    have hδf : IsTrialField δf δf' := isTrialField_sub hfe1 hfe
    have hδv : IsTrialField δv δv' := isTrialField_sub hvo1 hvo
    have hδf0 : δf 0 = 0 := by ext i; simp [δf, hfe1_0]
    obtain ⟨hδw_m, hδw_sq, _, _⟩ := sum_elim_trial_meas_sq hδv hδf
    obtain ⟨_, _, hδwp_m, hδwp_sq⟩ := sum_elim_trial_meas_sq hδf hδv
    let IT0 : ℝ → ℝ := fun z =>
      η * (Sum.elim (v_o z) (f_e z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) +
      (1 / η) * (Sum.elim (f_e' z) (v_o' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_e' z) (v_o' z)))
    let IT_cross : ℝ → ℝ := fun z =>
      2 * (η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) +
      (1 / η) * (Sum.elim (δf' z) (δv' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_e' z) (v_o' z))))
    let IT_δ : ℝ → ℝ := fun z =>
      η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (δv z) (δf z))) +
      (1 / η) * (Sum.elim (δf' z) (δv' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (δf' z) (δv' z)))
    have hint_IT0 : IntegrableOn IT0 (Ioi (0 : ℝ)) volume :=
      ((cg_quad_integrableOn hc₂_nonneg hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
        hwT_m hwT_m hwT_sq hwT_sq).const_mul η).add
      ((cg_quad_integrableOn hc₁inv_nonneg hQinv_meas (fun z => (hQ_props z).2.2.2.2.2.2.2.1)
        hwTp_m hwTp_m hwTp_sq hwTp_sq).const_mul (1 / η))
    have hint_cross : IntegrableOn IT_cross (Ioi (0 : ℝ)) volume :=
      (((cg_quad_integrableOn hc₂_nonneg hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
        hδw_m hwT_m hδw_sq hwT_sq).const_mul η).add
      ((cg_quad_integrableOn hc₁inv_nonneg hQinv_meas (fun z => (hQ_props z).2.2.2.2.2.2.2.1)
        hδwp_m hwTp_m hδwp_sq hwTp_sq).const_mul (1 / η))).const_mul 2
    have hint_δ : IntegrableOn IT_δ (Ioi (0 : ℝ)) volume :=
      ((cg_quad_integrableOn hc₂_nonneg hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
        hδw_m hδw_m hδw_sq hδw_sq).const_mul η).add
      ((cg_quad_integrableOn hc₁inv_nonneg hQinv_meas (fun z => (hQ_props z).2.2.2.2.2.2.2.1)
        hδwp_m hδwp_m hδwp_sq hδwp_sq).const_mul (1 / η))
    have hexpand : cgThomson P η f_e1 v_o1 f_e1' v_o1' =
        (∫ z in Ioi (0 : ℝ), IT0 z) + (∫ z in Ioi (0 : ℝ), IT_cross z) +
          (∫ z in Ioi (0 : ℝ), IT_δ z) := by
      unfold cgThomson
      have hint_0c : IntegrableOn (fun z => IT0 z + IT_cross z) (Ioi (0 : ℝ)) volume :=
        hint_IT0.add hint_cross
      rw [← integral_add hint_IT0 hint_cross, ← integral_add hint_0c hint_δ]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      dsimp only [IT0, IT_cross, IT_δ]
      have hw_split : Sum.elim (v_o1 z) (f_e1 z) =
          Sum.elim (v_o z) (f_e z) + Sum.elim (δv z) (δf z) := by
        ext (i | i) <;> simp [δv, δf] <;> ring
      have hwp_split : Sum.elim (f_e1' z) (v_o1' z) =
          Sum.elim (f_e' z) (v_o' z) + Sum.elim (δf' z) (δv' z) := by
        ext (i | i) <;> simp [δv', δf'] <;> ring
      have hQ_symm : (P.energyMatrix z).IsSymm := stroh_energyMatrix_isSymm P z
      rw [hw_split, hwp_split, quad_add_symm hQ_symm, quad_add_symm hQ_symm.inv]
      ring
    have hcross_zero : ∫ z in Ioi (0 : ℝ), IT_cross z = 0 := by
      have hcongr : EqOn IT_cross
          (fun z => 2 * (- (∑ i : Fin m, (δf' z i * v_e z i + δf z i * v_e' z i) +
            ∑ i : Fin m, (δv' z i * f_o z i + δv z i * f_o' z i)))) (Ioi (0 : ℝ)) := by
        intro z hz
        dsimp only [IT_cross]
        congr 1
        have ht1 : η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) =
            - (δv z ⬝ᵥ f_o' z + δf z ⬝ᵥ v_e' z) := by
          have h1 : η • (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z)) =
              - Sum.elim (f_o' z) (v_e' z) := by
            rw [hcg1 z hz, neg_neg]
          calc η * (Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z)))
              = Sum.elim (δv z) (δf z) ⬝ᵥ
                  (η • (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) := by
                rw [dotProduct_smul, smul_eq_mul]
            _ = Sum.elim (δv z) (δf z) ⬝ᵥ (- Sum.elim (f_o' z) (v_e' z)) := by rw [h1]
            _ = - (δv z ⬝ᵥ f_o' z + δf z ⬝ᵥ v_e' z) := by
                rw [dotProduct_neg, Matrix.dotProduct_block]; rfl
        have ht2 : (1 / η) * (Sum.elim (δf' z) (δv' z) ⬝ᵥ
              ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_e' z) (v_o' z))) =
            - (δf' z ⬝ᵥ v_e z + δv' z ⬝ᵥ f_o z) := by
          rw [hQinv_wTp z hz, dotProduct_neg, dotProduct_smul, smul_eq_mul,
            Matrix.dotProduct_block]
          have hη_ne : η ≠ 0 := hη.ne'
          have hsimp : Sum.elim (δf' z) (δv' z) ∘ Sum.inl = δf' z := rfl
          have hsimp2 : Sum.elim (δf' z) (δv' z) ∘ Sum.inr = δv' z := rfl
          have hsimp3 : Sum.elim (v_e z) (f_o z) ∘ Sum.inl = v_e z := rfl
          have hsimp4 : Sum.elim (v_e z) (f_o z) ∘ Sum.inr = f_o z := rfl
          rw [hsimp, hsimp2, hsimp3, hsimp4]
          field_simp
        rw [ht1, ht2, ← neg_add]
        congr 1
        simp only [dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        (hibp_sum hδf hve hδv hfo).2, hδf0, hfo0, zero_dotProduct, dotProduct_zero]
      ring
    have hδ_nonneg : 0 ≤ ∫ z in Ioi (0 : ℝ), IT_δ z := by
      refine setIntegral_nonneg measurableSet_Ioi fun z _ => ?_
      dsimp only [IT_δ]
      have h1 : 0 ≤ Sum.elim (δv z) (δf z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (δv z) (δf z)) := by
        simpa using (hQ_props z).2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 ≤ Sum.elim (δf' z) (δv' z) ⬝ᵥ
          ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (δf' z) (δv' z)) := by
        simpa using (hQ_props z).2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      positivity
    have hIT0_eq : ∫ z in Ioi (0 : ℝ), IT0 z = (v_e 0) ⬝ᵥ (f_e 0) := hvalT
    linarith

/-! ## Private Section 5: Real Forced Solutions on `[0, ∞)` and Theorem 4(c) -/

private lemma continuousOn_Ici_ite {H : ℝ} (hH : 0 ≤ H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) H))
    (hg : ContinuousOn g (Ici H))
    (hfg : f H = g H) :
    ContinuousOn (fun z => if z < H then f z else g z) (Ici (0 : ℝ)) := by
  let h : ℝ → ℝ := fun z => if z < H then f z else g z
  have hf' : ContinuousOn h (Icc (0 : ℝ) H) := by
    refine hf.congr fun z hz => ?_
    dsimp only [h]
    by_cases hlt : z < H
    · exact if_pos hlt
    · have heq : z = H := le_antisymm hz.2 (not_lt.mp hlt)
      rw [if_neg hlt, heq, hfg]
  have hg' : ContinuousOn h (Ici H) := by
    refine hg.congr fun z hz => ?_
    dsimp only [h]
    exact if_neg (not_lt.mpr hz)
  intro x hx
  rcases lt_trichotomy x H with hlt | rfl | hgt
  · have hmem : Icc (0 : ℝ) H ∈ 𝓝[Ici (0 : ℝ)] x := by
      refine mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))) ?_
      intro y hy
      exact ⟨hy.1, le_of_lt hy.2⟩
    exact (hf' x ⟨hx, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hmem
  · have hu : Icc (0 : ℝ) x ∪ Ici x = Ici (0 : ℝ) := Icc_union_Ici_eq_Ici hH
    rw [← hu]
    exact (hf' x ⟨hH, le_rfl⟩).union (hg' x le_rfl)
  · have hmem : Ici H ∈ 𝓝[Ici (0 : ℝ)] x :=
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hgt)
    exact (hg' x (le_of_lt hgt)).mono_of_mem_nhdsWithin hmem

private lemma stroh_real_mobility_props {m : ℕ} (P : StrohProfile m)
    {Z_dn : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    {η : ℝ} (hη : 0 < η) :
    let Φ_re : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      fun z => Matrix.of fun p q => (P.fundMat (η : ℂ) z p q).re
    let Y_re : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re
    let D_re : Matrix (Fin m) (Fin m) ℝ :=
      Z_dn * (Φ_re P.H).toBlocks₁₁ - (Φ_re P.H).toBlocks₂₁
    let N_re : Matrix (Fin m) (Fin m) ℝ :=
      (Φ_re P.H).toBlocks₂₂ - Z_dn * (Φ_re P.H).toBlocks₁₂
    (∀ z ∈ Icc (0 : ℝ) P.H, (Φ_re z).map Complex.ofReal = P.fundMat (η : ℂ) z) ∧
    Φ_re 0 = 1 ∧
    (∀ p q : Fin m ⊕ Fin m, ContinuousOn (fun z => Φ_re z p q) (Icc (0 : ℝ) P.H)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ P.H → ∀ p q : Fin m ⊕ Fin m,
      IntervalIntegrable (fun u => η * (P.strohMatrix u * Φ_re u) p q) volume a b) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ P.H → ∀ p q : Fin m ⊕ Fin m,
      Φ_re b p q - Φ_re a p q = ∫ u in a..b, η * (P.strohMatrix u * Φ_re u) p q) ∧
    P.mobility Z_dn (η : ℂ) = Y_re.map Complex.ofReal ∧
    (symPart Y_re).PosDef ∧
    IsUnit D_re.det ∧
    D_re * Y_re = N_re := by
  dsimp only
  let Φ_re : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fun z => Matrix.of fun p q => (P.fundMat (η : ℂ) z p q).re
  let Y_re : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re
  let D_re : Matrix (Fin m) (Fin m) ℝ :=
    Z_dn * (Φ_re P.H).toBlocks₁₁ - (Φ_re P.H).toBlocks₂₁
  let N_re : Matrix (Fin m) (Fin m) ℝ :=
    (Φ_re P.H).toBlocks₂₂ - Z_dn * (Φ_re P.H).toBlocks₁₂
  obtain ⟨_, _, _, _, _, hM_meas⟩ := stroh_blocks_measurable P
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hQ_props⟩ := stroh_uniform_bounds P
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let A_c : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    fun u => (η : ℂ) • (P.strohMatrix u).map Complex.ofReal
  have hAc_meas : ∀ p q, Measurable (fun u => A_c u p q) := by
    intro p q
    simp only [A_c, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hM_meas p q))
  have hAc_bdd : ∀ u ∈ Icc (0 : ℝ) P.H, ∀ p q, ‖A_c u p q‖ ≤ η * c₂ := by
    intro u _ p q
    simp only [A_c, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left ((hQ_props u).2.2.2.2.2.2.2.2 p q) hη.le
  have hΦ_real : ∀ z ∈ Icc (0 : ℝ) P.H, (Φ_re z).map Complex.ofReal = P.fundMat (η : ℂ) z := by
    intro z hz
    ext p q
    have hconj : P.fundMat (η : ℂ) z p q = starRingEnd ℂ (P.fundMat (η : ℂ) z p q) :=
      peanoBaker_conj P.hH.le (by positivity) hAc_meas hAc_bdd
        (fun u _ r s => by simp [A_c]) hz p q
    have him : (P.fundMat (η : ℂ) z p q).im = 0 := by
      have h1 := congrArg Complex.im hconj
      simp only [Complex.conj_im] at h1
      linarith
    simp only [Φ_re, Matrix.map_apply, Matrix.of_apply]
    exact Complex.ext rfl (by simp [him])
  have hΦ0 : Φ_re 0 = 1 := by
    ext p q
    have h0 : P.fundMat (η : ℂ) 0 = 1 := peanoBaker_zero A_c
    simp only [Φ_re, Matrix.of_apply, h0]
    by_cases h : p = q
    · subst h; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, h]
  obtain ⟨_, hvol, hac, _⟩ := peanoBaker_solves_ode P.hH.le (by positivity : 0 ≤ η * c₂)
    hAc_meas hAc_bdd
  have hΦ_cont : ∀ p q, ContinuousOn (fun z => Φ_re z p q) (Icc (0 : ℝ) P.H) := by
    intro p q
    have hc : ContinuousOn (fun z => P.fundMat (η : ℂ) z p q) (Icc (0 : ℝ) P.H) := by
      simpa only [StrohProfile.fundMat, uIcc_of_le P.hH.le] using (hac p q).continuousOn
    exact Complex.continuous_re.comp_continuousOn hc
  have h_int_H : ∀ p q : Fin m ⊕ Fin m,
      IntegrableOn (fun u => η * (P.strohMatrix u * Φ_re u) p q) (Ioc (0 : ℝ) P.H) volume := by
    intro p q
    have heq : (fun u => η * (P.strohMatrix u * Φ_re u) p q) =
        fun u => ∑ r : Fin m ⊕ Fin m, η * (P.strohMatrix u p r * Φ_re u r q) := by
      ext u; simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun r _ => ?_
    obtain ⟨Br, hBr⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ_cont r q)
    let B : ℝ := max Br 0
    have hB0 : 0 ≤ B := le_max_right Br 0
    have hdom : IntegrableOn (fun _ : ℝ => η * (c₂ * B)) (Ioc (0 : ℝ) P.H) volume :=
      integrableOn_const
    have haesm : AEStronglyMeasurable (fun u => η * (P.strohMatrix u p r * Φ_re u r q))
        (volume.restrict (Ioc (0 : ℝ) P.H)) :=
      aestronglyMeasurable_const.mul (((hM_meas p r).aestronglyMeasurable).mul
        (((hΦ_cont r q).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    refine hdom.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hη]
    have hu_icc : u ∈ Icc (0 : ℝ) P.H := ⟨hu.1.le, hu.2⟩
    have hΦ_le : |Φ_re u r q| ≤ B := by
      refine le_trans ?_ (le_max_left Br 0)
      simpa only [Real.norm_eq_abs] using hBr u hu_icc
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hQ_props u).2.2.2.2.2.2.2.2 p r) hΦ_le (abs_nonneg _)
        (le_of_lt (lt_of_lt_of_le hc₁ hc₁₂))) hη.le
  have hΦ_ivint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ P.H → ∀ p q : Fin m ⊕ Fin m,
      IntervalIntegrable (fun u => η * (P.strohMatrix u * Φ_re u) p q) volume a b := by
    intro a b ha hab hbH p q
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (h_int_H p q).mono_set fun u hu => ⟨lt_of_le_of_lt ha hu.1, le_trans hu.2 hbH⟩
  have hΦ_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ P.H → ∀ p q : Fin m ⊕ Fin m,
      Φ_re b p q - Φ_re a p q = ∫ u in a..b, η * (P.strohMatrix u * Φ_re u) p q := by
    intro a b ha hab hbH p q
    have hIntEq : ∀ z ∈ Icc (0 : ℝ) P.H,
        Φ_re z p q = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) p q +
          ∫ u in (0 : ℝ)..z, η * (P.strohMatrix u * Φ_re u) p q := by
      intro z hz
      have hv := hvol z hz p q
      have hLHS : P.fundMat (η : ℂ) z p q = ((Φ_re z p q : ℝ) : ℂ) := by
        rw [← hΦ_real z hz, Matrix.map_apply]
      have h1 : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) p q =
          (((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) p q : ℝ) : ℂ) := by
        by_cases h : p = q
        · subst h; simp [Matrix.one_apply]
        · simp [Matrix.one_apply, h]
      have hcongr : EqOn (fun u => (A_c u * P.fundMat (η : ℂ) u) p q)
          (fun u => ((η * (P.strohMatrix u * Φ_re u) p q : ℝ) : ℂ)) (uIcc (0 : ℝ) z) := by
        rw [uIcc_of_le hz.1]
        intro u hu
        have huH : u ∈ Icc (0 : ℝ) P.H := ⟨hu.1, le_trans hu.2 hz.2⟩
        change (A_c u * P.fundMat (η : ℂ) u) p q = _
        rw [← hΦ_real u huH]
        simp only [A_c, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, mul_assoc]
      change P.fundMat (η : ℂ) z p q = _ + ∫ u in (0 : ℝ)..z, (A_c u * P.fundMat (η : ℂ) u) p q at hv
      rw [hLHS, h1, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal,
        ← Complex.ofReal_add] at hv
      exact Complex.ofReal_inj.mp hv
    rw [hIntEq b ⟨le_trans ha hab, hbH⟩, hIntEq a ⟨ha, le_trans hab hbH⟩]
    have hsub := intervalIntegral.integral_interval_sub_left
      (hΦ_ivint 0 b le_rfl (le_trans ha hab) hbH p q)
      (hΦ_ivint 0 a le_rfl ha (le_trans hab hbH) p q)
    linarith
  have hmob_map : P.mobility Z_dn (η : ℂ) = (D_re⁻¹ * N_re).map Complex.ofReal := by
    unfold StrohProfile.mobility
    dsimp only
    rw [← hΦ_real P.H ⟨P.hH.le, le_rfl⟩]
    have hD_map : Z_dn.map Complex.ofReal * ((Φ_re P.H).map Complex.ofReal).toBlocks₁₁ -
          ((Φ_re P.H).map Complex.ofReal).toBlocks₂₁ = D_re.map Complex.ofReal := by
      ext i j; simp [D_re, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.mul_apply]
    have hN_map : ((Φ_re P.H).map Complex.ofReal).toBlocks₂₂ -
          Z_dn.map Complex.ofReal * ((Φ_re P.H).map Complex.ofReal).toBlocks₁₂ =
        N_re.map Complex.ofReal := by
      ext i j; simp [N_re, Matrix.toBlocks₂₂, Matrix.toBlocks₁₂, Matrix.mul_apply]
    rw [hD_map, hN_map, map_ofReal_inv]
    ext i j
    simp [Matrix.mul_apply]
  have hY_eq : Y_re = D_re⁻¹ * N_re := by
    ext i j
    simp only [Y_re, Matrix.of_apply, hmob_map, Matrix.map_apply, Complex.ofReal_re]
  have hY_real : P.mobility Z_dn (η : ℂ) = Y_re.map Complex.ofReal := by
    rw [hmob_map, hY_eq]
  obtain ⟨_, ⟨Z_up, hZup, _⟩, _, _⟩ := stroh_basement_impedances_existsUnique P
  obtain ⟨_, hY_pos_c, _, _, _⟩ := theorem_matrix_part_a P hZdn hZup
  have hYH_pd : (symPart Y_re).PosDef := by
    have hc : (hermPart (P.mobility Z_dn (η : ℂ))).PosDef :=
      hY_pos_c (η : ℂ) (by simpa using hη)
    rw [hY_real, hermPart_map_ofReal] at hc
    exact posDef_of_map_ofReal (symPart_isSymm Y_re) hc
  have hD_det : IsUnit D_re.det := by
    by_contra hnot
    have hDinv0 : D_re⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit D_re hnot
    have hY0 : Y_re = 0 := by rw [hY_eq, hDinv0, Matrix.zero_mul]
    have hYH0 : symPart Y_re = 0 := by ext i j; simp [symPart, hY0]
    let i₀ : Fin m := ⟨0, P.hm⟩
    let e₀ : Fin m → ℝ := Pi.single i₀ 1
    have he₀ : e₀ ≠ 0 := by
      intro h
      have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congrFun h i₀
      exact one_ne_zero h1
    have hpos := hYH_pd.dotProduct_mulVec_pos he₀
    rw [hYH0, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hDY : D_re * Y_re = N_re := by
    rw [hY_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D_re hD_det, Matrix.one_mul]
  exact ⟨hΦ_real, hΦ0, hΦ_cont, hΦ_ivint, hΦ_ftc, hY_real, hYH_pd, hD_det, hDY⟩

private lemma stroh_forced_trial {m : ℕ} (P : StrohProfile m)
    {Z_dn : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    {η : ℝ} (hη : 0 < η) (f₀ : Fin m → ℝ) :
    let Y_re : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re
    ∃ v_sol f_sol v_sol' f_sol' : ℝ → Fin m → ℝ,
      IsTrialField v_sol v_sol' ∧
      IsTrialField f_sol f_sol' ∧
      v_sol 0 = Y_re *ᵥ f₀ ∧
      f_sol 0 = f₀ ∧
      ∀ z : ℝ,
        v_sol' z = η • (P.Bblock z *ᵥ v_sol z - P.Sblock z *ᵥ f_sol z) ∧
        f_sol' z = η • (- P.Ablock z *ᵥ v_sol z + (P.Bblock z)ᵀ *ᵥ f_sol z) := by
  dsimp only
  let Φ_re : ℝ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fun z => Matrix.of fun p q => (P.fundMat (η : ℂ) z p q).re
  let Y_re : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re
  let D_re : Matrix (Fin m) (Fin m) ℝ :=
    Z_dn * (Φ_re P.H).toBlocks₁₁ - (Φ_re P.H).toBlocks₂₁
  let N_re : Matrix (Fin m) (Fin m) ℝ :=
    (Φ_re P.H).toBlocks₂₂ - Z_dn * (Φ_re P.H).toBlocks₁₂
  obtain ⟨_, hΦ0, hΦ_cont, hΦ_ivint, hΦ_ftc, _, _, _, hDY⟩ :=
    stroh_real_mobility_props P hZdn hη
  obtain ⟨hS_meas, hB_meas, hA_meas, _, _, hM_meas⟩ := stroh_blocks_measurable P
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hQ_props⟩ := stroh_uniform_bounds P
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let y₀ : Fin m ⊕ Fin m → ℝ := Sum.elim (Y_re *ᵥ f₀) f₀
  let v_H : Fin m → ℝ := ((Φ_re P.H) *ᵥ y₀) ∘ Sum.inl
  let f_H : Fin m → ℝ := ((Φ_re P.H) *ᵥ y₀) ∘ Sum.inr
  let K : Matrix (Fin m) (Fin m) ℝ := P.Bblock P.H - P.Sblock P.H * Z_dn
  have hmatch_fH : f_H = Z_dn *ᵥ v_H := by
    have hblocks : Φ_re P.H *ᵥ y₀ =
        Sum.elim ((Φ_re P.H).toBlocks₁₁ *ᵥ (Y_re *ᵥ f₀) + (Φ_re P.H).toBlocks₁₂ *ᵥ f₀)
          ((Φ_re P.H).toBlocks₂₁ *ᵥ (Y_re *ᵥ f₀) + (Φ_re P.H).toBlocks₂₂ *ᵥ f₀) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ_re P.H)]
      rw [Matrix.fromBlocks_mulVec]
      rfl
    have hvH_eq : v_H = ((Φ_re P.H).toBlocks₁₁ * Y_re + (Φ_re P.H).toBlocks₁₂) *ᵥ f₀ := by
      change (Φ_re P.H *ᵥ y₀) ∘ Sum.inl = _
      rw [hblocks, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rfl
    have hfH_eq : f_H = ((Φ_re P.H).toBlocks₂₁ * Y_re + (Φ_re P.H).toBlocks₂₂) *ᵥ f₀ := by
      change (Φ_re P.H *ᵥ y₀) ∘ Sum.inr = _
      rw [hblocks]
      change (Φ_re P.H).toBlocks₂₁ *ᵥ (Y_re *ᵥ f₀) + (Φ_re P.H).toBlocks₂₂ *ᵥ f₀ = _
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    have hsub : Z_dn *ᵥ v_H - f_H = 0 := by
      rw [hvH_eq, hfH_eq, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
      have hmat : Z_dn * ((Φ_re P.H).toBlocks₁₁ * Y_re + (Φ_re P.H).toBlocks₁₂) -
            ((Φ_re P.H).toBlocks₂₁ * Y_re + (Φ_re P.H).toBlocks₂₂) =
          D_re * Y_re - N_re := by
        dsimp only [D_re, N_re]
        rw [Matrix.mul_add, Matrix.sub_mul, ← Matrix.mul_assoc]
        ext i j; simp; ring
      rw [hmat, hDY, sub_self, Matrix.zero_mulVec]
    exact (sub_eq_zero.mp hsub).symm
  let v_raw : ℝ → Fin m → ℝ := fun t =>
    if t < P.H then ((Φ_re t) *ᵥ y₀) ∘ Sum.inl
    else matrixExp ((η * (t - P.H)) • K) *ᵥ v_H
  let f_raw : ℝ → Fin m → ℝ := fun t =>
    if t < P.H then ((Φ_re t) *ᵥ y₀) ∘ Sum.inr
    else Z_dn *ᵥ (matrixExp ((η * (t - P.H)) • K) *ᵥ v_H)
  let v_sol : ℝ → Fin m → ℝ := fun z => v_raw (max z 0)
  let f_sol : ℝ → Fin m → ℝ := fun z => f_raw (max z 0)
  let v_sol' : ℝ → Fin m → ℝ := fun z => η • (P.Bblock z *ᵥ v_sol z - P.Sblock z *ᵥ f_sol z)
  let f_sol' : ℝ → Fin m → ℝ := fun z => η • (- P.Ablock z *ᵥ v_sol z + (P.Bblock z)ᵀ *ᵥ f_sol z)
  have hK_cont_H : ∀ k j : Fin m,
      ContinuousOn (fun t : ℝ => matrixExp ((η * (t - P.H)) • K) k j) (Ici P.H) := by
    intro k j
    exact (matrixExp_continuousOn K k j).comp
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (fun t ht => mul_nonneg hη.le (sub_nonneg.mpr ht))
  have hv_raw_cont : ∀ i : Fin m, ContinuousOn (fun t => v_raw t i) (Ici (0 : ℝ)) := by
    intro i
    have hv_ite : (fun t => v_raw t i) = fun t =>
        if t < P.H then (((Φ_re t) *ᵥ y₀) ∘ Sum.inl) i
        else (matrixExp ((η * (t - P.H)) • K) *ᵥ v_H) i := by
      ext t
      by_cases hlt : t < P.H
      · simp only [v_raw, if_pos hlt]
      · simp only [v_raw, if_neg hlt]
    rw [hv_ite]
    refine continuousOn_Ici_ite P.hH.le ?_ ?_ ?_
    · simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun q _ =>
        (hΦ_cont (Sum.inl i) q).mul continuousOn_const
    · simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun j _ =>
        (hK_cont_H i j).mul continuousOn_const
    · have h0 : η * (P.H - P.H) = 0 := by ring
      rw [h0, zero_smul, matrixExp_zero, Matrix.one_mulVec]
  have hf_raw_cont : ∀ i : Fin m, ContinuousOn (fun t => f_raw t i) (Ici (0 : ℝ)) := by
    intro i
    have hf_ite : (fun t => f_raw t i) = fun t =>
        if t < P.H then (((Φ_re t) *ᵥ y₀) ∘ Sum.inr) i
        else (Z_dn *ᵥ (matrixExp ((η * (t - P.H)) • K) *ᵥ v_H)) i := by
      ext t
      by_cases hlt : t < P.H
      · simp only [f_raw, if_pos hlt]
      · simp only [f_raw, if_neg hlt]
    rw [hf_ite]
    refine continuousOn_Ici_ite P.hH.le ?_ ?_ ?_
    · simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun q _ =>
        (hΦ_cont (Sum.inr i) q).mul continuousOn_const
    · simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finsetSum Finset.univ fun k _ => continuousOn_const.mul ?_
      exact continuousOn_finsetSum Finset.univ fun j _ =>
        (hK_cont_H k j).mul continuousOn_const
    · have h0 : η * (P.H - P.H) = 0 := by ring
      rw [h0, zero_smul, matrixExp_zero, Matrix.one_mulVec, ← hmatch_fH]
  have hv_cont : ∀ i : Fin m, Continuous (fun z => v_sol z i) := fun i =>
    (hv_raw_cont i).comp_continuous (continuous_id.max continuous_const) (fun z => le_max_right z 0)
  have hf_cont : ∀ i : Fin m, Continuous (fun z => f_sol z i) := fun i =>
    (hf_raw_cont i).comp_continuous (continuous_id.max continuous_const) (fun z => le_max_right z 0)
  have hvp_meas : ∀ i : Fin m, Measurable (fun z => v_sol' z i) := by
    intro i
    simp only [v_sol', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine measurable_const.mul ((Finset.measurable_sum Finset.univ fun j _ =>
      (hB_meas i j).mul (hv_cont j).measurable).sub
      (Finset.measurable_sum Finset.univ fun j _ =>
        (hS_meas i j).mul (hf_cont j).measurable))
  have hfp_meas : ∀ i : Fin m, Measurable (fun z => f_sol' z i) := by
    intro i
    simp only [f_sol', Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.neg_apply, Matrix.transpose_apply]
    refine measurable_const.mul ((Finset.measurable_sum Finset.univ fun j _ =>
      (hA_meas i j).neg.mul (hv_cont j).measurable).add
      (Finset.measurable_sum Finset.univ fun j _ =>
        (hB_meas j i).mul (hf_cont j).measurable))
  let y_sol : ℝ → Fin m ⊕ Fin m → ℝ := fun z => Sum.elim (v_sol z) (f_sol z)
  let y_sol' : ℝ → Fin m ⊕ Fin m → ℝ := fun z => Sum.elim (v_sol' z) (f_sol' z)
  have hy_ode : ∀ z : ℝ, y_sol' z = η • (P.strohMatrix z *ᵥ y_sol z) := by
    intro z
    ext (i | i)
    · simp [y_sol', y_sol, v_sol', StrohProfile.strohMatrix, Matrix.fromBlocks_mulVec,
        Matrix.neg_mulVec, sub_eq_add_neg]
      ring
    · simp [y_sol', y_sol, f_sol', StrohProfile.strohMatrix, Matrix.fromBlocks_mulVec,
        Matrix.neg_mulVec]
      ring
  have hy_on_head : ∀ z ∈ Icc (0 : ℝ) P.H, y_sol z = (Φ_re z) *ᵥ y₀ := by
    intro z hz
    have hmax : max z 0 = z := max_eq_left hz.1
    ext (i | i)
    · dsimp only [y_sol, Sum.elim_inl, v_sol, v_raw]
      rw [hmax]
      by_cases hlt : z < P.H
      · rw [if_pos hlt]; rfl
      · have heq : z = P.H := le_antisymm hz.2 (not_lt.mp hlt)
        rw [if_neg hlt, heq]
        have h0 : η * (P.H - P.H) = 0 := by ring
        rw [h0, zero_smul, matrixExp_zero, Matrix.one_mulVec]
        rfl
    · dsimp only [y_sol, Sum.elim_inr, f_sol, f_raw]
      rw [hmax]
      by_cases hlt : z < P.H
      · rw [if_pos hlt]; rfl
      · have heq : z = P.H := le_antisymm hz.2 (not_lt.mp hlt)
        rw [if_neg hlt, heq]
        have h0 : η * (P.H - P.H) = 0 := by ring
        rw [h0, zero_smul, matrixExp_zero, Matrix.one_mulVec, ← hmatch_fH]
        rfl
  have hyp_ivint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ p : Fin m ⊕ Fin m,
      IntervalIntegrable (fun z => y_sol' z p) volume a b := by
    intro a b _ hab p
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have heq : (fun z => y_sol' z p) =
        fun z => ∑ q : Fin m ⊕ Fin m, η * (P.strohMatrix z p q * y_sol z q) := by
      ext z
      rw [hy_ode z]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun q _ => ?_
    have hq_cont : Continuous (fun z => y_sol z q) := by
      rcases q with j | j
      · exact hv_cont j
      · exact hf_cont j
    obtain ⟨Bq, hBq⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq_cont.continuousOn : ContinuousOn (fun z => y_sol z q) (Icc a b))
    let B : ℝ := max Bq 0
    have hdom : IntegrableOn (fun _ : ℝ => η * (c₂ * B)) (Ioc a b) volume := integrableOn_const
    have haesm : AEStronglyMeasurable (fun z => η * (P.strohMatrix z p q * y_sol z q))
        (volume.restrict (Ioc a b)) :=
      (measurable_const.mul ((hM_meas p q).mul hq_cont.measurable)).aestronglyMeasurable
    refine hdom.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hη]
    have hy_le : |y_sol z q| ≤ B := by
      refine le_trans ?_ (le_max_left Bq 0)
      simpa only [Real.norm_eq_abs] using hBq z ⟨hz.1.le, hz.2⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hQ_props z).2.2.2.2.2.2.2.2 p q) hy_le (abs_nonneg _) hc₂_pos.le) hη.le
  have hy_ftc_head : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ P.H → ∀ p : Fin m ⊕ Fin m,
      y_sol b p - y_sol a p = ∫ z in a..b, y_sol' z p := by
    intro a b ha hab hbH p
    rw [hy_on_head b ⟨le_trans ha hab, hbH⟩, hy_on_head a ⟨ha, le_trans hab hbH⟩]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    have hsum_eq : (∑ q : Fin m ⊕ Fin m, (Φ_re b p q * y₀ q - Φ_re a p q * y₀ q)) =
        ∑ q : Fin m ⊕ Fin m, ∫ z in a..b, (η * (P.strohMatrix z * Φ_re z) p q) * y₀ q := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← sub_mul, hΦ_ftc a b ha hab hbH p q, ← intervalIntegral.integral_mul_const]
    rw [hsum_eq, ← intervalIntegral.integral_finsetSum
      (fun q _ => (hΦ_ivint a b ha hab hbH p q).mul_const (y₀ q))]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    intro z hz
    have hzH : z ∈ Icc (0 : ℝ) P.H := ⟨le_trans ha hz.1, le_trans hz.2 hbH⟩
    change (∑ q : Fin m ⊕ Fin m, (η * (P.strohMatrix z * Φ_re z) p q) * y₀ q) = y_sol' z p
    rw [hy_ode z, hy_on_head z hzH, Matrix.mulVec_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hRicc : Z_dn * K = - P.Ablock P.H + (P.Bblock P.H)ᵀ * Z_dn := by
    have h1 : Z_dn * K = Z_dn * P.Bblock P.H - Z_dn * P.Sblock P.H * Z_dn := by
      dsimp only [K]
      rw [Matrix.mul_sub, Matrix.mul_assoc]
    rw [h1]
    ext r s
    have h0 := congrFun (congrFun hZdn.1 r) s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at h0 ⊢
    linarith
  have hy_ftc_tail : ∀ a b : ℝ, P.H ≤ a → a ≤ b → ∀ p : Fin m ⊕ Fin m,
      y_sol b p - y_sol a p = ∫ z in a..b, y_sol' z p := by
    intro a b haH hab p
    have hexp_ftc : ∀ k j : Fin m,
        matrixExp ((η * (b - P.H)) • K) k j - matrixExp ((η * (a - P.H)) • K) k j =
          ∫ z in a..b, ((η • K) * matrixExp ((η * (z - P.H)) • K)) k j := by
      intro k j
      have hsmul : ∀ t : ℝ, (η * t) • K = t • (η • K) := fun t => by
        rw [mul_comm η t, mul_smul]
      simp_rw [hsmul]
      rw [matrixExp_sub_eq_integral (η • K) (sub_nonneg.mpr haH) (sub_le_sub_right hab P.H) k j,
        ← intervalIntegral.integral_comp_sub_right
          (fun u => ((η • K) * matrixExp (u • (η • K))) k j) P.H]
    have hexp_ivint : ∀ k j : Fin m,
        IntervalIntegrable (fun z => ((η • K) * matrixExp ((η * (z - P.H)) • K)) k j)
          volume a b := by
      intro k j
      have hcont : ContinuousOn (fun z => ((η • K) * matrixExp ((η * (z - P.H)) • K)) k j)
          (Icc a b) := by
        simp only [Matrix.mul_apply]
        exact continuousOn_finsetSum Finset.univ fun l _ =>
          continuousOn_const.mul ((hK_cont_H l j).mono fun z hz => le_trans haH hz.1)
      exact (hcont.mono (by rw [uIcc_of_le hab])).intervalIntegrable
    have hbase_blocks : ∀ z : ℝ, P.H ≤ z →
        P.Sblock z = P.Sblock P.H ∧ P.Bblock z = P.Bblock P.H ∧ P.Ablock z = P.Ablock P.H := by
      intro z hz
      obtain ⟨hρz, hTz, hRz, hΓz⟩ := P.hbase z hz
      obtain ⟨hρH, hTH, hRH, hΓH⟩ := P.hbase P.H le_rfl
      refine ⟨?_, ?_, ?_⟩
      · simp only [StrohProfile.Sblock, hTz, hTH]
      · simp only [StrohProfile.Bblock, hTz, hTH, hRz, hRH]
      · simp only [StrohProfile.Ablock, hρz, hρH, hTz, hTH, hRz, hRH, hΓz, hΓH]
    have hv_tail_eq : ∀ z : ℝ, P.H ≤ z →
        v_sol z = matrixExp ((η * (z - P.H)) • K) *ᵥ v_H ∧
        f_sol z = Z_dn *ᵥ (matrixExp ((η * (z - P.H)) • K) *ᵥ v_H) := by
      intro z hz
      have hmax : max z 0 = z := max_eq_left (le_trans P.hH.le hz)
      have hnlt : ¬ z < P.H := not_lt.mpr hz
      exact ⟨by dsimp [v_sol, v_raw]; rw [hmax, if_neg hnlt],
             by dsimp [f_sol, f_raw]; rw [hmax, if_neg hnlt]⟩
    have hv_ftc : ∀ k : Fin m, v_sol b k - v_sol a k = ∫ z in a..b, v_sol' z k := by
      intro k
      rw [(hv_tail_eq b (le_trans haH hab)).1, (hv_tail_eq a haH).1]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin m, (matrixExp ((η * (b - P.H)) • K) k j * v_H j -
            matrixExp ((η * (a - P.H)) • K) k j * v_H j)) =
          ∑ j : Fin m, ∫ z in a..b,
            (((η • K) * matrixExp ((η * (z - P.H)) • K)) k j) * v_H j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sub_mul, hexp_ftc k j, ← intervalIntegral.integral_mul_const]
      rw [h1, ← intervalIntegral.integral_finsetSum
        (fun j _ => (hexp_ivint k j).mul_const (v_H j))]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      intro z hz
      have hzH : P.H ≤ z := le_trans haH hz.1
      obtain ⟨hSz, hBz, _⟩ := hbase_blocks z hzH
      obtain ⟨hvz, hfz⟩ := hv_tail_eq z hzH
      have hv' : v_sol' z = ((η • K) * matrixExp ((η * (z - P.H)) • K)) *ᵥ v_H := by
        change η • (P.Bblock z *ᵥ v_sol z - P.Sblock z *ᵥ f_sol z) =
          ((η • (P.Bblock P.H - P.Sblock P.H * Z_dn)) * matrixExp ((η * (z - P.H)) • K)) *ᵥ v_H
        rw [hBz, hSz, hvz, hfz]
        simp only [Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc]
      have hv'k := congrFun hv' k
      simp only [Matrix.mulVec, dotProduct] at hv'k
      exact hv'k.symm
    rcases p with k | i
    · exact hv_ftc k
    · change f_sol b i - f_sol a i = ∫ z in a..b, f_sol' z i
      rw [(hv_tail_eq b (le_trans haH hab)).2, (hv_tail_eq a haH).2,
        ← (hv_tail_eq b (le_trans haH hab)).1, ← (hv_tail_eq a haH).1]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      have h1 : (∑ k : Fin m, (Z_dn i k * v_sol b k - Z_dn i k * v_sol a k)) =
          ∑ k : Fin m, ∫ z in a..b, Z_dn i k * v_sol' z k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_sub, hv_ftc k, ← intervalIntegral.integral_const_mul]
      have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          IntervalIntegrable (fun z => Z_dn i k * v_sol' z k) volume a b :=
        fun k _ => (hyp_ivint a b (le_trans P.hH.le haH) hab (Sum.inl k)).const_mul (Z_dn i k)
      rw [h1, ← intervalIntegral.integral_finsetSum hint_k]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hab]
      intro z hz
      have hzH : P.H ≤ z := le_trans haH hz.1
      obtain ⟨hSz, hBz, hAz⟩ := hbase_blocks z hzH
      obtain ⟨hvz, hfz⟩ := hv_tail_eq z hzH
      have hf_eq_Zv : f_sol z = Z_dn *ᵥ v_sol z := by rw [hfz, ← hvz]
      have hf' : f_sol' z = Z_dn *ᵥ v_sol' z := by
        change η • (- P.Ablock z *ᵥ v_sol z + (P.Bblock z)ᵀ *ᵥ f_sol z) =
          Z_dn *ᵥ (η • (P.Bblock z *ᵥ v_sol z - P.Sblock z *ᵥ f_sol z))
        rw [hAz, hBz, hSz, hf_eq_Zv]
        calc η • (- P.Ablock P.H *ᵥ v_sol z + (P.Bblock P.H)ᵀ *ᵥ (Z_dn *ᵥ v_sol z))
            = η • ((- P.Ablock P.H + (P.Bblock P.H)ᵀ * Z_dn) *ᵥ v_sol z) := by
              rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
          _ = η • ((Z_dn * K) *ᵥ v_sol z) := by rw [hRicc]
          _ = Z_dn *ᵥ (η • (P.Bblock P.H *ᵥ v_sol z - P.Sblock P.H *ᵥ (Z_dn *ᵥ v_sol z))) := by
              dsimp only [K]
              simp only [Matrix.mul_sub, Matrix.sub_mulVec,
                Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      have hf'i := congrFun hf' i
      simp only [Matrix.mulVec, dotProduct] at hf'i
      exact hf'i.symm
  have hy_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ p : Fin m ⊕ Fin m,
      y_sol b p - y_sol a p = ∫ z in a..b, y_sol' z p := by
    intro a b ha hab p
    by_cases hbH : b ≤ P.H
    · exact hy_ftc_head a b ha hab hbH p
    · push_neg at hbH
      by_cases haH : P.H ≤ a
      · exact hy_ftc_tail a b haH hab p
      · push_neg at haH
        have h1 := hy_ftc_head a P.H ha haH.le le_rfl p
        have h2 := hy_ftc_tail P.H b le_rfl hbH.le p
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hyp_ivint a P.H ha haH.le p) (hyp_ivint P.H b P.hH.le hbH.le p)
        linarith
  obtain ⟨Ce, γe, hCe_pos, hγe_pos, hKe_decay⟩ := matrixExp_exp_decay P.hm hZdn.2
  let M_v : ℝ := Ce * Real.exp (γe * η * P.H) * (∑ j : Fin m, |v_H j|)
  have hMv_nonneg : 0 ≤ M_v := by
    refine mul_nonneg (mul_nonneg hCe_pos.le (Real.exp_nonneg _)) ?_
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  let M_f : ℝ := (1 + ∑ r : Fin m, ∑ s : Fin m, |Z_dn r s|) * M_v
  have hMf_nonneg : 0 ≤ M_f := by
    refine mul_nonneg ?_ hMv_nonneg
    have hs : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |Z_dn r s| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
    linarith
  have hv_tail_bdd : ∀ z : ℝ, P.H ≤ z → ∀ i : Fin m,
      |v_sol z i| ≤ M_f * Real.exp ((- (γe * η)) * z) := by
    intro z hz i
    have hmax : max z 0 = z := max_eq_left (le_trans P.hH.le hz)
    have hnlt : ¬ z < P.H := not_lt.mpr hz
    have hvz : v_sol z i = (matrixExp ((η * (z - P.H)) • K) *ᵥ v_H) i := by
      dsimp [v_sol, v_raw]; rw [hmax, if_neg hnlt]
    rw [hvz, Matrix.mulVec, dotProduct]
    have ht0 : 0 ≤ η * (z - P.H) := mul_nonneg hη.le (sub_nonneg.mpr hz)
    calc |∑ j : Fin m, matrixExp ((η * (z - P.H)) • K) i j * v_H j|
        ≤ ∑ j : Fin m, |matrixExp ((η * (z - P.H)) • K) i j| * |v_H j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ j : Fin m, (Ce * Real.exp (- γe * (η * (z - P.H)))) * |v_H j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (hKe_decay _ ht0 i j) (abs_nonneg _)
      _ = M_v * Real.exp ((- (γe * η)) * z) := by
          rw [← Finset.mul_sum]
          have hexp : Real.exp (- γe * (η * (z - P.H))) =
              Real.exp (γe * η * P.H) * Real.exp ((- (γe * η)) * z) := by
            rw [← Real.exp_add]; ring_nf
          rw [hexp]; dsimp only [M_v]; ring
      _ ≤ M_f * Real.exp ((- (γe * η)) * z) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have hs : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |Z_dn r s| :=
            Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
          rw [(rfl : M_f = (1 + ∑ r : Fin m, ∑ s : Fin m, |Z_dn r s|) * M_v)]
          nlinarith
  have hf_tail_bdd : ∀ z : ℝ, P.H ≤ z → ∀ i : Fin m,
      |f_sol z i| ≤ M_f * Real.exp ((- (γe * η)) * z) := by
    intro z hz i
    have hmax : max z 0 = z := max_eq_left (le_trans P.hH.le hz)
    have hnlt : ¬ z < P.H := not_lt.mpr hz
    have hfz : f_sol z i = (Z_dn *ᵥ v_sol z) i := by
      simp only [f_sol, f_raw, v_sol, v_raw, hmax, hnlt, ite_false]
    rw [hfz, Matrix.mulVec, dotProduct]
    calc |∑ k : Fin m, Z_dn i k * v_sol z k|
        ≤ ∑ k : Fin m, |Z_dn i k| * |v_sol z k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ k : Fin m, |Z_dn i k| * (M_v * Real.exp ((- (γe * η)) * z)) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          -- Re-use the tighter M_v bound for v_sol z k
          have hvz : v_sol z k = (matrixExp ((η * (z - P.H)) • K) *ᵥ v_H) k := by
            dsimp [v_sol, v_raw]; rw [hmax, if_neg hnlt]
          rw [hvz, Matrix.mulVec, dotProduct]
          have ht0 : 0 ≤ η * (z - P.H) := mul_nonneg hη.le (sub_nonneg.mpr hz)
          calc |∑ j : Fin m, matrixExp ((η * (z - P.H)) • K) k j * v_H j|
              ≤ ∑ j : Fin m, |matrixExp ((η * (z - P.H)) • K) k j| * |v_H j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
            _ ≤ ∑ j : Fin m, (Ce * Real.exp (- γe * (η * (z - P.H)))) * |v_H j| :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_right (hKe_decay _ ht0 k j) (abs_nonneg _)
            _ = M_v * Real.exp ((- (γe * η)) * z) := by
                rw [← Finset.mul_sum]
                have hexp : Real.exp (- γe * (η * (z - P.H))) =
                    Real.exp (γe * η * P.H) * Real.exp ((- (γe * η)) * z) := by
                  rw [← Real.exp_add]; ring_nf
                rw [hexp]; dsimp only [M_v]; ring
      _ = (∑ k : Fin m, |Z_dn i k|) * (M_v * Real.exp ((- (γe * η)) * z)) := by
          rw [← Finset.sum_mul]
      _ ≤ M_f * Real.exp ((- (γe * η)) * z) := by
          have hZ_le : ∑ k : Fin m, |Z_dn i k| ≤ 1 + ∑ r : Fin m, ∑ s : Fin m, |Z_dn r s| := by
            have h1 := Finset.single_le_sum (f := fun r => ∑ s : Fin m, |Z_dn r s|)
              (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg (Z_dn r s)) (Finset.mem_univ i)
            linarith
          calc (∑ k : Fin m, |Z_dn i k|) * (M_v * Real.exp ((- (γe * η)) * z))
              ≤ (1 + ∑ r : Fin m, ∑ s : Fin m, |Z_dn r s|) * (M_v * Real.exp ((- (γe * η)) * z)) :=
                mul_le_mul_of_nonneg_right hZ_le (mul_nonneg hMv_nonneg (Real.exp_nonneg _))
            _ = M_f * Real.exp ((- (γe * η)) * z) := by dsimp only [M_f]; ring
  have hy_tail_bdd : ∀ z : ℝ, P.H ≤ z → ∀ p : Fin m ⊕ Fin m,
      |y_sol z p| ≤ M_f * Real.exp ((- (γe * η)) * z) := by
    intro z hz p
    rcases p with i | i
    · exact hv_tail_bdd z hz i
    · exact hf_tail_bdd z hz i
  let M_yp : ℝ := η * (Fintype.card (Fin m ⊕ Fin m) : ℝ) * c₂ * M_f
  have hMyp_nonneg : 0 ≤ M_yp := by positivity
  have hyp_tail_bdd : ∀ z : ℝ, P.H ≤ z → ∀ p : Fin m ⊕ Fin m,
      |y_sol' z p| ≤ M_yp * Real.exp ((- (γe * η)) * z) := by
    intro z hz p
    have heq : y_sol' z p = ∑ q : Fin m ⊕ Fin m, η * (P.strohMatrix z p q * y_sol z q) := by
      rw [hy_ode z]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [heq]
    calc |∑ q : Fin m ⊕ Fin m, η * (P.strohMatrix z p q * y_sol z q)|
        ≤ ∑ q : Fin m ⊕ Fin m, η * (|P.strohMatrix z p q| * |y_sol z q|) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
          rw [abs_mul, abs_mul, abs_of_pos hη]
      _ ≤ ∑ _q : Fin m ⊕ Fin m, η * (c₂ * (M_f * Real.exp ((- (γe * η)) * z))) := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ hη.le
          exact mul_le_mul ((hQ_props z).2.2.2.2.2.2.2.2 p q) (hy_tail_bdd z hz q)
            (abs_nonneg _) hc₂_pos.le
      _ = M_yp * Real.exp ((- (γe * η)) * z) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M_yp]
          ring
  have hy_head_bdd : ∀ p : Fin m ⊕ Fin m, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Ioc (0 : ℝ) P.H, |y_sol z p| ≤ B := by
    intro p
    have hp_cont : Continuous (fun z => y_sol z p) := by
      rcases p with i | i
      · exact hv_cont i
      · exact hf_cont i
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hp_cont.continuousOn : ContinuousOn (fun z => y_sol z p) (Icc (0 : ℝ) P.H))
    exact ⟨max B 0, le_max_right B 0, fun z hz =>
      le_trans (by simpa only [Real.norm_eq_abs] using hB z ⟨hz.1.le, hz.2⟩) (le_max_left B 0)⟩
  have hyp_head_bdd : ∀ p : Fin m ⊕ Fin m,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Ioc (0 : ℝ) P.H, |y_sol' z p| ≤ B := by
    intro p
    let Bq : Fin m ⊕ Fin m → ℝ := fun q => Classical.choose (hy_head_bdd q)
    have hBq : ∀ q, 0 ≤ Bq q ∧ ∀ z ∈ Ioc (0 : ℝ) P.H, |y_sol z q| ≤ Bq q :=
      fun q => Classical.choose_spec (hy_head_bdd q)
    refine ⟨∑ q : Fin m ⊕ Fin m, η * (c₂ * Bq q),
      Finset.sum_nonneg fun q _ => mul_nonneg hη.le (mul_nonneg hc₂_pos.le (hBq q).1),
      fun z hz => ?_⟩
    have heq : y_sol' z p = ∑ q : Fin m ⊕ Fin m, η * (P.strohMatrix z p q * y_sol z q) := by
      rw [hy_ode z]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [heq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hQ_props z).2.2.2.2.2.2.2.2 p q) ((hBq q).2 z hz) (abs_nonneg _) hc₂_pos.le)
      hη.le
  have hα_pos : 0 < γe * η := mul_pos hγe_pos hη
  have hv_trial : IsTrialField v_sol v_sol' := by
    refine ⟨fun i => (hv_cont i).continuousOn, hvp_meas,
      fun a b ha hab i => hy_ftc a b ha hab (Sum.inl i),
      fun i => (l2_and_tendsto_of_tail_exp P.hH.le hα_pos hMf_nonneg (hv_cont i).measurable
        (hy_head_bdd (Sum.inl i)) (fun z hz => hv_tail_bdd z hz i)).1,
      fun i => (l2_and_tendsto_of_tail_exp P.hH.le hα_pos hMyp_nonneg (hvp_meas i)
        (hyp_head_bdd (Sum.inl i)) (fun z hz => hyp_tail_bdd z hz (Sum.inl i))).1,
      fun i => (l2_and_tendsto_of_tail_exp P.hH.le hα_pos hMf_nonneg (hv_cont i).measurable
        (hy_head_bdd (Sum.inl i)) (fun z hz => hv_tail_bdd z hz i)).2⟩
  have hf_trial : IsTrialField f_sol f_sol' := by
    refine ⟨fun i => (hf_cont i).continuousOn, hfp_meas,
      fun a b ha hab i => hy_ftc a b ha hab (Sum.inr i),
      fun i => (l2_and_tendsto_of_tail_exp P.hH.le hα_pos hMf_nonneg (hf_cont i).measurable
        (hy_head_bdd (Sum.inr i)) (fun z hz => hf_tail_bdd z hz i)).1,
      fun i => (l2_and_tendsto_of_tail_exp P.hH.le hα_pos hMyp_nonneg (hfp_meas i)
        (hyp_head_bdd (Sum.inr i)) (fun z hz => hyp_tail_bdd z hz (Sum.inr i))).1,
      fun i => (l2_and_tendsto_of_tail_exp P.hH.le hα_pos hMf_nonneg (hf_cont i).measurable
        (hy_head_bdd (Sum.inr i)) (fun z hz => hf_tail_bdd z hz i)).2⟩
  have hΦ0' : Φ_re 0 = 1 := hΦ0
  have hv0 : v_sol 0 = Y_re *ᵥ f₀ := by
    have hy0 := hy_on_head 0 ⟨le_rfl, P.hH.le⟩
    rw [hΦ0', Matrix.one_mulVec] at hy0
    ext i
    exact congrFun hy0 (Sum.inl i)
  have hf0 : f_sol 0 = f₀ := by
    have hy0 := hy_on_head 0 ⟨le_rfl, P.hH.le⟩
    rw [hΦ0', Matrix.one_mulVec] at hy0
    ext i
    exact congrFun hy0 (Sum.inr i)
  exact ⟨v_sol, f_sol, v_sol', f_sol', hv_trial, hf_trial, hv0, hf0, fun _ => ⟨rfl, rfl⟩⟩

private lemma cg_even_odd_pointwise {m : ℕ}
    (S B A : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (vp fp vm fm vp' fp' vm' fm' : Fin m → ℝ)
    (hvp : vp' = η • (B *ᵥ vp - S *ᵥ fp))
    (hfp : fp' = η • (- A *ᵥ vp + Bᵀ *ᵥ fp))
    (hvm : vm' = η • ((- B) *ᵥ vm - S *ᵥ fm))
    (hfm : fm' = η • (- A *ᵥ vm + (- B)ᵀ *ᵥ fm)) :
    let Q := Matrix.fromBlocks A (- Bᵀ) (- B) S
    let ve : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (vp k + vm k)
    let vo : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (vp k - vm k)
    let fe : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (fp k + fm k)
    let fo : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (fp k - fm k)
    let ve' : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (vp' k + vm' k)
    let vo' : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (vp' k - vm' k)
    let fe' : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (fp' k + fm' k)
    let fo' : Fin m → ℝ := fun k => (1 / 2 : ℝ) * (fp' k - fm' k)
    Sum.elim fo' ve' = - (η • (Q *ᵥ Sum.elim vo fe)) ∧
    Sum.elim fe' vo' = - (η • (Q *ᵥ Sum.elim ve fo)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext (i | i)
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.fromBlocks_mulVec,
        hfp, hfm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.fromBlocks_mulVec,
        hvp, hvm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  · ext (i | i)
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.fromBlocks_mulVec,
        hfp, hfm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.fromBlocks_mulVec,
        hvp, hvm, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 4(c) (Cherkaev–Gibiansky exact variational principles):**
For any subcritical Stroh profile `P`, downgoing basement impedance `Z_dn`, and `η > 0`, let
`Y_H := symPart (fun i j => (P.mobility Z_dn (η : ℂ) i j).re)`. Then:
1. For every `v₀ : Fin m → ℝ`, `v₀ ⬝ᵥ Y_H⁻¹.mulVec v₀` is the exact minimum of `cgDirichlet` over
   admissible trial fields `(v_e, f_o)` with `v_e 0 = v₀` and `f_o 0 = 0` (attained by an explicit
   admissible minimizer).
2. For every `f₀ : Fin m → ℝ`, `f₀ ⬝ᵥ Y_H.mulVec f₀` is the exact minimum of `cgThomson` over
   admissible trial fields `(f_e, v_o)` with `f_e 0 = f₀` (`v_o 0` unconstrained; attained). -/
theorem theorem_matrix_part_c_cg {m : ℕ} (P : StrohProfile m)
    {Z_dn : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    {η : ℝ} (hη : 0 < η) :
    let Y_re : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re
    let Y_H : Matrix (Fin m) (Fin m) ℝ := symPart Y_re
    (∀ v₀ : Fin m → ℝ,
      (∀ v_e f_o v_e' f_o' : ℝ → Fin m → ℝ,
        IsTrialField v_e v_e' → IsTrialField f_o f_o' →
        v_e 0 = v₀ → f_o 0 = 0 →
        dotProduct v₀ (Y_H⁻¹.mulVec v₀) ≤ cgDirichlet P η v_e f_o v_e' f_o') ∧
      (∃ v_e f_o v_e' f_o' : ℝ → Fin m → ℝ,
        IsTrialField v_e v_e' ∧ IsTrialField f_o f_o' ∧
        v_e 0 = v₀ ∧ f_o 0 = 0 ∧
        cgDirichlet P η v_e f_o v_e' f_o' = dotProduct v₀ (Y_H⁻¹.mulVec v₀))) ∧
    (∀ f₀ : Fin m → ℝ,
      (∀ f_e v_o f_e' v_o' : ℝ → Fin m → ℝ,
        IsTrialField f_e f_e' → IsTrialField v_o v_o' →
        f_e 0 = f₀ →
        dotProduct f₀ (Y_H.mulVec f₀) ≤ cgThomson P η f_e v_o f_e' v_o') ∧
      (∃ f_e v_o f_e' v_o' : ℝ → Fin m → ℝ,
        IsTrialField f_e f_e' ∧ IsTrialField v_o v_o' ∧
        f_e 0 = f₀ ∧
        cgThomson P η f_e v_o f_e' v_o' = dotProduct f₀ (Y_H.mulVec f₀))) := by
  dsimp only
  let Y_re : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re
  let Y_H : Matrix (Fin m) (Fin m) ℝ := symPart Y_re
  obtain ⟨_, ⟨Z_up, hZup, _⟩, _, _⟩ := stroh_basement_impedances_existsUnique P
  obtain ⟨_, _, ⟨hZdn_neg, hY_neg⟩, _, _⟩ := theorem_matrix_part_a P hZdn hZup
  obtain ⟨_, _, _, _, _, _, hYH_pd, _, _⟩ := stroh_real_mobility_props P hZdn hη
  have hY_neg_re : Matrix.of (fun i j => (P.negSlowness.mobility Z_dnᵀ (η : ℂ) i j).re) = Y_reᵀ := by
    have h1 := hY_neg (η : ℂ) (by simpa using hη.le)
    ext i j
    simp [Y_re, h1, Matrix.transpose_apply]
  have hsaddle : ∀ f₀ : Fin m → ℝ,
      ∃ v_e f_o v_e' f_o' f_e v_o f_e' v_o' : ℝ → Fin m → ℝ,
        IsTrialField v_e v_e' ∧ IsTrialField f_o f_o' ∧
        IsTrialField f_e f_e' ∧ IsTrialField v_o v_o' ∧
        v_e 0 = Y_H *ᵥ f₀ ∧ f_o 0 = 0 ∧ f_e 0 = f₀ ∧
        cgDirichlet P η v_e f_o v_e' f_o' = f₀ ⬝ᵥ (Y_H *ᵥ f₀) ∧
        cgThomson P η f_e v_o f_e' v_o' = f₀ ⬝ᵥ (Y_H *ᵥ f₀) ∧
        (∀ v_e1 f_o1 v_e1' f_o1' : ℝ → Fin m → ℝ,
          IsTrialField v_e1 v_e1' → IsTrialField f_o1 f_o1' →
          v_e1 0 = Y_H *ᵥ f₀ → f_o1 0 = 0 →
          f₀ ⬝ᵥ (Y_H *ᵥ f₀) ≤ cgDirichlet P η v_e1 f_o1 v_e1' f_o1') ∧
        (∀ f_e1 v_o1 f_e1' v_o1' : ℝ → Fin m → ℝ,
          IsTrialField f_e1 f_e1' → IsTrialField v_o1 v_o1' →
          f_e1 0 = f₀ →
          f₀ ⬝ᵥ (Y_H *ᵥ f₀) ≤ cgThomson P η f_e1 v_o1 f_e1' v_o1') := by
    intro f₀
    obtain ⟨vp, fp, vp', fp', hvp, hfp, hvp0, hfp0, hode_p⟩ :=
      stroh_forced_trial P hZdn hη f₀
    obtain ⟨vm, fm, vm', fm', hvm, hfm, hvm0, hfm0, hode_m⟩ :=
      stroh_forced_trial P.negSlowness hZdn_neg hη f₀
    rw [hY_neg_re] at hvm0
    let v_e : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (vp z i + vm z i)
    let v_e' : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (vp' z i + vm' z i)
    let v_o : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (vp z i - vm z i)
    let v_o' : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (vp' z i - vm' z i)
    let f_e : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (fp z i + fm z i)
    let f_e' : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (fp' z i + fm' z i)
    let f_o : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (fp z i - fm z i)
    let f_o' : ℝ → Fin m → ℝ := fun z i => (1 / 2 : ℝ) * (fp' z i - fm' z i)
    have hve : IsTrialField v_e v_e' := isTrialField_const_mul (1 / 2) (isTrialField_add hvp hvm)
    have hvo : IsTrialField v_o v_o' := isTrialField_const_mul (1 / 2) (isTrialField_sub hvp hvm)
    have hfe : IsTrialField f_e f_e' := isTrialField_const_mul (1 / 2) (isTrialField_add hfp hfm)
    have hfo : IsTrialField f_o f_o' := isTrialField_const_mul (1 / 2) (isTrialField_sub hfp hfm)
    have hve0 : v_e 0 = Y_H *ᵥ f₀ := by
      ext i
      simp only [v_e, Y_H, symPart, hvp0, hvm0, Matrix.smul_mulVec, Matrix.add_mulVec,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rfl
    have hfo0 : f_o 0 = 0 := by ext i; simp [f_o, hfp0, hfm0]
    have hfe0 : f_e 0 = f₀ := by ext i; simp [f_e, hfp0, hfm0]; ring
    have hneg_blocks : ∀ z : ℝ,
        P.negSlowness.Sblock z = P.Sblock z ∧
        P.negSlowness.Bblock z = - P.Bblock z ∧
        P.negSlowness.Ablock z = P.Ablock z := by
      intro z
      refine ⟨rfl, ?_, ?_⟩
      · simp [StrohProfile.Bblock, StrohProfile.negSlowness]
      · simp [StrohProfile.Ablock, StrohProfile.negSlowness]
    have hcg12 : ∀ z : ℝ,
        Sum.elim (f_o' z) (v_e' z) = - (η • (P.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) ∧
        Sum.elim (f_e' z) (v_o' z) = - (η • (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) := by
      intro z
      obtain ⟨hvpz, hfpz⟩ := hode_p z
      obtain ⟨hvmz, hfmz⟩ := hode_m z
      obtain ⟨hSz, hBz, hAz⟩ := hneg_blocks z
      rw [hSz, hBz] at hvmz
      rw [hAz, hBz] at hfmz
      exact cg_even_odd_pointwise (P.Sblock z) (P.Bblock z) (P.Ablock z) η
        (vp z) (fp z) (vm z) (fm z) (vp' z) (fp' z) (vm' z) (fm' z) hvpz hfpz hvmz hfmz
    obtain ⟨hD_eq, hT_eq, hD_le, hT_le⟩ :=
      cg_saddle_optimality P hη hve hfo hfe hvo hfo0
        (fun z _ => (hcg12 z).1) (fun z _ => (hcg12 z).2)
    have hdot : (v_e 0) ⬝ᵥ (f_e 0) = f₀ ⬝ᵥ (Y_H *ᵥ f₀) := by
      rw [hve0, hfe0, dotProduct_comm]
    rw [hdot] at hD_eq hT_eq
    refine ⟨v_e, f_o, v_e', f_o', f_e, v_o, f_e', v_o', hve, hfo, hfe, hvo,
      hve0, hfo0, hfe0, hD_eq, hT_eq, ?_, ?_⟩
    · intro v_e1 f_o1 v_e1' f_o1' hve1 hfo1 hv10 hf10
      rw [← hdot]
      exact hD_le v_e1 f_o1 v_e1' f_o1' hve1 hfo1 (hv10.trans hve0.symm) hf10
    · intro f_e1 v_o1 f_e1' v_o1' hfe1 hvo1 hf10
      rw [← hdot]
      exact hT_le f_e1 v_o1 f_e1' v_o1' hfe1 hvo1 (hf10.trans hfe0.symm)
  refine ⟨fun v₀ => ?_, fun f₀ => ?_⟩
  · have hYH_det : IsUnit Y_H.det := (Matrix.isUnit_iff_isUnit_det Y_H).mp hYH_pd.isUnit
    let f₀ : Fin m → ℝ := Y_H⁻¹ *ᵥ v₀
    have hYHf₀ : Y_H *ᵥ f₀ = v₀ := by
      dsimp only [f₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y_H hYH_det, Matrix.one_mulVec]
    have hf₀_val : f₀ ⬝ᵥ (Y_H *ᵥ f₀) = v₀ ⬝ᵥ (Y_H⁻¹ *ᵥ v₀) := by
      rw [hYHf₀]
      exact dotProduct_comm f₀ v₀
    obtain ⟨v_e, f_o, v_e', f_o', _, _, _, _, hve, hfo, _, _, hve0, hfo0, _, hD_eq, _, hD_le, _⟩ :=
      hsaddle f₀
    rw [hf₀_val] at hD_eq hD_le
    rw [hYHf₀] at hve0 hD_le
    exact ⟨hD_le, ⟨v_e, f_o, v_e', f_o', hve, hfo, hve0, hfo0, hD_eq⟩⟩
  · obtain ⟨_, _, _, _, f_e, v_o, f_e', v_o', _, _, hfe, hvo, _, _, hfe0, _, hT_eq, _, hT_le⟩ :=
      hsaddle f₀
    exact ⟨hT_le, ⟨f_e, v_o, f_e', v_o', hfe, hvo, hfe0, hT_eq⟩⟩

/-! ## Private Section 6: Closed-Form Two-Sided Loewner Bounds (Theorem 4(c) Part 2) -/

private lemma xt_a_x_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (Xᵀ * A * X).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

private lemma xt_a_x_entry_integrableOn {m : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA_meas : ∀ k l, Measurable (fun z => A z k l))
    (hA_bdd : ∀ z k l, |A z k l| ≤ C)
    {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hG_meas : ∀ k j, AEStronglyMeasurable (fun z => G z k j) (volume.restrict (Ioi (0 : ℝ))))
    (hG_sq : ∀ k j, IntegrableOn (fun z => (G z k j) ^ 2) (Ioi (0 : ℝ)) volume)
    (i j : Fin m) :
    IntegrableOn (fun z => ((G z)ᵀ * A z * G z) i j) (Ioi (0 : ℝ)) volume := by
  have heq : (fun z => ((G z)ᵀ * A z * G z) i j) =
      fun z => ∑ k : Fin m, ∑ l : Fin m, G z k i * A z k l * G z l j := by
    ext z
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [heq]
  refine integrable_finsetSum Finset.univ fun k _ => ?_
  refine integrable_finsetSum Finset.univ fun l _ => ?_
  exact integrableOn_mul_bdd_L2 hC (hA_meas k l).aestronglyMeasurable
    (fun z _ => hA_bdd z k l) (hG_meas k i) (hG_meas l j) (hG_sq k i) (hG_sq l j)

/-- **Theorem 4(c) (Closed-form two-sided Loewner bounds (2.24)):**
Setting `f_o ≡ 0` and `v_o ≡ 0` for any admissible matrix trial fields `V, F` with
`V(0) = F(0) = I_m` yields the explicit Loewner bracket `L_V⁻¹ ⪯ Sym Y(η, p) ⪯ U_F`. -/
theorem theorem_matrix_part_c_loewner {m : ℕ} (P : StrohProfile m)
    {Z_dn : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    {η : ℝ} (hη : 0 < η)
    (V V' F F' : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hV0 : V 0 = 1) (hF0 : F 0 = 1)
    (hV_adm : ∀ j : Fin m, IsTrialField (fun z i => V z i j) (fun z i => V' z i j))
    (hF_adm : ∀ j : Fin m, IsTrialField (fun z i => F z i j) (fun z i => F' z i j)) :
    let Y_H : Matrix (Fin m) (Fin m) ℝ :=
      symPart (Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re)
    let L_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      ∫ z in Ioi (0 : ℝ),
        (η • ((V z)ᵀ * P.Ablock z * V z) +
         (1 / η) • ((V' z)ᵀ * (P.energyMatrix z)⁻¹.toBlocks₂₂ * V' z)) i j
    let U_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      ∫ z in Ioi (0 : ℝ),
        (η • ((F z)ᵀ * P.Sblock z * F z) +
         (1 / η) • ((F' z)ᵀ * (P.energyMatrix z)⁻¹.toBlocks₁₁ * F' z)) i j
    loewnerLeReal L_mat⁻¹ Y_H ∧ loewnerLeReal Y_H U_mat := by
  dsimp only
  let Y_H : Matrix (Fin m) (Fin m) ℝ :=
    symPart (Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re)
  let ML : ℝ → Matrix (Fin m) (Fin m) ℝ := fun z =>
    η • ((V z)ᵀ * P.Ablock z * V z) +
      (1 / η) • ((V' z)ᵀ * (P.energyMatrix z)⁻¹.toBlocks₂₂ * V' z)
  let MU : ℝ → Matrix (Fin m) (Fin m) ℝ := fun z =>
    η • ((F z)ᵀ * P.Sblock z * F z) +
      (1 / η) • ((F' z)ᵀ * (P.energyMatrix z)⁻¹.toBlocks₁₁ * F' z)
  let L_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∫ z in Ioi (0 : ℝ), ML z i j
  let U_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ∫ z in Ioi (0 : ℝ), MU z i j
  obtain ⟨hDir, hThom⟩ := theorem_matrix_part_c_cg P hZdn hη
  obtain ⟨_, _, _, _, _, _, hYH_pd, _, _⟩ := stroh_real_mobility_props P hZdn hη
  obtain ⟨hS_meas, _, hA_meas, _, hQinv_meas, _⟩ := stroh_blocks_measurable P
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hQ_props⟩ := stroh_uniform_bounds P
  have hc₂_nonneg : 0 ≤ c₂ := le_of_lt (lt_of_lt_of_le hc₁ hc₁₂)
  have hc₁inv_nonneg : 0 ≤ c₁⁻¹ := inv_nonneg.mpr hc₁.le
  have hQinv11_symm : ∀ z : ℝ, ((P.energyMatrix z)⁻¹.toBlocks₁₁).IsSymm := by
    intro z; ext i j
    exact congrFun (congrFun (stroh_energyMatrix_isSymm P z).inv (Sum.inl i)) (Sum.inl j)
  have hQinv22_symm : ∀ z : ℝ, ((P.energyMatrix z)⁻¹.toBlocks₂₂).IsSymm := by
    intro z; ext i j
    exact congrFun (congrFun (stroh_energyMatrix_isSymm P z).inv (Sum.inr i)) (Sum.inr j)
  have hML_symm : ∀ z : ℝ, (ML z).IsSymm := fun z =>
    ((xt_a_x_isSymm (stroh_Ablock_isSymm P z) (V z)).smul η).add
      ((xt_a_x_isSymm (hQinv22_symm z) (V' z)).smul (1 / η))
  have hMU_symm : ∀ z : ℝ, (MU z).IsSymm := fun z =>
    ((xt_a_x_isSymm (stroh_Sblock_isSymm P z) (F z)).smul η).add
      ((xt_a_x_isSymm (hQinv11_symm z) (F' z)).smul (1 / η))
  have hL_symm : L_mat.IsSymm := by
    ext i j
    simp only [L_mat, Matrix.transpose_apply, Matrix.of_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    exact congrFun (congrFun (hML_symm z) i) j
  have hU_symm : U_mat.IsSymm := by
    ext i j
    simp only [U_mat, Matrix.transpose_apply, Matrix.of_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    exact congrFun (congrFun (hMU_symm z) i) j
  have hML_int : ∀ i j : Fin m, IntegrableOn (fun z => ML z i j) (Ioi (0 : ℝ)) volume := by
    intro i j
    have h1 := xt_a_x_entry_integrableOn hc₂_nonneg hA_meas
      (fun z k l => (hQ_props z).2.2.2.2.2.2.1 (Sum.inl k) (Sum.inl l))
      (fun k col => ContinuousOn.aestronglyMeasurable
        (((hV_adm col).1 k).mono Ioi_subset_Ici_self) measurableSet_Ioi)
      (fun k col => (hV_adm col).2.2.2.1 k) i j
    have h2 := xt_a_x_entry_integrableOn (A := fun z => (P.energyMatrix z)⁻¹.toBlocks₂₂)
      hc₁inv_nonneg
      (fun k l => hQinv_meas (Sum.inr k) (Sum.inr l))
      (fun z k l => (hQ_props z).2.2.2.2.2.2.2.1 (Sum.inr k) (Sum.inr l))
      (fun k col => ((hV_adm col).2.1 k).aestronglyMeasurable)
      (fun k col => (hV_adm col).2.2.2.2.1 k) i j
    exact (h1.const_mul η).add (h2.const_mul (1 / η))
  have hMU_int : ∀ i j : Fin m, IntegrableOn (fun z => MU z i j) (Ioi (0 : ℝ)) volume := by
    intro i j
    have h1 := xt_a_x_entry_integrableOn hc₂_nonneg hS_meas
      (fun z k l => (hQ_props z).2.2.2.2.2.2.1 (Sum.inr k) (Sum.inr l))
      (fun k col => ContinuousOn.aestronglyMeasurable
        (((hF_adm col).1 k).mono Ioi_subset_Ici_self) measurableSet_Ioi)
      (fun k col => (hF_adm col).2.2.2.1 k) i j
    have h2 := xt_a_x_entry_integrableOn (A := fun z => (P.energyMatrix z)⁻¹.toBlocks₁₁)
      hc₁inv_nonneg
      (fun k l => hQinv_meas (Sum.inl k) (Sum.inl l))
      (fun z k l => (hQ_props z).2.2.2.2.2.2.2.1 (Sum.inl k) (Sum.inl l))
      (fun k col => ((hF_adm col).2.1 k).aestronglyMeasurable)
      (fun k col => (hF_adm col).2.2.2.2.1 k) i j
    exact (h1.const_mul η).add (h2.const_mul (1 / η))
  have hYU : loewnerLeReal Y_H U_mat := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hU_symm.sub (symPart_isSymm _))) fun f₀ => ?_
    let f_e : ℝ → Fin m → ℝ := fun z => (F z) *ᵥ f₀
    let f_e' : ℝ → Fin m → ℝ := fun z => (F' z) *ᵥ f₀
    have hfe_adm : IsTrialField f_e f_e' := by
      have hsum := isTrialField_finsetSum Finset.univ
        (fun j _ => isTrialField_const_mul (f₀ j) (hF_adm j))
      have heq1 : (fun z i => ∑ j : Fin m, f₀ j * F z i j) = f_e := by
        ext z i; simp [f_e, Matrix.mulVec, dotProduct, mul_comm]
      have heq2 : (fun z i => ∑ j : Fin m, f₀ j * F' z i j) = f_e' := by
        ext z i; simp [f_e', Matrix.mulVec, dotProduct, mul_comm]
      rwa [heq1, heq2] at hsum
    have hfe0 : f_e 0 = f₀ := by dsimp [f_e]; rw [hF0, Matrix.one_mulVec]
    have hle := (hThom f₀).1 f_e (fun _ _ => 0) f_e' (fun _ _ => 0) hfe_adm isTrialField_zero hfe0
    have hcg_eq : cgThomson P η f_e (fun _ _ => 0) f_e' (fun _ _ => 0) =
        f₀ ⬝ᵥ (U_mat *ᵥ f₀) := by
      unfold cgThomson
      have hpt : ∀ z : ℝ,
          (let Q := P.energyMatrix z
           let Qinv := Q⁻¹
           let w := Sum.elim ((0 : Fin m → ℝ)) (f_e z)
           let w' := Sum.elim (f_e' z) ((0 : Fin m → ℝ))
           η * (w ⬝ᵥ (Q *ᵥ w)) + (1 / η) * (w' ⬝ᵥ (Qinv *ᵥ w'))) =
          ∑ i : Fin m, ∑ j : Fin m, (f₀ i * f₀ j) * MU z i j := by
        intro z
        dsimp only
        have hw1 : Sum.elim (0 : Fin m → ℝ) (f_e z) ⬝ᵥ
              (P.energyMatrix z *ᵥ Sum.elim (0 : Fin m → ℝ) (f_e z)) =
            (f_e z) ⬝ᵥ (P.Sblock z *ᵥ (f_e z)) := by
          simp [StrohProfile.energyMatrix, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        have hw2 : Sum.elim (f_e' z) (0 : Fin m → ℝ) ⬝ᵥ
              ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_e' z) (0 : Fin m → ℝ)) =
            (f_e' z) ⬝ᵥ ((P.energyMatrix z)⁻¹.toBlocks₁₁ *ᵥ (f_e' z)) := by
          conv_lhs => rw [← Matrix.fromBlocks_toBlocks (P.energyMatrix z)⁻¹]
          simp [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        have hquad_mat : ∀ (G : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin m) ℝ),
            (G *ᵥ f₀) ⬝ᵥ (A *ᵥ (G *ᵥ f₀)) = f₀ ⬝ᵥ ((Gᵀ * A * G) *ᵥ f₀) := by
          intro G A
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
        rw [hw1, hw2]
        dsimp only [f_e, f_e']
        rw [hquad_mat (F z) (P.Sblock z), hquad_mat (F' z) ((P.energyMatrix z)⁻¹.toBlocks₁₁)]
        simp only [MU, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
          Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      refine (setIntegral_congr_fun measurableSet_Ioi fun z _ => hpt z).trans ?_
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => (hMU_int i j).const_mul (f₀ i * f₀ j))]
      simp only [U_mat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ (fun j _ => (hMU_int i j).const_mul (f₀ i * f₀ j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      ring
    rw [hcg_eq] at hle
    have hgoal : 0 ≤ f₀ ⬝ᵥ (U_mat *ᵥ f₀) - f₀ ⬝ᵥ (Y_H *ᵥ f₀) := by linarith
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using hgoal
  have hYL : loewnerLeReal Y_H⁻¹ L_mat := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hL_symm.sub (symPart_isSymm _).inv)) fun v₀ => ?_
    let v_e : ℝ → Fin m → ℝ := fun z => (V z) *ᵥ v₀
    let v_e' : ℝ → Fin m → ℝ := fun z => (V' z) *ᵥ v₀
    have hve_adm : IsTrialField v_e v_e' := by
      have hsum := isTrialField_finsetSum Finset.univ
        (fun j _ => isTrialField_const_mul (v₀ j) (hV_adm j))
      have heq1 : (fun z i => ∑ j : Fin m, v₀ j * V z i j) = v_e := by
        ext z i; simp [v_e, Matrix.mulVec, dotProduct, mul_comm]
      have heq2 : (fun z i => ∑ j : Fin m, v₀ j * V' z i j) = v_e' := by
        ext z i; simp [v_e', Matrix.mulVec, dotProduct, mul_comm]
      rwa [heq1, heq2] at hsum
    have hve0 : v_e 0 = v₀ := by dsimp [v_e]; rw [hV0, Matrix.one_mulVec]
    have hle := (hDir v₀).1 v_e (fun _ _ => 0) v_e' (fun _ _ => 0)
      hve_adm isTrialField_zero hve0 rfl
    have hcg_eq : cgDirichlet P η v_e (fun _ _ => 0) v_e' (fun _ _ => 0) =
        v₀ ⬝ᵥ (L_mat *ᵥ v₀) := by
      unfold cgDirichlet
      have hpt : ∀ z : ℝ,
          (let Q := P.energyMatrix z
           let Qinv := Q⁻¹
           let w := Sum.elim (v_e z) ((0 : Fin m → ℝ))
           let w' := Sum.elim ((0 : Fin m → ℝ)) (v_e' z)
           η * (w ⬝ᵥ (Q *ᵥ w)) + (1 / η) * (w' ⬝ᵥ (Qinv *ᵥ w'))) =
          ∑ i : Fin m, ∑ j : Fin m, (v₀ i * v₀ j) * ML z i j := by
        intro z
        dsimp only
        have hw1 : Sum.elim (v_e z) (0 : Fin m → ℝ) ⬝ᵥ
              (P.energyMatrix z *ᵥ Sum.elim (v_e z) (0 : Fin m → ℝ)) =
            (v_e z) ⬝ᵥ (P.Ablock z *ᵥ (v_e z)) := by
          simp [StrohProfile.energyMatrix, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        have hw2 : Sum.elim (0 : Fin m → ℝ) (v_e' z) ⬝ᵥ
              ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (0 : Fin m → ℝ) (v_e' z)) =
            (v_e' z) ⬝ᵥ ((P.energyMatrix z)⁻¹.toBlocks₂₂ *ᵥ (v_e' z)) := by
          conv_lhs => rw [← Matrix.fromBlocks_toBlocks (P.energyMatrix z)⁻¹]
          simp [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        have hquad_mat : ∀ (G : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin m) ℝ),
            (G *ᵥ v₀) ⬝ᵥ (A *ᵥ (G *ᵥ v₀)) = v₀ ⬝ᵥ ((Gᵀ * A * G) *ᵥ v₀) := by
          intro G A
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
        rw [hw1, hw2]
        dsimp only [v_e, v_e']
        rw [hquad_mat (V z) (P.Ablock z), hquad_mat (V' z) ((P.energyMatrix z)⁻¹.toBlocks₂₂)]
        simp only [ML, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
          Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      refine (setIntegral_congr_fun measurableSet_Ioi fun z _ => hpt z).trans ?_
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => (hML_int i j).const_mul (v₀ i * v₀ j))]
      simp only [L_mat, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ (fun j _ => (hML_int i j).const_mul (v₀ i * v₀ j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      ring
    rw [hcg_eq] at hle
    have hgoal : 0 ≤ v₀ ⬝ᵥ (L_mat *ᵥ v₀) - v₀ ⬝ᵥ (Y_H⁻¹ *ᵥ v₀) := by linarith
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using hgoal
  have hLY : loewnerLeReal L_mat⁻¹ Y_H := by
    have hinv := loewnerLeReal_inv_of_posDef hYH_pd.inv hYL
    letI : Invertible Y_H := hYH_pd.isUnit.invertible
    rwa [Matrix.inv_inv_of_invertible Y_H] at hinv
  exact ⟨hLY, hYU⟩

/-! ## Private Section 7: Surface Half-Space Trial Fields, Polarization, and Theorem 4(b) -/

private lemma quad_matrix_mulVec_eq {m : ℕ}
    (G A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (G *ᵥ x) ⬝ᵥ (A *ᵥ (G *ᵥ x)) = x ⬝ᵥ ((Gᵀ * A * G) *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

private lemma hermitian_quad_eq_ofReal_re {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) (u : Fin m → ℂ) :
    (((star u ⬝ᵥ (H *ᵥ u)).re : ℝ) : ℂ) = star u ⬝ᵥ (H *ᵥ u) := by
  have hconj : star (star u ⬝ᵥ (H *ᵥ u)) = star u ⬝ᵥ (H *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hqp : star (H q p) = H p q := hH.apply p q
    rw [hqp]
    ring
  have him : (star u ⬝ᵥ (H *ᵥ u)).im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl (by simp [him])

private lemma hermitian_polarization_entry {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) (i j : Fin m) :
    let ei : Fin m → ℂ := Pi.single i 1
    let ej : Fin m → ℂ := Pi.single j 1
    let u₁ : Fin m → ℂ := ei + ej
    let u₂ : Fin m → ℂ := ei - ej
    let u₃ : Fin m → ℂ := ei + Complex.I • ej
    let u₄ : Fin m → ℂ := ei - Complex.I • ej
    H i j = (1 / 4 : ℂ) *
      (((((star u₁ ⬝ᵥ (H *ᵥ u₁)).re : ℝ) : ℂ) - (((star u₂ ⬝ᵥ (H *ᵥ u₂)).re : ℝ) : ℂ)) -
       Complex.I *
         (((((star u₃ ⬝ᵥ (H *ᵥ u₃)).re : ℝ) : ℂ) - (((star u₄ ⬝ᵥ (H *ᵥ u₄)).re : ℝ) : ℂ)))) := by
  dsimp only
  let ei : Fin m → ℂ := Pi.single i 1
  let ej : Fin m → ℂ := Pi.single j 1
  rw [hermitian_quad_eq_ofReal_re hH (ei + ej),
    hermitian_quad_eq_ofReal_re hH (ei - ej),
    hermitian_quad_eq_ofReal_re hH (ei + Complex.I • ej),
    hermitian_quad_eq_ofReal_re hH (ei - Complex.I • ej)]
  have hexp : ∀ α : ℂ,
      star (ei + α • ej) ⬝ᵥ (H *ᵥ (ei + α • ej)) =
        (star ei ⬝ᵥ (H *ᵥ ei)) + α * (star ei ⬝ᵥ (H *ᵥ ej)) +
        star α * (star ej ⬝ᵥ (H *ᵥ ei)) + (star α * α) * (star ej ⬝ᵥ (H *ᵥ ej)) := by
    intro α
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hu1 : ei + (1 : ℂ) • ej = ei + ej := by simp
  have hu2 : ei + (-1 : ℂ) • ej = ei - ej := by ext k; simp [sub_eq_add_neg]
  have hu4 : ei + (-Complex.I) • ej = ei - Complex.I • ej := by ext k; simp [sub_eq_add_neg]
  rw [← hu1, ← hu2, ← hu4, hexp 1, hexp (-1), hexp Complex.I, hexp (-Complex.I)]
  have hI : star (Complex.I : ℂ) = - Complex.I := by simp
  have hmI : star (-Complex.I : ℂ) = Complex.I := by simp
  have h1s : star (1 : ℂ) = 1 := by simp
  have hm1s : star (-1 : ℂ) = -1 := by simp
  have heiej : star ei ⬝ᵥ (H *ᵥ ej) = H i j := by
    simp [ei, ej, Pi.star_single, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hI, hmI, h1s, hm1s, heiej]
  -- Eliminate Complex.I ^ 2 = -1
  have hII : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  calc H i j
      = (1 / 4 : ℂ) * ((2 * H i j + 2 * (star ej ⬝ᵥ (H *ᵥ ei))) -
          (2 * (Complex.I * Complex.I) * H i j -
           2 * (Complex.I * Complex.I) * (star ej ⬝ᵥ (H *ᵥ ei)))) := by
        rw [hII]; ring
    _ = _ := by ring

private lemma halfspace_exp_trial {m : ℕ} (hm : 0 < m)
    (S₀ B_c A₀ Z_c : Matrix (Fin m) (Fin m) ℝ)
    (hZ_det : IsUnit Z_c.det)
    (hRicc : Z_c * S₀ * Z_c - Z_c * B_c + B_cᵀ * Z_c - A₀ = 0)
    {C_e γ₀ : ℝ} (hCe : 0 < C_e) (hγ₀ : 0 < γ₀)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin m,
      |matrixExp (t • (B_c - S₀ * Z_c)) i j| ≤ C_e * Real.exp (- γ₀ * t))
    (f₀ : Fin m → ℝ) :
    ∃ M_c : ℝ, 0 ≤ M_c ∧
      ∀ {η : ℝ} (hη : 0 < η),
        ∃ v f v' f' : ℝ → Fin m → ℝ,
          IsTrialField v v' ∧
          IsTrialField f f' ∧
          v 0 = Z_c⁻¹ *ᵥ f₀ ∧
          f 0 = f₀ ∧
          (∀ z : ℝ,
            v' z = η • (B_c *ᵥ v z - S₀ *ᵥ f z) ∧
            f' z = η • (- A₀ *ᵥ v z + B_cᵀ *ᵥ f z)) ∧
          (∀ z : ℝ, 0 ≤ z → ∀ i : Fin m,
            |v z i| ≤ M_c * Real.exp ((- (γ₀ * η)) * z) ∧
            |f z i| ≤ M_c * Real.exp ((- (γ₀ * η)) * z) ∧
            |v' z i| ≤ η * M_c * Real.exp ((- (γ₀ * η)) * z) ∧
            |f' z i| ≤ η * M_c * Real.exp ((- (γ₀ * η)) * z)) := by
  let _ := hm
  let K_c : Matrix (Fin m) (Fin m) ℝ := B_c - S₀ * Z_c
  let v₀ : Fin m → ℝ := Z_c⁻¹ *ᵥ f₀
  let M_v : ℝ := C_e * (∑ j : Fin m, |v₀ j|)
  have hMv0 : 0 ≤ M_v := mul_nonneg hCe.le (Finset.sum_nonneg fun j _ => abs_nonneg _)
  let M_Z : ℝ := 1 + ∑ r : Fin m, ∑ s : Fin m, |Z_c r s|
  have hMZ0 : 1 ≤ M_Z := by
    have hs : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |Z_c r s| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
    dsimp [M_Z]; linarith
  let M_op : ℝ := 1 + (∑ r : Fin m, ∑ s : Fin m, |B_c r s|) +
    (∑ r : Fin m, ∑ s : Fin m, |S₀ r s|) + (∑ r : Fin m, ∑ s : Fin m, |A₀ r s|)
  have hMop1 : 1 ≤ M_op := by
    have h1 : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |B_c r s| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
    have h2 : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |S₀ r s| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
    have h3 : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |A₀ r s| :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
    dsimp [M_op]; linarith
  let M_c : ℝ := M_op * (M_Z * M_v)
  have hMc0 : 0 ≤ M_c := mul_nonneg (by linarith) (mul_nonneg (by linarith) hMv0)
  have hRicc' : Z_c * K_c = - A₀ + B_cᵀ * Z_c := by
    have h1 : Z_c * K_c = Z_c * B_c - Z_c * S₀ * Z_c := by
      dsimp only [K_c]; rw [Matrix.mul_sub, Matrix.mul_assoc]
    rw [h1]
    ext r s
    have h0 := congrFun (congrFun hRicc r) s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at h0 ⊢
    linarith
  refine ⟨M_c, hMc0, fun {η} hη => ?_⟩
  let v : ℝ → Fin m → ℝ := fun z => matrixExp ((η * max z 0) • K_c) *ᵥ v₀
  let f : ℝ → Fin m → ℝ := fun z => Z_c *ᵥ (v z)
  let v' : ℝ → Fin m → ℝ := fun z => η • (B_c *ᵥ v z - S₀ *ᵥ f z)
  let f' : ℝ → Fin m → ℝ := fun z => η • (- A₀ *ᵥ v z + B_cᵀ *ᵥ f z)
  have hK_cont : ∀ k j : Fin m, Continuous (fun z : ℝ => matrixExp ((η * max z 0) • K_c) k j) :=
    fun k j => (matrixExp_continuousOn K_c k j).comp_continuous
      (continuous_const.mul (continuous_id.max continuous_const))
      (fun z => mul_nonneg hη.le (le_max_right z 0))
  have hv_cont : ∀ i : Fin m, Continuous (fun z => v z i) := by
    intro i
    simp only [v, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ => (hK_cont i j).mul continuous_const
  have hf_cont : ∀ i : Fin m, Continuous (fun z => f z i) := by
    intro i
    simp only [f, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (hv_cont j)
  have hvp_cont : ∀ i : Fin m, Continuous (fun z => v' z i) := by
    intro i
    simp only [v', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact continuous_const.mul
      ((continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (hv_cont j)).sub
       (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (hf_cont j)))
  have hfp_cont : ∀ i : Fin m, Continuous (fun z => f' z i) := by
    intro i
    simp only [f', Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.neg_apply, Matrix.transpose_apply]
    exact continuous_const.mul
      ((continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (hv_cont j)).add
       (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (hf_cont j)))
  have hv_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i : Fin m, v b i - v a i = ∫ z in a..b, v' z i := by
    intro a b ha hab i
    have hb : 0 ≤ b := le_trans ha hab
    have hexp_ftc : ∀ k j : Fin m,
        matrixExp ((η * b) • K_c) k j - matrixExp ((η * a) • K_c) k j =
          ∫ z in a..b, ((η • K_c) * matrixExp ((η * z) • K_c)) k j := by
      intro k j
      have hsm : ∀ t : ℝ, (η * t) • K_c = t • (η • K_c) := fun t => by
        rw [mul_comm η t, mul_smul]
      simp_rw [hsm]
      exact matrixExp_sub_eq_integral (η • K_c) ha hab k j
    have hexp_ivint : ∀ k j : Fin m,
        IntervalIntegrable (fun z => ((η • K_c) * matrixExp ((η * z) • K_c)) k j) volume a b := by
      intro k j
      have hc : ContinuousOn (fun z => ((η • K_c) * matrixExp ((η * z) • K_c)) k j) (Icc a b) := by
        simp only [Matrix.mul_apply]
        refine continuousOn_finsetSum Finset.univ fun l _ => continuousOn_const.mul ?_
        exact (matrixExp_continuousOn K_c l j).comp
          (continuous_const.mul continuous_id).continuousOn
          (fun z hz => mul_nonneg hη.le (le_trans ha hz.1))
      exact (hc.mono (by rw [uIcc_of_le hab])).intervalIntegrable
    have hvb : v b i = (matrixExp ((η * b) • K_c) *ᵥ v₀) i := by
      dsimp [v]; rw [max_eq_left hb]
    have hva : v a i = (matrixExp ((η * a) • K_c) *ᵥ v₀) i := by
      dsimp [v]; rw [max_eq_left ha]
    rw [hvb, hva]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin m, (matrixExp ((η * b) • K_c) i j * v₀ j -
          matrixExp ((η * a) • K_c) i j * v₀ j)) =
        ∑ j : Fin m, ∫ z in a..b, (((η • K_c) * matrixExp ((η * z) • K_c)) i j) * v₀ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, hexp_ftc i j, ← intervalIntegral.integral_mul_const]
    rw [h1, ← intervalIntegral.integral_finsetSum
      (fun j _ => (hexp_ivint i j).mul_const (v₀ j))]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    intro z hz
    have hz0 : 0 ≤ z := le_trans ha hz.1
    have hv'z : v' z = ((η • K_c) * matrixExp ((η * z) • K_c)) *ᵥ v₀ := by
      change η • (B_c *ᵥ (matrixExp ((η * max z 0) • K_c) *ᵥ v₀) -
          S₀ *ᵥ (Z_c *ᵥ (matrixExp ((η * max z 0) • K_c) *ᵥ v₀))) =
        ((η • (B_c - S₀ * Z_c)) * matrixExp ((η * z) • K_c)) *ᵥ v₀
      rw [max_eq_left hz0]
      simp only [Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc]
    have hv'i := congrFun hv'z i
    simp only [Matrix.mulVec, dotProduct] at hv'i
    exact hv'i.symm
  have hf_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i : Fin m, f b i - f a i = ∫ z in a..b, f' z i := by
    intro a b ha hab i
    dsimp only [f]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin m, (Z_c i k * v b k - Z_c i k * v a k)) =
        ∑ k : Fin m, ∫ z in a..b, Z_c i k * v' z k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, hv_ftc a b ha hab k, ← intervalIntegral.integral_const_mul]
    rw [h1, ← intervalIntegral.integral_finsetSum
      (fun k _ => ((hvp_cont k).intervalIntegrable a b).const_mul (Z_c i k))]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]
    intro z _
    have hf'z : f' z = Z_c *ᵥ (v' z) := by
      change η • (- A₀ *ᵥ v z + B_cᵀ *ᵥ (Z_c *ᵥ v z)) =
        Z_c *ᵥ (η • (B_c *ᵥ v z - S₀ *ᵥ (Z_c *ᵥ v z)))
      calc η • (- A₀ *ᵥ v z + B_cᵀ *ᵥ (Z_c *ᵥ v z))
          = η • ((- A₀ + B_cᵀ * Z_c) *ᵥ v z) := by
            have hmv : B_cᵀ *ᵥ (Z_c *ᵥ v z) = (B_cᵀ * Z_c) *ᵥ v z :=
              Matrix.mulVec_mulVec (v z) B_cᵀ Z_c
            rw [hmv, ← Matrix.add_mulVec]
        _ = η • ((Z_c * K_c) *ᵥ v z) := by rw [hRicc']
        _ = Z_c *ᵥ (η • (B_c *ᵥ v z - S₀ *ᵥ (Z_c *ᵥ v z))) := by
            dsimp only [K_c]
            simp only [Matrix.mul_sub, Matrix.sub_mulVec,
              Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hf'i := congrFun hf'z i
    simp only [Matrix.mulVec, dotProduct] at hf'i
    exact hf'i.symm
  have hbnds : ∀ z : ℝ, 0 ≤ z → ∀ i : Fin m,
      |v z i| ≤ M_c * Real.exp ((- (γ₀ * η)) * z) ∧
      |f z i| ≤ M_c * Real.exp ((- (γ₀ * η)) * z) ∧
      |v' z i| ≤ η * M_c * Real.exp ((- (γ₀ * η)) * z) ∧
      |f' z i| ≤ η * M_c * Real.exp ((- (γ₀ * η)) * z) := by
    intro z hz i
    have hv_tight : ∀ k : Fin m, |v z k| ≤ M_v * Real.exp ((- (γ₀ * η)) * z) := by
      intro k
      dsimp only [v]
      rw [max_eq_left hz, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin m, matrixExp ((η * z) • K_c) k j * v₀ j|
          ≤ ∑ j : Fin m, |matrixExp ((η * z) • K_c) k j| * |v₀ j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ j : Fin m, (C_e * Real.exp (- γ₀ * (η * z))) * |v₀ j| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hdecay (η * z) (mul_nonneg hη.le hz) k j) (abs_nonneg _)
        _ = M_v * Real.exp ((- (γ₀ * η)) * z) := by
            rw [← Finset.mul_sum]; dsimp only [M_v]
            have he : - γ₀ * (η * z) = (- (γ₀ * η)) * z := by ring
            rw [he]; ring
    have hf_tight : ∀ k : Fin m, |f z k| ≤ (M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z) := by
      intro k
      dsimp only [f]
      rw [Matrix.mulVec, dotProduct]
      calc |∑ j : Fin m, Z_c k j * v z j|
          ≤ ∑ j : Fin m, |Z_c k j| * |v z j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ j : Fin m, |Z_c k j| * (M_v * Real.exp ((- (γ₀ * η)) * z)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv_tight j) (abs_nonneg _)
        _ = (∑ j : Fin m, |Z_c k j|) * (M_v * Real.exp ((- (γ₀ * η)) * z)) := by
            rw [← Finset.sum_mul]
        _ ≤ (M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z) := by
            have hZ_le : ∑ j : Fin m, |Z_c k j| ≤ M_Z := by
              have h1 := Finset.single_le_sum (f := fun r => ∑ s : Fin m, |Z_c r s|)
                (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg (Z_c r s)) (Finset.mem_univ k)
              rw [(rfl : M_Z = 1 + ∑ r : Fin m, ∑ s : Fin m, |Z_c r s|)]
              linarith
            calc (∑ j : Fin m, |Z_c k j|) * (M_v * Real.exp ((- (γ₀ * η)) * z))
                ≤ M_Z * (M_v * Real.exp ((- (γ₀ * η)) * z)) :=
                  mul_le_mul_of_nonneg_right hZ_le (mul_nonneg hMv0 (Real.exp_nonneg _))
              _ = (M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z) := by ring
    have hv_tight' : ∀ k : Fin m, |v z k| ≤ (M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z) := by
      intro k
      refine le_trans (hv_tight k) ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _)
    have hv_le : |v z i| ≤ M_c * Real.exp ((- (γ₀ * η)) * z) := by
      refine le_trans (hv_tight' i) ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [(rfl : M_c = M_op * (M_Z * M_v))]
      nlinarith [mul_nonneg (by linarith : 0 ≤ M_Z) hMv0]
    have hf_le : |f z i| ≤ M_c * Real.exp ((- (γ₀ * η)) * z) := by
      refine le_trans (hf_tight i) ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [(rfl : M_c = M_op * (M_Z * M_v))]
      nlinarith [mul_nonneg (by linarith : 0 ≤ M_Z) hMv0]
    have hvp_le : |v' z i| ≤ η * M_c * Real.exp ((- (γ₀ * η)) * z) := by
      dsimp only [v']
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hη]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      have h1 : |(B_c *ᵥ v z) i| ≤
          (∑ j : Fin m, |B_c i j|) * ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv_tight' j) (abs_nonneg _)
      have h2 : |(S₀ *ᵥ f z) i| ≤
          (∑ j : Fin m, |S₀ i j|) * ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf_tight j) (abs_nonneg _)
      have hB_row : ∑ j : Fin m, |B_c i j| ≤ ∑ r : Fin m, ∑ s : Fin m, |B_c r s| :=
        Finset.single_le_sum (f := fun r => ∑ s : Fin m, |B_c r s|)
          (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg (B_c r s)) (Finset.mem_univ i)
      have hS_row : ∑ j : Fin m, |S₀ i j| ≤ ∑ r : Fin m, ∑ s : Fin m, |S₀ r s| :=
        Finset.single_le_sum (f := fun r => ∑ s : Fin m, |S₀ r s|)
          (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg (S₀ r s)) (Finset.mem_univ i)
      have hA_nonneg : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |A₀ r s| :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
      have htri : |(B_c *ᵥ v z) i - (S₀ *ᵥ f z) i| ≤ |(B_c *ᵥ v z) i| + |(S₀ *ᵥ f z) i| :=
        abs_sub _ _
      have hop_le : (∑ j : Fin m, |B_c i j|) + (∑ j : Fin m, |S₀ i j|) ≤ M_op := by
        dsimp [M_op]; linarith
      calc |(B_c *ᵥ v z) i - (S₀ *ᵥ f z) i|
          ≤ ((∑ j : Fin m, |B_c i j|) + (∑ j : Fin m, |S₀ i j|)) *
              ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) := by linarith
        _ ≤ M_op * ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) :=
            mul_le_mul_of_nonneg_right hop_le
              (mul_nonneg (mul_nonneg (by linarith) hMv0) (Real.exp_nonneg _))
        _ = M_c * Real.exp ((- (γ₀ * η)) * z) := by dsimp [M_c]; ring
    have hfp_le : |f' z i| ≤ η * M_c * Real.exp ((- (γ₀ * η)) * z) := by
      dsimp only [f']
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_pos hη]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      have h1 : |((- A₀) *ᵥ v z) i| ≤
          (∑ j : Fin m, |A₀ i j|) * ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [Matrix.neg_apply, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (hv_tight' j) (abs_nonneg _)
      have h2 : |(B_cᵀ *ᵥ f z) i| ≤
          (∑ j : Fin m, |B_c j i|) * ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [Matrix.transpose_apply, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf_tight j) (abs_nonneg _)
      have hA_row : ∑ j : Fin m, |A₀ i j| ≤ ∑ r : Fin m, ∑ s : Fin m, |A₀ r s| :=
        Finset.single_le_sum (f := fun r => ∑ s : Fin m, |A₀ r s|)
          (fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg (A₀ r s)) (Finset.mem_univ i)
      have hB_col : ∑ j : Fin m, |B_c j i| ≤ ∑ r : Fin m, ∑ s : Fin m, |B_c r s| := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun r s => |B_c r s|)]
        exact Finset.single_le_sum (f := fun s => ∑ r : Fin m, |B_c r s|)
          (fun s _ => Finset.sum_nonneg fun r _ => abs_nonneg (B_c r s)) (Finset.mem_univ i)
      have hS_nonneg : 0 ≤ ∑ r : Fin m, ∑ s : Fin m, |S₀ r s| :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => abs_nonneg _
      have htri : |((- A₀) *ᵥ v z) i + (B_cᵀ *ᵥ f z) i| ≤
          |((- A₀) *ᵥ v z) i| + |(B_cᵀ *ᵥ f z) i| := abs_add_le _ _
      have hop_le : (∑ j : Fin m, |A₀ i j|) + (∑ j : Fin m, |B_c j i|) ≤ M_op := by
        dsimp [M_op]; linarith
      calc |((- A₀) *ᵥ v z) i + (B_cᵀ *ᵥ f z) i|
          ≤ ((∑ j : Fin m, |A₀ i j|) + (∑ j : Fin m, |B_c j i|)) *
              ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) := by linarith
        _ ≤ M_op * ((M_Z * M_v) * Real.exp ((- (γ₀ * η)) * z)) :=
            mul_le_mul_of_nonneg_right hop_le
              (mul_nonneg (mul_nonneg (by linarith) hMv0) (Real.exp_nonneg _))
        _ = M_c * Real.exp ((- (γ₀ * η)) * z) := by dsimp [M_c]; ring
    exact ⟨hv_le, hf_le, hvp_le, hfp_le⟩
  have hα_pos : 0 < γ₀ * η := mul_pos hγ₀ hη
  have hvac : ∀ g : ℝ → ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Ioc (0 : ℝ) 0, |g z| ≤ B :=
    fun _ => ⟨0, le_rfl, fun _ hz => False.elim (lt_irrefl 0 (lt_of_lt_of_le hz.1 hz.2))⟩
  have hv_trial : IsTrialField v v' := by
    refine ⟨fun i => (hv_cont i).continuousOn, fun i => (hvp_cont i).measurable, hv_ftc,
      fun i => (l2_and_tendsto_of_tail_exp le_rfl hα_pos hMc0 (hv_cont i).measurable
        (hvac _) (fun z hz => (hbnds z hz i).1)).1,
      fun i => (l2_and_tendsto_of_tail_exp le_rfl hα_pos (mul_nonneg hη.le hMc0)
        (hvp_cont i).measurable (hvac _) (fun z hz => (hbnds z hz i).2.2.1)).1,
      fun i => (l2_and_tendsto_of_tail_exp le_rfl hα_pos hMc0 (hv_cont i).measurable
        (hvac _) (fun z hz => (hbnds z hz i).1)).2⟩
  have hf_trial : IsTrialField f f' := by
    refine ⟨fun i => (hf_cont i).continuousOn, fun i => (hfp_cont i).measurable, hf_ftc,
      fun i => (l2_and_tendsto_of_tail_exp le_rfl hα_pos hMc0 (hf_cont i).measurable
        (hvac _) (fun z hz => (hbnds z hz i).2.1)).1,
      fun i => (l2_and_tendsto_of_tail_exp le_rfl hα_pos (mul_nonneg hη.le hMc0)
        (hfp_cont i).measurable (hvac _) (fun z hz => (hbnds z hz i).2.2.2)).1,
      fun i => (l2_and_tendsto_of_tail_exp le_rfl hα_pos hMc0 (hf_cont i).measurable
        (hvac _) (fun z hz => (hbnds z hz i).2.1)).2⟩
  have hv0 : v 0 = Z_c⁻¹ *ᵥ f₀ := by
    dsimp [v, v₀]; rw [max_self, mul_zero, zero_smul, matrixExp_zero, Matrix.one_mulVec]
  have hf0 : f 0 = f₀ := by
    dsimp [f]; rw [hv0, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z_c hZ_det, Matrix.one_mulVec]
  exact ⟨v, f, v', f', hv_trial, hf_trial, hv0, hf0, fun _ => ⟨rfl, rfl⟩, hbnds⟩

/-- **Theorem 4(b) (Wide-band layer-independence):**
If `ρ` and `(T, R, Γ)` are right-continuous at `z = 0⁺` with surface half-space downgoing
impedance `Z_surf`, then for every entry `(i, j)` the two-sided Cesàro average of
`A(ω, p) Herm(Z_{b,dn}⁻¹) A(ω, p)ᴴ` converges to `(Herm(Z_surf⁻¹))_{ij}`. -/
theorem theorem_matrix_part_b_wideband {m : ℕ} (P : StrohProfile m)
    {Z_dn Z_up Z_surf : Matrix (Fin m) (Fin m) ℝ}
    (hZdn : IsDowngoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_dn)
    (hZup : IsUpgoingImpedance (P.Sblock P.H) (P.Bblock P.H) (P.Ablock P.H) Z_up)
    (hZsurf : IsDowngoingImpedance (P.Sblock 0) (P.Bblock 0) (P.Ablock 0) Z_surf)
    (hρ_rc : ContinuousWithinAt P.ρ (Ici (0 : ℝ)) 0)
    (hT_rc : ∀ i j : Fin m, ContinuousWithinAt (fun z => P.Tmat z i j) (Ici (0 : ℝ)) 0)
    (hR_rc : ∀ i j : Fin m, ContinuousWithinAt (fun z => P.Rmat z i j) (Ici (0 : ℝ)) 0)
    (hΓ_rc : ∀ i j : Fin m, ContinuousWithinAt (fun z => P.Γmat z i j) (Ici (0 : ℝ)) 0) :
    ∀ i j : Fin m,
      let ZinvC := (Z_dn.map Complex.ofReal)⁻¹
      let ZsurfInvC := (Z_surf.map Complex.ofReal)⁻¹
      let F : ℝ → ℂ := fun ω =>
        (P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ) i j
      Tendsto (fun Ω : ℝ => ((1 / (2 * Ω) : ℝ) : ℂ) * ∫ ω in (-Ω)..Ω, F ω)
        atTop (𝓝 (hermPart ZsurfInvC i j)) := by
  -- Step 1: Constant surface half-space profile P₀ and Z_surf properties
  let P₀ : StrohProfile m := {
    hm := P.hm
    H := 1
    hH := zero_lt_one
    ρ := fun _ => P.ρ 0
    Tmat := fun _ => P.Tmat 0
    Rmat := fun _ => P.Rmat 0
    Γmat := fun _ => P.Γmat 0
    ρ_b := P.ρ 0
    T_b := P.Tmat 0
    R_b := P.Rmat 0
    Γ_b := P.Γmat 0
    c_min := P.c_min
    c_max := P.c_max
    δ₀ := P.δ₀
    hc_min := P.hc_min
    hδ₀ := P.hδ₀
    hρ_meas := measurable_const
    hT_meas := fun _ _ => measurable_const
    hR_meas := fun _ _ => measurable_const
    hΓ_meas := fun _ _ => measurable_const
    hbase := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    hT_symm := fun _ => P.hT_symm 0
    hΓ_symm := fun _ => P.hΓ_symm 0
    hT_pos := fun _ => P.hT_pos 0
    hΓ_nonneg := fun _ => P.hΓ_nonneg 0
    hbounds := fun _ => P.hbounds 0
    hsubcrit := fun _ => P.hsubcrit 0
  }
  obtain ⟨_, ⟨Z_up₀, hZup₀, _⟩, hZdn₀_prop, _⟩ := stroh_basement_impedances_existsUnique P₀
  have hZsurf_P₀ : IsDowngoingImpedance (P₀.Sblock P₀.H) (P₀.Bblock P₀.H) (P₀.Ablock P₀.H) Z_surf :=
    hZsurf
  have hZsurf_det : IsUnit Z_surf.det := (hZdn₀_prop Z_surf hZsurf_P₀).2
  have hZsurfT_det : IsUnit Z_surfᵀ.det := by rwa [Matrix.det_transpose]
  obtain ⟨_, _, ⟨hZsurf_neg_P₀, _⟩, _, _⟩ := theorem_matrix_part_a P₀ hZsurf_P₀ hZup₀
  have hZsurf_neg : IsDowngoingImpedance (P.Sblock 0) (- P.Bblock 0) (P.Ablock 0) Z_surfᵀ := by
    have hB : P₀.negSlowness.Bblock P₀.H = - P.Bblock 0 := by
      simp [P₀, StrohProfile.Bblock, StrohProfile.negSlowness]
    have hA : P₀.negSlowness.Ablock P₀.H = P.Ablock 0 := by
      simp [P₀, StrohProfile.Ablock, StrohProfile.negSlowness, Matrix.transpose_neg]
    have hS : P₀.negSlowness.Sblock P₀.H = P.Sblock 0 := rfl
    rwa [hS, hB, hA] at hZsurf_neg_P₀
  obtain ⟨Cp, γp, hCp, hγp, hdec_p⟩ := matrixExp_exp_decay P.hm hZsurf.2
  obtain ⟨Cm, γm, hCm, hγm, hdec_m⟩ := matrixExp_exp_decay P.hm hZsurf_neg.2
  let γ₀ : ℝ := min γp γm
  have hγ₀ : 0 < γ₀ := lt_min hγp hγm
  let C_e : ℝ := max Cp Cm
  have hCe : 0 < C_e := lt_of_lt_of_le hCp (le_max_left Cp Cm)
  have hdec_p' : ∀ t : ℝ, 0 ≤ t → ∀ k l : Fin m,
      |matrixExp (t • (P.Bblock 0 - P.Sblock 0 * Z_surf)) k l| ≤ C_e * Real.exp (- γ₀ * t) := by
    intro t ht k l
    refine le_trans (hdec_p t ht k l) ?_
    refine mul_le_mul (le_max_left Cp Cm) ?_ (Real.exp_nonneg _) hCe.le
    exact Real.exp_le_exp.mpr (by nlinarith [min_le_left γp γm])
  have hdec_m' : ∀ t : ℝ, 0 ≤ t → ∀ k l : Fin m,
      |matrixExp (t • (- P.Bblock 0 - P.Sblock 0 * Z_surfᵀ)) k l| ≤ C_e * Real.exp (- γ₀ * t) := by
    intro t ht k l
    refine le_trans (hdec_m t ht k l) ?_
    refine mul_le_mul (le_max_right Cp Cm) ?_ (Real.exp_nonneg _) hCe.le
    exact Real.exp_le_exp.mpr (by nlinarith [min_le_right γp γm])
  -- Step 2: Right-continuity of Q(z) and Q(z)⁻¹ at z = 0⁺
  obtain ⟨_, _, _, hQ_meas, hQinv_meas, _⟩ := stroh_blocks_measurable P
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hQ_props⟩ := stroh_uniform_bounds P
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hT0_pd : (P.Tmat 0).PosDef := by
    have hc_pd : (P.c_min • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul P.hc_min
    have hsum := hc_pd.add_posSemidef (P.hT_pos 0)
    simpa only [add_sub_cancel] using hsum
  have hT0_det : (P.Tmat 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (P.Tmat 0)).mp hT0_pd.isUnit).ne_zero
  have hS_rc : ∀ k l : Fin m, ContinuousWithinAt (fun z => P.Sblock z k l) (Ici (0 : ℝ)) 0 :=
    fun k l => continuousWithinAt_matrix_inv hT_rc hT0_det k l
  have hB_rc : ∀ k l : Fin m, ContinuousWithinAt (fun z => P.Bblock z k l) (Ici (0 : ℝ)) 0 := by
    intro k l
    unfold ContinuousWithinAt
    simp only [StrohProfile.Bblock, Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun r _ => (hS_rc k r).mul (hR_rc r l)
  have hA_rc : ∀ k l : Fin m, ContinuousWithinAt (fun z => P.Ablock z k l) (Ici (0 : ℝ)) 0 := by
    intro k l
    unfold ContinuousWithinAt
    simp only [StrohProfile.Ablock, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    refine ((hρ_rc.mul continuousWithinAt_const).sub (hΓ_rc k l)).add ?_
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    exact (tendsto_finsetSum Finset.univ fun s _ => (hR_rc s k).mul (hS_rc s r)).mul (hR_rc r l)
  have hQ_rc : ∀ p q : Fin m ⊕ Fin m,
      ContinuousWithinAt (fun z => P.energyMatrix z p q) (Ici (0 : ℝ)) 0 := by
    intro p q
    rcases p with k | k <;> rcases q with l | l
    · exact hA_rc k l
    · simp only [StrohProfile.energyMatrix, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.transpose_apply]
      exact (hB_rc l k).neg
    · simp only [StrohProfile.energyMatrix, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      exact (hB_rc k l).neg
    · exact hS_rc k l
  have hQ0_det : (P.energyMatrix 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (P.energyMatrix 0)).mp (hQ_props 0).2.2.2.2.1.isUnit).ne_zero
  have hQinv_rc : ∀ p q : Fin m ⊕ Fin m,
      ContinuousWithinAt (fun z => (P.energyMatrix z)⁻¹ p q) (Ici (0 : ℝ)) 0 :=
    fun p q => continuousWithinAt_matrix_inv hQ_rc hQ0_det p q
  -- Step 3: High-η limit Y_H(η) → Y₀_H := symPart (Z_surf⁻¹)
  let Y_H : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun η => symPart (Matrix.of fun k l => (P.mobility Z_dn (η : ℂ) k l).re)
  let Y₀_H : Matrix (Fin m) (Fin m) ℝ := symPart (Z_surf⁻¹)
  have hquad_tendsto : ∀ f₀ : Fin m → ℝ,
      Tendsto (fun η : ℝ => f₀ ⬝ᵥ (Y_H η *ᵥ f₀)) atTop (𝓝 (f₀ ⬝ᵥ (Y₀_H *ᵥ f₀))) := by
    intro f₀
    obtain ⟨Mp, hMp0, hexp_p⟩ :=
      halfspace_exp_trial P.hm (P.Sblock 0) (P.Bblock 0) (P.Ablock 0) Z_surf
        hZsurf_det hZsurf.1 hCe hγ₀ hdec_p' f₀
    obtain ⟨Mm, hMm0, hexp_m⟩ :=
      halfspace_exp_trial P.hm (P.Sblock 0) (- P.Bblock 0) (P.Ablock 0) Z_surfᵀ
        hZsurfT_det hZsurf_neg.1 hCe hγ₀ hdec_m' f₀
    let Cf : ℝ := Mp + Mm
    have hCf0 : 0 ≤ Cf := add_nonneg hMp0 hMm0
    let L : ℝ := f₀ ⬝ᵥ (Y₀_H *ᵥ f₀)
    -- Show L ≥ 0 using η = 1 on P₀
    have hL_nonneg : 0 ≤ L := by
      obtain ⟨vp1, fp1, vp1', fp1', hvp1, hfp1, hvp10, hfp10, hode1_p, _⟩ := hexp_p zero_lt_one
      obtain ⟨vm1, fm1, vm1', fm1', hvm1, hfm1, hvm10, hfm10, hode1_m, _⟩ := hexp_m zero_lt_one
      let ve1 : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp1 z k + vm1 z k)
      let ve1' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp1' z k + vm1' z k)
      let vo1 : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp1 z k - vm1 z k)
      let vo1' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp1' z k - vm1' z k)
      let fe1 : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp1 z k + fm1 z k)
      let fe1' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp1' z k + fm1' z k)
      let fo1 : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp1 z k - fm1 z k)
      let fo1' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp1' z k - fm1' z k)
      have hve10 : ve1 0 = Y₀_H *ᵥ f₀ := by
        ext k
        rw [← Matrix.transpose_nonsing_inv] at hvm10
        simp only [ve1, Y₀_H, symPart, hvp10, hvm10, Matrix.smul_mulVec, Matrix.add_mulVec,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hfe10 : fe1 0 = f₀ := by ext k; simp [fe1, hfp10, hfm10]; ring
      have hfo10 : fo1 0 = 0 := by ext k; simp [fo1, hfp10, hfm10]
      have hcg12 : ∀ z : ℝ,
          Sum.elim (fo1' z) (ve1' z) = - ((1 : ℝ) • (P₀.energyMatrix z *ᵥ Sum.elim (vo1 z) (fe1 z))) ∧
          Sum.elim (fe1' z) (vo1' z) = - ((1 : ℝ) • (P₀.energyMatrix z *ᵥ Sum.elim (ve1 z) (fo1 z))) :=
        fun z => cg_even_odd_pointwise (P.Sblock 0) (P.Bblock 0) (P.Ablock 0) 1
          (vp1 z) (fp1 z) (vm1 z) (fm1 z) (vp1' z) (fp1' z) (vm1' z) (fm1' z)
          (hode1_p z).1 (hode1_p z).2 (hode1_m z).1 (hode1_m z).2
      obtain ⟨hD1, _, _, _⟩ := cg_saddle_optimality P₀ zero_lt_one
        (isTrialField_const_mul (1 / 2) (isTrialField_add hvp1 hvm1))
        (isTrialField_const_mul (1 / 2) (isTrialField_sub hfp1 hfm1))
        (isTrialField_const_mul (1 / 2) (isTrialField_add hfp1 hfm1))
        (isTrialField_const_mul (1 / 2) (isTrialField_sub hvp1 hvm1))
        hfo10 (fun z _ => (hcg12 z).1) (fun z _ => (hcg12 z).2)
      have hdot1 : (ve1 0) ⬝ᵥ (fe1 0) = L := by rw [hve10, hfe10, dotProduct_comm]
      rw [← hdot1, ← hD1]
      unfold cgDirichlet
      refine setIntegral_nonneg measurableSet_Ioi fun z _ => ?_
      dsimp only
      have hQ0_eq : P₀.energyMatrix z = P.energyMatrix 0 := rfl
      rw [hQ0_eq]
      have h1 : 0 ≤ Sum.elim (ve1 z) (fo1 z) ⬝ᵥ (P.energyMatrix 0 *ᵥ Sum.elim (ve1 z) (fo1 z)) := by
        simpa using (hQ_props 0).2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 ≤ Sum.elim (fo1' z) (ve1' z) ⬝ᵥ
          ((P.energyMatrix 0)⁻¹ *ᵥ Sum.elim (fo1' z) (ve1' z)) := by
        simpa using (hQ_props 0).2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      positivity
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    let ε : ℝ := ε' / (2 * (L + 1))
    have hε : 0 < ε := by positivity
    have hεL : ε * L < ε' / 2 := by
      have hL1 : 0 < L + 1 := by linarith
      dsimp only [ε]
      have h1 : L < L + 1 := by linarith
      calc ε' / (2 * (L + 1)) * L
          = (ε' / 2) * (L / (L + 1)) := by field_simp [hL1.ne']
        _ < (ε' / 2) * 1 := by
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rwa [div_lt_one hL1]
        _ = ε' / 2 := mul_one _
    let N : ℝ := (Fintype.card (Fin m ⊕ Fin m) : ℝ)
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    let θ : ℝ := ε * c₁ / (N + 1)
    let θ' : ℝ := ε * c₂⁻¹ / (N + 1)
    have hθ : 0 < θ := by positivity
    have hθ' : 0 < θ' := by positivity
    have hev_rc : ∀ᶠ z : ℝ in 𝓝[Ici (0 : ℝ)] 0,
        (∀ p q : Fin m ⊕ Fin m, |P.energyMatrix z p q - P.energyMatrix 0 p q| ≤ θ) ∧
        (∀ p q : Fin m ⊕ Fin m, |(P.energyMatrix z)⁻¹ p q - (P.energyMatrix 0)⁻¹ p q| ≤ θ') := by
      refine (eventually_all.mpr fun p => eventually_all.mpr fun q => ?_).and
        (eventually_all.mpr fun p => eventually_all.mpr fun q => ?_)
      · have h1 : Tendsto (fun z => |P.energyMatrix z p q - P.energyMatrix 0 p q|)
            (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
          simpa using ((hQ_rc p q).sub_const (P.energyMatrix 0 p q)).norm
        filter_upwards [h1.eventually (gt_mem_nhds hθ)] with z hz
        exact le_of_lt hz
      · have h1 : Tendsto (fun z => |(P.energyMatrix z)⁻¹ p q - (P.energyMatrix 0)⁻¹ p q|)
            (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
          simpa using ((hQinv_rc p q).sub_const ((P.energyMatrix 0)⁻¹ p q)).norm
        filter_upwards [h1.eventually (gt_mem_nhds hθ')] with z hz
        exact le_of_lt hz
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_rc
    let δ₁ : ℝ := δ / 2
    have hδ₁ : 0 < δ₁ := by positivity
    have hquad_pert : ∀ (Δ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) {τ : ℝ}, 0 ≤ τ →
        (∀ p q, |Δ p q| ≤ τ) → ∀ w : Fin m ⊕ Fin m → ℝ,
        w ⬝ᵥ (Δ *ᵥ w) ≤ τ * N * (w ⬝ᵥ w) := by
      intro Δ τ hτ hΔ w
      have h1 : w ⬝ᵥ (Δ *ᵥ w) ≤ ∑ p : Fin m ⊕ Fin m, ∑ q : Fin m ⊕ Fin m,
          τ * ((1 / 2 : ℝ) * ((w p) ^ 2 + (w q) ^ 2)) := by
        calc w ⬝ᵥ (Δ *ᵥ w)
            ≤ |w ⬝ᵥ (Δ *ᵥ w)| := le_abs_self _
          _ = |∑ p : Fin m ⊕ Fin m, ∑ q : Fin m ⊕ Fin m, w p * Δ p q * w q| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          _ ≤ ∑ p : Fin m ⊕ Fin m, ∑ q : Fin m ⊕ Fin m, |w p * Δ p q * w q| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : Fin m ⊕ Fin m, ∑ q : Fin m ⊕ Fin m,
                τ * ((1 / 2 : ℝ) * ((w p) ^ 2 + (w q) ^ 2)) := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              rw [abs_mul, abs_mul]
              have hprod : |w p| * |w q| ≤ (1 / 2 : ℝ) * ((w p) ^ 2 + (w q) ^ 2) := by
                nlinarith [abs_nonneg (w p), abs_nonneg (w q), sq_abs (w p), sq_abs (w q),
                  sq_nonneg (|w p| - |w q|)]
              calc |w p| * |Δ p q| * |w q|
                  = |Δ p q| * (|w p| * |w q|) := by ring
                _ ≤ τ * ((1 / 2 : ℝ) * ((w p) ^ 2 + (w q) ^ 2)) :=
                    mul_le_mul (hΔ p q) hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hτ
      have h2 : (∑ p : Fin m ⊕ Fin m, ∑ q : Fin m ⊕ Fin m,
            τ * ((1 / 2 : ℝ) * ((w p) ^ 2 + (w q) ^ 2))) = τ * N * (w ⬝ᵥ w) := by
        dsimp only [N]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [dotProduct, pow_two, ← Finset.mul_sum]
        ring
      rwa [h2] at h1
    have hnear : ∀ z ∈ Ioc (0 : ℝ) δ₁, ∀ w w' : Fin m ⊕ Fin m → ℝ,
        w ⬝ᵥ (P.energyMatrix z *ᵥ w) ≤ (1 + ε) * (w ⬝ᵥ (P.energyMatrix 0 *ᵥ w)) ∧
        w' ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ w') ≤ (1 + ε) * (w' ⬝ᵥ ((P.energyMatrix 0)⁻¹ *ᵥ w')) := by
      intro z hz w w'
      have hz_mem : z ∈ Metric.ball (0 : ℝ) δ ∩ Ici (0 : ℝ) := by
        refine ⟨?_, hz.1.le⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]
        dsimp [δ₁] at hz
        linarith [hz.2]
      obtain ⟨hQz, hQinvz⟩ := hδ hz_mem
      have hc1_w : c₁ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (P.energyMatrix 0 *ᵥ w) := by
        have h0 : 0 ≤ w ⬝ᵥ ((P.energyMatrix 0 - c₁ • (1 : Matrix _ _ ℝ)) *ᵥ w) := by
          simpa using (hQ_props 0).1.dotProduct_mulVec_nonneg w
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul] at h0
        linarith
      have hc2_wp : c₂⁻¹ * (w' ⬝ᵥ w') ≤ w' ⬝ᵥ ((P.energyMatrix 0)⁻¹ *ᵥ w') := by
        have h0 : 0 ≤ w' ⬝ᵥ (((P.energyMatrix 0)⁻¹ - c₂⁻¹ • (1 : Matrix _ _ ℝ)) *ᵥ w') := by
          simpa using (hQ_props 0).2.2.1.dotProduct_mulVec_nonneg w'
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul] at h0
        linarith
      refine ⟨?_, ?_⟩
      · have hp1 := hquad_pert (P.energyMatrix z - P.energyMatrix 0) hθ.le hQz w
        have hθN : θ * N ≤ ε * c₁ := by
          rw [(rfl : θ = ε * c₁ / (N + 1)), div_mul_eq_mul_div]
          have hN1 : 0 < N + 1 := by linarith
          rw [div_le_iff₀ hN1]
          nlinarith [mul_nonneg hε.le hc₁.le]
        have hww0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun p _ => mul_self_nonneg (w p)
        have hdiff : w ⬝ᵥ ((P.energyMatrix z - P.energyMatrix 0) *ᵥ w) ≤
            ε * (w ⬝ᵥ (P.energyMatrix 0 *ᵥ w)) := by
          calc w ⬝ᵥ ((P.energyMatrix z - P.energyMatrix 0) *ᵥ w)
              ≤ (θ * N) * (w ⬝ᵥ w) := hp1
            _ ≤ (ε * c₁) * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_right hθN hww0
            _ = ε * (c₁ * (w ⬝ᵥ w)) := by ring
            _ ≤ ε * (w ⬝ᵥ (P.energyMatrix 0 *ᵥ w)) := mul_le_mul_of_nonneg_left hc1_w hε.le
        rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
        linarith
      · have hp2 := hquad_pert ((P.energyMatrix z)⁻¹ - (P.energyMatrix 0)⁻¹) hθ'.le hQinvz w'
        have hθ'N : θ' * N ≤ ε * c₂⁻¹ := by
          rw [(rfl : θ' = ε * c₂⁻¹ / (N + 1)), div_mul_eq_mul_div]
          have hN1 : 0 < N + 1 := by linarith
          rw [div_le_iff₀ hN1]
          nlinarith [mul_nonneg hε.le (inv_nonneg.mpr hc₂.le)]
        have hww0 : 0 ≤ w' ⬝ᵥ w' := Finset.sum_nonneg fun p _ => mul_self_nonneg (w' p)
        have hdiff : w' ⬝ᵥ (((P.energyMatrix z)⁻¹ - (P.energyMatrix 0)⁻¹) *ᵥ w') ≤
            ε * (w' ⬝ᵥ ((P.energyMatrix 0)⁻¹ *ᵥ w')) := by
          calc w' ⬝ᵥ (((P.energyMatrix z)⁻¹ - (P.energyMatrix 0)⁻¹) *ᵥ w')
              ≤ (θ' * N) * (w' ⬝ᵥ w') := hp2
            _ ≤ (ε * c₂⁻¹) * (w' ⬝ᵥ w') := mul_le_mul_of_nonneg_right hθ'N hww0
            _ = ε * (c₂⁻¹ * (w' ⬝ᵥ w')) := by ring
            _ ≤ ε * (w' ⬝ᵥ ((P.energyMatrix 0)⁻¹ *ᵥ w')) := mul_le_mul_of_nonneg_left hc2_wp hε.le
        rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
        linarith
    let K_tail : ℝ := (c₂ + c₁⁻¹) * N * Cf ^ 2
    have hKtail0 : 0 ≤ K_tail := by positivity
    let C_tail : ℝ := K_tail / (2 * γ₀)
    have htail_lim : Tendsto (fun η : ℝ => C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η))
        atTop (𝓝 0) := by
      have hα : 0 < 2 * γ₀ * δ₁ := by positivity
      simpa using (tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atTop_atBot hα)))
    obtain ⟨η₁, hη₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε' / 2) (by positivity)
    refine ⟨max η₁ 1, fun η hη_ge => ?_⟩
    have hη : 0 < η := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right η₁ 1) hη_ge)
    have htail_lt : C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η) < ε' / 2 := by
      have h := hη₁ η (le_trans (le_max_left η₁ 1) hη_ge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    obtain ⟨vp, fp, vp', fp', hvp, hfp, hvp0, hfp0, hode_p, hbnd_p⟩ := hexp_p hη
    obtain ⟨vm, fm, vm', fm', hvm, hfm, hvm0, hfm0, hode_m, hbnd_m⟩ := hexp_m hη
    let v_e : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp z k + vm z k)
    let v_e' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp' z k + vm' z k)
    let v_o : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp z k - vm z k)
    let v_o' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (vp' z k - vm' z k)
    let f_e : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp z k + fm z k)
    let f_e' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp' z k + fm' z k)
    let f_o : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp z k - fm z k)
    let f_o' : ℝ → Fin m → ℝ := fun z k => (1 / 2 : ℝ) * (fp' z k - fm' z k)
    have hve : IsTrialField v_e v_e' := isTrialField_const_mul (1 / 2) (isTrialField_add hvp hvm)
    have hvo : IsTrialField v_o v_o' := isTrialField_const_mul (1 / 2) (isTrialField_sub hvp hvm)
    have hfe : IsTrialField f_e f_e' := isTrialField_const_mul (1 / 2) (isTrialField_add hfp hfm)
    have hfo : IsTrialField f_o f_o' := isTrialField_const_mul (1 / 2) (isTrialField_sub hfp hfm)
    have hve0 : v_e 0 = Y₀_H *ᵥ f₀ := by
      ext k
      rw [← Matrix.transpose_nonsing_inv] at hvm0
      simp only [v_e, Y₀_H, symPart, hvp0, hvm0, Matrix.smul_mulVec, Matrix.add_mulVec,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hfe0 : f_e 0 = f₀ := by ext k; simp [f_e, hfp0, hfm0]; ring
    have hfo0 : f_o 0 = 0 := by ext k; simp [f_o, hfp0, hfm0]
    have hcg12_0 : ∀ z : ℝ,
        Sum.elim (f_o' z) (v_e' z) = - (η • (P₀.energyMatrix z *ᵥ Sum.elim (v_o z) (f_e z))) ∧
        Sum.elim (f_e' z) (v_o' z) = - (η • (P₀.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) :=
      fun z => cg_even_odd_pointwise (P.Sblock 0) (P.Bblock 0) (P.Ablock 0) η
        (vp z) (fp z) (vm z) (fm z) (vp' z) (fp' z) (vm' z) (fm' z)
        (hode_p z).1 (hode_p z).2 (hode_m z).1 (hode_m z).2
    obtain ⟨hD0_val, hT0_val, _, _⟩ :=
      cg_saddle_optimality P₀ hη hve hfo hfe hvo hfo0
        (fun z _ => (hcg12_0 z).1) (fun z _ => (hcg12_0 z).2)
    have hdot0 : (v_e 0) ⬝ᵥ (f_e 0) = L := by rw [hve0, hfe0, dotProduct_comm]
    rw [hdot0] at hD0_val hT0_val
    -- Unified upper bound on ∫_{Ioi 0} (η wᵀ Q(z) w + (1/η) w'ᵀ Q(z)⁻¹ w') for any (u,v) from {v_e,v_o,f_e,f_o}
    have hbound_cg : ∀ {u u' v v' : ℝ → Fin m → ℝ}
        (hu : IsTrialField u u') (hv : IsTrialField v v')
        (hub : ∀ z : ℝ, 0 ≤ z → ∀ k : Fin m,
          |u z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) ∧
          |v z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) ∧
          |u' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) ∧
          |v' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z)),
        (∫ z in Ioi (0 : ℝ),
          (η * (Sum.elim (u z) (v z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (u z) (v z))) +
           (1 / η) * (Sum.elim (v' z) (u' z) ⬝ᵥ
             ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (v' z) (u' z))))) ≤
        (1 + ε) * (∫ z in Ioi (0 : ℝ),
          (η * (Sum.elim (u z) (v z) ⬝ᵥ (P.energyMatrix 0 *ᵥ Sum.elim (u z) (v z))) +
           (1 / η) * (Sum.elim (v' z) (u' z) ⬝ᵥ
             ((P.energyMatrix 0)⁻¹ *ᵥ Sum.elim (v' z) (u' z))))) +
        C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η) := by
      intro u u' v v' hu hv hub
      let IP : ℝ → ℝ := fun z =>
        η * (Sum.elim (u z) (v z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (u z) (v z))) +
        (1 / η) * (Sum.elim (v' z) (u' z) ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (v' z) (u' z)))
      let I0 : ℝ → ℝ := fun z =>
        η * (Sum.elim (u z) (v z) ⬝ᵥ (P.energyMatrix 0 *ᵥ Sum.elim (u z) (v z))) +
        (1 / η) * (Sum.elim (v' z) (u' z) ⬝ᵥ ((P.energyMatrix 0)⁻¹ *ᵥ Sum.elim (v' z) (u' z)))
      obtain ⟨hw_m, hw_sq, _, _⟩ := sum_elim_trial_meas_sq hu hv
      obtain ⟨_, _, hwp_m, hwp_sq⟩ := sum_elim_trial_meas_sq hv hu
      have hint_IP : IntegrableOn IP (Ioi (0 : ℝ)) volume :=
        ((cg_quad_integrableOn hc₂.le hQ_meas (fun z => (hQ_props z).2.2.2.2.2.2.1)
          hw_m hw_m hw_sq hw_sq).const_mul η).add
        ((cg_quad_integrableOn (inv_nonneg.mpr hc₁.le) hQinv_meas
          (fun z => (hQ_props z).2.2.2.2.2.2.2.1) hwp_m hwp_m hwp_sq hwp_sq).const_mul (1 / η))
      have hint_I0 : IntegrableOn I0 (Ioi (0 : ℝ)) volume :=
        ((cg_quad_integrableOn (A := fun _ => P.energyMatrix 0) hc₂.le
          (fun _ _ => measurable_const)
          (fun _ => (hQ_props 0).2.2.2.2.2.2.1) hw_m hw_m hw_sq hw_sq).const_mul η).add
        ((cg_quad_integrableOn (A := fun _ => (P.energyMatrix 0)⁻¹) (inv_nonneg.mpr hc₁.le)
          (fun _ _ => measurable_const)
          (fun _ => (hQ_props 0).2.2.2.2.2.2.2.1) hwp_m hwp_m hwp_sq hwp_sq).const_mul (1 / η))
      have hsplit_P : ∫ z in Ioi (0 : ℝ), IP z =
          (∫ z in Ioc (0 : ℝ) δ₁, IP z) + (∫ z in Ioi δ₁, IP z) := by
        rw [← intervalIntegral.integral_of_le hδ₁.le,
          intervalIntegral.integral_interval_add_Ioi hint_IP
            (hint_IP.mono_set (Ioi_subset_Ioi hδ₁.le))]
      have hsplit_0 : ∫ z in Ioi (0 : ℝ), I0 z =
          (∫ z in Ioc (0 : ℝ) δ₁, I0 z) + (∫ z in Ioi δ₁, I0 z) := by
        rw [← intervalIntegral.integral_of_le hδ₁.le,
          intervalIntegral.integral_interval_add_Ioi hint_I0
            (hint_I0.mono_set (Ioi_subset_Ioi hδ₁.le))]
      have hI0_tail_nonneg : 0 ≤ ∫ z in Ioi δ₁, I0 z := by
        refine setIntegral_nonneg measurableSet_Ioi fun z _ => ?_
        dsimp only [I0]
        have h1 : 0 ≤ Sum.elim (u z) (v z) ⬝ᵥ (P.energyMatrix 0 *ᵥ Sum.elim (u z) (v z)) := by
          simpa using (hQ_props 0).2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
        have h2 : 0 ≤ Sum.elim (v' z) (u' z) ⬝ᵥ
            ((P.energyMatrix 0)⁻¹ *ᵥ Sum.elim (v' z) (u' z)) := by
          simpa using (hQ_props 0).2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
        positivity
      have hhead_le : ∫ z in Ioc (0 : ℝ) δ₁, IP z ≤ (1 + ε) * ∫ z in Ioi (0 : ℝ), I0 z := by
        have h1 : ∫ z in Ioc (0 : ℝ) δ₁, IP z ≤
            ∫ z in Ioc (0 : ℝ) δ₁, (1 + ε) * I0 z := by
          refine setIntegral_mono_on (hint_IP.mono_set Ioc_subset_Ioi_self)
            ((hint_I0.mono_set Ioc_subset_Ioi_self).const_mul (1 + ε)) measurableSet_Ioc
            fun z hz => ?_
          obtain ⟨hq1, hq2⟩ := hnear z hz (Sum.elim (u z) (v z)) (Sum.elim (v' z) (u' z))
          dsimp only [IP, I0]
          have h1' := mul_le_mul_of_nonneg_left hq1 hη.le
          have h2' := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ 1 / η)
          linarith
        rw [integral_const_mul] at h1
        have h2 : ∫ z in Ioc (0 : ℝ) δ₁, I0 z ≤ ∫ z in Ioi (0 : ℝ), I0 z := by linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have htail_le : ∫ z in Ioi δ₁, IP z ≤ C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η) := by
        let g_exp : ℝ → ℝ := fun z => (η * K_tail) * Real.exp ((- (2 * γ₀ * η)) * z)
        have ha_neg : - (2 * γ₀ * η) < 0 := by
          have : 0 < 2 * γ₀ * η := by positivity
          linarith
        have hint_g : IntegrableOn g_exp (Ioi δ₁) volume :=
          (integrableOn_exp_mul_Ioi ha_neg δ₁).const_mul (η * K_tail)
        have hmono : ∫ z in Ioi δ₁, IP z ≤ ∫ z in Ioi δ₁, g_exp z := by
          refine setIntegral_mono_on (hint_IP.mono_set (Ioi_subset_Ioi hδ₁.le)) hint_g
            measurableSet_Ioi fun z hz => ?_
          have hz0 : 0 ≤ z := le_of_lt (lt_trans hδ₁ hz)
          let w := Sum.elim (u z) (v z)
          let wp := Sum.elim (v' z) (u' z)
          have hw_Q : w ⬝ᵥ (P.energyMatrix z *ᵥ w) ≤ c₂ * (w ⬝ᵥ w) := by
            have h0 : 0 ≤ w ⬝ᵥ ((c₂ • (1 : Matrix _ _ ℝ) - P.energyMatrix z) *ᵥ w) := by
              simpa using (hQ_props z).2.1.dotProduct_mulVec_nonneg w
            rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_smul, smul_eq_mul] at h0
            linarith
          have hwp_Qinv : wp ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ wp) ≤ c₁⁻¹ * (wp ⬝ᵥ wp) := by
            have h0 : 0 ≤ wp ⬝ᵥ ((c₁⁻¹ • (1 : Matrix _ _ ℝ) - (P.energyMatrix z)⁻¹) *ᵥ wp) := by
              simpa using (hQ_props z).2.2.2.1.dotProduct_mulVec_nonneg wp
            rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_smul, smul_eq_mul] at h0
            linarith
          have hw_norm : w ⬝ᵥ w ≤ N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
            simp only [dotProduct, N]
            calc ∑ p : Fin m ⊕ Fin m, w p * w p
                ≤ ∑ _p : Fin m ⊕ Fin m, (Cf * Real.exp ((- (γ₀ * η)) * z)) ^ 2 := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  rw [← pow_two, ← sq_abs]
                  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  rcases p with k | k
                  · exact (hub z hz0 k).1
                  · exact (hub z hz0 k).2.1
              _ = N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
                  dsimp only [N]
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, exp_pow_nat]
                  have hexp : Real.exp (((2 : ℕ) : ℝ) * ((- (γ₀ * η)) * z)) =
                      Real.exp ((- (2 * γ₀ * η)) * z) := by
                    congr 1; push_cast; ring
                  rw [hexp]
                  ring
          have hwp_norm : wp ⬝ᵥ wp ≤ N * η ^ 2 * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
            simp only [dotProduct, N]
            calc ∑ p : Fin m ⊕ Fin m, wp p * wp p
                ≤ ∑ _p : Fin m ⊕ Fin m, (η * Cf * Real.exp ((- (γ₀ * η)) * z)) ^ 2 := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  rw [← pow_two, ← sq_abs]
                  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  rcases p with k | k
                  · exact (hub z hz0 k).2.2.2
                  · exact (hub z hz0 k).2.2.1
              _ = N * η ^ 2 * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
                  dsimp only [N]
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, exp_pow_nat]
                  have hexp : Real.exp (((2 : ℕ) : ℝ) * ((- (γ₀ * η)) * z)) =
                      Real.exp ((- (2 * γ₀ * η)) * z) := by
                    congr 1; push_cast; ring
                  rw [hexp]
                  ring
          have ht1 : η * (w ⬝ᵥ (P.energyMatrix z *ᵥ w)) ≤
              η * c₂ * N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
            calc η * (w ⬝ᵥ (P.energyMatrix z *ᵥ w))
                ≤ η * (c₂ * (w ⬝ᵥ w)) := mul_le_mul_of_nonneg_left hw_Q hη.le
              _ ≤ η * (c₂ * (N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_norm hc₂.le) hη.le
              _ = η * c₂ * N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by ring
          have ht2 : (1 / η) * (wp ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ wp)) ≤
              η * c₁⁻¹ * N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
            have hη_ne : η ≠ 0 := hη.ne'
            calc (1 / η) * (wp ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ wp))
                ≤ (1 / η) * (c₁⁻¹ * (wp ⬝ᵥ wp)) :=
                  mul_le_mul_of_nonneg_left hwp_Qinv (by positivity)
              _ ≤ (1 / η) * (c₁⁻¹ * (N * η ^ 2 * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hwp_norm (inv_nonneg.mpr hc₁.le)) (by positivity)
              _ = η * c₁⁻¹ * N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) := by
                  field_simp
          change η * (w ⬝ᵥ (P.energyMatrix z *ᵥ w)) +
              (1 / η) * (wp ⬝ᵥ ((P.energyMatrix z)⁻¹ *ᵥ wp)) ≤
            (η * ((c₂ + c₁⁻¹) * N * Cf ^ 2)) * Real.exp ((- (2 * γ₀ * η)) * z)
          have hsum_eq : η * c₂ * N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) +
              η * c₁⁻¹ * N * Cf ^ 2 * Real.exp ((- (2 * γ₀ * η)) * z) =
              η * ((c₂ + c₁⁻¹) * N * Cf ^ 2) * Real.exp ((- (2 * γ₀ * η)) * z) := by ring
          linarith
        have hval_g : ∫ z in Ioi δ₁, g_exp z = C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η) := by
          dsimp only [g_exp, C_tail]
          rw [integral_const_mul, integral_exp_mul_Ioi ha_neg δ₁]
          have hη_ne : η ≠ 0 := hη.ne'
          have hγ_ne : γ₀ ≠ 0 := hγ₀.ne'
          have ha_ne : - (2 * γ₀ * η) ≠ 0 := ha_neg.ne
          have hexp_eq : (- (2 * γ₀ * η)) * δ₁ = (- (2 * γ₀ * δ₁)) * η := by ring
          rw [hexp_eq]
          field_simp [hη_ne, hγ_ne, ha_ne]
        rwa [hval_g] at hmono
      rw [hsplit_P]
      linarith
    have hbnd_avg : ∀ z : ℝ, 0 ≤ z → ∀ k : Fin m,
        |v_e z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |f_o z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |v_e' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |f_o' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |v_o z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |f_e z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |v_o' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) ∧
        |f_e' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) := by
      intro z hz k
      obtain ⟨hvp1, hfp1, hvpp1, hfpp1⟩ := hbnd_p z hz k
      obtain ⟨hvm1, hfm1, hvmp1, hfmp1⟩ := hbnd_m z hz k
      have hhalf : ∀ {a b A : ℝ}, |a| ≤ A → |b| ≤ A → |(1 / 2 : ℝ) * (a + b)| ≤ A ∧
          |(1 / 2 : ℝ) * (a - b)| ≤ A := by
        intro a b A ha hb
        refine ⟨?_, ?_⟩
        · calc |(1 / 2 : ℝ) * (a + b)| = (1 / 2 : ℝ) * |a + b| := by rw [abs_mul]; norm_num
            _ ≤ (1 / 2 : ℝ) * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_add_le a b) (by norm_num)
            _ ≤ A := by linarith
        · calc |(1 / 2 : ℝ) * (a - b)| = (1 / 2 : ℝ) * |a - b| := by rw [abs_mul]; norm_num
            _ ≤ (1 / 2 : ℝ) * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_sub a b) (by norm_num)
            _ ≤ A := by linarith
      have hv_A1 : |vp z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hvp1 (mul_le_mul_of_nonneg_right (by dsimp [Cf]; linarith) (Real.exp_nonneg _))
      have hv_A2 : |vm z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hvm1 (mul_le_mul_of_nonneg_right (by dsimp [Cf]; linarith) (Real.exp_nonneg _))
      have hf_A1 : |fp z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hfp1 (mul_le_mul_of_nonneg_right (by dsimp [Cf]; linarith) (Real.exp_nonneg _))
      have hf_A2 : |fm z k| ≤ Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hfm1 (mul_le_mul_of_nonneg_right (by dsimp [Cf]; linarith) (Real.exp_nonneg _))
      have hvp_A1 : |vp' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hvpp1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by dsimp [Cf]; linarith) hη.le) (Real.exp_nonneg _))
      have hvp_A2 : |vm' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hvmp1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by dsimp [Cf]; linarith) hη.le) (Real.exp_nonneg _))
      have hfp_A1 : |fp' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hfpp1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by dsimp [Cf]; linarith) hη.le) (Real.exp_nonneg _))
      have hfp_A2 : |fm' z k| ≤ η * Cf * Real.exp ((- (γ₀ * η)) * z) :=
        le_trans hfmp1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by dsimp [Cf]; linarith) hη.le) (Real.exp_nonneg _))
      exact ⟨(hhalf hv_A1 hv_A2).1, (hhalf hf_A1 hf_A2).2, (hhalf hvp_A1 hvp_A2).1,
        (hhalf hfp_A1 hfp_A2).2, (hhalf hv_A1 hv_A2).2, (hhalf hf_A1 hf_A2).1,
        (hhalf hvp_A1 hvp_A2).2, (hhalf hfp_A1 hfp_A2).1⟩
    obtain ⟨hDir_P, hThom_P⟩ := theorem_matrix_part_c_cg P hZdn hη
    obtain ⟨_, _, _, _, _, _, hYH_pd, _, _⟩ := stroh_real_mobility_props P hZdn hη
    -- Thomson upper bound: f₀ ⬝ᵥ (Y_H η *ᵥ f₀) ≤ (1 + ε) L + tail
    have hupper : f₀ ⬝ᵥ (Y_H η *ᵥ f₀) ≤
        (1 + ε) * L + C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η) := by
      have h1 := (hThom_P f₀).1 f_e v_o f_e' v_o' hfe hvo hfe0
      have h2 := hbound_cg hvo hfe (fun z hz k =>
        ⟨(hbnd_avg z hz k).2.2.2.2.1, (hbnd_avg z hz k).2.2.2.2.2.1,
         (hbnd_avg z hz k).2.2.2.2.2.2.1, (hbnd_avg z hz k).2.2.2.2.2.2.2⟩)
      have hT0_eq : (∫ z in Ioi (0 : ℝ),
          (η * (Sum.elim (v_o z) (f_e z) ⬝ᵥ (P.energyMatrix 0 *ᵥ Sum.elim (v_o z) (f_e z))) +
           (1 / η) * (Sum.elim (f_e' z) (v_o' z) ⬝ᵥ
             ((P.energyMatrix 0)⁻¹ *ᵥ Sum.elim (f_e' z) (v_o' z))))) = L := hT0_val
      rw [hT0_eq] at h2
      exact le_trans h1 h2
    -- Dirichlet + Legendre lower bound: (1 - ε) L - tail ≤ f₀ ⬝ᵥ (Y_H η *ᵥ f₀)
    have hlower : (1 - ε) * L - C_tail * Real.exp ((- (2 * γ₀ * δ₁)) * η) ≤
        f₀ ⬝ᵥ (Y_H η *ᵥ f₀) := by
      let v₀ : Fin m → ℝ := Y₀_H *ᵥ f₀
      have h1 := (hDir_P v₀).1 v_e f_o v_e' f_o' hve hfo hve0 hfo0
      have h2 := hbound_cg hve hfo (fun z hz k =>
        ⟨(hbnd_avg z hz k).1, (hbnd_avg z hz k).2.1,
         (hbnd_avg z hz k).2.2.1, (hbnd_avg z hz k).2.2.2.1⟩)
      have hD0_eq : (∫ z in Ioi (0 : ℝ),
          (η * (Sum.elim (v_e z) (f_o z) ⬝ᵥ (P.energyMatrix 0 *ᵥ Sum.elim (v_e z) (f_o z))) +
           (1 / η) * (Sum.elim (f_o' z) (v_e' z) ⬝ᵥ
             ((P.energyMatrix 0)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z))))) = L := hD0_val
      rw [hD0_eq] at h2
      have hleg := legendre_posDef_le hYH_pd f₀ v₀
      have hfv₀ : f₀ ⬝ᵥ v₀ = L := rfl
      have h1' : v₀ ⬝ᵥ (symPart (Matrix.of fun i j => (P.mobility Z_dn (η : ℂ) i j).re))⁻¹ *ᵥ v₀ ≤
          ∫ z in Ioi (0 : ℝ),
            (η * (Sum.elim (v_e z) (f_o z) ⬝ᵥ (P.energyMatrix z *ᵥ Sum.elim (v_e z) (f_o z))) +
             (1 / η) * (Sum.elim (f_o' z) (v_e' z) ⬝ᵥ
               ((P.energyMatrix z)⁻¹ *ᵥ Sum.elim (f_o' z) (v_e' z)))) := h1
      dsimp only [Y_H]
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Real polarization: Y_H(η) i j → Y₀_H i j
  have hYH_tendsto : ∀ k l : Fin m, Tendsto (fun η : ℝ => Y_H η k l) atTop (𝓝 (Y₀_H k l)) := by
    intro k l
    let ek : Fin m → ℝ := Pi.single k 1
    let el : Fin m → ℝ := Pi.single l 1
    have hpol : ∀ S : Matrix (Fin m) (Fin m) ℝ, S.IsSymm →
        S k l = (1 / 2 : ℝ) *
          (((ek + el) ⬝ᵥ (S *ᵥ (ek + el))) - (ek ⬝ᵥ (S *ᵥ ek)) - (el ⬝ᵥ (S *ᵥ el))) := by
      intro S hS
      rw [quad_add_symm hS ek el, single_dotProduct_mulVec_single,
        single_dotProduct_mulVec_single, single_dotProduct_mulVec_single]
      have hlk : S l k = S k l := congrFun (congrFun hS k) l
      rw [hlk]
      ring
    have heq_fn : (fun η : ℝ => Y_H η k l) =
        fun η : ℝ => (1 / 2 : ℝ) *
          (((ek + el) ⬝ᵥ (Y_H η *ᵥ (ek + el))) - (ek ⬝ᵥ (Y_H η *ᵥ ek)) -
            (el ⬝ᵥ (Y_H η *ᵥ el))) := by
      ext η; exact hpol (Y_H η) (symPart_isSymm _)
    rw [heq_fn, hpol Y₀_H (symPart_isSymm _)]
    exact tendsto_const_nhds.mul
      (((hquad_tendsto (ek + el)).sub (hquad_tendsto ek)).sub (hquad_tendsto el))
  -- Step 4: Two-sided Herglotz–Tauberian & Complex Polarization
  obtain ⟨⟨U, hU_open, hU_sub, hU_diff⟩, hY_pos, _, hamp_id, hpoisson⟩ :=
    theorem_matrix_part_a P hZdn hZup
  let ZinvC : Matrix (Fin m) (Fin m) ℂ := (Z_dn.map Complex.ofReal)⁻¹
  let ZsurfInvC : Matrix (Fin m) (Fin m) ℂ := (Z_surf.map Complex.ofReal)⁻¹
  let M : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun ω => P.ampMatrix Z_dn Z_up ω * hermPart ZinvC * (P.ampMatrix Z_dn Z_up ω)ᴴ
  have hY0_map : hermPart ZsurfInvC = Y₀_H.map Complex.ofReal := by
    dsimp only [ZsurfInvC, Y₀_H]
    rw [map_ofReal_inv, hermPart_map_ofReal]
  have hM_herm : ∀ ω : ℝ, (M ω).IsHermitian := by
    intro ω
    dsimp only [M]
    rw [hamp_id ω]
    exact hermPart_isHermitian _
  have hmob_freq_cont : ∀ p q : Fin m,
      Continuous (fun ω : ℝ => P.mobility Z_dn (-Complex.I * (ω : ℂ)) p q) := by
    intro p q
    exact (hU_diff p q).continuousOn.comp_continuous
      (continuous_const.mul Complex.continuous_ofReal)
      (fun ω => hU_sub (by simp))
  have hM_cont : ∀ p q : Fin m, Continuous (fun ω : ℝ => M ω p q) := by
    intro p q
    have heq : (fun ω : ℝ => M ω p q) =
        fun ω : ℝ => (1 / 2 : ℂ) * (P.mobility Z_dn (-Complex.I * (ω : ℂ)) p q +
          star (P.mobility Z_dn (-Complex.I * (ω : ℂ)) q p)) := by
      ext ω
      dsimp only [M]
      rw [hamp_id ω]
      simp only [hermPart, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        smul_eq_mul]
    rw [heq]
    exact continuous_const.mul ((hmob_freq_cont p q).add (continuous_star.comp (hmob_freq_cont q p)))
  let F_u : (Fin m → ℂ) → ℝ → ℝ := fun u ω => (star u ⬝ᵥ (M ω *ᵥ u)).re
  have hFu_cont : ∀ u : Fin m → ℂ, Continuous (F_u u) := by
    intro u
    have heq : F_u u = fun ω => (∑ p : Fin m, ∑ q : Fin m, star (u p) * M ω p q * u q).re := by
      ext ω; dsimp only [F_u]; congr 1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun p _ => ?_)
    exact continuous_finsetSum Finset.univ fun q _ =>
      (continuous_const.mul (hM_cont p q)).mul continuous_const
  have hFu_cesaro : ∀ u : Fin m → ℂ,
      Tendsto (fun Ω : ℝ => cesaroAvgTwoSided Ω (F_u u))
        atTop (𝓝 ((star u ⬝ᵥ (hermPart ZsurfInvC *ᵥ u)).re)) := by
    intro u
    refine herglotz_tauberian_cesaro_twoSided (hFu_cont u).measurable ?_ ?_ ?_
    · -- Nonnegativity of F_u u ω via limit from s = ε - i ω (ε → 0⁺)
      intro ω
      let s_ε : ℝ → ℂ := fun ε => (ε : ℂ) - Complex.I * (ω : ℂ)
      have hs0 : s_ε 0 ∈ U := hU_sub (by simp [s_ε])
      have hs_cont : Continuous s_ε := Complex.continuous_ofReal.sub continuous_const
      have hmob_at0 : ∀ p q : Fin m,
          ContinuousAt (fun ε : ℝ => P.mobility Z_dn (s_ε ε) p q) 0 := fun p q =>
        ((hU_diff p q).continuousOn.continuousAt (hU_open.mem_nhds hs0)).comp hs_cont.continuousAt
      have hquad_at0 : ContinuousAt
          (fun ε : ℝ => (star u ⬝ᵥ (hermPart (P.mobility Z_dn (s_ε ε)) *ᵥ u)).re) 0 := by
        have heq : (fun ε : ℝ => (star u ⬝ᵥ (hermPart (P.mobility Z_dn (s_ε ε)) *ᵥ u)).re) =
            fun ε : ℝ => (∑ p : Fin m, ∑ q : Fin m, star (u p) *
              ((1 / 2 : ℂ) * (P.mobility Z_dn (s_ε ε) p q +
                star (P.mobility Z_dn (s_ε ε) q p))) * u q).re := by
          ext ε; congr 1
          simp only [hermPart, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
            smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
        rw [heq]
        have hsum_at0 : ContinuousAt
            (fun ε : ℝ => ∑ p : Fin m, ∑ q : Fin m, star (u p) *
              ((1 / 2 : ℂ) * (P.mobility Z_dn (s_ε ε) p q +
                star (P.mobility Z_dn (s_ε ε) q p))) * u q) 0 :=
          tendsto_finsetSum Finset.univ fun p _ =>
            tendsto_finsetSum Finset.univ fun q _ =>
              ((continuousAt_const.mul (continuousAt_const.mul
                ((hmob_at0 p q).add (continuous_star.continuousAt.comp' (hmob_at0 q p))))).mul
                continuousAt_const)
        exact Complex.continuous_re.continuousAt.comp' hsum_at0
      have htend : Tendsto
          (fun ε : ℝ => (star u ⬝ᵥ (hermPart (P.mobility Z_dn (s_ε ε)) *ᵥ u)).re)
          (𝓝[>] (0 : ℝ)) (𝓝 (F_u u ω)) := by
        have hval0 : (star u ⬝ᵥ (hermPart (P.mobility Z_dn (s_ε 0)) *ᵥ u)).re = F_u u ω := by
          have hs0_eq : s_ε 0 = -Complex.I * (ω : ℂ) := by simp [s_ε]
          rw [hs0_eq, ← hamp_id ω]
        rw [← hval0]
        exact hquad_at0.continuousWithinAt
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hre : 0 < (s_ε ε).re := by simpa [s_ε] using hε
      have hpos := (hY_pos (s_ε ε) hre).posSemidef.dotProduct_mulVec_nonneg u
      exact (Complex.nonneg_iff.mp hpos).1
    · -- Integrability of (η / (η² + ω²)) * F_u u ω
      intro η hη
      have hint_c : Integrable
          (fun ω : ℝ => ∑ p : Fin m, ∑ q : Fin m,
            (star (u p) * u q) * (((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * M ω p q)) volume := by
        refine integrable_finsetSum Finset.univ fun p _ => ?_
        refine integrable_finsetSum Finset.univ fun q _ => ?_
        exact ((hpoisson η hη p q).1).const_mul (star (u p) * u q)
      have heq_re : (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F_u u ω) =
          fun ω : ℝ => (∑ p : Fin m, ∑ q : Fin m,
            (star (u p) * u q) * (((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * M ω p q)).re := by
        ext ω
        have h1 : (∑ p : Fin m, ∑ q : Fin m,
              (star (u p) * u q) * (((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * M ω p q)) =
            ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * (star u ⬝ᵥ (M ω *ᵥ u)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          ring
        rw [h1, Complex.re_ofReal_mul]
      rw [heq_re]
      simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint_c
    · -- Lorentzian average limit as η → ∞
      have hlor_eq : ∀ η : ℝ, 0 < η →
          lorentzAvgTwoSided η 0 (F_u u) =
            (star u ⬝ᵥ (((Y_H η).map Complex.ofReal) *ᵥ u)).re := by
        intro η hη
        unfold lorentzAvgTwoSided
        have hsub0 : ∀ ω : ℝ, (0 - ω) ^ 2 = ω ^ 2 := fun ω => by ring
        simp_rw [hsub0]
        let g : Fin m → Fin m → ℝ → ℂ := fun p q ω =>
          (star (u p) * u q) * (((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * M ω p q)
        have hg_int : ∀ p q : Fin m, Integrable (g p q) volume :=
          fun p q => ((hpoisson η hη p q).1).const_mul (star (u p) * u q)
        have hint_sum : Integrable (fun ω : ℝ => ∑ p : Fin m, ∑ q : Fin m, g p q ω) volume :=
          integrable_finsetSum Finset.univ fun p _ =>
            integrable_finsetSum Finset.univ fun q _ => hg_int p q
        have hre_fn : (fun ω : ℝ => (η / (η ^ 2 + ω ^ 2)) * F_u u ω) =
            fun ω : ℝ => (∑ p : Fin m, ∑ q : Fin m, g p q ω).re := by
          ext ω
          have h1 : (∑ p : Fin m, ∑ q : Fin m, g p q ω) =
              ((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * (star u ⬝ᵥ (M ω *ᵥ u)) := by
            simp only [g, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            ring
          rw [h1, Complex.re_ofReal_mul]
        have hre_int : ∫ ω : ℝ, (∑ p : Fin m, ∑ q : Fin m, g p q ω).re =
            (∫ ω : ℝ, ∑ p : Fin m, ∑ q : Fin m, g p q ω).re := by
          simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_sum
        rw [hre_fn, hre_int]
        change (1 / Real.pi) * (∫ ω : ℝ, ∑ p : Fin m, ∑ q : Fin m, g p q ω).re = _
        rw [← Complex.re_ofReal_mul]
        congr 1
        rw [integral_finsetSum Finset.univ
          (fun p _ => integrable_finsetSum Finset.univ fun q _ => hg_int p q),
          Finset.mul_sum]
        obtain ⟨_, _, _, _, _, hY_real, _, _, _⟩ := stroh_real_mobility_props P hZdn hη
        have hherm_Y : hermPart (P.mobility Z_dn (η : ℂ)) = (Y_H η).map Complex.ofReal := by
          rw [hY_real, hermPart_map_ofReal]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_finsetSum Finset.univ (fun q _ => hg_int p q), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [(rfl : g p q = fun ω => (star (u p) * u q) * (((η / (η ^ 2 + ω ^ 2) : ℝ) : ℂ) * M ω p q)),
          integral_const_mul, ← mul_assoc, mul_comm ((1 / Real.pi : ℝ) : ℂ) (star (u p) * u q),
          mul_assoc, (hpoisson η hη p q).2, hherm_Y, Matrix.map_apply]
        ring
      have htend_rhs : Tendsto
          (fun η : ℝ => (star u ⬝ᵥ (((Y_H η).map Complex.ofReal) *ᵥ u)).re)
          atTop (𝓝 ((star u ⬝ᵥ (hermPart ZsurfInvC *ᵥ u)).re)) := by
        rw [hY0_map]
        have heq1 : (fun η : ℝ => (star u ⬝ᵥ (((Y_H η).map Complex.ofReal) *ᵥ u)).re) =
            fun η : ℝ => (∑ p : Fin m, ∑ q : Fin m,
              star (u p) * ((Y_H η p q : ℝ) : ℂ) * u q).re := by
          ext η; congr 1
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum,
            mul_assoc]
        have heq2 : (star u ⬝ᵥ ((Y₀_H.map Complex.ofReal) *ᵥ u)).re =
            (∑ p : Fin m, ∑ q : Fin m, star (u p) * ((Y₀_H p q : ℝ) : ℂ) * u q).re := by
          congr 1
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum,
            mul_assoc]
        rw [heq1, heq2]
        have hsum_tend : Tendsto
            (fun η : ℝ => ∑ p : Fin m, ∑ q : Fin m,
              star (u p) * ((Y_H η p q : ℝ) : ℂ) * u q)
            atTop (𝓝 (∑ p : Fin m, ∑ q : Fin m,
              star (u p) * ((Y₀_H p q : ℝ) : ℂ) * u q)) :=
          tendsto_finsetSum Finset.univ fun p _ =>
            tendsto_finsetSum Finset.univ fun q _ =>
              ((tendsto_const_nhds.mul
                ((Complex.continuous_ofReal.tendsto (Y₀_H p q)).comp (hYH_tendsto p q))).mul
                tendsto_const_nhds)
        exact (Complex.continuous_re.tendsto _).comp hsum_tend
      refine htend_rhs.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
      exact (hlor_eq η hη).symm
  -- Complex polarization for entry (i, j)
  intro i j
  dsimp only
  let ei : Fin m → ℂ := Pi.single i 1
  let ej : Fin m → ℂ := Pi.single j 1
  let u₁ : Fin m → ℂ := ei + ej
  let u₂ : Fin m → ℂ := ei - ej
  let u₃ : Fin m → ℂ := ei + Complex.I • ej
  let u₄ : Fin m → ℂ := ei - Complex.I • ej
  have hM_pol : ∀ ω : ℝ, M ω i j = (1 / 4 : ℂ) *
      ((((F_u u₁ ω : ℝ) : ℂ) - ((F_u u₂ ω : ℝ) : ℂ)) -
       Complex.I * ((((F_u u₃ ω : ℝ) : ℂ) - ((F_u u₄ ω : ℝ) : ℂ)))) :=
    fun ω => hermitian_polarization_entry (hM_herm ω) i j
  have hZ_pol : hermPart ZsurfInvC i j = (1 / 4 : ℂ) *
      (((((star u₁ ⬝ᵥ (hermPart ZsurfInvC *ᵥ u₁)).re : ℝ) : ℂ) -
        (((star u₂ ⬝ᵥ (hermPart ZsurfInvC *ᵥ u₂)).re : ℝ) : ℂ)) -
       Complex.I *
         (((((star u₃ ⬝ᵥ (hermPart ZsurfInvC *ᵥ u₃)).re : ℝ) : ℂ) -
           (((star u₄ ⬝ᵥ (hermPart ZsurfInvC *ᵥ u₄)).re : ℝ) : ℂ)))) :=
    hermitian_polarization_entry (hermPart_isHermitian ZsurfInvC) i j
  have hint_pol : ∀ Ω : ℝ,
      ((1 / (2 * Ω) : ℝ) : ℂ) * (∫ ω in (-Ω)..Ω, M ω i j) =
      (1 / 4 : ℂ) *
        ((((cesaroAvgTwoSided Ω (F_u u₁) : ℝ) : ℂ) - ((cesaroAvgTwoSided Ω (F_u u₂) : ℝ) : ℂ)) -
         Complex.I *
           ((((cesaroAvgTwoSided Ω (F_u u₃) : ℝ) : ℂ) -
             ((cesaroAvgTwoSided Ω (F_u u₄) : ℝ) : ℂ)))) := by
    intro Ω
    have hi1 : IntervalIntegrable (fun ω => ((F_u u₁ ω : ℝ) : ℂ)) volume (-Ω) Ω :=
      (Complex.continuous_ofReal.comp (hFu_cont u₁)).intervalIntegrable (-Ω) Ω
    have hi2 : IntervalIntegrable (fun ω => ((F_u u₂ ω : ℝ) : ℂ)) volume (-Ω) Ω :=
      (Complex.continuous_ofReal.comp (hFu_cont u₂)).intervalIntegrable (-Ω) Ω
    have hi3 : IntervalIntegrable (fun ω => ((F_u u₃ ω : ℝ) : ℂ)) volume (-Ω) Ω :=
      (Complex.continuous_ofReal.comp (hFu_cont u₃)).intervalIntegrable (-Ω) Ω
    have hi4 : IntervalIntegrable (fun ω => ((F_u u₄ ω : ℝ) : ℂ)) volume (-Ω) Ω :=
      (Complex.continuous_ofReal.comp (hFu_cont u₄)).intervalIntegrable (-Ω) Ω
    simp_rw [hM_pol]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi1.sub hi2) ((hi3.sub hi4).const_mul Complex.I),
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi3 hi4,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    simp only [cesaroAvgTwoSided, Complex.ofReal_mul]
    ring
  change Tendsto (fun Ω : ℝ => ((1 / (2 * Ω) : ℝ) : ℂ) * ∫ ω in (-Ω)..Ω, M ω i j)
    atTop (𝓝 (hermPart ZsurfInvC i j))
  simp_rw [hint_pol]
  rw [hZ_pol]
  have hc1 := (Complex.continuous_ofReal.tendsto _).comp (hFu_cesaro u₁)
  have hc2 := (Complex.continuous_ofReal.tendsto _).comp (hFu_cesaro u₂)
  have hc3 := (Complex.continuous_ofReal.tendsto _).comp (hFu_cesaro u₃)
  have hc4 := (Complex.continuous_ofReal.tendsto _).comp (hFu_cesaro u₄)
  exact tendsto_const_nhds.mul ((hc1.sub hc2).sub (tendsto_const_nhds.mul (hc3.sub hc4)))

end WaveAmp
