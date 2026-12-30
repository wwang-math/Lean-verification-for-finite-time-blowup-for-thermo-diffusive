/-
Copyright (c) 2026. All rights reserved.

# Track W (Wave 2) — Module W3: Corollaries `pinmodesv4:gram` and Lemma `pinmodesv4:ordinary`

Full operator-level formalization on the constructed family `ColdFamily K K'` for:
1. **Corollary `pinmodesv4:gram`** (`pinmodesv4_gram_abstract`, `pinmodesv4_gram_family`):
   With `b = (b_s, b_amp)ᵀ`, `c = (c_s, c_amp)ᵀ`, `G = I - bcᵀ`, `δ = 1 - cᵀb`:
   - exact pairing `ψ_i(φ_j - c_j F_a) = G_{ij}` (over both `ℝ` and `ℂ`);
   - `|δ - 1| + |δ̇| + ‖G - I‖ + ‖Ġ‖ ≤ N(a) μ`;
   - unconditionally for large `β` (from `N(a) μ → 0`, never assuming `δ` stays away from zero),
     `|δ| ≥ 1/2`, exact left and right inverse `G⁻¹ = I + δ⁻¹ bcᵀ`, differentiability of `δ⁻¹` and
     `G⁻¹`, and `‖G⁻¹ - I‖ + ‖(G⁻¹)˙‖ + |(δ⁻¹)˙| ≤ N(a) μ`;
   - identical scalar conclusions for each diagonal entry `1 - b_i c_i` individually (`i : Fin 2`).
2. **Lemma `pinmodesv4:ordinary`** (`coupled_resolvent_reconstruct`, `ouRep_circleIntegral_comm`,
   `pinmodesv4_ordinary_family`):
   - exact Birman–Schwinger reconstruction `u = Φ_z g_u - ν Φ_z √r h`,
     `v = v₀ + 𝒦_z √r h` with `v₀ = Γ_z g_v + ν⁻¹(Γ_z - 𝒦_z) g_u`, `h = (I - S_z)⁻¹ √r v₀`;
   - uniform circle bound `sup_{I_K} |R(z) g| ≤ N_K(a) √P ‖g‖` on `|z| = ρ a` (`0 < ρ ≤ 1/32`),
     taking the Track B localized bracket column estimate (`burnlowv4:framelocal`) as an explicit
     polynomial hypothesis;
   - commutation of the continuous representative `ouRep` with the Cauchy reduced resolvent
     `R_Q(z) = (2πi)⁻¹ ∮_{|ζ| = ρ a} (ζ - z)⁻¹ R(ζ) dζ`, yielding `R_Q(z) g ∈ pairFormDomain` and
     `sup_{I_K} |R_Q(z) g| ≤ 2 N_K(a) √P ‖g‖` for all `|z| ≤ ρ a / 2`.
-/
import ThermoBlowup.R10Defs
import ThermoBlowup.GramInverse
import ThermoBlowup.PinColumns
import ThermoBlowup.LowTheoremP
import ThermoBlowup.FLLocalized
import ThermoBlowup.BurnLowLocalRFam
import ThermoBlowup.DirectHypM
import ThermoBlowup.CentralTraceBlocks

open Real Complex MeasureTheory Set Filter Topology Metric Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Wave2

/-! ### Section 1: Corollary `pinmodesv4:gram` -/

section PinModesGram

/-- `ℓ¹` norm on `Fin 2 → ℝ`, dominating the sup norm and Euclidean norm. -/
noncomputable def fin2VecNorm (v : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, |v i|

/-- `ℓ¹` entrywise norm on `2 × 2` real matrices, dominating operator, Frobenius, and sup norms. -/
noncomputable def fin2MatNorm (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, |M i j|

lemma fin2VecNorm_nonneg (v : Fin 2 → ℝ) : 0 ≤ fin2VecNorm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma fin2MatNorm_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ fin2MatNorm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_entry_le_fin2VecNorm (v : Fin 2 → ℝ) (i : Fin 2) : |v i| ≤ fin2VecNorm v :=
  Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

lemma abs_entry_le_fin2MatNorm (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ fin2MatNorm M := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l : Fin 2, |M k l|)
    (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (fun l _ => abs_nonneg (M i l)) (Finset.mem_univ j)

lemma fin2MatNorm_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : fin2MatNorm (-M) = fin2MatNorm M := by
  simp only [fin2MatNorm, Matrix.neg_apply, abs_neg]

lemma fin2MatNorm_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    fin2MatNorm (c • M) = |c| * fin2MatNorm M := by
  simp only [fin2MatNorm, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

lemma fin2MatNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    fin2MatNorm (A + B) ≤ fin2MatNorm A + fin2MatNorm B := by
  simp only [fin2MatNorm, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_add_le _ _

lemma fin2MatNorm_vecMulVec (b c : Fin 2 → ℝ) :
    fin2MatNorm (Matrix.vecMulVec b c) = fin2VecNorm b * fin2VecNorm c := by
  unfold fin2MatNorm fin2VecNorm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.vecMulVec_apply, abs_mul]

lemma abs_dotProduct_le_fin2VecNorm (c b : Fin 2 → ℝ) :
    |c ⬝ᵥ b| ≤ fin2VecNorm b * fin2VecNorm c := by
  rw [dotProduct]
  calc |∑ i : Fin 2, c i * b i| ≤ ∑ i : Fin 2, |c i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 2, |b i| * |c i| := Finset.sum_congr rfl fun i _ => by rw [abs_mul, mul_comm]
    _ ≤ ∑ i : Fin 2, |b i| * fin2VecNorm c := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (abs_entry_le_fin2VecNorm c i) (abs_nonneg _)
    _ = fin2VecNorm b * fin2VecNorm c := by rw [← Finset.sum_mul]; rfl

/-- Exact pairing identity for `2 × 2` pinned columns against central rows over `ℝ`. -/
theorem gram_pairing_fin2_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ψ : Fin 2 → V →ₗ[ℝ] ℝ) (φ : Fin 2 → V) (Fa : V) (b c : Fin 2 → ℝ)
    (hdual : ∀ i j, ψ i (φ j) = if i = j then 1 else 0) (hb : ∀ i, ψ i Fa = b i)
    (i j : Fin 2) :
    ψ i (φ j - c j • Fa) = (1 - Matrix.vecMulVec b c) i j := by
  rw [gram_pairing ψ φ Fa b c hdual hb i j]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Exact pairing identity for `2 × 2` pinned columns against central rows over `ℂ`. -/
theorem gram_pairing_fin2_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ψ : Fin 2 → E →L[ℂ] ℂ) (φ : Fin 2 → E) (Fa : E) (b c : Fin 2 → ℝ)
    (hdual : ∀ i j, ψ i (φ j) = if i = j then 1 else 0) (hb : ∀ i, ψ i Fa = (b i : ℂ))
    (i j : Fin 2) :
    ψ i (φ j - (c j : ℂ) • Fa) = (((1 - Matrix.vecMulVec b c) i j : ℝ) : ℂ) := by
  rw [map_sub, map_smul, hdual i j, hb i, smul_eq_mul]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Complex.ofReal_sub, Complex.ofReal_mul]
  split_ifs <;> simp [mul_comm]

/-- **Corollary `pinmodesv4:gram` (abstract differentiable matrix and scalar form)**:
given differentiable `b, c : ℝ → Fin 2 → ℝ` at `s` with
`‖b(s)‖ + ‖ḃ(s)‖ ≤ Nb μ P` and `‖c(s)‖ + ‖ċ(s)‖ ≤ Nc / P`, sets `G = I - bcᵀ`, `δ = 1 - cᵀb`,
and proves:
1. `HasDerivAt` for `δ` and every entry of `G`, with
   `|δ - 1| + |δ̇| + ‖G - I‖ + ‖Ġ‖ ≤ 2 Nb Nc μ`;
2. whenever `Nb Nc μ ≤ 1/4`, `|δ| ≥ 1/2`, `G⁻¹ = I + δ⁻¹ bcᵀ` is the exact two-sided inverse,
   `δ⁻¹` and every entry of `G⁻¹` are differentiable at `s`, and
   `‖G⁻¹ - I‖ + ‖(G⁻¹)˙‖ + |(δ⁻¹)˙| ≤ 7 Nb Nc μ`;
3. for each `i : Fin 2` individually, `δ_i = 1 - b_i c_i` satisfies the identical scalar
   differentiability, lower bound `|δ_i| ≥ 1/2`, and inverse derivative bounds. -/
theorem pinmodesv4_gram_abstract {b c : ℝ → Fin 2 → ℝ} {b' c' : Fin 2 → ℝ} {s P μ Nb Nc : ℝ}
    (hb : ∀ i : Fin 2, HasDerivAt (fun t => b t i) (b' i) s)
    (hc : ∀ i : Fin 2, HasDerivAt (fun t => c t i) (c' i) s)
    (hP : 0 < P) (hμ : 0 ≤ μ) (hNb : 0 ≤ Nb) (hNc : 0 ≤ Nc)
    (hb_bd : fin2VecNorm (b s) + fin2VecNorm b' ≤ Nb * μ * P)
    (hc_bd : fin2VecNorm (c s) + fin2VecNorm c' ≤ Nc / P) :
    let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => 1 - Matrix.vecMulVec (b t) (c t)
    let G' : Matrix (Fin 2) (Fin 2) ℝ := -(Matrix.vecMulVec b' (c s) + Matrix.vecMulVec (b s) c')
    let δ : ℝ → ℝ := fun t => 1 - c t ⬝ᵥ b t
    let δ' : ℝ := -(c' ⬝ᵥ b s + c s ⬝ᵥ b')
    let Ginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t => 1 + (δ t)⁻¹ • Matrix.vecMulVec (b t) (c t)
    let Ginv' : Matrix (Fin 2) (Fin 2) ℝ :=
      (-(δ' / δ s ^ 2)) • Matrix.vecMulVec (b s) (c s) +
        (δ s)⁻¹ • (Matrix.vecMulVec b' (c s) + Matrix.vecMulVec (b s) c')
    HasDerivAt δ δ' s ∧
    (∀ i j : Fin 2, HasDerivAt (fun t => G t i j) (G' i j) s) ∧
    |δ s - 1| + |δ'| + fin2MatNorm (G s - 1) + fin2MatNorm G' ≤ 2 * Nb * Nc * μ ∧
    (Nb * Nc * μ ≤ 1 / 4 →
      1 / 2 ≤ |δ s| ∧ δ s ≠ 0 ∧
      G s * Ginv s = 1 ∧ Ginv s * G s = 1 ∧
      HasDerivAt (fun t => (δ t)⁻¹) (-(δ' / δ s ^ 2)) s ∧
      (∀ i j : Fin 2, HasDerivAt (fun t => Ginv t i j) (Ginv' i j) s) ∧
      fin2MatNorm (Ginv s - 1) + fin2MatNorm Ginv' + |-(δ' / δ s ^ 2)| ≤ 9 * Nb * Nc * μ ∧
      ∀ i : Fin 2,
        let δi : ℝ → ℝ := fun t => 1 - b t i * c t i
        let δi' : ℝ := -(b' i * c s i + b s i * c' i)
        HasDerivAt δi δi' s ∧
        |δi s - 1| + |δi'| ≤ Nb * Nc * μ ∧
        1 / 2 ≤ |δi s| ∧ δi s ≠ 0 ∧
        HasDerivAt (fun t => (δi t)⁻¹) (-(δi' / δi s ^ 2)) s ∧
        |(δi s)⁻¹ - 1| + |-(δi' / δi s ^ 2)| ≤ 6 * Nb * Nc * μ) := by
  intro G G' δ δ' Ginv Ginv'
  -- Product of sums inequality: `(|b| + |b'|)(|c| + |c'|) ≤ Nb Nc μ`
  have hprod : (fin2VecNorm (b s) + fin2VecNorm b') * (fin2VecNorm (c s) + fin2VecNorm c') ≤
      Nb * Nc * μ := by
    have h1 := mul_le_mul hb_bd hc_bd
      (add_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)) (by positivity)
    calc (fin2VecNorm (b s) + fin2VecNorm b') * (fin2VecNorm (c s) + fin2VecNorm c')
        ≤ (Nb * μ * P) * (Nc / P) := h1
      _ = Nb * Nc * μ := by field_simp [hP.ne']
  have hbc_sum : fin2VecNorm (b s) * fin2VecNorm (c s) +
      fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' ≤ Nb * Nc * μ := by
    have h0 : 0 ≤ fin2VecNorm b' * fin2VecNorm c' :=
      mul_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)
    nlinarith
  have hbc0 : fin2VecNorm (b s) * fin2VecNorm (c s) ≤ Nb * Nc * μ := by
    have h1 : 0 ≤ fin2VecNorm b' * fin2VecNorm (c s) :=
      mul_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)
    have h2 : 0 ≤ fin2VecNorm (b s) * fin2VecNorm c' :=
      mul_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)
    linarith
  have hbc1 : fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' ≤
      Nb * Nc * μ := by
    have h0 : 0 ≤ fin2VecNorm (b s) * fin2VecNorm (c s) :=
      mul_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)
    linarith
  -- Derivative of `δ`
  have hδ_d : HasDerivAt δ δ' s := by
    have hdot : HasDerivAt (fun t => c t ⬝ᵥ b t) (c' ⬝ᵥ b s + c s ⬝ᵥ b') s := by
      have hsum : HasDerivAt (fun t => ∑ i : Fin 2, c t i * b t i)
          (∑ i : Fin 2, (c' i * b s i + c s i * b' i)) s :=
        HasDerivAt.fun_sum fun i _ => (hc i).mul (hb i)
      refine hsum.congr_deriv ?_
      simp only [dotProduct, ← Finset.sum_add_distrib]
    exact hdot.const_sub (1 : ℝ)
  -- Derivative of every entry of `G`
  have hG_d : ∀ i j : Fin 2, HasDerivAt (fun t => G t i j) (G' i j) s := by
    intro i j
    have h1 := (hasDerivAt_const s ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).sub ((hb i).mul (hc j))
    refine h1.congr_deriv ?_
    simp only [G', Matrix.neg_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
    ring
  -- Bounds for `δ - 1`, `δ'`, `G - 1`, `G'`
  have hδ1 : |δ s - 1| ≤ fin2VecNorm (b s) * fin2VecNorm (c s) := by
    have e : δ s - 1 = -(c s ⬝ᵥ b s) := by simp only [δ]; ring
    rw [e, abs_neg]
    exact abs_dotProduct_le_fin2VecNorm (c s) (b s)
  have hδ' : |δ'| ≤ fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' := by
    simp only [δ', abs_neg]
    calc |c' ⬝ᵥ b s + c s ⬝ᵥ b'| ≤ |c' ⬝ᵥ b s| + |c s ⬝ᵥ b'| := abs_add_le _ _
      _ ≤ fin2VecNorm (b s) * fin2VecNorm c' + fin2VecNorm b' * fin2VecNorm (c s) :=
          add_le_add (abs_dotProduct_le_fin2VecNorm c' (b s))
            (abs_dotProduct_le_fin2VecNorm (c s) b')
      _ = fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' := add_comm _ _
  have hG1 : fin2MatNorm (G s - 1) = fin2VecNorm (b s) * fin2VecNorm (c s) := by
    have e : G s - 1 = -Matrix.vecMulVec (b s) (c s) := by simp only [G]; abel
    rw [e, fin2MatNorm_neg, fin2MatNorm_vecMulVec]
  have hG' : fin2MatNorm G' ≤
      fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' := by
    rw [show G' = -(Matrix.vecMulVec b' (c s) + Matrix.vecMulVec (b s) c') from rfl,
      fin2MatNorm_neg]
    exact (fin2MatNorm_add_le _ _).trans (by rw [fin2MatNorm_vecMulVec, fin2MatNorm_vecMulVec])
  refine ⟨hδ_d, hG_d, by linarith, fun hsmall => ?_⟩
  -- Lower bound `|δ s| ≥ 1/2` and inverse bounds via `gram_delta_bounds`
  have hδ1_ε : |δ s - 1| ≤ Nb * Nc * μ := hδ1.trans hbc0
  have hδ'_ε : |δ'| ≤ Nb * Nc * μ := hδ'.trans hbc1
  obtain ⟨hδ_lo, hδinv1, hδinv'⟩ := gram_delta_bounds hδ1_ε hδ'_ε hsmall
  have hδ_ne : δ s ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hδ_lo; linarith
  have hδinv_le : |(δ s)⁻¹| ≤ 2 := by
    rw [abs_inv]
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hδ_lo
    linarith
  have hinv_r : G s * Ginv s = 1 := gram_inverse (b s) (c s) hδ_ne
  have hinv_l : Ginv s * G s = 1 := gram_inverse' (b s) (c s) hδ_ne
  have hδinv_d : HasDerivAt (fun t => (δ t)⁻¹) (-(δ' / δ s ^ 2)) s :=
    gram_inv_hasDerivAt hδ_d hδ_ne
  have hGinv_d : ∀ i j : Fin 2, HasDerivAt (fun t => Ginv t i j) (Ginv' i j) s := by
    intro i j
    have h1 := (hasDerivAt_const s ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).add
      (hδinv_d.mul ((hb i).mul (hc j)))
    refine h1.congr_deriv ?_
    simp only [Ginv', Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  have hGinv1 : fin2MatNorm (Ginv s - 1) ≤ 2 * (Nb * Nc * μ) := by
    have e : Ginv s - 1 = (δ s)⁻¹ • Matrix.vecMulVec (b s) (c s) := by simp only [Ginv]; abel
    rw [e, fin2MatNorm_smul, fin2MatNorm_vecMulVec]
    exact mul_le_mul hδinv_le hbc0
      (mul_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)) (by norm_num)
  have hGinv' : fin2MatNorm Ginv' ≤ 3 * (Nb * Nc * μ) := by
    have h1 := fin2MatNorm_add_le
      ((-(δ' / δ s ^ 2)) • Matrix.vecMulVec (b s) (c s))
      ((δ s)⁻¹ • (Matrix.vecMulVec b' (c s) + Matrix.vecMulVec (b s) c'))
    rw [fin2MatNorm_smul, fin2MatNorm_vecMulVec, fin2MatNorm_smul] at h1
    have hterm1 : |-(δ' / δ s ^ 2)| * (fin2VecNorm (b s) * fin2VecNorm (c s)) ≤
        Nb * Nc * μ := by
      rw [abs_neg]
      have hprod1 := mul_le_mul hδinv' (hbc0.trans hsmall)
        (mul_nonneg (fin2VecNorm_nonneg _) (fin2VecNorm_nonneg _)) (by positivity)
      linarith
    have hterm2 : |(δ s)⁻¹| * fin2MatNorm (Matrix.vecMulVec b' (c s) + Matrix.vecMulVec (b s) c') ≤
        2 * (Nb * Nc * μ) := by
      have hm : fin2MatNorm (Matrix.vecMulVec b' (c s) + Matrix.vecMulVec (b s) c') ≤
          Nb * Nc * μ :=
        (fin2MatNorm_add_le _ _).trans (by rw [fin2MatNorm_vecMulVec, fin2MatNorm_vecMulVec]; exact hbc1)
      exact mul_le_mul hδinv_le hm (fin2MatNorm_nonneg _) (by norm_num)
    exact h1.trans (by linarith)
  have hδinv'_neg : |-(δ' / δ s ^ 2)| ≤ 4 * (Nb * Nc * μ) := by rw [abs_neg]; exact hδinv'
  refine ⟨hδ_lo, hδ_ne, hinv_r, hinv_l, hδinv_d, hGinv_d, by linarith, fun i => ?_⟩
  -- Individual scalar conclusion for `δ_i = 1 - b_i c_i`
  intro δi δi'
  have hδi_d : HasDerivAt δi δi' s := ((hb i).mul (hc i)).const_sub (1 : ℝ)
  have hbi : |b s i| ≤ fin2VecNorm (b s) := abs_entry_le_fin2VecNorm (b s) i
  have hb'i : |b' i| ≤ fin2VecNorm b' := abs_entry_le_fin2VecNorm b' i
  have hci : |c s i| ≤ fin2VecNorm (c s) := abs_entry_le_fin2VecNorm (c s) i
  have hc'i : |c' i| ≤ fin2VecNorm c' := abs_entry_le_fin2VecNorm c' i
  have hδi1 : |δi s - 1| ≤ fin2VecNorm (b s) * fin2VecNorm (c s) := by
    have e : δi s - 1 = -(b s i * c s i) := by simp only [δi]; ring
    rw [e, abs_neg, abs_mul]
    exact mul_le_mul hbi hci (abs_nonneg _) (fin2VecNorm_nonneg _)
  have hδi' : |δi'| ≤ fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' := by
    simp only [δi', abs_neg]
    calc |b' i * c s i + b s i * c' i| ≤ |b' i * c s i| + |b s i * c' i| := abs_add_le _ _
      _ = |b' i| * |c s i| + |b s i| * |c' i| := by rw [abs_mul, abs_mul]
      _ ≤ fin2VecNorm b' * fin2VecNorm (c s) + fin2VecNorm (b s) * fin2VecNorm c' :=
          add_le_add (mul_le_mul hb'i hci (abs_nonneg _) (fin2VecNorm_nonneg _))
            (mul_le_mul hbi hc'i (abs_nonneg _) (fin2VecNorm_nonneg _))
  have hδi1_ε : |δi s - 1| ≤ Nb * Nc * μ := hδi1.trans hbc0
  have hδi'_ε : |δi'| ≤ Nb * Nc * μ := hδi'.trans hbc1
  obtain ⟨hδi_lo, hδi_inv1, hδi_inv'⟩ := gram_delta_bounds hδi1_ε hδi'_ε hsmall
  have hδi_ne : δi s ≠ 0 := by intro h0; rw [h0, abs_zero] at hδi_lo; linarith
  have hδi_inv_d := gram_inv_hasDerivAt hδi_d hδi_ne
  rw [← abs_neg (δi' / δi s ^ 2)] at hδi_inv'
  exact ⟨hδi_d, by linarith, hδi_lo, hδi_ne, hδi_inv_d, by linarith⟩

/-- Along `ColdFamily K K'`, for any fixed `ν ∈ [1/2, 1)`, `C ≥ 0`, and degree `D : ℕ`,
`C * (a(β) + 1) ^ D * famMu K K' ν β → 0` as `β → ∞`. -/
theorem famPoly_mul_mu_tendsto_zero {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν C : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hC : 0 ≤ C) (D : ℕ) :
    Tendsto (fun β => C * ((mZero K K' β ν).2.2.2.1 + 1) ^ D * famMu K K' ν β)
      atTop (𝓝 0) := by
  obtain ⟨Cq, _, βH, hH⟩ := directHypM_family hF (by norm_num : (10 : ℝ) ≤ 10)
  have hA_top : Tendsto (fun β => (mZero K K' β ν).2.2.2.1) atTop atTop :=
    famA_tendsto_atTop hF ⟨hν1, hν2.le⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `a₁ ≥ 1` so `C * 10^5 * (a + 1)^(D + 6) ≤ (ε / 2) * exp(a / 3)` for all `a ≥ a₁`
  have hrate : (0 : ℝ) < 1 / 3 := by norm_num
  have hlim : Tendsto (fun x : ℝ =>
      (C * 10 ^ 5 * (x + 1) ^ (D + 6)) / Real.exp (x / 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ (D + 6) / Real.exp y) atTop (𝓝 0) := by
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (D + 6)
      refine this.congr fun y => ?_
      rw [div_eq_mul_inv, Real.exp_neg]
    have hlin : Tendsto (fun x : ℝ => (x + 1) / 3) atTop atTop :=
      (Filter.tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    have h2 := (h1.comp hlin).const_mul (C * 10 ^ 5 * 3 ^ (D + 6) * Real.exp (1 / 3))
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply, div_pow]
    have hexp : Real.exp ((x + 1) / 3) = Real.exp (x / 3) * Real.exp (1 / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hne1 : Real.exp (x / 3) ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : Real.exp (1 / 3) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne1, hne2]
  obtain ⟨a₁, ha₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 0 hε))
  obtain ⟨βA, hβA⟩ := Filter.eventually_atTop.1 (hA_top.eventually_ge_atTop (max a₁ 1))
  refine ⟨max βH βA, fun β hβ => ?_⟩
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβA' : βA ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨P, H, -, -⟩ := hH β hβH ν hν1 hν2
  set a := (mZero K K' β ν).2.2.2.1 with ha_def
  have ha_ge : max a₁ 1 ≤ a := hβA β hβA'
  have ha_a1 : a₁ ≤ a := le_trans (le_max_left _ _) ha_ge
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha_ge
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) H.hPa.1
  have hP1 : 1 ≤ P := le_trans (Real.one_le_exp (by linarith)) H.hPa.1
  have hμ0 : 0 ≤ famMu K K' ν β := by
    have : 0 < P ^ (-(1 / ν)) := Real.rpow_pos_of_pos hP0 _
    linarith [H.hμ.1]
  have hμ_le : famMu K K' ν β ≤ 10 ^ 5 * a ^ 6 / Real.exp (a / 3) := by
    have hν0 : 0 < ν := by linarith
    have hexp_le : -(1 / ν) ≤ (-1 : ℝ) := by
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
      linarith
    have hrp : P ^ (-(1 / ν)) ≤ P⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hP1 hexp_le).trans (le_of_eq (Real.rpow_neg_one P))
    have hinv : P⁻¹ ≤ (Real.exp (a / 3))⁻¹ := inv_anti₀ (Real.exp_pos _) H.hPa.1
    calc famMu K K' ν β ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := H.hμ.2
      _ ≤ 10 ^ 5 * a ^ 6 * (Real.exp (a / 3))⁻¹ :=
          mul_le_mul_of_nonneg_left (hrp.trans hinv) (by positivity)
      _ = 10 ^ 5 * a ^ 6 / Real.exp (a / 3) := by rw [← div_eq_mul_inv]
  have hval_nonneg : 0 ≤ C * (a + 1) ^ D * famMu K K' ν β := by positivity
  have hval_le : C * (a + 1) ^ D * famMu K K' ν β ≤
      C * 10 ^ 5 * (a + 1) ^ (D + 6) / Real.exp (a / 3) := by
    have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    calc C * (a + 1) ^ D * famMu K K' ν β
        ≤ C * (a + 1) ^ D * (10 ^ 5 * a ^ 6 / Real.exp (a / 3)) :=
            mul_le_mul_of_nonneg_left hμ_le (by positivity)
      _ ≤ C * (a + 1) ^ D * (10 ^ 5 * (a + 1) ^ 6 / Real.exp (a / 3)) := by gcongr
      _ = C * 10 ^ 5 * (a + 1) ^ (D + 6) / Real.exp (a / 3) := by rw [pow_add]; ring
  have hball := ha₁ a ha_a1
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (by positivity : 0 ≤ C * 10 ^ 5 * (a + 1) ^ (D + 6) / Real.exp (a / 3))] at hball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nonneg]
  exact lt_of_le_of_lt hval_le hball

/-- **Corollary `pinmodesv4:gram` (Full headline theorem on the constructed family)**:
for fixed `ν ∈ [1/2, 1)` and any polynomial inputs `(Cb, Db)` (from Lemma `pinmodesv4:b`) and
`(Cc, Dc)` (from Theorem `pinmodesv4:theorem`), there exist `Cg > 0`, `Dg = Db + Dc`, and `β₀`
such that `Cg * (a(β) + 1)^Dg * μ(β) → 0` as `β → ∞`, and for all `β ≥ β₀`, every differentiable
pair `b, c : ℝ → Fin 2 → ℝ` obeying `‖b(β)‖ + ‖ḃ(β)‖ ≤ Cb (a + 1)^Db μ P` and
`‖c(β)‖ + ‖ċ(β)‖ ≤ Cc (a + 1)^Dc / P` has:
- `|δ - 1| + |δ̇| + ‖G - I‖ + ‖Ġ‖ ≤ Cg (a + 1)^Dg μ`,
- unconditionally `|δ| ≥ 1/2` (proved from `N(a) μ → 0`, never assumed!),
- `G⁻¹ = I + δ⁻¹ bcᵀ` (exact left and right inverse),
- differentiability of `δ, G, δ⁻¹, G⁻¹`, and
- `‖G⁻¹ - I‖ + ‖(G⁻¹)˙‖ + |(δ⁻¹)˙| ≤ Cg (a + 1)^Dg μ`,
together with the identical scalar conclusions for either `1 - b_i c_i` individually (`i : Fin 2`). -/
theorem pinmodesv4_gram_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν Cb Cc : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) (Db Dc : ℕ) :
    let Cg : ℝ := 9 * (Cb + 1) * (Cc + 1)
    let Dg : ℕ := Db + Dc
    0 < Cg ∧
    Tendsto (fun β => Cg * ((mZero K K' β ν).2.2.2.1 + 1) ^ Dg * famMu K K' ν β) atTop (𝓝 0) ∧
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {P : ℝ} {b c : ℝ → Fin 2 → ℝ} {b' c' : Fin 2 → ℝ},
        0 < P →
        (∀ i : Fin 2, HasDerivAt (fun t => b t i) (b' i) β) →
        (∀ i : Fin 2, HasDerivAt (fun t => c t i) (c' i) β) →
        let a := (mZero K K' β ν).2.2.2.1
        let μ := famMu K K' ν β
        fin2VecNorm (b β) + fin2VecNorm b' ≤ Cb * (a + 1) ^ Db * μ * P →
        fin2VecNorm (c β) + fin2VecNorm c' ≤ Cc * (a + 1) ^ Dc / P →
        let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => 1 - Matrix.vecMulVec (b t) (c t)
        let G' : Matrix (Fin 2) (Fin 2) ℝ :=
          -(Matrix.vecMulVec b' (c β) + Matrix.vecMulVec (b β) c')
        let δ : ℝ → ℝ := fun t => 1 - c t ⬝ᵥ b t
        let δ' : ℝ := -(c' ⬝ᵥ b β + c β ⬝ᵥ b')
        let Ginv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
          fun t => 1 + (δ t)⁻¹ • Matrix.vecMulVec (b t) (c t)
        let Ginv' : Matrix (Fin 2) (Fin 2) ℝ :=
          (-(δ' / δ β ^ 2)) • Matrix.vecMulVec (b β) (c β) +
            (δ β)⁻¹ • (Matrix.vecMulVec b' (c β) + Matrix.vecMulVec (b β) c')
        let N := Cg * (a + 1) ^ Dg
        HasDerivAt δ δ' β ∧
        (∀ i j : Fin 2, HasDerivAt (fun t => G t i j) (G' i j) β) ∧
        |δ β - 1| + |δ'| + fin2MatNorm (G β - 1) + fin2MatNorm G' ≤ N * μ ∧
        1 / 2 ≤ |δ β| ∧ δ β ≠ 0 ∧
        G β * Ginv β = 1 ∧ Ginv β * G β = 1 ∧
        HasDerivAt (fun t => (δ t)⁻¹) (-(δ' / δ β ^ 2)) β ∧
        (∀ i j : Fin 2, HasDerivAt (fun t => Ginv t i j) (Ginv' i j) β) ∧
        fin2MatNorm (Ginv β - 1) + fin2MatNorm Ginv' + |-(δ' / δ β ^ 2)| ≤ N * μ ∧
        ∀ i : Fin 2,
          let δi : ℝ → ℝ := fun t => 1 - b t i * c t i
          let δi' : ℝ := -(b' i * c β i + b β i * c' i)
          HasDerivAt δi δi' β ∧
          |δi β - 1| + |δi'| ≤ N * μ ∧
          1 / 2 ≤ |δi β| ∧ δi β ≠ 0 ∧
          HasDerivAt (fun t => (δi t)⁻¹) (-(δi' / δi β ^ 2)) β ∧
          |(δi β)⁻¹ - 1| + |-(δi' / δi β ^ 2)| ≤ N * μ := by
  intro Cg Dg
  have hCg0 : 0 < Cg := by dsimp only [Cg]; positivity
  have htend : Tendsto (fun β => Cg * ((mZero K K' β ν).2.2.2.1 + 1) ^ Dg * famMu K K' ν β)
      atTop (𝓝 0) :=
    famPoly_mul_mu_tendsto_zero hF hν1 hν2 hCg0.le Dg
  obtain ⟨βA, hβA⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (1 : ℝ))
  obtain ⟨_, _, βH, hH⟩ := directHypM_family hF (by norm_num : (10 : ℝ) ≤ 10)
  obtain ⟨βS, hβS⟩ := Filter.eventually_atTop.1
    (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨hCg0, htend, max (max βA βH) βS, fun β hβ P b c b' c' hP hb hc hb_bd hc_bd => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβA', hβH'⟩, hβS'⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1 with ha_def
  set μ := famMu K K' ν β with hμ_def
  have ha1 : 1 ≤ a := hβA β hβA'
  obtain ⟨P₀, H₀, -, -⟩ := hH β hβH' ν hν1 hν2
  have hP₀ : 0 < P₀ := lt_of_lt_of_le (exp_pos _) H₀.hPa.1
  have hμ0 : 0 ≤ μ := by
    have : 0 < P₀ ^ (-(1 / ν)) := Real.rpow_pos_of_pos hP₀ _
    linarith [H₀.hμ.1]
  set Nb := Cb * (a + 1) ^ Db
  set Nc := Cc * (a + 1) ^ Dc
  have hNb0 : 0 ≤ Nb := by positivity
  have hNc0 : 0 ≤ Nc := by positivity
  have h7le : 9 * Nb * Nc * μ ≤ Cg * (a + 1) ^ Dg * μ := by
    have hprod : Nb * Nc ≤ (Cb + 1) * (Cc + 1) * (a + 1) ^ Dg := by
      have : Nb * Nc = Cb * Cc * (a + 1) ^ Dg := by
        simp only [Nb, Nc, Dg, pow_add]; ring
      rw [this]
      have hCC : Cb * Cc ≤ (Cb + 1) * (Cc + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right hCC (by positivity)
    have h7 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 9)
    have h7' : 9 * (Nb * Nc) ≤ Cg * (a + 1) ^ Dg := by
      calc 9 * (Nb * Nc) ≤ 9 * ((Cb + 1) * (Cc + 1) * (a + 1) ^ Dg) := h7
        _ = Cg * (a + 1) ^ Dg := by simp only [Cg]; ring
    calc 9 * Nb * Nc * μ = 9 * (Nb * Nc) * μ := by ring
      _ ≤ Cg * (a + 1) ^ Dg * μ := mul_le_mul_of_nonneg_right h7' hμ0
  have hsmall_full : Cg * (a + 1) ^ Dg * μ < 1 / 4 := by
    have hbS := hβS β hβS'
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : 0 ≤ Cg * (a + 1) ^ Dg * μ)] at hbS
    exact hbS
  have hsmall : Nb * Nc * μ ≤ 1 / 4 := by
    have h0 : 0 ≤ Nb * Nc * μ := by positivity
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := pinmodesv4_gram_abstract hb hc hP hμ0 hNb0 hNc0 hb_bd hc_bd
  obtain ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩ := h4 hsmall
  have h0 : 0 ≤ Nb * Nc * μ := by positivity
  refine ⟨h1, h2, h3.trans (by linarith), h5, h6, h7, h8, h9, h10, h11.trans h7le, fun i => ?_⟩
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h12 i
  exact ⟨s1, s2.trans (by linarith), s3, s4, s5, s6.trans (by linarith)⟩

end PinModesGram

/-! ### Section 2: Lemma `pinmodesv4:ordinary` -/

section OrdinaryHelpers

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Two bounded multipliers with the same underlying function induce the same multiplication
operator on `Lp ℂ 2 μ`. -/
lemma mult_op_eq_of_fun_eq {M₁ M₂ : Mult} {μ : Measure ℝ} (h : ∀ x, M₁.f x = M₂.f x) :
    (M₁.op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = M₂.op := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [M₁.op_ae (μ := μ) u, M₂.op_ae (μ := μ) u] with x hx1 hx2
  rw [hx1, hx2, h x]

/-- Two `CoupledProfile`s with the same `E, F, μ` induce the same `commonLin` operator. -/
lemma commonLin_eq_of_profile_eq (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ) :
    commonLin ha hν1 hν2 P₁.Vm = commonLin ha hν1 hν2 P₂.Vm := by
  refine LinearMap.ext fun u => ?_
  show commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound u =
    commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound u
  unfold commonOp
  congr 1
  have hfun : ∀ x, P₁.Vm.f x = P₂.Vm.f x := fun x => by
    show P₁.μ - P₁.E x = P₂.μ - P₂.E x
    rw [hE, hμ]
  exact congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T (u : 𝓗)) (mult_op_eq_of_fun_eq hfun)

/-- Two resolvent families for the same linear operator agree at every shared non-eigenvalue. -/
lemma isResolventOn_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T U R₁) (H₂ : IsResolventOn T U R₂) {z : ℂ} (hz : z ∈ U) :
    R₁ z = R₂ z := by
  refine ContinuousLinearMap.ext fun g => ?_
  have hr := H₂.right z hz g
  have hl := H₁.left z hz ⟨R₂ z g, H₂.mem z hz g⟩
  rw [hr] at hl
  exact hl

/-- **Exact Birman–Schwinger reconstruction** in Lemma `pinmodesv4:ordinary`:
from `coupled_resolvent_rep`, with `𝒦_z = Γ_z(I - E Φ_z)`,
`v₀ = Γ_z g_v + ν⁻¹(Γ_z - 𝒦_z) g_u`, and `h = (I - S_z)⁻¹ √r v₀`, we have
`(R z g).1 = Φ_z g_u - ν Φ_z √r h` and `(R z g).2 = v₀ + 𝒦_z √r h`. -/
theorem coupled_resolvent_reconstruct (P : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hν : 0 < ν) {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hu : IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) (g : 𝓗 × 𝓗) :
    let 𝒦 : 𝓗 →L[ℂ] 𝓗 := (Γ z).comp (1 - (P.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))
    let v₀ : 𝓗 := Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - 𝒦 g.1)
    let h : 𝓗 := Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ((P.Sr hν).op v₀)
    (R z g).1 = Φ z g.1 - (ν : ℂ) • Φ z ((P.Sr hν).op h) ∧
    (R z g).2 = v₀ + 𝒦 ((P.Sr hν).op h) := by
  intro 𝒦 v₀ h
  have hrep := coupled_resolvent_rep P ha hν1 hν2 hν HΓ HΦ HR hzΓ hzΦ hzR hu
  have hw₀ : wZero (P.Cm hν) Γ Φ z g = v₀ := by
    simp only [wZero, v₀, 𝒦, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', sub_apply,
      one_apply_eq_self, map_sub, sub_sub_cancel]
    rw [P.hγ hν, map_smul]
  have hC : blockC (P.Sr hν) (P.Cm hν) Γ Φ z g = (P.Sr hν).op v₀ := by
    simp only [blockC, ContinuousLinearMap.comp_apply, hw₀]
  have hA₁ : aOneF (P.Sr hν) P.ME Γ Φ z h = 𝒦 ((P.Sr hν).op h) := rfl
  -- `(1 - S_z) h = √r v₀`, hence `√r(v₀ + 𝒦 √r h) = √r v₀ + S_z h = h`
  have hSh : (P.Sr hν).op (v₀ + 𝒦 ((P.Sr hν).op h)) = h := by
    have hmul := Ring.mul_inverse_cancel (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) hu
    have h1 := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 => A ((P.Sr hν).op v₀)) hmul
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h1
    change h - schurOp (P.Sr hν) P.ME (Γ z) (Φ z) h = (P.Sr hν).op v₀ at h1
    rw [map_add]
    have hS : (P.Sr hν).op (𝒦 ((P.Sr hν).op h)) = schurOp (P.Sr hν) P.ME (Γ z) (Φ z) h := rfl
    rw [hS]
    linear_combination (norm := module) -h1
  have hRg := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) hrep
  simp only [add_apply, ContinuousLinearMap.comp_apply, hC] at hRg
  have hB_eval : blockB (P.Sr hν) P.ME P.Bm Γ Φ z h =
      (Φ z (P.Bm.op (𝒦 ((P.Sr hν).op h))), 𝒦 ((P.Sr hν).op h)) := by
    simp only [blockB, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, hA₁, Prod.mk_add_mk,
      add_zero, zero_add]
  have hA_eval : blockA P.Bm (P.Cm hν) Γ Φ z g = (Φ z (g.1 + P.Bm.op v₀), v₀) := by
    simp only [blockA, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_fst', hw₀, Prod.mk_add_mk, add_zero, zero_add]
  rw [hA_eval, hB_eval, Prod.mk_add_mk] at hRg
  constructor
  · rw [congrArg Prod.fst hRg]
    have hsum : Φ z (g.1 + P.Bm.op v₀) + Φ z (P.Bm.op (𝒦 ((P.Sr hν).op h))) =
        Φ z g.1 + Φ z (P.Bm.op (v₀ + 𝒦 ((P.Sr hν).op h))) := by
      rw [map_add, add_assoc, ← map_add (Φ z), ← map_add P.Bm.op]
    rw [hsum, P.hβ hν, hSh, map_smul, neg_smul, ← sub_eq_add_neg]
  · exact congrArg Prod.snd hRg

/-- Dirichlet form bound for the free thermal resolvent:
`formNormSq ha (freeResolvent ha hz8 hz0 w) ≤ (2 / a) * ‖w‖ ^ 2`. -/
lemma formNormSq_freeResolvent_le (ha : 0 < a) {z : ℂ} (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (w : 𝓗) :
    formNormSq ha (freeResolvent ha hz8 hz0 w) ≤ (2 / a) * ‖w‖ ^ 2 := by
  have hmem : freeResolvent ha hz8 hz0 w ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha hz8 hz0 w⟩
  have hpt : ∀ n : ℕ, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (freeResolvent ha hz8 hz0 w) :
      ℕ → ℂ) n‖ ^ 2 ≤ (2 / a) * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 := by
    intro n
    rw [repr_freeResolvent, norm_mul, mul_pow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hre : a * (n : ℝ) ≤ (z + 2 * (a : ℂ) * (n : ℂ)).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero, mul_zero]; nlinarith
      have hnorm : a * (n : ℝ) ≤ ‖z + 2 * (a : ℂ) * (n : ℂ)‖ :=
        hre.trans (Complex.re_le_norm _)
      have han : 0 < a * (n : ℝ) := by positivity
      have hrc : ‖resCoeff a z n‖ ≤ (a * (n : ℝ))⁻¹ := by
        unfold resCoeff
        rw [norm_inv]
        exact inv_anti₀ han hnorm
      have hrc2 : ‖resCoeff a z n‖ ^ 2 ≤ (a * (n : ℝ))⁻¹ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hrc 2
      have hcoef : 2 * a * (n : ℝ) * (a * (n : ℝ))⁻¹ ^ 2 ≤ 2 / a := by
        have h1 : 2 * a * (n : ℝ) * (a * (n : ℝ))⁻¹ ^ 2 = 2 / (a * (n : ℝ)) := by
          field_simp [ha.ne', (show (n : ℝ) ≠ 0 by positivity)]
        rw [h1]
        exact div_le_div_of_nonneg_left (by norm_num) ha (by nlinarith)
      calc 2 * a * (n : ℝ) * (‖resCoeff a z n‖ ^ 2 * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2)
          = (2 * a * (n : ℝ) * ‖resCoeff a z n‖ ^ 2) *
              ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 := by ring
        _ ≤ (2 / a) * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hrc2 (by positivity)).trans hcoef) (sq_nonneg _)
  have hsum_w : Summable fun n : ℕ => (2 / a) * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 :=
    (summable_repr_sq ha w).mul_left (2 / a)
  unfold formNormSq
  calc ∑' n : ℕ, 2 * a * (n : ℝ) * ‖((hermiteBasis ha).repr (freeResolvent ha hz8 hz0 w) :
        ℕ → ℂ) n‖ ^ 2
      ≤ ∑' n : ℕ, (2 / a) * ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 :=
        Summable.tsum_le_tsum hpt hmem hsum_w
    _ = (2 / a) * ∑' n : ℕ, ‖((hermiteBasis ha).repr w : ℕ → ℂ) n‖ ^ 2 := tsum_mul_left
    _ = (2 / a) * ‖w‖ ^ 2 := by rw [← norm_sq_eq_tsum_repr ha w]

/-- Elementary Cauchy–Schwarz on `[0, 2π]` for continuous nonnegative real functions:
`(∫_0^{2π} f) ^ 2 ≤ 2π * ∫_0^{2π} f ^ 2`. -/
private lemma sq_integral_le_two_pi_mul_integral_sq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi))) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2 := by
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set c := (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi) with hc_def
  have hI1 : IntervalIntegrable (fun θ => f θ ^ 2) volume 0 (2 * Real.pi) :=
    (hf.pow 2).intervalIntegrable_of_Icc h2π.le
  have hI2 : IntervalIntegrable (fun θ => 2 * c * f θ) volume 0 (2 * Real.pi) :=
    (continuousOn_const.mul hf).intervalIntegrable_of_Icc h2π.le
  have hI3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ - c) ^ 2 :=
    intervalIntegral.integral_nonneg h2π.le fun _ _ => sq_nonneg _
  have hexp : (fun θ => (f θ - c) ^ 2) = fun θ => f θ ^ 2 - 2 * c * f θ + c ^ 2 :=
    funext fun _ => by ring
  rw [hexp, intervalIntegral.integral_add (hI1.sub hI2) hI3,
    intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
  have hmul : 2 * c * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) - (2 * Real.pi) * c ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ^ 2 / (2 * Real.pi) := by
    rw [hc_def]; field_simp [h2π.ne']; ring
  have hdiv : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ^ 2 / (2 * Real.pi) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ^ 2 := by linarith
  rw [div_le_iff₀ h2π] at hdiv
  linarith

/-- Uniform bound for the Hermite partial sums of `u ∈ formDomain ha` at `x ≥ 0`. -/
private lemma norm_partial_sum_le (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u : ℕ → ℂ) k * (hermFun a k x : ℂ)‖ ≤
      2 * √2 * (‖u‖ + √(formNormSq ha u)) * Real.exp (a * (x + 1) ^ 2 / 4) := by
  rw [partial_sum_split ha u N x]
  have hn : ∑' k, ‖((hermiteBasis ha).repr u : ℕ → ℂ) k‖ ^ 2 = ‖u‖ ^ 2 :=
    (norm_sq_eq_tsum_repr ha u).symm
  have hRe_sum : ∑ k ∈ Finset.range N, cRe ha u k ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← hn]
    exact ((summable_cRe ha u).sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)).trans
      ((summable_cRe ha u).tsum_le_tsum (fun k => re_sq_le_norm_sq _) (summable_repr_sq ha u))
  have hIm_sum : ∑ k ∈ Finset.range N, cIm ha u k ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← hn]
    exact ((summable_cIm ha u).sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)).trans
      ((summable_cIm ha u).tsum_le_tsum (fun k => im_sq_le_norm_sq _) (summable_repr_sq ha u))
  have hRe_f : ∑ k ∈ Finset.range N, 2 * a * (k : ℝ) * cRe ha u k ^ 2 ≤ formNormSq ha u :=
    ((summable_cRe_form ha hu).sum_le_tsum (Finset.range N)
      (fun _ _ => by have := ha.le; positivity)).trans
      ((summable_cRe_form ha hu).tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_left (re_sq_le_norm_sq _) (by have := ha.le; positivity)) hu)
  have hIm_f : ∑ k ∈ Finset.range N, 2 * a * (k : ℝ) * cIm ha u k ^ 2 ≤ formNormSq ha u :=
    ((summable_cIm_form ha hu).sum_le_tsum (Finset.range N)
      (fun _ _ => by have := ha.le; positivity)).trans
      ((summable_cIm_form ha hu).tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_left (im_sq_le_norm_sq _) (by have := ha.le; positivity)) hu)
  have b1 := abs_hSum_le ha (cRe ha u) (Finset.range N) hx
  have b2 := abs_hSum_le ha (cIm ha u) (Finset.range N) hx
  have hs1 : √(∑ k ∈ Finset.range N, cRe ha u k ^ 2) ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt hRe_sum).trans (le_of_eq (Real.sqrt_sq (norm_nonneg u)))
  have hs2 : √(∑ k ∈ Finset.range N, cIm ha u k ^ 2) ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt hIm_sum).trans (le_of_eq (Real.sqrt_sq (norm_nonneg u)))
  have hf1 : √(∑ k ∈ Finset.range N, 2 * a * (k : ℝ) * cRe ha u k ^ 2) ≤ √(formNormSq ha u) :=
    Real.sqrt_le_sqrt hRe_f
  have hf2 : √(∑ k ∈ Finset.range N, 2 * a * (k : ℝ) * cIm ha u k ^ 2) ≤ √(formNormSq ha u) :=
    Real.sqrt_le_sqrt hIm_f
  have hhe : 0 ≤ Real.exp (a * (x + 1) ^ 2 / 4) := (Real.exp_pos _).le
  have hs20 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have c1 : |hSum a (cRe ha u) (Finset.range N) x| ≤
      √2 * (‖u‖ + √(formNormSq ha u)) * Real.exp (a * (x + 1) ^ 2 / 4) := b1.trans (by gcongr)
  have c2 : |hSum a (cIm ha u) (Finset.range N) x| ≤
      √2 * (‖u‖ + √(formNormSq ha u)) * Real.exp (a * (x + 1) ^ 2 / 4) := b2.trans (by gcongr)
  calc ‖(hSum a (cRe ha u) (Finset.range N) x : ℂ) +
        (hSum a (cIm ha u) (Finset.range N) x : ℂ) * Complex.I‖
      ≤ ‖(hSum a (cRe ha u) (Finset.range N) x : ℂ)‖ +
          ‖(hSum a (cIm ha u) (Finset.range N) x : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |hSum a (cRe ha u) (Finset.range N) x| + |hSum a (cIm ha u) (Finset.range N) x| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * √2 * (‖u‖ + √(formNormSq ha u)) * Real.exp (a * (x + 1) ^ 2 / 4) := by linarith

private lemma intervalIntegral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
      have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
        (IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)).congr_ae
          (ae_of_all _ fun x => Finset.sum_apply x s f)
      rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_finset_sum' {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Commutation of `ouRep` with a Cauchy circle integral**:
if `F : ℂ → 𝓗` is continuous on `sphere 0 r` (`r > 0`) with uniformly bounded Dirichlet form norm
`formNormSq ha (F ζ) ≤ M_D ^ 2`, then for every `‖z‖ ≤ r / 2`, the Cauchy integral
`u_Q = (2πi)⁻¹ • ∮_{|ζ| = r} (ζ - z)⁻¹ • F ζ dζ` belongs to `formDomain ha`, and for every `x ≥ 0`:
`ouRep ha u_Q x = (2πi)⁻¹ * ∮_{|ζ| = r} (ζ - z)⁻¹ * ouRep ha (F ζ) x dζ`.
Consequently, any uniform circle bound `‖ouRep ha (F ζ) x‖ ≤ M` transfers to
`‖ouRep ha u_Q x‖ ≤ 2 M` via `cauchy_inner_bound`. -/
theorem ouRep_circleIntegral_comm (ha : 0 < a) {F : ℂ → 𝓗} {r M_D : ℝ} (hr : 0 < r)
    (hMD : 0 ≤ M_D) (hFc : ContinuousOn F (sphere (0 : ℂ) r))
    (hFdom : ∀ ζ ∈ sphere (0 : ℂ) r, F ζ ∈ formDomain ha ∧ formNormSq ha (F ζ) ≤ M_D ^ 2)
    {z : ℂ} (hz : ‖z‖ ≤ r / 2) :
    let u_Q : 𝓗 := (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - z)⁻¹ • F ζ
    u_Q ∈ formDomain ha ∧
    (∀ x ≥ 0, ouRep ha u_Q x =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, r), (ζ - z)⁻¹ * ouRep ha (F ζ) x) ∧
    (∀ {x M : ℝ}, 0 ≤ x → (∀ ζ ∈ sphere (0 : ℂ) r, ‖ouRep ha (F ζ) x‖ ≤ M) →
      ‖ouRep ha u_Q x‖ ≤ 2 * M) := by
  intro u_Q
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hζ_sub_ne : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - z ≠ 0 := by
    intro ζ hζ
    have h1 : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have h2 : r / 2 ≤ ‖ζ - z‖ := by linarith [norm_sub_norm_le ζ z]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
  have hζ_sub_ge : ∀ ζ ∈ sphere (0 : ℂ) r, r / 2 ≤ ‖ζ - z‖ := fun ζ hζ => by
    have h1 : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    linarith [norm_sub_norm_le ζ z]
  have hinv_cont : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hζ_sub_ne
  have hci : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • F ζ) 0 r :=
    (hinv_cont.smul hFc).circleIntegrable hr.le
  -- Hermite coefficients of `u_Q` commute with `∮`
  have hcoeff : ∀ k : ℕ, ((hermiteBasis ha).repr u_Q : ℕ → ℂ) k =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, r), (ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k := by
    intro k
    have hrepr : ∀ v : 𝓗, ((hermiteBasis ha).repr v : ℕ → ℂ) k =
        innerSL ℂ (hermiteBasis ha k) v := fun v => by
      simp only [HilbertBasis.repr_apply_apply, innerSL_apply_apply]
    simp_rw [hrepr]
    dsimp only [u_Q]
    rw [map_smul, smul_eq_mul, ← clm_circleIntegral (innerSL ℂ (hermiteBasis ha k)) hci]
    congr 1
    refine circleIntegral.integral_congr hr.le fun ζ _ => ?_
    rw [map_smul, smul_eq_mul]
  -- Bound `‖c_k(u_Q)‖² ≤ (2 / π) ∫_0^{2π} ‖c_k(F(r e^{iθ}))‖² dθ`
  have hcoeff_sq : ∀ k : ℕ, ‖((hermiteBasis ha).repr u_Q : ℕ → ℂ) k‖ ^ 2 ≤
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2 := by
    intro k
    rw [hcoeff k, norm_mul, norm_inv]
    have hnorm2π : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hnorm2π]
    have hcm_cont : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
    have hcm_mem : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ∈ sphere (0 : ℂ) r :=
      fun θ => circleMap_mem_sphere 0 hr.le θ
    have hfk_cont : Continuous fun θ : ℝ =>
        ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ := by
      have h1 : Continuous fun θ : ℝ => F (circleMap 0 r θ) :=
        hFc.comp_continuous hcm_cont hcm_mem
      exact (((innerSL ℂ (hermiteBasis ha k)).continuous.comp h1).norm).congr fun θ => by
        simp [HilbertBasis.repr_apply_apply]
    have hint_le : ‖∮ ζ in C(0, r), (ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          2 * ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ := by
      unfold circleIntegral
      refine (intervalIntegral.norm_integral_le_integral_norm h2π.le).trans ?_
      have hcont_int : Continuous fun θ : ℝ =>
          ‖deriv (circleMap (0 : ℂ) r) θ • ((circleMap (0 : ℂ) r θ - z)⁻¹ *
            ((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k)‖ := by
        have hFθ : Continuous fun θ : ℝ => F (circleMap 0 r θ) :=
          hFc.comp_continuous hcm_cont hcm_mem
        have hkθ : Continuous fun θ : ℝ => ((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k :=
          ((innerSL ℂ (hermiteBasis ha k)).continuous.comp hFθ).congr fun θ => by
            simp [HilbertBasis.repr_apply_apply]
        have hinvθ : Continuous fun θ : ℝ => (circleMap (0 : ℂ) r θ - z)⁻¹ :=
          hinv_cont.comp_continuous hcm_cont hcm_mem
        have hdθ : Continuous fun θ : ℝ => deriv (circleMap (0 : ℂ) r) θ := by
          simp_rw [deriv_circleMap]; fun_prop
        exact (hdθ.smul (hinvθ.mul hkθ)).norm
      refine intervalIntegral.integral_mono_on h2π.le (hcont_int.intervalIntegrable _ _)
        ((continuous_const.mul hfk_cont).intervalIntegrable _ _) fun θ _ => ?_
      rw [smul_eq_mul, norm_mul, norm_mul, deriv_circleMap, norm_mul,
        norm_circleMap_zero, abs_of_pos hr, Complex.norm_I, mul_one, norm_inv, ← mul_assoc]
      have hd : r * ‖circleMap (0 : ℂ) r θ - z‖⁻¹ ≤ 2 := by
        calc r * ‖circleMap (0 : ℂ) r θ - z‖⁻¹ ≤ r * (r / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hζ_sub_ge _ (hcm_mem θ))) hr.le
          _ = 2 := by field_simp [hr.ne']
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hlin : (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, r),
        (ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k‖ ≤
        Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ := by
      calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, r),
              (ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k‖
          ≤ (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ := by
            field_simp [Real.pi_ne_zero]
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, mul_pow] at hsq
    have hcs := sq_integral_le_two_pi_mul_integral_sq hfk_cont.continuousOn
    calc ((2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, r),
            (ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k‖) ^ 2
        = (2 * Real.pi)⁻¹ ^ 2 * ‖∮ ζ in C(0, r),
            (ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (Real.pi⁻¹) ^ 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖) ^ 2 := hsq
      _ ≤ (Real.pi⁻¹) ^ 2 * ((2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (2 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2 := by
          field_simp [Real.pi_ne_zero]
  -- Deduce `u_Q ∈ formDomain ha` via monotone partial sums
  have huQ_dom : u_Q ∈ formDomain ha := by
    refine summable_of_sum_range_le (c := 4 * M_D ^ 2)
      (fun k => by have := ha.le; positivity) fun N => ?_
    have hcm_cont : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
    have hcm_mem : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ∈ sphere (0 : ℂ) r :=
      fun θ => circleMap_mem_sphere 0 hr.le θ
    have hterm_int : ∀ k : ℕ, IntervalIntegrable (fun θ : ℝ =>
        2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2)
        volume 0 (2 * Real.pi) := fun k => by
      have h1 : Continuous fun θ : ℝ => F (circleMap 0 r θ) :=
        hFc.comp_continuous hcm_cont hcm_mem
      have h2 : Continuous fun θ : ℝ =>
          2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2 :=
        continuous_const.mul ((((innerSL ℂ (hermiteBasis ha k)).continuous.comp h1).congr
          fun θ => by simp only [Function.comp_apply, innerSL_apply_apply,
            HilbertBasis.repr_apply_apply]).norm.pow 2)
      exact h2.intervalIntegrable _ _
    have h1 : ∑ k ∈ Finset.range N,
        2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr u_Q : ℕ → ℂ) k‖ ^ 2 ≤
        (2 / Real.pi) * ∑ k ∈ Finset.range N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
      calc 2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr u_Q : ℕ → ℂ) k‖ ^ 2
          ≤ 2 * a * (k : ℝ) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hcoeff_sq k) (by positivity)
        _ = 2 / Real.pi * (2 * a * (k : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2) := by ring
    rw [← intervalIntegral_finset_sum (Finset.range N) (fun k _ => hterm_int k)] at h1
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range N,
        2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k‖ ^ 2 ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), M_D ^ 2 := by
      refine intervalIntegral.integral_mono_on h2π.le
        ((IntervalIntegrable.sum (Finset.range N) fun k _ => hterm_int k).congr_ae
          (ae_of_all _ fun θ => Finset.sum_apply θ (Finset.range N) _))
        intervalIntegrable_const fun θ _ => ?_
      obtain ⟨hdomθ, hfmθ⟩ := hFdom _ (hcm_mem θ)
      exact (hdomθ.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans hfmθ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    calc ∑ k ∈ Finset.range N, 2 * a * (k : ℝ) * ‖((hermiteBasis ha).repr u_Q : ℕ → ℂ) k‖ ^ 2
        ≤ (2 / Real.pi) * ((2 * Real.pi) * M_D ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 4 * M_D ^ 2 := by field_simp [Real.pi_ne_zero]; ring
  -- Commute `ouRep` with `∮` by dominated convergence on Hermite partial sums
  have hcomm : ∀ x ≥ 0, ouRep ha u_Q x =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(0, r), (ζ - z)⁻¹ * ouRep ha (F ζ) x := by
    intro x hx
    obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hFc
    have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (circleMap 0 r 0) (circleMap_mem_sphere 0 hr.le 0))
    have hcm_cont : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
    have hcm_mem : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ∈ sphere (0 : ℂ) r :=
      fun θ => circleMap_mem_sphere 0 hr.le θ
    -- Partial sum `S_N(ζ)`
    let S : ℕ → ℂ → ℂ := fun N ζ =>
      ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k * (hermFun a k x : ℂ)
    have hpart_eq : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((hermiteBasis ha).repr u_Q : ℕ → ℂ) k * (hermFun a k x : ℂ) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(0, r), (ζ - z)⁻¹ * S N ζ := by
      intro N
      have hterm_ci : ∀ k : ℕ, CircleIntegrable
          (fun ζ => (ζ - z)⁻¹ * (((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k * (hermFun a k x : ℂ)))
          0 r := fun k => by
        have h1 : ContinuousOn (fun ζ => ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k)
            (sphere (0 : ℂ) r) :=
          ((innerSL ℂ (hermiteBasis ha k)).continuous.comp_continuousOn hFc).congr fun ζ _ => by
            simp only [Function.comp_apply, innerSL_apply_apply, HilbertBasis.repr_apply_apply]
        exact (hinv_cont.mul (h1.mul continuousOn_const)).circleIntegrable hr.le
      have hsum_ci : ∮ ζ in C(0, r), (ζ - z)⁻¹ * S N ζ =
          ∑ k ∈ Finset.range N, ∮ ζ in C(0, r),
            (ζ - z)⁻¹ * (((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k * (hermFun a k x : ℂ)) := by
        have e : (fun ζ => (ζ - z)⁻¹ * S N ζ) = fun ζ =>
            ∑ k ∈ Finset.range N,
              (ζ - z)⁻¹ * (((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k * (hermFun a k x : ℂ)) := by
          funext ζ; simp only [S, Finset.mul_sum]
        rw [e]
        unfold circleIntegral
        have e2 : (fun θ => deriv (circleMap 0 r) θ • ∑ k ∈ Finset.range N,
            (circleMap 0 r θ - z)⁻¹ * (((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k *
              (hermFun a k x : ℂ))) =
            fun θ => ∑ k ∈ Finset.range N, deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ - z)⁻¹ * (((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k *
                (hermFun a k x : ℂ))) := by
          funext θ; simp only [Finset.smul_sum]
        have hterm_ii : ∀ k : ℕ, IntervalIntegrable (fun θ => deriv (circleMap 0 r) θ •
            ((circleMap 0 r θ - z)⁻¹ * (((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k *
              (hermFun a k x : ℂ)))) volume 0 (2 * Real.pi) := fun k => by
          have hFθ : Continuous fun θ => F (circleMap 0 r θ) :=
            hFc.comp_continuous hcm_cont hcm_mem
          have hkθ : Continuous fun θ => ((hermiteBasis ha).repr (F (circleMap 0 r θ)) : ℕ → ℂ) k :=
            ((innerSL ℂ (hermiteBasis ha k)).continuous.comp hFθ).congr fun θ => by
              simp only [Function.comp_apply, innerSL_apply_apply, HilbertBasis.repr_apply_apply]
          have hinvθ : Continuous fun θ => (circleMap 0 r θ - z)⁻¹ :=
            hinv_cont.comp_continuous hcm_cont hcm_mem
          have hdθ : Continuous fun θ => deriv (circleMap 0 r) θ := by
            simp_rw [deriv_circleMap]; fun_prop
          exact (hdθ.smul (hinvθ.mul (hkθ.mul continuous_const))).intervalIntegrable _ _
        rw [e2]
        exact intervalIntegral_finset_sum (Finset.range N) (fun k _ => hterm_ii k)
      rw [hsum_ci, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoeff k, mul_assoc]
      congr 1
      have e : (fun ζ => (ζ - z)⁻¹ * (((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k *
          (hermFun a k x : ℂ))) =
          fun ζ => ((ζ - z)⁻¹ * ((hermiteBasis ha).repr (F ζ) : ℕ → ℂ) k) * (hermFun a k x : ℂ) :=
        funext fun _ => by ring
      rw [e]
      unfold circleIntegral
      simp_rw [smul_eq_mul, ← mul_assoc]
      exact (intervalIntegral.integral_mul_const _ _).symm
    -- Dominated convergence for `θ ↦ deriv(circleMap) θ * (ζ - z)⁻¹ * S_N(ζ)` on `[0, 2π]`
    let G : ℕ → ℝ → ℂ := fun N θ =>
      deriv (circleMap 0 r) θ • ((circleMap 0 r θ - z)⁻¹ * S N (circleMap 0 r θ))
    let G_lim : ℝ → ℂ := fun θ =>
      deriv (circleMap 0 r) θ • ((circleMap 0 r θ - z)⁻¹ * ouRep ha (F (circleMap 0 r θ)) x)
    set B : ℝ := 2 * (2 * √2 * (M₀ + M_D) * Real.exp (a * (x + 1) ^ 2 / 4))
    have hGm : ∀ N : ℕ, AEStronglyMeasurable (G N) (volume.restrict (Ioc 0 (2 * Real.pi))) := by
      intro N
      have h1 : Continuous (G N) := by
        have hFθ : Continuous fun θ => F (circleMap 0 r θ) :=
          hFc.comp_continuous hcm_cont hcm_mem
        have hSθ : Continuous fun θ => S N (circleMap 0 r θ) :=
          continuous_finset_sum' (Finset.range N) fun k _ =>
            (((innerSL ℂ (hermiteBasis ha k)).continuous.comp hFθ).congr fun θ => by
              simp only [Function.comp_apply, innerSL_apply_apply, HilbertBasis.repr_apply_apply]).mul
              continuous_const
        have hinvθ : Continuous fun θ => (circleMap 0 r θ - z)⁻¹ :=
          hinv_cont.comp_continuous hcm_cont hcm_mem
        have hdθ : Continuous fun θ => deriv (circleMap 0 r) θ := by
          simp_rw [deriv_circleMap]; fun_prop
        exact hdθ.smul (hinvθ.mul hSθ)
      exact h1.aestronglyMeasurable
    have hGbd : ∀ N : ℕ, ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))), ‖G N θ‖ ≤ B := by
      intro N
      refine ae_of_all _ fun θ => ?_
      dsimp only [G]
      rw [smul_eq_mul, norm_mul, norm_mul, deriv_circleMap, norm_mul,
        norm_circleMap_zero, abs_of_pos hr, Complex.norm_I, mul_one, norm_inv, ← mul_assoc]
      have hd : r * ‖circleMap (0 : ℂ) r θ - z‖⁻¹ ≤ 2 := by
        calc r * ‖circleMap (0 : ℂ) r θ - z‖⁻¹ ≤ r * (r / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hζ_sub_ge _ (hcm_mem θ))) hr.le
          _ = 2 := by field_simp [hr.ne']
      obtain ⟨hdomθ, hfmθ⟩ := hFdom _ (hcm_mem θ)
      have hSbd : ‖S N (circleMap 0 r θ)‖ ≤
          2 * √2 * (M₀ + M_D) * Real.exp (a * (x + 1) ^ 2 / 4) := by
        refine (norm_partial_sum_le ha hdomθ N hx).trans ?_
        have h1 : ‖F (circleMap 0 r θ)‖ ≤ M₀ := hM₀ _ (hcm_mem θ)
        have h2 : √(formNormSq ha (F (circleMap 0 r θ))) ≤ M_D :=
          (Real.sqrt_le_sqrt hfmθ).trans (le_of_eq (Real.sqrt_sq hMD))
        gcongr
      exact mul_le_mul hd hSbd (norm_nonneg _) (by norm_num)
    have hGlim : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
        Tendsto (fun N => G N θ) atTop (𝓝 (G_lim θ)) := by
      refine ae_of_all _ fun θ => ?_
      have h1 := tendsto_partial_sum ha (hFdom _ (hcm_mem θ)).1 hx
      exact tendsto_const_nhds.smul (tendsto_const_nhds.mul h1)
    have hdom_int : Tendsto (fun N => ∮ ζ in C(0, r), (ζ - z)⁻¹ * S N ζ) atTop
        (𝓝 (∮ ζ in C(0, r), (ζ - z)⁻¹ * ouRep ha (F ζ) x)) := by
      change Tendsto (fun N => ∫ θ in (0 : ℝ)..(2 * Real.pi), G N θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), G_lim θ))
      simp_rw [intervalIntegral.integral_of_le h2π.le]
      exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B)
        hGm (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hGbd hGlim
    have ht1 : Tendsto (fun N => ∑ k ∈ Finset.range N,
        ((hermiteBasis ha).repr u_Q : ℕ → ℂ) k * (hermFun a k x : ℂ))
        atTop (𝓝 (ouRep ha u_Q x)) := tendsto_partial_sum ha huQ_dom hx
    have ht2 : Tendsto (fun N => ∑ k ∈ Finset.range N,
        ((hermiteBasis ha).repr u_Q : ℕ → ℂ) k * (hermFun a k x : ℂ))
        atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ ζ in C(0, r), (ζ - z)⁻¹ * ouRep ha (F ζ) x)) := by
      simp_rw [hpart_eq]
      exact hdom_int.const_mul _
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨huQ_dom, hcomm, fun {x M} hx hM => ?_⟩
  rw [hcomm x hx]
  exact cauchy_inner_bound (F := ℂ) (Rf := fun ζ => ouRep ha (F ζ) x) hr hM hz

/-- The reduced resolvent `R_Q(z) = (2πi)⁻¹ ∮_{|ζ| = r} (ζ - z)⁻¹ R(ζ) dζ` on `‖z‖ ≤ r / 2`. -/
noncomputable def reducedResOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℂ → E →L[ℂ] E) (r : ℝ) (z : ℂ) : E →L[ℂ] E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - z)⁻¹ • R ζ

lemma reducedResOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R : ℂ → E →L[ℂ] E} {r : ℝ} (hr : 0 < r) (hRc : ContinuousOn R (sphere (0 : ℂ) r))
    {z : ℂ} (hz : ‖z‖ ≤ r / 2) (g : E) :
    reducedResOp R r z g =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - z)⁻¹ • R ζ g := by
  have hζ_ne : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - z ≠ 0 := fun ζ hζ => by
    have h1 : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have h2 : r / 2 ≤ ‖ζ - z‖ := by linarith [norm_sub_norm_le ζ z]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
  have hφc : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere (0 : ℂ) r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hζ_ne
  have hi := cInt_integrable (c := (0 : ℂ)) hr.le hRc hφc
  unfold reducedResOp
  rw [smul_apply]
  congr 1
  exact cInt_apply hi g

end OrdinaryHelpers

section PinModesOrdinary

variable {K K' : ℝ → ℝ → ℝ}

private lemma pinmodesv4_ordinary_forms {a ν ρ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hν0 : 0 < ν) (hρ0 : 0 < ρ) (Pr : CoupledProfile) (hμ0 : 0 ≤ Pr.μ) (hμa : Pr.μ ≤ a)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {f0 f1 f2 : ℝ → ℝ} (hcn : ClassicalNeumann f0 f1 f2)
    {V : ℝ → ℝ} {hVm_meas : Measurable V} {KV : ℝ} {hKV : 0 ≤ KV} {hVb : ∀ x, |V x| ≤ KV}
    {μ_val : ℝ}
    (Hcom : CommonHyp ha hν1 hν2.le V hVm_meas hKV hVb μ_val
      ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν1 hν2.le hcn))
    (hVm : Pr.Vm.f = V)
    (hPf : ‖commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖ ≤ Real.sqrt (12 * resN))
    {z : ℂ} (hz0 : z ≠ 0) (hz16 : -(a / 16) ≤ z.re) (hz8 : -(a / 8) ≤ z.re)
    (hzδ : ρ / 2 * a ≤ ‖z‖)
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (h : Lp ℂ 2 (ouMeasure a))
    {Bh : ℝ} (hBh0 : 0 ≤ Bh) (hhh : ‖h‖ ≤ Bh)
    (hRu : (R z g).1 = Φ z g.1 - (ν : ℂ) • Φ z ((Pr.Sr hν0).op h))
    (hRv : (R z g).2 = (Γ z g.2 + ((ν : ℂ)⁻¹) •
      (Γ z g.1 - ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a)).comp (Φ z))) g.1)) +
      ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a)).comp (Φ z))) ((Pr.Sr hν0).op h)) :
    let C₁ := Real.sqrt (12 * resN)
    let cN := (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ)
    let cD := 24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2
    let C𝒦 := Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2)))
    let 𝒦 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
      (Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))
    (∀ (w : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x →
      ‖conjRep ha (𝒦 w) x‖ ≤ C𝒦 / √(√a) ^ 3 * ‖w‖) ∧
    formNormSq ha (R z g).1 ≤
      2 * (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 ∧
    formNormSq ha (R z g).2 ≤
      (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 *
        (‖g‖ + ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := by
  intro C₁ cN cD C𝒦 𝒦
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hcN0 : 0 ≤ cN := by positivity
  have hcD0 : 0 ≤ cD := by positivity
  have hC𝒦0 : 0 ≤ C𝒦 := Real.sqrt_nonneg _
  obtain ⟨hq, hq4, -, -⟩ := qpow_facts ha
  set q := √(√a) with hq_def
  have hBnorm : ‖frameB ha hz8 hz0 ν Pr.μ‖ ≤ 9 + 6 / (ρ / 2) :=
    norm_frameB_le ha (by positivity) hz8 hzδ hz0 hν1 hν2.le hμ0 hμa
  have hBform : ∀ u ∈ formDomain ha, frameB ha hz8 hz0 ν Pr.μ u ∈ formDomain ha ∧
      formNormSq ha (frameB ha hz8 hz0 ν Pr.μ u) ≤ 16 * formNormSq ha u :=
    fun u hu => frameB_form_bound ha hz8 hz0 hν1 hν2.le hμ0 hμa hu
  set Bz := frameB ha hz8 hz0 ν Pr.μ
  have hΓeq : Γ z = freeResolvent ha hz8 hz0 := resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0
  have hKeq : ∀ w, 𝒦 w = Bz (Φ z w) := fun w => by
    rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, hΓeq]
    exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) w
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf)
  have hΦn : ‖Φ z‖ ≤ (C₁ + 12 * (1 + C₁)) / ‖z‖ := by
    refine (fuel_opNorm_le Hcom Pr.Vm hVm HΦ hzΦ hz0 hz16).trans ?_
    exact div_le_div_of_nonneg_right (add_le_add hPf (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (norm_pos_iff.mpr hz0).le
  set N := (9 + 6 / (ρ / 2)) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)
  have hKn : ‖𝒦‖ ≤ N := by
    have hKop : 𝒦 = Bz.comp (Φ z) := ContinuousLinearMap.ext hKeq
    rw [hKop]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hBnorm hΦn (norm_nonneg _) (by positivity))
  set Dφ := 2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖))
  have hΦf : ∀ w, Φ z w ∈ formDomain ha := fun w =>
    mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ w⟩
  have hΦD : ∀ w, formNormSq ha (Φ z w) ≤ Dφ * ‖w‖ ^ 2 := by
    intro w
    rw [fuel_resolvent_eq Hcom Pr.Vm hVm HΦ hzΦ hz0 hz16, add_apply, smul_apply]
    have hPs_f : z⁻¹ • commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w ∈ formDomain ha := by
      rw [commonProj_apply, smul_smul]
      exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ (hcn.mem_ouDomain ha)⟩
    have hRm_f : Hcom.regRes z hz16 w ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, (Hcom.regRes_spec z hz16 w).1⟩
    refine (formNormSq_add_le2 ha hPs_f hRm_f).trans ?_
    have h1 : formNormSq ha (z⁻¹ • commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w) ≤
        3 * a / 5 * (C₁ / ‖z‖) ^ 2 * ‖w‖ ^ 2 := by
      rw [formNormSq_smul, norm_inv]
      have h2 := Hcom.formNormSq_proj_le w
      have h3 : ‖commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w‖ ≤ C₁ * ‖w‖ :=
        ((commonProj _ _).le_opNorm w).trans (mul_le_mul_of_nonneg_right hPf (norm_nonneg _))
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      calc ‖z‖⁻¹ ^ 2 * formNormSq ha (commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w)
          ≤ ‖z‖⁻¹ ^ 2 * (3 * a / 5 * (C₁ * ‖w‖) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (by positivity)
        _ = 3 * a / 5 * (C₁ / ‖z‖) ^ 2 * ‖w‖ ^ 2 := by field_simp [norm_pos_iff.mpr hz0 |>.ne']
    have h5 : formNormSq ha (Hcom.regRes z hz16 w) ≤
        130 * (1 + C₁) ^ 2 / (a + ‖z‖) * ‖w‖ ^ 2 := by
      refine (Hcom.regRes_energy z hz16 w).trans ?_
      have h6 : ‖w - commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w‖ ≤ (1 + C₁) * ‖w‖ := by
        have e : w - commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w =
            (ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
              commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)) w := rfl
        rw [e]
        exact (ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      calc 130 * ‖w - commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha) w‖ ^ 2
          ≤ 130 * ((1 + C₁) * ‖w‖) ^ 2 := by gcongr
        _ = 130 * (1 + C₁) ^ 2 * ‖w‖ ^ 2 := by ring
    dsimp only [Dφ]; linarith only [h1, h5]
  have hDφ_le : Dφ ≤ cD / a := by
    have hinv1 := inv_norm_le_of ha hρ0 hzδ
    have h2 : (C₁ / ‖z‖) ^ 2 ≤ (C₁ * (2 / ρ / a)) ^ 2 := by
      rw [show C₁ / ‖z‖ = C₁ * (1 / ‖z‖) by ring]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hinv1 hC₁0) 2
    have h3 : 130 * (1 + C₁) ^ 2 / (a + ‖z‖) ≤ 130 * (1 + C₁) ^ 2 / a :=
      div_le_div_of_nonneg_left (by positivity) ha (by linarith only [norm_nonneg z])
    have e1 : 2 * (3 * a / 5) * (C₁ * (2 / ρ / a)) ^ 2 = 24 / 5 * C₁ ^ 2 / ρ ^ 2 / a := by
      field_simp [ha.ne', hρ0.ne']; ring
    dsimp only [Dφ, cD]
    calc 2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖))
        ≤ 2 * (3 * a / 5) * (C₁ * (2 / ρ / a)) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / a) := by gcongr
      _ = (24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2) / a := by rw [e1]; ring
  have h𝒦_conj : ∀ (w : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x →
      ‖conjRep ha (𝒦 w) x‖ ≤ C𝒦 / q ^ 3 * ‖w‖ := by
    intro w x hx
    have h𝒦f : 𝒦 w ∈ formDomain ha := by rw [hKeq]; exact (hBform _ (hΦf w)).1
    have hp := conjRep_pow_four_le_form ha h𝒦f hx
    have hKw' : ‖𝒦 w‖ ≤ N * ‖w‖ :=
      (𝒦.le_opNorm w).trans (mul_le_mul_of_nonneg_right hKn (norm_nonneg _))
    have hKD : formNormSq ha (𝒦 w) ≤ 16 * Dφ * ‖w‖ ^ 2 := by
      rw [hKeq]
      have h1 := (hBform _ (hΦf w)).2
      have h2 := hΦD w
      linarith only [h1, h2]
    have hKw2 : ‖𝒦 w‖ ^ 2 ≤ N ^ 2 * ‖w‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hKw' 2; rwa [mul_pow] at h1
    have h4_le : ‖conjRep ha (𝒦 w) x‖ ^ 4 ≤ (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2) / a ^ 3) * ‖w‖ ^ 4 := by
      have hC4 := row𝒦_le ha hρ0 hC₁0 hzδ
      calc ‖conjRep ha (𝒦 w) x‖ ^ 4
          ≤ 4 * ‖𝒦 w‖ ^ 2 * (formNormSq ha (𝒦 w) + a / 2 * ‖𝒦 w‖ ^ 2) := hp
        _ ≤ 4 * (N ^ 2 * ‖w‖ ^ 2) * (16 * Dφ * ‖w‖ ^ 2 + a / 2 * (N ^ 2 * ‖w‖ ^ 2)) := by
            have := formNormSq_nonneg' ha (𝒦 w); gcongr
        _ = (4 * N ^ 2 * (16 * Dφ + a / 2 * N ^ 2)) * ‖w‖ ^ 4 := by ring
        _ ≤ (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2) / a ^ 3) * ‖w‖ ^ 4 :=
            mul_le_mul_of_nonneg_right hC4 (by positivity)
    have hq4_eq : (C𝒦 / q ^ 3 * ‖w‖) ^ 4 =
        (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2) / a ^ 3) * ‖w‖ ^ 4 := by
      have hC𝒦4 : C𝒦 ^ 4 = 4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2) := by
        dsimp only [C𝒦]
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      have hq12 : (q ^ 3) ^ 4 = a ^ 3 := by rw [← pow_mul, mul_comm, pow_mul, hq4]
      rw [mul_pow, div_pow, hC𝒦4, hq12]
    exact le_of_pow_four_le (norm_nonneg _) (by positivity) (h4_le.trans (le_of_eq hq4_eq.symm))
  have hform1 : formNormSq ha (R z g).1 ≤
      2 * (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := by
    have hEq1 : (R z g).1 = Φ z (g.1 - (ν : ℂ) • (Pr.Sr hν0).op h) := by
      rw [hRu, map_sub, map_smul]
    rw [hEq1]
    have hw : ‖g.1 - (ν : ℂ) • (Pr.Sr hν0).op h‖ ≤
        ‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ * Bh := by
      refine (norm_sub_le _ _).trans (add_le_add (norm_fst_le g) ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      have hsr := ((Pr.Sr hν0).op.le_opNorm h).trans
        (mul_le_mul_of_nonneg_left hhh (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hsr hν0.le).trans (le_of_eq (by ring))
    have h1 := hΦD (g.1 - (ν : ℂ) • (Pr.Sr hν0).op h)
    have h2 : Dφ * ‖g.1 - (ν : ℂ) • (Pr.Sr hν0).op h‖ ^ 2 ≤
        (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 :=
      mul_le_mul hDφ_le (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (by positivity)
    have hpos : 0 ≤ (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := by positivity
    calc formNormSq ha (Φ z (g.1 - (ν : ℂ) • (Pr.Sr hν0).op h))
        ≤ (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
            Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := h1.trans h2
      _ ≤ 2 * ((cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
            Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2) := le_mul_of_one_le_left hpos (by norm_num)
      _ = 2 * (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
            Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := by ring
  have hform2 : formNormSq ha (R z g).2 ≤
      (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 *
        (‖g‖ + ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := by
    set v₀ : Lp ℂ 2 (ouMeasure a) := Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - 𝒦 g.1)
    have hf_Γgv' : Γ z g.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.2⟩
    have hf_Γgu' : Γ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.1⟩
    have hf_𝒦gu' : 𝒦 g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hf_𝒦h' : 𝒦 ((Pr.Sr hν0).op h) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hf_sub' : Γ z g.1 - 𝒦 g.1 ∈ formDomain ha := by
      rw [sub_eq_add_neg]; exact add_mem_formDomain ha hf_Γgu'
        (by simpa using smul_mem_formDomain ha (-1) hf_𝒦gu')
    have hf_v0' : v₀ ∈ formDomain ha :=
      add_mem_formDomain ha hf_Γgv' (smul_mem_formDomain ha _ hf_sub')
    have hΓf_le : ∀ w, formNormSq ha (Γ z w) ≤ (2 / a) * ‖w‖ ^ 2 := fun w => by
      rw [hΓeq]; exact formNormSq_freeResolvent_le ha hz8 hz0 w
    have h𝒦f_le : ∀ w, formNormSq ha (𝒦 w) ≤ 16 * (cD / a) * ‖w‖ ^ 2 := fun w => by
      rw [hKeq]
      have h0 := (hBform _ (hΦf w)).2
      have h1 := hΦD w
      have h2 : Dφ * ‖w‖ ^ 2 ≤ (cD / a) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hDφ_le (sq_nonneg _)
      linarith only [h0, h1, h2]
    have hD_sub : formNormSq ha (Γ z g.1 - 𝒦 g.1) ≤ (4 / a + 32 * (cD / a)) * ‖g‖ ^ 2 := by
      rw [sub_eq_add_neg]
      have hneg : formNormSq ha (-𝒦 g.1) = formNormSq ha (𝒦 g.1) := by
        simpa using formNormSq_smul ha (-1 : ℂ) (𝒦 g.1)
      have h1 := formNormSq_add_le2 ha hf_Γgu' (by simpa using smul_mem_formDomain ha (-1) hf_𝒦gu')
      rw [hneg] at h1
      have h2 := (hΓf_le g.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le g) 2) (by positivity))
      have h3 := (h𝒦f_le g.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le g) 2) (by positivity))
      linarith only [h1, h2, h3, show 2 * (2 / a * ‖g‖ ^ 2) + 2 * (16 * (cD / a) * ‖g‖ ^ 2) =
        (4 / a + 32 * (cD / a)) * ‖g‖ ^ 2 by ring]
    have hD_v0 : formNormSq ha v₀ ≤
        (4 / a + (8 / a + 64 * (cD / a)) * ν⁻¹ ^ 2) * ‖g‖ ^ 2 := by
      have h1 := formNormSq_add_le2 ha hf_Γgv' (smul_mem_formDomain ha ((ν : ℂ)⁻¹) hf_sub')
      rw [formNormSq_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0] at h1
      have h2 := (hΓf_le g.2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le g) 2) (by positivity))
      have h3 := mul_le_mul_of_nonneg_left hD_sub (sq_nonneg (ν⁻¹))
      linarith only [h1, h2, h3, show 2 * (2 / a * ‖g‖ ^ 2) +
        2 * (ν⁻¹ ^ 2 * ((4 / a + 32 * (cD / a)) * ‖g‖ ^ 2)) =
        (4 / a + (8 / a + 64 * (cD / a)) * ν⁻¹ ^ 2) * ‖g‖ ^ 2 by ring]
    have hD_kh : formNormSq ha (𝒦 ((Pr.Sr hν0).op h)) ≤
        16 * (cD / a) * (‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 := by
      have hsr := ((Pr.Sr hν0).op.le_opNorm h).trans
        (mul_le_mul_of_nonneg_left hhh (norm_nonneg _))
      exact (h𝒦f_le _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hsr 2) (by positivity))
    rw [hRv]
    have h1 := formNormSq_add_le2 ha hf_v0' hf_𝒦h'
    set S := ‖g‖ + ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ * Bh
    have hgS : ‖g‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_right (by positivity)) 2
    have hsrS : (‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ * Bh) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (norm_nonneg _)) 2
    have hνi0 : 0 < ν⁻¹ := inv_pos.mpr hν0
    have hc1 : 2 * (4 / a + (8 / a + 64 * (cD / a)) * ν⁻¹ ^ 2) + 2 * (16 * (cD / a)) ≤
        (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 := by
      have h1a : 0 ≤ 1 / a := by positivity
      have h2a : 0 ≤ cD / a := by positivity
      have e : (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 -
          (2 * (4 / a + (8 / a + 64 * (cD / a)) * ν⁻¹ ^ 2) + 2 * (16 * (cD / a))) =
          8 * (1 / a) + 96 * (cD / a) + 32 * (1 / a) * ν⁻¹ + 256 * (cD / a) * ν⁻¹ := by
        ring
      have hrhs : 0 ≤ 8 * (1 / a) + 96 * (cD / a) + 32 * (1 / a) * ν⁻¹ +
          256 * (cD / a) * ν⁻¹ := by positivity
      linarith only [e, hrhs]
    calc formNormSq ha (v₀ + 𝒦 ((Pr.Sr hν0).op h))
        ≤ 2 * formNormSq ha v₀ + 2 * formNormSq ha (𝒦 ((Pr.Sr hν0).op h)) := h1
      _ ≤ 2 * ((4 / a + (8 / a + 64 * (cD / a)) * ν⁻¹ ^ 2) * S ^ 2) +
            2 * (16 * (cD / a) * S ^ 2) := by
          have h1a := hD_v0.trans (mul_le_mul_of_nonneg_left hgS (by positivity))
          have h2a := hD_kh.trans (mul_le_mul_of_nonneg_left hsrS (by positivity))
          linarith only [h1a, h2a]
      _ = (2 * (4 / a + (8 / a + 64 * (cD / a)) * ν⁻¹ ^ 2) + 2 * (16 * (cD / a))) * S ^ 2 := by ring
      _ ≤ (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_right hc1 (sq_nonneg S)
  exact ⟨h𝒦_conj, hform1, hform2⟩

private lemma pinmodesv4_ordinary_reduced {a ρ Ps Kw N : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ)
    (hPs0 : 0 < Ps) (hN0 : 0 ≤ N)
    {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (hRc : ContinuousOn R (sphere (0 : ℂ) (ρ * a)))
    (hcircle_pt : ∀ z ∈ sphere (0 : ℂ) (ρ * a), ∀ g,
      R10.pairFormDomain ha (R z g) ∧
      ∀ x ∈ R10.obsStrip Ps Kw,
        ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ N * Real.sqrt Ps * ‖g‖)
    (hcircle_form : ∀ g, ∃ M1 M2 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧
      ∀ z ∈ sphere (0 : ℂ) (ρ * a),
        formNormSq ha (R z g).1 ≤ M1 ^ 2 ∧ formNormSq ha (R z g).2 ≤ M2 ^ 2) :
    ∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2), ∀ g,
      R10.pairFormDomain ha (reducedResOp R (ρ * a) z g) ∧
      R10.stripSup ha Ps Kw (reducedResOp R (ρ * a) z g) ≤ 2 * N * Real.sqrt Ps * ‖g‖ ∧
      ∀ x ∈ R10.obsStrip Ps Kw,
        ‖ouRep ha (reducedResOp R (ρ * a) z g).1 x‖ +
          ‖ouRep ha (reducedResOp R (ρ * a) z g).2 x‖ ≤ 4 * N * Real.sqrt Ps * ‖g‖ := by
  intro z hz g
  have hF1c : ContinuousOn (fun ζ => (R ζ g).1) (sphere (0 : ℂ) (ρ * a)) :=
    (ContinuousLinearMap.fst ℂ _ _).continuous.comp_continuousOn
      (hRc.clm_apply continuousOn_const)
  have hF2c : ContinuousOn (fun ζ => (R ζ g).2) (sphere (0 : ℂ) (ρ * a)) :=
    (ContinuousLinearMap.snd ℂ _ _).continuous.comp_continuousOn
      (hRc.clm_apply continuousOn_const)
  obtain ⟨M_D1, M_D2, hMD1, hMD2, hFM⟩ := hcircle_form g
  have hRQ_eq : reducedResOp R (ρ * a) z g =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ * a), (ζ - z)⁻¹ • R ζ g :=
    reducedResOp_apply (by positivity) hRc (mem_closedBall_zero_iff.mp hz) g
  have hζ_ne : ∀ ζ ∈ sphere (0 : ℂ) (ρ * a), ζ - z ≠ 0 := fun ζ hζ => by
    have h1 : ‖ζ‖ = ρ * a := mem_sphere_zero_iff_norm.mp hζ
    have h2 : ρ * a / 2 ≤ ‖ζ - z‖ := by
      linarith [norm_sub_norm_le ζ z, mem_closedBall_zero_iff.mp hz]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
  have hci : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • R ζ g) 0 (ρ * a) :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hζ_ne).smul
      (hRc.clm_apply continuousOn_const)).circleIntegrable (by positivity)
  have hRQ1 : (reducedResOp R (ρ * a) z g).1 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ * a), (ζ - z)⁻¹ • (R ζ g).1 := by
    rw [hRQ_eq, Prod.smul_fst]
    congr 1
    exact (clm_circleIntegral (ContinuousLinearMap.fst ℂ _ _) hci).symm.trans
      (circleIntegral.integral_congr (by positivity) fun _ _ => rfl)
  have hRQ2 : (reducedResOp R (ρ * a) z g).2 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ * a), (ζ - z)⁻¹ • (R ζ g).2 := by
    rw [hRQ_eq, Prod.smul_snd]
    congr 1
    exact (clm_circleIntegral (ContinuousLinearMap.snd ℂ _ _) hci).symm.trans
      (circleIntegral.integral_congr (by positivity) fun _ _ => rfl)
  obtain ⟨hdom1, _, hbd1⟩ := ouRep_circleIntegral_comm ha (by positivity) hMD1 hF1c
    (fun ζ hζ => ⟨(hcircle_pt ζ hζ g).1.1, (hFM ζ hζ).1⟩) (mem_closedBall_zero_iff.mp hz)
  obtain ⟨hdom2, _, hbd2⟩ := ouRep_circleIntegral_comm ha (by positivity) hMD2 hF2c
    (fun ζ hζ => ⟨(hcircle_pt ζ hζ g).1.2, (hFM ζ hζ).2⟩) (mem_closedBall_zero_iff.mp hz)
  rw [← hRQ1] at hdom1 hbd1
  rw [← hRQ2] at hdom2 hbd2
  have hdom_RQ : R10.pairFormDomain ha (reducedResOp R (ρ * a) z g) := ⟨hdom1, hdom2⟩
  have hcomp_bd : ∀ x ∈ R10.obsStrip Ps Kw,
      ‖ouRep ha (reducedResOp R (ρ * a) z g).1 x‖ ≤ 2 * (N * Real.sqrt Ps * ‖g‖) ∧
      ‖ouRep ha (reducedResOp R (ρ * a) z g).2 x‖ ≤ 2 * (N * Real.sqrt Ps * ‖g‖) := by
    intro x hx
    refine ⟨hbd1 hx.1 fun ζ hζ => ?_, hbd2 hx.1 fun ζ hζ => ?_⟩
    · have h1 := (hcircle_pt ζ hζ g).2 x hx
      linarith only [h1, norm_nonneg (ouRep ha (R ζ g).2 x)]
    · have h1 := (hcircle_pt ζ hζ g).2 x hx
      linarith only [h1, norm_nonneg (ouRep ha (R ζ g).1 x)]
  refine ⟨hdom_RQ, R10.stripSup_le (by positivity) fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hcomp_bd x hx
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  · obtain ⟨h1, h2⟩ := hcomp_bd x hx
    linarith only [h1, h2]

/-- Fixed-`β` body of `pinmodesv4_ordinary_family` with atomic free parameter `a : ℝ`
(so `whnf` never unfolds `mZero` while manipulating `Lp ℂ 2 (ouMeasure a)`). -/
private lemma pinmodesv4_ordinary_at {a ν ρ Kw C_fr Kc Kr Cp Cb C₁ cN cD C𝒦 A_c B_c C_col C Ps : ℝ}
    {D_fr D : ℕ} {Ef Ff : ℝ → ℝ} {μf : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hCfr : 0 ≤ C_fr) (hKc0 : 0 ≤ Kc) (hKr0 : 0 ≤ Kr)
    (hCp0 : 0 ≤ Cp) (hCb0 : 0 ≤ Cb) (hC𝒦0 : 0 ≤ C𝒦) (hcD0 : 0 ≤ cD) (hAc0 : 0 ≤ A_c)
    (hBc0 : 0 ≤ B_c) (hCcol0 : 0 ≤ C_col) (hC0 : 0 < C) (hPs0 : 0 < Ps)
    (hC₁_def : C₁ = Real.sqrt (12 * resN))
    (hcN_def : cN = (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ))
    (hcD_def : cD = 24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2)
    (hC𝒦_def : C𝒦 = Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))))
    (hAc_def : A_c = Real.exp 1 * √2 * (Cp * (1 + 1 / ρ) + C𝒦))
    (hBc_def : B_c = Kc * (Kr + 2 * Kr / ν))
    (hCcol_def : C_col = Cb + C_fr)
    (hD_def : D = max 1 D_fr + 2)
    (hC_def : C = 2 * A_c + 2 * A_c / ν + (ν + 1) * C_col * B_c + 1)
    (Pr Pr2 Pr3 Pr4 Pr5 : CoupledProfile)
    {Γ Γ2 Γ3 Γ4 Φ Φ2 Φ3 Φ4 Φ5 : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (hPE : Pr.E = Ef) (hPμ : Pr.μ = μf) (hPF : ∀ x, Pr.F x = Ff x)
    (hPE2 : Pr2.E = Ef) (hPμ2 : Pr2.μ = μf) (hPF2 : ∀ x, Pr2.F x = Ff x)
    (hPE3 : Pr3.E = Ef) (hPμ3 : Pr3.μ = μf) (hPF3 : ∀ x, Pr3.F x = Ff x)
    (hPE4 : Pr4.E = Ef) (hPμ4 : Pr4.μ = μf)
    (hPE5 : Pr5.E = Ef) (hPμ5 : Pr5.μ = μf) (hPF5 : ∀ x, Pr5.F x = Ff x)
    (hμ0 : 0 ≤ Pr.μ) (hμa : Pr.μ ≤ a)
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hRd : DifferentiableOn ℂ R
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))))
    (hSph : sphere (0 : ℂ) (ρ * a) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (HΓ2 : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ2)
    (HΦ2 : IsResolventOn (commonLin ha hν1 hν2.le Pr2.Vm) (nonEig (commonLin ha hν1 hν2.le Pr2.Vm)) Φ2)
    (HΓ3 : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ3)
    (HΦ3 : IsResolventOn (commonLin ha hν1 hν2.le Pr3.Vm) (nonEig (commonLin ha hν1 hν2.le Pr3.Vm)) Φ3)
    (HΓ4 : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ4)
    (HΦ4 : IsResolventOn (commonLin ha hν1 hν2.le Pr4.Vm) (nonEig (commonLin ha hν1 hν2.le Pr4.Vm)) Φ4)
    (HΦ5 : IsResolventOn (commonLin ha hν1 hν2.le Pr5.Vm) (nonEig (commonLin ha hν1 hν2.le Pr5.Vm)) Φ5)
    {f0 f1 f2 : ℝ → ℝ} (hcn : ClassicalNeumann f0 f1 f2)
    {hVm_meas : Measurable (fun x => μf - Ef x)} {KV : ℝ} {hKV : 0 ≤ KV}
    {hVb : ∀ x, |μf - Ef x| ≤ KV} {μ_val : ℝ}
    (Hcom : CommonHyp ha hν1 hν2.le (fun x => μf - Ef x) hVm_meas hKV hVb μ_val
      ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν1 hν2.le hcn))
    (hPf : ‖commonProj (nullH ha hν1 hν2.le hcn) (hcn.toH ha)‖ ≤ Real.sqrt (12 * resN))
    (hLowInv : ∀ b ∈ lowAnnulus ρ (3 / 2), b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) →
      IsUnit (1 - schurOp (Pr2.Sr hν0) Pr2.ME (Γ2 (2 * (a : ℂ) * b)) (Φ2 (2 * (a : ℂ) * b))) ∧
      ‖Ring.inverse (1 - schurOp (Pr2.Sr hν0) Pr2.ME (Γ2 (2 * (a : ℂ) * b)) (Φ2 (2 * (a : ℂ) * b)))‖ ≤
        Kc * a ^ 2)
    (hFL_pt : ∀ b ∈ lowAnnulus ρ (3 / 2),
      (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr3.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          (Γ3 (2 * (a : ℂ) * b))) ∧
        BasisTrace.hsNorm (hermiteBasis ha)
          (((Pr3.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
            (Γ3 (2 * (a : ℂ) * b))) ≤ Kr * Real.sqrt Ps / √(√(a ^ 3))) ∧
      (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr3.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((Γ3 (2 * (a : ℂ) * b)).comp
            ((Pr3.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
              (Φ3 (2 * (a : ℂ) * b))))) ∧
        BasisTrace.hsNorm (hermiteBasis ha)
          (((Pr3.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
            ((Γ3 (2 * (a : ℂ) * b)).comp
              ((Pr3.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
                (Φ3 (2 * (a : ℂ) * b))))) ≤ 2 * (Kr * Real.sqrt Ps / √(√(a ^ 3)))))
    (hPock_pt : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ a / 32 → ∀ x ≥ 0,
      ∃ kΦ kΓ : Lp ℂ 2 (ouMeasure a),
        ‖kΦ‖ + ‖kΓ‖ ≤ Cp * (1 / √(√(a ^ 3)) + √(√a) / ‖z‖) ∧
        ∀ w : Lp ℂ 2 (ouMeasure a),
          conjRep ha (Φ4 z w) x = inner ℂ kΦ w ∧ conjRep ha (Γ4 z w) x = inner ℂ kΓ w)
    (hBurn_pt : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ (h : Lp ℂ 2 (ouMeasure a)) (η : ℝ),
      |η| ≤ Kw * Real.log Ps →
      ‖ouRep ha (Φ5 z ((Pr5.Sr hν0).op h)) (xof Ps innerC0 η)‖ ≤ Cb * a * ‖h‖)
    (hgauss : ∀ x ∈ R10.obsStrip Ps Kw,
      Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * √(2 * Ps) / √(√a))
    (hFrameLoc : ∀ z : ℂ, ‖z‖ = ρ * a → ∀ (h : Lp ℂ 2 (ouMeasure a)), ∀ x ∈ R10.obsStrip Ps Kw,
      ‖ouRep ha ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp (Φ z))
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
        C_fr * (a + 1) ^ D_fr * ‖h‖) :
    (∀ z ∈ sphere (0 : ℂ) (ρ * a),
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (R z g) ∧
        R10.stripSup ha Ps Kw (R z g) ≤ C * (a + 1) ^ D * Real.sqrt Ps * ‖g‖ ∧
        ∀ x ∈ R10.obsStrip Ps Kw,
          ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ C * (a + 1) ^ D * Real.sqrt Ps * ‖g‖) ∧
    (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (reducedResOp R (ρ * a) z g) ∧
        R10.stripSup ha Ps Kw (reducedResOp R (ρ * a) z g) ≤
          2 * (C * (a + 1) ^ D) * Real.sqrt Ps * ‖g‖ ∧
        ∀ x ∈ R10.obsStrip Ps Kw,
          ‖ouRep ha (reducedResOp R (ρ * a) z g).1 x‖ +
            ‖ouRep ha (reducedResOp R (ρ * a) z g).2 x‖ ≤
            4 * (C * (a + 1) ^ D) * Real.sqrt Ps * ‖g‖) := by
  have ha1 : 1 ≤ a := by linarith only [ha400]
  have hVm : Pr.Vm.f = fun x => μf - Ef x := funext fun x => by
    show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
  have hME_eq : ∀ {Q : CoupledProfile}, Q.E = Ef →
      (Q.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.ME.op := fun {Q} hQE =>
    mult_op_eq_of_fun_eq fun x => by show Q.E x = Pr.E x; rw [hQE, hPE]
  have hSr_eq : ∀ {Q : CoupledProfile}, (∀ x, Q.F x = Ff x) →
      ((Q.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op :=
    fun {Q} hQF => mult_op_eq_of_fun_eq fun x => by
      show Real.sqrt (ν⁻¹ * Q.F x) = Real.sqrt (ν⁻¹ * Pr.F x); rw [hQF, hPF]
  have hME2 := hME_eq hPE2; have hSr2 := hSr_eq hPF2
  have hME3 := hME_eq hPE3; have hSr3 := hSr_eq hPF3
  have hSr5 := hSr_eq hPF5
  have hCL2 := commonLin_eq_of_profile_eq ha hν1 hν2.le (hPE2.trans hPE.symm) (hPμ2.trans hPμ.symm)
  have hCL3 := commonLin_eq_of_profile_eq ha hν1 hν2.le (hPE3.trans hPE.symm) (hPμ3.trans hPμ.symm)
  have hCL4 := commonLin_eq_of_profile_eq ha hν1 hν2.le (hPE4.trans hPE.symm) (hPμ4.trans hPμ.symm)
  have hCL5 := commonLin_eq_of_profile_eq ha hν1 hν2.le (hPE5.trans hPE.symm) (hPμ5.trans hPμ.symm)
  have hb_of_sphere : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      let b : ℂ := z / (2 * (a : ℂ))
      2 * (a : ℂ) * b = z ∧ b ∈ lowAnnulus ρ (3 / 2) ∧
      b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) ∧
      z ≠ 0 ∧ -(a / 16) ≤ z.re ∧ -(a / 8) ≤ z.re ∧ ρ / 2 * a ≤ ‖z‖ ∧
      z ∈ nonEig (ouGenLin ha) ∧ z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := by
    intro z hz b
    have hzn : ‖z‖ = ρ * a := mem_sphere_zero_iff_norm.mp hz
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2ab : 2 * (a : ℂ) * b = z := by dsimp only [b]; field_simp [ha_ne]
    have hbn : ‖b‖ = ρ / 2 := by
      dsimp only [b]
      rw [norm_div, hzn, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      field_simp [ha.ne']
    have hbre_abs : |b.re| ≤ ρ / 2 := hbn ▸ Complex.abs_re_le_norm b
    have hbre : -(1 / 32 : ℝ) < b.re := by linarith only [(abs_le.mp hbre_abs).1, hρ1]
    have hb_ann : b ∈ lowAnnulus ρ (3 / 2) :=
      ⟨hbre, by rw [hbn]; linarith only [hρ0], by rw [hbn]; linarith only [hρ1]⟩
    have hb_out : b ∉ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16) := by
      rintro (h1 | h2)
      · rw [mem_ball, dist_eq_norm] at h1
        have h1a := norm_sub_norm_le (1 : ℂ) b
        rw [norm_one, hbn, norm_sub_rev] at h1a; linarith only [h1, h1a, hρ1]
      · rw [mem_ball, dist_eq_norm] at h2
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have h2a := norm_sub_norm_le (1 / 2 : ℂ) b
        rw [hhalf, hbn, norm_sub_rev] at h2a; linarith only [h2, h2a, hρ1]
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hzn]; positivity)
    have hzre_abs := Complex.abs_re_le_norm z
    have hz16 : -(a / 16) ≤ z.re := by
      have h1 : ρ * a ≤ a / 16 := by nlinarith only [hρ1, ha]
      linarith only [(abs_le.mp hzre_abs).1, hzn, h1]
    have hz8 : -(a / 8) ≤ z.re := by linarith only [hz16, ha]
    have hzδ : ρ / 2 * a ≤ ‖z‖ := by rw [hzn]; nlinarith only [hρ0, ha]
    have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha hz8 hz0
    have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
      mem_nonEig_commonLin ha hν1 hν2.le Hcom Pr.Vm hVm hz16 hz0
    exact ⟨h2ab, hb_ann, hb_out, hz0, hz16, hz8, hzδ, hzΓ, hzΦ⟩
  obtain ⟨hq, hq4, hq2, hq3⟩ := qpow_facts ha
  set q := √(√a) with hq_def
  have hq1 : 1 ≤ q := by
    have h1 : 1 ≤ √a := by rw [Real.one_le_sqrt]; exact ha1
    rw [Real.one_le_sqrt]; exact h1
  have hcircle_all : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        R10.pairFormDomain ha (R z g) ∧
        (formNormSq ha (R z g).1 ≤
          2 * (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
            Lp ℂ 2 (ouMeasure a))‖ * (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖)) ^ 2) ∧
        (formNormSq ha (R z g).2 ≤
          (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 *
            (‖g‖ + ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
              (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖)) ^ 2) ∧
        (∀ x ∈ R10.obsStrip Ps Kw,
          ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤
            C * (a + 1) ^ D * Real.sqrt Ps * ‖g‖) := by
    intro z hz g
    obtain ⟨h2ab, hb_ann, hb_out, hz0, hz16, hz8, hzδ, hzΓ, hzΦ⟩ := hb_of_sphere z hz
    set b : ℂ := z / (2 * (a : ℂ))
    have hzn : ‖z‖ = ρ * a := mem_sphere_zero_iff_norm.mp hz
    have hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
      hSph hz
    have hΓ2_eq : Γ2 z = Γ z := isResolventOn_eq HΓ2 HΓ hzΓ
    have hΓ3_eq : Γ3 z = Γ z := isResolventOn_eq HΓ3 HΓ hzΓ
    have hΓ4_eq : Γ4 z = Γ z := isResolventOn_eq HΓ4 HΓ hzΓ
    have hΦ2_eq : Φ2 z = Φ z := isResolventOn_eq (hCL2 ▸ HΦ2) HΦ hzΦ
    have hΦ3_eq : Φ3 z = Φ z := isResolventOn_eq (hCL3 ▸ HΦ3) HΦ hzΦ
    have hΦ4_eq : Φ4 z = Φ z := isResolventOn_eq (hCL4 ▸ HΦ4) HΦ hzΦ
    have hΦ5_eq : Φ5 z = Φ z := isResolventOn_eq (hCL5 ▸ HΦ5) HΦ hzΦ
    obtain ⟨huS2, hSinv2⟩ := hLowInv b hb_ann hb_out
    have hSchur_eq : schurOp (Pr2.Sr hν0) Pr2.ME (Γ2 (2 * (a : ℂ) * b)) (Φ2 (2 * (a : ℂ) * b)) =
        schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
      rw [h2ab, hΓ2_eq, hΦ2_eq]
      exact ContinuousLinearMap.ext fun u => by simp only [schurOp_apply, hSr2, hME2]
    rw [hSchur_eq] at huS2 hSinv2
    set 𝒦 : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
      (Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))
    set v₀ : Lp ℂ 2 (ouMeasure a) := Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - 𝒦 g.1)
    set h : Lp ℂ 2 (ouMeasure a) :=
      Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ((Pr.Sr hν0).op v₀)
    obtain ⟨hRu, hRv⟩ := coupled_resolvent_reconstruct Pr ha hν1 hν2.le hν0 HΓ HΦ HR hzΓ hzΦ hzR
      huS2 g
    have hdom_R : R10.pairFormDomain ha (R z g) :=
      R10.pairFormDomain.of_ouDomain (HR.mem z hzR g)
    obtain ⟨⟨hΓHS3, hΓrow3⟩, ⟨hDHS3, hDrow3⟩⟩ := hFL_pt b hb_ann
    rw [h2ab, hΓ3_eq] at hΓHS3 hΓrow3
    rw [h2ab, hΓ3_eq, hΦ3_eq] at hDHS3 hDrow3
    have hSrΓ_eq : ((Pr3.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z) =
        ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z) :=
      ContinuousLinearMap.ext fun u => by simp only [ContinuousLinearMap.comp_apply, hSr3]
    have hSrD_eq : ((Pr3.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
        ((Γ z).comp ((Pr3.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))) =
        ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((Γ z).comp ((Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))) :=
      ContinuousLinearMap.ext fun u => by simp only [ContinuousLinearMap.comp_apply, hSr3, hME3]
    rw [hSrΓ_eq] at hΓHS3 hΓrow3
    rw [hSrD_eq] at hDHS3 hDrow3
    have hSrΓ_op : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z)‖ ≤
        Kr * Real.sqrt Ps := by
      have h1 := (BasisTrace.IsHS.norm_le (hermiteBasis ha) hΓHS3).trans hΓrow3
      have hq3_1 : 1 ≤ √(√(a ^ 3)) := by rw [hq3]; exact one_le_pow₀ hq1
      exact h1.trans (div_le_self (by positivity) hq3_1)
    have hSrD_op : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
        ((Γ z).comp ((Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))‖ ≤
        2 * Kr * Real.sqrt Ps := by
      have h1 := (BasisTrace.IsHS.norm_le (hermiteBasis ha) hDHS3).trans hDrow3
      have hq3_1 : 1 ≤ √(√(a ^ 3)) := by rw [hq3]; exact one_le_pow₀ hq1
      have h2 : 2 * (Kr * Real.sqrt Ps / √(√(a ^ 3))) ≤ 2 * (Kr * Real.sqrt Ps) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) hq3_1) (by norm_num)
      exact (h1.trans h2).trans (by ring_nf; exact le_rfl)
    have hSrv0_eq : (Pr.Sr hν0).op v₀ =
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z)) g.2 +
        ((ν : ℂ)⁻¹) • ((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((Γ z).comp ((Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))))
            g.1) := by
      simp only [v₀, 𝒦, map_add, map_smul, ContinuousLinearMap.comp_apply,
        sub_apply, one_apply_eq_self, map_sub, sub_sub_cancel]
    have hSrv0_bd : ‖(Pr.Sr hν0).op v₀‖ ≤ (Kr + 2 * Kr / ν) * Real.sqrt Ps * ‖g‖ := by
      rw [hSrv0_eq]
      have h1 : ‖(((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z))
          g.2‖ ≤ Kr * Real.sqrt Ps * ‖g‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hSrΓ_op (norm_snd_le g) (norm_nonneg _) (by positivity))
      have h2 : ‖((ν : ℂ)⁻¹) • ((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp ((Γ z).comp ((Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp (Φ z)))) g.1)‖ ≤ (2 * Kr / ν) * Real.sqrt Ps * ‖g‖ := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
        have h2a := (ContinuousLinearMap.le_opNorm _ g.1).trans
          (mul_le_mul hSrD_op (norm_fst_le g) (norm_nonneg _) (by positivity))
        calc ν⁻¹ * ‖((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
                ((Γ z).comp ((Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
                Lp ℂ 2 (ouMeasure a)).comp (Φ z)))) g.1)‖
            ≤ ν⁻¹ * (2 * Kr * Real.sqrt Ps * ‖g‖) :=
              mul_le_mul_of_nonneg_left h2a (inv_nonneg.mpr hν0.le)
          _ = 2 * Kr / ν * Real.sqrt Ps * ‖g‖ := by ring
      have h3 := norm_add_le
        ((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z)) g.2)
        (((ν : ℂ)⁻¹) • ((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((Γ z).comp ((Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))) g.1))
      linarith only [h1, h2, h3]
    have hh_bd : ‖h‖ ≤ B_c * a ^ 2 * Real.sqrt Ps * ‖g‖ := by
      have h1 := (ContinuousLinearMap.le_opNorm
        (Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))) ((Pr.Sr hν0).op v₀))
      have h2 := mul_le_mul hSinv2 hSrv0_bd (norm_nonneg _) (by positivity)
      exact h1.trans (h2.trans (le_of_eq (by rw [hBc_def]; ring)))
    have hPock_z := hPock_pt z hz0 (by rw [hzn]; nlinarith only [hρ1, ha])
    have hΦΓ_conj : ∀ (w : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x →
        ‖conjRep ha (Φ z w) x‖ ≤ Cp * (1 + 1 / ρ) / q ^ 3 * ‖w‖ ∧
        ‖conjRep ha (Γ z w) x‖ ≤ Cp * (1 + 1 / ρ) / q ^ 3 * ‖w‖ := by
      intro w x hx
      obtain ⟨kΦ, kΓ, hk_bd, hk_eq⟩ := hPock_z x hx
      obtain ⟨eΦ, eΓ⟩ := hk_eq w
      rw [hΦ4_eq] at eΦ; rw [hΓ4_eq] at eΓ
      have hsum_bd : 1 / √(√(a ^ 3)) + √(√a) / ‖z‖ = (1 + 1 / ρ) / q ^ 3 := by
        rw [hq3, hzn, ← hq_def]
        have hq_ne : q ≠ 0 := hq.ne'
        have ha_eq : a = q ^ 4 := hq4.symm
        rw [ha_eq]
        field_simp [hq_ne, hρ0.ne']
      rw [hsum_bd] at hk_bd
      have e : Cp * ((1 + 1 / ρ) / q ^ 3) = Cp * (1 + 1 / ρ) / q ^ 3 := by ring
      have hkΦ : ‖kΦ‖ ≤ Cp * (1 + 1 / ρ) / q ^ 3 := by linarith only [hk_bd, norm_nonneg kΓ, e]
      have hkΓ : ‖kΓ‖ ≤ Cp * (1 + 1 / ρ) / q ^ 3 := by linarith only [hk_bd, norm_nonneg kΦ, e]
      exact ⟨by rw [eΦ]; exact (norm_inner_le_norm kΦ w).trans (mul_le_mul_of_nonneg_right hkΦ (norm_nonneg _)),
        by rw [eΓ]; exact (norm_inner_le_norm kΓ w).trans (mul_le_mul_of_nonneg_right hkΓ (norm_nonneg _))⟩
    obtain ⟨h𝒦_conj0, hform10, hform20⟩ :=
      pinmodesv4_ordinary_forms ha hν1 hν2 hν0 hρ0 Pr hμ0 hμa HΓ HΦ hcn Hcom hVm hPf
        hz0 hz16 hz8 hzδ hzΓ hzΦ g h (by positivity) hh_bd hRu hRv
    have h𝒦_conj : ∀ (w : Lp ℂ 2 (ouMeasure a)) (x : ℝ), 0 ≤ x →
        ‖conjRep ha (𝒦 w) x‖ ≤ C𝒦 / q ^ 3 * ‖w‖ := by
      rw [hC𝒦_def, hcN_def, hcD_def, hC₁_def]; exact h𝒦_conj0
    have hform1 : formNormSq ha (R z g).1 ≤
        2 * (cD / a) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a))‖ * (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖)) ^ 2 := by
      rw [hcD_def, hC₁_def]; exact hform10
    have hform2 : formNormSq ha (R z g).2 ≤
        (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) ^ 2 *
          (‖g‖ + ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
            (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖)) ^ 2 := by
      rw [hcD_def, hC₁_def]; exact hform20
    refine ⟨hdom_R, hform1, hform2, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := hx.1
    have hgx := hgauss x hx
    have hrow_unconj : ∀ w : Lp ℂ 2 (ouMeasure a),
        ‖ouRep ha (Φ z w) x‖ ≤ A_c * Real.sqrt Ps * ‖w‖ ∧
        ‖ouRep ha (Γ z w) x‖ ≤ A_c * Real.sqrt Ps * ‖w‖ ∧
        ‖ouRep ha (𝒦 w) x‖ ≤ A_c * Real.sqrt Ps * ‖w‖ := by
      intro w
      obtain ⟨hΦc, hΓc⟩ := hΦΓ_conj w x hx0
      have h𝒦c := h𝒦_conj w x hx0
      have hmul_fac : (Real.exp 1 * √(2 * Ps) / q) * (1 / q ^ 3) ≤ Real.exp 1 * √2 * Real.sqrt Ps := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hq4' : q * q ^ 3 = a := by rw [← pow_succ', hq4]
        have h1 : Real.exp 1 * (√2 * √Ps) / q * (1 / q ^ 3) =
            Real.exp 1 * √2 * √Ps / a := by
          field_simp [hq.ne', ha.ne']
          rw [← hq4']; ring
        rw [h1]
        exact div_le_self (by positivity) ha1
      have hstep : ∀ (u : Lp ℂ 2 (ouMeasure a)) (K₀ : ℝ), 0 ≤ K₀ →
          K₀ ≤ Cp * (1 + 1 / ρ) + C𝒦 →
          ‖conjRep ha u x‖ ≤ K₀ / q ^ 3 * ‖w‖ →
          ‖ouRep ha u x‖ ≤ A_c * Real.sqrt Ps * ‖w‖ := by
        intro u K₀ hK₀ hK₀le hcu
        rw [norm_ouRep_eq_conj ha u x]
        calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha u x‖
            ≤ (Real.exp 1 * √(2 * Ps) / q) * (K₀ / q ^ 3 * ‖w‖) :=
              mul_le_mul hgx hcu (norm_nonneg _) (by positivity)
          _ = K₀ * ((Real.exp 1 * √(2 * Ps) / q) * (1 / q ^ 3)) * ‖w‖ := by ring
          _ ≤ (Cp * (1 + 1 / ρ) + C𝒦) * (Real.exp 1 * √2 * Real.sqrt Ps) * ‖w‖ := by gcongr
          _ = A_c * Real.sqrt Ps * ‖w‖ := by rw [hAc_def]; ring
      refine ⟨hstep _ _ (by positivity) (le_add_of_nonneg_right hC𝒦0) hΦc,
        hstep _ _ (by positivity) (le_add_of_nonneg_right hC𝒦0) hΓc,
        hstep _ _ hC𝒦0 (le_add_of_nonneg_left (by positivity)) h𝒦c⟩
    have hΦgu : ‖ouRep ha (Φ z g.1) x‖ ≤ A_c * Real.sqrt Ps * ‖g‖ :=
      (hrow_unconj g.1).1.trans (mul_le_mul_of_nonneg_left (norm_fst_le g) (by positivity))
    have hΓgv : ‖ouRep ha (Γ z g.2) x‖ ≤ A_c * Real.sqrt Ps * ‖g‖ :=
      (hrow_unconj g.2).2.1.trans (mul_le_mul_of_nonneg_left (norm_snd_le g) (by positivity))
    have hΓgu : ‖ouRep ha (Γ z g.1) x‖ ≤ A_c * Real.sqrt Ps * ‖g‖ :=
      (hrow_unconj g.1).2.1.trans (mul_le_mul_of_nonneg_left (norm_fst_le g) (by positivity))
    have h𝒦gu : ‖ouRep ha (𝒦 g.1) x‖ ≤ A_c * Real.sqrt Ps * ‖g‖ :=
      (hrow_unconj g.1).2.2.trans (mul_le_mul_of_nonneg_left (norm_fst_le g) (by positivity))
    have hΦh : ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) x‖ ≤
        C_col * (a + 1) ^ max 1 D_fr * ‖h‖ := by
      obtain ⟨-, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
      have h1 := hBurn_pt z hzn h η hη
      rw [hΦ5_eq, hSr5] at h1
      have ha_pow : a ≤ (a + 1) ^ max 1 D_fr :=
        (by linarith only : a ≤ a + 1).trans
          (le_self_pow₀ (by linarith only [ha1] : (1 : ℝ) ≤ a + 1) (by omega))
      calc ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) (xof Ps innerC0 η)‖
          ≤ Cb * a * ‖h‖ := h1
        _ ≤ C_col * (a + 1) ^ max 1 D_fr * ‖h‖ := by
            have hCb_le : Cb ≤ C_col := by rw [hCcol_def]; exact le_add_of_nonneg_right hCfr
            gcongr
    have h𝒦h : ‖ouRep ha (𝒦 ((Pr.Sr hν0).op h)) x‖ ≤
        C_col * (a + 1) ^ max 1 D_fr * ‖h‖ := by
      have h1 := hFrameLoc z hzn h x hx
      have hpow : (a + 1) ^ D_fr ≤ (a + 1) ^ max 1 D_fr :=
        pow_le_pow_right₀ (by linarith only [ha1]) (le_max_right 1 D_fr)
      have hC' : C_fr ≤ C_col := by rw [hCcol_def]; exact le_add_of_nonneg_left hCb0
      calc ‖ouRep ha (𝒦 ((Pr.Sr hν0).op h)) x‖ ≤ C_fr * (a + 1) ^ D_fr * ‖h‖ := h1
        _ ≤ C_col * (a + 1) ^ max 1 D_fr * ‖h‖ := by gcongr
    have hf_Φgu : Φ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ g.1⟩
    have hf_Φh : Φ z ((Pr.Sr hν0).op h) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hf_Γgv : Γ z g.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.2⟩
    have hf_Γgu : Γ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g.1⟩
    have hf_𝒦gu : 𝒦 g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hf_𝒦h : 𝒦 ((Pr.Sr hν0).op h) ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hf_sub1 : Γ z g.1 - 𝒦 g.1 ∈ formDomain ha := by
      rw [sub_eq_add_neg]; exact add_mem_formDomain ha hf_Γgu (by simpa using smul_mem_formDomain ha (-1) hf_𝒦gu)
    have hf_v0 : v₀ ∈ formDomain ha :=
      add_mem_formDomain ha hf_Γgv (smul_mem_formDomain ha _ hf_sub1)
    have hu_norm : ‖ouRep ha (R z g).1 x‖ ≤
        A_c * Real.sqrt Ps * ‖g‖ + ν * (C_col * (a + 1) ^ max 1 D_fr * ‖h‖) := by
      have hneg : -((ν : ℂ) • Φ z ((Pr.Sr hν0).op h)) = (-(ν : ℂ)) • Φ z ((Pr.Sr hν0).op h) :=
        (neg_smul (ν : ℂ) _).symm
      have hf_neg : -((ν : ℂ) • Φ z ((Pr.Sr hν0).op h)) ∈ formDomain ha := by
        rw [hneg]; exact smul_mem_formDomain ha (-(ν : ℂ)) hf_Φh
      rw [hRu, sub_eq_add_neg,
        ouRep_add_of_mem ha hf_Φgu hf_neg
          (by rw [← sub_eq_add_neg, ← hRu]; exact hdom_R.1) hx0,
        hneg, ouRep_smul_of_mem ha (-(ν : ℂ)) hf_Φh (smul_mem_formDomain ha _ hf_Φh) hx0]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
      exact add_le_add hΦgu (mul_le_mul_of_nonneg_left hΦh hν0.le)
    have hv_norm : ‖ouRep ha (R z g).2 x‖ ≤
        A_c * Real.sqrt Ps * ‖g‖ + ν⁻¹ * (2 * (A_c * Real.sqrt Ps * ‖g‖)) +
          C_col * (a + 1) ^ max 1 D_fr * ‖h‖ := by
      rw [hRv, ouRep_add_of_mem ha hf_v0 hf_𝒦h (by rw [← hRv]; exact hdom_R.2) hx0,
        ouRep_add_of_mem ha hf_Γgv (smul_mem_formDomain ha _ hf_sub1) hf_v0 hx0,
        ouRep_smul_of_mem ha _ hf_sub1 (smul_mem_formDomain ha _ hf_sub1) hx0]
      have hsub_rep : ouRep ha (Γ z g.1 - 𝒦 g.1) x = ouRep ha (Γ z g.1) x - ouRep ha (𝒦 g.1) x := by
        rw [sub_eq_add_neg,
          ouRep_add_of_mem ha hf_Γgu (by simpa using smul_mem_formDomain ha (-1) hf_𝒦gu)
            (by rw [← sub_eq_add_neg]; exact hf_sub1) hx0,
          show -𝒦 g.1 = (-1 : ℂ) • 𝒦 g.1 by rw [neg_one_smul],
          ouRep_smul_of_mem ha (-1 : ℂ) hf_𝒦gu (smul_mem_formDomain ha _ hf_𝒦gu) hx0]
        ring
      rw [hsub_rep]
      have h1 := norm_add_le (ouRep ha (Γ z g.2) x +
        ((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 g.1) x)) (ouRep ha (𝒦 ((Pr.Sr hν0).op h)) x)
      have h2 := norm_add_le (ouRep ha (Γ z g.2) x)
        (((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 g.1) x))
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0] at h2
      have h3 : ‖ouRep ha (Γ z g.1) x - ouRep ha (𝒦 g.1) x‖ ≤ 2 * (A_c * Real.sqrt Ps * ‖g‖) := by
        have h3a := norm_sub_le (ouRep ha (Γ z g.1) x) (ouRep ha (𝒦 g.1) x)
        linarith only [h3a, hΓgu, h𝒦gu]
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hν0.le)
      linarith only [h1, h2, h4, hΓgv, h𝒦h]
    have ha_D : (a + 1) ^ max 1 D_fr * a ^ 2 ≤ (a + 1) ^ D := by
      have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
      calc (a + 1) ^ max 1 D_fr * a ^ 2 ≤ (a + 1) ^ max 1 D_fr * (a + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ = (a + 1) ^ D := by rw [hD_def, pow_add]
    have h1_D : 1 ≤ (a + 1) ^ D := one_le_pow₀ (by linarith only [ha1])
    have hCh : C_col * (a + 1) ^ max 1 D_fr * ‖h‖ ≤
        C_col * B_c * (a + 1) ^ D * Real.sqrt Ps * ‖g‖ := by
      calc C_col * (a + 1) ^ max 1 D_fr * ‖h‖
          ≤ C_col * (a + 1) ^ max 1 D_fr * (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖) :=
            mul_le_mul_of_nonneg_left hh_bd (by positivity)
        _ = C_col * B_c * ((a + 1) ^ max 1 D_fr * a ^ 2) * Real.sqrt Ps * ‖g‖ := by ring
        _ ≤ C_col * B_c * (a + 1) ^ D * Real.sqrt Ps * ‖g‖ := by gcongr
    have hsum_le : ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤
        (2 * A_c + 2 * A_c / ν) * Real.sqrt Ps * ‖g‖ +
          (ν + 1) * (C_col * B_c * (a + 1) ^ D * Real.sqrt Ps * ‖g‖) := by
      have hνCh := mul_le_mul_of_nonneg_left hCh hν0.le
      have e : (2 * A_c + 2 * A_c / ν) * Real.sqrt Ps * ‖g‖ =
          A_c * Real.sqrt Ps * ‖g‖ + (A_c * Real.sqrt Ps * ‖g‖ +
            ν⁻¹ * (2 * (A_c * Real.sqrt Ps * ‖g‖))) := by field_simp [hν0.ne']; ring
      linarith only [hu_norm, hv_norm, hCh, hνCh, e]
    have hA_lift : (2 * A_c + 2 * A_c / ν) * Real.sqrt Ps * ‖g‖ ≤
        (2 * A_c + 2 * A_c / ν) * (a + 1) ^ D * Real.sqrt Ps * ‖g‖ := by
      have hA1 : 2 * A_c + 2 * A_c / ν ≤ (2 * A_c + 2 * A_c / ν) * (a + 1) ^ D :=
        le_mul_of_one_le_right (by positivity) h1_D
      gcongr
    have hC_ge : (2 * A_c + 2 * A_c / ν) + (ν + 1) * (C_col * B_c) ≤ C := by
      rw [hC_def]; linarith only
    calc ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖
        ≤ ((2 * A_c + 2 * A_c / ν) + (ν + 1) * (C_col * B_c)) *
            (a + 1) ^ D * Real.sqrt Ps * ‖g‖ := by linarith only [hsum_le, hA_lift]
      _ ≤ C * (a + 1) ^ D * Real.sqrt Ps * ‖g‖ := by gcongr
  refine ⟨fun z hz g => ?_, ?_⟩
  · obtain ⟨hdom, -, -, hpt⟩ := hcircle_all z hz g
    refine ⟨hdom, R10.stripSup_le (by positivity) fun x hx => ?_, hpt⟩
    have h1 := hpt x hx
    exact ⟨by linarith only [h1, norm_nonneg (ouRep ha (R z g).2 x)],
      by linarith only [h1, norm_nonneg (ouRep ha (R z g).1 x)]⟩
  · refine pinmodesv4_ordinary_reduced ha hρ0 hPs0 (by positivity)
      (hRd.continuousOn.mono hSph)
      (fun z hz g => ⟨(hcircle_all z hz g).1, (hcircle_all z hz g).2.2.2⟩) (fun g => ?_)
    refine ⟨Real.sqrt (2 * (cD / a)) * (‖g‖ + ν * ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
        Lp ℂ 2 (ouMeasure a))‖ * (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖)),
      Real.sqrt (16 / a + 128 * (cD / a)) * (1 + ν⁻¹) *
        (‖g‖ + ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ *
          (B_c * a ^ 2 * Real.sqrt Ps * ‖g‖)),
      by positivity, by positivity, fun z hz => ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨(hcircle_all z hz g).2.1, (hcircle_all z hz g).2.2.1⟩

set_option maxHeartbeats 800000 in
/-- **Lemma `pinmodesv4:ordinary` (Full headline theorem on the constructed family)**:
for every fixed diffusivity `ν ∈ [1/2, 1)`, circle radius `0 < ρ ≤ 1/32`, observation width
`Kw ≥ 0`, and any polynomial Track B bracket-column bound `(C_fr, D_fr)` for equation
`(burnlowv4:framelocal)` (`sup_{I_{Kw}} |𝒦_z √r h| ≤ C_fr (a + 1)^D_fr ‖h‖` on `|z| = ρ a`),
there exist `C > 0`, `D : ℕ`, and `β₀` such that for all `β ≥ β₀`, for the constructed coupled
operator `(Pr, Γ, Φ, R, Ps)`:
1. **Circle estimate**: on `|z| = ρ a`, for every `g : 𝓗 × 𝓗`, `R z g ∈ pairFormDomain ha` and
   `sup_{I_{Kw}} |R(z) g| ≤ C (a + 1)^D √Ps ‖g‖` (in fact `|u| + |v| ≤ C (a + 1)^D √Ps ‖g‖`);
2. **Reduced resolvent estimate (`pinmodesv4:ordinarybound`)**: on `|z| ≤ ρ a / 2`, with
   `R_Q(z) = (2πi)⁻¹ ∮_{|ζ| = ρ a} (ζ - z)⁻¹ R(ζ) dζ`, for every `g : 𝓗 × 𝓗`,
   `R_Q z g ∈ pairFormDomain ha` and `sup_{I_{Kw}} |R_Q(z) g| ≤ 2 C (a + 1)^D √Ps ‖g‖`
   (and `|u_Q| + |v_Q| ≤ 4 C (a + 1)^D √Ps ‖g‖`). -/
theorem pinmodesv4_ordinary_family (hF : ColdFamily K K') {ν ρ Kw C_fr : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (hKw : 0 ≤ Kw) (hCfr : 0 ≤ C_fr) (D_fr : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)))) R ∧
        DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith)))) ∧
        sphere (0 : ℂ) (ρ * (mZero K K' β ν).2.2.2.1) ⊆
          nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith))) ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        -- Track B `burnlowv4:framelocal` hypothesis for `𝒦_z √r h` on `|z| = ρ a` and `I_{Kw}`
        ((∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
            ∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            ∀ x ∈ R10.obsStrip Ps Kw,
              ‖ouRep ha ((Γ z).comp (1 - (Pr.ME.op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Φ z))
                (((Pr.Sr (ν := ν) (by linarith)).op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)) x‖ ≤
                C_fr * ((mZero K K' β ν).2.2.2.1 + 1) ^ D_fr * ‖h‖) →
          let a := (mZero K K' β ν).2.2.2.1
          let N := C * (a + 1) ^ D
          (∀ z ∈ sphere (0 : ℂ) (ρ * a),
            ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
              R10.pairFormDomain ha (R z g) ∧
              R10.stripSup ha Ps Kw (R z g) ≤ N * Real.sqrt Ps * ‖g‖ ∧
              ∀ x ∈ R10.obsStrip Ps Kw,
                ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ N * Real.sqrt Ps * ‖g‖) ∧
          (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
            ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
              R10.pairFormDomain ha (reducedResOp R (ρ * a) z g) ∧
              R10.stripSup ha Ps Kw (reducedResOp R (ρ * a) z g) ≤ 2 * N * Real.sqrt Ps * ‖g‖ ∧
              ∀ x ∈ R10.obsStrip Ps Kw,
                ‖ouRep ha (reducedResOp R (ρ * a) z g).1 x‖ +
                  ‖ouRep ha (reducedResOp R (ρ * a) z g).2 x‖ ≤
                  4 * N * Real.sqrt Ps * ‖g‖)) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  set μ₀ : ℝ := (1 - ν) / 400 with hμ₀d
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hρ1_1 : ρ ≤ 1 := by linarith
  obtain ⟨KF, hKF0, β₁, hRes⟩ := fixedlow_resolvent_family hF hν1 hν2 hμ₀ le_rfl hρ0 hρ1
  obtain ⟨β₂, Kc, _, hKc0, _, _, hLow⟩ := lowv4_theorem_family hF hν1 hν2 hρ0 hρ1_1 le_rfl
  obtain ⟨_, _, Kr, _, _, _, hKr0, _, β₃, hFL⟩ :=
    fixedlowv4_localized_family hF hν1 hν2 hρ0 hρ1_1 le_rfl
  obtain ⟨Cp, hCp0, β₄, hPock⟩ := pocketv4_kernels_family hF (c := 1) (Kz := 1) hν1 hν2 one_pos one_pos
  obtain ⟨Cb, hCb0, β₅, hBurnR⟩ := burnlowv4_local_Sr_family hF hν1 hν2 hρ0 hρ1 hKw
  obtain ⟨β₆, hFuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨_, _, β₇, hdat⟩ := hdata (KN + Kw + 10) (by linarith)
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  obtain ⟨cN, hcN_def⟩ : ∃ cN : ℝ, cN = (9 + 12 / ρ) * (13 * C₁ + 12) * (2 / ρ) := ⟨_, rfl⟩
  obtain ⟨cD, hcD_def⟩ : ∃ cD : ℝ, cD = 24 / 5 * C₁ ^ 2 / ρ ^ 2 + 260 * (1 + C₁) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C𝒦, hC𝒦_def⟩ : ∃ C𝒦 : ℝ, C𝒦 = Real.sqrt (Real.sqrt (4 * cN ^ 2 * (16 * cD + cN ^ 2 / 2))) :=
    ⟨_, rfl⟩
  have hC𝒦0 : 0 ≤ C𝒦 := by rw [hC𝒦_def]; exact Real.sqrt_nonneg _
  have hcD0 : 0 ≤ cD := by rw [hcD_def, hC₁_def]; positivity
  obtain ⟨A_c, hAc_def⟩ : ∃ A_c : ℝ, A_c = Real.exp 1 * √2 * (Cp * (1 + 1 / ρ) + C𝒦) := ⟨_, rfl⟩
  have hAc0 : 0 ≤ A_c := by rw [hAc_def]; positivity
  obtain ⟨B_c, hBc_def⟩ : ∃ B_c : ℝ, B_c = Kc * (Kr + 2 * Kr / ν) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ B_c := by rw [hBc_def]; positivity
  obtain ⟨C_col, hCcol_def⟩ : ∃ C_col : ℝ, C_col = Cb + C_fr := ⟨_, rfl⟩
  have hCcol0 : 0 ≤ C_col := by rw [hCcol_def]; positivity
  set D : ℕ := max 1 D_fr + 2 with hD_def
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = 2 * A_c + 2 * A_c / ν + (ν + 1) * C_col * B_c + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC_def]; positivity
  have hL_thresh : ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ a Ps : ℝ, 400 ≤ a → 0 < Ps → a ≤ 3 * Real.log Ps → L₀ ≤ Real.log Ps →
        3 * a * (Kw * Real.log Ps + 2) ≤ Ps := by
    refine ⟨max 1 (54 * (Kw + 2)), le_max_left _ _, fun a Ps ha400 hPs0 ha3 hL => ?_⟩
    have hL1 : 1 ≤ Real.log Ps := le_trans (le_max_left _ _) hL
    have hL2 : 54 * (Kw + 2) ≤ Real.log Ps := le_trans (le_max_right _ _) hL
    have h3 := Real.pow_div_factorial_le_exp (Real.log Ps) (by linarith only [hL1]) 3
    norm_num [Nat.factorial] at h3
    rw [Real.exp_log hPs0] at h3
    have hKwL : Kw * Real.log Ps + 2 ≤ (Kw + 2) * Real.log Ps := by nlinarith only [hL1, hKw]
    have h1 : 3 * a * (Kw * Real.log Ps + 2) ≤ 9 * (Kw + 2) * Real.log Ps ^ 2 := by
      have ha0 : 0 ≤ a := by linarith only [ha400]
      calc 3 * a * (Kw * Real.log Ps + 2)
          ≤ 3 * (3 * Real.log Ps) * ((Kw + 2) * Real.log Ps) := by gcongr
        _ = 9 * (Kw + 2) * Real.log Ps ^ 2 := by ring
    have h2 : 9 * (Kw + 2) * Real.log Ps ^ 2 ≤ Real.log Ps ^ 3 / 6 := by
      have h2a : 9 * (Kw + 2) ≤ Real.log Ps / 6 := by linarith only [hL2]
      calc 9 * (Kw + 2) * Real.log Ps ^ 2 ≤ (Real.log Ps / 6) * Real.log Ps ^ 2 :=
            mul_le_mul_of_nonneg_right h2a (sq_nonneg _)
        _ = Real.log Ps ^ 3 / 6 := by ring
    exact (h1.trans h2).trans h3
  obtain ⟨L₀, hL₀1, hwin_arith⟩ := hL_thresh
  set β₀ := max (max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) β₇))
      (Real.exp L₀)
  refine ⟨C, hC0, D, β₀, fun β hβ => ?_⟩
  simp only [β₀, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβ₇⟩, hβL⟩ := hβ
  obtain ⟨ha, Pr, Γ, Φ, R, ha400, hPE, hPμ, hPμI, hPF, HΓ, HΦ, HR, hRd, _, hSph, _⟩ :=
    hRes β hβ₁
  obtain ⟨_, Pr2, Γ2, Φ2, Ps, hPs0, hPE2, hPμ2, hPF2, HΓ2, HΦ2, ⟨ξm, hξm0, hmax, hPs_eq⟩,
    _, _, _, _, _, _, _, hLowInv, _⟩ := hLow β hβ₂
  obtain ⟨_, Pr3, Γ3, Φ3, Ps3, _, hPE3, hPμ3, hPF3, HΓ3, HΦ3, ⟨ξm3, hξm3, hmax3, hPs3_eq⟩,
    hFL_pt⟩ := hFL β hβ₃
  obtain ⟨_, Pr4, Γ4, Φ4, Ps4, _, hPE4, hPμ4, _, HΓ4, HΦ4, ⟨ξm4, hξm4, hmax4, hPs4_eq⟩,
    hPock_pt⟩ := hPock β hβ₄
  obtain ⟨_, Pr5, Φ5, Ps5, _, hPE5, hPμ5, hPF5, HΦ5, ⟨ξm5, hξm5, hmax5, hPs5_eq⟩,
    hBurn_pt⟩ := hBurnR β hβ₅
  obtain ⟨_, _, _, _, hcn, Hcom, -, hPf, -⟩ := hFuel β hβ₆ ν hνI
  obtain ⟨ξm7, hξm7, hmax7, _, _, _, _, hβP7, _, _, ha3log7, hPstar7, _, _, _, _, _⟩ :=
    hdat β hβ₇ ν hνI
  have hPs_uniq : ∀ ξ' ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
      asmW K K' β ν (mZero K K' β ν) ξ') → asmP K K' β ν (mZero K K' β ν) ξ' = Ps := by
    intro ξ' hξ' hmax'
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax ξ' hξ') (hmax' ξm hξm0)]
  have hPs3_eq' : Ps3 = Ps := by rw [hPs3_eq]; exact hPs_uniq ξm3 hξm3 hmax3
  have hPs5_eq' : Ps5 = Ps := by rw [hPs5_eq]; exact hPs_uniq ξm5 hξm5 hmax5
  have hPs7_eq' : asmP K K' β ν (mZero K K' β ν) ξm7 = Ps := hPs_uniq ξm7 hξm7 hmax7
  have hβP : β ≤ Ps := hPs7_eq' ▸ hβP7
  have ha3log : (mZero K K' β ν).2.2.2.1 ≤ 3 * Real.log Ps := hPs7_eq' ▸ ha3log7
  have hPstar_le : Pstar (mZero K K' β ν).2.2.2.1 ≤ 2 * Ps := hPs7_eq' ▸ hPstar7
  have hβ0_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβL
  have hlogβ : L₀ ≤ Real.log β := (Real.le_log_iff_exp_le hβ0_pos).mpr hβL
  have hlogP : L₀ ≤ Real.log Ps := hlogβ.trans (Real.log_le_log hβ0_pos hβP)
  have hc0_abs : |innerC0| ≤ 2 := by
    have h := innerC0_bounds; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hwin_ok : 3 * (mZero K K' β ν).2.2.2.1 * (Kw * Real.log Ps + 2) ≤ Ps :=
    hwin_arith (mZero K K' β ν).2.2.2.1 Ps ha400 hPs0 ha3log hlogP
  have hgauss : ∀ x ∈ R10.obsStrip Ps Kw,
      Real.exp ((mZero K K' β ν).2.2.2.1 * x ^ 2 / 4) ≤
        Real.exp 1 * √(2 * Ps) / √(√(mZero K K' β ν).2.2.2.1) := by
    intro x hx
    obtain ⟨-, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    exact gauss_window_le ha400 hPs0 hPstar_le hc0_abs hη hwin_ok
  have hμa : Pr.μ ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [hPμI.2, ha400, hμ₀d, hν1]
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPF, HΓ, HΦ, HR, hRd, hSph,
    ⟨ξm, hξm0, hmax, hPs_eq⟩, fun hFrameLoc => ?_⟩
  exact pinmodesv4_ordinary_at ha ha400 hν1 hν2 hν0 hρ0 hρ1 hCfr hKc0.le hKr0 hCp0 hCb0
    hC𝒦0 hcD0 hAc0 hBc0 hCcol0 hC0 hPs0 hC₁_def hcN_def hcD_def hC𝒦_def hAc_def hBc_def hCcol_def
    hD_def hC_def Pr Pr2 Pr3 Pr4 Pr5 hPE hPμ hPF hPE2 hPμ2 hPF2 hPE3 hPμ3 hPF3 hPE4 hPμ4 hPE5
    hPμ5 hPF5 hPμI.1 hμa HΓ HΦ HR hRd hSph HΓ2 HΦ2 HΓ3 HΦ3 HΓ4 HΦ4 HΦ5 hcn Hcom hPf hLowInv
    (fun b hb => by
      obtain ⟨-, -, h1, -, h2, -⟩ := hFL_pt b hb
      rw [hPs3_eq'] at h1 h2; exact ⟨h1, h2⟩)
    (fun z hz0 hzn => (hPock_pt z hz0 hzn).1)
    (fun z hzn h η hη => by rw [← hPs5_eq'] at hη ⊢; exact hBurn_pt z hzn h η hη)
    hgauss hFrameLoc

end PinModesOrdinary

end ThermoBlowup.Wave2
