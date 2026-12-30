/-
Copyright (c) 2026. All rights reserved.

# The common-weight high-frequency inverse (Lemma `highv4:inverse`) for the realized `𝓛`

For the coupled operator `𝓛(u, v) = (Tu + M_βv, 𝒜₁v + M_γu + M_ρv)` on the product of the Hermite
domains (`coupledOp`, `CoupledOp.lean`), with `T = Λ𝒜₁ + M_V` the common-weight fuel realization,
we prove the high-frequency inverse of Lemma `highv4:inverse` with the actual operator:

* the thermal form is real: `⟨v, -𝒜₁v⟩ = D(v)` (`inner_neg_ouGen_self`);
* the imaginary part of the fuel form is at most `¾` of its coercive part,
  `|Im⟨u, -Tu⟩| ≤ ¾(νD(u) + (1 - ν)(a/2)‖B‖²)` (`commonOp_imag_le`);
* the rotated coercive estimate: for `z = σ + iτ`, `R = |τ| ≥ 4(K_V + a/4 + 2K_B)`,
  `|σ| ≤ R/4`, every `w = (u, v)` in the domain satisfies
  `(R/2)(‖u‖² + ‖v‖²) + ¼(νD(u) + (1 - ν)(a/2)‖B‖²) + D(v) ≤ 2(‖u‖‖g₁‖ + ‖v‖‖g₂‖)` with
  `g = (z - 𝓛)w` (`coupled_high_apriori`);
* consequently `z` is not an eigenvalue, `z - 𝓛` is invertible, `‖R(z)‖ ≤ 8/R`, and the derivative
  energies of both components are `≤ C‖g‖²/R` (`coupled_high_inverse`).

The paper obtains the inverse from the complex Lax–Milgram theorem on the form domain; here the
compact resolvent of the realization (the Fredholm alternative `coupledOp_bijective_iff`) gives the
inverse once the coercive estimate excludes eigenvalues, and the form identities hold with the
actual operator on its domain.
-/
import ThermoBlowup.FixedDomain
import ThermoBlowup.HalfLineSobolev

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

/-! ### The rotation inequality -/

/-- **The rotated coercivity, abstract form** (Lemma `highv4:inverse`): if
`Z = zS + A + D - C` with `Re A ≥ Q - K_VS`, `|Im A| ≤ ¾Q`, `|Re C|, |Im C| ≤ K_BS`, and
`R = |Im z| ≥ 4(K_V + 2K_B)`, `|Re z| ≤ R/4`, then `(R/2)S + Q/4 + D ≤ |Re Z| + |Im Z|`. -/
theorem high_rotation {zr zi S Ar Ai Dv Cr Ci Q KV KB Zr Zi : ℝ}
    (hZr : Zr = zr * S + Ar + Dv - Cr) (hZi : Zi = zi * S + Ai - Ci)
    (hAr : Q - KV * S ≤ Ar) (hAi : |Ai| ≤ 3 / 4 * Q) (hCr : |Cr| ≤ KB * S) (hCi : |Ci| ≤ KB * S)
    (hS : 0 ≤ S) (hR : 4 * (KV + 2 * KB) ≤ |zi|) (hσ : |zr| ≤ |zi| / 4) :
    |zi| / 2 * S + Q / 4 + Dv ≤ |Zr| + |Zi| := by
  have h1 := (abs_le.mp hAi).1
  have h2 := (abs_le.mp hAi).2
  have h3 := (abs_le.mp hCr).2
  have h4 := (abs_le.mp hCi).1
  have h5 := (abs_le.mp hCi).2
  have h6 := (abs_le.mp hσ).1
  have hRS : 4 * (KV + 2 * KB) * S ≤ |zi| * S := mul_le_mul_of_nonneg_right hR hS
  have hσS : -(|zi| / 4) * S ≤ zr * S := mul_le_mul_of_nonneg_right h6 hS
  have hZr' := le_abs_self Zr
  rcases le_total 0 zi with hz | hz
  · rw [abs_of_nonneg hz] at hRS hσS ⊢
    have hZi' := le_abs_self Zi
    nlinarith
  · rw [abs_of_nonpos hz] at hRS hσS ⊢
    have hZi' := neg_abs_le Zi
    nlinarith

/-! ### The form of the thermal generator -/

section Forms

variable {a : ℝ}

/-- **The thermal form is real**: `⟨v, -𝒜₁v⟩ = D(v) = ∑2an|cₙ|²` on `D(𝒜₁)`. -/
theorem inner_neg_ouGen_self (ha : 0 < a) (v : ouDomain ha) :
    inner ℂ (v : Lp ℂ 2 (ouMeasure a)) (-(ouGen ha v)) =
      ((formNormSq ha (v : Lp ℂ 2 (ouMeasure a)) : ℝ) : ℂ) := by
  rw [inner_eq_tsum_repr ha, formNormSq]
  have e : ∀ n : ℕ, conj (((hermiteBasis ha).repr (v : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n) *
      ((hermiteBasis ha).repr (-(ouGen ha v)) : ℕ → ℂ) n =
      ((2 * a * n * ‖((hermiteBasis ha).repr (v : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [map_neg, lp.coeFn_neg, Pi.neg_apply, repr_ouGen, neg_neg, ← mul_assoc,
      mul_comm (conj _), mul_assoc, Complex.conj_mul']
    push_cast; ring
  rw [tsum_congr e, ← Complex.ofReal_tsum]

/-- **The imaginary part of the fuel form is at most `¾` of its coercive part**:
`|Im⟨u, -Tu⟩| ≤ ¾(νD(u) + (1 - ν)(a/2)‖B‖²)` for `ν ∈ [1/2, 1]` (from
`(Im)² ≤ (1 - ν)²a‖B‖²D ≤ 2XY ≤ (X + Y)²/2`, `X = νD`, `Y = (1 - ν)(a/2)‖B‖²`). -/
theorem commonOp_imag_le (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (u : ouDomain ha) :
    |(inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).im| ≤
      3 / 4 * (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) := by
  have h := commonOp_imag (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) u
  set I := (inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).im
  set D := formD2 u
  set B2 := ‖seqB u‖ ^ 2
  have hD : 0 ≤ D := formD2_nonneg u
  have hB : 0 ≤ B2 := sq_nonneg _
  have hν0 : 0 < ν := by linarith
  set X := ν * D
  set Y := (1 - ν) * (a / 2) * B2
  have hX : 0 ≤ X := mul_nonneg hν0.le hD
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB
  -- `(1 - ν)²a·B2·D = 2(1 - ν)/ν·XY ≤ 2XY`
  have e1 : ((1 - ν) * a) ^ 2 * (B2 / a) * D = 2 * (1 - ν) * Y * D := by
    simp only [Y]; field_simp
  have hXY : 2 * (1 - ν) * Y * D ≤ 2 * X * Y := by
    have : (1 - ν) * D ≤ ν * D := mul_le_mul_of_nonneg_right (by linarith) hD
    nlinarith
  have hI2 : I ^ 2 ≤ (3 / 4 * (X + Y)) ^ 2 := by
    have := h.trans (le_of_eq e1)
    nlinarith [sq_nonneg (X - Y)]
  have hQ : 0 ≤ 3 / 4 * (X + Y) := by positivity
  exact abs_le_of_sq_le_sq' hI2 hQ |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)

end Forms

/-! ### The coercive estimate for the coupled operator -/

section Coupled

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma formNormSq_nonneg' (ha : 0 < a) (u : 𝓗) : 0 ≤ formNormSq ha u :=
  tsum_nonneg fun n => by have := ha.le; positivity

lemma inner_self_ofReal (x : 𝓗) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

lemma norm_inner_mult_le (M : Mult) (x y : 𝓗) :
    ‖inner ℂ x (M.op y)‖ ≤ M.K * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x (M.op y)
  have h2 := (M.op : 𝓗 →L[ℂ] 𝓗).le_opNorm y
  have h3 := M.norm_op_le (μ := ouMeasure a)
  have h4 : ‖(M.op : 𝓗 →L[ℂ] 𝓗)‖ * ‖y‖ ≤ M.K * ‖y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have h5 : ‖x‖ * (M.K * ‖y‖) ≤ M.K * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    nlinarith [M.K0, sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
  calc ‖inner ℂ x (M.op y)‖ ≤ ‖x‖ * ‖M.op y‖ := h1
    _ ≤ ‖x‖ * (M.K * ‖y‖) := mul_le_mul_of_nonneg_left (h2.trans h4) (norm_nonneg _)
    _ ≤ _ := h5

/-- **Lemma `highv4:inverse`, the rotated coercive estimate with the actual operator.** For
`z = σ + iτ` with `R = |τ| ≥ 4(K_V + a/4 + 2(K_β + K_γ + K_ρ))` and `|σ| ≤ R/4`, every `(u, v)` in
the product Hermite domain satisfies, with `g₁ = zu - Tu - M_βv`, `g₂ = zv - 𝒜₁v - M_γu - M_ρv`,
`(R/2)(‖u‖² + ‖v‖²) + ¼(νD(u) + (1 - ν)(a/2)‖B‖²) + D(v) ≤ 2(‖u‖‖g₁‖ + ‖v‖‖g₂‖)`. -/
theorem coupled_high_apriori_comp (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {z : ℂ} (hR : 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |z.im|)
    (hσ : |z.re| ≤ |z.im| / 4) (u v : ouDomain ha) :
    |z.im| / 2 * (‖(u : 𝓗)‖ ^ 2 + ‖(v : 𝓗)‖ ^ 2) +
        (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 + formNormSq ha (v : 𝓗) ≤
      2 * (‖(u : 𝓗)‖ * ‖z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u -
          β.op (v : 𝓗)‖ +
        ‖(v : 𝓗)‖ * ‖z • (v : 𝓗) - ouGen ha v - γ.op (u : 𝓗) - ρ.op (v : 𝓗)‖) := by
  set T := commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u with hT
  set g₁ := z • (u : 𝓗) - T - β.op (v : 𝓗) with hg₁
  set g₂ := z • (v : 𝓗) - ouGen ha v - γ.op (u : 𝓗) - ρ.op (v : 𝓗) with hg₂
  set S : ℝ := ‖(u : 𝓗)‖ ^ 2 + ‖(v : 𝓗)‖ ^ 2 with hS
  set Au := inner ℂ (u : 𝓗) (-T) with hAu
  set Dv := formNormSq ha (v : 𝓗) with hDv
  set Cp := inner ℂ (u : 𝓗) (β.op (v : 𝓗)) + inner ℂ (v : 𝓗) (γ.op (u : 𝓗)) +
    inner ℂ (v : 𝓗) (ρ.op (v : 𝓗)) with hCp
  set Q := ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 with hQ
  set Z := inner ℂ (u : 𝓗) g₁ + inner ℂ (v : 𝓗) g₂ with hZ
  have hS0 : 0 ≤ S := by positivity
  -- the identity `Z = zS + A_u + D_v - C`
  have hthermal := inner_neg_ouGen_self ha v
  have hZe : Z = z * (S : ℂ) + Au + (Dv : ℂ) - Cp := by
    have e1 : inner ℂ (u : 𝓗) g₁ = z * ((‖(u : 𝓗)‖ ^ 2 : ℝ) : ℂ) + Au -
        inner ℂ (u : 𝓗) (β.op (v : 𝓗)) := by
      rw [hg₁, inner_sub_right, inner_sub_right, inner_smul_right, inner_self_ofReal, hAu,
        inner_neg_right]
      ring
    have e2 : inner ℂ (v : 𝓗) g₂ = z * ((‖(v : 𝓗)‖ ^ 2 : ℝ) : ℂ) + (Dv : ℂ) -
        inner ℂ (v : 𝓗) (γ.op (u : 𝓗)) - inner ℂ (v : 𝓗) (ρ.op (v : 𝓗)) := by
      rw [hg₂, inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right,
        inner_self_ofReal, hDv, ← hthermal, inner_neg_right]
      ring
    rw [hZ, e1, e2, hCp, hS]; push_cast; ring
  have hZr : Z.re = z.re * S + Au.re + Dv - Cp.re := by
    rw [hZe]; simp [Complex.mul_re]
  have hZi : Z.im = z.im * S + Au.im - Cp.im := by
    rw [hZe]; simp [Complex.mul_im]
  -- the real part of the fuel form
  have hAr : Q - (Vm.K + a / 4) * S ≤ Au.re := by
    have hf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := Vm.meas) (hK0 := Vm.K0)
      (hK := Vm.bound) ha (μ := 0) u
    have hM := re_inner_mulOp_le Vm.f Vm.meas Vm.K0 Vm.bound (c := Vm.K)
      (fun x => (le_abs_self _).trans (Vm.bound x)) (u : 𝓗)
    rw [hAu, hT, hf]
    have ha0 : a ≠ 0 := ha.ne'
    have e : (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) = (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 := by
      field_simp
    rw [e, hQ]
    have hu2 : ‖(u : 𝓗)‖ ^ 2 ≤ S := by rw [hS]; linarith [sq_nonneg ‖(v : 𝓗)‖]
    have hK : 0 ≤ Vm.K + a / 4 := by linarith [Vm.K0]
    have h1 : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
    have h2 : (Vm.K + a / 4) * ‖(u : 𝓗)‖ ^ 2 ≤ (Vm.K + a / 4) * S :=
      mul_le_mul_of_nonneg_left hu2 hK
    have h3 : (1 - ν) * a / 2 * ‖(u : 𝓗)‖ ^ 2 ≤ a / 4 * ‖(u : 𝓗)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    nlinarith
  have hAi : |Au.im| ≤ 3 / 4 * Q :=
    commonOp_imag_le ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u
  -- the coupling
  have hC : ‖Cp‖ ≤ (β.K + γ.K + ρ.K) * S := by
    have c1 := norm_inner_mult_le β (u : 𝓗) (v : 𝓗)
    have c2 := norm_inner_mult_le γ (v : 𝓗) (u : 𝓗)
    have c3 := norm_inner_mult_le ρ (v : 𝓗) (v : 𝓗)
    have c3' : ρ.K * (‖(v : 𝓗)‖ ^ 2 + ‖(v : 𝓗)‖ ^ 2) / 2 ≤ ρ.K * S := by
      have h := mul_nonneg ρ.K0 (sq_nonneg ‖(u : 𝓗)‖)
      rw [hS]; linarith only [h]
    calc ‖Cp‖ ≤ ‖inner ℂ (u : 𝓗) (β.op (v : 𝓗))‖ + ‖inner ℂ (v : 𝓗) (γ.op (u : 𝓗))‖ +
          ‖inner ℂ (v : 𝓗) (ρ.op (v : 𝓗))‖ := norm_add₃_le
      _ ≤ β.K * S / 2 + γ.K * S / 2 + ρ.K * S := by
          refine add_le_add (add_le_add (c1.trans (le_of_eq ?_)) (c2.trans (le_of_eq ?_)))
            (c3.trans c3') <;> rw [hS] <;> ring
      _ ≤ (β.K + γ.K + ρ.K) * S := by
          have h := mul_nonneg (add_nonneg β.K0 γ.K0) hS0
          linarith only [h]
  -- the rotation
  have hCr : |Cp.re| ≤ (β.K + γ.K + ρ.K) * S := (Complex.abs_re_le_norm _).trans hC
  have hCi : |Cp.im| ≤ (β.K + γ.K + ρ.K) * S := (Complex.abs_im_le_norm _).trans hC
  have hrot := high_rotation hZr hZi hAr hAi hCr hCi hS0 (by linarith only [hR]) hσ
  -- `|Re Z| + |Im Z| ≤ 2‖Z‖ ≤ 2(‖u‖‖g₁‖ + ‖v‖‖g₂‖)`
  have hZn : ‖Z‖ ≤ ‖(u : 𝓗)‖ * ‖g₁‖ + ‖(v : 𝓗)‖ * ‖g₂‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  have hri : |Z.re| + |Z.im| ≤ 2 * ‖Z‖ := by
    linarith only [Complex.abs_re_le_norm Z, Complex.abs_im_le_norm Z]
  linarith only [hrot, hri, hZn]

/-- **The coercive estimate in the product norm**: for `w` in the domain and `z` in the high
sector, `(R/2)‖w‖² + (ν/4)D(w₁) + D(w₂) ≤ 4‖w‖‖(z - 𝓛)w‖`. -/
theorem coupled_high_bound (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) {z : ℂ} (hR : 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |z.im|)
    (hσ : |z.re| ≤ |z.im| / 4) (w : (ouDomain ha).prod (ouDomain ha)) :
    |z.im| / 2 * ‖(w : 𝓗 × 𝓗)‖ ^ 2 + ν / 4 * formNormSq ha (w : 𝓗 × 𝓗).1 +
        formNormSq ha (w : 𝓗 × 𝓗).2 ≤
      4 * ‖(w : 𝓗 × 𝓗)‖ * ‖z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w‖ := by
  set u : ouDomain ha := ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩ with hu
  set v : ouDomain ha := ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ with hv
  have h := coupled_high_apriori_comp ha hν1 hν2 Vm β γ ρ hR hσ u v
  set g := z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w with hg
  have hg1 : g.1 = z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u -
      β.op (v : 𝓗) := by
    rw [hg, Prod.fst_sub, Prod.smul_fst, coupledOp, blockOp, Prod.fst_add, couplingOp_apply]
    simp only [hu, hv]; abel
  have hg2 : g.2 = z • (v : 𝓗) - ouGen ha v - γ.op (u : 𝓗) - ρ.op (v : 𝓗) := by
    rw [hg, Prod.snd_sub, Prod.smul_snd, coupledOp, blockOp, Prod.snd_add, couplingOp_apply]
    simp only [hu, hv]; abel
  rw [← hg1, ← hg2] at h
  have hu' : ((u : 𝓗)) = (w : 𝓗 × 𝓗).1 := rfl
  have hv' : ((v : 𝓗)) = (w : 𝓗 × 𝓗).2 := rfl
  rw [hu', hv'] at h
  have hn1 : ‖(w : 𝓗 × 𝓗).1‖ ≤ ‖(w : 𝓗 × 𝓗)‖ := norm_fst_le _
  have hn2 : ‖(w : 𝓗 × 𝓗).2‖ ≤ ‖(w : 𝓗 × 𝓗)‖ := norm_snd_le _
  have hm1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le _
  have hm2 : ‖g.2‖ ≤ ‖g‖ := norm_snd_le _
  have hsq : ‖(w : 𝓗 × 𝓗)‖ ^ 2 ≤ ‖(w : 𝓗 × 𝓗).1‖ ^ 2 + ‖(w : 𝓗 × 𝓗).2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖(w : 𝓗 × 𝓗).1‖ ‖(w : 𝓗 × 𝓗).2‖ with h' | h'
    · rw [max_eq_right h']; linarith [sq_nonneg ‖(w : 𝓗 × 𝓗).1‖]
    · rw [max_eq_left h']; linarith [sq_nonneg ‖(w : 𝓗 × 𝓗).2‖]
  have hX : ‖(w : 𝓗 × 𝓗).1‖ * ‖g.1‖ + ‖(w : 𝓗 × 𝓗).2‖ * ‖g.2‖ ≤
      2 * ‖(w : 𝓗 × 𝓗)‖ * ‖g‖ := by
    have e1 := mul_le_mul hn1 hm1 (norm_nonneg _) (norm_nonneg _)
    have e2 := mul_le_mul hn2 hm2 (norm_nonneg _) (norm_nonneg _)
    linarith only [e1, e2]
  have hQ : ν / 4 * formD2 u ≤ (ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2) / 4 := by
    have : 0 ≤ (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith only [this]
  have hD : formD2 u = formNormSq ha (w : 𝓗 × 𝓗).1 := rfl
  rw [hD] at hQ h
  have hR0 : 0 ≤ |z.im| := abs_nonneg _
  have hS : |z.im| / 2 * ‖(w : 𝓗 × 𝓗)‖ ^ 2 ≤
      |z.im| / 2 * (‖(w : 𝓗 × 𝓗).1‖ ^ 2 + ‖(w : 𝓗 × 𝓗).2‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (by linarith only [hR0])
  linarith only [h, hX, hQ, hS]

/-- **Lemma `highv4:inverse` for the realized coupled operator `𝓛`** (equations
`highv4:sector`, `highv4:energy`): for `z = σ + iτ` with `R = |τ| ≥ 4(K_V + a/4 + 2(K_β + K_γ + K_ρ))`
and `|σ| ≤ R/4`, `z` is not an eigenvalue of `𝓛`, so `z - 𝓛` is invertible with
`‖R(z)‖ ≤ 8/R`; the derivative energies of the two components of `R(z)g` are at most
`256‖g‖²/R` and `32‖g‖²/R` (`D(u) = ∫m|û'|²`, `ouRepD_L2`). -/
theorem coupled_high_bounds (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {z : ℂ} (hR : 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |z.im|)
    (hσ : |z.re| ≤ |z.im| / 4) :
    z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) ∧ ‖R z‖ ≤ 8 / |z.im| ∧
      ∀ g : 𝓗 × 𝓗, formNormSq ha (R z g).1 ≤ 256 * ‖g‖ ^ 2 / |z.im| ∧
        formNormSq ha (R z g).2 ≤ 32 * ‖g‖ ^ 2 / |z.im| := by
  have hK : 0 < Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K) := by
    have := Vm.K0; have := β.K0; have := γ.K0; have := ρ.K0; linarith
  have hRpos : 0 < |z.im| := by linarith
  have hν0 : 0 < ν := by linarith
  -- `z` is not an eigenvalue
  have hne : z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) := by
    intro w hw
    have hb := coupled_high_bound ha hν1 hν2 Vm β γ ρ hR hσ w
    have e : z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w = 0 := by
      have : coupledOp ha hν1 hν2 Vm β γ ρ w = z • (w : 𝓗 × 𝓗) := hw
      rw [this, sub_self]
    rw [e, norm_zero, mul_zero] at hb
    have h1 : 0 ≤ ν / 4 * formNormSq ha (w : 𝓗 × 𝓗).1 :=
      mul_nonneg (by linarith) (formNormSq_nonneg' ha _)
    have h2 : 0 ≤ formNormSq ha (w : 𝓗 × 𝓗).2 := formNormSq_nonneg' ha _
    have h3 : |z.im| / 2 * ‖(w : 𝓗 × 𝓗)‖ ^ 2 ≤ 0 := by linarith only [hb, h1, h2]
    have h4 : ‖(w : 𝓗 × 𝓗)‖ ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos (by linarith : 0 < |z.im| / 2) hc
      linarith
    have h5 : ‖(w : 𝓗 × 𝓗)‖ = 0 := by nlinarith [norm_nonneg (w : 𝓗 × 𝓗)]
    exact norm_eq_zero.mp h5
  -- the bounds along `w = R(z)g`
  have hbd : ∀ g : 𝓗 × 𝓗, ‖R z g‖ ≤ 8 / |z.im| * ‖g‖ ∧
      formNormSq ha (R z g).1 ≤ 256 * ‖g‖ ^ 2 / |z.im| ∧
      formNormSq ha (R z g).2 ≤ 32 * ‖g‖ ^ 2 / |z.im| := by
    intro g
    set w : (ouDomain ha).prod (ouDomain ha) := ⟨R z g, H.mem z hne g⟩ with hw
    have hb := coupled_high_bound ha hν1 hν2 Vm β γ ρ hR hσ w
    have hgw : z • (w : 𝓗 × 𝓗) - coupledOp ha hν1 hν2 Vm β γ ρ w = g := H.right z hne g
    rw [hgw] at hb
    have hw' : (w : 𝓗 × 𝓗) = R z g := rfl
    rw [hw'] at hb
    have h1 : 0 ≤ ν / 4 * formNormSq ha (R z g).1 :=
      mul_nonneg (by linarith) (formNormSq_nonneg' ha _)
    have h2 : 0 ≤ formNormSq ha (R z g).2 := formNormSq_nonneg' ha _
    -- `‖w‖ ≤ (8/R)‖g‖`
    have hn : ‖R z g‖ ≤ 8 / |z.im| * ‖g‖ := by
      rcases (norm_nonneg (R z g)).eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · have h3 : |z.im| / 2 * ‖R z g‖ ^ 2 ≤ 4 * ‖R z g‖ * ‖g‖ := by linarith only [hb, h1, h2]
        have h4 : |z.im| / 2 * ‖R z g‖ ≤ 4 * ‖g‖ := by
          have e : |z.im| / 2 * ‖R z g‖ ^ 2 = (|z.im| / 2 * ‖R z g‖) * ‖R z g‖ := by ring
          rw [e] at h3
          have := le_of_mul_le_mul_right (by linarith only [h3] : (|z.im| / 2 * ‖R z g‖) * ‖R z g‖ ≤
            (4 * ‖g‖) * ‖R z g‖) hpos
          exact this
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
        linarith only [h4]
    have hE : ν / 4 * formNormSq ha (R z g).1 + formNormSq ha (R z g).2 ≤ 32 * ‖g‖ ^ 2 / |z.im| := by
      have h3 : 4 * ‖R z g‖ * ‖g‖ ≤ 4 * (8 / |z.im| * ‖g‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hn]) (norm_nonneg _)
      have h4 : 0 ≤ |z.im| / 2 * ‖R z g‖ ^ 2 := by positivity
      have e : 4 * (8 / |z.im| * ‖g‖) * ‖g‖ = 32 * ‖g‖ ^ 2 / |z.im| := by ring
      linarith only [hb, h3, h4, e]
    refine ⟨hn, ?_, by linarith only [hE, h1]⟩
    have h5 : ν / 4 * formNormSq ha (R z g).1 ≤ 32 * ‖g‖ ^ 2 / |z.im| := by linarith only [hE, h2]
    have h6 : 1 / 8 * formNormSq ha (R z g).1 ≤ ν / 4 * formNormSq ha (R z g).1 :=
      mul_le_mul_of_nonneg_right (by linarith) (formNormSq_nonneg' ha _)
    have e : 256 * ‖g‖ ^ 2 / |z.im| = 8 * (32 * ‖g‖ ^ 2 / |z.im|) := by ring
    rw [e]; linarith only [h5, h6]
  refine ⟨hne, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => (hbd g).1,
    fun g => ⟨(hbd g).2.1, (hbd g).2.2⟩⟩

/-- **Lemma `highv4:inverse` for the realized coupled operator `𝓛`**, existence form: the
resolvent of `𝓛` exists on the non-eigenvalues and satisfies the high-sector bounds. -/
theorem coupled_high_inverse (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult) :
    ∃ R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗),
      IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R ∧
      ∀ z : ℂ, 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |z.im| → |z.re| ≤ |z.im| / 4 →
        z ∈ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ) ∧ ‖R z‖ ≤ 8 / |z.im| ∧
        ∀ g : 𝓗 × 𝓗, formNormSq ha (R z g).1 ≤ 256 * ‖g‖ ^ 2 / |z.im| ∧
          formNormSq ha (R z g).2 ≤ 32 * ‖g‖ ^ 2 / |z.im| := by
  obtain ⟨R, H, -, -, -⟩ := coupled_resolvent ha hν1 hν2 Vm β γ ρ
  exact ⟨R, H, fun z hR hσ => coupled_high_bounds ha hν1 hν2 Vm β γ ρ H hR hσ⟩

end Coupled

/-! ### The conjugated form identity with the actual functions -/

section ConjForm

variable {a : ℝ}

/-- The pointwise algebra behind the conjugated identity: for `w' = p - (at/2)w` and
`ψ' = ‖w‖² + 2t⟨w, w'⟩`, `‖w'‖² = ‖p‖² - (a/2)ψ' + (a/2)‖w‖² - (a²/4)t²‖w‖²`. -/
lemma conj_pointwise (a t : ℝ) (w p : ℂ) :
    ‖p - ((a * t / 2 : ℝ) : ℂ) * w‖ ^ 2 =
      ‖p‖ ^ 2 - a / 2 * (‖w‖ ^ 2 + t * (2 * inner ℝ w (p - ((a * t / 2 : ℝ) : ℂ) * w))) +
        a / 2 * ‖w‖ ^ 2 - a ^ 2 / 4 * (t ^ 2 * ‖w‖ ^ 2) := by
  simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **The conjugated form identity** (`greenV4:scalar`, `highv4:inverse`): for `u ∈ D(A₁)` with
representative `ŷ` and `w = √m ŷ`,
`∫_0^∞|w'|² = ∫m|ŷ'|² + (a/2)∫m|ŷ|² - (a²/4)∫m x²|ŷ|²`, i.e.
`‖w'‖² = D(u) + (a/2)‖u‖² - (a/4)‖B‖²` (integration by parts of `(x|w|²)'`, whose boundary terms
vanish at `0` and at infinity). -/
theorem integral_conjRepD_sq_eq (ha : 0 < a) (u : ouDomain ha) :
    ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 =
      formNormSq ha u + a / 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 - a / 4 * ‖seqB u‖ ^ 2 := by
  set w := conjRep ha u with hwdef
  set w' := conjRepD ha u with hw'def
  set e : ℝ → ℂ := fun t => ((Real.exp (-(a * t ^ 2) / 4) : ℝ) : ℂ) with hedef
  set p : ℝ → ℂ := fun t => e t * ouRepD ha u t with hpdef
  have hw' : ∀ t, w' t = p t - ((a * t / 2 : ℝ) : ℂ) * w t := by
    intro t; simp only [hw'def, hwdef, hpdef, hedef, conjRepD, conjRep]; ring
  have hf := mem_formDomain_of_ouDomain ha u
  -- continuity on `[0, ∞)`
  have hrc : ContinuousOn (ouRep ha u) (Ici 0) := (ouRep_spec ha hf).1
  have hdc : ContinuousOn (ouRepD ha u) (Ici 0) := (ouRep_domain ha u).1
  have hec : Continuous e := by simp only [hedef]; fun_prop
  have hlin : Continuous (fun t : ℝ => ((a * t / 2 : ℝ) : ℂ)) := by fun_prop
  have hwc : ContinuousOn w (Ici 0) := hec.continuousOn.mul hrc
  have hw'c : ContinuousOn w' (Ici 0) :=
    hec.continuousOn.mul (hdc.sub (hlin.continuousOn.mul hrc))
  -- integrability on `(0, ∞)`
  have iw : IntegrableOn (fun t => ‖w t‖ ^ 2) (Ioi 0) := integrableOn_conjRep_sq ha u
  have iw' : IntegrableOn (fun t => ‖w' t‖ ^ 2) (Ioi 0) := integrableOn_conjRepD_sq ha u
  have ip : IntegrableOn (fun t => ‖p t‖ ^ 2) (Ioi 0) := by
    have hm := (ouRepD_L2 ha u).1
    have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (integrableOn_ouW_mul ha h).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hpdef, hedef]
    rw [norm_sqrtm_mul_sq]
  have it2 : IntegrableOn (fun t => t ^ 2 * ‖w t‖ ^ 2) (Ioi 0) := by
    have hm := (ouRep_moment_L2 ha u).1
    have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (integrableOn_ouW_mul ha h).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hwdef, conjRep]
    rw [norm_sqrtm_mul_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  -- `ψ = t‖w‖²` and its derivative
  set ψ' : ℝ → ℝ := fun t => ‖w t‖ ^ 2 + t * (2 * inner ℝ (w t) (w' t)) with hψ'def
  have hψd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => t * ‖w t‖ ^ 2) (ψ' t) t := by
    intro t ht
    have h := (hasDerivAt_id t).mul ((hasDerivAt_conjRep ha u (mem_Ioi.mp ht)).norm_sq)
    simp only [id, one_mul] at h
    exact h
  have hbd : ∀ t, |t * (2 * inner ℝ (w t) (w' t))| ≤ t ^ 2 * ‖w t‖ ^ 2 + ‖w' t‖ ^ 2 := by
    intro t
    have h1 := abs_real_inner_le_norm (w t) (w' t)
    rw [abs_mul, abs_mul, abs_two]
    have h2 : |t| * (2 * (‖w t‖ * ‖w' t‖)) ≤ t ^ 2 * ‖w t‖ ^ 2 + ‖w' t‖ ^ 2 := by
      nlinarith [sq_nonneg (|t| * ‖w t‖ - ‖w' t‖), sq_abs t, abs_nonneg t]
    calc |t| * (2 * |inner ℝ (w t) (w' t)|) ≤ |t| * (2 * (‖w t‖ * ‖w' t‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ _ := h2
  have hψ'c : ContinuousOn ψ' (Ioi 0) := by
    have h1 : ContinuousOn w (Ioi 0) := hwc.mono Ioi_subset_Ici_self
    have h2 : ContinuousOn w' (Ioi 0) := hw'c.mono Ioi_subset_Ici_self
    exact (h1.norm.pow 2).add (continuousOn_id.mul (continuousOn_const.mul (h1.inner h2)))
  have iψ' : IntegrableOn ψ' (Ioi 0) := by
    refine Integrable.mono' ((iw.add it2).add iw') (hψ'c.aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    have h := hbd t
    have h0 : 0 ≤ ‖w t‖ ^ 2 := sq_nonneg _
    simp only [hψ'def, Pi.add_apply]
    calc |‖w t‖ ^ 2 + t * (2 * inner ℝ (w t) (w' t))| ≤
          |‖w t‖ ^ 2| + |t * (2 * inner ℝ (w t) (w' t))| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg h0]; linarith
  have hψc : ContinuousOn (fun t => t * ‖w t‖ ^ 2) (Ici 0) := continuousOn_id.mul (hwc.norm.pow 2)
  have iψ : IntegrableOn (fun t => t * ‖w t‖ ^ 2) (Ioi 0) := by
    refine Integrable.mono' (iw.add it2)
      ((hψc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    have h0 : 0 ≤ ‖w t‖ ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (t - 1)]
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hψd iψ' iψ
  have hcont : ContinuousWithinAt (fun t => t * ‖w t‖ ^ 2) (Ici 0) 0 := hψc 0 self_mem_Ici
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hψd iψ' hlim
  simp only [zero_mul, sub_zero] at hftc
  -- the pointwise identity and integration
  have hpt : ∀ t, ‖w' t‖ ^ 2 = ‖p t‖ ^ 2 - a / 2 * ψ' t + a / 2 * ‖w t‖ ^ 2 -
      a ^ 2 / 4 * (t ^ 2 * ‖w t‖ ^ 2) := by
    intro t
    simp only [hψ'def]
    rw [hw' t]
    exact conj_pointwise a t (w t) (p t)
  have hI : ∫ t in Ioi 0, ‖w' t‖ ^ 2 = (∫ t in Ioi 0, ‖p t‖ ^ 2) - a / 2 * (∫ t in Ioi 0, ψ' t) +
      a / 2 * (∫ t in Ioi 0, ‖w t‖ ^ 2) - a ^ 2 / 4 * ∫ t in Ioi 0, t ^ 2 * ‖w t‖ ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)]
    have j1 : IntegrableOn (fun t => ‖p t‖ ^ 2 - a / 2 * ψ' t) (Ioi 0) := ip.sub (iψ'.const_mul _)
    have j2 : IntegrableOn (fun t => ‖p t‖ ^ 2 - a / 2 * ψ' t + a / 2 * ‖w t‖ ^ 2) (Ioi 0) :=
      j1.add (iw.const_mul _)
    rw [integral_sub j2 (it2.const_mul _), integral_add j1 (iw.const_mul _),
      integral_sub ip (iψ'.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
  -- the three integrals
  have hP : ∫ t in Ioi 0, ‖p t‖ ^ 2 = formNormSq ha u := by
    rw [← (ouRepD_L2 ha u).2, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hpdef, hedef]
    rw [norm_sqrtm_mul_sq]
  have hW : ∫ t in Ioi 0, ‖w t‖ ^ 2 = ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep ha hf, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hwdef, conjRep]
    rw [norm_sqrtm_mul_sq]
  have hM : ∫ t in Ioi 0, t ^ 2 * ‖w t‖ ^ 2 = ‖seqB u‖ ^ 2 / a := by
    rw [← (ouRep_moment_L2 ha u).2, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hwdef, conjRep]
    rw [norm_sqrtm_mul_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hI, hP, hftc, hW, hM]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- **The conjugated energy is controlled by the form**: `‖w'‖² ≤ D(u) + (a/2)‖u‖²`. -/
theorem integral_conjRepD_sq_le (ha : 0 < a) (u : ouDomain ha) :
    ∫ t in Ioi 0, ‖conjRepD ha u t‖ ^ 2 ≤
      formNormSq ha u + a / 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
  rw [integral_conjRepD_sq_eq ha u]
  have : 0 ≤ a / 4 * ‖seqB u‖ ^ 2 := by positivity
  linarith

/-- **The pointwise bound of the representative by the form** (`highv4:mixed`, the half-line
Sobolev step): for `x ≥ 0`, `|√m ŷ(x)|⁴ ≤ 4‖u‖²(D(u) + (a/2)‖u‖²)`. -/
theorem conjRep_pow_four_le (ha : 0 < a) (u : ouDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha u x‖ ^ 4 ≤ 4 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 *
      (formNormSq ha u + a / 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2) :=
  (conjRep_sobolev ha u hx).1.trans
    (mul_le_mul_of_nonneg_left (integral_conjRepD_sq_le ha u) (by positivity))

end ConjForm

/-! ### The mixed bound -/

section Mixed

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Lemma `highv4:inverse`, equation `highv4:mixed`, with the actual functions**: in the high
sector, the conjugated representatives `√m ŷ` of both components of `R(z)g` satisfy
`|√m ŷ(x)|⁴ ≤ 73728‖g‖⁴/R³` at every `x ≥ 0`; so on any interval where `m ≥ m₀`,
`sup|ŷ| ≤ m₀^{-1/2}·(73728)^{1/4}R^{-3/4}‖g‖`. -/
theorem coupled_high_mixed (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {z : ℂ} (hR : 4 * (Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K)) ≤ |z.im|)
    (hσ : |z.re| ≤ |z.im| / 4) (g : 𝓗 × 𝓗) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (R z g).1 x‖ ^ 4 ≤ 73728 * ‖g‖ ^ 4 / |z.im| ^ 3 ∧
      ‖conjRep ha (R z g).2 x‖ ^ 4 ≤ 73728 * ‖g‖ ^ 4 / |z.im| ^ 3 := by
  obtain ⟨hne, hn, hD⟩ := coupled_high_bounds ha hν1 hν2 Vm β γ ρ H hR hσ
  have hK : 0 < Vm.K + a / 4 + 2 * (β.K + γ.K + ρ.K) := by
    have := Vm.K0; have := β.K0; have := γ.K0; have := ρ.K0; linarith
  have hRpos : 0 < |z.im| := by linarith
  have haR : a ≤ |z.im| := by
    have := Vm.K0; have := β.K0; have := γ.K0; have := ρ.K0; linarith
  have hmem := H.mem z hne g
  set u : ouDomain ha := ⟨(R z g).1, (Submodule.mem_prod.mp hmem).1⟩
  set v : ouDomain ha := ⟨(R z g).2, (Submodule.mem_prod.mp hmem).2⟩
  have hng : ‖R z g‖ ≤ 8 / |z.im| * ‖g‖ := by
    have := (R z).le_opNorm g
    exact this.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hn1 : ‖(R z g).1‖ ≤ 8 / |z.im| * ‖g‖ := (norm_fst_le _).trans hng
  have hn2 : ‖(R z g).2‖ ≤ 8 / |z.im| * ‖g‖ := (norm_snd_le _).trans hng
  -- the common estimate for a component with energy `≤ 256‖g‖²/R`
  have key : ∀ y : ouDomain ha, ‖(y : 𝓗)‖ ≤ 8 / |z.im| * ‖g‖ →
      formNormSq ha (y : 𝓗) ≤ 256 * ‖g‖ ^ 2 / |z.im| →
      ‖conjRep ha (y : 𝓗) x‖ ^ 4 ≤ 73728 * ‖g‖ ^ 4 / |z.im| ^ 3 := by
    intro y hy hyD
    have h := conjRep_pow_four_le ha y hx
    have hy2 : ‖(y : 𝓗)‖ ^ 2 ≤ 64 * ‖g‖ ^ 2 / |z.im| ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hy 2
      calc ‖(y : 𝓗)‖ ^ 2 ≤ (8 / |z.im| * ‖g‖) ^ 2 := this
        _ = 64 * ‖g‖ ^ 2 / |z.im| ^ 2 := by field_simp; ring
    have hE : formNormSq ha (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2 ≤ 288 * ‖g‖ ^ 2 / |z.im| := by
      have h1 : a / 2 * ‖(y : 𝓗)‖ ^ 2 ≤ a / 2 * (64 * ‖g‖ ^ 2 / |z.im| ^ 2) :=
        mul_le_mul_of_nonneg_left hy2 (by linarith)
      have h2 : a / 2 * (64 * ‖g‖ ^ 2 / |z.im| ^ 2) ≤ 32 * ‖g‖ ^ 2 / |z.im| := by
        rw [show a / 2 * (64 * ‖g‖ ^ 2 / |z.im| ^ 2) = (32 * ‖g‖ ^ 2 / |z.im|) * (a / |z.im|) by
          field_simp; ring]
        have : a / |z.im| ≤ 1 := (div_le_one hRpos).mpr haR
        have h0 : 0 ≤ 32 * ‖g‖ ^ 2 / |z.im| := by positivity
        nlinarith
      calc formNormSq ha (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2 ≤
          256 * ‖g‖ ^ 2 / |z.im| + 32 * ‖g‖ ^ 2 / |z.im| := add_le_add hyD (h1.trans h2)
        _ = 288 * ‖g‖ ^ 2 / |z.im| := by ring
    have hE0 : 0 ≤ formNormSq ha (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2 := by
      have := formNormSq_nonneg' ha (y : 𝓗); positivity
    calc ‖conjRep ha (y : 𝓗) x‖ ^ 4 ≤ 4 * ‖(y : 𝓗)‖ ^ 2 *
          (formNormSq ha (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2) := h
      _ ≤ 4 * (64 * ‖g‖ ^ 2 / |z.im| ^ 2) * (288 * ‖g‖ ^ 2 / |z.im|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy2 (by norm_num)) hE hE0 (by positivity)
      _ = 73728 * ‖g‖ ^ 4 / |z.im| ^ 3 := by field_simp; ring
  refine ⟨key u hn1 (hD g).1, key v hn2 ((hD g).2.trans ?_)⟩
  have : 0 ≤ ‖g‖ ^ 2 / |z.im| := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  linarith

end Mixed

end ThermoBlowup
