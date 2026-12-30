/-
Copyright (c) 2026. All rights reserved.

# The thermal point bounds in the pocket (`pocketv4:reduction`, Step 5 and the tails)

Near `z = 0` the global bound `‖Γ_z‖ ≤ 2/|z|` is too weak for the block estimate. The pole of the
thermal resolvent is split off, `Γ_w = P_t/w + R_t(w)` (`freeResolvent_split`), with
`P_t = h₀⟨h₀, ·⟩` the projection onto the constants:

* the regular part `ψ = R_t(w)F` solves `wψ - 𝒜ψ = F - P_tF`, has `‖ψ‖ ≤ ‖F - P_tF‖/a`, hence the
  point bound `√m|ψ| ≤ 3‖F - P_tF‖ ≤ 6‖F‖` uniformly in `w` (`therm_pole_split_point`);
* the residue contributes `|⟨h₀, F⟩| c(x)/|w|`, `c(x) = e^{-ax²/4}/h₀`; for a source supported in
  the inner strip `[x_c, x_Z]` the coefficient is `|⟨h₀, F⟩| ≤ h₀√(2Z/P)e^{-ax_c²/4}‖F‖`
  (`inner_b0_strip`), so on `x ≥ x_c` the residue is at most
  `h₀²√(2Z/P)e^{-ax_c²/2}‖F‖/|w|`, which is small on the pocket annulus `|w| ≳ a²/P`
  (`pocket_strip_point`). For arbitrary sources the residue is at most `h₀‖F‖/|w|`
  (`pocket_global_point`).
-/
import ThermoBlowup.RedTailsL1
import ThermoBlowup.KernelBracket

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal point bound from a norm bound** `√m|φ| ≤ (3/ρ)‖F‖` for `Re w ≥ -a/8`, given
`‖φ‖ ≤ 2‖F‖/(ρa)`, `0 < ρ ≤ 1`, `a ≥ 1` (no lower bound on `|w|`). -/
theorem therm_sup_rep_of_norm (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hNb : ‖(φ : 𝓗)‖ ≤ 2 * ‖F‖ / (ρ * a)) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 / ρ * ‖F‖ := by
  have hfm := therm_form_gen ha φ hφ hw
  have hconj : ‖conjRep ha (φ : 𝓗) x‖ =
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ := by
    unfold conjRep
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← hconj]
  have h4 := conjRep_pow_four_le_form ha (mem_formDomain_of_ouDomain ha φ) hx
  set N := ‖(φ : 𝓗)‖ with hN
  set F0 := ‖F‖ with hF0
  have hN0 : 0 ≤ N := norm_nonneg _
  have hF00 : 0 ≤ F0 := norm_nonneg _
  have hρa : 0 < ρ * a := mul_pos hρ ha
  have hNb' : N ≤ 2 * F0 / ρ := by
    refine hNb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    nlinarith
  have hb : ‖conjRep ha (φ : 𝓗) x‖ ^ 4 ≤ (3 / ρ * F0) ^ 4 := by
    refine h4.trans ?_
    have h1 : formNormSq ha (φ : 𝓗) + a / 2 * N ^ 2 ≤ N * F0 + 5 * a / 8 * N ^ 2 := by
      linarith
    have h2 : 4 * N ^ 2 * (formNormSq ha (φ : 𝓗) + a / 2 * N ^ 2) ≤
        4 * N ^ 2 * (N * F0 + 5 * a / 8 * N ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    have hNa : a * N ≤ 2 * F0 / ρ := by
      have := mul_le_mul_of_nonneg_left hNb ha.le
      calc a * N ≤ a * (2 * F0 / (ρ * a)) := this
        _ = 2 * F0 / ρ := by field_simp
    have k1 : 4 * N ^ 2 * (N * F0) ≤ 32 * F0 ^ 4 / ρ ^ 3 := by
      have : N ^ 3 ≤ (2 * F0 / ρ) ^ 3 := pow_le_pow_left₀ hN0 hNb' 3
      calc 4 * N ^ 2 * (N * F0) = 4 * N ^ 3 * F0 := by ring
        _ ≤ 4 * (2 * F0 / ρ) ^ 3 * F0 := by gcongr
        _ = 32 * F0 ^ 4 / ρ ^ 3 := by field_simp; ring
    have k2 : 4 * N ^ 2 * (5 * a / 8 * N ^ 2) ≤ 40 * F0 ^ 4 / ρ ^ 4 := by
      have hN3 : N ^ 3 ≤ (2 * F0 / ρ) ^ 3 := pow_le_pow_left₀ hN0 hNb' 3
      calc 4 * N ^ 2 * (5 * a / 8 * N ^ 2) = 5 / 2 * (a * N) * N ^ 3 := by ring
        _ ≤ 5 / 2 * (2 * F0 / ρ) * (2 * F0 / ρ) ^ 3 := by gcongr
        _ = 40 * F0 ^ 4 / ρ ^ 4 := by field_simp; ring
    have k3 : 32 * F0 ^ 4 / ρ ^ 3 ≤ 32 * F0 ^ 4 / ρ ^ 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc ρ ^ 4 = ρ ^ 3 * ρ := by ring
        _ ≤ ρ ^ 3 * 1 := by gcongr
        _ = ρ ^ 3 := by ring
    calc 4 * N ^ 2 * (N * F0 + 5 * a / 8 * N ^ 2)
        = 4 * N ^ 2 * (N * F0) + 4 * N ^ 2 * (5 * a / 8 * N ^ 2) := by ring
      _ ≤ 32 * F0 ^ 4 / ρ ^ 4 + 40 * F0 ^ 4 / ρ ^ 4 := by linarith
      _ ≤ (3 / ρ * F0) ^ 4 := by
          have e : (3 / ρ * F0) ^ 4 = 81 * F0 ^ 4 / ρ ^ 4 := by field_simp; ring
          rw [e, ← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [pow_nonneg hF00 4]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp hb

/-- The ground state `h₀` as an element of the Hermite domain. -/
noncomputable def hZeroD (ha : 0 < a) : ouDomain ha := ⟨hermiteBasis ha 0, hermiteBasis_mem_ouDomain ha 0⟩

/-- The thermal generator kills the constants: `𝒜₁h₀ = 0`. -/
lemma ouGen_hZeroD (ha : 0 < a) : ouGenLin ha (hZeroD ha) = 0 := by
  show ouGen ha (hZeroD ha) = 0
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_ouGen, map_zero]
  show -((2 * a * n : ℂ) * ((hermiteBasis ha).repr (hermiteBasis ha 0) : ℕ → ℂ) n) = 0
  rw [HilbertBasis.repr_self, lp.single_apply]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Nat.pos_iff_ne_zero.mp h)]; simp

lemma repr_hZero_zero (ha : 0 < a) :
    ((hermiteBasis ha).repr (hermiteBasis ha 0) : ℕ → ℂ) 0 = 1 := by
  rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same]

/-- **The pole split of a thermal resolvent value**: if `wφ - 𝒜₁φ = F` with `Re w ≥ -a/8`,
`0 < |w| ≤ a/2`, then `φ = (⟨h₀, F⟩/w)h₀ + ψ` with `ψ` in the Hermite domain, `wψ - 𝒜₁ψ =
F - ⟨h₀, F⟩h₀` and `‖ψ‖ ≤ ‖F - ⟨h₀, F⟩h₀‖/a`. -/
theorem therm_pole_split (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hws : ‖w‖ ≤ a / 2) :
    ∃ ψ : ouDomain ha,
      (φ : 𝓗) = (w⁻¹ * ⟪hermiteBasis ha 0, F⟫_ℂ) • hermiteBasis ha 0 + (ψ : 𝓗) ∧
      w • (ψ : 𝓗) - ouGenLin ha ψ = F - ⟪hermiteBasis ha 0, F⟫_ℂ • hermiteBasis ha 0 ∧
      ‖(ψ : 𝓗)‖ ≤ ‖F - ⟪hermiteBasis ha 0, F⟫_ℂ • hermiteBasis ha 0‖ / a := by
  set c : ℂ := ⟪hermiteBasis ha 0, F⟫_ℂ with hcd
  set ψ : ouDomain ha := φ - (w⁻¹ * c) • hZeroD ha with hψd
  have hψc : (ψ : 𝓗) = (φ : 𝓗) - (w⁻¹ * c) • hermiteBasis ha 0 := by
    rw [hψd, Submodule.coe_sub, Submodule.coe_smul]; rfl
  have hψeq : w • (ψ : 𝓗) - ouGenLin ha ψ = F - c • hermiteBasis ha 0 := by
    have hg : ouGenLin ha ψ = ouGenLin ha φ := by
      rw [hψd, map_sub, map_smul, ouGen_hZeroD, smul_zero, sub_zero]
    rw [hg, hψc, ← hφ, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
    abel
  refine ⟨ψ, ?_, hψeq, ?_⟩
  · rw [hψc]; abel
  -- `ψ = Γ_w(F') = R_t(w)F'` since `P_tF' = 0`
  have h1 := resolvent_left_inverse ha hw hw0 ψ
  have hA : ouGen ha ψ = ouGenLin ha ψ := rfl
  rw [hA, hψeq, freeResolvent_split ha hw hw0 hws, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, thermProj_apply] at h1
  have hP0 : ((hermiteBasis ha).repr (F - c • hermiteBasis ha 0) : ℕ → ℂ) 0 = 0 := by
    rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      repr_hZero_zero, smul_eq_mul, mul_one, HilbertBasis.repr_apply_apply, ← hcd, sub_self]
  rw [hP0, zero_smul, smul_zero, zero_add] at h1
  rw [← h1, le_div_iff₀ ha]
  calc ‖thermReg ha w (F - c • hermiteBasis ha 0)‖ * a
      ≤ ‖thermReg ha w‖ * ‖F - c • hermiteBasis ha 0‖ * a :=
        mul_le_mul_of_nonneg_right ((thermReg ha w).le_opNorm _) ha.le
    _ ≤ 1 / a * ‖F - c • hermiteBasis ha 0‖ * a := by
        gcongr; exact norm_thermReg_le ha w
    _ = ‖F - c • hermiteBasis ha 0‖ := by field_simp

/-- **The pointwise pole split**: for `Re w ≥ -a/8`, `0 < |w| ≤ a/2`, `a ≥ 1`,
`√m(x)|φ(x)| ≤ 6‖F‖ + |⟨h₀, F⟩|c(x)/|w|` with `c(x) = e^{-ax²/4}/h₀`. -/
theorem therm_pole_split_point (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hws : ‖w‖ ≤ a / 2) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤
      6 * ‖F‖ + ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ * resWeight a x / ‖w‖ := by
  obtain ⟨ψ, hsplit, hψeq, hψn⟩ := therm_pole_split ha φ hφ hw hw0 hws
  set c : ℂ := ⟪hermiteBasis ha 0, F⟫_ℂ with hcd
  set F' : 𝓗 := F - c • hermiteBasis ha 0 with hF'd
  have hcn : ‖c‖ ≤ ‖F‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0) F
    rwa [(hermiteBasis ha).orthonormal.1 0, one_mul] at h
  have hF' : ‖F'‖ ≤ 2 * ‖F‖ := by
    calc ‖F'‖ ≤ ‖F‖ + ‖c • (hermiteBasis ha 0 : 𝓗)‖ := norm_sub_le _ _
      _ = ‖F‖ + ‖c‖ := by rw [norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one]
      _ ≤ 2 * ‖F‖ := by linarith
  -- the regular part
  have hψn2 : ‖(ψ : 𝓗)‖ ≤ 2 * ‖F'‖ / (1 * a) := by
    rw [one_mul]
    exact hψn.trans (div_le_div_of_nonneg_right (by linarith [norm_nonneg F']) ha.le)
  have hψp := therm_sup_rep_of_norm ha ha1 ψ hψeq hw (ρ := 1) one_pos le_rfl hψn2 hx
  -- the representatives
  have hm0 : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha (hZeroD ha)
  have hmc : ((w⁻¹ * c) • hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ((w⁻¹ * c) • hZeroD ha)
  have hmψ : (ψ : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ψ
  have hmφ : ((w⁻¹ * c) • hermiteBasis ha 0 + (ψ : 𝓗) : 𝓗) ∈ formDomain ha := by
    rw [← hsplit]; exact mem_formDomain_of_ouDomain ha φ
  have hrep : ouRep ha (φ : 𝓗) x =
      (w⁻¹ * c) * (((hermC a 0)⁻¹ : ℝ) : ℂ) + ouRep ha (ψ : 𝓗) x := by
    rw [hsplit, ouRep_add_of_mem ha hmc hmψ hmφ hx, ouRep_smul_of_mem ha _ hm0 hmc hx,
      ouRep_hermiteBasis_zero ha hx]
  rw [hrep]
  have he0 : 0 ≤ Real.exp (-(a * x ^ 2) / 4) := (Real.exp_pos _).le
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hhc : 0 ≤ (hermC a 0)⁻¹ := inv_nonneg.mpr (hermC_pos ha 0).le
  calc Real.exp (-(a * x ^ 2) / 4) *
        ‖w⁻¹ * c * (((hermC a 0)⁻¹ : ℝ) : ℂ) + ouRep ha (ψ : 𝓗) x‖
      ≤ Real.exp (-(a * x ^ 2) / 4) *
          (‖w⁻¹ * c * (((hermC a 0)⁻¹ : ℝ) : ℂ)‖ + ‖ouRep ha (ψ : 𝓗) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) he0
    _ = ‖c‖ * resWeight a x / ‖w‖ +
          Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (ψ : 𝓗) x‖ := by
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hhc, resWeight]
        field_simp
    _ ≤ ‖c‖ * resWeight a x / ‖w‖ + 3 / 1 * ‖F'‖ := by linarith
    _ ≤ 6 * ‖F‖ + ‖c‖ * resWeight a x / ‖w‖ := by linarith

/-- `c(x) ≤ c(x₀)` for `0 ≤ x₀ ≤ x`. -/
lemma resWeight_anti (ha : 0 < a) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) :
    resWeight a x ≤ resWeight a x₀ := by
  unfold resWeight
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hermC_pos ha 0).le)
  apply Real.exp_le_exp.mpr
  have : x₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx₀ hx 2
  have := mul_le_mul_of_nonneg_left this ha.le
  linarith

lemma resWeight_le (ha : 0 < a) (x : ℝ) : resWeight a x ≤ (hermC a 0)⁻¹ := by
  unfold resWeight
  have h1 : Real.exp (-(a * x ^ 2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := sq_nonneg x; nlinarith)
  have h2 := inv_nonneg.mpr (hermC_pos ha 0).le
  calc Real.exp (-(a * x ^ 2) / 4) * (hermC a 0)⁻¹ ≤ 1 * (hermC a 0)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

/-- **The global pocket point bound**: `√m(x)|(Γ_wF)^(x)| ≤ (6 + 1/(h₀|w|))‖F‖`, where
`h₀ = hermC a 0` is the normalization of the constants. -/
theorem pocket_global_point (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hws : ‖w‖ ≤ a / 2) {x : ℝ} (hx : 0 ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ≤ (6 + 1 / (hermC a 0 * ‖w‖)) * ‖F‖ := by
  rw [norm_conjRep_eq]
  refine (therm_pole_split_point ha ha1 φ hφ hw hw0 hws hx).trans ?_
  have hcn : ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ ≤ ‖F‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (hermiteBasis ha 0) F
    rwa [(hermiteBasis ha).orthonormal.1 0, one_mul] at h
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hh0 := hermC_pos ha 0
  have hR := resWeight_le ha x
  have hR0 := resWeight_nonneg ha x
  have : ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ * resWeight a x / ‖w‖ ≤ 1 / (hermC a 0 * ‖w‖) * ‖F‖ := by
    rw [div_le_iff₀ hwn]
    calc ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ * resWeight a x ≤ ‖F‖ * (hermC a 0)⁻¹ :=
          mul_le_mul hcn hR hR0 (norm_nonneg _)
      _ = 1 / (hermC a 0 * ‖w‖) * ‖F‖ * ‖w‖ := by field_simp
  linarith

/-- **The residue coefficient of a strip source**: if `F` has a continuous representative vanishing
below `x_c = x(-Z) > 0` and above `x_Z = x(Z)`, then `|⟨h₀, F⟩| ≤ h₀⁻¹√(2Z/P)e^{-ax_c²/4}‖F‖`
(`h₀ = hermC a 0`, so `h₀⁻¹` is the constant value of the ground state). -/
theorem inner_b0_strip (ha : 0 < a) {P c₀ Z : ℝ} (hP : 0 < P) (hZ : 0 ≤ Z)
    (hxc : 0 < xof P c₀ (-Z)) {F : 𝓗} {Fr : ℝ → ℂ} (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hFrc : Continuous Fr) (hlo : ∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0)
    (hhi : ∀ x, xof P c₀ Z ≤ x → Fr x = 0) :
    ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ ≤
      (hermC a 0)⁻¹ * Real.sqrt (2 * Z / P) * Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 4) * ‖F‖ := by
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set h0 := (hermC a 0)⁻¹ with hh0d
  have hh0 : 0 ≤ h0 := inv_nonneg.mpr (hermC_pos ha 0).le
  have hm0 : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha (hZeroD ha)
  have hb0 := (ouRep_spec ha hm0).2.1
  have hinner := inner_eq_setIntegral (hermiteBasis ha 0) F hb0 hFF
  have hZZ : -Z ≤ Z := by linarith
  have hout : ∀ x, x ∉ Icc xc xZ → Fr x = 0 := fun x hx => by
    rcases not_and_or.mp hx with h | h
    · exact hlo x (not_le.mp h).le
    · exact hhi x (not_le.mp h).le
  have hxη : ∀ η ∈ Icc (-Z) Z, xc ≤ xof P c₀ η := fun η hη => by
    show xof P c₀ (-Z) ≤ xof P c₀ η
    unfold xof
    have := div_le_div_of_nonneg_right (show -Z - c₀ ≤ η - c₀ by linarith [hη.1]) hP.le
    linarith
  -- change of variables
  have hcv := setIntegral_Ioi_xof (c₀ := c₀) hP hZ hxc
    (F := fun x => (ouW a x : ℂ) * (conj (ouRep ha (hermiteBasis ha 0) x) * Fr x))
    (fun x hx => by simp only [hout x hx, mul_zero])
  rw [hcv] at hinner
  -- the integrand on the strip
  set k : ℝ → ℝ := fun η => Real.sqrt (ouW a (xof P c₀ η)) * h0 with hkd
  set g : ℝ → ℂ := fun η => (Real.sqrt (ouW a (xof P c₀ η)) : ℂ) * Fr (xof P c₀ η) with hgd
  have hint : ∫ η in (-Z)..Z, (ouW a (xof P c₀ η) : ℂ) *
        (conj (ouRep ha (hermiteBasis ha 0) (xof P c₀ η)) * Fr (xof P c₀ η)) =
      ∫ η in (-Z)..Z, (k η : ℂ) * g η := by
    refine intervalIntegral.integral_congr fun η hη => ?_
    rw [uIcc_of_le hZZ] at hη
    have hx0 : 0 ≤ xof P c₀ η := le_trans hxc.le (hxη η hη)
    simp only [hkd, hgd]
    rw [ouRep_hermiteBasis_zero ha hx0, Complex.conj_ofReal]
    have hw := (ouW_pos a (xof P c₀ η)).le
    have e : (ouW a (xof P c₀ η) : ℂ) = (Real.sqrt (ouW a (xof P c₀ η)) : ℂ) *
        (Real.sqrt (ouW a (xof P c₀ η)) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
    rw [e, hh0d]; push_cast; ring
  rw [hint] at hinner
  -- continuity
  have hxcont : Continuous (xof P c₀) := by unfold xof; fun_prop
  have hWc : Continuous fun η => ouW a (xof P c₀ η) := (continuous_ouW a).comp hxcont
  have hkcc : Continuous k := hWc.sqrt.mul continuous_const
  have hkc : ContinuousOn k (Icc (-Z) Z) := hkcc.continuousOn
  have hgc : ContinuousOn g (Icc (-Z) Z) :=
    ((Complex.continuous_ofReal.comp hWc.sqrt).mul (hFrc.comp hxcont)).continuousOn
  have hk0 : ∀ η ∈ Icc (-Z) Z, 0 ≤ k η := fun η _ => mul_nonneg (Real.sqrt_nonneg _) hh0
  have hCS := norm_integral_mul_le hZZ hkc hgc hk0
  -- the two integrals
  have hk2 : ∫ η in (-Z)..Z, k η ^ 2 ≤ 2 * Z * (h0 ^ 2 * Real.exp (-(a * xc ^ 2) / 2)) := by
    have hle : ∀ η ∈ Icc (-Z) Z, k η ^ 2 ≤ h0 ^ 2 * Real.exp (-(a * xc ^ 2) / 2) := by
      intro η hη
      simp only [hkd]
      rw [mul_pow, Real.sq_sqrt (ouW_pos a _).le]
      have hx := hxη η hη
      have hW : ouW a (xof P c₀ η) ≤ Real.exp (-(a * xc ^ 2) / 2) := by
        unfold ouW; apply Real.exp_le_exp.mpr
        have h2 : xc ^ 2 ≤ xof P c₀ η ^ 2 := pow_le_pow_left₀ hxc.le hx 2
        have := mul_le_mul_of_nonneg_left h2 ha.le
        linarith
      calc ouW a (xof P c₀ η) * h0 ^ 2 ≤ Real.exp (-(a * xc ^ 2) / 2) * h0 ^ 2 :=
            mul_le_mul_of_nonneg_right hW (sq_nonneg _)
        _ = _ := by ring
    calc ∫ η in (-Z)..Z, k η ^ 2 ≤ ∫ η in (-Z)..Z, h0 ^ 2 * Real.exp (-(a * xc ^ 2) / 2) :=
          intervalIntegral.integral_mono_on hZZ ((hkcc.pow 2).intervalIntegrable _ _)
            intervalIntegrable_const hle
      _ = 2 * Z * (h0 ^ 2 * Real.exp (-(a * xc ^ 2) / 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hnorm : ∫ x in Ioi 0, ouW a x * ‖Fr x‖ ^ 2 = ‖F‖ ^ 2 := by
    have h := inner_eq_setIntegral F F hFF hFF
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * Fr x) =
        ∫ x in Ioi 0, ((ouW a x * ‖Fr x‖ ^ 2 : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [Complex.conj_mul']; push_cast; ring
    rw [h', integral_complex_ofReal] at h
    have h2 : ((∫ x in Ioi 0, ouW a x * ‖Fr x‖ ^ 2 : ℝ) : ℂ) = ((‖F‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h]; simp
    exact_mod_cast h2
  have hg2 : ∫ η in (-Z)..Z, ‖g η‖ ^ 2 = P * ‖F‖ ^ 2 := by
    have h1 : ∀ η, ‖g η‖ ^ 2 = ouW a (xof P c₀ η) * ‖Fr (xof P c₀ η)‖ ^ 2 := fun η => by
      simp only [hgd]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (ouW_pos a _).le]
    have hcv2 := setIntegral_Ioi_xof_real (c₀ := c₀) hP hZ hxc
      (F := fun x => ouW a x * ‖Fr x‖ ^ 2)
      (fun x hx => by simp only [hout x hx, norm_zero]; ring)
    rw [hnorm] at hcv2
    rw [intervalIntegral.integral_congr (fun η _ => h1 η)]
    rw [hcv2]
    field_simp
  -- assembly
  have hs1 : Real.sqrt (∫ η in (-Z)..Z, k η ^ 2) ≤
      h0 * Real.sqrt (2 * Z) * Real.exp (-(a * xc ^ 2) / 4) := by
    refine (Real.sqrt_le_sqrt hk2).trans (le_of_eq ?_)
    have he : Real.exp (-(a * xc ^ 2) / 4) ^ 2 = Real.exp (-(a * xc ^ 2) / 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [show 2 * Z * (h0 ^ 2 * Real.exp (-(a * xc ^ 2) / 2)) =
        (h0 * Real.exp (-(a * xc ^ 2) / 4)) ^ 2 * (2 * Z) by rw [mul_pow, he]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hh0 (Real.exp_pos _).le)]
    ring
  have hs2 : Real.sqrt (∫ η in (-Z)..Z, ‖g η‖ ^ 2) = Real.sqrt P * ‖F‖ := by
    rw [hg2, Real.sqrt_mul hP.le, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsP := Real.sqrt_pos.mpr hP
  calc 1 / P * ‖∫ η in (-Z)..Z, (k η : ℂ) * g η‖
      ≤ 1 / P * (h0 * Real.sqrt (2 * Z) * Real.exp (-(a * xc ^ 2) / 4) *
          (Real.sqrt P * ‖F‖)) := by
        refine mul_le_mul_of_nonneg_left (hCS.trans ?_) (by positivity)
        rw [hs2]
        exact mul_le_mul_of_nonneg_right hs1 (by positivity)
    _ = h0 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 4) * ‖F‖ := by
        rw [Real.sqrt_div' (2 * Z) hP.le]
        have hPP : P = Real.sqrt P ^ 2 := (Real.sq_sqrt hP.le).symm
        set sP := Real.sqrt P with hsPd
        rw [hPP]
        field_simp

/-- **The pocket strip point bound**: for a source supported in the strip, on `x ≥ x_c`,
`√m|φ| ≤ (6 + h₀⁻²√(2Z/P)e^{-ax_c²/2}/|w|)‖F‖`. -/
theorem pocket_strip_point (ha : 0 < a) (ha1 : 1 ≤ a) {P c₀ Z : ℝ} (hP : 0 < P) (hZ : 0 ≤ Z)
    (hxc : 0 < xof P c₀ (-Z)) (φ : ouDomain ha) {w : ℂ} {F : 𝓗}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0)
    (hws : ‖w‖ ≤ a / 2) {Fr : ℝ → ℂ} (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hFrc : Continuous Fr) (hlo : ∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0)
    (hhi : ∀ x, xof P c₀ Z ≤ x → Fr x = 0) {x : ℝ} (hx : xof P c₀ (-Z) ≤ x) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤
      (6 + (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) *
        Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) / ‖w‖) * ‖F‖ := by
  have hx0 : 0 ≤ x := le_trans hxc.le hx
  refine (therm_pole_split_point ha ha1 φ hφ hw hw0 hws hx0).trans ?_
  have hc := inner_b0_strip ha hP hZ hxc hFF hFrc hlo hhi
  have hR := resWeight_anti ha hxc.le hx
  have hR0 := resWeight_nonneg ha x
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set xc := xof P c₀ (-Z) with hxcd
  have hRc : resWeight a xc = Real.exp (-(a * xc ^ 2) / 4) * (hermC a 0)⁻¹ := rfl
  have he : Real.exp (-(a * xc ^ 2) / 4) * Real.exp (-(a * xc ^ 2) / 4) =
      Real.exp (-(a * xc ^ 2) / 2) := by rw [← Real.exp_add]; ring_nf
  have key : ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ * resWeight a x ≤
      (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 2) * ‖F‖ := by
    calc ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ * resWeight a x
        ≤ ((hermC a 0)⁻¹ * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 4) * ‖F‖) *
            resWeight a xc := mul_le_mul hc hR hR0
              (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hermC_pos ha 0).le)
                (Real.sqrt_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _))
      _ = (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) *
            (Real.exp (-(a * xc ^ 2) / 4) * Real.exp (-(a * xc ^ 2) / 4)) * ‖F‖ := by
          rw [hRc]; ring
      _ = _ := by rw [he]
  have : ‖⟪hermiteBasis ha 0, F⟫_ℂ‖ * resWeight a x / ‖w‖ ≤
      (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) * Real.exp (-(a * xc ^ 2) / 2) / ‖w‖ * ‖F‖ := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hwn]; exact key
  nlinarith [norm_nonneg F]

section PocketOpNorm

variable {ν P c₀ Z δ M Qinf ch εE : ℝ}

set_option maxHeartbeats 4000000 in
/-- **The operator-norm reduction estimate in the pocket** (`pocketv4:operatorerror`, the
operator part): near `z = 0` (`0 < |z| ≤ a/2`, `Re z ≥ -a/16`), with the residue of the thermal
resolvent controlled on the strip, `h₀⁻²√(2Z/P)e^{-ax_c²/2} ≤ (3M - 6)|z|`, the block and tail
estimates hold with the point constants `K_s = 6 + 1/(h₀|z|)`, `K_n = 2/|z|`. -/
theorem red_opnorm_pocket (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2)
    (hKp : (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) *
      Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) ≤ (3 * M - 6) * ‖z‖)
    (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ ‖z‖ * (M / a) * εE)
    {L₁ Cc : ℝ}
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    (hVU : evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0)
    (hĉ : ‖chatC a ν Pr.μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν Pr.μ z‖ ≤ L₁)
    (hc1 : ‖cOut a ν Pr.μ z‖ ≤ Cc)
    {Z₁ ρi T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      blockErrG a P c₀ Z δ M Qinf ch εE L₁ Cc +
        2 * tailErrG a (6 + 1 / (hermC a 0 * ‖z‖)) (2 / ‖z‖) ρi (ν * P ^ 2 * Qinf) P Cf T Z₁ Cc := by
  have ha64 := B.ha
  have ha1 : 1 ≤ a := by linarith
  have hM1 := B.hM
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw8 : -(a / 8) ≤ z.re := by linarith [B.hzre]
  have hw8' : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0' : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hzs' : ‖conj z‖ ≤ a / 2 := by rw [Complex.norm_conj]; exact hzs
  have hh0 := hermC_pos ha 0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hxc0 := B.xc_pos
  refine red_opnorm_core Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hz0 ?_ hEz hm hm1 hgode hgnz
    hgU hrec hVU hĉ hc1 (by positivity) (by positivity) ?_ ?_ ?_ hZ₁ hZ₁Z hρ hTi hT hCf0 hΦadj
  · intro φ Fv Fr hφF hFF hFrc hlo hhi x hx
    refine (pocket_strip_point ha ha1 hP0 hZ0 hxc0 φ hφF hw8' hw0' hzs' hFF hFrc hlo hhi hx).trans ?_
    rw [Complex.norm_conj]
    have : (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) *
        Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) / ‖z‖ ≤ 3 * M - 6 := by
      rw [div_le_iff₀ hzn]; exact hKp
    nlinarith [norm_nonneg Fv]
  · intro Y x hx
    exact pocket_global_point ha ha1 ⟨Γ z Y, HΓ.mem z hzΓ Y⟩ (HΓ.right z hzΓ Y) hw8 hz0 hzs hx
  · intro A x hx
    have h := pocket_global_point ha ha1 ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩ (HΓ.right _ hzΓ' A) hw8'
      hw0' hzs' hx
    rwa [Complex.norm_conj] at h
  · intro A
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩ with hψd
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    have hψn0 := therm_norm_gen ha ψ hψF hw8' hw0'
    rw [Complex.norm_conj] at hψn0
    show ‖(ψ : 𝓗)‖ ≤ 2 / ‖z‖ * ‖A‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hzn]
    linarith

end PocketOpNorm

end ThermoBlowup
