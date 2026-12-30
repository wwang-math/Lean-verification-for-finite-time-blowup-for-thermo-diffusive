/-
# Theorem `prelowv4:theorem`: Fixed-Low Prepared Gain for the Constructed Family

Proves Theorem `prelowv4:theorem` (paper lines 11520–11578) for the constructed family
(`hF : ColdFamily K K'`), assembling:
* `compact_thickening_annulus`: for any compact `𝒵 ⊆ {ζ : ℂ | -(1/32) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2}`
  and any `0 < ρ < 1/32`, constructs a scaled complex neighborhood `Metric.thickening δ 𝒵` and
  annulus parameters `(ρ_Z, B_Z, ε_Z)` covering both `Metric.thickening δ 𝒵` and `sphere 0 ρ`;
* `prelow_poly_arith` and `prelow_point_gain`: pointwise assembly of Steps 1–5
  (`BurnRows3b.prelow_local_amplitude_family`, `BurnRows3c.coarse_bound_on_three`,
  `BurnRows3c.prelow_step2_hot_and_remote`, `BurnRows3c.prelow_step3_and_4_point`,
  `BurnRows3c.prelow_step5_weighted_fuel`);
* `prelowv4_theorem_family`: complete statement of Theorem `prelowv4:theorem` on both
  `Metric.thickening δ 𝒵` (via `R z g`) and `closedBall 0 (ρ * a / 2)` after joint central pole
  removal (`SQ z g = cauchyRes R 0 (ρ * a) z g`), including the `Y₀ × ℂ²` bound `≤ N(a) / P` for
  the filtered output triple `(W_z, k_z, v_z) = R10.filterTriple ha ω P w' F_a z (SQ z g)`.
-/
import ThermoBlowup.BurnRows3b
import ThermoBlowup.BurnRows3c
import ThermoBlowup.RelFinal
import ThermoBlowup.CentralPinLimit
import ThermoBlowup.HotProfileFamily

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ComplexConjugate

namespace ThermoBlowup.BurnRows

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Section 1: Compact set thickening and annulus geometry -/

section CompactGeometry

/-- **Scaled complex neighborhood and annulus covering** for Theorem `prelowv4:theorem`:
given a compact set `𝒵 ⊆ {ζ : ℂ | -(1/32) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2}` and `0 < ρ < 1/32`,
there exist `δ > 0`, `ρ_Z ∈ (0, 1]`, `B_Z ≥ 3/2`, and `ε_Z ∈ (0, 1/2]` such that EVERY
`ζ ∈ Metric.thickening δ 𝒵 ∪ sphere (0 : ℂ) ρ` satisfies:
* `ζ / 2 ∈ lowAnnulus ρ_Z B_Z`,
* `ε_Z / 2 ≤ ‖ζ / 2 - 1 / 2‖` and `ε_Z / 2 ≤ ‖ζ / 2 - 1‖`,
* `-(1 / 32 : ℝ) < ζ.re` and `‖ζ‖ ≤ 2 * B_Z`. -/
theorem compact_thickening_annulus {𝒵 : Set ℂ} (h𝒵_c : IsCompact 𝒵)
    (h𝒵_sub : ∀ ζ ∈ 𝒵, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32) :
    ∃ δ ρ_Z B_Z ε_Z : ℝ,
      0 < δ ∧ 0 < ρ_Z ∧ ρ_Z ≤ 1 ∧ 3 / 2 ≤ B_Z ∧ 0 < ε_Z ∧ ε_Z ≤ 1 / 2 ∧
      (∀ ζ ∈ Metric.thickening δ 𝒵 ∪ sphere (0 : ℂ) ρ,
        ζ / 2 ∈ lowAnnulus ρ_Z B_Z ∧
        ε_Z / 2 ≤ ‖ζ / 2 - 1 / 2‖ ∧
        ε_Z / 2 ≤ ‖ζ / 2 - 1‖ ∧
        -(1 / 32 : ℝ) < ζ.re ∧
        ‖ζ‖ ≤ 2 * B_Z) := by
  let K_tot : Set ℂ := 𝒵 ∪ sphere (0 : ℂ) ρ
  have hK_c : IsCompact K_tot := h𝒵_c.union (isCompact_sphere (0 : ℂ) ρ)
  have hK_ne : K_tot.Nonempty :=
    ⟨(ρ : ℂ), Or.inr (by rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0])⟩
  have hK_sub : ∀ ζ ∈ K_tot, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2 := by
    rintro ζ (h1 | h2)
    · exact h𝒵_sub ζ h1
    · rw [mem_sphere_zero_iff_norm] at h2
      have hre : -(1 / 32 : ℝ) < ζ.re := by
        have h1 := neg_abs_le ζ.re
        have h2' := Complex.abs_re_le_norm ζ
        linarith only [h1, h2', h2, hρ32]
      refine ⟨hre, fun h0 => ?_, fun h1 => ?_, fun h2' => ?_⟩
      · rw [h0, norm_zero] at h2; linarith only [h2, hρ0]
      · rw [h1, norm_one] at h2; linarith only [h2, hρ32]
      · rw [h2', show ‖(2 : ℂ)‖ = 2 by norm_num] at h2; linarith only [h2, hρ32]
  let φ : ℂ → ℝ := fun ζ => min (ζ.re + 1 / 32) (min ‖ζ‖ (min ‖ζ - 1‖ ‖ζ - 2‖))
  have hφ_c : Continuous φ :=
    (Complex.continuous_re.add continuous_const).min
      (continuous_norm.min ((continuous_id.sub continuous_const).norm.min
        (continuous_id.sub continuous_const).norm))
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ := hK_c.exists_isMinOn hK_ne hφ_c.continuousOn
  have hm_pos : 0 < φ ζ₀ := by
    obtain ⟨hre, h0, h1, h2⟩ := hK_sub ζ₀ hζ₀_mem
    refine lt_min (by linarith) (lt_min (norm_pos_iff.mpr h0)
      (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) (norm_pos_iff.mpr (sub_ne_zero.mpr h2))))
  obtain ⟨R₀, hR₀⟩ := hK_c.isBounded.subset_closedBall (0 : ℂ)
  let m : ℝ := φ ζ₀
  let R_max : ℝ := max R₀ 4
  have hR_ge : 4 ≤ R_max := le_max_right _ _
  have hK_bd : ∀ ζ ∈ K_tot, ‖ζ‖ ≤ R_max := fun ζ hζ =>
    (mem_closedBall_zero_iff.mp (hR₀ hζ)).trans (le_max_left _ _)
  let δ : ℝ := min (m / 2) (1 / 4)
  let ρ_Z : ℝ := min (m / 8) 1
  let B_Z : ℝ := R_max + 2
  let ε_Z : ℝ := min (m / 4) (1 / 2)
  refine ⟨δ, ρ_Z, B_Z, ε_Z,
    lt_min (by positivity) (by norm_num),
    lt_min (by positivity) one_pos, min_le_right _ _,
    by dsimp only [B_Z]; linarith only [hR_ge],
    lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro ζ hζ
  have hζ_ex : ∃ ζ' ∈ K_tot, ‖ζ - ζ'‖ < δ := by
    rcases hζ with h1 | h2
    · rw [Metric.mem_thickening_iff] at h1
      obtain ⟨ζ', hζ', hd⟩ := h1
      exact ⟨ζ', Or.inl hζ', by rwa [← dist_eq_norm]⟩
    · exact ⟨ζ, Or.inr h2, by simp only [sub_self, norm_zero]; exact lt_min (by positivity) (by norm_num)⟩
  obtain ⟨ζ', hζ'_mem, hdist⟩ := hζ_ex
  have hδ_m : δ ≤ m / 2 := min_le_left _ _
  have hδ_14 : δ ≤ 1 / 4 := min_le_right _ _
  have hm_le : m ≤ φ ζ' := hζ₀_min hζ'_mem
  have hre' : m ≤ ζ'.re + 1 / 32 := hm_le.trans (min_le_left _ _)
  have hn0' : m ≤ ‖ζ'‖ := hm_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hn1' : m ≤ ‖ζ' - 1‖ := hm_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hn2' : m ≤ ‖ζ' - 2‖ := hm_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hre_diff : |ζ.re - ζ'.re| ≤ ‖ζ - ζ'‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (ζ - ζ')
  have hre_gt : -(1 / 32 : ℝ) < ζ.re := by
    have := (abs_le.mp hre_diff).1
    linarith only [this, hdist, hδ_m, hre', hm_pos]
  have hζ_re_half : -(1 / 32 : ℝ) < (ζ / 2).re := by
    rw [show (ζ / 2).re = ζ.re / 2 by simp [Complex.div_ofNat_re]]
    linarith only [hre_gt]
  have hn0_gt : m / 2 < ‖ζ‖ := by
    have htri : ‖ζ'‖ ≤ ‖ζ‖ + ‖ζ - ζ'‖ := by
      have := norm_add_le ζ (ζ' - ζ)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    linarith only [htri, hn0', hdist, hδ_m]
  have hn_hi : ‖ζ‖ ≤ R_max + 1 / 4 := by
    have htri : ‖ζ‖ ≤ ‖ζ'‖ + ‖ζ - ζ'‖ := by
      have := norm_add_le ζ' (ζ - ζ'); simpa only [add_sub_cancel] using this
    linarith only [htri, hK_bd ζ' hζ'_mem, hdist, hδ_14]
  have hnorm_half : ‖ζ / 2‖ = ‖ζ‖ / 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hlow : ζ / 2 ∈ lowAnnulus ρ_Z B_Z := by
    refine ⟨hζ_re_half, ?_, ?_⟩
    · rw [hnorm_half]
      have hρ_le : ρ_Z ≤ m / 8 := min_le_left _ _
      linarith only [hn0_gt, hρ_le, hm_pos]
    · rw [hnorm_half]; dsimp only [B_Z]; linarith only [hn_hi, hR_ge]
  have hd1 : ε_Z / 2 ≤ ‖ζ / 2 - 1 / 2‖ := by
    have heq : ζ / 2 - 1 / 2 = (ζ - 1) / 2 := by ring
    rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri : ‖ζ' - 1‖ ≤ ‖ζ - 1‖ + ‖ζ - ζ'‖ := by
      have := norm_add_le (ζ - 1) (ζ' - ζ)
      rw [show (ζ - 1) + (ζ' - ζ) = ζ' - 1 by ring, norm_sub_rev ζ' ζ] at this
      exact this
    have hε_le : ε_Z ≤ m / 4 := min_le_left _ _
    linarith only [htri, hn1', hdist, hδ_m, hε_le, hm_pos]
  have hd2 : ε_Z / 2 ≤ ‖ζ / 2 - 1‖ := by
    have heq : ζ / 2 - 1 = (ζ - 2) / 2 := by ring
    rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri : ‖ζ' - 2‖ ≤ ‖ζ - 2‖ + ‖ζ - ζ'‖ := by
      have := norm_add_le (ζ - 2) (ζ' - ζ)
      rw [show (ζ - 2) + (ζ' - ζ) = ζ' - 2 by ring, norm_sub_rev ζ' ζ] at this
      exact this
    have hε_le : ε_Z ≤ m / 4 := min_le_left _ _
    linarith only [htri, hn2', hdist, hδ_m, hε_le, hm_pos]
  exact ⟨hlow, hd1, hd2, hre_gt, by dsimp only [B_Z]; linarith only [hn_hi, hR_ge]⟩

end CompactGeometry

/-! ### Section 2: Polynomial amplitude algebra and per-point assembly -/

section PointAssembly

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Coupled operator equality for two `CoupledProfile`s with the same `E`, `μ`, and `F`. -/
lemma coupledLin_eq_of_eq_profile (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν0 : 0 < ν)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ)
    (hF : ∀ x, P₁.F x = P₂.F x) :
    coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) =
      coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) := by
  have hVm : P₁.Vm.f = P₂.Vm.f := funext fun x => by
    show P₁.μ - P₁.E x = P₂.μ - P₂.E x; rw [hE, hμ]
  have hBm : (P₁.Bm.op : 𝓗 →L[ℂ] 𝓗) = P₂.Bm.op :=
    mult_op_eq_of_eq P₁.Bm P₂.Bm fun x => by show -P₁.F x = -P₂.F x; rw [hF x]
  have hCm : ((P₁.Cm hν0).op : 𝓗 →L[ℂ] 𝓗) = (P₂.Cm hν0).op :=
    mult_op_eq_of_eq (P₁.Cm hν0) (P₂.Cm hν0) fun x => by
      show ν⁻¹ * P₁.E x = ν⁻¹ * P₂.E x; rw [hE]
  have hRm : ((P₁.Rm hν0).op : 𝓗 →L[ℂ] 𝓗) = (P₂.Rm hν0).op :=
    mult_op_eq_of_eq (P₁.Rm hν0) (P₂.Rm hν0) fun x => by
      show ν⁻¹ * P₁.F x = ν⁻¹ * P₂.F x; rw [hF x]
  have hVm_op : (P₁.Vm.op : 𝓗 →L[ℂ] 𝓗) = P₂.Vm.op :=
    mult_op_eq_of_eq P₁.Vm P₂.Vm fun x => congrFun hVm x
  apply LinearMap.ext; rintro ⟨u, hu⟩
  apply Prod.ext
  · show commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound
        ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ + (P₁.Bm.op : 𝓗 →L[ℂ] 𝓗) u.2 =
      commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound
        ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ + (P₂.Bm.op : 𝓗 →L[ℂ] 𝓗) u.2
    have hc1 : commonOp ha hν1 hν2 P₁.Vm.f P₁.Vm.meas P₁.Vm.K0 P₁.Vm.bound
        ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ =
      commonOp ha hν1 hν2 P₂.Vm.f P₂.Vm.meas P₂.Vm.K0 P₂.Vm.bound
        ⟨u.1, (Submodule.mem_prod.mp hu).1⟩ := by
      unfold commonOp; congr 1
      exact congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T u.1) hVm_op
    rw [hc1, hBm]
  · show ouGen ha ⟨u.2, (Submodule.mem_prod.mp hu).2⟩ +
        ((P₁.Cm hν0).op u.1 + (P₁.Rm hν0).op u.2) =
      ouGen ha ⟨u.2, (Submodule.mem_prod.mp hu).2⟩ +
        ((P₂.Cm hν0).op u.1 + (P₂.Rm hν0).op u.2)
    rw [hCm, hRm]

/-- Bundled `β`-independent parameters for the prepared-low polynomial bookkeeping. Using opaque
definitions avoids `whnf` expansion of deeply nested `let`-chains. -/
private structure PreLowConsts where
  J : ℝ
  Bz : ℝ
  C_ord : ℝ
  D_ord : ℝ
  C_amp : ℝ
  D_amp : ℝ
  C_N : ℝ
  D_N : ℝ
  K_Z : ℝ
  C_rel : ℝ
  C_pin_c : ℝ
  hJ0 : 0 ≤ J
  hBz1 : 1 ≤ Bz
  hCord0 : 0 ≤ C_ord
  hDord0 : 0 ≤ D_ord
  hCamp0 : 0 ≤ C_amp
  hDamp0 : 0 ≤ D_amp
  hCN0 : 0 ≤ C_N
  hDN0 : 0 ≤ D_N
  hKZ1 : 1 ≤ K_Z
  hCrel0 : 0 ≤ C_rel
  hCpinc0 : 0 ≤ C_pin_c

namespace PreLowConsts

noncomputable def Dbase (c : PreLowConsts) : ℝ := max c.D_ord c.D_amp + c.D_N
noncomputable def Dpin (c : PreLowConsts) : ℝ := c.Dbase + 11
noncomputable def CJ (c : PreLowConsts) : ℝ :=
  3 * (Nat.factorial (Nat.ceil (2 * c.J)) : ℝ) * Real.exp 2
noncomputable def Cred : ℝ :=
  max (1 / (-fundY1 0) ^ 2) (4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2)
noncomputable def K0 (c : PreLowConsts) : ℝ := 3 * c.K_Z

noncomputable def Bamp (c : PreLowConsts) : ℝ := c.C_amp * c.C_N
noncomputable def Bz' (c : PreLowConsts) : ℝ := 2 * c.Bz * c.Bamp
noncomputable def Bord (c : PreLowConsts) : ℝ := (c.C_ord + 1) * c.C_N
noncomputable def Bc (c : PreLowConsts) : ℝ := 20 * c.Bord
noncomputable def Bbar (c : PreLowConsts) : ℝ := 4001 * c.Bc + 4000 * (4 : ℝ) ^ c.J * c.C_N
noncomputable def Bhd (c : PreLowConsts) : ℝ := c.Bbar + (4 : ℝ) ^ c.J * c.C_N + c.Bc
noncomputable def Bhd' (c : PreLowConsts) : ℝ := 240 * c.Bhd
noncomputable def Brem (c : PreLowConsts) : ℝ :=
  650 * c.Bhd + 2 * Real.sqrt c.CJ * c.C_N + 2 * c.Bord
noncomputable def Bep (c : PreLowConsts) : ℝ :=
  24 * c.Bamp + 4 * (c.Bz' + 2 * c.Bamp + c.C_N + 4 * c.Bhd')
noncomputable def Bder (c : PreLowConsts) : ℝ :=
  4 * c.Bamp + 2 * (6 * c.Bamp + 4 * c.Bz' + 2 * c.C_N)
noncomputable def Bcs (c : PreLowConsts) : ℝ :=
  2 * c.Bep + 4 * (12 * c.Bder + 4 * c.Bz' + 2 * c.Bamp + 3 * c.C_N)
noncomputable def BF (c : PreLowConsts) : ℝ :=
  6 * c.C_rel * c.Bamp + 2 * c.K0 ^ 2 * c.Bcs + 4 * c.Bder + 2 * c.Bz' + 2 * c.Bamp + 2 * c.C_N
noncomputable def Bd0 (c : PreLowConsts) : ℝ :=
  4 * (3 * c.Bhd' + c.Bep + c.Bamp + 2 * c.K0 * c.BF)
noncomputable def Bftot (c : PreLowConsts) : ℝ := c.BF + c.Bd0 / 2
noncomputable def Btr (c : PreLowConsts) : ℝ :=
  Cred * ((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.Bamp) + 3 * c.Bhd')
noncomputable def Bwp (c : PreLowConsts) : ℝ :=
  c.Btr + 2 * c.K0 ^ 2 * c.Bcs + c.Bd0 + (c.Bamp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel)
noncomputable def Bst (c : PreLowConsts) : ℝ := (1 + 90 * c.C_pin_c) * c.Bwp
noncomputable def Bpin (c : PreLowConsts) : ℝ :=
  2 * (c.Bamp / (-fundY1 0)) + 2 * c.C_pin_c * c.Bwp
noncomputable def BE (c : PreLowConsts) : ℝ :=
  20 * Real.sqrt c.K0 * c.Bst + 20 * c.Bpin + c.Bord + 4 * c.Bbar + 2 * c.Brem

-- `(a, Z)`-dependent quantities (opaque to `whnf`)
noncomputable def N (c : PreLowConsts) (a : ℝ) : ℝ := c.C_N * a ^ c.D_N
noncomputable def Namp (c : PreLowConsts) (a : ℝ) : ℝ := c.C_amp * a ^ c.D_amp * c.N a
noncomputable def Nz (c : PreLowConsts) (a : ℝ) : ℝ := (2 * c.Bz * a) * c.Namp a
noncomputable def Mord (c : PreLowConsts) (a : ℝ) : ℝ := (c.C_ord * a ^ c.D_ord + 1) * c.N a
noncomputable def Mc (c : PreLowConsts) (a : ℝ) : ℝ := 20 * c.Mord a
noncomputable def Mbar (c : PreLowConsts) (a : ℝ) : ℝ :=
  4001 * c.Mc a + 4000 * (4 : ℝ) ^ c.J * c.N a
noncomputable def Mhd (c : PreLowConsts) (a : ℝ) : ℝ :=
  c.Mbar a + (4 : ℝ) ^ c.J * c.N a + c.Mc a
noncomputable def Mhd' (c : PreLowConsts) (a : ℝ) : ℝ := 240 * c.Mhd a
noncomputable def Mrem (c : PreLowConsts) (a : ℝ) : ℝ :=
  650 * c.Mhd a + 2 * Real.sqrt c.CJ * c.N a + 2 * c.Mord a
noncomputable def Nep (c : PreLowConsts) (a : ℝ) : ℝ :=
  (6 * c.Namp a) / (1 / (4 * a)) +
    16 * (1 / (4 * a)) * (c.Nz a + 2 * c.Namp a + c.N a + 4 * c.Mhd' a)
noncomputable def Nder (c : PreLowConsts) (a : ℝ) : ℝ :=
  4 * c.Namp a + 2 * (6 * c.Namp a + 4 * c.Nz a + 2 * c.N a)
noncomputable def Ncs (c : PreLowConsts) (a : ℝ) : ℝ :=
  2 * c.Nep a + 4 * (12 * a * c.Nder a + 4 * c.Nz a + 2 * c.Namp a + 3 * c.N a)
noncomputable def NF (c : PreLowConsts) (a Z : ℝ) : ℝ :=
  6 * (c.C_rel * a ^ 6) * c.Namp a + 2 * Z ^ 2 * c.Ncs a + 4 * a * c.Nder a +
    2 * c.Nz a + 2 * c.Namp a + 2 * c.N a
noncomputable def Nd0 (c : PreLowConsts) (a Z : ℝ) : ℝ :=
  4 * (3 * c.Mhd' a + c.Nep a + c.Namp a + 2 * Z * c.NF a Z)
noncomputable def Nftot (c : PreLowConsts) (a Z : ℝ) : ℝ := c.NF a Z + c.Nd0 a Z / 2
noncomputable def Ntr (c : PreLowConsts) (a Z : ℝ) : ℝ :=
  Cred * ((1 + Z) ^ 2 * c.Nftot a Z + Z * (c.Nep a + c.Namp a) + 3 * c.Mhd' a)
noncomputable def Nwp (c : PreLowConsts) (a Z : ℝ) : ℝ :=
  c.Ntr a Z + 2 * Z ^ 2 * c.Ncs a + c.Nd0 a Z +
    (c.Namp a / (-fundY1 0)) * (Z + 4 + 3 * (c.C_rel * a ^ 6))
noncomputable def Mst (c : PreLowConsts) (a Z : ℝ) : ℝ := (1 + 90 * c.C_pin_c) * c.Nwp a Z
noncomputable def Mpin (c : PreLowConsts) (a Z : ℝ) : ℝ :=
  2 * (c.Namp a / (-fundY1 0)) + 2 * c.C_pin_c * c.Nwp a Z

-- One-step nonnegativity lemmas
lemma hh0_pos : 0 < -fundY1 0 := by linarith [(fundY1_bounds 0).2]
lemma Cred_nonneg : 0 ≤ Cred := le_trans (by positivity) (le_max_left _ _)
lemma Dbase_nonneg (c : PreLowConsts) : 0 ≤ c.Dbase := by
  unfold Dbase; linarith [le_max_left c.D_ord c.D_amp, c.hDord0, c.hDN0]
lemma Dpin_nonneg (c : PreLowConsts) : 0 ≤ c.Dpin := by
  unfold Dpin; linarith [c.Dbase_nonneg]
lemma K0_ge1 (c : PreLowConsts) : 1 ≤ c.K0 := by unfold K0; linarith [c.hKZ1]
lemma K0_nonneg (c : PreLowConsts) : 0 ≤ c.K0 := by linarith [c.K0_ge1]
lemma CJ_nonneg (c : PreLowConsts) : 0 ≤ c.CJ := by unfold CJ; positivity
lemma Bamp_nonneg (c : PreLowConsts) : 0 ≤ c.Bamp := mul_nonneg c.hCamp0 c.hCN0
lemma Bz'_nonneg (c : PreLowConsts) : 0 ≤ c.Bz' := by
  unfold Bz'; have := c.Bamp_nonneg; have := c.hBz1; positivity
lemma Bord_nonneg (c : PreLowConsts) : 0 ≤ c.Bord := by
  unfold Bord; have := c.hCord0; have := c.hCN0; positivity
lemma Bc_nonneg (c : PreLowConsts) : 0 ≤ c.Bc := by
  unfold Bc; have := c.Bord_nonneg; positivity
lemma Bbar_nonneg (c : PreLowConsts) : 0 ≤ c.Bbar := by
  unfold Bbar; have := c.Bc_nonneg; have := c.hCN0
  have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
lemma Bhd_nonneg (c : PreLowConsts) : 0 ≤ c.Bhd := by
  unfold Bhd; have := c.Bbar_nonneg; have := c.Bc_nonneg; have := c.hCN0
  have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
lemma Bhd'_nonneg (c : PreLowConsts) : 0 ≤ c.Bhd' := by
  unfold Bhd'; have := c.Bhd_nonneg; positivity
lemma Brem_nonneg (c : PreLowConsts) : 0 ≤ c.Brem := by
  unfold Brem; have := c.Bhd_nonneg; have := c.Bord_nonneg; have := c.hCN0; positivity
lemma Bep_nonneg (c : PreLowConsts) : 0 ≤ c.Bep := by
  unfold Bep; have := c.Bamp_nonneg; have := c.Bz'_nonneg; have := c.hCN0; have := c.Bhd'_nonneg; positivity
lemma Bder_nonneg (c : PreLowConsts) : 0 ≤ c.Bder := by
  unfold Bder; have := c.Bamp_nonneg; have := c.Bz'_nonneg; have := c.hCN0; positivity
lemma Bcs_nonneg (c : PreLowConsts) : 0 ≤ c.Bcs := by
  unfold Bcs; have := c.Bep_nonneg; have := c.Bder_nonneg; have := c.Bz'_nonneg; have := c.Bamp_nonneg; have := c.hCN0; positivity
lemma BF_nonneg (c : PreLowConsts) : 0 ≤ c.BF := by
  unfold BF; have := c.hCrel0; have := c.Bamp_nonneg; have := c.Bcs_nonneg; have := c.Bder_nonneg; have := c.Bz'_nonneg; have := c.hCN0; positivity
lemma Bd0_nonneg (c : PreLowConsts) : 0 ≤ c.Bd0 := by
  unfold Bd0; have := c.Bhd'_nonneg; have := c.Bep_nonneg; have := c.Bamp_nonneg; have := c.K0_nonneg; have := c.BF_nonneg; positivity
lemma Bftot_nonneg (c : PreLowConsts) : 0 ≤ c.Bftot := by
  unfold Bftot; have := c.BF_nonneg; have := c.Bd0_nonneg; positivity
lemma Btr_nonneg (c : PreLowConsts) : 0 ≤ c.Btr := by
  unfold Btr; have := Cred_nonneg; have := c.Bftot_nonneg; have := c.K0_nonneg; have := c.Bep_nonneg; have := c.Bamp_nonneg; have := c.Bhd'_nonneg; positivity
lemma Bwp_nonneg (c : PreLowConsts) : 0 ≤ c.Bwp := by
  unfold Bwp; have := c.Btr_nonneg; have := c.Bcs_nonneg; have := c.Bd0_nonneg; have := c.Bamp_nonneg; have := hh0_pos; have := c.K0_nonneg; have := c.hCrel0; positivity
lemma Bst_nonneg (c : PreLowConsts) : 0 ≤ c.Bst := by
  unfold Bst; have := c.hCpinc0; have := c.Bwp_nonneg; positivity
lemma Bpin_nonneg (c : PreLowConsts) : 0 ≤ c.Bpin := by
  unfold Bpin; have := c.Bamp_nonneg; have := hh0_pos; have := c.hCpinc0; have := c.Bwp_nonneg; positivity
lemma BE_nonneg (c : PreLowConsts) : 0 ≤ c.BE := by
  unfold BE; have := c.Bst_nonneg; have := c.Bpin_nonneg; have := c.Bord_nonneg; have := c.Bbar_nonneg; have := c.Brem_nonneg; positivity

lemma N_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.N a := by
  unfold N; have := c.hCN0; positivity
lemma Namp_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Namp a := by
  unfold Namp; have := c.hCamp0; have := c.N_nonneg ha; positivity
lemma Nz_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Nz a := by
  unfold Nz; have := c.hBz1; have := c.Namp_nonneg ha; positivity
lemma Mord_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Mord a := by
  unfold Mord; have := c.hCord0; have := c.N_nonneg ha; positivity
lemma Mc_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Mc a := by
  unfold Mc; have := c.Mord_nonneg ha; positivity
lemma Mbar_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Mbar a := by
  unfold Mbar; have := c.Mc_nonneg ha; have := c.N_nonneg ha
  have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
lemma Mhd_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Mhd a := by
  unfold Mhd; have := c.Mbar_nonneg ha; have := c.Mc_nonneg ha; have := c.N_nonneg ha
  have : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) _; positivity
lemma Mhd'_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Mhd' a := by
  unfold Mhd'; have := c.Mhd_nonneg ha; positivity
lemma Mrem_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Mrem a := by
  unfold Mrem; have := c.Mhd_nonneg ha; have := c.N_nonneg ha; have := c.Mord_nonneg ha; positivity
lemma Nep_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Nep a := by
  unfold Nep; have := c.Namp_nonneg ha; have := c.Nz_nonneg ha; have := c.N_nonneg ha; have := c.Mhd'_nonneg ha; positivity
lemma Nder_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Nder a := by
  unfold Nder; have := c.Namp_nonneg ha; have := c.Nz_nonneg ha; have := c.N_nonneg ha; positivity
lemma Ncs_nonneg (c : PreLowConsts) {a : ℝ} (ha : 0 < a) : 0 ≤ c.Ncs a := by
  unfold Ncs; have := c.Nep_nonneg ha; have := c.Nder_nonneg ha; have := c.Nz_nonneg ha; have := c.Namp_nonneg ha; have := c.N_nonneg ha; positivity
lemma NF_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) : 0 ≤ c.NF a Z := by
  unfold NF; have := c.hCrel0; have := c.Namp_nonneg ha; have := c.Ncs_nonneg ha; have := c.Nder_nonneg ha; have := c.Nz_nonneg ha; have := c.N_nonneg ha; positivity
lemma Nd0_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (hZ : 0 ≤ Z) : 0 ≤ c.Nd0 a Z := by
  unfold Nd0; have := c.Mhd'_nonneg ha; have := c.Nep_nonneg ha; have := c.Namp_nonneg ha; have := c.NF_nonneg (Z := Z) ha; positivity
lemma Nftot_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (hZ : 0 ≤ Z) : 0 ≤ c.Nftot a Z := by
  unfold Nftot; have := c.NF_nonneg (Z := Z) ha; have := c.Nd0_nonneg ha hZ; positivity
lemma Ntr_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (hZ : 0 ≤ Z) : 0 ≤ c.Ntr a Z := by
  unfold Ntr; have := Cred_nonneg; have := c.Nftot_nonneg ha hZ; have := c.Nep_nonneg ha; have := c.Namp_nonneg ha; have := c.Mhd'_nonneg ha; positivity
lemma Nwp_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (hZ : 0 ≤ Z) : 0 ≤ c.Nwp a Z := by
  unfold Nwp; have := c.Ntr_nonneg ha hZ; have := c.Ncs_nonneg ha; have := c.Nd0_nonneg ha hZ; have := c.Namp_nonneg ha; have := hh0_pos; have := c.hCrel0; positivity
lemma Mst_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (hZ : 0 ≤ Z) : 0 ≤ c.Mst a Z := by
  unfold Mst; have := c.hCpinc0; have := c.Nwp_nonneg ha hZ; positivity
lemma Mpin_nonneg (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (hZ : 0 ≤ Z) : 0 ≤ c.Mpin a Z := by
  unfold Mpin; have := c.Namp_nonneg ha; have := hh0_pos; have := c.hCpinc0; have := c.Nwp_nonneg ha hZ; positivity

/-- Standalone polynomial-in-`a` bookkeeping: bounds `Mst`, `Mpin`, and the weighted-fuel
combination by `Bst * a ^ Dpin`, `Bpin * a ^ Dpin`, and `BE * a ^ Dpin`. -/
lemma poly_arith (c : PreLowConsts) {a Z : ℝ} (ha : 0 < a) (ha1 : 1 ≤ a)
    (hZ10 : 10 ≤ Z) (hZ_le : Z ≤ c.K0 * a) :
    c.Mst a Z ≤ c.Bst * a ^ c.Dpin ∧
    c.Mpin a Z ≤ c.Bpin * a ^ c.Dpin ∧
    20 * Real.sqrt Z * c.Mst a Z + 20 * c.Mpin a Z + c.Mord a + 4 * c.Mbar a + 2 * c.Mrem a ≤
      c.BE * a ^ c.Dpin := by
  have hZ0 : 0 ≤ Z := by linarith only [hZ10]
  have h4J0 : 0 ≤ (4 : ℝ) ^ c.J := Real.rpow_nonneg (by norm_num) c.J
  have hh0 : 0 < -fundY1 0 := hh0_pos
  have hpow_mono : ∀ {e₁ e₂ : ℝ}, e₁ ≤ e₂ → a ^ e₁ ≤ a ^ e₂ := fun h =>
    Real.rpow_le_rpow_of_exponent_le ha1 h
  have ha_ge : ∀ {e : ℝ}, 0 ≤ e → 1 ≤ a ^ e := fun h => Real.one_le_rpow ha1 h
  have hmul1 : ∀ e : ℝ, a * a ^ e = a ^ (e + 1) := fun e => by
    rw [mul_comm, ← Real.rpow_add_one ha.ne']
  have hmul_rpow : ∀ e₁ e₂ : ℝ, a ^ e₁ * a ^ e₂ = a ^ (e₁ + e₂) := fun e₁ e₂ =>
    (Real.rpow_add ha e₁ e₂).symm
  have hN : c.N a ≤ c.C_N * a ^ c.Dbase := by
    unfold N; refine mul_le_mul_of_nonneg_left (hpow_mono ?_) c.hCN0
    unfold Dbase; linarith only [le_max_left c.D_ord c.D_amp, c.hDord0]
  have hNamp : c.Namp a ≤ c.Bamp * a ^ c.Dbase := by
    unfold Namp N Bamp
    calc c.C_amp * a ^ c.D_amp * (c.C_N * a ^ c.D_N)
        = c.C_amp * c.C_N * (a ^ c.D_amp * a ^ c.D_N) := by ring
      _ = c.C_amp * c.C_N * a ^ (c.D_amp + c.D_N) := by rw [hmul_rpow]
      _ ≤ c.C_amp * c.C_N * a ^ c.Dbase := mul_le_mul_of_nonneg_left
          (hpow_mono (by unfold Dbase; linarith only [le_max_right c.D_ord c.D_amp]))
          (mul_nonneg c.hCamp0 c.hCN0)
  have hNz : c.Nz a ≤ c.Bz' * a ^ (c.Dbase + 1) := by
    unfold Nz Bz'
    calc 2 * c.Bz * a * c.Namp a ≤ 2 * c.Bz * a * (c.Bamp * a ^ c.Dbase) :=
          mul_le_mul_of_nonneg_left hNamp (by have := c.hBz1; positivity)
      _ = 2 * c.Bz * c.Bamp * (a * a ^ c.Dbase) := by ring
      _ = 2 * c.Bz * c.Bamp * a ^ (c.Dbase + 1) := by rw [hmul1]
  have hMord : c.Mord a ≤ c.Bord * a ^ c.Dbase := by
    unfold Mord N Bord
    have h1 : c.C_ord * a ^ c.D_ord + 1 ≤ (c.C_ord + 1) * a ^ (max c.D_ord c.D_amp) := by
      have ha_m : a ^ c.D_ord ≤ a ^ (max c.D_ord c.D_amp) := hpow_mono (le_max_left _ _)
      have h1_m : 1 ≤ a ^ (max c.D_ord c.D_amp) := ha_ge (le_trans c.hDord0 (le_max_left _ _))
      nlinarith only [ha_m, h1_m, c.hCord0]
    calc (c.C_ord * a ^ c.D_ord + 1) * (c.C_N * a ^ c.D_N)
        ≤ ((c.C_ord + 1) * a ^ (max c.D_ord c.D_amp)) * (c.C_N * a ^ c.D_N) :=
          mul_le_mul_of_nonneg_right h1 (by have := c.hCN0; positivity)
      _ = (c.C_ord + 1) * c.C_N * (a ^ (max c.D_ord c.D_amp) * a ^ c.D_N) := by ring
      _ = (c.C_ord + 1) * c.C_N * a ^ c.Dbase := by rw [hmul_rpow]; rfl
  have hMc : c.Mc a ≤ c.Bc * a ^ c.Dbase := by unfold Mc Bc; linarith only [hMord]
  have hMbar : c.Mbar a ≤ c.Bbar * a ^ c.Dbase := by
    unfold Mbar Bbar
    have h1 := mul_le_mul_of_nonneg_left hMc (by norm_num : (0 : ℝ) ≤ 4001)
    have h2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 4000 * (4 : ℝ) ^ c.J by positivity)
    linarith only [h1, h2]
  have hMhd : c.Mhd a ≤ c.Bhd * a ^ c.Dbase := by
    unfold Mhd Bhd
    have h2 := mul_le_mul_of_nonneg_left hN h4J0
    linarith only [hMbar, h2, hMc]
  have hMhd' : c.Mhd' a ≤ c.Bhd' * a ^ c.Dbase := by unfold Mhd' Bhd'; linarith only [hMhd]
  have hMrem : c.Mrem a ≤ c.Brem * a ^ c.Dbase := by
    unfold Mrem Brem
    have h1 := mul_le_mul_of_nonneg_left hMhd (by norm_num : (0 : ℝ) ≤ 650)
    have h2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * Real.sqrt c.CJ by positivity)
    have h3 := mul_le_mul_of_nonneg_left hMord zero_le_two
    linarith only [h1, h2, h3]
  have hD0_1 : a ^ c.Dbase ≤ a ^ (c.Dbase + 1) := hpow_mono (by linarith)
  have hNep : c.Nep a ≤ c.Bep * a ^ (c.Dbase + 1) := by
    unfold Nep Bep
    have h1 : (6 * c.Namp a) / (1 / (4 * a)) ≤ 24 * c.Bamp * a ^ (c.Dbase + 1) := by
      have heq : (6 * c.Namp a) / (1 / (4 * a)) = 24 * a * c.Namp a := by field_simp [ha.ne']; ring
      rw [heq]
      calc 24 * a * c.Namp a ≤ 24 * a * (c.Bamp * a ^ c.Dbase) := mul_le_mul_of_nonneg_left hNamp (by positivity)
        _ = 24 * c.Bamp * (a * a ^ c.Dbase) := by ring
        _ = 24 * c.Bamp * a ^ (c.Dbase + 1) := by rw [hmul1]
    have h2 : 16 * (1 / (4 * a)) ≤ 4 := by
      have heq : 16 * (1 / (4 * a)) = 4 / a := by field_simp [ha.ne']; ring
      rw [heq]; exact div_le_self (by norm_num) ha1
    have hsum : c.Nz a + 2 * c.Namp a + c.N a + 4 * c.Mhd' a ≤
        (c.Bz' + 2 * c.Bamp + c.C_N + 4 * c.Bhd') * a ^ (c.Dbase + 1) := by
      have ha1' := mul_le_mul_of_nonneg_left hD0_1 c.Bamp_nonneg
      have ha2' := mul_le_mul_of_nonneg_left hD0_1 c.hCN0
      have ha3' := mul_le_mul_of_nonneg_left hD0_1 c.Bhd'_nonneg
      linarith only [hNz, hNamp, hN, hMhd', ha1', ha2', ha3']
    have hsum_nn : 0 ≤ c.Nz a + 2 * c.Namp a + c.N a + 4 * c.Mhd' a := by
      have := c.Nz_nonneg ha; have := c.Namp_nonneg ha; have := c.N_nonneg ha; have := c.Mhd'_nonneg ha; positivity
    have h2' : 16 * (1 / (4 * a)) * (c.Nz a + 2 * c.Namp a + c.N a + 4 * c.Mhd' a) ≤
        4 * (c.Bz' + 2 * c.Bamp + c.C_N + 4 * c.Bhd') * a ^ (c.Dbase + 1) := by
      calc 16 * (1 / (4 * a)) * (c.Nz a + 2 * c.Namp a + c.N a + 4 * c.Mhd' a)
          ≤ 4 * ((c.Bz' + 2 * c.Bamp + c.C_N + 4 * c.Bhd') * a ^ (c.Dbase + 1)) :=
            mul_le_mul h2 hsum hsum_nn (by norm_num)
        _ = 4 * (c.Bz' + 2 * c.Bamp + c.C_N + 4 * c.Bhd') * a ^ (c.Dbase + 1) := by ring
    linarith only [h1, h2']
  have hNder : c.Nder a ≤ c.Bder * a ^ (c.Dbase + 1) := by
    unfold Nder Bder
    have ha1' := mul_le_mul_of_nonneg_left hD0_1 c.Bamp_nonneg
    have ha2' := mul_le_mul_of_nonneg_left hD0_1 c.hCN0
    linarith only [hNamp, hNz, hN, ha1', ha2']
  have hD1_2 : a ^ (c.Dbase + 1) ≤ a ^ (c.Dbase + 2) := hpow_mono (by linarith)
  have hNcs : c.Ncs a ≤ c.Bcs * a ^ (c.Dbase + 2) := by
    unfold Ncs Bcs
    have h1 : 12 * a * c.Nder a ≤ 12 * c.Bder * a ^ (c.Dbase + 2) := by
      calc 12 * a * c.Nder a ≤ 12 * a * (c.Bder * a ^ (c.Dbase + 1)) :=
            mul_le_mul_of_nonneg_left hNder (by positivity)
        _ = 12 * c.Bder * (a * a ^ (c.Dbase + 1)) := by ring
        _ = 12 * c.Bder * a ^ (c.Dbase + 2) := by rw [hmul1]; ring_nf
    have h2 := mul_le_mul_of_nonneg_left hD1_2 c.Bep_nonneg
    have h3 := mul_le_mul_of_nonneg_left hD1_2 c.Bz'_nonneg
    have h4 := mul_le_mul_of_nonneg_left (hD0_1.trans hD1_2) c.Bamp_nonneg
    have h5 := mul_le_mul_of_nonneg_left (hD0_1.trans hD1_2) c.hCN0
    linarith only [h1, hNep, hNz, hNamp, hN, h2, h3, h4, h5]
  have hZ_pow2 : Z ^ 2 ≤ c.K0 ^ 2 * a ^ 2 := by
    have h1 := pow_le_pow_left₀ hZ0 hZ_le 2
    linarith only [h1, show (c.K0 * a) ^ 2 = c.K0 ^ 2 * a ^ 2 by ring]
  have hNF : c.NF a Z ≤ c.BF * a ^ (c.Dbase + 6) := by
    unfold NF BF
    have ht1 : 6 * (c.C_rel * a ^ 6) * c.Namp a ≤ 6 * c.C_rel * c.Bamp * a ^ (c.Dbase + 6) := by
      calc 6 * (c.C_rel * a ^ 6) * c.Namp a
          ≤ 6 * (c.C_rel * a ^ 6) * (c.Bamp * a ^ c.Dbase) :=
            mul_le_mul_of_nonneg_left hNamp (by have := c.hCrel0; positivity)
        _ = 6 * c.C_rel * c.Bamp * (a ^ c.Dbase * a ^ (6 : ℝ)) := by norm_cast; ring
        _ = 6 * c.C_rel * c.Bamp * a ^ (c.Dbase + 6) := by rw [hmul_rpow]
    have ht2 : 2 * Z ^ 2 * c.Ncs a ≤ 2 * c.K0 ^ 2 * c.Bcs * a ^ (c.Dbase + 6) := by
      have ha2 : a ^ 2 * a ^ (c.Dbase + 2) = a ^ (c.Dbase + 4) := by
        rw [← Real.rpow_natCast a 2, hmul_rpow]; congr 1; ring
      calc 2 * Z ^ 2 * c.Ncs a
          ≤ 2 * (c.K0 ^ 2 * a ^ 2) * (c.Bcs * a ^ (c.Dbase + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_pow2 zero_le_two) hNcs (c.Ncs_nonneg ha) (by positivity)
        _ = 2 * c.K0 ^ 2 * c.Bcs * (a ^ 2 * a ^ (c.Dbase + 2)) := by ring
        _ = 2 * c.K0 ^ 2 * c.Bcs * a ^ (c.Dbase + 4) := by rw [ha2]
        _ ≤ 2 * c.K0 ^ 2 * c.Bcs * a ^ (c.Dbase + 6) :=
            mul_le_mul_of_nonneg_left (hpow_mono (by linarith)) (by have := c.Bcs_nonneg; positivity)
    have ht3 : 4 * a * c.Nder a ≤ 4 * c.Bder * a ^ (c.Dbase + 6) := by
      calc 4 * a * c.Nder a ≤ 4 * a * (c.Bder * a ^ (c.Dbase + 1)) := mul_le_mul_of_nonneg_left hNder (by positivity)
        _ = 4 * c.Bder * (a * a ^ (c.Dbase + 1)) := by ring
        _ = 4 * c.Bder * a ^ (c.Dbase + 2) := by rw [hmul1]; ring_nf
        _ ≤ 4 * c.Bder * a ^ (c.Dbase + 6) :=
            mul_le_mul_of_nonneg_left (hpow_mono (by linarith)) (by have := c.Bder_nonneg; positivity)
    have h4 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase + 1 ≤ c.Dbase + 6 by linarith)) c.Bz'_nonneg
    have h5 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase ≤ c.Dbase + 6 by linarith)) c.Bamp_nonneg
    have h6 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase ≤ c.Dbase + 6 by linarith)) c.hCN0
    linarith only [ht1, ht2, ht3, hNz, hNamp, hN, h4, h5, h6]
  have hNd0 : c.Nd0 a Z ≤ c.Bd0 * a ^ (c.Dbase + 7) := by
    unfold Nd0 Bd0
    have htZ : 2 * Z * c.NF a Z ≤ 2 * c.K0 * c.BF * a ^ (c.Dbase + 7) := by
      calc 2 * Z * c.NF a Z ≤ 2 * (c.K0 * a) * (c.BF * a ^ (c.Dbase + 6)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_le zero_le_two) hNF (c.NF_nonneg ha)
              (by have := c.K0_nonneg; positivity)
        _ = 2 * c.K0 * c.BF * (a * a ^ (c.Dbase + 6)) := by ring
        _ = 2 * c.K0 * c.BF * a ^ (c.Dbase + 7) := by rw [hmul1]; ring_nf
    have h1 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase ≤ c.Dbase + 7 by linarith)) c.Bhd'_nonneg
    have h2 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase + 1 ≤ c.Dbase + 7 by linarith)) c.Bep_nonneg
    have h3 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase ≤ c.Dbase + 7 by linarith)) c.Bamp_nonneg
    linarith only [htZ, hMhd', hNep, hNamp, h1, h2, h3]
  have hNftot : c.Nftot a Z ≤ c.Bftot * a ^ (c.Dbase + 7) := by
    unfold Nftot Bftot
    have h1 := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase + 6 ≤ c.Dbase + 7 by linarith)) c.BF_nonneg
    linarith only [hNF, hNd0, h1]
  have hNtr : c.Ntr a Z ≤ c.Btr * a ^ (c.Dbase + 9) := by
    unfold Ntr Btr
    have h1Z : (1 + Z) ^ 2 ≤ (1 + c.K0) ^ 2 * a ^ 2 := by
      have h1 : 1 + Z ≤ (1 + c.K0) * a := by nlinarith only [hZ_le, ha1]
      have h2 := pow_le_pow_left₀ (by linarith only [hZ10]) h1 2
      linarith only [h2, show ((1 + c.K0) * a) ^ 2 = (1 + c.K0) ^ 2 * a ^ 2 by ring]
    have ht1 : (1 + Z) ^ 2 * c.Nftot a Z ≤ (1 + c.K0) ^ 2 * c.Bftot * a ^ (c.Dbase + 9) := by
      have ha2 : a ^ 2 * a ^ (c.Dbase + 7) = a ^ (c.Dbase + 9) := by
        rw [← Real.rpow_natCast a 2, hmul_rpow]; congr 1; ring
      calc (1 + Z) ^ 2 * c.Nftot a Z
          ≤ ((1 + c.K0) ^ 2 * a ^ 2) * (c.Bftot * a ^ (c.Dbase + 7)) :=
            mul_le_mul h1Z hNftot (c.Nftot_nonneg ha hZ0) (by positivity)
        _ = (1 + c.K0) ^ 2 * c.Bftot * (a ^ 2 * a ^ (c.Dbase + 7)) := by ring
        _ = (1 + c.K0) ^ 2 * c.Bftot * a ^ (c.Dbase + 9) := by rw [ha2]
    have ht2 : Z * (c.Nep a + c.Namp a) ≤ c.K0 * (c.Bep + c.Bamp) * a ^ (c.Dbase + 9) := by
      have hsum : c.Nep a + c.Namp a ≤ (c.Bep + c.Bamp) * a ^ (c.Dbase + 1) := by
        have := mul_le_mul_of_nonneg_left hD0_1 c.Bamp_nonneg; linarith only [hNep, hNamp, this]
      have hnn : 0 ≤ c.Nep a + c.Namp a := add_nonneg (c.Nep_nonneg ha) (c.Namp_nonneg ha)
      calc Z * (c.Nep a + c.Namp a)
          ≤ (c.K0 * a) * ((c.Bep + c.Bamp) * a ^ (c.Dbase + 1)) :=
            mul_le_mul hZ_le hsum hnn (by have := c.K0_nonneg; positivity)
        _ = c.K0 * (c.Bep + c.Bamp) * (a * a ^ (c.Dbase + 1)) := by ring
        _ = c.K0 * (c.Bep + c.Bamp) * a ^ (c.Dbase + 2) := by rw [hmul1]; ring_nf
        _ ≤ c.K0 * (c.Bep + c.Bamp) * a ^ (c.Dbase + 9) :=
            mul_le_mul_of_nonneg_left (hpow_mono (by linarith))
              (by have := c.K0_nonneg; have := c.Bep_nonneg; have := c.Bamp_nonneg; positivity)
    have ht3 : 3 * c.Mhd' a ≤ 3 * c.Bhd' * a ^ (c.Dbase + 9) := by
      have := mul_le_mul_of_nonneg_left (hpow_mono (show c.Dbase ≤ c.Dbase + 9 by linarith)) c.Bhd'_nonneg
      linarith only [hMhd', this]
    calc Cred * ((1 + Z) ^ 2 * c.Nftot a Z + Z * (c.Nep a + c.Namp a) + 3 * c.Mhd' a)
        ≤ Cred * (((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.Bamp) + 3 * c.Bhd') * a ^ (c.Dbase + 9)) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3]) Cred_nonneg
      _ = Cred * ((1 + c.K0) ^ 2 * c.Bftot + c.K0 * (c.Bep + c.Bamp) + 3 * c.Bhd') * a ^ (c.Dbase + 9) := by ring
  have hNwp : c.Nwp a Z ≤ c.Bwp * a ^ (c.Dbase + 9) := by
    unfold Nwp Bwp
    have ht2 : 2 * Z ^ 2 * c.Ncs a ≤ 2 * c.K0 ^ 2 * c.Bcs * a ^ (c.Dbase + 9) := by
      have ha2 : a ^ 2 * a ^ (c.Dbase + 2) = a ^ (c.Dbase + 4) := by
        rw [← Real.rpow_natCast a 2, hmul_rpow]; congr 1; ring
      calc 2 * Z ^ 2 * c.Ncs a
          ≤ 2 * (c.K0 ^ 2 * a ^ 2) * (c.Bcs * a ^ (c.Dbase + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZ_pow2 zero_le_two) hNcs (c.Ncs_nonneg ha) (by positivity)
        _ = 2 * c.K0 ^ 2 * c.Bcs * (a ^ 2 * a ^ (c.Dbase + 2)) := by ring
        _ = 2 * c.K0 ^ 2 * c.Bcs * a ^ (c.Dbase + 4) := by rw [ha2]
        _ ≤ 2 * c.K0 ^ 2 * c.Bcs * a ^ (c.Dbase + 9) :=
            mul_le_mul_of_nonneg_left (hpow_mono (by linarith)) (by have := c.Bcs_nonneg; positivity)
    have ht3 : c.Nd0 a Z ≤ c.Bd0 * a ^ (c.Dbase + 9) :=
      hNd0.trans (mul_le_mul_of_nonneg_left (hpow_mono (by linarith)) c.Bd0_nonneg)
    have ht4 : (c.Namp a / (-fundY1 0)) * (Z + 4 + 3 * (c.C_rel * a ^ 6)) ≤
        (c.Bamp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel) * a ^ (c.Dbase + 9) := by
      have ha16 : a ≤ a ^ 6 := (pow_one a).symm.le.trans (pow_le_pow_right₀ ha1 (by norm_num))
      have h16 : 1 ≤ a ^ 6 := one_le_pow₀ ha1
      have hfac : Z + 4 + 3 * (c.C_rel * a ^ 6) ≤ (c.K0 + 4 + 3 * c.C_rel) * a ^ 6 := by
        have hZa6 : Z ≤ c.K0 * a ^ 6 := hZ_le.trans (mul_le_mul_of_nonneg_left ha16 c.K0_nonneg)
        nlinarith only [hZa6, h16, c.hCrel0]
      have hdiv : c.Namp a / (-fundY1 0) ≤ (c.Bamp / (-fundY1 0)) * a ^ c.Dbase := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hNamp hh0.le
      calc (c.Namp a / (-fundY1 0)) * (Z + 4 + 3 * (c.C_rel * a ^ 6))
          ≤ ((c.Bamp / (-fundY1 0)) * a ^ c.Dbase) * ((c.K0 + 4 + 3 * c.C_rel) * a ^ 6) :=
            mul_le_mul hdiv hfac (by have := c.hCrel0; positivity) (by have := c.Bamp_nonneg; positivity)
        _ = (c.Bamp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel) * (a ^ c.Dbase * a ^ (6 : ℝ)) := by norm_cast; ring
        _ = (c.Bamp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel) * a ^ (c.Dbase + 6) := by rw [hmul_rpow]
        _ ≤ (c.Bamp / (-fundY1 0)) * (c.K0 + 4 + 3 * c.C_rel) * a ^ (c.Dbase + 9) :=
            mul_le_mul_of_nonneg_left (hpow_mono (by linarith))
              (by have := c.Bamp_nonneg; have := c.K0_nonneg; have := c.hCrel0; positivity)
    linarith only [hNtr, ht2, ht3, ht4]
  have hMst9 : c.Mst a Z ≤ c.Bst * a ^ (c.Dbase + 9) := by
    unfold Mst Bst
    calc (1 + 90 * c.C_pin_c) * c.Nwp a Z ≤ (1 + 90 * c.C_pin_c) * (c.Bwp * a ^ (c.Dbase + 9)) :=
          mul_le_mul_of_nonneg_left hNwp (by have := c.hCpinc0; positivity)
      _ = (1 + 90 * c.C_pin_c) * c.Bwp * a ^ (c.Dbase + 9) := by ring
  have hMpin9 : c.Mpin a Z ≤ c.Bpin * a ^ (c.Dbase + 9) := by
    unfold Mpin Bpin
    have h1 : 2 * (c.Namp a / (-fundY1 0)) ≤ 2 * (c.Bamp / (-fundY1 0)) * a ^ (c.Dbase + 9) := by
      have ha09 := hpow_mono (show c.Dbase ≤ c.Dbase + 9 by linarith)
      have hdiv : c.Namp a / (-fundY1 0) ≤ (c.Bamp / (-fundY1 0)) * a ^ (c.Dbase + 9) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hNamp.trans (mul_le_mul_of_nonneg_left ha09 c.Bamp_nonneg)) hh0.le
      linarith only [hdiv]
    have h2 : 2 * c.C_pin_c * c.Nwp a Z ≤ 2 * c.C_pin_c * c.Bwp * a ^ (c.Dbase + 9) := by
      calc 2 * c.C_pin_c * c.Nwp a Z ≤ 2 * c.C_pin_c * (c.Bwp * a ^ (c.Dbase + 9)) :=
            mul_le_mul_of_nonneg_left hNwp (by have := c.hCpinc0; positivity)
        _ = 2 * c.C_pin_c * c.Bwp * a ^ (c.Dbase + 9) := by ring
    linarith only [h1, h2]
  have hD9_11 : a ^ (c.Dbase + 9) ≤ a ^ c.Dpin := hpow_mono (by unfold Dpin; linarith)
  have hD0_11 : a ^ c.Dbase ≤ a ^ c.Dpin := hpow_mono (by unfold Dpin; linarith)
  refine ⟨hMst9.trans (mul_le_mul_of_nonneg_left hD9_11 c.Bst_nonneg),
    hMpin9.trans (mul_le_mul_of_nonneg_left hD9_11 c.Bpin_nonneg), ?_⟩
  have hsqZ : Real.sqrt Z ≤ Real.sqrt c.K0 * a := by
    calc Real.sqrt Z ≤ Real.sqrt (c.K0 * a) := Real.sqrt_le_sqrt hZ_le
      _ = Real.sqrt c.K0 * Real.sqrt a := Real.sqrt_mul c.K0_nonneg a
      _ ≤ Real.sqrt c.K0 * a := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr ha1)) (Real.sqrt_nonneg _)
  have htE1 : 20 * Real.sqrt Z * c.Mst a Z ≤ 20 * Real.sqrt c.K0 * c.Bst * a ^ c.Dpin := by
    calc 20 * Real.sqrt Z * c.Mst a Z
        ≤ 20 * (Real.sqrt c.K0 * a) * (c.Bst * a ^ (c.Dbase + 9)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqZ (by norm_num)) hMst9 (c.Mst_nonneg ha hZ0) (by positivity)
      _ = 20 * Real.sqrt c.K0 * c.Bst * (a * a ^ (c.Dbase + 9)) := by ring
      _ = 20 * Real.sqrt c.K0 * c.Bst * a ^ (c.Dbase + 10) := by rw [hmul1]; ring_nf
      _ ≤ 20 * Real.sqrt c.K0 * c.Bst * a ^ c.Dpin :=
          mul_le_mul_of_nonneg_left (hpow_mono (by unfold Dpin; linarith))
            (by have := c.Bst_nonneg; positivity)
  have htE2 : 20 * c.Mpin a Z ≤ 20 * c.Bpin * a ^ c.Dpin := by
    have := hMpin9.trans (mul_le_mul_of_nonneg_left hD9_11 c.Bpin_nonneg); linarith only [this]
  have htE3 : c.Mord a ≤ c.Bord * a ^ c.Dpin := hMord.trans (mul_le_mul_of_nonneg_left hD0_11 c.Bord_nonneg)
  have htE4 : 4 * c.Mbar a ≤ 4 * c.Bbar * a ^ c.Dpin := by
    have := hMbar.trans (mul_le_mul_of_nonneg_left hD0_11 c.Bbar_nonneg); linarith only [this]
  have htE5 : 2 * c.Mrem a ≤ 2 * c.Brem * a ^ c.Dpin := by
    have := hMrem.trans (mul_le_mul_of_nonneg_left hD0_11 c.Brem_nonneg); linarith only [this]
  unfold BE; linarith only [htE1, htE2, htE3, htE4, htE5]

end PreLowConsts

set_option maxHeartbeats 1500000 in
/-- **Per-point prepared gain (Steps 2–5)**: at a single spectral point `z ∈ nonEig 𝓛` with
`‖z‖ ≤ 2 * c.Bz * a` and `-(a / 8) ≤ z.re`, combines `BurnRows3c.coarse_bound_on_three`,
`prelow_step2_hot_and_remote`, `prelow_step3_and_4_point`, and `prelow_step5_weighted_fuel`
to bound `R10.stripSup`, `a^{-1/4} ‖√E (Q_p (R z g)).1‖`, and `|ℓ (R z g)|` by
`c.B* * a ^ c.Dpin / P`. -/
private theorem prelow_point_gain {β : ℝ} {y : V5}
    (c : PreLowConsts)
    (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    (hPE : Pr.E = profE K K' β ν y)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    {P Ps M_obs H Kg s Z : ℝ}
    {z : ℂ} {R : ℂ → (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hP_eq : P = Pstar a)
    (hP12 : (10 : ℝ) ^ 12 ≤ P) (hPs12 : (10 : ℝ) ^ 12 ≤ Ps)
    (hP_Ps1 : P ≤ 2 * Ps) (hP_Ps2 : Ps ≤ 2 * P)
    (hP_exp : Real.exp (a / 2) ≤ P)
    (haP : a ≤ P / 1000) (haPs : a ≤ Ps / 1000)
    (hH6 : 6 ≤ H)
    (hZ10 : 10 ≤ Z) (hZPs : Z ≤ Ps / 100) (hZ_le : Z ≤ c.K0 * a)
    (hεrel_half : c.C_rel * a ^ 6 / Ps ≤ 1 / 2)
    (hz_norm : ‖z‖ ≤ 2 * c.Bz * a) (hzP : ‖z‖ ≤ P) (hzPs : ‖z‖ ≤ Ps) (hzre : -(P / 4) ≤ z.re)
    (hcoer : ((1 - ν) / 2) * a * (3 * a - 1) + z.re - Pr.μ ≥ a)
    (hs1 : 1 ≤ s) (hs_Kg : xof P innerC0 (Kg * Real.log P) ≤ s)
    (hs_xh : s + 1 / P ≤ xof Ps innerC0 Z) (hxh_74 : xof Ps innerC0 Z + 1 / P ≤ 7 / 4)
    (hxc_lo : 3 / 4 ≤ xof Ps innerC0 (-Z)) (hxh_hi : xof Ps innerC0 Z ≤ 5 / 4)
    (hxc_gauss : 1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z))
    (hstrip_in_amp : xof Ps innerC0 (-Z) - 1 / (4 * a) ≥ 1 - 1 / (2 * a) ∧
      xof Ps innerC0 Z + 1 / (4 * a) ≤ 1 + 1 / (2 * a))
    (hobs_sub : R10.obsStrip P M_obs ⊆ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z))
    (hE_glob : ∀ x > 0, Pr.E x ≤ 4 * P ^ 2)
    (hF_glob : ∀ x > 0, Pr.F x ≤ 16 * P ^ 3)
    (hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2)
    (hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))))
    (hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20))
    (hE_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(40 : ℝ)))
    (hE_core : ∀ x ∈ Ioc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z), Pr.E x ≤ Ps ^ 2)
    (hcold_EF : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - 1 / (4 * a)) (xof Ps innerC0 (-Z)),
      Pr.E x ≤ 1 ∧ Pr.F x ≤ 1)
    (hhot_EF : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + 1 / (4 * a)),
      Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1)
    (hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (xof Ps innerC0 Z - 1 / P - s))) ≤ P ^ (-H - 20))
    (hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20))
    (hrel : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ K K' β ν y Ps η / innerQ η - 1| +
        |momF K K' β ν y Ps η / innerTheta η - 1| +
        |asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1| ≤ c.C_rel * a ^ 6 / Ps ∧
      |asmW' K K' β ν y (1 + (η - innerC0) / Ps) / Ps - thw η| ≤ c.C_rel * a ^ 6 / Ps)
    (hW_den : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η|)
    (hcold_Y1' : fundY1' (-Z) ≤ 1 / Ps)
    (hR_ord : ‖R z‖ ≤ c.C_ord * a ^ c.D_ord)
    (hR_amp : ∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)), ∀ g : 𝓗 × 𝓗,
      ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ c.C_amp * a ^ c.D_amp * Real.sqrt P * ‖g‖)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_sub : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z))
    {Fa : 𝓗 × 𝓗} (hFa_dom : R10.pairFormDomain ha Fa)
    (hFa_rep1 : ∀ x, 0 ≤ x → ouRep ha Fa.1 x = ((-(x * asmF' K K' β ν y x) : ℝ) : ℂ))
    (hFa_rep2 : ∀ x, 0 ≤ x → ouRep ha Fa.2 x = ((-(x * asmW' K K' β ν y x) - 2 : ℝ) : ℂ))
    (hFa_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), ‖ouRep ha Fa.1 x‖ ≤ 90 * P)
    (hFa_strip : ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      |-(x * asmF' K K' β ν y x)| ≤ 90 * P ∧ |-(x * asmW' K K' β ν y x) - 2| ≤ 90 * P)
    (hFa_hot : ∀ x ∈ Ioi (xof Ps innerC0 Z), Pr.E x * ‖ouRep ha Fa.1 x‖ ^ 2 ≤ 1)
    (hpin_den : (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)|)
    (hCpinc : 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) ≤ c.C_pin_c)
    {g : 𝓗 × 𝓗} (hg : R10.PreparedLow P H c.J Kg (c.N a) g) :
    R10.pairFormDomain ha (R z g) ∧
    R10.stripSup ha P M_obs (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) ≤
      2 * c.Bst * a ^ c.Dpin / P ∧
    a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1‖ ≤
      c.BE * a ^ c.Dpin / P ∧
    ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ c.Bpin * a ^ c.Dpin / P := by
  have hP0 : 0 < P := by linarith only [hP12]
  have hPs0 : 0 < Ps := by linarith only [hPs12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  have hZ0 : 0 ≤ Z := by linarith only [hZ10]
  have hsqP1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP1
  have hN0 : 0 ≤ c.N a := c.N_nonneg ha
  let U : (ouDomain ha).prod (ouDomain ha) := ⟨R z g, HR.mem z hzR g⟩
  have hU_eq : z • (U : 𝓗 × 𝓗) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U = g := HR.right z hzR g
  have hU_dom : R10.pairFormDomain ha (R z g) := R10.pairFormDomain.of_ouDomain U.2
  obtain ⟨gu, gv, hguc, hgvc, hgu_ae, hgv_ae, hg3, hgu_tail_raw⟩ := hg.exists_rep
  have hgn : ‖g‖ ≤ c.N a / Real.sqrt P := hg.norm_le
  -- Ordinary bound & local amplitude on `[1 - 1/(2a), 1 + 1/(2a)]`
  have hMord0 : 0 ≤ c.Mord a := c.Mord_nonneg ha
  have hUn : ‖(U : 𝓗 × 𝓗)‖ ≤ c.C_ord * a ^ c.D_ord * (c.N a / Real.sqrt P) :=
    ((R z).le_opNorm g).trans (mul_le_mul hR_ord hgn (norm_nonneg g) (by have := c.hCord0; positivity))
  have hU1_n : ‖(U : 𝓗 × 𝓗).1‖ ≤ c.Mord a := by
    have h1 := (le_max_left ‖(U : 𝓗 × 𝓗).1‖ ‖(U : 𝓗 × 𝓗).2‖).trans hUn
    have h2 : c.N a / Real.sqrt P ≤ c.N a := div_le_self hN0 hsqP1
    have h3 : c.C_ord * a ^ c.D_ord * (c.N a / Real.sqrt P) ≤ c.C_ord * a ^ c.D_ord * c.N a :=
      mul_le_mul_of_nonneg_left h2 (by have := c.hCord0; positivity)
    unfold PreLowConsts.Mord; linarith only [h1, h3, hN0]
  have hU2_n : ‖(U : 𝓗 × 𝓗).2‖ ≤ c.Mord a := by
    have h1 := (le_max_right ‖(U : 𝓗 × 𝓗).1‖ ‖(U : 𝓗 × 𝓗).2‖).trans hUn
    have h2 : c.N a / Real.sqrt P ≤ c.N a := div_le_self hN0 hsqP1
    have h3 : c.C_ord * a ^ c.D_ord * (c.N a / Real.sqrt P) ≤ c.C_ord * a ^ c.D_ord * c.N a :=
      mul_le_mul_of_nonneg_left h2 (by have := c.hCord0; positivity)
    unfold PreLowConsts.Mord; linarith only [h1, h3, hN0]
  have hg1_n : ‖g.1‖ ≤ c.Mord a :=
    hg.hnorm_fst.trans ((div_le_self hN0 hsqP1).trans (by
      unfold PreLowConsts.Mord
      have hnn : 0 ≤ c.C_ord * a ^ c.D_ord := mul_nonneg c.hCord0 (Real.rpow_nonneg ha.le _)
      nlinarith only [hN0, hnn]))
  have hg2_n : ‖g.2‖ ≤ c.Mord a :=
    hg.hnorm_snd.trans ((div_le_self hN0 hsqP1).trans (by
      unfold PreLowConsts.Mord
      have hnn : 0 ≤ c.C_ord * a ^ c.D_ord := mul_nonneg c.hCord0 (Real.rpow_nonneg ha.le _)
      nlinarith only [hN0, hnn]))
  have hNamp0 : 0 ≤ c.Namp a := c.Namp_nonneg ha
  have hamp_Icc : ∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)),
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ c.Namp a ∧ ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ c.Namp a := fun x hx => by
    have h1 := (hR_amp x hx g).trans (mul_le_mul_of_nonneg_left hgn (by have := c.hCamp0; positivity))
    have h2 : c.C_amp * a ^ c.D_amp * Real.sqrt P * (c.N a / Real.sqrt P) = c.Namp a := by
      unfold PreLowConsts.Namp; field_simp [(Real.sqrt_pos.mpr hP0).ne']
    rw [h2] at h1
    exact ⟨by linarith only [h1, norm_nonneg (ouRep ha (R z g).2 x)],
      by linarith only [h1, norm_nonneg (ouRep ha (R z g).1 x)]⟩
  -- Step 2a: Coarse bound on `[0, 3]`
  have hMc0 : 0 ≤ c.Mc a := c.Mc_nonneg ha
  have hcoarse : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ c.Mc a * P ^ 8 ∧ ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ c.Mc a * P ^ 8 := fun x hx => by
    have h1 := coarse_bound_on_three Pr ha ha1 hν1 hν2.le hν0 hμ0 hμ1 hP1 hP_exp
      (by linarith only [haP, hP0]) hMord0 hzP hE_glob hF_glob U hU_eq hU1_n hU2_n hg1_n hg2_n x hx
    exact ⟨by linarith only [h1.1, show 20 * P ^ 8 * c.Mord a = c.Mc a * P ^ 8 by unfold PreLowConsts.Mc; ring],
      by linarith only [h1.2, show 20 * P ^ 8 * c.Mord a = c.Mc a * P ^ 8 by unfold PreLowConsts.Mc; ring]⟩
  -- Step 2b: Hot Kato barrier and remote tail
  have hMbar0 : 0 ≤ c.Mbar a := c.Mbar_nonneg ha
  have hMhd0 : 0 ≤ c.Mhd a := c.Mhd_nonneg ha
  have hMhd'0 : 0 ≤ c.Mhd' a := c.Mhd'_nonneg ha
  obtain ⟨hbar_sub, htrace_xh, _, hrem_fin⟩ :=
    prelow_step2_hot_and_remote Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc hP12 haP hH6 c.hJ0
      hN0 hMord0 hMc0 hzP hzre hcoer hs1 hs_xh hxh_74 hE_s3 hF_s3 hF_74 hexp_xh hexp_end
      U hU_eq hguc hgvc hgu_ae hgv_ae
      (fun x hx => hgu_tail_raw x (by linarith only [hs1, hx]) (hs_Kg.trans hx))
      hU2_n hcoarse
  have hMbar_eq : 4001 * c.Mc a + 4000 * (4 : ℝ) ^ c.J * c.N a = c.Mbar a := rfl
  have hMhd_eq : 4001 * c.Mc a + 4000 * (4 : ℝ) ^ c.J * c.N a + (4 : ℝ) ^ c.J * c.N a + c.Mc a = c.Mhd a := rfl
  -- Step 3 & 4: Inner reduction of order and pin cancellation
  let xc := xof Ps innerC0 (-Z)
  let xh := xof Ps innerC0 Z
  let h_end : ℝ := 1 / (4 * a)
  have hhend0 : 0 < h_end := by positivity
  have hxc_h : 1 / 2 ≤ xc - h_end := by
    have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
    linarith only [hstrip_in_amp.1, h12a]
  have hxh_h : xh + h_end ≤ 3 / 2 := by
    have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
    linarith only [hstrip_in_amp.2, h12a]
  have hamp_strip : ∀ x ∈ Icc (xc - h_end) (xh + h_end),
      ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ c.Namp a ∧ ‖ouRep ha (U : 𝓗 × 𝓗).2 x‖ ≤ c.Namp a := fun x hx =>
    hamp_Icc x ⟨hstrip_in_amp.1.trans hx.1, hx.2.trans hstrip_in_amp.2⟩
  have hhot_u_adj : ∀ x ∈ Icc xh (xh + h_end), ‖ouRep ha (U : 𝓗 × 𝓗).1 x‖ ≤ c.Mhd' a * Ps ^ (-(4 : ℝ)) := by
    intro x hx
    have hx_bar : x ∈ Icc (xh - 1 / P) (9 / 4) := by
      have h1P : (0 : ℝ) < 1 / P := by positivity
      exact ⟨by linarith only [hx.1, h1P], by linarith only [hx.2, hxh_h]⟩
    have h1 := hbar_sub x hx_bar
    rw [hMbar_eq] at h1
    have hP_Ps4 : P ^ (-H - 2) ≤ Ps ^ (-(4 : ℝ)) := by
      have hH8 : P ^ (-H - 2) ≤ P ^ (-(8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
      have h4 : P ^ (-(8 : ℝ)) = (1 / P ^ 4) * (1 / P ^ 4) := by
        rw [Real.rpow_neg hP0.le, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; field_simp
      have hPs4 : Ps ^ (-(4 : ℝ)) = 1 / Ps ^ 4 := by
        rw [Real.rpow_neg hPs0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      rw [h4] at hH8; rw [hPs4]
      refine hH8.trans ?_
      have hPs2P : Ps ^ 4 ≤ 16 * P ^ 4 := by
        have := pow_le_pow_left₀ hPs0.le hP_Ps2 4
        linarith only [this, show (2 * P) ^ 4 = 16 * P ^ 4 by ring]
      have h16 : (16 : ℝ) ≤ P ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 4; norm_num at this; linarith only [this]
      rw [mul_comm, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (pow_pos hPs0 4)]
      calc 1 * Ps ^ 4 ≤ 16 * P ^ 4 := by linarith only [hPs2P]
        _ ≤ P ^ 4 * P ^ 4 := mul_le_mul_of_nonneg_right h16 (pow_nonneg hP0.le 4)
        _ = 1 * (P ^ 4 * P ^ 4) := (one_mul _).symm
    have hMle : c.Mbar a ≤ c.Mhd' a := by
      unfold PreLowConsts.Mhd' PreLowConsts.Mhd
      have : 0 ≤ (4 : ℝ) ^ c.J * c.N a := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hN0
      linarith only [hMbar0, hMc0, this]
    exact h1.trans (mul_le_mul hMle hP_Ps4 (Real.rpow_nonneg hP0.le _) hMhd'0)
  have hhot_tr : ‖ouRep ha (U : 𝓗 × 𝓗).1 xh‖ ≤ c.Mhd' a / Ps ^ 2 ∧
      Ps⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖ ≤ c.Mhd' a / Ps ^ 2 := by
    rw [hMhd_eq] at htrace_xh
    have hP_m2 : P ^ (-H - 2) ≤ 1 / P ^ 2 := by
      have h1 : P ^ (-H - 2) ≤ P ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
      rwa [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at h1
    have hinv2 : 1 / P ^ 2 ≤ 4 / Ps ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hP0) (sq_pos_of_pos hPs0)]
      have : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hP_Ps2, hPs0, hP0]
      linarith only [this]
    have h60 : 60 * c.Mhd a * P ^ (-H - 2) ≤ c.Mhd' a / Ps ^ 2 := by
      calc 60 * c.Mhd a * P ^ (-H - 2) ≤ 60 * c.Mhd a * (4 / Ps ^ 2) :=
            mul_le_mul_of_nonneg_left (hP_m2.trans hinv2) (by positivity)
        _ = c.Mhd' a / Ps ^ 2 := by unfold PreLowConsts.Mhd'; ring
    have hPs_2P : Ps⁻¹ ≤ 2 * P⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, show 2 * (1 / P) = 2 / P by ring,
        div_le_div_iff₀ hPs0 hP0]; linarith only [hP_Ps1]
    constructor
    · linarith only [htrace_xh, h60, mul_nonneg (inv_nonneg.mpr hP0.le) (norm_nonneg (ouRepD ha (U : 𝓗 × 𝓗).1 xh))]
    · have h2 : P⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖ ≤ 60 * c.Mhd a * P ^ (-H - 2) := by
        linarith only [htrace_xh, norm_nonneg (ouRep ha (U : 𝓗 × 𝓗).1 xh)]
      have hPs_P : Ps⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖ ≤ 2 * (P⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖) := by
        calc Ps⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖ ≤ (2 * P⁻¹) * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖ :=
              mul_le_mul_of_nonneg_right hPs_2P (norm_nonneg _)
          _ = 2 * (P⁻¹ * ‖ouRepD ha (U : 𝓗 × 𝓗).1 xh‖) := by ring
      have hP_m4 : 2 * (60 * c.Mhd a * P ^ (-H - 2)) ≤ c.Mhd' a / Ps ^ 2 := by
        have hP_m3 : P ^ (-H - 2) ≤ 1 / (2 * P ^ 2) := by
          have h1 : P ^ (-H - 2) ≤ P ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hH6])
          rw [Real.rpow_neg hP0.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at h1
          refine h1.trans ?_; rw [div_le_div_iff₀ (pow_pos hP0 3) (by positivity)]
          nlinarith only [hP12, sq_nonneg P]
        calc 2 * (60 * c.Mhd a * P ^ (-H - 2)) ≤ 2 * (60 * c.Mhd a * (1 / (2 * P ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_m3 (by positivity)) zero_le_two
          _ = 60 * c.Mhd a * (1 / P ^ 2) := by ring
          _ ≤ 60 * c.Mhd a * (4 / Ps ^ 2) := mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = c.Mhd' a / Ps ^ 2 := by unfold PreLowConsts.Mhd'; ring
      exact hPs_P.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans hP_m4)
  have hNz0 : 0 ≤ c.Nz a := c.Nz_nonneg ha
  have hzN : ‖z‖ * c.Namp a ≤ c.Nz a := mul_le_mul_of_nonneg_right hz_norm hNamp0
  obtain ⟨hpin_34, hQp_34⟩ := prelow_step3_and_4_point Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc hPE hPF
    hP0 hPs12 hP_Ps1 hP_Ps2 haPs hZ10 hZPs hhend0 le_rfl hNamp0 hN0 hNz0 hMhd'0
    (by have := c.hCrel0; positivity : 0 ≤ c.C_rel * a ^ 6) hεrel_half hzN hzPs hxc_lo hxh_hi hxc_h hxh_h
    hrel hW_den hcold_Y1' hcold_EF hhot_EF U hU_eq hguc hgvc hgu_ae hgv_ae hg3
    hamp_strip hhot_u_adj hhot_tr hω hωs hpin_sub hFa_dom hFa_rep1 hFa_rep2 hFa_strip
    hpin_den hCpinc c.hCpinc0
  -- Step 5: Weighted fuel output
  have hMst0 : 0 ≤ c.Mst a Z := c.Mst_nonneg ha hZ0
  have hMpin0 : 0 ≤ c.Mpin a Z := c.Mpin_nonneg ha hZ0
  have hMrem0 : 0 ≤ c.Mrem a := c.Mrem_nonneg ha
  have hNwp_eq : c.Nwp a Z =
      PreLowConsts.Cred * ((1 + Z) ^ 2 * c.Nftot a Z + Z * (c.Nep a + c.Namp a) + 3 * c.Mhd' a) +
        2 * Z ^ 2 * c.Ncs a + c.Nd0 a Z +
        (c.Namp a / (-fundY1 0)) * (Z + 4 + 3 * (c.C_rel * a ^ 6)) := rfl
  have hpin_Mpin : ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ c.Mpin a Z / P := by
    refine hpin_34.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    have hNwp0 : 0 ≤ c.Nwp a Z := c.Nwp_nonneg ha hZ0
    have hdiv : 2 * c.C_pin_c * c.Nwp a Z / Ps ≤ 2 * c.C_pin_c * c.Nwp a Z :=
      div_le_self (by have := c.hCpinc0; positivity) hPs1
    show 2 * (c.Namp a / (-fundY1 0)) + 2 * c.C_pin_c * c.Nwp a Z / Ps ≤ c.Mpin a Z
    unfold PreLowConsts.Mpin; linarith only [hdiv]
  have hxc_xh : xc < xh := by
    dsimp only [xc, xh]; unfold xof
    linarith only [div_lt_div_of_pos_right (show -Z - innerC0 < Z - innerC0 by linarith only [hZ10]) hPs0]
  have hxc_len : xh - xc ≤ 4 * Z / Ps := by
    dsimp only [xc, xh]; unfold xof
    have e : 1 + (Z - innerC0) / Ps - (1 + (-Z - innerC0) / Ps) = 2 * Z / Ps := by ring
    rw [e]; exact div_le_div_of_nonneg_right (by linarith only [hZ10]) hPs0.le
  have hE_hot : ∀ x ∈ Ioc xh 2, Pr.E x ≤ 4 * P ^ 2 := fun x hx =>
    hE_glob x (by linarith only [hxc_lo, hxc_xh, hx.1])
  have hu_hot : ∀ x ∈ Ioc xh 2, ‖ouRep ha (R z g).1 x‖ ≤ c.Mbar a / P ^ 2 := fun x hx => by
    have h1P : (0 : ℝ) < 1 / P := by positivity
    have h1 := hbar_sub x ⟨by linarith only [hx.1, h1P], by linarith only [hx.2]⟩
    rw [hMbar_eq] at h1
    have hP_m2 : P ^ (-H - 2) ≤ 1 / P ^ 2 := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hP1 (show -H - 2 ≤ -(2 : ℝ) by linarith only [hH6])
      rwa [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at h2
    calc ‖ouRep ha (R z g).1 x‖ ≤ c.Mbar a * P ^ (-H - 2) := h1
      _ ≤ c.Mbar a * (1 / P ^ 2) := mul_le_mul_of_nonneg_left hP_m2 hMbar0
      _ = c.Mbar a / P ^ 2 := by ring
  have hu_rem : ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖ouRep ha (R z g).1 x‖ ^ 2 ≤ c.Mrem a ^ 2 / P ^ 2 := by
    have hCJ_eq : 3 * (Nat.factorial (Nat.ceil (2 * c.J)) : ℝ) * Real.exp 2 = c.CJ := rfl
    rw [hMhd_eq, hCJ_eq] at hrem_fin
    have h1 : ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖ouRep ha (R z g).1 x‖ ^ 2 ≤
        (400000 * c.Mhd a ^ 2 + 2 * c.CJ * c.N a ^ 2 + 2 * c.Mord a ^ 2) * P ^ (-(2 * H)) := by
      have hnn : 0 ≤ (a / 2) * ∫ x in Ioi (2 : ℝ), ouW a x * ‖ouRep ha (R z g).1 x‖ ^ 2 :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x _ =>
          mul_nonneg (ouW_pos a x).le (sq_nonneg _))
      linarith only [hrem_fin, hnn]
    have h2 : 400000 * c.Mhd a ^ 2 + 2 * c.CJ * c.N a ^ 2 + 2 * c.Mord a ^ 2 ≤ c.Mrem a ^ 2 := by
      have hCJ0 : 0 ≤ c.CJ := c.CJ_nonneg
      have hsq : (2 * Real.sqrt c.CJ * c.N a) ^ 2 = 4 * c.CJ * c.N a ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCJ0]; ring
      have ha_t : 0 ≤ 650 * c.Mhd a := by positivity
      have hb_t : 0 ≤ 2 * Real.sqrt c.CJ * c.N a := by positivity
      have hc_t : 0 ≤ 2 * c.Mord a := by positivity
      unfold PreLowConsts.Mrem
      calc 400000 * c.Mhd a ^ 2 + 2 * c.CJ * c.N a ^ 2 + 2 * c.Mord a ^ 2
          ≤ (650 * c.Mhd a) ^ 2 + (2 * Real.sqrt c.CJ * c.N a) ^ 2 + (2 * c.Mord a) ^ 2 := by
            nlinarith only [hsq, sq_nonneg (c.Mhd a), sq_nonneg (c.N a), sq_nonneg (c.Mord a), hCJ0]
        _ ≤ (650 * c.Mhd a + 2 * Real.sqrt c.CJ * c.N a + 2 * c.Mord a) ^ 2 := by
            nlinarith only [ha_t, hb_t, hc_t]
    have hP2H : P ^ (-(2 * H)) ≤ 1 / P ^ 2 := by
      calc P ^ (-(2 * H)) ≤ P ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hP1 (show -(2 * H) ≤ -(2 : ℝ) by linarith only [hH6])
        _ = 1 / P ^ 2 := by
            rw [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
    calc ∫ x in Ioi (2 : ℝ), Pr.E x * ouW a x * ‖ouRep ha (R z g).1 x‖ ^ 2
        ≤ c.Mrem a ^ 2 * (1 / P ^ 2) :=
          h1.trans (mul_le_mul h2 hP2H (Real.rpow_nonneg hP0.le _) (sq_nonneg _))
      _ = c.Mrem a ^ 2 / P ^ 2 := by ring
  have hQp_Mst : ∀ x ∈ Icc xc xh,
      ‖ouRep ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).1 x‖ ≤ c.Mst a Z / Ps ∧
      ‖ouRep ha (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)).2 x‖ ≤ c.Mst a Z / Ps :=
    fun x hx => hQp_34 x hx
  have hstep5 := prelow_step5_weighted_fuel Pr ha ha1 hP12 hPs12 hP_Ps1 hP_Ps2
    (by linarith only [hZ10]) (by linarith only [hxc_lo]) hxc_xh (by linarith only [hxh_hi])
    hxc_len hxc_gauss hMst0 hMpin0 hMord0 hMbar0 hMrem0 hP_eq hU_dom hFa_dom
    hpin_Mpin hU1_n (fun x hx => (hQp_Mst x hx).1) hE_cold hE_core hE_hot hFa_cold hFa_hot
    hu_hot hu_rem
  -- Final polynomial conversion via `PreLowConsts.poly_arith`
  obtain ⟨hBst, hBpin, hBE⟩ := c.poly_arith ha ha1 hZ10 hZ_le
  have hinv_Ps : 1 / Ps ≤ 2 / P := by rw [div_le_div_iff₀ hPs0 hP0]; linarith only [hP_Ps1]
  refine ⟨hU_dom, ?_, ?_, ?_⟩
  · refine R10.stripSup_le (by have := c.Bst_nonneg; positivity) fun x hx => ?_
    obtain ⟨h1, h2⟩ := hQp_Mst x (hobs_sub hx)
    have hMst_P : c.Mst a Z / Ps ≤ 2 * c.Bst * a ^ c.Dpin / P := by
      calc c.Mst a Z / Ps = c.Mst a Z * (1 / Ps) := by ring
        _ ≤ (c.Bst * a ^ c.Dpin) * (2 / P) :=
            mul_le_mul hBst hinv_Ps (by positivity) (by have := c.Bst_nonneg; positivity)
        _ = 2 * c.Bst * a ^ c.Dpin / P := by ring
    exact ⟨h1.trans hMst_P, h2.trans hMst_P⟩
  · exact hstep5.trans (div_le_div_of_nonneg_right hBE hP0.le)
  · exact hpin_Mpin.trans (div_le_div_of_nonneg_right hBpin hP0.le)

end PointAssembly

/-! ### Section 3: Theorem `prelowv4:theorem` for the constructed family -/

section PreLowTheoremFamily

/-- Constant comparison `Pstar a ≤ 2 * Ps` and `Ps ≤ 2 * Pstar a` from `asm_scale` (local copy). -/
private lemma scale_Ps_comparable' {β ν Ps : ℝ} {y : V5}
    (Fa : AsmFacts K K' β ν y) (hβ_exp20 : Real.exp 20 ≤ β)
    (hratio : |Ps / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    Pstar y.2.2.2.1 ≤ 2 * Ps ∧ Ps ≤ 2 * Pstar y.2.2.2.1 := by
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp20
  have hlog20 : 20 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp20
  have hcz : (10 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [hlog20]
  have hcz5 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hcz 5; norm_num at this ⊢; exact this
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 10 ^ 5 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by have := Fa.hε0; positivity)
    linarith only [h1, Fa.hsmall]
  have hP0 := Fa.Pb_pos
  have h1 := (abs_le.mp (hratio.trans hεs)).1
  have h2 := (abs_le.mp (hratio.trans hεs)).2
  rw [div_sub_one hP0.ne', le_div_iff₀ hP0] at h1
  rw [div_sub_one hP0.ne', div_le_iff₀ hP0] at h2
  exact ⟨by linarith only [h1, hP0], by linarith only [h2, hP0]⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem `prelowv4:theorem` (Fixed-low prepared gain)** for the constructed family
(paper lines 11556–11578):
for fixed `ν ∈ [1/2, 1)`, compact `𝒵 ⊆ {ζ : ℂ | Re ζ > -1/32, ζ ∉ {0, 1, 2}}`, `0 < ρ < 1/32`,
observation width `M ≥ 0`, pin weight `ω` (continuous, vanishing for `|η| ≥ 1`, `∫ ω ϑ' ≠ 0`),
and prepared parameters `H ≥ 6`, `J ≥ 0`, `Kg ≥ 0`, `C_N ≥ 0`, `D_N ≥ 0`:
there exist a scaled neighborhood radius `δ > 0`, constants `C_Q, C_pin, D_pin, C_filt, D_filt ≥ 0`,
and `β₀` such that for all `β ≥ β₀`:
1. The central pole splitting `Π = Π_s + Π_amp` (each rank 1), analytic extension
   `SQ z = cauchyRes R 0 (ρ * a) z` on `ball 0 (ρ * a)` agreeing with `R z * (1 - (Π_s + Π_amp))`
   on `ball 0 (ρ * a) ∩ nonEig 𝓛`, pin normalization `pinNormDenom ≠ 0`, and `F_a ∈ pairFormDomain`
   all hold;
2. For EVERY prepared source `g` obeying `R10.PreparedLow P H J Kg (C_N * a ^ D_N) g`:
   * **(`prelowv4:conclusion` on `Metric.thickening δ 𝒵`, hence on `𝒵` and its scaled neighborhood)**:
     for every `ζ ∈ Metric.thickening δ 𝒵` with `z = a * ζ`:
     `z ∈ nonEig 𝓛`, `R z g ∈ pairFormDomain`, and
     `‖Q_p (R z g)‖_{Y₀} + |ℓ (R z g)| ≤ (C_Q + C_pin) * a ^ D_pin / P`;
   * **(Joint central pole removal on `|z| ≤ ρ a / 2`)**:
     for every `z ∈ closedBall 0 (ρ * a / 2)`:
     `SQ z g ∈ pairFormDomain`, and
     `‖Q_p (SQ z g)‖_{Y₀} + |ℓ (SQ z g)| ≤ 2 * (C_Q + C_pin) * a ^ D_pin / P`;
   * **(Filtered output triple `(W_z, k_z, v_z)` on `|z| ≤ ρ a / 2`)**:
     for every `z ∈ closedBall 0 (ρ * a / 2)`:
     `‖(W_z, k_z, v_z)‖_{Y₀ × ℂ²} ≤ C_filt * a ^ D_filt / P`. -/
theorem prelowv4_theorem_family (hF : ColdFamily K K') {ν ρ M H J Kg C_N D_N : ℝ}
    {𝒵 : Set ℂ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (h𝒵_c : IsCompact 𝒵)
    (h𝒵_sub : ∀ ζ ∈ 𝒵, -(1 / 32 : ℝ) < ζ.re ∧ ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ≠ 2)
    (hρ0 : 0 < ρ) (hρ32 : ρ < 1 / 32)
    (hM0 : 0 ≤ M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (_hKg0 : 0 ≤ Kg)
    (hCN0 : 0 ≤ C_N) (hDN0 : 0 ≤ D_N)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ δ C_Q C_pin D_pin C_filt D_filt : ℝ,
      0 < δ ∧ 0 ≤ C_Q ∧ 0 ≤ C_pin ∧ 0 ≤ D_pin ∧ 0 ≤ C_filt ∧ 0 ≤ D_filt ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
          (lamS lamA : ℝ) (projS projA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          let projC := rieszP R 0 (ρ * a)
          let Q := (1 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) - projC
          let SQ := cauchyRes R 0 (ρ * a)
          let Fa := R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          -- 1. Central splitting and analytic continuation
          sphere (0 : ℂ) (ρ * a) ⊆ nonEig 𝓛 ∧
          lamS ≠ lamA ∧ |lamS| < ρ * a ∧ |lamA| < ρ * a ∧
          projC = projS + projA ∧
          Module.finrank ℂ (LinearMap.range (projS :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (projA :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
              (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
          DifferentiableOn ℂ SQ (ball (0 : ℂ) (ρ * a)) ∧
          (∀ z ∈ ball (0 : ℂ) (ρ * a), z ∈ nonEig 𝓛 → SQ z = R z * Q) ∧
          R10.pinNormDenom ω P (asmW' K K' β ν y) ≠ 0 ∧
          R10.pairFormDomain ha Fa ∧
          -- 2. Prepared gain on the scaled neighborhood `Metric.thickening δ 𝒵`
          (∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
            R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
            (∀ ζ ∈ Metric.thickening δ 𝒵,
              let z : ℂ := (a : ℂ) * ζ
              z ∈ nonEig 𝓛 ∧
              R10.pairFormDomain ha (R z g) ∧
              R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (R z g)) +
                ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤
                (C_Q + C_pin) * a ^ D_pin / P) ∧
            -- 3. Joint central pole removal on `|z| ≤ ρ a / 2`
            (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
              R10.pairFormDomain ha (SQ z g) ∧
              R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y) Fa (SQ z g)) +
                ‖R10.pinX ha ω P (asmW' K K' β ν y) (SQ z g)‖ ≤
                2 * (C_Q + C_pin) * a ^ D_pin / P) ∧
            -- 4. Filtered triple `(W_z, k_z, v_z)` on `|z| ≤ ρ a / 2`
            (∀ z ∈ closedBall (0 : ℂ) (ρ * a / 2),
              R10.y0C2Norm ha Pr P M
                (R10.filterTriple ha ω P (asmW' K K' β ν y) Fa z (SQ z g)) ≤
                C_filt * a ^ D_filt / P)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- 1. Compact thickening & annulus covering
  obtain ⟨δ, ρ_Z, B_Z, ε_Z, hδ0, hρZ0, hρZ1, hBZ, hεZ0, hεZ2, hcov⟩ :=
    compact_thickening_annulus h𝒵_c h𝒵_sub hρ0 hρ32
  -- 2. All family prerequisites (NO `set` after family hypotheses!)
  obtain ⟨M₁, hM₁def⟩ : ∃ M₁ : ℝ, M₁ = max M 1 := ⟨_, rfl⟩
  have hM₁_pos : 0 < M₁ := by rw [hM₁def]; linarith [le_max_right M 1]
  have hM_le_M₁ : M ≤ M₁ := by rw [hM₁def]; exact le_max_left M 1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_bl, hbl⟩ :=
    burnlowv4_theorem_family hF hν1 hν2 hρ0 hρ32.le hM0 hω hωs hd₀
  obtain ⟨C_ord, D_ord, C_amp, D_amp, hCord0, hDord0, hCamp0, hDamp0, β_amp, hamp_fam⟩ :=
    prelow_local_amplitude_family hF hν1 hν2 hρZ0 hρZ1 hBZ hεZ0 hεZ2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 40 (by norm_num)
  obtain ⟨K_Z, hKZdef⟩ : ∃ K_Z : ℝ,
      K_Z = max (max KN (4 / (-fundY1 0))) (4 * (max M₁ (max Kg 6) + 100 * (H + 25) + 500)) := ⟨_, rfl⟩
  have hKN_KZ : KN ≤ K_Z := by rw [hKZdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hKZ_Y1 : 4 / (-fundY1 0) ≤ K_Z := by rw [hKZdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hKZ_ge : 4 * (max M₁ (max Kg 6) + 100 * (H + 25) + 500) ≤ K_Z := by
    rw [hKZdef]; exact le_max_right _ _
  have hKZ3 : 3 ≤ K_Z := by linarith only [hKZ_ge, hM₁_pos, hH6, le_max_left M₁ (max Kg 6)]
  have hKZ1 : 1 ≤ K_Z := by linarith only [hKZ3]
  obtain ⟨_, _, β_dat, hdat⟩ := hdata K_Z hKN_KZ
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨_, _, β_H1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨β_hp, hhp⟩ := hot_profile_family hF (B := H + 25) (by linarith only [hH6])
  obtain ⟨C_rel, hCrel_pos, β_rel, hrel_fam⟩ := ext_relative hF (Kc := K_Z + 1) (by linarith only [hKZ1])
  obtain ⟨Chc, hChc0, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM₁_pos
  obtain ⟨β_hc, hhc⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨_, _, β_Fa, hFa_fam⟩ := Fa_family hF
  obtain ⟨_, _, β_DFa, hDFa_fam⟩ := DFa_family hF
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  obtain ⟨β_amu, hamu⟩ := family_a_mu_large hF 0 (μ₀ := 1) one_pos
  -- Wronskian denominator `≥ 1/4` for large `Z`
  obtain ⟨Z_den, hZ_den⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp centralpin_limit.2) (1 / 4) (by norm_num))
  -- Bundle all `β`-independent polynomial parameters into `PreLowConsts` (opaque to `whnf`)
  obtain ⟨C_pin_c, hCpincdef⟩ : ∃ C_pin_c : ℝ,
      C_pin_c = 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) := ⟨_, rfl⟩
  have hCpinc0 : 0 ≤ C_pin_c := by
    rw [hCpincdef]
    exact mul_nonneg zero_le_two (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))
  let c : PreLowConsts :=
    { J := J, Bz := B_Z, C_ord := C_ord, D_ord := D_ord, C_amp := C_amp, D_amp := D_amp,
      C_N := C_N, D_N := D_N, K_Z := K_Z, C_rel := C_rel, C_pin_c := C_pin_c,
      hJ0 := hJ0, hBz1 := by linarith only [hBZ], hCord0 := hCord0, hDord0 := hDord0,
      hCamp0 := hCamp0, hDamp0 := hDamp0, hCN0 := hCN0, hDN0 := hDN0,
      hKZ1 := hKZ1, hCrel0 := hCrel_pos.le, hCpinc0 := hCpinc0 }
  obtain ⟨B_st, hBstdef⟩ : ∃ x : ℝ, x = c.Bst := ⟨_, rfl⟩
  obtain ⟨B_pin, hBpindef⟩ : ∃ x : ℝ, x = c.Bpin := ⟨_, rfl⟩
  obtain ⟨B_E, hBEdef⟩ : ∃ x : ℝ, x = c.BE := ⟨_, rfl⟩
  obtain ⟨D_pin, hDpindef⟩ : ∃ x : ℝ, x = c.Dpin := ⟨_, rfl⟩
  have hBst0 : 0 ≤ B_st := by rw [hBstdef]; exact c.Bst_nonneg
  have hBpin0 : 0 ≤ B_pin := by rw [hBpindef]; exact c.Bpin_nonneg
  have hBE0 : 0 ≤ B_E := by rw [hBEdef]; exact c.BE_nonneg
  have hDpin0 : 0 ≤ D_pin := by rw [hDpindef]; exact c.Dpin_nonneg
  obtain ⟨C_Q, hCQdef⟩ : ∃ C_Q : ℝ, C_Q = 2 * B_st + B_E := ⟨_, rfl⟩
  have hCQ0 : 0 ≤ C_Q := by rw [hCQdef]; positivity
  obtain ⟨C_filt, hCfiltdef⟩ : ∃ C_filt : ℝ,
      C_filt = 2 * C_Q + (4 * Chc + 6) * B_pin := ⟨_, rfl⟩
  obtain ⟨D_filt, hDfiltdef⟩ : ∃ D_filt : ℝ, D_filt = D_pin + 1 := ⟨_, rfl⟩
  have hCfilt0 : 0 ≤ C_filt := by rw [hCfiltdef]; positivity
  have hDfilt0 : 0 ≤ D_filt := by rw [hDfiltdef]; positivity
  -- Thresholds for asymptotic smallness
  let a_req : ℝ := max (max (10 / (1 - ν) + 100) (2000 * B_Z)) (max (2 * (Chc + 10)) (max (Z_den + 100) 1200))
  -- Eventually `100 * (K_Z + 1) * (log β)^2 ≤ β` and `2 * C_rel * (3 * log β)^6 ≤ β`
  have hpow6_ev : ∀ᶠ β : ℝ in atTop,
      2 * C_rel * (3 * Real.log β) ^ 6 ≤ β ∧
      1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 ≤ β := by
    have ht6 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero
    have h1 := (tendsto_order.1 ht6).2 (1 / (2 * C_rel * 3 ^ 6 + 1)) (by positivity)
    have ht2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 := (tendsto_order.1 ht2).2 (1 / (1000 * (K_Z + 1) * 25 + 1)) (by positivity)
    filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 10)] with β hβ1 hβ2 hβe
    have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
    have hlog10 : 10 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβe
    rw [one_mul, add_zero, div_lt_iff₀ hβ0] at hβ1 hβ2
    constructor
    · have h36 : (3 * Real.log β) ^ 6 = 3 ^ 6 * Real.log β ^ 6 := by ring
      rw [h36]
      have hmul := mul_le_mul_of_nonneg_left hβ1.le (show 0 ≤ 2 * C_rel * 3 ^ 6 by positivity)
      have hfrac : (2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 2 * C_rel * (3 ^ 6 * Real.log β ^ 6)
          = (2 * C_rel * 3 ^ 6) * Real.log β ^ 6 := by ring
        _ ≤ ((2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1))) * β := by linarith only [hmul, show (2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1) * β) = ((2 * C_rel * 3 ^ 6) * (1 / (2 * C_rel * 3 ^ 6 + 1))) * β by ring]
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right hfrac hβ0.le
        _ = β := one_mul β
    · have hsq : (3 * Real.log β + 2) ^ 2 ≤ 25 * Real.log β ^ 2 := by nlinarith only [hlog10]
      have hmul := mul_le_mul_of_nonneg_left hβ2.le (show 0 ≤ 1000 * (K_Z + 1) * 25 by positivity)
      have hfrac : (1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2
          ≤ (1000 * (K_Z + 1) * 25) * Real.log β ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1000 * (K_Z + 1) by positivity)
            linarith only [this]
        _ ≤ ((1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1))) * β := by
            linarith only [hmul, show (1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1) * β) = ((1000 * (K_Z + 1) * 25) * (1 / (1000 * (K_Z + 1) * 25 + 1))) * β by ring]
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right hfrac hβ0.le
        _ = β := one_mul β
  obtain ⟨β_ev, hβ_ev⟩ := eventually_atTop.mp hpow6_ev
  let β_alg : ℝ := max (Real.exp (max a_req (max (200 * (H + 25)) 100)))
      (max (10 ^ 12) β_ev)
  let β₀ : ℝ := max
      (max (max (max β_bl β_amp) (max β_dat β_scale)) (max (max β_H1 β_hp) (max β_rel β_hc)))
      (max (max (max β_Fa β_DFa) (max β_Z β_R)) (max β_amu β_alg))
  refine ⟨δ, C_Q, B_pin, D_pin, C_filt, D_filt, hδ0, hCQ0, hBpin0, hDpin0, hCfilt0, hDfilt0,
    β₀, fun β hβ => ?_⟩
  -- Unpack all `β ≥ β_*` inequalities
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  have hβ_bl : β_bl ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_amp : β_amp ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_dat : β_dat ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_scale : β_scale ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_H1 : β_H1 ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_hp : β_hp ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_rel : β_rel ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_hc : β_hc ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_Fa : β_Fa ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_DFa : β_DFa ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_Z : β_Z ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_R : β_R ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ2
  have hβ_amu : β_amu ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ2
  have hβ_alg : β_alg ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2
  have hβ_exp : Real.exp (max a_req (max (200 * (H + 25)) 100)) ≤ β := (le_max_left _ _).trans hβ_alg
  have hβ_1e12 : (10 : ℝ) ^ 12 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_alg
  have hβ_ev' : β_ev ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ_alg
  have hβ0 : 0 < β := by linarith only [hβ_1e12]
  -- Instantiate all family theorems at `β`
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  obtain ⟨ha, Pr, R, lamS, lamA, projS, projA, hPE, hPμ, hPF, HR,
    hS_sub, hlam_ne, hlamS_in, hlamA_in, hP_split, hrankS, hrankA,
    hSQ_diff, hSQ_eq, _, _, _, _, _, hpin_nz, _, _, _, _, _⟩ := hbl β hβ_bl
  obtain ⟨_, Pr_a, _, _, R_a, hPE_a, hPμ_a, hPF_a, _, _, HR_a, hamp_pt⟩ := hamp_fam β hβ_amp
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa_d, hPs0, hβP, _, hla, ha3, _, _, _, _, _, hcold⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ_scale ν hνI y hbox hGt
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1 β hβ_H1 ν hνI y hbox hGt
  obtain ⟨hμa_hp, hhp_pt⟩ := hhp β hβ_hp ν hνI
  obtain ⟨ξr, hξr, hmaxr, hrel_pt⟩ := hrel_fam β hβ_rel ν hνI y hbox hGt
  obtain ⟨hE_hc, _, _, _, hpin_close, _, hFa_strip_hc, hFa_Eint, hFa_Ebd⟩ := hhc β hβ_hc ν hνI
  obtain ⟨hFa_pt, _, _⟩ := hFa_fam β hβ_Fa ν hνI
  obtain ⟨hDFa_int, _⟩ := hDFa_fam β hβ_DFa ν hνI
  obtain ⟨hy_box, hy_Gt⟩ := hZ_fam β hβ_Z ν hνI
  obtain ⟨Fa_facts, _⟩ := hR_fam β hβ_R ν hνI y hy_box hy_Gt
  obtain ⟨_, hμ_pos, hμ_le1⟩ := hamu β hβ_amu ν hνI
  -- Profile continuity (`Pr.E`, `Pr.F`)
  have hEc : Continuous Pr.E := by
    rw [hPE]
    have hW_c : ContinuousOn (asmW K K' β ν y) (Ici 0) :=
      fun t ht => (Fa_facts.ode t ht).2.2.1.continuousAt.continuousWithinAt
    exact Real.continuous_exp.comp
      (hW_c.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0)
  have hfc_m : Continuous (fun x => asmF K K' β ν y (max x 0)) := by
    have hf_c : ContinuousOn (asmF K K' β ν y) (Ici 0) :=
      fun t ht => (Fa_facts.ode t ht).1.continuousAt.continuousWithinAt
    exact hf_c.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hFc : Continuous Pr.F := by
    have heq : Pr.F = fun x => Pr.E x * asmF K K' β ν y (max x 0) := funext fun x => by
      rw [hPF x, hPE]
    rw [heq]; exact hEc.mul hfc_m
  -- Unify `Ps` across `hdat`, `hscale`, `hH1`, `hrel_fam`
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : ℝ, Ps = asmP K K' β ν y ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0 hβP ha3 hcold
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := fun ξ₁ hξ₁ hm₁ => by
    simp only [hPsdef, asmP]; rw [le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)]
  have hPs_sc : asmP K K' β ν y ξm' = Ps := hPs_eq ξm' hξm' hmax'
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := hPs_eq ξ1 hξ1 hmax1
  have hPs_ξr : asmP K K' β ν y ξr = Ps := hPs_eq ξr hξr hmaxr
  rw [hPs_ξ1] at hcoldf
  rw [hPs_ξr] at hrel_pt
  -- Scale and parameter inequalities
  have hP0 : 0 < P := Fa_facts.Pb_pos
  have hβ_exp20 : Real.exp 20 ≤ β := by
    refine (Real.exp_le_exp.mpr ?_).trans hβ_exp
    exact le_trans (by norm_num : (20 : ℝ) ≤ 100)
      ((le_max_right (200 * (H + 25)) (100 : ℝ)).trans (le_max_right a_req _))
  have hP_Ps : P ≤ 2 * Ps ∧ Ps ≤ 2 * P :=
    scale_Ps_comparable' Fa_d hβ_exp20 (by rwa [hPs_sc] at hratio)
  have hPs12 : (10 : ℝ) ^ 12 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have hP12 : (10 : ℝ) ^ 12 ≤ P := by
    have h1 := (abs_le.mp Fa_facts.hPβ).1
    have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left Fa_facts.ha hβ0.le
    linarith only [h1, h2, hβ_1e12]
  have hP1 : 1 ≤ P := by linarith only [hP12]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs12]
  have ha_req_all : max a_req (max (200 * (H + 25)) 100) ≤ a :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp).trans hla
  have ha_req : a_req ≤ a := (le_max_left _ _).trans ha_req_all
  have ha_H25 : 200 * (H + 25) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_req_all
  have ha_coer : 10 / (1 - ν) + 100 ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha_req
  have ha_BZ : 2000 * B_Z ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_req
  have ha_Chc : 2 * (Chc + 10) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_req
  have ha_Zden : Z_den + 100 ≤ a := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha_req
  have ha1200 : 1200 ≤ a := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha_req
  have ha1 : 1 ≤ a := by linarith only [ha1200]
  have hμ0 : 0 ≤ Pr.μ := by rw [hPμ]; exact hμ_pos.le
  have hμ1 : Pr.μ ≤ 1 := by rw [hPμ]; exact hμ_le1
  have hP_exp : Real.exp (a / 2) ≤ P := by
    have h1 := (Pstar_bounds ha1).1
    have h2 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have h3 : Real.exp (a / 2) ≤ Real.sqrt a * Real.exp (a / 2) := by
      nlinarith only [h2, Real.exp_pos (a / 2)]
    show Real.exp (a / 2) ≤ Pstar a
    linarith only [h1, h3]
  have hlogP_le_a : Real.log P ≤ a := by
    have h1 := Real.log_le_log hP0 (Pstar_bounds ha1).2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num) (Real.sqrt_pos.mpr ha).ne',
      Real.log_sqrt ha.le] at h1
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
      linarith only [Real.log_two_lt_d9]
    have hla' : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha).trans (by linarith)
    have : Real.log a ≤ a / 4 := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
      rw [Real.log_sqrt ha.le] at hsq
      have : Real.sqrt a ≤ a / 8 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ha1200]
      linarith only [hsq, this]
    linarith only [h1, h4, this, ha1200]
  have hlogPs_le_3a : Real.log Ps ≤ 3 * a := by
    have h1 := Real.log_le_log hPs0 hP_Ps.2
    rw [Real.log_mul two_ne_zero hP0.ne'] at h1
    linarith only [h1, Real.log_two_lt_d9, hlogP_le_a, ha1200]
  have hlogPs_ge_a3 : a / 3 ≤ Real.log Ps := by linarith only [ha3]
  have hlogPs_ge_logP : Real.log P - 1 ≤ Real.log Ps := by
    have h1 := Real.log_le_log hP0 hP_Ps.1
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlogPs_le_logP : Real.log Ps ≤ Real.log P + 1 := by
    have h1 := Real.log_le_log hPs0 hP_Ps.2
    rw [Real.log_mul two_ne_zero hP0.ne'] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlogP_ge_100 : 100 ≤ Real.log P := by linarith only [hlogPs_ge_a3, hlogPs_le_logP, ha1200]
  have hlogPs_ge_100 : 100 ≤ Real.log Ps := by linarith only [hlogPs_ge_a3, ha1200]
  have hlogβ_le_logPs : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hPβ2 : P ≤ 2 * β * a := by
    have h1 := (abs_le.mp Fa_facts.hPβ).2
    have h4a : 4 * β ≤ β * a := by nlinarith only [ha1200, hβ0]
    show Pstar a ≤ 2 * β * a
    linarith only [h1, h4a]
  have ha_le_3logβ : a ≤ 3 * Real.log β := by
    have hlo : Real.exp (a / 2) ≤ 2 * β * a := hP_exp.trans hPβ2
    have hlg := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp, Real.log_mul (by positivity) ha.ne', Real.log_mul two_ne_zero hβ0.ne'] at hlg
    have hsq : Real.log a ≤ a / 10 := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha)
      rw [Real.log_sqrt ha.le] at hs
      have : Real.sqrt a ≤ a / 20 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ha1200]
      linarith only [hs, this]
    have hlogβ : 20 ≤ Real.log β := by
      have := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp
      linarith only [this, le_max_right (200 * (H + 25)) (100 : ℝ),
        le_max_right a_req (max (200 * (H + 25)) (100 : ℝ))]
    linarith only [hlg, Real.log_two_lt_d9, hsq, hlogβ]
  have hlogPs_le_2logβ : Real.log Ps ≤ 3 * Real.log β := by
    have h1 : Ps ≤ 4 * β * a := by linarith only [hP_Ps.2, hPβ2]
    have h2 := Real.log_le_log hPs0 h1
    rw [Real.log_mul (by positivity) ha.ne', Real.log_mul (by norm_num) hβ0.ne'] at h2
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
      linarith only [Real.log_two_lt_d9]
    have hlog_a : Real.log a ≤ Real.log β := by
      have : a ≤ β := by
        have hq := Real.quadratic_le_exp_of_nonneg (Real.log_nonneg (by linarith only [hβ_1e12]))
        rw [Real.exp_log hβ0] at hq
        have hlog10 : 10 ≤ Real.log β := by
          have := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp
          linarith only [this, le_max_right (200 * (H + 25)) (100 : ℝ),
            le_max_right a_req (max (200 * (H + 25)) (100 : ℝ))]
        nlinarith only [hq, hlog10, ha_le_3logβ]
      exact Real.log_le_log ha this
    have hlog10 : 10 ≤ Real.log β := by
      have := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp
      linarith only [this, le_max_right (200 * (H + 25)) (100 : ℝ),
        le_max_right a_req (max (200 * (H + 25)) (100 : ℝ))]
    linarith only [h2, h4, hlog_a, hlog10]
  obtain ⟨hrel_ev, hstrip_ev⟩ := hβ_ev β hβ_ev'
  -- Now `C_rel * a^6 / Ps ≤ 1/2`, `a ≤ P / 1000`, `a ≤ Ps / 1000`, strip containment
  have hεrel_half : C_rel * a ^ 6 / Ps ≤ 1 / 2 := by
    rw [div_le_iff₀ hPs0]
    have h1 : a ^ 6 ≤ (3 * Real.log β) ^ 6 := pow_le_pow_left₀ ha.le ha_le_3logβ 6
    have h2 : 2 * C_rel * a ^ 6 ≤ β := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hrel_ev
    linarith only [h2, hβP]
  have haPs : a ≤ Ps / 1000 := by
    have h1 : 1000 * a ≤ 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by
      have hlog1 : 1 ≤ Real.log β := by linarith only [ha_le_3logβ, ha1200]
      have : a ≤ (3 * Real.log β + 2) ^ 2 := by nlinarith only [ha_le_3logβ, hlog1]
      nlinarith only [this, hKZ1]
    linarith only [h1, hstrip_ev, hβP]
  have haP : a ≤ P / 1000 := by
    have h1 : 2000 * a ≤ 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by
      have hlog1 : 1 ≤ Real.log β := by linarith only [ha_le_3logβ, ha1200]
      have : 2 * a ≤ (3 * Real.log β + 2) ^ 2 := by nlinarith only [ha_le_3logβ, hlog1]
      nlinarith only [this, hKZ1]
    linarith only [h1, hstrip_ev, hβP, hP_Ps.2]
  -- Define `Z = K_Z * log Ps` and `s = max (aR β y + 1 / P) (xof P innerC0 (Kg * log P))`
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = K_Z * Real.log Ps := ⟨_, rfl⟩
  have hZ10 : 10 ≤ Z := by rw [hZdef]; nlinarith only [hKZ1, hlogPs_ge_100]
  have hZ_le : Z ≤ 3 * K_Z * a := by
    rw [hZdef]; nlinarith only [hlogPs_le_3a, hKZ1]
  have hZ_den_ge : Z_den ≤ Z := by
    rw [hZdef]; nlinarith only [hKZ3, hlogPs_ge_a3, ha_Zden, ha1200]
  have hW_den : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η| := by
    have h1 := hZ_den Z hZ_den_ge
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.mp h1).2
    have h3 : (∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η) < -(1 / 4 : ℝ) := by linarith only [h2]
    have h4 := neg_le_abs (∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η)
    linarith only [h3, h4]
  have h4a_Z : 4 * a * (Z + 2) ≤ Ps := by
    have hlogβ0 : 0 ≤ Real.log β := by linarith only [ha_le_3logβ, ha1200]
    have h1 : 4 * a * (Z + 2) ≤ 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by
      have hZ_b : Z + 2 ≤ (K_Z + 1) * (3 * Real.log β + 2) := by
        rw [hZdef]; nlinarith only [hlogPs_le_2logβ, hKZ1, hlogβ0]
      have ha_b : 4 * a ≤ 1000 * (3 * Real.log β + 2) := by linarith only [ha_le_3logβ, hlogβ0]
      calc 4 * a * (Z + 2)
          ≤ (1000 * (3 * Real.log β + 2)) * ((K_Z + 1) * (3 * Real.log β + 2)) :=
            mul_le_mul ha_b hZ_b (by linarith only [hZ10]) (by linarith only [hlogβ0])
        _ = 1000 * (K_Z + 1) * (3 * Real.log β + 2) ^ 2 := by ring
    linarith only [h1, hstrip_ev, hβP]
  have hZPs : Z ≤ Ps / 100 := by nlinarith only [h4a_Z, ha1200, hZ10]
  have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
  have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
  have hxc_lo : 3 / 4 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have : -(1 / 4 : ℝ) ≤ (-Z - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; nlinarith only [h4a_Z, ha1200, hc0_hi, hZ10]
    linarith only [this]
  have hxh_hi : xof Ps innerC0 Z ≤ 5 / 4 := by
    unfold xof
    have : (Z - innerC0) / Ps ≤ 1 / 4 := by
      rw [div_le_iff₀ hPs0]; nlinarith only [h4a_Z, ha1200, hc0_lo, hZ10]
    linarith only [this]
  have hstrip_in_amp : xof Ps innerC0 (-Z) - 1 / (4 * a) ≥ 1 - 1 / (2 * a) ∧
      xof Ps innerC0 Z + 1 / (4 * a) ≤ 1 + 1 / (2 * a) := by
    unfold xof
    have h1 : (Z + 2) / Ps ≤ 1 / (4 * a) := by
      rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith only [h4a_Z]
    have h2 : -(1 / (4 * a)) ≤ (-Z - innerC0) / Ps := by
      have : -(Z + 2) / Ps ≤ (-Z - innerC0) / Ps :=
        div_le_div_of_nonneg_right (by linarith only [hc0_hi]) hPs0.le
      linarith only [h1, this, show -(Z + 2) / Ps = -((Z + 2) / Ps) by ring]
    have h3 : (Z - innerC0) / Ps ≤ 1 / (4 * a) :=
      (div_le_div_of_nonneg_right (by linarith only [hc0_lo]) hPs0.le).trans h1
    have h14 : 1 / (4 * a) + 1 / (4 * a) = 1 / (2 * a) := by field_simp [ha.ne']; ring
    exact ⟨by linarith only [h2, h14], by linarith only [h3, h14]⟩
  have hxc_gauss : 1 - 1 / (2 * a) ≤ xof Ps innerC0 (-Z) := by
    have : (0 : ℝ) < 1 / (4 * a) := by positivity
    linarith only [hstrip_in_amp.1, this]
  -- Observation strip and pin support sit inside `[x_c, x_h]`
  have hobs_sub : R10.obsStrip P M ⊆ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) := by
    intro x hx
    have hη := abs_le.mp hx.2
    have hMlog : M * Real.log P ≤ M₁ * Real.log P :=
      mul_le_mul_of_nonneg_right hM_le_M₁ (by linarith only [hlogP_ge_100])
    have h2M : 2 * (M₁ * Real.log P + 2) ≤ Z - 2 := by
      rw [hZdef]
      have h1 : 4 * M₁ ≤ K_Z := by linarith only [hKZ_ge, le_max_left M₁ (max Kg 6), hH6]
      have h2 : (2000 : ℝ) ≤ K_Z := by linarith only [hKZ_ge, hM₁_pos, hH6, le_max_left M₁ (max Kg 6)]
      nlinarith only [h1, h2, hlogPs_ge_logP, hlogP_ge_100, hM₁_pos]
    unfold xof
    constructor
    · have h1 : -(M₁ * Real.log P + 1) ≤ P * (x - 1) := by linarith only [hη.1, hMlog, hc0_hi]
      have h2 : (-Z - innerC0) / Ps ≤ -(M₁ * Real.log P + 1) / P := by
        rw [div_le_div_iff₀ hPs0 hP0]
        have hL0 : 0 ≤ M₁ * Real.log P + 1 := by nlinarith only [hM₁_pos, hlogP_ge_100]
        nlinarith only [h2M, hP_Ps.2, hP0, hPs0, hL0, hc0_lo]
      have h3 : -(M₁ * Real.log P + 1) / P ≤ x - 1 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
    · have h1 : P * (x - 1) ≤ M₁ * Real.log P + 2 := by linarith only [hη.2, hMlog, hc0_lo]
      have h2 : (M₁ * Real.log P + 2) / P ≤ (Z - innerC0) / Ps := by
        rw [div_le_div_iff₀ hP0 hPs0]
        have hL0 : 0 ≤ M₁ * Real.log P + 2 := by nlinarith only [hM₁_pos, hlogP_ge_100]
        nlinarith only [h2M, hP_Ps.2, hP0, hPs0, hL0, hc0_hi]
      have h3 : x - 1 ≤ (M₁ * Real.log P + 2) / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
  have hpin_sub : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z) := by
    intro x hx
    have hη := abs_le.mp hx
    unfold xof
    have hZ20 : 20 ≤ Z := by rw [hZdef]; nlinarith only [hKZ1, hlogPs_ge_100]
    constructor
    · have h1 : -(2 : ℝ) ≤ P * (x - 1) := by linarith only [hη.1, hc0_hi]
      have h2 : (-Z - innerC0) / Ps ≤ -(2 : ℝ) / P := by
        rw [div_le_div_iff₀ hPs0 hP0]; nlinarith only [hZ20, hP_Ps.2, hP0, hPs0, hc0_lo]
      have h3 : -(2 : ℝ) / P ≤ x - 1 := (div_le_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
    · have h1 : P * (x - 1) ≤ 3 := by linarith only [hη.2, hc0_lo]
      have h2 : (3 : ℝ) / P ≤ (Z - innerC0) / Ps := by
        rw [div_le_div_iff₀ hP0 hPs0]; nlinarith only [hZ20, hP_Ps.2, hP0, hPs0, hc0_hi]
      have h3 : x - 1 ≤ 3 / P := (le_div_iff₀ hP0).mpr (by linarith only [h1])
      linarith only [h2, h3]
  -- Define `s := max (aR β y + 1 / P) (xof P innerC0 (Kg * log P))` and verify hot cut geometry
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = max (aR β y + 1 / P) (xof P innerC0 (Kg * Real.log P)) := ⟨_, rfl⟩
  have hs_aR_lt : aR β y < s := by
    rw [hsdef]; have : (0 : ℝ) < 1 / P := by positivity
    exact lt_of_lt_of_le (by linarith only [this]) (le_max_left _ _)
  have hs_Kg : xof P innerC0 (Kg * Real.log P) ≤ s := by rw [hsdef]; exact le_max_right _ _
  have hs1 : 1 ≤ s := le_trans Fa_facts.hR1 hs_aR_lt.le
  have hs_up : s ≤ 1 + ((max Kg 6) * Real.log P + 1 - innerC0) / P := by
    rw [hsdef]; refine max_le ?_ ?_
    · have haR_eq : aR β y = 1 + (cutZ β - innerC0) / P := by
        field_simp [hP0.ne']; linarith only [Fa_facts.hηR]
      rw [haR_eq]
      have hcz : cutZ β ≤ 6 * Real.log P := by
        unfold cutZ
        have hβ_le_P : β ≤ P := by
          have h1 : -(4 * β) ≤ Pstar a - β * a := (abs_le.mp Fa_facts.hPβ).1
          have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left Fa_facts.ha hβ0.le
          show β ≤ Pstar a; linarith only [h1, h2, hβ0]
        linarith only [Real.log_le_log hβ0 hβ_le_P]
      have hadd : (cutZ β - innerC0) / P + 1 / P = (cutZ β + 1 - innerC0) / P := by ring
      rw [add_assoc, hadd]
      have hd : (cutZ β + 1 - innerC0) / P ≤ (max Kg 6 * Real.log P + 1 - innerC0) / P := by
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have := mul_le_mul_of_nonneg_right (le_max_right Kg 6) (by linarith only [hlogP_ge_100] : 0 ≤ Real.log P)
        linarith only [hcz, this]
      linarith only [hd]
    · unfold xof
      have hd : (Kg * Real.log P - innerC0) / P ≤ (max Kg 6 * Real.log P + 1 - innerC0) / P := by
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have := mul_le_mul_of_nonneg_right (le_max_left Kg 6) (by linarith only [hlogP_ge_100] : 0 ≤ Real.log P)
        linarith only [this]
      linarith only [hd]
  have hxh_gap : 100 * (H + 20) * Real.log P / P ≤ xof Ps innerC0 Z - 1 / P - s := by
    have hxh_lo : 1 + ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) / P ≤ xof Ps innerC0 Z := by
      unfold xof
      have hd : ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) / P ≤ (Z - innerC0) / Ps := by
        rw [div_le_div_iff₀ hP0 hPs0]
        have h1 : 2 * ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) ≤ Z - innerC0 := by
          rw [hZdef]
          have hK1 : 4 * (max Kg 6 + 100 * (H + 25) + 500) ≤ K_Z := by
            linarith only [hKZ_ge, le_max_right M₁ (max Kg 6)]
          have h2 : 0 ≤ max Kg 6 + 100 * (H + 25) := by linarith only [le_max_right Kg 6, hH6]
          nlinarith only [hK1, h2, hlogPs_ge_logP, hlogP_ge_100, hc0_lo, hc0_hi]
        have hnum0 : 0 ≤ (max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0 := by
          have h2 : 0 ≤ max Kg 6 + 100 * (H + 25) := by linarith only [le_max_right Kg 6, hH6]
          nlinarith only [h2, hlogP_ge_100, hc0_hi]
        nlinarith only [h1, hP_Ps.2, hP0, hPs0, hnum0]
      linarith only [hd]
    have hdiff : ((max Kg 6 + 100 * (H + 25)) * Real.log P + 10 - innerC0) / P -
        1 / P - ((max Kg 6) * Real.log P + 1 - innerC0) / P =
        (100 * (H + 25) * Real.log P + 8) / P := by ring
    have hge : 100 * (H + 20) * Real.log P / P ≤ (100 * (H + 25) * Real.log P + 8) / P :=
      div_le_div_of_nonneg_right (by nlinarith only [hlogP_ge_100]) hP0.le
    linarith only [hxh_lo, hs_up, hdiff, hge]
  have hs_xh : s + 1 / P ≤ xof Ps innerC0 Z := by
    have : 0 ≤ 100 * (H + 20) * Real.log P / P := by
      have : 0 ≤ Real.log P := by linarith only [hlogP_ge_100]
      positivity
    linarith only [hxh_gap, this]
  have hxh_74 : xof Ps innerC0 Z + 1 / P ≤ 7 / 4 := by
    have : 1 / P ≤ 1 / 4 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hP12]
    linarith only [hxh_hi, this]
  have hexp_xh : Real.exp (-((1 / 100 : ℝ) * P * (xof Ps innerC0 Z - 1 / P - s))) ≤ P ^ (-H - 20) := by
    rw [Real.rpow_def_of_pos hP0]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hxh_gap (show 0 ≤ (1 / 100 : ℝ) * P by positivity)
    have h2 : (1 / 100 : ℝ) * P * (100 * (H + 20) * Real.log P / P) = (H + 20) * Real.log P := by
      field_simp [hP0.ne']
    rw [h2] at h1
    linarith only [h1]
  have hexp_end : Real.exp (-((1 / 100 : ℝ) * P * (3 / 4))) ≤ P ^ (-H - 20) := by
    rw [Real.rpow_def_of_pos hP0]
    apply Real.exp_le_exp.mpr
    have h1 : (H + 20) * Real.log P ≤ (3 / 400 : ℝ) * P := by
      have hH_a : H + 20 ≤ a := by linarith only [ha_H25, hH6]
      have hsq : Real.log P * a ≤ P / 200 := by
        have h1 : Real.log P * a ≤ a ^ 2 := by nlinarith only [hlogP_le_a, ha]
        have h2 : 200 * a ^ 2 ≤ Real.exp (a / 2) := by
          have h4 := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 4
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hfac] at h4
          have ha2 : 200 * a ^ 2 ≤ (a / 2) ^ 4 / 24 := by
            have hsqa : 76800 ≤ a ^ 2 := by nlinarith only [ha1200]
            have hmul := mul_le_mul_of_nonneg_right hsqa (sq_nonneg a)
            linarith only [hmul, show (a / 2) ^ 4 / 24 = a ^ 2 * a ^ 2 / 384 by ring]
          linarith only [ha2, h4]
        linarith only [h1, h2, hP_exp]
      have hlogP0 : 0 ≤ Real.log P := by linarith only [hlogP_ge_100]
      nlinarith only [hH_a, hsq, hlogP0, hP0]
    linarith only [h1]
  -- Profile bounds on all regions
  have hE_glob_Ps : ∀ x ≥ 0, Pr.E x ≤ Ps ^ 2 := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]
    have h1 := Real.exp_le_exp.mpr (hmax x hx)
    have h2 : Real.exp (asmW K K' β ν y ξm) = ν * Ps ^ 2 / 2 := by
      rw [hPsdef]; unfold asmP
      rw [Real.sq_sqrt (by have := Real.exp_pos (asmW K K' β ν y ξm); positivity)]
      field_simp [hν0.ne']
    have h3 : ν * Ps ^ 2 / 2 ≤ Ps ^ 2 := by nlinarith only [hν2, sq_nonneg Ps]
    linarith only [h1, h2, h3]
  have hE_glob : ∀ x > 0, Pr.E x ≤ 4 * P ^ 2 := fun x hx =>
    (hE_glob_Ps x hx.le).trans (by nlinarith only [hP_Ps.2, hPs0, hP0])
  have hF_glob : ∀ x > 0, Pr.F x ≤ 16 * P ^ 3 := fun x hx => by
    rw [hPF x, max_eq_left hx.le]; unfold profE; rw [max_eq_left hx.le]
    have h1 := hE_hc x x hx.le hx.le
    have h2 : Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ Chc * P ^ 2 := by
      have ha1' := abs_nonneg (Real.exp (asmW K K' β ν y x))
      have ha2' := le_abs_self (Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x)
      linarith only [h1, ha1', ha2', hμ_pos]
    have h3 : Chc ≤ 16 * P := by linarith only [ha_Chc, haP, hP0]
    calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ Chc * P ^ 2 := h2
      _ ≤ (16 * P) * P ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg P)
      _ = 16 * P ^ 3 := by ring
  have hE_s3 : ∀ x ∈ Icc s 3, P ^ 2 / 1800 ≤ Pr.E x ∧ Pr.E x ≤ 4 * P ^ 2 := fun x hx => by
    have hx0 : 0 < x := by linarith only [hs1, hx.1]
    refine ⟨?_, hE_glob x hx0⟩
    rw [hPE]; unfold profE; rw [max_eq_left hx0.le]
    have h1 := (Fa_facts.hotE x (hs_aR_lt.le.trans hx.1)).1
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [hx.1, hx.2, hs1])
  have hF_s3 : ∀ x ∈ Icc s 3, Pr.F x ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := fun x hx => by
    have hx0 : 0 < x := by linarith only [hs1, hx.1]
    rw [hPF x, max_eq_left hx0.le]; unfold profE; rw [max_eq_left hx0.le]
    have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
      have h1 := Fa_facts.hA.2
      refine h1.trans ((div_le_one (by positivity)).mpr ?_)
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hβ_1e12 3; norm_num at h2; linarith only [h2]
    have hE6 : Real.exp (asmW K K' β ν y x) ≤ 6 * P ^ 2 := by
      have h1 := (Fa_facts.hotE x (hs_aR_lt.le.trans hx.1)).2
      exact h1.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith only [hs1, hx.1])))
    rcases le_or_gt x 2 with hx2 | hx2
    · have hf := Fa_facts.hotf12 x ⟨lt_of_lt_of_le hs_aR_lt hx.1, hx2⟩
      have hexp : Real.exp (-(P * (x - aR β y) / 20)) ≤ Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
        Real.exp_le_exp.mpr (by nlinarith only [hP0, hs_aR_lt, hx.1])
      have hf' : asmF K K' β ν y x ≤ Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
        hf.trans ((mul_le_of_le_one_left (Real.exp_pos _).le hA1).trans hexp)
      calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
          ≤ (6 * P ^ 2) * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
            mul_le_mul hE6 hf' (Fa_facts.fpos x hx0.le).le (by positivity)
        _ ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hP12, sq_nonneg P]) (Real.exp_pos _).le
    · have hf := Fa_facts.hotf2 x hx2.le
      have hx2p : (x / 2) ^ (mMu K ν a y.2.2.1 / a) ≤ 2 := by
        have h1 : (x / 2) ^ (mMu K ν a y.2.2.1 / a) ≤ (x / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2]) (hμa_hp.trans (by norm_num))
        rw [Real.rpow_one] at h1; linarith only [h1, hx.2]
      have hexp : Real.exp (-(P / 25)) ≤ Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
        Real.exp_le_exp.mpr (by nlinarith only [hP0, hx.2, hs1])
      have hf' : asmF K K' β ν y x ≤ 2 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by
        calc asmF K K' β ν y x ≤ 1 * Real.exp (-(P / 25)) * 2 :=
              hf.trans (mul_le_mul (mul_le_mul_of_nonneg_right hA1 (Real.exp_pos _).le) hx2p
                (Real.rpow_nonneg (by linarith only [hx2]) _) (by positivity))
          _ = 2 * Real.exp (-(P / 25)) := by ring
          _ ≤ 2 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
              mul_le_mul_of_nonneg_left hexp zero_le_two
      calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
          ≤ (6 * P ^ 2) * (2 * Real.exp (-((1 / 100 : ℝ) * P * (x - s)))) :=
            mul_le_mul hE6 hf' (Fa_facts.fpos x hx0.le).le (by positivity)
        _ = (12 * P ^ 2) * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) := by ring
        _ ≤ P ^ 3 * Real.exp (-((1 / 100 : ℝ) * P * (x - s))) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hP12, sq_nonneg P]) (Real.exp_pos _).le
  have hxh_ge_hp : aR β y + 20 * (H + 25) * Real.log P / P ≤ xof Ps innerC0 Z := by
    have h1 : 20 * (H + 25) * Real.log P / P ≤ 100 * (H + 20) * Real.log P / P :=
      div_le_div_of_nonneg_right (by nlinarith only [hH6, hlogP_ge_100]) hP0.le
    have : (0 : ℝ) < 1 / P := by positivity
    linarith only [hs_aR_lt, h1, hxh_gap, this]
  have hF_74 : ∀ x, 7 / 4 ≤ x → Pr.F x ≤ P ^ (-H - 20) := fun x hx => by
    have hx0 : 0 < x := by linarith only [hx]
    have hx1 : 1 ≤ x := by linarith only [hx]
    obtain ⟨hf_b, _, _, hE_b⟩ := hhp_pt x (hxh_ge_hp.trans (by linarith only [hxh_hi, hx]))
    rw [hPF x, max_eq_left hx0.le]; unfold profE; rw [max_eq_left hx0.le]
    have h1x : (1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2 ≤ 2 := by
      have h1 : (1 + x) ^ (mMu K ν a y.2.2.1 / a) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x)
          (hμa_hp.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
        rwa [Real.rpow_one] at this
      rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith only [h1, hx1]
    have hP3 : 12 * P ^ (-(H + 25)) * P ^ 2 ≤ P ^ (-H - 20) := by
      have h1 : P ^ (-(H + 25)) * P ^ 2 = P ^ (-H - 23) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
      have h2 : P ^ (-H - 23) = P ^ (-H - 20) / P ^ 3 := by
        rw [← Real.rpow_natCast P 3, ← Real.rpow_sub hP0]; congr 1; ring
      rw [mul_assoc, h1, h2]
      calc 12 * (P ^ (-H - 20) / P ^ 3) = (12 / P ^ 3) * P ^ (-H - 20) := by ring
        _ ≤ 1 * P ^ (-H - 20) := mul_le_mul_of_nonneg_right
            ((div_le_one (pow_pos hP0 3)).mpr (by nlinarith only [hP12, sq_nonneg P]))
            (Real.rpow_nonneg hP0.le _)
        _ = P ^ (-H - 20) := one_mul _
    calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
        ≤ (6 * P ^ 2 / x ^ 2) * (P ^ (-(H + 25)) * (1 + x) ^ (mMu K ν a y.2.2.1 / a)) :=
          mul_le_mul hE_b hf_b (Fa_facts.fpos x hx0.le).le (by positivity)
      _ = 6 * (P ^ (-(H + 25)) * P ^ 2) * ((1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2) := by ring
      _ ≤ 6 * (P ^ (-(H + 25)) * P ^ 2) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 12 * P ^ (-(H + 25)) * P ^ 2 := by ring
      _ ≤ P ^ (-H - 20) := hP3
  have hE_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(40 : ℝ)) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.1.le]
    refine hcold x ⟨hx.1.le, hx.2.trans ?_⟩
    rw [hZdef]; unfold xof
    have h1 : KN * Real.log Ps ≤ K_Z * Real.log Ps :=
      mul_le_mul_of_nonneg_right hKN_KZ (by linarith only [hlogPs_ge_100])
    linarith only [div_le_div_of_nonneg_right
      (show -(K_Z * Real.log Ps) - innerC0 ≤ -(KN * Real.log Ps) - innerC0 by linarith only [h1]) hPs0.le]
  have hE_core : ∀ x ∈ Ioc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z), Pr.E x ≤ Ps ^ 2 := fun x hx =>
    hE_glob_Ps x (by linarith only [hxc_lo, hx.1])
  have hcold_EF : ∀ x ∈ Icc (xof Ps innerC0 (-Z) - 1 / (4 * a)) (xof Ps innerC0 (-Z)),
      Pr.E x ≤ 1 ∧ Pr.F x ≤ 1 := fun x hx => by
    have hx0 : 0 < x := by
      have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha1]
      linarith only [hstrip_in_amp.1, h12a, hx.1]
    have hEx := hE_cold x ⟨hx0, hx.2⟩
    have hPs40_1 : Ps ^ (-(40 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
    refine ⟨hEx.trans hPs40_1, ?_⟩
    rw [hPF x, max_eq_left hx0.le, ← hPE]
    have htr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0.le, hx.2.trans ?_⟩
      rw [hZdef]; unfold xof
      have h10 : 10 ≤ K_Z := by linarith only [hKZ_ge, hM₁_pos, hH6, le_max_left M₁ (max Kg 6)]
      linarith only [div_le_div_of_nonneg_right
        (show -(K_Z * Real.log Ps) - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by nlinarith only [h10, hlogPs_ge_100]) hPs0.le]
    obtain ⟨_, _, _, hfx⟩ := hcoldf x htr
    rw [hf0] at hfx
    have hP40 : Ps ^ (-(40 : ℝ)) * (β * ν) ≤ 1 := by
      have h1 : Ps ^ (-(40 : ℝ)) ≤ 1 / Ps ^ 2 := by
        calc Ps ^ (-(40 : ℝ)) ≤ Ps ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num : -(40 : ℝ) ≤ -(2 : ℝ))
          _ = 1 / Ps ^ 2 := by
              rw [Real.rpow_neg hPs0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      calc Ps ^ (-(40 : ℝ)) * (β * ν) ≤ (1 / Ps ^ 2) * Ps :=
            mul_le_mul h1 (by nlinarith only [hβP, hν2, hβ0]) (by positivity) (by positivity)
        _ = 1 / Ps := by field_simp [hPs0.ne']
        _ ≤ 1 := div_le_one_of_le₀ hPs1 hPs0.le
    exact (mul_le_mul hEx hfx (Fa_facts.fpos x hx0.le).le (Real.rpow_nonneg hPs0.le _)).trans hP40
  have hhot_EF : ∀ x ∈ Icc (xof Ps innerC0 Z) (xof Ps innerC0 Z + 1 / (4 * a)),
      Pr.E x ≤ 4 * Ps ^ 2 ∧ Pr.F x ≤ 1 := fun x hx => by
    have hxc_le_xh : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 Z := by
      unfold xof
      linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
    have hx0 : 0 < x := by linarith only [hxc_lo, hxc_le_xh, hx.1]
    refine ⟨(hE_glob_Ps x hx0.le).trans (by nlinarith only [sq_nonneg Ps]), ?_⟩
    have hx1 : 1 ≤ x := by
      have : (0 : ℝ) < 1 / P := by positivity
      linarith only [Fa_facts.hR1, hs_aR_lt, hs_xh, hx.1, this]
    obtain ⟨hf_b, _, _, hE_b⟩ := hhp_pt x (hxh_ge_hp.trans hx.1)
    rw [hPF x, max_eq_left hx0.le]; unfold profE; rw [max_eq_left hx0.le]
    have h1x : (1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2 ≤ 2 := by
      have h1 : (1 + x) ^ (mMu K ν a y.2.2.1 / a) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x)
          (hμa_hp.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
        rwa [Real.rpow_one] at this
      rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith only [h1, hx1]
    have hP3 : 12 * P ^ (-(H + 25)) * P ^ 2 ≤ 1 := by
      have h1 : P ^ (-(H + 25)) * P ^ 2 = P ^ (-H - 23) := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; ring
      have h2 : P ^ (-H - 23) ≤ 1 / P ^ 2 := by
        calc P ^ (-H - 23) ≤ P ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP1 (show -H - 23 ≤ -(2 : ℝ) by linarith only [hH6])
          _ = 1 / P ^ 2 := by
              rw [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      rw [mul_assoc, h1]
      calc 12 * P ^ (-H - 23) ≤ 12 * (1 / P ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 12 / P ^ 2 := by ring
        _ ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP12])
    calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
        ≤ (6 * P ^ 2 / x ^ 2) * (P ^ (-(H + 25)) * (1 + x) ^ (mMu K ν a y.2.2.1 / a)) :=
          mul_le_mul hE_b hf_b (Fa_facts.fpos x hx0.le).le (by positivity)
      _ = 6 * (P ^ (-(H + 25)) * P ^ 2) * ((1 + x) ^ (mMu K ν a y.2.2.1 / a) / x ^ 2) := by ring
      _ ≤ 6 * (P ^ (-(H + 25)) * P ^ 2) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 12 * P ^ (-(H + 25)) * P ^ 2 := by ring
      _ ≤ 1 := hP3
  -- Relative comparison on `[-(Z + 1), Z + 1]` and cold `fundY1' (-Z) ≤ 1 / Ps`
  have hrel : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ K K' β ν y Ps η / innerQ η - 1| +
        |momF K K' β ν y Ps η / innerTheta η - 1| +
        |asmF' K K' β ν y (1 + (η - innerC0) / Ps) / Ps / (-thw η) - 1| ≤ C_rel * a ^ 6 / Ps ∧
      |asmW' K K' β ν y (1 + (η - innerC0) / Ps) / Ps - thw η| ≤ C_rel * a ^ 6 / Ps := fun η hη => by
    have hη_le : |η| ≤ (K_Z + 1) * Real.log Ps := by
      have h1 := abs_le.mpr hη
      rw [hZdef] at h1; linarith only [h1, hlogPs_ge_100]
    obtain ⟨h1, h2⟩ := hrel_pt η hη_le
    exact ⟨h1, le_trans (le_add_of_nonneg_right (abs_nonneg _)) h2⟩
  have hcold_Y1' : fundY1' (-Z) ≤ 1 / Ps := by
    have h1 := fundY1'_cold_decay (by linarith only [hZ10] : 0 ≤ Z)
    have hh0 : 0 < -fundY1 0 := PreLowConsts.hh0_pos
    have hKZ4 : 4 ≤ (-fundY1 0) * K_Z := by
      have := (div_le_iff₀ hh0).mp hKZ_Y1; linarith only [this]
    have h2 : Real.exp (-((-fundY1 0) * Z / 2)) ≤ 1 / Ps := by
      rw [one_div, ← Real.exp_log hPs0, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hlogPs0 : 0 ≤ Real.log Ps := by linarith only [hlogPs_ge_100]
      rw [hZdef]
      nlinarith only [hKZ4, hlogPs0]
    exact h1.trans h2
  -- Reference column `F_a` properties
  obtain ⟨hFa_dom, hFa_rep1, hFa_rep2⟩ := refCol_pairFormDomain Fa_facts hFa_pt hDFa_int
  have hFa_y0 : R10.y0Norm ha Pr P M₁
      (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) ≤ 2 * Chc * P :=
    refCol_y0Norm_le Pr Fa_facts hChc0 hPE hFa_dom hFa_rep1 hFa_rep2 hFa_strip_hc hFa_Eint hFa_Ebd
  have hFa_y0_M : R10.y0Norm ha Pr P M
      (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) ≤ 2 * Chc * P := by
    refine le_trans ?_ hFa_y0
    unfold R10.y0Norm
    have hs : R10.stripSup ha P M (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) ≤
        R10.stripSup ha P M₁ (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 hM_le_M₁ hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom (R10.obsStrip_mono hP1 hM_le_M₁ hx)⟩
    linarith only [hs]
  have hFa_cold : ∀ x ∈ Ioc (0 : ℝ) (xof Ps innerC0 (-Z)),
      ‖ouRep ha (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)).1 x‖ ≤ 90 * P := fun x hx => by
    rw [hFa_rep1 x hx.1.le, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have h1 := (hFa_pt x hx.1.le).1
    have hx2 : x ≤ 2 := by
      have : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 Z := by
        unfold xof; linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ Z - innerC0 by linarith only [hZ10]) hPs0.le]
      linarith only [hx.2, this, hxh_hi]
    nlinarith only [h1, hx2, hP0]
  have hFa_strip : ∀ x ∈ Icc (xof Ps innerC0 (-Z)) (xof Ps innerC0 Z),
      |-(x * asmF' K K' β ν y x)| ≤ 90 * P ∧ |-(x * asmW' K K' β ν y x) - 2| ≤ 90 * P := fun x hx => by
    have hx0 : 0 ≤ x := by linarith only [hxc_lo, hx.1]
    have hx2 : x ≤ 2 := by linarith only [hxh_hi, hx.2]
    obtain ⟨h1, h2⟩ := hFa_pt x hx0
    have he2 : -(x * asmW' K K' β ν y x) - 2 = -(x * asmW' K K' β ν y x + 2) := by ring
    rw [abs_neg, he2, abs_neg]
    exact ⟨by nlinarith only [h1, hx2, hP0], by nlinarith only [h2, hx2, hP0]⟩
  have hFa_hot : ∀ x ∈ Ioi (xof Ps innerC0 Z),
      Pr.E x * ‖ouRep ha (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)).1 x‖ ^ 2 ≤ 1 := fun x hx => by
    have hx1 : 1 ≤ x := by
      have : (0 : ℝ) < 1 / P := by positivity
      linarith only [Fa_facts.hR1, hs_aR_lt, hs_xh, mem_Ioi.mp hx, this]
    have hx0 : 0 < x := by linarith only [hx1]
    obtain ⟨hf_b, hdf_b, _, hE_b⟩ := hhp_pt x (hxh_ge_hp.trans (mem_Ioi.mp hx).le)
    rw [hFa_rep1 x hx0.le, Complex.norm_real, Real.norm_eq_abs, abs_neg, hPE]
    unfold profE; rw [max_eq_left hx0.le]
    have hf_sq : |x * asmF' K K' β ν y x| ^ 2 ≤
        25 * P ^ 2 * (P ^ (-(2 * (H + 25))) * (1 + x) ^ (1 / 2 : ℝ)) := by
      have h1 : |x * asmF' K K' β ν y x| ≤ 5 * P * (P ^ (-(H + 25)) * (1 + x) ^ (1 / 4 : ℝ)) := by
        refine hdf_b.trans (mul_le_mul_of_nonneg_left (hf_b.trans ?_) (by positivity))
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x) hμa_hp)
          (Real.rpow_nonneg hP0.le _)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hP2 : (P ^ (-(H + 25))) ^ 2 = P ^ (-(2 * (H + 25))) := by
        rw [← Real.rpow_mul_natCast hP0.le]; congr 1; ring
      have h1x2 : ((1 + x) ^ (1 / 4 : ℝ)) ^ 2 = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by linarith only [hx1])]; congr 1; norm_num
      calc |x * asmF' K K' β ν y x| ^ 2 ≤ (5 * P * (P ^ (-(H + 25)) * (1 + x) ^ (1 / 4 : ℝ))) ^ 2 := hsq
        _ = 25 * P ^ 2 * ((P ^ (-(H + 25))) ^ 2 * ((1 + x) ^ (1 / 4 : ℝ)) ^ 2) := by ring
        _ = 25 * P ^ 2 * (P ^ (-(2 * (H + 25))) * (1 + x) ^ (1 / 2 : ℝ)) := by rw [hP2, h1x2]
    have h1x : (1 + x) ^ (1 / 2 : ℝ) / x ^ 2 ≤ 2 := by
      have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx1] : 1 ≤ 1 + x)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith only [h1, hx1]
    have hP_sm : 300 * (P ^ 4 * P ^ (-(2 * (H + 25)))) ≤ 1 := by
      have h1 : P ^ 4 * P ^ (-(2 * (H + 25))) = P ^ (4 - 2 * (H + 25)) := by
        rw [← Real.rpow_natCast P 4, ← Real.rpow_add hP0,
          show ((4 : ℕ) : ℝ) + -(2 * (H + 25)) = 4 - 2 * (H + 25) by push_cast; ring]
      have h2 : P ^ (4 - 2 * (H + 25)) ≤ 1 / P ^ 2 := by
        calc P ^ (4 - 2 * (H + 25)) ≤ P ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP1 (show 4 - 2 * (H + 25) ≤ -(2 : ℝ) by linarith only [hH6])
          _ = 1 / P ^ 2 := by
              rw [Real.rpow_neg hP0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div]
      rw [h1]
      calc 300 * P ^ (4 - 2 * (H + 25)) ≤ 300 * (1 / P ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 300 / P ^ 2 := by ring
        _ ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP12])
    calc Real.exp (asmW K K' β ν y x) * |x * asmF' K K' β ν y x| ^ 2
        ≤ (6 * P ^ 2 / x ^ 2) * (25 * P ^ 2 * (P ^ (-(2 * (H + 25))) * (1 + x) ^ (1 / 2 : ℝ))) :=
          mul_le_mul hE_b hf_sq (sq_nonneg _) (by positivity)
      _ = 150 * (P ^ 4 * P ^ (-(2 * (H + 25)))) * ((1 + x) ^ (1 / 2 : ℝ) / x ^ 2) := by ring
      _ ≤ 150 * (P ^ 4 * P ^ (-(2 * (H + 25)))) * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 300 * (P ^ 4 * P ^ (-(2 * (H + 25)))) := by ring
      _ ≤ 1 := hP_sm
  have hpin_half : (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P (asmW' K K' β ν y)| := by
    have h1 := (abs_le.mp hpin_close).1
    have h2 : 1 / 2 ≤ R10.pinNormDenom ω P (asmW' K K' β ν y) := by
      show 1 / 2 ≤ pinRaw ω P (fun x => -(x * asmW' K K' β ν y x) - 2); linarith only [h1]
    exact h2.trans (le_abs_self _)
  -- Glue `R_a` with `R`
  have h𝓛_eq : coupledLin ha hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    coupledLin_eq_of_eq_profile ha hν1 hν2.le hν0 (hPE_a.trans hPE.symm) (hPμ_a.trans hPμ.symm)
      fun x => (hPF_a x).trans (hPF x).symm
  have hR_a_eq : ∀ w ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)),
      R_a w = R w := fun w hw => by
    have HR_a' : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
        (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R_a := by
      rwa [h𝓛_eq] at HR_a
    exact (HR.eq_of_isResolventOn HR_a' hw).symm
  -- Unified point gain for ANY `ζ ∈ Metric.thickening δ 𝒵 ∪ sphere 0 ρ`
  have hgain_any : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      R10.PreparedLow P H J Kg (C_N * a ^ D_N) g →
      ∀ ζ ∈ Metric.thickening δ 𝒵 ∪ sphere (0 : ℂ) ρ,
        let z : ℂ := (a : ℂ) * ζ
        z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
        R10.pairFormDomain ha (R z g) ∧
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y)
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (R z g)) ≤
          2 * B_st * a ^ D_pin / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y)
              (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (R z g)).1‖ ≤
          B_E * a ^ D_pin / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R z g)‖ ≤ B_pin * a ^ D_pin / P := by
    intro g hg ζ hζ
    obtain ⟨hb_low, hb12, hb1, hre_gt, hζ_norm⟩ := hcov ζ hζ
    obtain ⟨hzR_a, hR_ord_a, _, hR_amp_a⟩ := hamp_pt (ζ / 2) hb_low hb12 hb1
    have hz_eq : (a : ℂ) * ζ = 2 * (a : ℂ) * (ζ / 2) := by ring
    have hzR : (a : ℂ) * ζ ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
      rw [hz_eq, ← h𝓛_eq]; exact hzR_a
    have hReq_z : R_a (2 * (a : ℂ) * (ζ / 2)) = R ((a : ℂ) * ζ) := by
      rw [← hz_eq]; exact hR_a_eq _ hzR
    rw [hReq_z] at hR_ord_a hR_amp_a
    have hz_n : ‖(a : ℂ) * ζ‖ ≤ 2 * B_Z * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      calc a * ‖ζ‖ ≤ a * (2 * B_Z) := mul_le_mul_of_nonneg_left hζ_norm ha.le
        _ = 2 * B_Z * a := by ring
    have hzP : ‖(a : ℂ) * ζ‖ ≤ P := by
      have : 2 * B_Z * a ≤ a ^ 2 := by nlinarith only [ha_BZ, ha]
      have : a ^ 2 ≤ P := by
        have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a / 2 by positivity)
        have h3 := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 3
        have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [hfac] at h3
        have : a ^ 2 ≤ (a / 2) ^ 3 / 6 := by nlinarith only [ha1200]
        linarith only [this, h3, hP_exp]
      linarith only [hz_n, ‹2 * B_Z * a ≤ a ^ 2›, this]
    have hzPs : ‖(a : ℂ) * ζ‖ ≤ Ps := by
      have : 2 * B_Z * a ≤ P / 2 := by
        have h1 : 2 * B_Z ≤ a / 1000 := by linarith only [ha_BZ]
        have h2 : a ^ 2 / 1000 ≤ P / 2 := by
          have h3 := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 3
          have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          rw [hfac] at h3
          have : a ^ 2 ≤ (a / 2) ^ 3 / 6 := by nlinarith only [ha1200]
          linarith only [this, h3, hP_exp, sq_nonneg a]
        nlinarith only [h1, h2, ha]
      linarith only [hz_n, this, hP_Ps.1]
    have hzre_a : -(a / 8) ≤ ((a : ℂ) * ζ).re := by
      rw [Complex.re_ofReal_mul]; nlinarith only [hre_gt, ha]
    have hzre : -(P / 4) ≤ ((a : ℂ) * ζ).re := by linarith only [hzre_a, haP, hP0]
    have hcoer : ((1 - ν) / 2) * a * (3 * a - 1) + ((a : ℂ) * ζ).re - Pr.μ ≥ a := by
      have h1 : 10 ≤ (1 - ν) * a := by
        have hν_pos : 0 < 1 - ν := by linarith only [hν2]
        have := (div_le_iff₀ hν_pos).mp (show 10 / (1 - ν) ≤ a by linarith only [ha_coer])
        linarith only [this]
      have h2 : 5 * a ≤ ((1 - ν) / 2) * a * (3 * a - 1) := by
        have : 1 ≤ 3 * a - 1 := by linarith only [ha1200]
        nlinarith only [h1, this, ha1200]
      linarith only [h2, hzre_a, hμ1, ha1200]
    obtain ⟨hd, hsup, hE_b, hpin_b⟩ := prelow_point_gain c Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc
      hPE hPF HR hzR rfl hP12 hPs12 hP_Ps.1 hP_Ps.2 hP_exp haP haPs hH6
      hZ10 hZPs hZ_le hεrel_half hz_n hzP hzPs hzre hcoer hs1 hs_Kg hs_xh hxh_74
      hxc_lo hxh_hi hxc_gauss hstrip_in_amp hobs_sub hE_glob hF_glob hE_s3 hF_s3 hF_74
      hE_cold hE_core hcold_EF hhot_EF hexp_xh hexp_end hrel hW_den hcold_Y1'
      hR_ord_a hR_amp_a hω hωs hpin_sub hFa_dom hFa_rep1 hFa_rep2
      hFa_cold hFa_strip hFa_hot hpin_half hCpincdef.ge hg
    rw [← hBstdef, ← hDpindef] at hsup
    rw [← hBEdef, ← hDpindef] at hE_b
    rw [← hBpindef, ← hDpindef] at hpin_b
    exact ⟨hzR, hd, hsup, hE_b, hpin_b⟩
  -- Analyticity of `R` on `sphere 0 (ρ * a)` for `cauchyRes_pinProj_halfDisc_bounds`
  have hRc : ContinuousOn R (sphere (0 : ℂ) (ρ * a)) := by
    obtain ⟨R', HR', hRd', -, -⟩ :=
      coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    exact (hRd'.continuousOn.mono hS_sub).congr fun w hw => HR.eq_of_isResolventOn HR' (hS_sub hw)
  -- Assemble the full theorem!
  refine ⟨ha, Pr, R, lamS, lamA, projS, projA, hPE, hPμ, hPF, HR,
    hS_sub, hlam_ne, hlamS_in, hlamA_in, hP_split, hrankS, hrankA,
    hSQ_diff, hSQ_eq, hpin_nz, hFa_dom, fun g hg => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Scaled neighborhood `Metric.thickening δ 𝒵`
    intro ζ hζ
    obtain ⟨hzR, hd, hsup, hE_b, hpin_b⟩ := hgain_any g hg ζ (Or.inl hζ)
    refine ⟨hzR, hd, ?_⟩
    unfold R10.y0Norm; rw [hCQdef]
    linarith only [hsup, hE_b, hpin_b,
      show (2 * B_st + B_E + B_pin) * a ^ D_pin / P =
        2 * B_st * a ^ D_pin / P + B_E * a ^ D_pin / P + B_pin * a ^ D_pin / P by ring]
  · -- (2) Joint central pole removal on `closedBall 0 (ρ * a / 2)`
    intro z hz
    have hρa_pos : 0 < ρ * a := by positivity
    have hS_gain : ∀ w ∈ sphere (0 : ℂ) (ρ * a),
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y)
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (R w g)) ≤
          2 * B_st * a ^ D_pin / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y)
              (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (R w g)).1‖ ≤
          B_E * a ^ D_pin / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ B_pin * a ^ D_pin / P := fun w hw => by
      have hζ_mem : w / (a : ℂ) ∈ sphere (0 : ℂ) ρ := by
        rw [mem_sphere_zero_iff_norm] at hw ⊢
        rw [norm_div, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        exact mul_div_cancel_right₀ ρ ha.ne'
      have hw_eq : (a : ℂ) * (w / (a : ℂ)) = w :=
        mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
      obtain ⟨_, _, h1, h2, h3⟩ := hgain_any g hg (w / (a : ℂ)) (Or.inr hζ_mem)
      rw [hw_eq] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨hd, hQy0, hpin_sq⟩ := cauchyRes_pinProj_halfDisc_bounds Pr ha hν1 hν2.le hν0 hP0
      hω hωs hρa_pos HR hS_sub hRc hFa_dom (by positivity) (by positivity) (by positivity)
      (fun w hw => (hS_gain w hw).1) (fun w hw => (hS_gain w hw).2.1) (fun w hw => (hS_gain w hw).2.2) hz
    refine ⟨hd, ?_⟩
    rw [hCQdef]
    linarith only [hQy0, hpin_sq,
      show 2 * (2 * B_st + B_E + B_pin) * a ^ D_pin / P =
        2 * (2 * B_st * a ^ D_pin / P + B_E * a ^ D_pin / P) + 2 * (B_pin * a ^ D_pin / P) by ring]
  · -- (3) Filtered triple `(W_z, k_z, v_z)` on `closedBall 0 (ρ * a / 2)`
    intro z hz
    have hρa_pos : 0 < ρ * a := by positivity
    have hS_gain : ∀ w ∈ sphere (0 : ℂ) (ρ * a),
        R10.stripSup ha P M (R10.pinProj ha ω P (asmW' K K' β ν y)
          (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (R w g)) ≤
          2 * B_st * a ^ D_pin / P ∧
        a ^ (-(1 / 4 : ℝ)) *
          ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
            (R10.pinProj ha ω P (asmW' K K' β ν y)
              (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (R w g)).1‖ ≤
          B_E * a ^ D_pin / P ∧
        ‖R10.pinX ha ω P (asmW' K K' β ν y) (R w g)‖ ≤ B_pin * a ^ D_pin / P := fun w hw => by
      have hζ_mem : w / (a : ℂ) ∈ sphere (0 : ℂ) ρ := by
        rw [mem_sphere_zero_iff_norm] at hw ⊢
        rw [norm_div, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        exact mul_div_cancel_right₀ ρ ha.ne'
      have hw_eq : (a : ℂ) * (w / (a : ℂ)) = w :=
        mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr ha.ne')
      obtain ⟨_, _, h1, h2, h3⟩ := hgain_any g hg (w / (a : ℂ)) (Or.inr hζ_mem)
      rw [hw_eq] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨hd, hQy0, hpin_sq⟩ := cauchyRes_pinProj_halfDisc_bounds Pr ha hν1 hν2.le hν0 hP0
      hω hωs hρa_pos HR hS_sub hRc hFa_dom (by positivity) (by positivity) (by positivity)
      (fun w hw => (hS_gain w hw).1) (fun w hw => (hS_gain w hw).2.1) (fun w hw => (hS_gain w hw).2.2) hz
    have hzn : ‖z‖ ≤ ρ * a / 2 := mem_closedBall_zero_iff.mp hz
    have hzn_a : ‖z‖ ≤ a / 2 := by nlinarith only [hzn, hρ32, ha]
    have hzP_den : P / 2 ≤ ‖z + (P : ℂ)‖ := by
      have h1 := norm_sub_norm_le (P : ℂ) (-z)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, add_comm] at h1
      linarith only [h1, hzn_a, haP, hP0]
    have hzP_ne : z + (P : ℂ) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hzP_den; linarith only [hzP_den, hP0]
    have hP_rat : ‖(P : ℂ) / (z + (P : ℂ))‖ ≤ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
        div_le_iff₀ (by linarith only [hzP_den, hP0])]
      linarith only [hzP_den]
    have hz_rat : ‖z / (z + (P : ℂ))‖ ≤ a / P := by
      rw [norm_div, div_le_div_iff₀ (by linarith only [hzP_den, hP0]) hP0]
      nlinarith only [hzn_a, hzP_den, hP0, ha]
    -- Use `W_z = Q_p (SQ z g) + (z / (z + P)) (ℓ (SQ z g)) • F_a`!
    unfold R10.y0C2Norm R10.filterTriple
    dsimp only
    rw [R10.filterW_eq_pinProj_add hzP_ne]
    have hQp_dom : R10.pairFormDomain ha (R10.pinProj ha ω P (asmW' K K' β ν y)
        (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (cauchyRes R 0 (ρ * a) z g)) :=
      hd.sub (hFa_dom.smul _)
    have hW_tri := R10.y0Norm_add_le (Pr := Pr) (P := P) (M := M) hP0 hQp_dom
      (hFa_dom.smul ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)))
    have hW_sm := R10.y0Norm_smul_le (Pr := Pr) (P := P) (M := M) hP0
      ((z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)) hFa_dom
    have hW_corr : ‖(z / (z + (P : ℂ))) * R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)‖ *
        R10.y0Norm ha Pr P M (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) ≤
        4 * Chc * B_pin * a ^ D_filt / P := by
      rw [norm_mul]
      have h1 : ‖z / (z + (P : ℂ))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)‖ ≤
          (a / P) * (2 * (B_pin * a ^ D_pin / P)) :=
        mul_le_mul hz_rat hpin_sq (norm_nonneg _) (by positivity)
      have hpow : a * a ^ D_pin = a ^ D_filt := by
        rw [hDfiltdef, mul_comm, ← Real.rpow_add_one ha.ne']
      calc ‖z / (z + (P : ℂ))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)‖ *
            R10.y0Norm ha Pr P M (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y))
          ≤ ((a / P) * (2 * (B_pin * a ^ D_pin / P))) * (2 * Chc * P) :=
            mul_le_mul h1 hFa_y0_M (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
        _ = 4 * Chc * B_pin * (a * a ^ D_pin) / P := by field_simp [hP0.ne']; ring
        _ = 4 * Chc * B_pin * a ^ D_filt / P := by rw [hpow]
    have hk_bd : ‖R10.filterK ha ω P (asmW' K K' β ν y) z (cauchyRes R 0 (ρ * a) z g)‖ ≤
        4 * B_pin * a ^ D_pin / P := by
      unfold R10.filterK; rw [norm_mul]
      calc ‖(P : ℂ) / (z + (P : ℂ))‖ * ‖R10.pinX ha ω P (asmW' K K' β ν y) (cauchyRes R 0 (ρ * a) z g)‖
          ≤ 2 * (2 * (B_pin * a ^ D_pin / P)) := mul_le_mul hP_rat hpin_sq (norm_nonneg _) zero_le_two
        _ = 4 * B_pin * a ^ D_pin / P := by ring
    have hv_bd : ‖R10.filterV ha ω P (asmW' K K' β ν y) z (cauchyRes R 0 (ρ * a) z g)‖ ≤
        2 * B_pin * a ^ D_filt / P := by
      unfold R10.filterV; rw [norm_mul]
      have hpow : a * a ^ D_pin = a ^ D_filt := by
        rw [hDfiltdef, mul_comm, ← Real.rpow_add_one ha.ne']
      calc ‖z‖ * ‖R10.filterK ha ω P (asmW' K K' β ν y) z (cauchyRes R 0 (ρ * a) z g)‖
          ≤ (a / 2) * (4 * B_pin * a ^ D_pin / P) := mul_le_mul hzn_a hk_bd (norm_nonneg _) (by positivity)
        _ = 2 * B_pin * (a * a ^ D_pin) / P := by ring
        _ = 2 * B_pin * a ^ D_filt / P := by rw [hpow]
    have ha_up : a ^ D_pin ≤ a ^ D_filt := Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDfiltdef]; linarith)
    have hQy0_f : R10.y0Norm ha Pr P M (R10.pinProj ha ω P (asmW' K K' β ν y)
        (R10.refCol a (asmF' K K' β ν y) (asmW' K K' β ν y)) (cauchyRes R 0 (ρ * a) z g)) ≤
        2 * C_Q * a ^ D_filt / P := by
      have h1 : 2 * (2 * B_st * a ^ D_pin / P + B_E * a ^ D_pin / P) = 2 * C_Q * a ^ D_pin / P := by
        rw [hCQdef]; ring
      rw [h1] at hQy0
      exact hQy0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_up (by positivity)) hP0.le)
    have hk_f : ‖R10.filterK ha ω P (asmW' K K' β ν y) z (cauchyRes R 0 (ρ * a) z g)‖ ≤
        4 * B_pin * a ^ D_filt / P :=
      hk_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_up (by positivity)) hP0.le)
    rw [hCfiltdef]
    linarith only [hW_tri, hW_sm, hW_corr, hQy0_f, hk_f, hv_bd,
      show (2 * C_Q + (4 * Chc + 6) * B_pin) * a ^ D_filt / P =
        2 * C_Q * a ^ D_filt / P + 4 * Chc * B_pin * a ^ D_filt / P +
        4 * B_pin * a ^ D_filt / P + 2 * B_pin * a ^ D_filt / P by ring]

end PreLowTheoremFamily

end ThermoBlowup.BurnRows
