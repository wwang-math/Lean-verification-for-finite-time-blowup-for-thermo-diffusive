/-
Copyright (c) 2026. All rights reserved.

# The scalar bracket kernel and the local thermal kernel (`greenV4:bracket`, `pocketv4:kernels`)

**The bracket kernel** (`green_bracket_kernel`). On `greenV4:region` the bracket operator
`𝒦_z = Γ_z(I - EΦ_z)` has, at every `y ≥ 0`, the column representer
`J_y = j^Γ_y - Γ_z(E j^Φ_y)` (with `j^Γ_y`, `j^Φ_y` the column representers of `Γ_z`, `Φ_z`); it lies
in the form domain, so `K̂_z(x, y) = √m(x)Ĵ_y(x)` is the conjugated kernel, and
`K̂_z(x, y) = G_z(x, y) - ⟨k^Γ_x, Ej^Φ_y⟩`, which is the kernel formula
`G_z(x, y) - ∫G_z(x, t)E(t)F_z(t, y)dt` of equation `greenV4:bracket-kernel` with the integral
realized as the row-column pairing (no Fubini or density argument is needed). Hence
`|K̂_z(x, y)| ≤ A + ‖E‖_∞BC` with `A⁸ ≤ 2¹⁹/R⁴`, `B⁴ ≤ 16/R³ + 32a/R⁴`, `C⁴ ≤ 4096/R³ + 512a/R⁴`,
i.e. `|K̂_z| ≤ C(R^{-1/2} + ‖E‖_∞R^{-3/2})` (equation `greenV4:bracket-bound`).

**The local thermal kernel** (`thermal_local_kernel`). For `0 < |z| ≤ a/2` the thermal resolvent
splits as `Γ_z = P_t/z + R_t(z)`; the residue has the explicit conjugated kernel
`P̂_t(x, y) = h₀²e^{-a(x² + y²)/4}` (`h₀` the constant normalized Hermite function), and the regular
part has rows and columns `‖k‖⁴ ≤ 10/a³` and point values through `R_t(z) = R_t(τ) + (τ - z)R_t(τ)R_t(z)`
at `τ = a/2`, so `|Γ̂_z(x, y) - P̂_t(x, y)/z|` is bounded by `C a^{-1/2}` uniformly in `z`
(equation `pocketv4:localthermal` before the parameter relations).
-/
import ThermoBlowup.KernelPoints

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup

section Bracket

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma norm_mulOp_apply_le {E : ℝ → ℝ} (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE)
    (hKE : ∀ x, |E x| ≤ KE) (u : 𝓗) : ‖mulOp E hE hKE0 hKE u‖ ≤ KE * ‖u‖ := by
  have h : ‖mulOp (μ := ouMeasure a) E hE hKE0 hKE‖ ≤ KE := LinearMap.mkContinuous_norm_le _ hKE0 _
  exact ((mulOp E hE hKE0 hKE).le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma conjRep_sub_of_mem (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) (huv : u - v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    conjRep ha (u - v) x = conjRep ha u x - conjRep ha v x := by
  have h := conjRep_add_of_mem ha huv hv (by rw [sub_add_cancel]; exact hu) hx
  rw [sub_add_cancel] at h
  rw [h]; ring

variable {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V}
  {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The scalar bracket kernel on `greenV4:region`** (Corollary `greenV4:bracket`): the bracket
operator `𝒦_z = Γ_z - Γ_zEΦ_z` has column representers `J_y` in the form domain, and its conjugated
kernel `K̂_z(x, y) = √m(x)Ĵ_y(x)` satisfies `|K̂_z(x, y)| ≤ A + ‖E‖_∞BC` with `A = |G_z(x, y)|`,
`A⁸ ≤ 2¹⁹/R⁴`, `B = ‖G_z(x, ·)‖`, `B⁴ ≤ 16/R³ + 32a/R⁴`, `C = ‖F_z(·, y)‖`,
`C⁴ ≤ 4096/R³ + 512a/R⁴`. -/
theorem green_bracket_kernel (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) (hz8 : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (h4a : 4 * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗) (hm : ∀ g, Φ g ∈ ouDomain ha)
    (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) (E : ℝ → ℝ) (hE : Measurable E) {KE : ℝ}
    (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE) {y : ℝ} (hy : 0 ≤ y) :
    ∃ J : 𝓗, J ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz8 hz0 -
        (freeResolvent ha hz8 hz0).comp ((mulOp E hE hKE0 hKE).comp Φ)) g) y = inner ℂ J g) ∧
      ∀ x, 0 ≤ x → ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A ^ 8 ≤ 2 ^ 19 / ‖z‖ ^ 4 ∧
        B ^ 4 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 ∧ C ^ 4 ≤ 4096 / ‖z‖ ^ 3 + 512 * a / ‖z‖ ^ 4 ∧
        ‖conjRep ha J x‖ ≤ A + KE * B * C := by
  set Γ := freeResolvent ha hz8 hz0 with hΓdef
  set M := mulOp (μ := ouMeasure a) E hE hKE0 hKE with hMdef
  obtain ⟨jΓ, hjΓf, hjΓg, -, -, hG⟩ := green_thermal_point_kernel ha hz8 hz0 h4a hy
  obtain ⟨jΦ, hjΦ4, hjΦg⟩ := green_fuel_kernel_col hVμ hμa hc hzre hzR Φ hm hΦ hy
  obtain ⟨hΦadj, -, -⟩ := green_adjoint_dual hVμ hμa hc hzre hzR Φ hm hΦ
  have hΓadj : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := by
    intro g; rw [hΓdef, adjoint_freeResolvent]; exact freeResolvent_mem_ouDomain ha _ _ g
  have hΓm : ∀ g, Γ g ∈ ouDomain ha := freeResolvent_mem_ouDomain ha hz8 hz0
  -- the adjoint of the bracket
  have hadj : ∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (M.comp Φ)) g =
      ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (M (ContinuousLinearMap.adjoint Γ g)) := by
    intro g
    refine ext_inner_left ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ,
      ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, ← inner_mulOp]
  set J := jΓ - Γ (M jΦ) with hJdef
  have hJf : J ∈ formDomain ha := by
    rw [hJdef, sub_eq_add_neg, ← neg_one_smul ℂ (Γ (M jΦ))]
    exact add_mem_formDomain ha hjΓf
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ (hΓm _)⟩)
  refine ⟨J, hJf, fun g => ?_, fun x hx => ?_⟩
  · have h1 := hΓadj g
    have h2 := hΦadj (M (ContinuousLinearMap.adjoint Γ g))
    rw [hadj, conjRep_sub_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, h1⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, h2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).sub_mem h1 h2⟩) hy, hjΓg, hjΦg, hJdef,
      inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right Γ, hMdef, inner_mulOp]
  · obtain ⟨kΓ, hkΓ4, hkΓg⟩ := freeResolvent_kernel_row ha hz8 hz0 hx
    refine ⟨‖conjRep ha jΓ x‖, ‖kΓ‖, ‖jΦ‖, norm_nonneg _, norm_nonneg _, norm_nonneg _,
      hG x hx, hkΓ4, hjΦ4, ?_⟩
    have hΓf : Γ (M jΦ) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hΓm _⟩
    rw [hJdef, conjRep_sub_of_mem ha hjΓf hΓf (by rw [← hJdef]; exact hJf) hx, hkΓg]
    calc ‖conjRep ha jΓ x - inner ℂ kΓ (M jΦ)‖ ≤ ‖conjRep ha jΓ x‖ + ‖kΓ‖ * ‖M jΦ‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))
      _ ≤ ‖conjRep ha jΓ x‖ + ‖kΓ‖ * (KE * ‖jΦ‖) := by
          gcongr; exact norm_mulOp_apply_le hE hKE0 hKE jΦ
      _ = ‖conjRep ha jΓ x‖ + KE * ‖kΓ‖ * ‖jΦ‖ := by ring

end Bracket

/-! ### The regular thermal part and the local thermal kernel -/

section LocalThermal

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma thermReg_mem_ouDomain (ha : 0 < a) (z : ℂ) (g : 𝓗) : thermReg ha z g ∈ ouDomain ha := by
  show Memℓp _ 2
  have hb : ∀ n : ℕ, ‖(2 * a * n : ℂ) * tRegDiag a z n‖ ≤ 2 := by
    intro n
    unfold tRegDiag
    split_ifs with h0 hz
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 := resCoeff_le_small ha hz hn
      rw [norm_mul]
      have h2 : ‖(2 * a * n : ℂ)‖ = 2 * a * n := by
        rw [show (2 * a * n : ℂ) = ((2 * a * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [h2]
      calc 2 * a * n * ‖resCoeff a z n‖ ≤ 2 * a * n * (a * n)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 := by field_simp
    · simp
  have := memℓp_weight hb ((hermiteBasis ha).repr g)
  convert this using 1
  funext n
  rw [repr_thermReg]; ring

/-- `D(R_t(z)g) ≤ (2/a)‖g‖²`. -/
lemma formNormSq_thermReg_le (ha : 0 < a) (z : ℂ) (g : 𝓗) :
    formNormSq ha (thermReg ha z g) ≤ 2 / a * ‖g‖ ^ 2 := by
  rw [norm_sq_eq_tsum_repr ha, ← tsum_mul_left, formNormSq]
  have hterm : ∀ n : ℕ,
      2 * a * n * ‖((hermiteBasis ha).repr (thermReg ha z g) : ℕ → ℂ) n‖ ^ 2 ≤
        2 / a * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
    intro n
    rw [repr_thermReg, norm_mul, mul_pow]
    have hX : 0 ≤ ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by positivity
    unfold tRegDiag
    split_ifs with h0 hz
    · rw [norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero]; positivity
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have han : 0 < a * n := by positivity
      have h1 := resCoeff_le_small ha hz hn
      have h2 : ‖resCoeff a z n‖ ^ 2 ≤ ((a * n)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 2 * a * n * ((a * n)⁻¹) ^ 2 ≤ 2 / a := by
        have e : 2 * a * n * ((a * n)⁻¹) ^ 2 = 2 / (a * n) := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_left (by norm_num) ha (by nlinarith)
      calc 2 * a * n * (‖resCoeff a z n‖ ^ 2 * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2)
          = (2 * a * n * ‖resCoeff a z n‖ ^ 2) * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
            ring
        _ ≤ (2 * a * n * ((a * n)⁻¹) ^ 2) * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 := by
            gcongr
        _ ≤ 2 / a * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 hX
    · rw [norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero]; positivity
  have hs : Summable fun n => 2 / a * ‖((hermiteBasis ha).repr g : ℕ → ℂ) n‖ ^ 2 :=
    (summable_repr_sq ha g).mul_left _
  exact (Summable.of_nonneg_of_le (fun n => by positivity) hterm hs).tsum_le_tsum hterm hs

/-- `R_t(z)* = R_t(z̄)`. -/
lemma adjoint_thermReg (ha : 0 < a) (z : ℂ) :
    ContinuousLinearMap.adjoint (thermReg ha z) = thermReg ha (conj z) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [inner_eq_tsum_repr ha, inner_eq_tsum_repr ha]
  congr 1; funext n
  rw [repr_thermReg, repr_thermReg, map_mul]
  have e : conj (tRegDiag a (conj z) n) = tRegDiag a z n := by
    unfold tRegDiag
    simp only [Complex.norm_conj]
    split_ifs <;> simp only [resCoeff, map_inv₀, map_add, map_mul, Complex.conj_conj, map_ofNat,
      map_natCast, Complex.conj_ofReal, map_zero]
  rw [e]; ring

/-- **The rows of the regular thermal kernel**: `‖R̂_t(z)(x, ·)‖⁴ ≤ 10/a³`. -/
theorem thermReg_kernel_row (ha : 0 < a) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 10 / a ^ 3 ∧ ∀ g, conjRep ha (thermReg ha z g) x = inner ℂ k g := by
  obtain ⟨k, hk, hkg⟩ := kernel_row ha (thermReg ha z) (thermReg_mem_ouDomain ha z)
    (norm_thermReg_le ha z) (by positivity : (0 : ℝ) ≤ 2 / a) (formNormSq_thermReg_le ha z) hx
  refine ⟨k, hk.trans (le_of_eq ?_), hkg⟩
  field_simp; ring

/-- **The columns of the regular thermal kernel**: `‖R̂_t(z)(·, y)‖⁴ ≤ 10/a³`. -/
theorem thermReg_kernel_col (ha : 0 < a) (z : ℂ) {y : ℝ} (hy : 0 ≤ y) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 10 / a ^ 3 ∧
      ∀ g, conjRep ha (ContinuousLinearMap.adjoint (thermReg ha z) g) y = inner ℂ k g := by
  rw [adjoint_thermReg]; exact thermReg_kernel_row ha (conj z) hy

lemma thermProj_apply (ha : 0 < a) (g : 𝓗) :
    thermProj ha g = (((hermiteBasis ha).repr g : ℕ → ℂ) 0) • hermiteBasis ha 0 := by
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [repr_thermProj, map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, smul_eq_mul]
  unfold tProjDiag
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have h0 : n ≠ 0 := hpos.ne'
    simp [h0]

lemma adjoint_thermProj (ha : 0 < a) :
    ContinuousLinearMap.adjoint (thermProj ha) = thermProj ha := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [thermProj_apply, thermProj_apply, inner_smul_left, inner_smul_right,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_conj_symm]
  ring

lemma ouRep_hermiteBasis_zero (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (hermiteBasis ha 0) x = (((hermC a 0)⁻¹ : ℝ) : ℂ) := by
  have hmem : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩
  refine tendsto_nhds_unique (tendsto_partial_sum ha hmem hx)
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_)
  rw [HilbertBasis.repr_self, Finset.sum_eq_single 0]
  · rw [lp.single_apply, Pi.single_eq_same, one_mul, hermFun_zero]
  · intro b _ hb; rw [lp.single_apply, Pi.single_eq_of_ne hb, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The weight of the thermal residue: `c(t) = e^{-at²/4}/h₀`, `h₀ = (∫_0^∞e^{-at²/2})^{1/2}`. -/
noncomputable def resWeight (a t : ℝ) : ℝ := Real.exp (-(a * t ^ 2) / 4) * (hermC a 0)⁻¹

lemma resWeight_nonneg (ha : 0 < a) (t : ℝ) : 0 ≤ resWeight a t :=
  mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (hermC_pos ha 0).le)

lemma conjRep_hermiteBasis_zero (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    conjRep ha (hermiteBasis ha 0) x = ((resWeight a x : ℝ) : ℂ) := by
  rw [conjRep, ouRep_hermiteBasis_zero ha hx, resWeight]; push_cast; ring

/-- **The thermal residue kernel**: `√m(y)(P_tg)^(y) = ⟨c(y)h₀, g⟩`, i.e.
`P̂_t(x, y) = c(x)c(y) = e^{-a(x² + y²)/4}/∫_0^∞e^{-at²/2}`. -/
lemma thermProj_column (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) (g : 𝓗) :
    conjRep ha (thermProj ha g) y = inner ℂ (((resWeight a y : ℝ) : ℂ) • hermiteBasis ha 0) g := by
  have hm0 : (hermiteBasis ha 0 : 𝓗) ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, hermiteBasis_mem_ouDomain ha 0⟩
  rw [thermProj_apply, conjRep_smul_of_mem ha _ hm0
    (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ (hermiteBasis_mem_ouDomain ha 0)⟩) hy,
    conjRep_hermiteBasis_zero ha hy, inner_smul_left, Complex.conj_ofReal,
    HilbertBasis.repr_apply_apply]
  ring

/-- **The local thermal kernel** (`pocketv4:kernels`, equation `pocketv4:localthermal` before the
parameter relations): for `0 < |z| ≤ a/2`, `Re z ≥ -a/8`, the column representer `j` of `Γ_z` lies in
the form domain and its kernel `Γ̂_z(x, y) = √m(x)ĵ(x)` satisfies
`|Γ̂_z(x, y) - c(x)c(y)/z| ≤ A + (17a/2)BC + (2/a)c(x)c(y) + aDE` with `A⁸ ≤ 2⁷/a⁴`, `B⁴ ≤ 1/a³`,
`C⁴ ≤ 640/a³`, `D⁴, E⁴ ≤ 10/a³`, where `c(t) = e^{-at²/4}/h₀` and
`c(x)c(y) = e^{-a(x² + y²)/4}/∫_0^∞e^{-at²/2}`: the regular part is `O(a^{-1/2})` uniformly in `z`. -/
theorem thermal_local_kernel (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hzs : ‖z‖ ≤ a / 2) {y : ℝ} (hy : 0 ≤ y) :
    ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g) y =
        inner ℂ j g) ∧
      ∀ x, 0 ≤ x → ∃ A B C D E : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧
        A ^ 8 ≤ 2 ^ 7 / a ^ 4 ∧ B ^ 4 ≤ 1 / a ^ 3 ∧ C ^ 4 ≤ 640 / a ^ 3 ∧
        D ^ 4 ≤ 10 / a ^ 3 ∧ E ^ 4 ≤ 10 / a ^ 3 ∧
        ‖conjRep ha j x - z⁻¹ * ((resWeight a x * resWeight a y : ℝ) : ℂ)‖ ≤
          A + 17 * a / 2 * B * C + 2 / a * (resWeight a x * resWeight a y) + a * D * E := by
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℂ, τ = ((a / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hτn : ‖τ‖ = a / 2 := by
    rw [hτdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hτre : τ.re = a / 2 := by rw [hτdef, Complex.ofReal_re]
  have hτ8 : -(a / 8) ≤ τ.re := by rw [hτre]; linarith
  have hτ0 : τ ≠ 0 := by intro h; rw [h, norm_zero] at hτn; linarith
  have hτs : ‖τ‖ ≤ a / 2 := le_of_eq hτn
  have hm0 : (hermiteBasis ha 0 : 𝓗) ∈ ouDomain ha := hermiteBasis_mem_ouDomain ha 0
  set jP : 𝓗 := ((resWeight a y : ℝ) : ℂ) • hermiteBasis ha 0 with hjP
  have hjPm : jP ∈ ouDomain ha := (ouDomain ha).smul_mem _ hm0
  have hjPf : jP ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hjPm⟩
  have hPf : ∀ g, thermProj ha g ∈ formDomain ha := fun g => by
    rw [thermProj_apply]
    exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hm0⟩
  have hPadj : ∀ x g, inner ℂ (thermProj ha x) g = inner ℂ x (thermProj ha g) := by
    intro x g
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_thermProj]
  -- the column of `Γ_τ`
  obtain ⟨jΓ, hjΓf, hjΓg, hKτ⟩ := thermal_point_kernel ha hτ8 hτ0 hy
  -- the column of `R_t(τ) = Γ_τ - P_t/τ`
  have hsplitτ := freeResolvent_split ha hτ8 hτ0 (by rw [hτn])
  set jR := jΓ - τ⁻¹ • jP with hjR
  have hjRf : jR ∈ formDomain ha := by
    rw [hjR, sub_eq_add_neg, ← neg_smul]
    exact add_mem_formDomain ha hjΓf
      (mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hjPm⟩)
  have hΓτadj : ∀ g, ContinuousLinearMap.adjoint (freeResolvent ha hτ8 hτ0) g ∈ ouDomain ha := by
    intro g; rw [adjoint_freeResolvent]; exact freeResolvent_mem_ouDomain ha _ _ g
  have hRτadj : ∀ g, ContinuousLinearMap.adjoint (thermReg ha τ) g =
      ContinuousLinearMap.adjoint (freeResolvent ha hτ8 hτ0) g - conj τ⁻¹ • thermProj ha g := by
    intro g
    refine ext_inner_left ℂ fun x => ?_
    have e : thermReg ha τ x = freeResolvent ha hτ8 hτ0 x - τ⁻¹ • thermProj ha x := by
      rw [hsplitτ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]; abel
    rw [ContinuousLinearMap.adjoint_inner_right, e, inner_sub_left, inner_smul_left,
      inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hPadj]
  have hjRg : ∀ g, conjRep ha (ContinuousLinearMap.adjoint (thermReg ha τ) g) y =
      inner ℂ jR g := by
    intro g
    have h1 := hΓτadj g
    have h2 : conj τ⁻¹ • thermProj ha g ∈ formDomain ha := by
      rw [thermProj_apply, smul_smul]
      exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hm0⟩
    have h3 : ContinuousLinearMap.adjoint (freeResolvent ha hτ8 hτ0) g -
        conj τ⁻¹ • thermProj ha g ∈ formDomain ha := by
      rw [← hRτadj, adjoint_thermReg]
      exact mem_formDomain_of_ouDomain ha ⟨_, thermReg_mem_ouDomain ha _ g⟩
    rw [hRτadj, conjRep_sub_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, h1⟩) h2 h3 hy,
      conjRep_smul_of_mem ha _ (hPf g) h2 hy, hjΓg, thermProj_column ha hy]
    simp only [hjR, hjP, inner_sub_left, inner_smul_left]
  -- the column of `R_t(z)` and the transfer
  obtain ⟨jRz, hjRz4, hjRzg⟩ := thermReg_kernel_col ha z hy
  have hid : ∀ g, thermReg ha z g = thermReg ha τ g + (τ - z) • thermReg ha τ (thermReg ha z g) := by
    intro g
    have h := thermReg_identity ha hzs hτs
    rw [thermReg_comm ha z τ] at h
    have h' := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T g) h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply] at h'
    rw [← h']; abel
  have hzf : ∀ g, ContinuousLinearMap.adjoint (thermReg ha z) g ∈ formDomain ha := fun g => by
    rw [adjoint_thermReg]; exact mem_formDomain_of_ouDomain ha ⟨_, thermReg_mem_ouDomain ha _ g⟩
  have hτf : ∀ g, ContinuousLinearMap.adjoint (thermReg ha τ) g ∈ formDomain ha := fun g => by
    rw [adjoint_thermReg]; exact mem_formDomain_of_ouDomain ha ⟨_, thermReg_mem_ouDomain ha _ g⟩
  have htr := column_transfer ha (thermReg ha z) (thermReg ha τ) z τ hid hzf hτf hy hjRzg hjRg
  have hRm : thermReg ha τ jRz ∈ ouDomain ha := thermReg_mem_ouDomain ha τ jRz
  have hRf : thermReg ha τ jRz ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, hRm⟩
  have hsf : (τ - z) • thermReg ha τ jRz ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hRm⟩
  have hjRzf : jRz ∈ formDomain ha := by rw [htr]; exact add_mem_formDomain ha hjRf hsf
  -- the column of `Γ_z = P_t/z + R_t(z)`
  have hsplit := freeResolvent_split ha hz hz0 hzs
  set j := z⁻¹ • jP + jRz with hjdef
  have hzjPf : z⁻¹ • jP ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hjPm⟩
  have hjf : j ∈ formDomain ha := add_mem_formDomain ha hzjPf hjRzf
  refine ⟨j, hjf, fun g => ?_, fun x hx => ?_⟩
  · have hΓadj : ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) g =
        conj z⁻¹ • thermProj ha g + ContinuousLinearMap.adjoint (thermReg ha z) g := by
      refine ext_inner_left ℂ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hsplit, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, inner_add_left, inner_smul_left, inner_add_right,
        inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hPadj]
    have h2 : conj z⁻¹ • thermProj ha g ∈ formDomain ha := by
      rw [thermProj_apply, smul_smul]
      exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hm0⟩
    have h3 : conj z⁻¹ • thermProj ha g + ContinuousLinearMap.adjoint (thermReg ha z) g ∈
        formDomain ha := by
      rw [← hΓadj, adjoint_freeResolvent]
      exact mem_formDomain_of_ouDomain ha ⟨_, freeResolvent_mem_ouDomain ha _ _ g⟩
    rw [hΓadj, conjRep_add_of_mem ha h2 (hzf g) h3 hy,
      conjRep_smul_of_mem ha _ (hPf g) h2 hy, thermProj_column ha hy, hjRzg]
    simp only [hjdef, hjP, inner_add_left, inner_smul_left]
  · obtain ⟨A, B, C, hA0, hB0, hC0, hA, hB, hC, hKτx⟩ := hKτ x hx
    obtain ⟨kR, hkR4, hkRg⟩ := thermReg_kernel_row ha τ hx
    refine ⟨A, B, C, ‖kR‖, ‖jRz‖, hA0, hB0, hC0, norm_nonneg _, norm_nonneg _, hA, hB, ?_, hkR4,
      hjRz4, ?_⟩
    · refine hC.trans (le_of_eq ?_)
      rw [hτn]; field_simp; ring
    · have hPx : conjRep ha jP x = ((resWeight a x * resWeight a y : ℝ) : ℂ) := by
        rw [hjP, conjRep_smul_of_mem ha _ (mem_formDomain_of_ouDomain ha ⟨_, hm0⟩) hjPf hx,
          conjRep_hermiteBasis_zero ha hx]
        push_cast; ring
      have e1 : conjRep ha j x = z⁻¹ * conjRep ha jP x + conjRep ha jRz x := by
        rw [hjdef, conjRep_add_of_mem ha hzjPf hjRzf hjf hx,
          conjRep_smul_of_mem ha _ hjPf hzjPf hx]
      have e2 : conjRep ha jRz x = conjRep ha jR x + (τ - z) * inner ℂ kR jRz := by
        conv_lhs => rw [htr]
        rw [conjRep_add_of_mem ha hjRf hsf (by rw [← htr]; exact hjRzf) hx,
          conjRep_smul_of_mem ha _ hRf hsf hx, hkRg]
      have hτjPf : τ⁻¹ • jP ∈ formDomain ha :=
        mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ hjPm⟩
      have e3 : conjRep ha jR x = conjRep ha jΓ x - τ⁻¹ * conjRep ha jP x := by
        rw [hjR, conjRep_sub_of_mem ha hjΓf hτjPf hjRf hx, conjRep_smul_of_mem ha _ hjPf hτjPf hx]
      rw [e1, e2, e3, hPx]
      have hτz : ‖τ - z‖ ≤ a := by
        calc ‖τ - z‖ ≤ ‖τ‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ a := by rw [hτn]; linarith
      have hτinv : ‖τ⁻¹‖ = 2 / a := by rw [norm_inv, hτn]; field_simp
      have hw0 : 0 ≤ resWeight a x * resWeight a y :=
        mul_nonneg (resWeight_nonneg ha x) (resWeight_nonneg ha y)
      have hrw : ‖((resWeight a x * resWeight a y : ℝ) : ℂ)‖ = resWeight a x * resWeight a y := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
      calc ‖z⁻¹ * ((resWeight a x * resWeight a y : ℝ) : ℂ) +
            (conjRep ha jΓ x - τ⁻¹ * ((resWeight a x * resWeight a y : ℝ) : ℂ) +
              (τ - z) * inner ℂ kR jRz) - z⁻¹ * ((resWeight a x * resWeight a y : ℝ) : ℂ)‖
          = ‖conjRep ha jΓ x - τ⁻¹ * ((resWeight a x * resWeight a y : ℝ) : ℂ) +
              (τ - z) * inner ℂ kR jRz‖ := by ring_nf
        _ ≤ ‖conjRep ha jΓ x‖ + ‖τ⁻¹‖ * (resWeight a x * resWeight a y) +
              ‖τ - z‖ * (‖kR‖ * ‖jRz‖) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add le_rfl (by rw [norm_mul, hrw]))) ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ (A + (8 * a + a / 2) * B * C) + 2 / a * (resWeight a x * resWeight a y) +
              a * (‖kR‖ * ‖jRz‖) := by
            rw [hτinv]
            gcongr
            rw [hτn] at hKτx; exact hKτx
        _ = A + 17 * a / 2 * B * C + 2 / a * (resWeight a x * resWeight a y) +
              a * ‖kR‖ * ‖jRz‖ := by ring

end LocalThermal

end ThermoBlowup
