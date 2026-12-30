/-
# Task N (self-assigned), part 1: native row energy and the local scalar rows in the sector

* `native_row_energy`: the row `t ↦ G_z(η, t)` of the native Robin kernel has
  `∫_{−Z}^∞ W₀|G_z(η, t)|²dt ≤ 36C_trℓ(η)` (`ℓ(η) = 1 + (h − η)₊ ≤ 2Z`), the point-source
  energy of `nativesectorv4:green` read along a row (transposition symmetry).
* `frak_le_green`: the common-restoration factor is at most `e` along a row:
  `|𝔑_z(η, t)| ≤ e|G_z(η, t)|` for `η ∈ [−Z, Z]`, `t ≥ −Z` (its exponent decreases in `t`).
* `local_row`: the local scalar rows of `burninterv4:scalar` (equations `burninterv4:local-E`,
  `burninterv4:local-r`, the scalar parts). For a source `g` with `|g| ≤ s|h|`, where
  `s² ≤ ΛE = ΛνP²q_β` on the cut and `∫_0^{x_c}s² ≤ ε_c` on the cold side, and every
  `η ∈ [−Z, Z]` (so `x = x(η)` covers the logarithmic interval and the cut `x_c = x(−Z)`),
  `|√m(x)(Φ_zg)(x)| ≤ (√(72e²ΛC_trZ/(νP)) + 128R^{−1/2}√ε_c)‖h‖`.
  Here `‖h‖` is the norm of `L²(e^{−ay²/2}dy)`. The paper's `X` has density `m = κe^{−ay²/2}` with
  `Pm(1) ≍ √a`, so `‖h‖ = κ^{−1/2}‖h‖_X ≍ a^{−1/4}e^{−a/4}√P‖h‖_X`, and the physical value is
  `e^{ax²/4}` times the conjugated one (`e^{a(x²−1)/4} ≤ e` on the cut when `2aZ ≤ P`). The first
  term therefore gives the paper's `sup_{I_M ∪ {x_c}}|Φ_z√Eh| ≤ N(a)‖h‖_X` (`Λ = 1`; the factor
  `√Z` is the logarithmic factor the paper counts in `N(a)`) and its `√r` version
  (`r = ν⁻¹Ef`, `Λ = sup f/ν`). The cold term is `≤ N(a)‖h‖_X` once `ε_c ≤ R/P`, which holds
  after the paper's discarding of the cold input (`ε_c ≤ P^{−A}`).

The proof is the paper's: the cut identification `𝔑_z = νPΦ̂_z` (Task I), the point-source energy
of the native kernel, `E = νP²q_β`, `dy = dt/P`, and the Agmon bound `|Φ̂_z| ≤ 128R^{−1/2}` for
the cold inputs.
-/
import ThermoBlowup.GreenIdent6
import ThermoBlowup.CutIdent6

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The native row energy -/

/-- **The row energy**: `∫_{−Z}^∞ W₀|G_z(η, t)|²dt ≤ 36C_trℓ(η)` for `η ∈ [−Z, H]`. -/
theorem native_row_energy {N : Native} {Z : ℝ} (hc : N.Cut Z) {η : ℝ} (hη : -Z ≤ η)
    (hηH : η ≤ N.H) :
    IntegrableOn (fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 ≤ 36 * N.Ctr * ell0 N.h η := by
  set g : (N.prob Z).S.H := (((N.prob Z).green η : (N.prob Z).S.V) : (N.prob Z).S.H) with hgd
  have hgV : g ∈ (N.prob Z).S.V := ((N.prob Z).green η).2
  have hE := ((N.prob Z).green_energy hc.Lh hc.hH N.hch (fun _ hr => W₀_ge_ch hr) hη hηH).2.1
  rw [mE_prob] at hE
  -- the integrand equals `W₀|fn g|²` almost everywhere
  have hae : (fun t => (N.robin Z).W₀ t * ‖(fn g : ℝ → ℂ) t‖ ^ 2) =ᵐ[(N.robin Z).μ₁]
      fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 := by
    filter_upwards [fn_ae_rep hgV, ae_gt_L (S := N.robin Z)] with t h1 h2
    have h2' : -Z < t := h2
    have hk : ‖N.green Z η t‖ = ‖rep g t‖ := by
      rw [N.native_green_symm Z hη h2'.le]
      show ‖(N.prob Z).kernel t η‖ = _
      rw [Problem.kernel, Complex.norm_conj]
    have h1' : ‖(fn g : ℝ → ℂ) t‖ = ‖rep g t‖ := congrArg norm h1
    rw [hk]
    exact congrArg (fun r => N.W₀ t * r ^ 2) h1'
  have hint : Integrable (fun t => (N.robin Z).W₀ t * ‖(fn g : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₁ := by
    have hsq : Integrable (fun t => ‖(fn g : ℝ → ℂ) t‖ ^ 2) (N.robin Z).μ₂ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have := (integrable_μ₂_iff _).mp hsq
    simpa only [smul_eq_mul] using this
  refine ⟨hint.congr hae, ?_⟩
  have hnorm := norm_sq_μ₂ (fn g)
  have e : ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 = ‖fn g‖ ^ 2 := by
    rw [hnorm]
    exact (integral_congr_ae hae).symm
  rw [e]
  have hdw := sq_nonneg ‖dw g‖
  have : (6 + 4 / N.ch) * ell0 N.h η / (1 / 6) ^ 2 = 36 * N.Ctr * ell0 N.h η := by
    unfold Native.Ctr; ring
  linarith

/-! ### The common-restoration factor along a row -/

/-- `|𝔑_z(η, t)| ≤ e|G_z(η, t)|` for `η ∈ [−Z, Z]`, `t ≥ −Z`. -/
lemma frak_le_green {N : Native} {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) {η t : ℝ}
    (hη : -Z ≤ η) (hηZ : η ≤ Z) (ht : -Z ≤ t) :
    ‖N.frak Z η t‖ ≤ Real.exp 1 * ‖N.green Z η t‖ := by
  rw [norm_frak]
  have hZ := hc.Z_pos
  have hP := N.hP
  have hb0 : 0 ≤ N.b₀ := by
    have := N.ν_pos; have := N.hν2; have := N.ha
    unfold Native.b₀; apply div_nonneg _ (by positivity); nlinarith
  have hx0 := hc.xx_nonneg (le_refl (-Z))
  have hxt : N.xx (-Z) ≤ N.xx t := N.xx_mono ht
  have hηH : η ≤ N.H := hηZ.trans hc.ZH
  have hg := gauge_le hc hη hηH (le_refl (-Z)) ((neg_le_self (by linarith)).trans hc.ZH)
  have h1 : N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2) ≤ N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hb0; nlinarith
  have h2 : N.a / N.P * max (η - -Z) 0 ≤ 1 := by
    rw [max_eq_left (by linarith)]
    rw [div_mul_eq_mul_div, div_le_one hP]
    have := N.ha; nlinarith
  have h3 : Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-! ### The local scalar rows -/

/-- **The local scalar rows in the sector** (`burninterv4:local-E`, `burninterv4:local-r`, scalar
parts): for `|g| ≤ s|h|` with `s² ≤ ΛνP²q_β` on the cut and `∫_0^{x_c}s² ≤ ε_c`, and every
`η ∈ [−Z, Z]`,
`|√m(x(η))(Φ_zg)(x(η))| ≤ (√(72e²ΛC_trZ/(νP)) + 128R^{−1/2}√ε_c)‖h‖`. -/
theorem local_row (N : Native) (D : ScalarData a) (hNa : N.a = a) (hNν : N.ν = D.ν) {Z : ℝ}
    (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
    (hRa : 10 * a ≤ ‖N.z‖) {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)
    {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ εc : ℝ} (hΛ : 0 ≤ Λ)
    (hscut : ∀ t, -Z ≤ t → s (N.xx t) ^ 2 ≤ Λ * (D.ν * N.P ^ 2 * N.q t))
    (hscold : IntegrableOn (fun y => s y ^ 2) (Ioc 0 (N.xx (-Z))))
    (hεc : ∫ y in Ioc 0 (N.xx (-Z)), s y ^ 2 ≤ εc)
    {g h : 𝓗} (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖conjRep D.ha (D.inv N.z g) (N.xx η)‖ ≤
      (√(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) + 128 / √‖N.z‖ * √εc) * ‖h‖ := by
  have ha := D.ha
  have hν0 : 0 < D.ν := by linarith [D.hν1]
  have hP := N.hP
  have hZ := hc.Z_pos
  have hgood : D.Good N.z := good_of_native D hRa
  have hR := hgood.pos
  set xc := N.xx (-Z) with hxcd
  have hxc0 : 0 ≤ xc := hc.xx_nonneg le_rfl
  have hx0 : 0 ≤ N.xx η := hxc0.trans (N.xx_mono hη.1)
  -- the continuity of the kernel row
  have hca : N.σ * ‖N.z‖ / a * a = N.σ * ‖N.z‖ := by field_simp
  have hc0 : 0 ≤ N.σ * ‖N.z‖ / a := by have := N.hσ0; positivity
  have hzre : -(N.σ * ‖N.z‖ / a * a) ≤ N.z.re := by rw [hca]; exact N.hre
  have hzR : (4 * (N.σ * ‖N.z‖ / a) + 3) * a ≤ ‖N.z‖ := by
    have e : (4 * (N.σ * ‖N.z‖ / a) + 3) * a = 4 * (N.σ * ‖N.z‖ / a * a) + 3 * a := by ring
    rw [e, hca]
    have := N.hσ; have := N.hσ0; have := norm_nonneg N.z
    nlinarith
  have hKc := kernel_continuousOn_snd D hgood hc0 hzre hzR hx0
  set k : ℝ → ℂ := fun y => D.kernel N.z (N.xx η) y with hkd
  set hh : ℝ → ℂ := fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (h : ℝ → ℂ) y with hhd
  -- the representation and the first bound `|∫kĝ| ≤ ∫|k|s|ĥ|`
  rw [ScalarData.kernel_integral_repr hgood hx0 g]
  have hmeas_k : AEStronglyMeasurable k (volume.restrict (Ioi 0)) :=
    ScalarData.aesm_kernel_row hgood hx0
  have hhm : AEStronglyMeasurable (h : ℝ → ℂ) (volume.restrict (Ioi 0)) :=
    (Lp.aestronglyMeasurable h).mono_ac (ouMeasure_ac a)
  have hmeas_hh : AEStronglyMeasurable hh (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun y : ℝ => ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)
      ).aestronglyMeasurable.mul hhm
  -- `∫_{Ioi 0} |ĥ|² = ‖h‖²`
  have hhsq : ∀ y, ‖hh y‖ ^ 2 = ouW a y * ‖(h : ℝ → ℂ) y‖ ^ 2 := by
    intro y
    simp only [hhd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    rw [← Real.exp_nat_mul]; unfold ouW; congr 1; congr 1; ring
  have hhint : IntegrableOn (fun y => ‖hh y‖ ^ 2) (Ioi 0) := by
    have := integrableOn_sq_of_memLp ha (Lp.memLp h)
    exact this.congr_fun (fun y _ => (hhsq y).symm) measurableSet_Ioi
  have hhnorm : ∫ y in Ioi 0, ‖hh y‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_ouMeasure_real]
    exact setIntegral_congr_fun measurableSet_Ioi (fun y _ => hhsq y)
  have hsub : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 → ∫ y in A, ‖hh y‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    intro A hA hA0
    rw [← hhnorm]
    exact setIntegral_mono_set hhint (ae_of_all _ fun y => by positivity)
      (Eventually.of_forall hA0)
  -- the pointwise domination `|kĝ| ≤ |k|s|ĥ|` almost everywhere
  have hdom : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      ‖k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖ ≤ ‖k y‖ * s y * ‖hh y‖ := by
    filter_upwards [hgs] with y hy
    simp only [hhd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := norm_nonneg (k y); have := Real.exp_pos (-(a * y ^ 2) / 4)
    calc ‖k y‖ * (Real.exp (-(a * y ^ 2) / 4) * ‖(g : ℝ → ℂ) y‖)
        ≤ ‖k y‖ * (Real.exp (-(a * y ^ 2) / 4) * (s y * ‖(h : ℝ → ℂ) y‖)) := by gcongr
      _ = ‖k y‖ * s y * (Real.exp (-(a * y ^ 2) / 4) * ‖(h : ℝ → ℂ) y‖) := by ring
  -- the two pieces of `Ioi 0`
  have hsplit : Ioi (0 : ℝ) = Ioc 0 xc ∪ Ioi xc := (Ioc_union_Ioi_eq_Ioi hxc0).symm
  -- the cut piece: `∫_{x_c}^∞|k|²s² ≤ 72e²ΛC_trZ/(νP)`
  set Fc : ℝ → ℝ := fun y => ‖k y‖ ^ 2 * s y ^ 2 with hFcd
  have hident : ∀ t, -Z ≤ t → ‖k (N.xx t)‖ = ‖N.frak Z η t‖ / (D.ν * N.P) := by
    intro t ht
    have hid := cut_identification N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hη.1 ht
    have hνP : 0 < D.ν * N.P := mul_pos hν0 hP
    show ‖D.kernel N.z (N.xx η) (N.xx t)‖ = _
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, hNν, abs_of_pos hνP]
    field_simp
  have hFcx : ∀ t, -Z ≤ t → Fc (N.xx t) ≤ Real.exp 2 * Λ / D.ν * (N.W₀ t * ‖N.green Z η t‖ ^ 2) := by
    intro t ht
    simp only [hFcd]
    rw [hident t ht]
    have h1 := frak_le_green hc haZ hη.1 hη.2 ht
    have h2 := hscut t ht
    have hqW : N.q t ≤ N.W₀ t := by
      unfold Native.W₀; have := sq_nonneg N.κ; have := N.xsq_nonneg t; linarith
    have hνP : 0 < D.ν * N.P := mul_pos hν0 hP
    have hG0 := norm_nonneg (N.green Z η t)
    have hF0 := norm_nonneg (N.frak Z η t)
    have hs2 : s (N.xx t) ^ 2 ≤ Λ * (D.ν * N.P ^ 2 * N.W₀ t) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hqW (by positivity)) hΛ)
    have hF2 : ‖N.frak Z η t‖ ^ 2 ≤ Real.exp 2 * ‖N.green Z η t‖ ^ 2 := by
      have := pow_le_pow_left₀ hF0 h1 2
      rw [mul_pow, ← Real.exp_nat_mul] at this; norm_num at this; exact this
    rw [div_pow]
    have hW0 : 0 ≤ N.W₀ t := ((N.robin Z).W₀_pos t).le
    calc (‖N.frak Z η t‖ ^ 2 / (D.ν * N.P) ^ 2) * s (N.xx t) ^ 2
        ≤ (Real.exp 2 * ‖N.green Z η t‖ ^ 2 / (D.ν * N.P) ^ 2) *
            (Λ * (D.ν * N.P ^ 2 * N.W₀ t)) := by
          gcongr
      _ = Real.exp 2 * Λ / D.ν * (N.W₀ t * ‖N.green Z η t‖ ^ 2) := by
          field_simp
  obtain ⟨hrowI, hrowB⟩ := native_row_energy hc hη.1 (hη.2.trans hc.ZH)
  have hFcmeas : AEStronglyMeasurable (fun t => Fc (N.xx t)) (volume.restrict (Ioi (-Z))) := by
    have hcont : ContinuousOn (fun t => ‖k (N.xx t)‖ ^ 2) (Ioi (-Z)) := by
      have h1 : ContinuousOn (fun t => ‖N.frak Z η t‖ / (D.ν * N.P)) (Ici (-Z)) := by
        refine ContinuousOn.div_const ?_ _
        refine ContinuousOn.norm ?_
        unfold Native.frak
        exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub
            ((Native.continuous_xx N).pow 2))))).continuousOn).mul
          (by
            have hg := N.native_green_continuous Z
            have hcc : Continuous fun t : ℝ => ((η, t) : ℝ × ℝ) := by fun_prop
            have hmap : MapsTo (fun t : ℝ => ((η, t) : ℝ × ℝ)) (Ici (-Z)) (Ici (-Z) ×ˢ Ici (-Z)) :=
              fun t ht => Set.mk_mem_prod hη.1 ht
            simpa only [Function.comp_def] using hg.comp hcc.continuousOn hmap)
      refine (h1.pow 2).congr ?_ |>.mono Ioi_subset_Ici_self
      intro t ht
      show ‖k (N.xx t)‖ ^ 2 = (‖N.frak Z η t‖ / (D.ν * N.P)) ^ 2
      rw [hident t ht]
    exact (hcont.aestronglyMeasurable measurableSet_Ioi).mul
      ((hsm.comp (Native.continuous_xx N).measurable).pow_const 2).aestronglyMeasurable
  have hFcI : IntegrableOn (fun t => Fc (N.xx t)) (Ioi (-Z)) := by
    refine Integrable.mono' (hrowI.const_mul (Real.exp 2 * Λ / D.ν)) hFcmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hFcd]; positivity)]
    exact hFcx t (le_of_lt ht)
  have hFcI' : IntegrableOn Fc (Ioi xc) :=
    (integrableOn_xOf_Ioi_iff Fc hP N.c₀ (-Z)).mp hFcI
  have hcut : ∫ y in Ioi xc, Fc y ≤ 72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P) := by
    have e := integral_xOf_Ioi Fc hP N.c₀ (-Z)
    rw [smul_eq_mul] at e
    have h1 : ∫ t in Ioi (-Z), Fc (N.xx t) ≤ Real.exp 2 * Λ / D.ν * (36 * N.Ctr * ell0 N.h η) := by
      calc ∫ t in Ioi (-Z), Fc (N.xx t)
          ≤ ∫ t in Ioi (-Z), Real.exp 2 * Λ / D.ν * (N.W₀ t * ‖N.green Z η t‖ ^ 2) :=
            setIntegral_mono_on hFcI (hrowI.const_mul _) measurableSet_Ioi
              (fun t ht => hFcx t (le_of_lt ht))
        _ = Real.exp 2 * Λ / D.ν * ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 :=
            integral_const_mul _ _
        _ ≤ Real.exp 2 * Λ / D.ν * (36 * N.Ctr * ell0 N.h η) :=
            mul_le_mul_of_nonneg_left hrowB (by positivity)
    have hl := hc.ell_le hη.1
    have hC := N.Ctr_pos
    have hxx : N.xx = xOf N.P N.c₀ := rfl
    have e' : ∫ t in Ioi (-Z), Fc (N.xx t) = N.P * ∫ y in Ioi xc, Fc y := by
      rw [hxx]; exact e
    rw [e'] at h1
    rw [le_div_iff₀ (mul_pos hν0 hP)]
    have h2 : Real.exp 2 * Λ / D.ν * (36 * N.Ctr * ell0 N.h η) * D.ν ≤
        72 * Real.exp 2 * Λ * N.Ctr * Z := by
      field_simp
      have := Real.exp_pos 2
      nlinarith [mul_nonneg (mul_nonneg this.le hΛ) hC.le]
    nlinarith
  -- the cold piece: `∫_0^{x_c}|k|²s² ≤ (128²/R)ε_c`
  have hk128 : ∀ y, 0 ≤ y → ‖k y‖ ≤ 128 / √‖N.z‖ := by
    intro y hy
    have h := ScalarData.kernel_bound' hgood hx0 hy
    have : Real.exp (-(√‖N.z‖ / 65 * |N.xx η - y|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := Real.sqrt_nonneg ‖N.z‖; have := abs_nonneg (N.xx η - y); nlinarith)
    have h0 : 0 ≤ 128 / √‖N.z‖ := by positivity
    calc ‖k y‖ ≤ 128 / √‖N.z‖ * Real.exp (-(√‖N.z‖ / 65 * |N.xx η - y|)) := h
      _ ≤ 128 / √‖N.z‖ * 1 := mul_le_mul_of_nonneg_left this h0
      _ = 128 / √‖N.z‖ := mul_one _
  have hFcold_meas : AEStronglyMeasurable Fc (volume.restrict (Ioc 0 xc)) := by
    have : AEStronglyMeasurable k (volume.restrict (Ioc 0 xc)) :=
      hmeas_k.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    exact (this.norm.pow 2).mul (hsm.pow_const 2).aestronglyMeasurable
  have hFcoldI : IntegrableOn Fc (Ioc 0 xc) := by
    refine Integrable.mono' (hscold.const_mul ((128 / √‖N.z‖) ^ 2)) hFcold_meas
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hFcd]; positivity)]
    simp only [hFcd]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (hk128 y (le_of_lt hy.1)) 2) (sq_nonneg _)
  have hcold : ∫ y in Ioc 0 xc, Fc y ≤ (128 / √‖N.z‖) ^ 2 * εc := by
    calc ∫ y in Ioc 0 xc, Fc y ≤ ∫ y in Ioc 0 xc, (128 / √‖N.z‖) ^ 2 * s y ^ 2 :=
          setIntegral_mono_on hFcoldI (hscold.const_mul _) measurableSet_Ioc (fun y hy => by
            simp only [hFcd]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
              (hk128 y (le_of_lt hy.1)) 2) (sq_nonneg _))
      _ = (128 / √‖N.z‖) ^ 2 * ∫ y in Ioc 0 xc, s y ^ 2 := integral_const_mul _ _
      _ ≤ (128 / √‖N.z‖) ^ 2 * εc := mul_le_mul_of_nonneg_left hεc (sq_nonneg _)
  -- Cauchy–Schwarz on each piece
  have hCS : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 → IntegrableOn Fc A →
      ∫ y in A, ‖k y‖ * s y * ‖hh y‖ ≤ √(∫ y in A, Fc y) * ‖h‖ := by
    intro A hA hA0 hFA
    have hkA : AEStronglyMeasurable k (volume.restrict A) :=
      hmeas_k.mono_measure (Measure.restrict_mono hA0 le_rfl)
    have hhA : AEStronglyMeasurable hh (volume.restrict A) :=
      hmeas_hh.mono_measure (Measure.restrict_mono hA0 le_rfl)
    have hu : AEStronglyMeasurable (fun y => ‖k y‖ * s y) (volume.restrict A) :=
      hkA.norm.mul hsm.aestronglyMeasurable
    have hu2 : Integrable (fun y => (‖k y‖ * s y) ^ 2) (volume.restrict A) :=
      hFA.congr_fun (fun y _ => by simp only [hFcd]; ring) hA
    have hv2 : Integrable (fun y => ‖hh y‖ ^ 2) (volume.restrict A) :=
      hhint.mono_set hA0
    have hcs := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict A)
      (fun y => mul_nonneg (norm_nonneg _) (hs0 y)) (fun y => norm_nonneg (hh y)) hu hhA.norm
      hu2 hv2
    have e1 : ∫ y in A, (‖k y‖ * s y) ^ 2 = ∫ y in A, Fc y :=
      setIntegral_congr_fun hA (fun y _ => by simp only [hFcd]; ring)
    rw [e1] at hcs
    have h2 : √(∫ y in A, ‖hh y‖ ^ 2) ≤ ‖h‖ := by
      have e2 : √(‖h‖ ^ 2) = ‖h‖ := Real.sqrt_sq (norm_nonneg _)
      calc √(∫ y in A, ‖hh y‖ ^ 2) ≤ √(‖h‖ ^ 2) := Real.sqrt_le_sqrt (hsub A hA hA0)
        _ = ‖h‖ := e2
    calc ∫ y in A, ‖k y‖ * s y * ‖hh y‖ ≤ √(∫ y in A, Fc y) * √(∫ y in A, ‖hh y‖ ^ 2) := hcs
      _ ≤ √(∫ y in A, Fc y) * ‖h‖ := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  -- integrability of the majorant on `Ioi 0`
  have hmajI : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioi 0 → IntegrableOn Fc A →
      IntegrableOn (fun y => ‖k y‖ * s y * ‖hh y‖) A := by
    intro A hA hA0 hFA
    have hkA : AEStronglyMeasurable k (volume.restrict A) :=
      hmeas_k.mono_measure (Measure.restrict_mono hA0 le_rfl)
    have hhA : AEStronglyMeasurable hh (volume.restrict A) :=
      hmeas_hh.mono_measure (Measure.restrict_mono hA0 le_rfl)
    have hu : MemLp (fun y => ‖k y‖ * s y) 2 (volume.restrict A) :=
      (memLp_two_iff_integrable_sq (hkA.norm.mul hsm.aestronglyMeasurable)).mpr
        (hFA.congr_fun (fun y _ => by simp only [hFcd, Pi.mul_apply]; ring) hA)
    have hv : MemLp (fun y => ‖hh y‖) 2 (volume.restrict A) :=
      (memLp_two_iff_integrable_sq hhA.norm).mpr (hhint.mono_set hA0)
    exact hu.integrable_mul hv
  have hI1 := hmajI _ measurableSet_Ioc Ioc_subset_Ioi_self hFcoldI
  have hI2 := hmajI _ measurableSet_Ioi (Ioi_subset_Ioi hxc0) hFcI'
  have hI : IntegrableOn (fun y => ‖k y‖ * s y * ‖hh y‖) (Ioi 0) := by
    rw [hsplit]; exact hI1.union hI2
  -- assemble
  have hnorm : ‖∫ y in Ioi 0, k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖ ≤
      ∫ y in Ioi 0, ‖k y‖ * s y * ‖hh y‖ :=
    norm_integral_le_of_norm_le hI hdom
  have hsplitI : ∫ y in Ioi 0, ‖k y‖ * s y * ‖hh y‖ =
      (∫ y in Ioc 0 xc, ‖k y‖ * s y * ‖hh y‖) + ∫ y in Ioi xc, ‖k y‖ * s y * ‖hh y‖ := by
    rw [hsplit]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hI1 hI2
  have h1 := hCS _ measurableSet_Ioc Ioc_subset_Ioi_self hFcoldI
  have h2 := hCS _ measurableSet_Ioi (Ioi_subset_Ioi hxc0) hFcI'
  have hs1 : √(∫ y in Ioc 0 xc, Fc y) ≤ 128 / √‖N.z‖ * √εc := by
    have hε0 : 0 ≤ εc := le_trans (setIntegral_nonneg measurableSet_Ioc
      (fun y _ => sq_nonneg (s y))) hεc
    calc √(∫ y in Ioc 0 xc, Fc y) ≤ √((128 / √‖N.z‖) ^ 2 * εc) := Real.sqrt_le_sqrt hcold
      _ = 128 / √‖N.z‖ * √εc := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs2 : √(∫ y in Ioi xc, Fc y) ≤ √(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) :=
    Real.sqrt_le_sqrt hcut
  have hh0 := norm_nonneg h
  calc ‖∫ y in Ioi 0, k y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (g : ℝ → ℂ) y)‖
      ≤ (∫ y in Ioc 0 xc, ‖k y‖ * s y * ‖hh y‖) + ∫ y in Ioi xc, ‖k y‖ * s y * ‖hh y‖ := by
        rw [← hsplitI]; exact hnorm
    _ ≤ √(∫ y in Ioc 0 xc, Fc y) * ‖h‖ + √(∫ y in Ioi xc, Fc y) * ‖h‖ := add_le_add h1 h2
    _ ≤ 128 / √‖N.z‖ * √εc * ‖h‖ +
        √(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) * ‖h‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hs1 hh0) (mul_le_mul_of_nonneg_right hs2 hh0)
    _ = (√(72 * Real.exp 2 * Λ * N.Ctr * Z / (D.ν * N.P)) + 128 / √‖N.z‖ * √εc) * ‖h‖ := by
        ring

end ThermoBlowup.GreenIdent
