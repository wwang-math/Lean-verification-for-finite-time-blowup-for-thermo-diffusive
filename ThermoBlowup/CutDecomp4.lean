/-
# Task K (self-assigned), part 2: the global transposition rule and the column cold identity

For `z` in the sector `Re z ≥ −σ|z|` (`0 ≤ σ ≤ 1/16`), `|z| ≥ 10a`:

* `star_identity`: for measurable `S, T ⊆ (0, B]`,
  `∫_S s(x)∫_TΦ̂_z(x, y)dy dx = ∫_T s(y)∫_SΦ̂_z(y, x)dx dy` (`s = e^{−2b₀x²}`), from
  `bilinear_symm` with the sources `e^{a·²/4}1_S`, `e^{a·²/4}1_T`;
* `kernel_transpose_sw` / `kernel_transpose` (**the transposition rule on `[0, ∞)²`**):
  `e^{−2b₀x²}Φ̂_z(x, y) = e^{−2b₀y²}Φ̂_z(y, x)`, i.e. `Φ̂_z(x, y) = e^{2b₀(x² − y²)}Φ̂_z(y, x)`,
  by averaging the star identity over shrinking squares at `(x, y)` (`iter_corner`) and the joint
  continuity of `Φ̂_z` (`kernel_continuousOn_joint`);
* `cold_column_identity` (**the column cold transpose identity**): for a cold solution `g_c`
  without zeros on `[0, b]` and `0 ≤ y ≤ b ≤ x`,
  `Φ̂_z(x, y)e^{ab²/4}g_c(b) = Φ̂_z(x, b)e^{ay²/4}g_c(y)`;
* `cold_column_physical`: the same for the kernel `K(x, y) = e^{ax²/4}Φ̂_z(x, y)e^{−ay²/4}` of
  `Φ_z` against Lebesgue measure: `K(x, y)g_c(b) = K(x, b)g_c(y)`, i.e. (with `H_E = e^{ay²/(2ν)}g_c`)
  `K(x, y) = K(x, b)(H_E(y)/H_E(b))e^{(a/2ν)(b² − y²)}`, the identity that `WeakGauge.cold_transpose`
  takes as its hypothesis `hform`.
-/
import ThermoBlowup.CutDecomp3

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutDecomp

open SectorGreen AgmonScalar CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Joint continuity in the sector -/

lemma sector_consts (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) :
    0 ≤ σ * ‖z‖ / a ∧ -(σ * ‖z‖ / a * a) ≤ z.re ∧ (4 * (σ * ‖z‖ / a) + 3) * a ≤ ‖z‖ := by
  have ha := D.ha
  have hca : σ * ‖z‖ / a * a = σ * ‖z‖ := by field_simp
  refine ⟨by positivity, by rw [hca]; exact hre, ?_⟩
  have e : (4 * (σ * ‖z‖ / a) + 3) * a = 4 * (σ * ‖z‖ / a * a) + 3 * a := by ring
  rw [e, hca]
  have := hgood.2; have := norm_nonneg z
  nlinarith

/-- `Φ̂_z` is jointly continuous on `[0, ∞)²`. -/
lemma kernel_continuousOn_joint (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) :
    ContinuousOn (fun p : ℝ × ℝ => D.kernel z p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  obtain ⟨hc0, hzre, hzR⟩ := sector_consts D hgood hσ0 hσ hre
  obtain ⟨j, hj, hjc⟩ := green_fuel_kernel_continuous D.hVμ D.hμa hc0 hzre hzR (D.inv z)
    (ScalarData.inv_mem hgood) (ScalarData.inv_eq hgood)
  have hcol : ∀ s, 0 ≤ s → D.col z s = j s := fun s hs =>
    ext_inner_right ℂ fun g => by rw [← (ScalarData.col_spec hgood hs).2.1 g, hj s hs g]
  refine hjc.congr fun p hp => ?_
  show conjRep D.ha (D.col z p.2) p.1 = conjRep D.ha (j p.2) p.1
  rw [hcol p.2 hp.2]

/-! ### The star identity -/

/-- `∫_0^∞ s m (ŵ e^{a·²/4}1_R) = ∫_R s √mŵ`. -/
lemma integral_src_weight (D : ScalarData a) (w : 𝓗) {R : Set ℝ} (hR : MeasurableSet R)
    (hR0 : R ⊆ Ioi 0) :
    ∫ x in Ioi 0, sW a D.ν x * (ouW a x : ℂ) * (ouRep D.ha w x * srcFun a R x) =
      ∫ x in R, sW a D.ν x * conjRep D.ha w x := by
  have hpt : ∀ x, sW a D.ν x * (ouW a x : ℂ) * (ouRep D.ha w x * srcFun a R x) =
      R.indicator (fun x => sW a D.ν x * conjRep D.ha w x) x := by
    intro x
    by_cases hx : x ∈ R
    · rw [srcFun, Set.indicator_of_mem hx, Set.indicator_of_mem hx, conjRep]
      have e : (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) =
          ((Real.exp (-(a * x ^ 2) / 4) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ouW, ← Real.exp_add]; congr 2; ring
      linear_combination (sW a D.ν x * ouRep D.ha w x) * e
    · rw [srcFun, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]
  rw [integral_congr_ae (ae_of_all _ hpt), setIntegral_indicator hR, inter_eq_right.mpr hR0]

/-- **The star identity**: `∫_S s(x)∫_TΦ̂_z(x, y) = ∫_T s(y)∫_SΦ̂_z(y, x)`. -/
theorem star_identity (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {B : ℝ} (hSB : S ⊆ Ioc 0 B)
    (hTB : T ⊆ Ioc 0 B) :
    ∫ x in S, sW a D.ν x * ∫ y in T, D.kernel z x y =
      ∫ y in T, sW a D.ν y * ∫ x in S, D.kernel z y x := by
  have hfS := memLp_srcFun D.ha hS hSB
  have hfT := memLp_srcFun D.ha hT hTB
  obtain ⟨f, hf⟩ : ∃ f : 𝓗, f = hfS.toLp _ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : 𝓗, g = hfT.toLp _ := ⟨_, rfl⟩
  have hGf : (f : ℝ → ℂ) =ᵐ[ouMeasure a] srcFun a S := by rw [hf]; exact hfS.coeFn_toLp
  have hGg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] srcFun a T := by rw [hg]; exact hfT.coeFn_toLp
  have hb := bilinear_symm D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK
    ⟨D.inv z f, ScalarData.inv_mem hgood f⟩ ⟨D.inv z g, ScalarData.inv_mem hgood g⟩
    (ScalarData.inv_eq hgood f) (ScalarData.inv_eq hgood g) hGf hGg
  rw [integral_src_weight D _ hS (fun x hx => (hSB hx).1),
    integral_src_weight D _ hT (fun x hx => (hTB hx).1)] at hb
  have cS : ∀ y, 0 ≤ y → conjRep D.ha (D.inv z f) y = ∫ x in S, D.kernel z y x := fun y hy => by
    rw [hf]; exact conjRep_inv_src D hgood hS hSB hy
  have cT : ∀ x, 0 ≤ x → conjRep D.ha (D.inv z g) x = ∫ y in T, D.kernel z x y := fun x hx => by
    rw [hg]; exact conjRep_inv_src D hgood hT hTB hx
  have e1 : ∫ x in S, sW a D.ν x * conjRep D.ha (D.inv z g) x =
      ∫ x in S, sW a D.ν x * ∫ y in T, D.kernel z x y :=
    setIntegral_congr_fun hS fun x hx => by rw [cT x (hSB hx).1.le]
  have e2 : ∫ y in T, sW a D.ν y * conjRep D.ha (D.inv z f) y =
      ∫ y in T, sW a D.ν y * ∫ x in S, D.kernel z y x :=
    setIntegral_congr_fun hT fun y hy => by rw [cS y (hTB hy).1.le]
  rw [← e1, ← e2]
  exact hb

/-- The row averages `x ↦ ∫_T s(x)Φ̂_z(x, y)dy` are integrable on bounded sets. -/
lemma integrableOn_row_avg (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {T : Set ℝ}
    (hT : MeasurableSet T) {B : ℝ} (hTB : T ⊆ Ioc 0 B) {S : Set ℝ} (hS : MeasurableSet S)
    {C : ℝ} (hSC : S ⊆ Icc 0 C) :
    IntegrableOn (fun x => ∫ y in T, sW a D.ν x * D.kernel z x y) S := by
  have hc : ContinuousOn (fun x => sW a D.ν x *
      conjRep D.ha (D.inv z ((memLp_srcFun D.ha hT hTB).toLp _)) x) (Icc 0 C) :=
    (continuous_sW a D.ν).continuousOn.mul ((conjRep_continuousOn D.ha
      (mem_formDomain_of_ouDomain D.ha ⟨_, ScalarData.inv_mem hgood _⟩)).mono Icc_subset_Ici_self)
  refine IntegrableOn.congr_fun ((hc.integrableOn_Icc (μ := volume)).mono_set hSC)
    (fun x hx => ?_) hS
  rw [integral_const_mul, conjRep_inv_src D hgood hT hTB (hSC hx).1]

/-! ### Averages over shrinking squares -/

lemma volume_real_Ioc_add (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : volume.real (Ioc t (t + δ)) = δ := by
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring

/-- **Iterated averages over a square**: if `|F − c| ≤ η` on the square of side `δ`, then
`|∫∫F − cδ²| ≤ ηδ²`. -/
lemma iter_corner {F : ℝ → ℝ → ℂ} {c : ℂ} {η δ x₀ y₀ : ℝ} (hδ : 0 < δ)
    (hF : ∀ x ∈ Ioc x₀ (x₀ + δ), ∀ y ∈ Ioc y₀ (y₀ + δ), ‖F x y - c‖ ≤ η)
    (hint : ∀ x ∈ Ioc x₀ (x₀ + δ), IntegrableOn (F x) (Ioc y₀ (y₀ + δ)))
    (hint2 : IntegrableOn (fun x => ∫ y in Ioc y₀ (y₀ + δ), F x y) (Ioc x₀ (x₀ + δ))) :
    ‖(∫ x in Ioc x₀ (x₀ + δ), ∫ y in Ioc y₀ (y₀ + δ), F x y) - c * (δ : ℂ) ^ 2‖ ≤ η * δ ^ 2 := by
  have hfin : ∀ t : ℝ, volume (Ioc t (t + δ)) < ⊤ := fun t => by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hin : ∀ x ∈ Ioc x₀ (x₀ + δ),
      ‖(∫ y in Ioc y₀ (y₀ + δ), F x y) - c * (δ : ℂ)‖ ≤ η * δ := by
    intro x hx
    have h1 : (∫ y in Ioc y₀ (y₀ + δ), F x y) - c * (δ : ℂ) =
        ∫ y in Ioc y₀ (y₀ + δ), (F x y - c) := by
      rw [integral_sub (hint x hx) (integrableOn_const (hfin _).ne), setIntegral_const,
        volume_real_Ioc_add _ hδ, Complex.real_smul]
      ring
    rw [h1]
    have := norm_setIntegral_le_of_norm_le_const (hfin y₀) (fun y hy => hF x hx y hy)
    rwa [volume_real_Ioc_add _ hδ] at this
  have h2 : (∫ x in Ioc x₀ (x₀ + δ), ∫ y in Ioc y₀ (y₀ + δ), F x y) - c * (δ : ℂ) ^ 2 =
      ∫ x in Ioc x₀ (x₀ + δ), ((∫ y in Ioc y₀ (y₀ + δ), F x y) - c * (δ : ℂ)) := by
    rw [integral_sub hint2 (integrableOn_const (hfin _).ne), setIntegral_const,
      volume_real_Ioc_add _ hδ, Complex.real_smul]
    ring
  rw [h2]
  have := norm_setIntegral_le_of_norm_le_const (hfin x₀) hin
  rw [volume_real_Ioc_add _ hδ] at this
  calc _ ≤ η * δ * δ := this
    _ = η * δ ^ 2 := by ring

/-! ### The transposition rule -/

/-- **The transposition rule on `[0, ∞)²`**: `e^{−2b₀x²}Φ̂_z(x, y) = e^{−2b₀y²}Φ̂_z(y, x)`. -/
theorem kernel_transpose_sw (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hy₀ : 0 ≤ y₀) :
    sW a D.ν x₀ * D.kernel z x₀ y₀ = sW a D.ν y₀ * D.kernel z y₀ x₀ := by
  obtain ⟨hc0, hzre, hzR⟩ := sector_consts D hgood hσ0 hσ hre
  have hJ := kernel_continuousOn_joint D hgood hσ0 hσ hre
  have hmemQ : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ((x, y) : ℝ × ℝ) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
    fun hx hy => Set.mk_mem_prod hx hy
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => sW a D.ν p.1 * D.kernel z p.1 p.2)
      (Ici 0 ×ˢ Ici 0) :=
    ((continuous_sW a D.ν).comp continuous_fst).continuousOn.mul hJ
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => sW a D.ν p.2 * D.kernel z p.2 p.1)
      (Ici 0 ×ˢ Ici 0) := by
    have hswap : ContinuousOn (fun p : ℝ × ℝ => D.kernel z p.2 p.1) (Ici 0 ×ˢ Ici 0) := by
      have hmap : MapsTo Prod.swap (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
        fun p hp => ⟨hp.2, hp.1⟩
      have := hJ.comp continuous_swap.continuousOn hmap
      simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using this
    exact ((continuous_sW a D.ν).comp continuous_snd).continuousOn.mul hswap
  by_contra hne
  have hpos : 0 < ‖sW a D.ν x₀ * D.kernel z x₀ y₀ - sW a D.ν y₀ * D.kernel z y₀ x₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set c₁ := sW a D.ν x₀ * D.kernel z x₀ y₀ with hc₁
  set c₂ := sW a D.ν y₀ * D.kernel z y₀ x₀ with hc₂
  set η := ‖c₁ - c₂‖ / 4 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hc1 (x₀, y₀) (hmemQ hx₀ hy₀)) η hηpos
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hc2 (x₀, y₀) (hmemQ hx₀ hy₀)) η hηpos
  set δ := min δ₁ δ₂ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < δ₁ := by have := min_le_left δ₁ δ₂; linarith
  have hδ2 : δ < δ₂ := by have := min_le_right δ₁ δ₂; linarith
  have hsq : ∀ {x y : ℝ}, x ∈ Ioc x₀ (x₀ + δ) → y ∈ Ioc y₀ (y₀ + δ) →
      ((x, y) : ℝ × ℝ) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) ∧ dist ((x, y) : ℝ × ℝ) (x₀, y₀) ≤ δ := by
    intro x y hx hy
    refine ⟨hmemQ (hx₀.trans hx.1.le) (hy₀.trans hy.1.le), ?_⟩
    have e : dist ((x, y) : ℝ × ℝ) (x₀, y₀) = max (dist x x₀) (dist y y₀) := Prod.dist_eq
    rw [e, Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hx.1]),
      abs_of_pos (by linarith [hy.1])]
    exact max_le (by linarith [hx.2]) (by linarith [hy.2])
  have hb1 : ∀ x ∈ Ioc x₀ (x₀ + δ), ∀ y ∈ Ioc y₀ (y₀ + δ),
      ‖sW a D.ν x * D.kernel z x y - c₁‖ ≤ η := by
    intro x hx y hy
    obtain ⟨hq, hd⟩ := hsq hx hy
    have := h1 hq (lt_of_le_of_lt hd hδ1)
    rw [dist_eq_norm] at this
    exact this.le
  have hb2 : ∀ y ∈ Ioc y₀ (y₀ + δ), ∀ x ∈ Ioc x₀ (x₀ + δ),
      ‖sW a D.ν y * D.kernel z y x - c₂‖ ≤ η := by
    intro y hy x hx
    obtain ⟨hq, hd⟩ := hsq hx hy
    have := h2 hq (lt_of_le_of_lt hd hδ2)
    rw [dist_eq_norm] at this
    exact this.le
  have hSB : Ioc x₀ (x₀ + δ) ⊆ Ioc 0 (x₀ + y₀ + δ) := fun x hx =>
    ⟨lt_of_le_of_lt hx₀ hx.1, by linarith [hx.2]⟩
  have hTB : Ioc y₀ (y₀ + δ) ⊆ Ioc 0 (x₀ + y₀ + δ) := fun y hy =>
    ⟨lt_of_le_of_lt hy₀ hy.1, by linarith [hy.2]⟩
  have hSC : Ioc x₀ (x₀ + δ) ⊆ Icc 0 (x₀ + y₀ + δ) := fun x hx => ⟨(hSB hx).1.le, (hSB hx).2⟩
  have hTC : Ioc y₀ (y₀ + δ) ⊆ Icc 0 (x₀ + y₀ + δ) := fun y hy => ⟨(hTB hy).1.le, (hTB hy).2⟩
  have hi1 : ∀ x ∈ Ioc x₀ (x₀ + δ),
      IntegrableOn (fun y => sW a D.ν x * D.kernel z x y) (Ioc y₀ (y₀ + δ)) := by
    intro x hx
    have hK := kernel_continuousOn_snd D hgood hc0 hzre hzR (hSC hx).1
    have hc : ContinuousOn (fun y => sW a D.ν x * D.kernel z x y) (Icc 0 (x₀ + y₀ + δ)) :=
      continuousOn_const.mul (hK.mono Icc_subset_Ici_self)
    exact (hc.integrableOn_Icc (μ := volume)).mono_set hTC
  have hi2 : ∀ y ∈ Ioc y₀ (y₀ + δ),
      IntegrableOn (fun x => sW a D.ν y * D.kernel z y x) (Ioc x₀ (x₀ + δ)) := by
    intro y hy
    have hK := kernel_continuousOn_snd D hgood hc0 hzre hzR (hTC hy).1
    have hc : ContinuousOn (fun x => sW a D.ν y * D.kernel z y x) (Icc 0 (x₀ + y₀ + δ)) :=
      continuousOn_const.mul (hK.mono Icc_subset_Ici_self)
    exact (hc.integrableOn_Icc (μ := volume)).mono_set hSC
  have e1 := iter_corner hδpos hb1 hi1
    (integrableOn_row_avg D hgood measurableSet_Ioc hTB measurableSet_Ioc hSC)
  have e2 := iter_corner hδpos hb2 hi2
    (integrableOn_row_avg D hgood measurableSet_Ioc hSB measurableSet_Ioc hTC)
  simp only [integral_const_mul] at e1 e2
  rw [star_identity D hgood measurableSet_Ioc measurableSet_Ioc hSB hTB] at e1
  set I := ∫ y in Ioc y₀ (y₀ + δ), sW a D.ν y * ∫ x in Ioc x₀ (x₀ + δ), D.kernel z y x
  have hI : ‖(c₁ - c₂) * (δ : ℂ) ^ 2‖ ≤ η * δ ^ 2 + η * δ ^ 2 := by
    have e : (c₁ - c₂) * (δ : ℂ) ^ 2 = (I - c₂ * (δ : ℂ) ^ 2) - (I - c₁ * (δ : ℂ) ^ 2) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add e2 e1)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos] at hI
  have hδ2pos : 0 < δ ^ 2 := by positivity
  rw [hη] at hI
  nlinarith

/-- **The transposition rule**: `Φ̂_z(x, y) = e^{2b₀(x² − y²)}Φ̂_z(y, x)` on `[0, ∞)²`. -/
theorem kernel_transpose (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    D.kernel z x y = (Real.exp (2 * gb₀ a D.ν * (x ^ 2 - y ^ 2)) : ℂ) * D.kernel z y x := by
  have h := kernel_transpose_sw D hgood hσ0 hσ hre hx hy
  have hE : (Real.exp (2 * gb₀ a D.ν * (x ^ 2 - y ^ 2)) : ℂ) * sW a D.ν x = sW a D.ν y := by
    unfold sW; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  apply mul_left_cancel₀ (sW_ne_zero a D.ν x)
  linear_combination h - D.kernel z y x * hE

/-! ### The column cold transpose identity -/

lemma sW_mul_coldRho (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) (g : ℝ → ℂ) (y : ℝ) :
    sW a ν y * coldRho a ν g y = (Real.exp (a * y ^ 2 / 4) : ℂ) * g y := by
  unfold sW coldRho
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  have := gβ_sub a hν
  linear_combination y ^ 2 * this

/-- **The column cold transpose identity** (`driftsourcev4:fuel`, `centralspacev4:local`): for
`0 ≤ y ≤ b ≤ x`, `Φ̂_z(x, y)e^{ab²/4}g_c(b) = Φ̂_z(x, b)e^{ay²/4}g_c(y)`. -/
theorem cold_column_identity (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) {b : ℝ} (hb : 0 ≤ b) {μ : ℝ}
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - D.V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgnz : ∀ x ∈ Icc 0 b, gc x ≠ 0) {x y : ℝ} (hx : b ≤ x)
    (hy : y ∈ Icc 0 b) :
    D.kernel z x y * ((Real.exp (a * b ^ 2 / 4) : ℂ) * gc b) =
      D.kernel z x b * ((Real.exp (a * y ^ 2 / 4) : ℂ) * gc y) := by
  have hν0 : 0 < D.ν := by linarith [D.hν1]
  have hx0 : 0 ≤ x := hb.trans hx
  have T1 := kernel_transpose_sw D hgood hσ0 hσ hre hx0 hy.1
  have T2 := kernel_transpose_sw D hgood hσ0 hσ hre hx0 hb
  have R := cold_row_identity D hgood hσ0 hσ hre hb hgc hgc1 hode hneu hgnz hy hx
  rw [← sW_mul_coldRho a hν0.ne' gc b, ← sW_mul_coldRho a hν0.ne' gc y]
  apply mul_left_cancel₀ (sW_ne_zero a D.ν x)
  linear_combination (sW a D.ν b * coldRho a D.ν gc b) * T1 +
    (sW a D.ν y * sW a D.ν b) * R - (sW a D.ν y * coldRho a D.ν gc y) * T2

/-- **The cold transpose identity for the kernel against Lebesgue measure**
`K(x, y) = e^{ax²/4}Φ̂_z(x, y)e^{−ay²/4}`: `K(x, y)g_c(b) = K(x, b)g_c(y)` for `0 ≤ y ≤ b ≤ x`
(the common factor `e^{ax²/4}` cancelled). -/
theorem cold_column_physical (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) {b : ℝ} (hb : 0 ≤ b) {μ : ℝ}
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - D.V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgnz : ∀ x ∈ Icc 0 b, gc x ≠ 0) {x y : ℝ} (hx : b ≤ x)
    (hy : y ∈ Icc 0 b) :
    D.kernel z x y * (Real.exp (-(a * y ^ 2) / 4) : ℂ) * gc b =
      D.kernel z x b * (Real.exp (-(a * b ^ 2) / 4) : ℂ) * gc y := by
  have h := cold_column_identity D hgood hσ0 hσ hre hb hgc hgc1 hode hneu hgnz hx hy
  have ey : ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ) * ((Real.exp (a * y ^ 2 / 4) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -(a * y ^ 2) / 4 + a * y ^ 2 / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  have eb : ((Real.exp (-(a * b ^ 2) / 4) : ℝ) : ℂ) * ((Real.exp (a * b ^ 2 / 4) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -(a * b ^ 2) / 4 + a * b ^ 2 / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
  linear_combination ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (Real.exp (-(a * b ^ 2) / 4) : ℂ)) * h -
    (D.kernel z x y * (Real.exp (-(a * y ^ 2) / 4) : ℂ) * gc b) * eb +
    (D.kernel z x b * (Real.exp (-(a * b ^ 2) / 4) : ℂ) * gc y) * ey

end ThermoBlowup.CutDecomp
