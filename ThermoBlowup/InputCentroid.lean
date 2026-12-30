/-
# The regional premises, VII: the centroid pieces on the hot box

The localized centroid of Proposition `inputv3:all-premises` is
`G₅ = G_cold + ∫_{-Z}^Z(η - c₀)qf + H₊` (`inputv3:centroid-split`), and on the hot box the middle
term is `λ(s - c₀) + c₀ + E(λ, s) + ∫(η - c₀)g` (`zMid_eq`). This file supplies the Lipschitz
bounds of the hot and middle pieces along lines of the hot parameter box:

* the hot centroid `H₊ = ν⁻¹∫_R^2(x - 1)e^wf` (`hotCent`), with `|H₊| ≤ 240PA` and, along lines,
  `|∂H₊| ≤ 10⁷ZPA(|a'| + |μ'| + |λ'| + |s'|)` from `hot_centroid_C1`, where
  `A = ϑ(λ(Z - s)) ≤ 2e^{-(9/10)(Z - 1)/√2}` (`hotA_le`);
* the exact ideal tail error `E(λ, s)`, Lipschitz with `400Z²e^{-2Z/5}` along lines of `(λ, s)`
  (`idealErr_lip_line`);
* the localized reaction gap `∫(η - c₀)g` (`zGapInt`), Lipschitz with `19·10⁷Kε_maxZ⁴` along
  lines of `(a, λ, s)` and `19·10⁶KZ⁴/P_min` in `μ` (`zGapInt_lip_line`, `zGapInt_lip_mu`).
-/
import ThermoBlowup.InputCold

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- The hot centroid `H₊ = ν⁻¹∫_R^2(x - 1)e^wf` of the hot solution map. -/
noncomputable def hotCent (C₀ c₀ β ν a μ lam s : ℝ) : ℝ :=
  1 / ν * ∫ x in hotR c₀ β a..2, (x - 1) * exp ((hotSol C₀ c₀ β ν a μ lam s).2.2.1 x) *
    (hotSol C₀ c₀ β ν a μ lam s).1 x

/-- The localized reaction gap `∫_{-Z}^Z(η - c₀)g`, `g = qf - q₀F₀`. -/
noncomputable def zGapInt (C₀ c₀ β ν a μ lam s : ℝ) : ℝ :=
  ∫ η in (-cutZ β)..(cutZ β), (η - innerC0) * zGapPt C₀ c₀ β ν a μ lam s η

/-- `|H₊| ≤ 240PA`. -/
theorem hotCent_value {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    |hotCent C₀ c₀ β ν a μ lam s| ≤ 240 * Pstar a * hotA β lam s :=
  hot_centroid_le h (hotSol_spec h)

/-- The middle centroid in terms of the ideal error and the reaction gap. -/
lemma zMid_sub_eq {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    zMid C₀ c₀ β ν a μ lam s - (lam * (s - innerC0) + innerC0) =
      idealErr (cutZ β) lam s + zGapInt C₀ c₀ β ν a μ lam s := by
  rw [zMid_eq h]; unfold zGapInt; ring

/-- The edge fuel is small: `A = ϑ(λ(Z - s)) ≤ 2e^{-(9/10)(Z - 1)/√2}`. -/
lemma hotA_le {β lam s : ℝ} (hZ : 1 ≤ cutZ β) (hlam : lam ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (hs : s ∈ Icc (-1 : ℝ) 1) : hotA β lam s ≤ 2 * exp (-(9 / 10 * (cutZ β - 1) / √2)) := by
  unfold hotA
  have hZs : 0 ≤ cutZ β - s := by linarith [hs.2]
  have ht : 9 / 10 * (cutZ β - 1) ≤ lam * (cutZ β - s) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hlam.1) hZs, hs.2]
  have ht0 : 0 ≤ lam * (cutZ β - s) := by linarith
  have h1 := innerTheta_le_two_exp ht0
  have h2 : exp (-(lam * (cutZ β - s) / √2)) ≤ exp (-(9 / 10 * (cutZ β - 1) / √2)) := by
    apply exp_le_exp.mpr
    have hs2 : 0 < √2 := by positivity
    have := div_le_div_of_nonneg_right ht hs2.le
    linarith
  linarith

/-- The constant of the hot centroid: `10⁷Z(32βa_max)(2e^{-(9/10)(Z - 1)/√2})`. -/
noncomputable def hotCentLip (β amax : ℝ) : ℝ :=
  10 ^ 7 * cutZ β * (32 * β * amax) * (2 * exp (-(9 / 10 * (cutZ β - 1) / √2)))

namespace HotBoxHyp

variable {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}

lemma Z_one (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) : 1 ≤ cutZ β := by
  have := H.hβ; have : cutZ β = 6 * log β := rfl; linarith [abs_nonneg C₀, abs_nonneg c₀]

lemma β_pos (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) : 0 < β := by
  have ha0 : 0 < amin := by linarith [H.hamin, H.hβ, abs_nonneg C₀, abs_nonneg c₀]
  have hP := H.hP amin ⟨le_rfl, H.hlt.le⟩
  have hPa := Pstar_pos ha0
  by_contra hb
  have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) ha0.le
  linarith

lemma amax_pos (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) : 0 < amax := by
  have := H.hamin; have := H.hlt; have := H.hβ; linarith [abs_nonneg C₀, abs_nonneg c₀]

lemma hotCentLip_nonneg (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) :
    0 ≤ hotCentLip β amax := by
  unfold hotCentLip
  have := H.Z_one; have := H.β_pos; have := H.amax_pos
  positivity

/-- `10⁷ZPA·T ≤ hotCentLip·T` on the box. -/
lemma hotCent_bound (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {a lam s T : ℝ}
    (ha : a ∈ Icc amin amax) (hlam : lam ∈ Icc (9 / 10 : ℝ) (11 / 10)) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hT : 0 ≤ T) :
    10 ^ 7 * cutZ β * Pstar a * hotA β lam s * T ≤ hotCentLip β amax * T := by
  have hZ := H.Z_one
  have hb := H.β_pos
  have ha0 : 0 < a := by have := H.hamin; have := H.hβ; linarith [ha.1, abs_nonneg C₀, abs_nonneg c₀]
  have hP0 := Pstar_pos ha0
  have hP : Pstar a ≤ 32 * β * amax := by
    have := H.hP a ha
    have : 32 * β * a ≤ 32 * β * amax := mul_le_mul_of_nonneg_left ha.2 (by positivity)
    linarith
  have hA0 : 0 ≤ hotA β lam s := (innerTheta_pos _).le
  have hA := hotA_le hZ hlam hs
  apply mul_le_mul_of_nonneg_right _ hT
  unfold hotCentLip
  have hZ0 : 0 ≤ 10 ^ 7 * cutZ β := mul_nonneg (by norm_num) (by linarith)
  have h1 : 10 ^ 7 * cutZ β * Pstar a ≤ 10 ^ 7 * cutZ β * (32 * β * amax) :=
    mul_le_mul_of_nonneg_left hP hZ0
  have hm := H.amax_pos
  exact mul_le_mul h1 hA hA0 (mul_nonneg hZ0 (by positivity))

end HotBoxHyp

set_option maxHeartbeats 8000000 in
/-- **The hot centroid is Lipschitz along lines of `(a, λ, s)` at fixed `μ`**, with the constant
`3·hotCentLip`. -/
theorem hotCent_lip_line {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}
    (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {ca cl cs a₀ l₀ s₀ μ lo hi : ℝ}
    (hca : |ca| ≤ 1) (hcl : |cl| ≤ 1) (hcs : |cs| ≤ 1) (hlohi : lo < hi) (hμ0 : 0 < μ)
    (hμ : μ ≤ μmax)
    (hbox : ∀ x ∈ Icc lo hi, a₀ + ca * x ∈ Icc amin amax ∧
      l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ s₀ + cs * x ∈ Icc (-1 : ℝ) 1)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    |hotCent C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
        hotCent C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
      3 * hotCentLip β amax * |x₁ - x₀| := by
  have hL := H.hotCentLip_nonneg
  refine lip_of_curves
    (g := fun x => hotCent C₀ c₀ β ν (a₀ + ca * x) μ (l₀ + cl * x) (s₀ + cs * x)) hlohi
    (by positivity) ?_ hx₀ hx₁
  intro x r₀ x' hx hx' hxe
  have hreg : ∀ᶠ r in 𝓝 r₀,
      HotReg C₀ c₀ β ν (a₀ + ca * x r) μ (l₀ + cl * x r) (s₀ + cs * x r) := by
    filter_upwards [hxe] with r hr
    obtain ⟨h1, h2, h3⟩ := hbox (x r) hr
    exact H.reg h1 hμ0 hμ h2 h3
  obtain ⟨HD, hHD, hb⟩ := hot_centroid_C1 (a := fun r => a₀ + ca * x r) (μ := fun _ => μ)
    (lam := fun r => l₀ + cl * x r) (s := fun r => s₀ + cs * x r)
    ((hx.const_mul ca).const_add a₀) (hasDerivAt_const r₀ μ) ((hx.const_mul cl).const_add l₀)
    ((hx.const_mul cs).const_add s₀) hreg (hotSol_eventually hreg)
  refine ⟨HD, hHD, ?_⟩
  have hc : ∀ c : ℝ, |c| ≤ 1 → |c * x'| ≤ 1 := fun c hc => by
    rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x']
  have hT : |ca * x'| + |(0 : ℝ)| + |cl * x'| + |cs * x'| ≤ 3 := by
    have := hc ca hca; have := hc cl hcl; have := hc cs hcs; simp only [abs_zero]; linarith
  obtain ⟨h1, h2, h3⟩ := hbox (x r₀) hxe.self_of_nhds
  have hB := H.hotCent_bound h1 h2 h3 (T := |ca * x'| + |(0 : ℝ)| + |cl * x'| + |cs * x'|)
    (by positivity)
  have h3' : hotCentLip β amax * (|ca * x'| + |(0 : ℝ)| + |cl * x'| + |cs * x'|) ≤
      3 * hotCentLip β amax := by nlinarith
  linarith

set_option maxHeartbeats 8000000 in
/-- **The hot centroid is Lipschitz in `μ`**, with the constant `hotCentLip`. -/
theorem hotCent_lip_mu {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}
    (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {a lam s lo hi : ℝ}
    (ha : a ∈ Icc amin amax) (hlam : lam ∈ Icc (9 / 10 : ℝ) (11 / 10)) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hlo : 0 < lo) (hlohi : lo < hi) (hhi : hi ≤ μmax)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    |hotCent C₀ c₀ β ν a x₁ lam s - hotCent C₀ c₀ β ν a x₀ lam s| ≤
      hotCentLip β amax * |x₁ - x₀| := by
  have hL := H.hotCentLip_nonneg
  refine lip_of_curves (g := fun x => hotCent C₀ c₀ β ν a x lam s) hlohi hL ?_ hx₀ hx₁
  intro x r₀ x' hx hx' hxe
  have hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν a (x r) lam s := by
    filter_upwards [hxe] with r hr
    exact H.reg ha (by linarith [hr.1]) (by linarith [hr.2]) hlam hs
  obtain ⟨HD, hHD, hb⟩ := hot_centroid_C1 (a := fun _ => a) (μ := x) (lam := fun _ => lam)
    (s := fun _ => s) (hasDerivAt_const r₀ a) hx (hasDerivAt_const r₀ lam)
    (hasDerivAt_const r₀ s) hreg (hotSol_eventually hreg)
  refine ⟨HD, hHD, ?_⟩
  have hT : |(0 : ℝ)| + |x'| + |(0 : ℝ)| + |(0 : ℝ)| ≤ 1 := by simp only [abs_zero]; linarith
  have hB := H.hotCent_bound ha hlam hs (T := |(0 : ℝ)| + |x'| + |(0 : ℝ)| + |(0 : ℝ)|)
    (by positivity)
  have h3' : hotCentLip β amax * (|(0 : ℝ)| + |x'| + |(0 : ℝ)| + |(0 : ℝ)|) ≤
      hotCentLip β amax := by nlinarith
  linarith

/-- **The exact ideal tail error is Lipschitz along lines of `(λ, s)`**, with the constant
`400Z²e^{-2Z/5}`. -/
theorem idealErr_lip_line {Z cl cs l₀ s₀ lo hi : ℝ} (hZ : 100 ≤ Z) (hcl : |cl| ≤ 1)
    (hcs : |cs| ≤ 1) (hlohi : lo < hi)
    (hbox : ∀ x ∈ Icc lo hi, l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧
      s₀ + cs * x ∈ Icc (-1 : ℝ) 1)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    |idealErr Z (l₀ + cl * x₁) (s₀ + cs * x₁) - idealErr Z (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
      2 * (200 * Z ^ 2 * exp (-(2 * Z / 5))) * |x₁ - x₀| := by
  refine lip_of_curves (g := fun x => idealErr Z (l₀ + cl * x) (s₀ + cs * x)) hlohi
    (by positivity) ?_ hx₀ hx₁
  intro x r₀ x' hx hx' hxe
  have hd := hasDerivAt_idealErr Z ((hx.const_mul cl).const_add l₀)
    ((hx.const_mul cs).const_add s₀)
  refine ⟨_, hd, ?_⟩
  obtain ⟨h1, h2⟩ := hbox (x r₀) hxe.self_of_nhds
  have hl : |l₀ + cl * x r₀ - 1| ≤ 1 / 10 := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have hs : |s₀ + cs * x r₀| ≤ 1 := abs_le.mpr ⟨h2.1, h2.2⟩
  have hb := abs_idealErrD_le (lam' := cl * x') (s' := cs * x') hZ hl hs
  have hc : ∀ c : ℝ, |c| ≤ 1 → |c * x'| ≤ 1 := fun c hc => by
    rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x']
  have hT : |cl * x'| + |cs * x'| ≤ 2 := by linarith [hc cl hcl, hc cs hcs]
  have hE : 0 ≤ 200 * Z ^ 2 * exp (-(2 * Z / 5)) := by positivity
  have := mul_le_mul_of_nonneg_left hT hE
  linarith

set_option maxHeartbeats 8000000 in
/-- **The localized reaction gap is Lipschitz along lines of `(a, λ, s)` at fixed `μ`**, with the
constant `19·10⁷Kε_maxZ⁴`. -/
theorem zGapInt_lip_line {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}
    (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {ca cl cs a₀ l₀ s₀ μ lo hi : ℝ}
    (hca : |ca| ≤ 1) (hcl : |cl| ≤ 1) (hcs : |cs| ≤ 1) (hlohi : lo < hi) (hμ0 : 0 < μ)
    (hμ : μ ≤ μmax)
    (hbox : ∀ x ∈ Icc lo hi, a₀ + ca * x ∈ Icc amin amax ∧
      l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ s₀ + cs * x ∈ Icc (-1 : ℝ) 1)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    |zGapInt C₀ c₀ β ν (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
        zGapInt C₀ c₀ β ν (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤
      19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4) * |x₁ - x₀| := by
  obtain ⟨-, -, -, -, hgap⟩ := zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁
  have hZ := H.Z_one
  have hεm : 0 ≤ εmax := by
    have h1 := H.hε amin ⟨le_rfl, H.hlt.le⟩
    have h2 : 0 ≤ zEps amin (Pstar amin) (cutZ β) := by
      unfold zEps
      have ha0 : 0 < amin := by linarith [H.hamin, H.hβ, abs_nonneg C₀, abs_nonneg c₀]
      have := Pstar_pos ha0
      positivity
    linarith
  obtain ⟨h1, h2, h3⟩ := hbox x₀ hx₀
  obtain ⟨h1', h2', h3'⟩ := hbox x₁ hx₁
  have hr₀ := H.reg h1 hμ0 hμ h2 h3
  have hr₁ := H.reg h1' hμ0 hμ h2' h3'
  have := centroid_gap_lip_pt (Z := cutZ β) (c := innerC0)
    (B := 10 ^ 7 * (3 * 10 ^ 9 + 13) * εmax * cutZ β ^ 4) (δ := |x₁ - x₀|) (by linarith)
    (by rw [abs_le]; constructor <;> linarith [innerC0_bounds.1, innerC0_bounds.2])
    (by positivity) (fun η hη => by
      have := hgap η hη
      linarith)
    (zGap_integrable hr₀) (zGap_integrable hr₁)
  unfold zGapInt
  linarith

set_option maxHeartbeats 8000000 in
/-- **The localized reaction gap is Lipschitz in `μ`**, with the constant `19·10⁶KZ⁴/P_min`. -/
theorem zGapInt_lip_mu {C₀ c₀ β ν amin amax μmax εmax Pmin : ℝ}
    (H : HotBoxHyp C₀ c₀ β ν amin amax μmax εmax Pmin) {a lam s lo hi : ℝ}
    (ha : a ∈ Icc amin amax) (hlam : lam ∈ Icc (9 / 10 : ℝ) (11 / 10)) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hlo : 0 < lo) (hlohi : lo < hi) (hhi : hi ≤ μmax)
    {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi) :
    |zGapInt C₀ c₀ β ν a x₁ lam s - zGapInt C₀ c₀ β ν a x₀ lam s| ≤
      19 * (10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin) * |x₁ - x₀| := by
  obtain ⟨-, -, -, -, hgap⟩ := zone_lip_mu H ha hlam hs hlo hlohi hhi hx₀ hx₁
  have hZ := H.Z_one
  have hPm := H.hPmin
  have hr₀ := H.reg (μ := x₀) ha (by linarith [hx₀.1]) (by linarith [hx₀.2]) hlam hs
  have hr₁ := H.reg (μ := x₁) ha (by linarith [hx₁.1]) (by linarith [hx₁.2]) hlam hs
  have := centroid_gap_lip_pt (Z := cutZ β) (c := innerC0)
    (B := 10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin) (δ := |x₁ - x₀|) (by linarith)
    (by rw [abs_le]; constructor <;> linarith [innerC0_bounds.1, innerC0_bounds.2])
    (by positivity) (fun η hη => by
      have := hgap η hη
      have e : 10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * exp (-(9 / 20 * |η|)) *
          |x₁ - x₀| = 10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pmin * exp (-(9 / 20 * |η|)) *
          |x₁ - x₀| := rfl
      linarith)
    (zGap_integrable hr₀) (zGap_integrable hr₁)
  unfold zGapInt
  linarith

end ThermoBlowup
