/-
Copyright (c) 2026. All rights reserved.

# The local native rows on the low contour

For the low native problem (`LowNative`) and a fuel resolvent solution `zu - Tu = g`
(`Tu = νû'' - axû' + Vû`, `V = μ - E`) whose source `g` is dominated on the cut by
`|g|² ≤ ΛE|h|²`, the gauge `w(η) = e^{-βx²}û(x(η))` satisfies, on `[-Z, ∞)`,
`-w'' + Ww = f`, `f = e^{-βx²}g/(νP²)`, and the actual cold log-derivative gives
`w'(-Z) = θ'w(-Z)` with `|θ'| ≤ (|H_c| + δ + a/ν)/P` whenever
`|û'(x_c) - H_cû(x_c)| ≤ δ|û(x_c)|` (`low_robin_theta`). The Green identity
(`low_green_solution`) with the row energy (`low_row_energy`) and the common/native gauge
`e^{b₀(x(η)² - x(t)²)} ≤ e` (`low_gauge_le`) then give the solution-level local row
(`low_local_row`, the local rows of Lemma `burnlowv4:scalar`, equation `burnlowv4:localrow`):
`|e^{-ax²/4}û(x(η))| ≤ e√(36C_trℓ(η))√(Λ‖h‖²/(νP))
    + (|θ_c| + (|H_c| + δ + a/ν)/P)·e|e^{-ax_c²/4}û(x_c)|·12C_trZ`.
-/
import ThermoBlowup.LowLocal1

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.LowNative CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

section Gauge

variable {N : LowNative} {Z : ℝ}

/-- On the cut `x(-Z) ≥ 1/2`. -/
lemma low_cut_xx_ge (hc : N.Cut Z) : 1 / 2 ≤ N.xx (-Z) := by
  have h1 := hc.hZP
  have h2 := le_abs_self N.c₀
  have hP := N.hP
  have : -(1 / 2 : ℝ) ≤ (-Z - N.c₀) / N.P := by
    rw [le_div_iff₀ hP]; linarith
  unfold LowNative.xx; linarith

/-- **The common/native gauge on the window**: `b₀(x(η)² - x(t)²) ≤ 1` for `η ∈ [-Z, Z]`,
`t ≥ -Z`, when `2aZ ≤ P`. -/
lemma low_gauge_le (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) {η t : ℝ} (hη : η ∈ Icc (-Z) Z)
    (ht : -Z ≤ t) : N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2) ≤ 1 := by
  have hP := N.hP
  have hν0 := N.ν_pos
  have ha0 := N.a_pos
  have hxc := low_cut_xx_ge hc
  have hb0 : 0 ≤ N.b₀ := by
    unfold LowNative.b₀; have := N.hν2; apply div_nonneg _ (by positivity); nlinarith
  have hb4 : N.b₀ ≤ N.a / 4 := by
    unfold LowNative.b₀
    rw [div_le_iff₀ (by positivity)]
    have := N.hν1; nlinarith
  have hxt : 1 / 2 ≤ N.xx t := hxc.trans (N.xx_mono ht)
  have hxη : 1 / 2 ≤ N.xx η := hxc.trans (N.xx_mono hη.1)
  rcases le_or_gt η t with hηt | hηt
  · have := N.xx_mono hηt
    have : N.xx η ^ 2 - N.xx t ^ 2 ≤ 0 := by nlinarith
    nlinarith
  · -- `x(η) - x(t) ≤ 2Z/P` and `x(η) + x(t) ≤ 3`
    have hd : N.xx η - N.xx t = (η - t) / N.P := by unfold LowNative.xx; ring
    have hd1 : (η - t) / N.P ≤ 2 * Z / N.P :=
      div_le_div_of_nonneg_right (by linarith [hη.2]) hP.le
    have hs : N.xx η ≤ 3 / 2 := by
      have h1 := hc.hZP
      have h2 := neg_abs_le N.c₀
      have : (η - N.c₀) / N.P ≤ 1 / 2 := by rw [div_le_iff₀ hP]; linarith [hη.2]
      unfold LowNative.xx; linarith
    have htη : N.xx t ≤ N.xx η := N.xx_mono hηt.le
    have hZ0 : 0 ≤ Z := by have := hc.Z_pos; linarith
    have hsq : N.xx η ^ 2 - N.xx t ^ 2 ≤ 3 * (2 * Z / N.P) := by
      have e : N.xx η ^ 2 - N.xx t ^ 2 = (N.xx η - N.xx t) * (N.xx η + N.xx t) := by ring
      rw [e]
      have h0 : 0 ≤ N.xx η - N.xx t := by linarith
      calc (N.xx η - N.xx t) * (N.xx η + N.xx t) ≤ (2 * Z / N.P) * 3 :=
            mul_le_mul (by rw [hd]; exact hd1) (by linarith) (by linarith) (by positivity)
        _ = 3 * (2 * Z / N.P) := by ring
    have hfin : N.a / 4 * (3 * (2 * Z / N.P)) ≤ 1 := by
      have e : N.a / 4 * (3 * (2 * Z / N.P)) = 3 / 4 * (2 * N.a * Z / N.P) := by ring
      rw [e]
      have : 2 * N.a * Z / N.P ≤ 1 := by rw [div_le_one hP]; exact haZ
      nlinarith
    have hpos : 0 ≤ N.xx η ^ 2 - N.xx t ^ 2 := by nlinarith
    calc N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2) ≤ N.a / 4 * (3 * (2 * Z / N.P)) :=
          mul_le_mul hb4 hsq hpos (by positivity)
      _ ≤ 1 := hfin

/-- The gauge factor `e^{b₀(x(η)² - x(t)²)} ≤ e`. -/
lemma low_gauge_exp_le (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) {η t : ℝ} (hη : η ∈ Icc (-Z) Z)
    (ht : -Z ≤ t) : Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2)) ≤ Real.exp 1 :=
  Real.exp_le_exp.mpr (low_gauge_le hc haZ hη ht)

end Gauge

section Transform

variable {N : LowNative}

/-- **The common and native gauges**: `e^{-ax²/4}û(x(η)) = e^{b₀x(η)²}w(η)`. -/
lemma low_conjRep_eq (ha : 0 < a) {ν : ℝ} (hNa : N.a = a) (hNν : N.ν = ν) (u : 𝓗) (η : ℝ) :
    conjRep ha u (N.xx η) = (Real.exp (N.b₀ * N.xx η ^ 2) : ℂ) * lowWEta ha ν N u η := by
  have hν0 : N.ν ≠ 0 := N.ν_pos.ne'
  unfold conjRep lowWEta flatW
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  unfold LowNative.b₀ gβ
  rw [← hNa, ← hNν]
  field_simp
  ring

/-- **The actual Robin coefficient at the cut**: if `|û'(x_c) - H_cû(x_c)| ≤ δ|û(x_c)|`, then
`w'(-Z) = θ'w(-Z)` with `|θ'| ≤ (|H_c| + δ + 2βx_c)/P`. -/
lemma low_robin_theta (ha : 0 < a) {ν : ℝ} (u : 𝓗) {Z : ℝ} {Hc : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hrob : ‖ouRepD ha u (N.xx (-Z)) - Hc * ouRep ha u (N.xx (-Z))‖ ≤
      δ * ‖ouRep ha u (N.xx (-Z))‖) (hxc : 0 ≤ N.xx (-Z)) (hβ : 0 ≤ gβ a ν) :
    ∃ θ' : ℂ, lowDEta ha ν N u (-Z) = θ' * lowWEta ha ν N u (-Z) ∧
      ‖θ'‖ ≤ (‖Hc‖ + δ + 2 * gβ a ν * N.xx (-Z)) / N.P := by
  have hP := N.hP
  set xc := N.xx (-Z) with hxcd
  have hB : 0 ≤ (‖Hc‖ + δ + 2 * gβ a ν * xc) / N.P := by positivity
  by_cases h0 : ouRep ha u xc = 0
  · have hD : ouRepD ha u xc = 0 := by
      rw [h0, mul_zero, sub_zero, norm_zero, mul_zero] at hrob
      exact norm_le_zero_iff.mp hrob
    refine ⟨0, ?_, by rw [norm_zero]; exact hB⟩
    unfold lowDEta flatD
    rw [← hxcd, hD, h0, mul_zero, sub_zero, mul_zero, zero_div, zero_mul]
  · refine ⟨(ouRepD ha u xc / ouRep ha u xc - ((2 * gβ a ν * xc : ℝ) : ℂ)) / (N.P : ℂ), ?_, ?_⟩
    · unfold lowDEta flatD lowWEta flatW
      rw [← hxcd]
      have hPc : (N.P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      field_simp
    · have hD : ‖ouRepD ha u xc‖ ≤ (‖Hc‖ + δ) * ‖ouRep ha u xc‖ := by
        have h1 := norm_sub_norm_le (ouRepD ha u xc) (Hc * ouRep ha u xc)
        rw [norm_mul] at h1
        nlinarith
      have hpos : 0 < ‖ouRep ha u xc‖ := norm_pos_iff.mpr h0
      have hq : ‖ouRepD ha u xc / ouRep ha u xc‖ ≤ ‖Hc‖ + δ := by
        rw [norm_div, div_le_iff₀ hpos]; exact hD
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
      refine div_le_div_of_nonneg_right ?_ hP.le
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith

end Transform

section Energy

variable {N : LowNative}

lemma low_W₀_pos (t : ℝ) : 0 < N.W₀ t := lt_of_lt_of_le (pow_pos N.κ_pos 2) (N.κsq_le_W₀ t)

/-- `|f(η)| = e^{-βx²}|G₀(x)|/(νP²)`. -/
lemma low_norm_fEta {ν : ℝ} (hν0 : 0 < ν) (G₀ : ℝ → ℂ) (t : ℝ) :
    ‖lowFEta a ν N G₀ t‖ = Real.exp (-(gβ a ν * N.xx t ^ 2)) * ‖G₀ (N.xx t)‖ / (ν * N.P ^ 2) := by
  have hP := N.hP
  unfold lowFEta
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **The source energy**: if `|G₀|² ≤ ΛE|H₀|²` on the cut and `q = E∘x/(νP²)` there, then
`∫_{-Z}^∞ |e^{b₀x²}f|²/W₀ ≤ (Λ/(νP))∫_0^∞ m|H₀|²`. -/
lemma low_source_energy (ha : 0 < a) {ν : ℝ} (hν0 : 0 < ν) (hNa : N.a = a) (hNν : N.ν = ν)
    {Z : ℝ} (hxc : 0 ≤ N.xx (-Z)) {E : ℝ → ℝ}
    (hq : ∀ η, -Z ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    {G₀ H₀ : ℝ → ℂ} (hG₀m : Measurable G₀) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hGH : ∀ x, N.xx (-Z) ≤ x → ‖G₀ x‖ ^ 2 ≤ Λ * E x * ‖H₀ x‖ ^ 2)
    (hHi : IntegrableOn (fun x => ouW a x * ‖H₀ x‖ ^ 2) (Ioi 0)) :
    IntegrableOn (fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t)
        (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t ≤
        Λ / (ν * N.P) * ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2 := by
  have hP := N.hP
  set Fx : ℝ → ℝ := fun x => ouW a x * ‖H₀ x‖ ^ 2 with hFx
  have hxx : N.xx = xOf N.P N.c₀ := rfl
  -- the pointwise bound on the cut
  have hpt : ∀ t, -Z < t → (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t ≤
      Λ / (ν * N.P ^ 2) * Fx (N.xx t) := by
    intro t ht
    set x := N.xx t with hxd
    have hx : N.xx (-Z) ≤ x := N.xx_mono ht.le
    have hW := low_W₀_pos (N := N) t
    have hexp : (Real.exp (N.b₀ * x ^ 2) * Real.exp (-(gβ a ν * x ^ 2))) ^ 2 = ouW a x := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      unfold ouW
      congr 1
      unfold LowNative.b₀ gβ
      rw [hNa, hNν]
      field_simp
      ring
    have hE : E x = N.q t * (ν * N.P ^ 2) := by rw [hq t ht.le, hxd]; field_simp
    have hqW : N.q t ≤ N.W₀ t := by
      unfold LowNative.W₀; have := sq_nonneg N.κ; have := N.xsq_nonneg t; linarith
    have hq0 := N.hq0 t
    have hG2 : ‖G₀ x‖ ^ 2 ≤ Λ * (N.q t * (ν * N.P ^ 2)) * ‖H₀ x‖ ^ 2 := by
      rw [← hE]; exact hGH x hx
    rw [low_norm_fEta hν0 G₀ t, ← hxd]
    have e1 : (Real.exp (N.b₀ * x ^ 2) * (Real.exp (-(gβ a ν * x ^ 2)) * ‖G₀ x‖ / (ν * N.P ^ 2))) ^ 2
        / N.W₀ t = (Real.exp (N.b₀ * x ^ 2) * Real.exp (-(gβ a ν * x ^ 2))) ^ 2 * ‖G₀ x‖ ^ 2 /
          (ν * N.P ^ 2) ^ 2 / N.W₀ t := by ring
    rw [e1, hexp]
    have hw0 := (ouW_pos a x).le
    have hνP : 0 < ν * N.P ^ 2 := by positivity
    calc ouW a x * ‖G₀ x‖ ^ 2 / (ν * N.P ^ 2) ^ 2 / N.W₀ t
        ≤ ouW a x * (Λ * (N.q t * (ν * N.P ^ 2)) * ‖H₀ x‖ ^ 2) / (ν * N.P ^ 2) ^ 2 / N.W₀ t := by
          gcongr
      _ = Λ / (ν * N.P ^ 2) * Fx x * (N.q t / N.W₀ t) := by
          simp only [hFx]; field_simp
      _ ≤ Λ / (ν * N.P ^ 2) * Fx x * 1 :=
          mul_le_mul_of_nonneg_left (by rw [div_le_one hW]; exact hqW)
            (by simp only [hFx]; positivity)
      _ = Λ / (ν * N.P ^ 2) * Fx x := mul_one _
  -- the majorant is integrable on `(-Z, ∞)`
  have hFxI : IntegrableOn Fx (Ioi (N.xx (-Z))) := hHi.mono_set (Ioi_subset_Ioi hxc)
  have hFI : IntegrableOn (fun t => Fx (N.xx t)) (Ioi (-Z)) := by
    rw [hxx]; exact (integrableOn_xOf_Ioi_iff Fx hP N.c₀ (-Z)).mpr hFxI
  have hmeas : AEStronglyMeasurable
      (fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t)
      (volume.restrict (Ioi (-Z))) := by
    have hf : Measurable (lowFEta a ν N G₀) := by
      unfold lowFEta
      exact (((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
        (low_continuous_xx N)).measurable.mul (hG₀m.comp (low_continuous_xx N).measurable)).div_const _
    have h1 : Measurable fun t => Real.exp (N.b₀ * N.xx t ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul ((low_continuous_xx N).pow 2))).measurable
    exact (((h1.mul hf.norm).pow_const 2).div N.measurable_W₀).aestronglyMeasurable
  have hI : IntegrableOn
      (fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t) (Ioi (-Z)) := by
    refine Integrable.mono' (hFI.const_mul (Λ / (ν * N.P ^ 2))) hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (low_W₀_pos t).le)]
    exact hpt t ht
  refine ⟨hI, ?_⟩
  have hFx0 : ∀ x, 0 ≤ Fx x := fun x => by simp only [hFx]; have := (ouW_pos a x).le; positivity
  calc ∫ t in Ioi (-Z), (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t
      ≤ ∫ t in Ioi (-Z), Λ / (ν * N.P ^ 2) * Fx (N.xx t) :=
        setIntegral_mono_on hI (hFI.const_mul _) measurableSet_Ioi hpt
    _ = Λ / (ν * N.P ^ 2) * (N.P * ∫ x in Ioi (N.xx (-Z)), Fx x) := by
        rw [integral_const_mul]
        congr 1
        have e := integral_xOf_Ioi Fx hP N.c₀ (-Z)
        rw [smul_eq_mul] at e
        rw [hxx]; exact e
    _ ≤ Λ / (ν * N.P ^ 2) * (N.P * ∫ x in Ioi 0, Fx x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hHi (ae_of_all _ fun x => hFx0 x)
            (Eventually.of_forall (Ioi_subset_Ioi hxc))) hP.le) (by positivity)
    _ = Λ / (ν * N.P) * ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2 := by
        simp only [hFx]; field_simp

end Energy

section Row

/-- **The solution-level local row on the low contour** (`burnlowv4:scalar`, equation
`burnlowv4:localrow`, for a cut source): for `zu - Tu = g` with `|g|² ≤ ΛE|h|²` on the cut and
an approximate cold Robin condition `|û'(x_c) - H_cû(x_c)| ≤ δ|û(x_c)|`, every `η ∈ [-Z, Z]` has
`|e^{-ax²/4}û(x(η))| ≤ e√(72C_trZ)√(Λ‖h‖²/(νP))
    + 12eC_trZ(|θ_c| + (|H_c| + δ + a/ν)/P)|e^{-ax_c²/4}û(x_c)|`. -/
theorem low_local_row (N : LowNative) (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hNa : N.a = a) (hNν : N.ν = ν) {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = N.μ - E x)
    {Z : ℝ} (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P)
    (hq : ∀ η, -Z ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀m : Measurable G₀)
    {Hc : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hrob : ‖ouRepD ha (u : 𝓗) (N.xx (-Z)) - Hc * ouRep ha (u : 𝓗) (N.xx (-Z))‖ ≤
      δ * ‖ouRep ha (u : 𝓗) (N.xx (-Z))‖)
    {H₀ : ℝ → ℂ} {Λ Hn : ℝ} (hΛ : 0 ≤ Λ)
    (hGH : ∀ x, N.xx (-Z) ≤ x → ‖G₀ x‖ ^ 2 ≤ Λ * E x * ‖H₀ x‖ ^ 2)
    (hHi : IntegrableOn (fun x => ouW a x * ‖H₀ x‖ ^ 2) (Ioi 0))
    (hHn : ∫ x in Ioi 0, ouW a x * ‖H₀ x‖ ^ 2 ≤ Hn)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖conjRep ha (u : 𝓗) (N.xx η)‖ ≤
      Real.exp 1 * √(72 * N.Ctr * Z) * √(Λ * Hn / (ν * N.P)) +
        12 * Real.exp 1 * N.Ctr * Z * (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
          ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ := by
  have hν0 : 0 < ν := by linarith
  have hP := N.hP
  have hZ := hc.Z_pos
  have hxc2 := low_cut_xx_ge hc
  have hb : 0 ≤ N.xx (-Z) := by linarith
  have hCtr := N.Ctr_pos
  have heq' : N.z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = g := heq
  have hqV : ∀ η, -Z ≤ η → N.q η = (N.μ - Vm.f (N.xx η)) / (ν * N.P ^ 2) := by
    intro η hη; rw [hq η hη, hVm]; ring_nf
  have hG2 : MemLp G₀ 2 (ouMeasure a) := (Lp.memLp g).ae_eq hG
  set R := lowWEta ha ν N (u : 𝓗) with hRd
  set DR := lowDEta ha ν N (u : 𝓗) with hDRd
  set s := lowFEta a ν N G₀ with hsd
  have hR2 := low_memLp_wEta (N := N) (Z := Z) ha hν0 hν2 Vm.bound hqV u hb
  have hDR2 := low_memLp_dEta (N := N) (Z := Z) ha hν0 hν2 u hb
  have hs2 := low_memLp_fEta (N := N) (Z := Z) ha hν0 hν2 hG₀m hG2 hb
  have hfl := fun t (ht : -Z ≤ t) => low_dEta_flux N ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound hNa hNν
    hqV hb u heq' hG ht
  have hβ : 0 ≤ gβ a ν := by unfold gβ; positivity
  obtain ⟨θ', hθ', hθn⟩ := low_robin_theta (N := N) ha (u : 𝓗) hδ hrob hb hβ
  have hzero : MemLp (fun t => (N.W t - N.W t) * R t) 2 (N.robin Z).μ₁ := by
    have e : (fun t => (N.W t - N.W t) * R t) = fun _ => (0 : ℂ) := by
      funext t; rw [sub_self, zero_mul]
    rw [e]; exact MemLp.zero' (ε := ℂ)
  have hid := low_green_solution N (R := R) (DR := DR) (Wc := N.W) (s := s) (θ' := θ') hR2 hDR2
    (fun t ht => low_wEta_ftc ha u hb ht) (fun t ht => (hfl t ht).2) (fun t ht => (hfl t ht).1)
    hθ' hs2 hzero hη.1
  have hI0 : ∫ t in Ioi (-Z), N.green Z η t * ((N.W t - N.W t) * R t) = 0 := by
    simp only [sub_self, zero_mul, mul_zero, integral_zero]
  rw [hI0, zero_add] at hid
  have hRη : R η = (∫ t in Ioi (-Z), N.green Z η t * s t) +
      (N.θc - θ') * R (-Z) * N.green Z η (-Z) := by
    rw [← hid]; ring
  -- the gauges
  have hconj : conjRep ha (u : 𝓗) (N.xx η) = (Real.exp (N.b₀ * N.xx η ^ 2) : ℂ) * R η :=
    low_conjRep_eq ha hNa hNν (u : 𝓗) η
  have hconjc : conjRep ha (u : 𝓗) (N.xx (-Z)) =
      (Real.exp (N.b₀ * N.xx (-Z) ^ 2) : ℂ) * R (-Z) :=
    low_conjRep_eq ha hNa hNν (u : 𝓗) (-Z)
  set eη := Real.exp (N.b₀ * N.xx η ^ 2) with heη
  have heη0 : 0 < eη := Real.exp_pos _
  -- (I) the source term
  set Gr : ℝ → ℝ := fun t => ‖N.green Z η t‖ with hGr
  set Fr : ℝ → ℝ := fun t => Real.exp (N.b₀ * N.xx t ^ 2) * ‖s t‖ with hFr
  obtain ⟨hrowI, hrowB⟩ := low_row_energy hc hη.1 (hη.2.trans hc.ZH)
  obtain ⟨hsrcI, hsrcB⟩ := low_source_energy (N := N) (Z := Z) ha hν0 hNa hNν hb hq hG₀m hΛ hGH hHi
  have hGcont : ContinuousOn Gr (Ici (-Z)) := by
    have hg := N.low_green_continuous Z
    have hcc : Continuous fun t : ℝ => ((η, t) : ℝ × ℝ) := by fun_prop
    have hmap : MapsTo (fun t : ℝ => ((η, t) : ℝ × ℝ)) (Ici (-Z)) (Ici (-Z) ×ˢ Ici (-Z)) :=
      fun t ht => Set.mk_mem_prod hη.1 ht
    exact (hg.comp hcc.continuousOn hmap).norm
  have hGm : AEStronglyMeasurable Gr (volume.restrict (Ioi (-Z))) :=
    (hGcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hsm : Measurable s := by
    rw [hsd]; unfold lowFEta
    exact (((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
      (low_continuous_xx N)).measurable.mul (hG₀m.comp (low_continuous_xx N).measurable)).div_const _
  have hFm : Measurable Fr :=
    (Real.continuous_exp.comp (continuous_const.mul ((low_continuous_xx N).pow 2))).measurable.mul
      hsm.norm
  have hsqW : Measurable fun t => √(N.W₀ t) := N.measurable_W₀.sqrt
  set U : ℝ → ℝ := fun t => √(N.W₀ t) * Gr t with hU
  set Vv : ℝ → ℝ := fun t => Fr t / √(N.W₀ t) with hVv
  have hU0 : ∀ t, 0 ≤ U t := fun t => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hV0 : ∀ t, 0 ≤ Vv t := fun t =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hUm : AEStronglyMeasurable U (volume.restrict (Ioi (-Z))) :=
    hsqW.aestronglyMeasurable.mul hGm
  have hVm' : AEStronglyMeasurable Vv (volume.restrict (Ioi (-Z))) :=
    (hFm.div hsqW).aestronglyMeasurable
  have hU2e : ∀ t, U t ^ 2 = N.W₀ t * ‖N.green Z η t‖ ^ 2 := by
    intro t; simp only [hU, hGr]; rw [mul_pow, Real.sq_sqrt (low_W₀_pos t).le]
  have hV2e : ∀ t, Vv t ^ 2 = (Real.exp (N.b₀ * N.xx t ^ 2) * ‖s t‖) ^ 2 / N.W₀ t := by
    intro t; simp only [hVv, hFr]; rw [div_pow, Real.sq_sqrt (low_W₀_pos t).le]
  have hU2 : Integrable (fun t => U t ^ 2) (volume.restrict (Ioi (-Z))) := by
    have e : (fun t => U t ^ 2) = fun t => N.W₀ t * ‖N.green Z η t‖ ^ 2 := funext hU2e
    rw [e]; exact hrowI
  have hV2 : Integrable (fun t => Vv t ^ 2) (volume.restrict (Ioi (-Z))) := by
    have e : (fun t => Vv t ^ 2) =
        fun t => (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t := funext hV2e
    rw [e]; exact hsrcI
  have hUV : ∀ t, U t * Vv t = Gr t * Fr t := by
    intro t
    have hs := Real.sqrt_pos.mpr (low_W₀_pos (N := N) t)
    simp only [hU, hVv]
    field_simp
  have hcs := AgmonScalar.integral_mul_le_sqrt hU0 hV0 hUm hVm' hU2 hV2
  have hcs' : ∫ t in Ioi (-Z), Gr t * Fr t ≤ √(36 * N.Ctr * ell0 N.h η) *
      √(Λ / (ν * N.P) * Hn) := by
    have e1 : ∫ t in Ioi (-Z), Gr t * Fr t = ∫ t in Ioi (-Z), U t * Vv t :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => (hUV t).symm)
    have e2 : ∫ t in Ioi (-Z), U t ^ 2 = ∫ t in Ioi (-Z), N.W₀ t * ‖N.green Z η t‖ ^ 2 :=
      integral_congr_ae (ae_of_all _ hU2e)
    have e3 : ∫ t in Ioi (-Z), Vv t ^ 2 =
        ∫ t in Ioi (-Z), (Real.exp (N.b₀ * N.xx t ^ 2) * ‖lowFEta a ν N G₀ t‖) ^ 2 / N.W₀ t :=
      integral_congr_ae (ae_of_all _ hV2e)
    rw [e1]
    refine hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (by rw [e2]; exact hrowB))
      (Real.sqrt_le_sqrt (by
        rw [e3]
        refine hsrcB.trans (mul_le_mul_of_nonneg_left hHn (by positivity))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hGFI : IntegrableOn (fun t => Gr t * Fr t) (Ioi (-Z)) := by
    have hu : MemLp U 2 (volume.restrict (Ioi (-Z))) := (memLp_two_iff_integrable_sq hUm).mpr hU2
    have hv : MemLp Vv 2 (volume.restrict (Ioi (-Z))) := (memLp_two_iff_integrable_sq hVm').mpr hV2
    have := hu.integrable_mul hv
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [Pi.mul_apply]; exact hUV t
  have hI : eη * ‖∫ t in Ioi (-Z), N.green Z η t * s t‖ ≤
      Real.exp 1 * (√(36 * N.Ctr * ell0 N.h η) * √(Λ / (ν * N.P) * Hn)) := by
    have h1 : ‖∫ t in Ioi (-Z), N.green Z η t * s t‖ ≤ ∫ t in Ioi (-Z), Gr t * ‖s t‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hGr]; rw [norm_mul]
    have h2 : ∀ t, -Z < t → eη * (Gr t * ‖s t‖) ≤ Real.exp 1 * (Gr t * Fr t) := by
      intro t ht
      have hg := low_gauge_exp_le hc haZ hη ht.le
      have e : eη * (Gr t * ‖s t‖) =
          Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2)) * (Gr t * Fr t) := by
        simp only [heη, hFr]
        rw [show N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2) = N.b₀ * N.xx η ^ 2 - N.b₀ * N.xx t ^ 2 by ring,
          Real.exp_sub]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hg (mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
    calc eη * ‖∫ t in Ioi (-Z), N.green Z η t * s t‖
        ≤ eη * ∫ t in Ioi (-Z), Gr t * ‖s t‖ := mul_le_mul_of_nonneg_left h1 heη0.le
      _ = ∫ t in Ioi (-Z), eη * (Gr t * ‖s t‖) := (integral_const_mul _ _).symm
      _ ≤ ∫ t in Ioi (-Z), Real.exp 1 * (Gr t * Fr t) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity)
            (hGFI.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).mpr
              (ae_of_all _ fun t ht => h2 t ht))
      _ = Real.exp 1 * ∫ t in Ioi (-Z), Gr t * Fr t := integral_const_mul _ _
      _ ≤ Real.exp 1 * (√(36 * N.Ctr * ell0 N.h η) * √(Λ / (ν * N.P) * Hn)) :=
          mul_le_mul_of_nonneg_left hcs' (Real.exp_pos _).le
  -- (II) the boundary value
  have hII : eη * ‖R (-Z)‖ ≤ Real.exp 1 * ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖ := by
    rw [hconjc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hg := low_gauge_exp_le hc haZ hη le_rfl
    have e : eη * ‖R (-Z)‖ = Real.exp (N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2)) *
        (Real.exp (N.b₀ * N.xx (-Z) ^ 2) * ‖R (-Z)‖) := by
      simp only [heη]
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  -- (III) the kernel at the cut
  have hIII : ‖N.green Z η (-Z)‖ ≤ 6 * N.Ctr * (2 * Z) := by
    have h := low_native_core hc hη.1 (hη.2.trans hc.ZH) le_rfl (by linarith [hc.ZH])
    have hl1 := hc.ell_le hη.1
    have hl2 := hc.ell_le (le_refl (-Z))
    have hl0 : 0 ≤ ell0 N.h η := by unfold ell0; have := le_max_right (N.h - η) 0; linarith
    have hl0' : 0 ≤ ell0 N.h (-Z) := by unfold ell0; have := le_max_right (N.h - -Z) 0; linarith
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc √(ell0 N.h η * ell0 N.h (-Z)) ≤ √((2 * Z) * (2 * Z)) :=
          Real.sqrt_le_sqrt (mul_le_mul hl1 hl2 hl0' (by linarith))
      _ = 2 * Z := Real.sqrt_mul_self (by linarith)
  -- (IV) the Robin mismatch
  have hIV : ‖N.θc - θ'‖ ≤ ‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl (hθn.trans ?_))
    refine div_le_div_of_nonneg_right ?_ hP.le
    have hx2 : N.xx (-Z) ≤ 2 := N.xx_le_two (by linarith [hc.ZH] : -Z ≤ N.H)
    have : 2 * gβ a ν * N.xx (-Z) ≤ a / ν := by
      unfold gβ
      rw [show 2 * (a / (4 * ν)) * N.xx (-Z) = a / ν * (N.xx (-Z) / 2) by field_simp; ring]
      have h0 : 0 ≤ a / ν := by positivity
      nlinarith
    linarith
  -- assemble
  have hl := hc.ell_le hη.1
  have hsq1 : √(36 * N.Ctr * ell0 N.h η) ≤ √(72 * N.Ctr * Z) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsq2 : √(Λ / (ν * N.P) * Hn) = √(Λ * Hn / (ν * N.P)) := by congr 1; ring
  rw [hconj, hRη, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heη0]
  calc eη * ‖(∫ t in Ioi (-Z), N.green Z η t * s t) + (N.θc - θ') * R (-Z) * N.green Z η (-Z)‖
      ≤ eη * ‖∫ t in Ioi (-Z), N.green Z η t * s t‖ +
          ‖N.θc - θ'‖ * (eη * ‖R (-Z)‖) * ‖N.green Z η (-Z)‖ := by
        have hB : ‖(N.θc - θ') * R (-Z) * N.green Z η (-Z)‖ =
            ‖N.θc - θ'‖ * ‖R (-Z)‖ * ‖N.green Z η (-Z)‖ := by rw [norm_mul, norm_mul]
        calc eη * ‖(∫ t in Ioi (-Z), N.green Z η t * s t) +
              (N.θc - θ') * R (-Z) * N.green Z η (-Z)‖
            ≤ eη * (‖∫ t in Ioi (-Z), N.green Z η t * s t‖ +
                ‖(N.θc - θ') * R (-Z) * N.green Z η (-Z)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) heη0.le
          _ = _ := by rw [hB]; ring
    _ ≤ Real.exp 1 * (√(72 * N.Ctr * Z) * √(Λ * Hn / (ν * N.P))) +
          (‖N.θc‖ + (‖Hc‖ + δ + a / ν) / N.P) *
            (Real.exp 1 * ‖conjRep ha (u : 𝓗) (N.xx (-Z))‖) * (6 * N.Ctr * (2 * Z)) := by
        refine add_le_add (hI.trans ?_) ?_
        · rw [← hsq2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _))
            (Real.exp_pos _).le
        · exact mul_le_mul (mul_le_mul hIV hII (by positivity) (by positivity)) hIII
            (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Row

end ThermoBlowup.GreenIdent
