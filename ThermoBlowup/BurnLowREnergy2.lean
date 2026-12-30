/-
Copyright (c) 2026. All rights reserved.

# Task Q2 (round 9), part 2: Window diagonal bound (E3) and at-a-point weighted Hilbert–Schmidt
and Dirichlet energy bounds (Q2.A, `burnlow_renergy_at`)

* **E3 (`delta_local_bound`, `window_diag_bound`)**: for `y = xof Ps innerC0 η`, `η ∈ [-Z, Z]`,
  applying `fuel_cold_robin_loc` and `low_green_solution` to the delta approximants
  `u_k = Φ_z (deltaLp y k)` and letting `k → ∞` via `column_delta_tendsto` yields the diagonal
  bound `‖conjRep ha (j y) y‖ ≤ 2016 e (Z + 1) / Ps`.
* **Q2.A (`burnlow_renergy_at`)**: combining E1, E2, E3 with the `Φ_z√r` Hilbert–Schmidt bound
  `N₀ / √Ps`, the total reaction mass `Rtot * Ps`, the tail reaction mass `Rtail`, and the global
  diagonal bound `Cglob` yields explicit bounds for `‖Φ_z√r‖_HS`, `‖√E Φ_z√r‖_HS`, and
  `∑' n, formNormSq ha (Φ_z√r e_n)`.
-/
import ThermoBlowup.BurnLowREnergy1
import ThermoBlowup.BurnLowLocal

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnLowREnergy

open SectorGreen SectorGreen.Robin SectorGreen.LowNative CutIdent GreenIdent

section WindowDiag

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 800000 in
/-- For a delta approximant `u_k = Φ_z (deltaLp y k)` at `y = N.xx η` (`η ∈ [-Z, Z]`) with
`N.P ≤ k + 1`, the local native Green identity gives
`‖conjRep ha u_k y‖ ≤ 24 e N.Ctr (Z + 1) / (ν N.P)`. -/
lemma delta_local_bound (N : LowNative) (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hNa : N.a = a) (hNν : N.ν = ν) {Vm : Mult} {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = N.μ - E x)
    (hVc : Continuous Vm.f) (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Vm) (nonEig (commonLin ha hν1 hν2 Vm)) Φ)
    (hzΦ : N.z ∈ nonEig (commonLin ha hν1 hν2 Vm))
    {Z : ℝ} (hc : N.Cut (Z + 1)) (haZ : 2 * N.a * (Z + 1) ≤ N.P)
    (hq : ∀ η, -(Z + 1) ≤ η → N.q η = E (N.xx η) / (ν * N.P ^ 2))
    {ε L δ : ℝ} (hxc1 : N.xx (-(Z + 1)) ≤ 1)
    (hEε : ∀ x ∈ Icc 0 (N.xx (-(Z + 1))), E x ≤ ε) (hL : ‖N.z - N.μ‖ ≤ L)
    (hH : freeH ν a (N.z - N.μ - a) (N.xx (-(Z + 1))) ≠ 0)
    (hA : ν⁻¹ * ε * N.xx (-(Z + 1)) * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖freeH1 ν a (N.z - N.μ - a) (N.xx (-(Z + 1))) /
        freeH ν a (N.z - N.μ - a) (N.xx (-(Z + 1)))‖) *
      Real.exp (a * N.xx (-(Z + 1)) ^ 2 / (2 * ν)) ≤ 1 / 2)
    (hδ0 : 0 ≤ δ)
    (hδ : 2 * (ν⁻¹ * ε * N.xx (-(Z + 1)) * Real.exp (2 * (1 + 2 * (a + L + ε))) *
      (1 + ‖freeH1 ν a (N.z - N.μ - a) (N.xx (-(Z + 1))) /
        freeH ν a (N.z - N.μ - a) (N.xx (-(Z + 1)))‖) *
      Real.exp (a * N.xx (-(Z + 1)) ^ 2 / (2 * ν))) *
      (1 + ‖freeH1 ν a (N.z - N.μ - a) (N.xx (-(Z + 1))) /
        freeH ν a (N.z - N.μ - a) (N.xx (-(Z + 1)))‖) ≤ δ)
    (hB : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ +
      (‖freeH1 ν a (N.z - N.μ - a) (N.xx (-(Z + 1))) /
        freeH ν a (N.z - N.μ - a) (N.xx (-(Z + 1)))‖ + δ + a / ν) / N.P) ≤ 1 / 2)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) (hy0 : 0 ≤ N.xx η)
    {k : ℕ} (hk : N.P ≤ (k : ℝ) + 1) :
    ‖conjRep ha (Φ N.z (deltaLp ha hy0 k)) (N.xx η)‖ ≤
      24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
  have hν0 : 0 < ν := by linarith
  have hP := N.hP
  have hZ := hc.Z_pos
  have hxc2 := low_cut_xx_ge hc
  have hb : 0 ≤ N.xx (-(Z + 1)) := by linarith
  have hCtr := N.Ctr_pos
  set y := N.xx η with hyd
  set xc := N.xx (-(Z + 1)) with hxcd
  set x₁ := N.xx (-Z) with hx₁d
  have hxc_lt : xc < x₁ := by
    simp only [hxcd, hx₁d, LowNative.xx]
    have := div_lt_div_of_pos_right (show -(Z + 1) - N.c₀ < -Z - N.c₀ by linarith) hP
    linarith
  have hx₁y : x₁ ≤ y := N.xx_mono hη.1
  set d := deltaLp ha hy0 k with hdd
  set u : ouDomain ha := ⟨Φ N.z d, HΦ.mem _ hzΦ d⟩ with hud
  have heq : N.z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = d := HΦ.right _ hzΦ d
  have heq' : N.z • (u : 𝓗) - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = d := heq
  set G₀ : ℝ → ℂ := deltaFn a y k with hG₀d
  have hG : (d : ℝ → ℂ) =ᵐ[ouMeasure a] G₀ := deltaLp_ae ha hy0 k
  have hG₀m : Measurable G₀ := measurable_deltaFn a y k
  have hG₀0 : ∀ x ∈ Ico 0 x₁, G₀ x = 0 := fun x hx => by
    simp only [hG₀d, deltaFn]
    exact Set.indicator_of_notMem (fun h => by linarith [h.1, hx.2, hx₁y]) _
  -- Approximate cold Robin condition at `x_c`
  set Hν := freeH1 ν a (N.z - N.μ - a) xc / freeH ν a (N.z - N.μ - a) xc with hHνd
  have hrob0 := fuel_cold_robin_loc ha hν1 hν2 hVm hVc hEc u heq hG hb hxc1 hxc_lt
    hG₀0 (fun x _ => hE0 x) hEε hL hH hA
  have hrob : ‖ouRepD ha (u : 𝓗) xc - Hν * ouRep ha (u : 𝓗) xc‖ ≤
      δ * ‖ouRep ha (u : 𝓗) xc‖ :=
    hrob0.trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  -- Apply `low_green_solution` for any `η' ∈ [-(Z + 1), Z + 1]`
  have hqV : ∀ t, -(Z + 1) ≤ t → N.q t = (N.μ - Vm.f (N.xx t)) / (ν * N.P ^ 2) := by
    intro t ht; rw [hq t ht, hVm]; ring_nf
  have hG2 : MemLp G₀ 2 (ouMeasure a) := (Lp.memLp d).ae_eq hG
  set R := lowWEta ha ν N (u : 𝓗) with hRd
  set DR := lowDEta ha ν N (u : 𝓗) with hDRd
  set s := lowFEta a ν N G₀ with hsd
  have hR2 := low_memLp_wEta (N := N) (Z := Z + 1) ha hν0 hν2 Vm.bound hqV u hb
  have hDR2 := low_memLp_dEta (N := N) (Z := Z + 1) ha hν0 hν2 u hb
  have hs2 := low_memLp_fEta (N := N) (Z := Z + 1) ha hν0 hν2 hG₀m hG2 hb
  have hfl := fun t (ht : -(Z + 1) ≤ t) => low_dEta_flux N ha hν1 hν2 Vm.f Vm.meas Vm.K0
    Vm.bound hNa hNν hqV hb u heq' hG ht
  have hβ : 0 ≤ gβ a ν := by unfold gβ; positivity
  obtain ⟨θ', hθ', hθn⟩ := low_robin_theta (N := N) ha (u : 𝓗) hδ0 hrob hb hβ
  have hzero : MemLp (fun t => (N.W t - N.W t) * R t) 2 (N.robin (Z + 1)).μ₁ := by
    have e : (fun t => (N.W t - N.W t) * R t) = fun _ => (0 : ℂ) := by
      funext t; rw [sub_self, zero_mul]
    rw [e]; exact MemLp.zero
  have hconjc : conjRep ha (u : 𝓗) xc = (Real.exp (N.b₀ * xc ^ 2) : ℂ) * R (-(Z + 1)) :=
    low_conjRep_eq ha hNa hNν (u : 𝓗) (-(Z + 1))
  -- Robin mismatch bound
  have hIV : ‖N.θc - θ'‖ ≤ ‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl (hθn.trans ?_))
    refine div_le_div_of_nonneg_right ?_ hP.le
    have hx2 : xc ≤ 2 := N.xx_le_two (by linarith [hc.ZH] : -(Z + 1) ≤ N.H)
    have : 2 * gβ a ν * xc ≤ a / ν := by
      unfold gβ
      rw [show 2 * (a / (4 * ν)) * xc = a / ν * (xc / 2) by field_simp; ring]
      have h0 : 0 ≤ a / ν := by positivity
      nlinarith
    linarith
  -- Support of `s`: `N.xx t ∈ Ioc y (y + 1/(k+1)) ↔ t ∈ Ioc η (η + P/(k+1))`
  set S_t : Set ℝ := Ioc η (η + N.P / ((k : ℝ) + 1)) with hStd
  have hmem_iff : ∀ t : ℝ, N.xx t ∈ Ioc y (y + 1 / ((k : ℝ) + 1)) ↔ t ∈ S_t := by
    intro t
    have hdx : N.xx t - y = (t - η) / N.P := by
      rw [hyd]; unfold LowNative.xx; ring
    simp only [hStd, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      have h1' : 0 < (t - η) / N.P := by linarith
      have h2' : (t - η) / N.P ≤ 1 / ((k : ℝ) + 1) := by linarith
      rw [div_pos_iff_of_pos_right hP] at h1'
      rw [div_le_iff₀ hP] at h2'
      refine ⟨by linarith, ?_⟩
      have : 1 / ((k : ℝ) + 1) * N.P = N.P / ((k : ℝ) + 1) := by ring
      linarith
    · intro ⟨h1, h2⟩
      have h1' : 0 < (t - η) / N.P := div_pos (by linarith) hP
      have h2' : (t - η) / N.P ≤ 1 / ((k : ℝ) + 1) := by
        rw [div_le_iff₀ hP]
        have : 1 / ((k : ℝ) + 1) * N.P = N.P / ((k : ℝ) + 1) := by ring
        linarith
      exact ⟨by linarith, by linarith⟩
  have hS_sub : S_t ⊆ Icc (-(Z + 1)) (Z + 1) := by
    intro t ht
    have hstep : N.P / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk
    exact ⟨by linarith [ht.1, hη.1], by linarith [ht.2, hη.2]⟩
  have hS_sub_Ioi : S_t ⊆ Ioi (-(Z + 1)) := fun t ht => by
    have : -(Z + 1) < η := by linarith [hη.1]
    exact lt_trans this ht.1
  -- Pointwise row bound for any `η' ∈ [-(Z + 1), Z + 1]`
  have hrow_at : ∀ η' ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (u : 𝓗) (N.xx η')‖ ≤
        12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) +
          12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) *
            ‖conjRep ha (u : 𝓗) xc‖ := by
    intro η' hη'
    have hid := low_green_solution N (R := R) (DR := DR) (Wc := N.W) (s := s) (θ' := θ') hR2 hDR2
      (fun t ht => low_wEta_ftc ha u hb ht) (fun t ht => (hfl t ht).2) (fun t ht => (hfl t ht).1)
      hθ' hs2 hzero hη'.1
    have hI0 : ∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * ((N.W t - N.W t) * R t) = 0 := by
      simp only [sub_self, zero_mul, mul_zero, integral_zero]
    rw [hI0, zero_add] at hid
    have hRη' : R η' = (∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t) +
        (N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1)) := by
      rw [← hid]; ring
    have hconj : conjRep ha (u : 𝓗) (N.xx η') = (Real.exp (N.b₀ * N.xx η' ^ 2) : ℂ) * R η' :=
      low_conjRep_eq ha hNa hNν (u : 𝓗) η'
    set eη' := Real.exp (N.b₀ * N.xx η' ^ 2) with heη'
    have heη'0 : 0 < eη' := Real.exp_pos _
    -- Bound the source integral on `S_t`
    have hsrc_eq : ∀ t, N.green (Z + 1) η' t * s t =
        S_t.indicator (fun t => N.green (Z + 1) η' t * s t) t := by
      intro t
      by_cases ht : t ∈ S_t
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have hnot : N.xx t ∉ Ioc y (y + 1 / ((k : ℝ) + 1)) := mt (hmem_iff t).mp ht
        simp only [hsd, lowFEta, hG₀d, deltaFn, Set.indicator_of_notMem hnot, mul_zero, zero_div]
    have hInt_eq : ∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t =
        ∫ t in S_t, N.green (Z + 1) η' t * s t := by
      conv_lhs => rw [show (fun t => N.green (Z + 1) η' t * s t) =
          S_t.indicator (fun t => N.green (Z + 1) η' t * s t) from funext hsrc_eq]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hS_sub_Ioi]
    have hcore_pt : ∀ t ∈ S_t, ‖N.green (Z + 1) η' t‖ ≤ 12 * N.Ctr * (Z + 1) := by
      intro t ht
      have htI := hS_sub ht
      have hG := low_native_core hc hη'.1 (hη'.2.trans hc.ZH) htI.1 (htI.2.trans hc.ZH)
      have hl1 := hc.ell_le hη'.1
      have hl2 := hc.ell_le htI.1
      have hl0 : 0 ≤ ell0 N.h η' := by unfold ell0; have := le_max_right (N.h - η') 0; linarith
      have hl0' : 0 ≤ ell0 N.h t := by unfold ell0; have := le_max_right (N.h - t) 0; linarith
      calc ‖N.green (Z + 1) η' t‖
          ≤ 6 * N.Ctr * √(ell0 N.h η' * ell0 N.h t) := hG
        _ ≤ 6 * N.Ctr * √((2 * (Z + 1)) * (2 * (Z + 1))) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul hl1 hl2 hl0' (by linarith))) (by positivity)
        _ = 6 * N.Ctr * (2 * (Z + 1)) := by rw [Real.sqrt_mul_self (by linarith)]
        _ = 12 * N.Ctr * (Z + 1) := by ring
    have hpt_S : ∀ t ∈ S_t, eη' * ‖N.green (Z + 1) η' t * s t‖ ≤
        Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by
      intro t ht
      have htI := hS_sub ht
      have htx : N.xx t ∈ Ioc y (y + 1 / ((k : ℝ) + 1)) := (hmem_iff t).mpr ht
      have hs_norm : ‖s t‖ = Real.exp (-(N.b₀ * N.xx t ^ 2)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by
        rw [hsd, low_norm_fEta hν0 G₀ t]
        simp only [hG₀d, deltaFn, Set.indicator_of_mem htx, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * Real.exp (a * N.xx t ^ 2 / 4))]
        have hexp : Real.exp (-(gβ a ν * N.xx t ^ 2)) * Real.exp (a * N.xx t ^ 2 / 4) =
            Real.exp (-(N.b₀ * N.xx t ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          unfold gβ LowNative.b₀
          rw [hNa, hNν]
          field_simp; ring
        calc Real.exp (-(gβ a ν * N.xx t ^ 2)) * (((k : ℝ) + 1) * Real.exp (a * N.xx t ^ 2 / 4)) /
              (ν * N.P ^ 2)
            = (Real.exp (-(gβ a ν * N.xx t ^ 2)) * Real.exp (a * N.xx t ^ 2 / 4)) *
                (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by ring
          _ = Real.exp (-(N.b₀ * N.xx t ^ 2)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by rw [hexp]
      have hg := low_gauge_exp_le hc haZ hη' htI.1
      have hG := hcore_pt t ht
      rw [norm_mul, hs_norm]
      have heprod : eη' * Real.exp (-(N.b₀ * N.xx t ^ 2)) =
          Real.exp (N.b₀ * (N.xx η' ^ 2 - N.xx t ^ 2)) := by
        rw [heη', ← Real.exp_add]; congr 1; ring
      calc eη' * (‖N.green (Z + 1) η' t‖ *
              (Real.exp (-(N.b₀ * N.xx t ^ 2)) * (((k : ℝ) + 1) / (ν * N.P ^ 2))))
          = (eη' * Real.exp (-(N.b₀ * N.xx t ^ 2))) * ‖N.green (Z + 1) η' t‖ *
              (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by ring
        _ = Real.exp (N.b₀ * (N.xx η' ^ 2 - N.xx t ^ 2)) * ‖N.green (Z + 1) η' t‖ *
              (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by rw [heprod]
        _ ≤ Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (((k : ℝ) + 1) / (ν * N.P ^ 2)) := by gcongr
    have hrow_Lp := memLp_kernel_row (N.prob (Z + 1)) hη'.1
    have hgs_int : IntegrableOn (fun t => N.green (Z + 1) η' t * s t) S_t :=
      IntegrableOn.mono_set (hrow_Lp.integrable_mul hs2) hS_sub_Ioi
    have hI : eη' * ‖∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t‖ ≤
        12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
      rw [hInt_eq]
      have h1 : eη' * ‖∫ t in S_t, N.green (Z + 1) η' t * s t‖ ≤
          ∫ t in S_t, eη' * ‖N.green (Z + 1) η' t * s t‖ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) heη'0.le
      have h2 := setIntegral_mono_on (hgs_int.norm.const_mul eη')
        (integrableOn_const (by simp [hStd, Real.volume_Ioc])) measurableSet_Ioc hpt_S
      rw [setIntegral_const, hStd, Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (by positivity)),
        add_sub_cancel_left, smul_eq_mul] at h2
      have hk0 : ((k : ℝ) + 1) ≠ 0 := (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
      have heq_rhs : N.P / ((k : ℝ) + 1) *
          (Real.exp 1 * (12 * N.Ctr * (Z + 1)) * (((k : ℝ) + 1) / (ν * N.P ^ 2))) =
          12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by
        field_simp
      linarith
    -- Boundary term (identical to `LowLocal2.lean`)
    have hII : eη' * ‖R (-(Z + 1))‖ ≤ Real.exp 1 * ‖conjRep ha (u : 𝓗) xc‖ := by
      rw [hconjc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hg := low_gauge_exp_le hc haZ hη' le_rfl
      have e : eη' * ‖R (-(Z + 1))‖ = Real.exp (N.b₀ * (N.xx η' ^ 2 - xc ^ 2)) *
          (Real.exp (N.b₀ * xc ^ 2) * ‖R (-(Z + 1))‖) := by
        rw [heη', ← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    have hIII : ‖N.green (Z + 1) η' (-(Z + 1))‖ ≤ 12 * N.Ctr * (Z + 1) := by
      have h := low_native_core hc hη'.1 (hη'.2.trans hc.ZH) le_rfl (by linarith [hc.ZH])
      have hl1 := hc.ell_le hη'.1
      have hl2 := hc.ell_le (le_refl (-(Z + 1)))
      have hl0 : 0 ≤ ell0 N.h η' := by unfold ell0; have := le_max_right (N.h - η') 0; linarith
      have hl0' : 0 ≤ ell0 N.h (-(Z + 1)) := by
        unfold ell0; have := le_max_right (N.h - -(Z + 1)) 0; linarith
      calc ‖N.green (Z + 1) η' (-(Z + 1))‖
          ≤ 6 * N.Ctr * √(ell0 N.h η' * ell0 N.h (-(Z + 1))) := h
        _ ≤ 6 * N.Ctr * √((2 * (Z + 1)) * (2 * (Z + 1))) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul hl1 hl2 hl0' (by linarith))) (by positivity)
        _ = 6 * N.Ctr * (2 * (Z + 1)) := by rw [Real.sqrt_mul_self (by linarith)]
        _ = 12 * N.Ctr * (Z + 1) := by ring
    rw [hconj, hRη', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heη'0]
    calc eη' * ‖(∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t) +
            (N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖
        ≤ eη' * ‖∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t‖ +
            ‖N.θc - θ'‖ * (eη' * ‖R (-(Z + 1))‖) * ‖N.green (Z + 1) η' (-(Z + 1))‖ := by
          have hBm : ‖(N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖ =
              ‖N.θc - θ'‖ * ‖R (-(Z + 1))‖ * ‖N.green (Z + 1) η' (-(Z + 1))‖ := by
            rw [norm_mul, norm_mul]
          calc eη' * ‖(∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t) +
                (N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖
              ≤ eη' * (‖∫ t in Ioi (-(Z + 1)), N.green (Z + 1) η' t * s t‖ +
                  ‖(N.θc - θ') * R (-(Z + 1)) * N.green (Z + 1) η' (-(Z + 1))‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) heη'0.le
            _ = _ := by rw [hBm]; ring
      _ ≤ 12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) +
            (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) *
              (Real.exp 1 * ‖conjRep ha (u : 𝓗) xc‖) * (12 * N.Ctr * (Z + 1)) :=
          add_le_add hI (mul_le_mul (mul_le_mul hIV hII (by positivity) (by positivity)) hIII
            (norm_nonneg _) (by positivity))
      _ = _ := by ring
  -- Absorb the Robin mismatch at `-(Z + 1)` and apply at `η`
  set A := 12 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) with hAd
  have hX := le_two_of_le_add_mul (norm_nonneg _) hB (hrow_at (-(Z + 1)) ⟨le_rfl, by linarith⟩)
  rw [← hxcd] at hX
  have hfinal := hrow_at η ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hB0 : 0 ≤ 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) := by
    positivity
  have h2A : 2 * A = 24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P) := by rw [hAd]; ring
  show ‖conjRep ha (u : 𝓗) (N.xx η)‖ ≤ 24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * N.P)
  have hA0 : 0 ≤ A := by rw [hAd]; positivity
  nlinarith only [hfinal, hX, hB, hB0, hA0, h2A]

set_option maxHeartbeats 4000000 in
/-- **Step E3: Window diagonal bound** for a coupled profile at a point:
for `η ∈ [-Z, Z]` and `y = xof Ps innerC0 η`,
`‖conjRep ha j y‖ ≤ 2016 * e * (Z + 1) / Ps`. -/
theorem window_diag_bound (Pr : CoupledProfile) {ν Ps Z ε M₀ : ℝ} (ha : 0 < a)
    (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hPEc : Continuous Pr.E) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzs : ‖z‖ ≤ a / 32)
    (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hεA : ε * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) ≤ 1 / 4)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) {j : 𝓗} (hjf : j ∈ formDomain ha)
    (hj : ∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) (xof Ps innerC0 η) =
      inner ℂ j g) :
    ‖conjRep ha j (xof Ps innerC0 η)‖ ≤ 2016 * Real.exp 1 * (Z + 1) / Ps := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hc₀1, hc₀2⟩ := innerC0_bounds
  set N := burnlowNative (a := a) Pr (Z := Z) z ha400 hν1 hν2 hμ0 hμ1 hzs hPs hZP hhot with hNd
  have hxx : N.xx = xof Ps innerC0 := rfl
  have hCtr : N.Ctr = 42 := by show 6 + 4 / (1 / 9 : ℝ) = 42; norm_num
  have hc : N.Cut (Z + 1) := by
    refine ⟨?_, ?_⟩
    · show |(20 : ℝ)| + 2 < Z + 1; rw [abs_of_pos (by norm_num)]; linarith
    · show Z + 1 + |innerC0| ≤ Ps / 2; linarith
  have hq : ∀ t, -(Z + 1) ≤ t → N.q t = Pr.E (N.xx t) / (ν * N.P ^ 2) := by
    intro t ht
    show Pr.E (xof Ps innerC0 t) / (ν * Ps ^ 2) + a ^ 2 / Ps ^ 2 * lowRamp (Z + 2) t = _
    rw [lowRamp_zero (by linarith), mul_zero, add_zero]; rfl
  set xc := xof Ps innerC0 (-(Z + 1)) with hxcd
  have hxc_lt : xc < xof Ps innerC0 (-Z) := by
    simp only [hxcd, xof]
    have := div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs
    linarith
  have hxc0 : 0 ≤ xc := by
    simp only [hxcd, xof]
    have : -(1 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs]; have := le_abs_self innerC0; linarith
    linarith
  have hxc1 : xc ≤ 1 := by
    simp only [hxcd, xof]
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hPs.le
    linarith
  have hy0 : 0 ≤ N.xx η := hxc0.trans (N.xx_mono (by linarith [hη.1]))
  set Hν := freeH1 ν a (z - Pr.μ - a) xc / freeH ν a (z - Pr.μ - a) xc with hHνd
  have hHν : ‖Hν‖ ≤ M₀ + 2 * a := by
    rw [hHνd, freeH1_div_freeH hν0 hser]
    refine (norm_add_le _ _).trans (add_le_add hev ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ hν0]; nlinarith
  have hH : freeH ν a (z - Pr.μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hR1 : 1 ≤ Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 8 + 6 * a by linarith); nlinarith
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  set L := a / 32 + 1 with hLd
  have hL : ‖z - (Pr.μ : ℂ)‖ ≤ L := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith
  set X := ν⁻¹ * ε * xc * Real.exp (2 * (1 + 2 * (a + L + ε))) * (1 + ‖Hν‖) *
    Real.exp (a * xc ^ 2 / (2 * ν)) with hXd
  have hX : X ≤ 1 / 2 := by
    have e1 : Real.exp (2 * (1 + 2 * (a + L + ε))) ≤ Real.exp (7 + 5 * a) :=
      Real.exp_le_exp.mpr (by rw [hLd]; nlinarith)
    have e2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ (by positivity)]
      have : xc ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have hR : 1 + ‖Hν‖ ≤ 1 + M₀ + 2 * a := by linarith
    calc X ≤ 2 * ε * 1 * Real.exp (7 + 5 * a) * (1 + M₀ + 2 * a) * Real.exp a := by
          rw [hXd]; gcongr
      _ = 2 * Real.exp (-1) * (ε * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a)) := by
          have e : Real.exp (8 + 6 * a) = Real.exp (7 + 5 * a) * Real.exp a * Real.exp 1 := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [e, Real.exp_neg]; have := Real.exp_pos 1; field_simp
      _ ≤ 2 * Real.exp (-1) * (1 / 4) := by gcongr
      _ ≤ 1 / 2 := by
          have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num); linarith
  set δ := 1 + M₀ + 2 * a with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : 2 * X * (1 + ‖Hν‖) ≤ δ := by
    have : 2 * X ≤ 1 := by linarith
    have hR0 : 0 ≤ 1 + ‖Hν‖ := by positivity
    nlinarith
  have hB : 12 * Real.exp 1 * N.Ctr * (Z + 1) * (‖N.θc‖ + (‖Hν‖ + δ + a / ν) / N.P) ≤ 1 / 2 := by
    rw [hCtr]
    have hθ : ‖N.θc‖ = a / (4 * Ps) := by
      show ‖((a / (4 * Ps) : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hNP : N.P = Ps := rfl
    rw [hθ, hNP]
    have haν : a / ν ≤ 2 * a := by rw [div_le_iff₀ hν0]; nlinarith
    have hin : a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps ≤ (2 * M₀ + 7 * a + 2) / Ps := by
      have hnum : a / 4 + (‖Hν‖ + δ + a / ν) ≤ 2 * M₀ + 7 * a + 2 := by rw [hδd]; linarith
      have e : a / (4 * Ps) = a / 4 / Ps := by rw [div_div]
      rw [e, ← add_div]
      exact div_le_div_of_nonneg_right hnum hPs.le
    have he : Real.exp 1 ≤ 2.72 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hZ1 : 0 ≤ Z + 1 := by linarith
    calc 12 * Real.exp 1 * 42 * (Z + 1) * (a / (4 * Ps) + (‖Hν‖ + δ + a / ν) / Ps)
        ≤ 12 * 2.72 * 42 * (Z + 1) * ((2 * M₀ + 7 * a + 2) / Ps) := by gcongr
      _ = 12 * 2.72 * 42 / 3000 * (3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) / Ps) := by field_simp
      _ ≤ 12 * 2.72 * 42 / 3000 * 1 := by gcongr; rw [div_le_one hPs]; exact hPbig
      _ ≤ 1 / 2 := by norm_num
  -- Pass to the limit `k → ∞` in `delta_local_bound`
  have htend := (column_delta_tendsto ha hν1 hν2 Pr HΦ hzΦ hy0 hjf hj).2.1
  have hev_bd : ∀ᶠ k : ℕ in atTop,
      ‖conjRep ha (Φ z (deltaLp ha hy0 k)) (N.xx η)‖ ≤
        24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * Ps) := by
    obtain ⟨K, hK⟩ := exists_nat_ge Ps
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have hkP : N.P ≤ (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      show Ps ≤ (k : ℝ) + 1; linarith
    exact delta_local_bound N ha hν1 hν2 rfl rfl (Vm := Pr.Vm) (E := Pr.E) (fun _ => rfl)
      (continuous_const.sub hPEc) hPEc Pr.hE0 HΦ hzΦ hc haZ hq hxc1
      (fun x hx => hcold x ⟨hx.1, hx.2.trans hxc_lt.le⟩) hL hH hX hδ0 hδ hB hη hy0 hkP
  have hlim : ‖conjRep ha j (N.xx η)‖ ≤ 24 * Real.exp 1 * N.Ctr * (Z + 1) / (ν * Ps) :=
    le_of_tendsto (htend.norm) hev_bd
  refine hlim.trans ?_
  rw [hCtr]
  have hZ1 : 0 ≤ Z + 1 := by linarith
  have e : 24 * Real.exp 1 * 42 * (Z + 1) / (ν * Ps) ≤ 2016 * Real.exp 1 * (Z + 1) / Ps := by
    rw [div_le_div_iff₀ (by positivity) hPs]
    have : 0 ≤ Real.exp 1 * (Z + 1) * Ps := by positivity
    nlinarith
  exact e

end WindowDiag

/-! ### Step E4 / Q2.A: Weighted Hilbert–Schmidt and Dirichlet bounds at a point -/

section AtAPoint

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Task Q2.A (`burnlow_renergy_at`)**: at a point `z ∈ nonEig` with `‖z‖ ≤ a/32`, under the
window/cold hypotheses of `burnlow_local_split_at`, a column representation with global diagonal
bound `Cglob`, the `Φ_z√r` Hilbert–Schmidt bound `N₀ / √Ps`, the total reaction mass `Rtot * Ps`,
and the tail reaction mass `Rtail`, the three weighted energy bounds of `burnlowv4:renergy` hold
explicitly with
`E_tot = 2016 e (Z + 1) Rtot + Cglob Rtail + (|z.re| + (1 - ν)a/2 + Pr.μ) (N₀² / Ps)`:
1. `IsHS b (Φ z ∘L Sr) ∧ hsNorm b (Φ z ∘L Sr) ≤ N₀ / √Ps`;
2. `IsHS b (SE ∘L Φ z ∘L Sr) ∧ hsNorm b (SE ∘L Φ z ∘L Sr) ≤ √E_tot`;
3. `Summable (fun n => formNormSq ha (Φ z (Sr (b n)))) ∧ ∑' n, formNormSq ha (Φ z (Sr (b n))) ≤ 2 E_tot`. -/
theorem burnlow_renergy_at (Pr : CoupledProfile) {ν Ps Z ε M₀ Cglob N₀ Rtot Rtail : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPEc : Continuous Pr.E) {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm) (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm)) (hzs : ‖z‖ ≤ a / 32)
    (hPs : 0 < Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hM₀ : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hεA : ε * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) ≤ 1 / 4)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    (hCglob : 0 ≤ Cglob)
    (hcol : ∀ y, 0 ≤ y → ∃ j : 𝓗, j ∈ formDomain ha ∧
      (∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y = inner ℂ j g) ∧
      ‖conjRep ha j y‖ ≤ Cglob)
    (_hN₀ : 0 ≤ N₀)
    (hHS0 : BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ≤ N₀ / Real.sqrt Ps)
    (hRtot0 : 0 ≤ Rtot) (hRtail0 : 0 ≤ Rtail)
    (hRi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2) (Ioi 0))
    (hRtot : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ Rtot * Ps)
    (hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z,
      (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ Rtail) :
    let E_tot := 2016 * Real.exp 1 * (Z + 1) * Rtot + Cglob * Rtail +
        (|z.re| + (1 - ν) * a / 2 + Pr.μ) * (N₀ ^ 2 / Ps)
    (BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ≤ N₀ / Real.sqrt Ps) ∧
    (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ≤
        Real.sqrt E_tot) ∧
    (Summable (fun n => formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)
        (hermiteBasis ha n)))) ∧
      ∑' n, formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)
        (hermiteBasis ha n))) ≤ 2 * E_tot) := by
  intro E_tot
  have hν0 : 0 < ν := by linarith
  set Sr := Pr.Sr hν0 with hSrd
  set b := hermiteBasis ha with hbd
  set A := (Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hAd
  set B := ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hBd
  set C0 := |z.re| + (1 - ν) * a / 2 + Pr.μ with hC0d
  have hC0 : 0 ≤ C0 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hEtot0 : 0 ≤ E_tot := by
    have hZ1 : 0 ≤ Z + 1 := by linarith
    positivity
  -- Extract column representers `j y` for `y ≥ 0`
  choose! j hjf hjg hjglob using hcol
  have hΦm : ∀ g, Φ z g ∈ ouDomain ha := fun g => HΦ.mem z hzΦ g
  have hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, (adjoint_resolvent_form_bound ha hν1 hν2 Pr HΦ hzΦ g).1⟩
  -- Step E2 identities
  have hbase_id := hs_base_eq_lintegral_columns ha (Φ z) Sr hΦadj j hjg
  obtain ⟨hSE_meas, hSE_id⟩ := hs_mult_eq_lintegral_columns ha (Φ z) Pr.SE Sr hΦadj j hjg
  have hD_id := tsum_formNormSq_eq_lintegral_columns ha (Φ z) Sr hΦm hΦadj j hjf hjg
  -- Step E3: piecewise-constant diagonal upper bound `D_bd` on `Ioi 0`
  set p := xof Ps innerC0 (-Z) with hpd
  set q := xof Ps innerC0 Z with hqd
  set D_win := 2016 * Real.exp 1 * (Z + 1) with hDwind
  have hDwin0 : 0 ≤ D_win := by
    have : 0 ≤ Z + 1 := by linarith
    positivity
  set D_bd : ℝ → ℝ := fun y => if y ∈ Ioo p q then D_win / Ps else Cglob with hDbdd
  have hDbd_nonneg : ∀ y, 0 ≤ D_bd y := fun y => by
    simp only [hDbdd]; split_ifs <;> positivity
  have hDbd_meas : Measurable D_bd := by
    unfold D_bd; exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hdiag_le : ∀ y ∈ Ioi (0 : ℝ), ‖conjRep ha (j y) y‖ ≤ D_bd y := by
    intro y hy
    simp only [hDbdd]
    by_cases hyw : y ∈ Ioo p q
    · simp only [hyw, ↓reduceIte]
      set η := innerC0 + Ps * (y - 1) with hηd
      have hxy : xof Ps innerC0 η = y := by
        simp only [hηd, xof]; field_simp; ring
      have hηI : η ∈ Icc (-Z) Z := by
        have h1 : -Z ≤ η := by
          have : p ≤ xof Ps innerC0 η := by rw [hxy]; exact hyw.1.le
          simp only [hpd, xof] at this
          have := (div_le_div_iff_of_pos_right hPs).mp
            (by linarith : (-Z - innerC0) / Ps ≤ (η - innerC0) / Ps)
          linarith
        have h2 : η ≤ Z := by
          have : xof Ps innerC0 η ≤ q := by rw [hxy]; exact hyw.2.le
          simp only [hqd, xof] at this
          have := (div_le_div_iff_of_pos_right hPs).mp
            (by linarith : (η - innerC0) / Ps ≤ (Z - innerC0) / Ps)
          linarith
        exact ⟨h1, h2⟩
      have hj' : ∀ g : 𝓗, conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) (xof Ps innerC0 η) =
          inner ℂ (j y) g := by rw [hxy]; exact hjg y (le_of_lt hy)
      have hbd := window_diag_bound Pr ha ha400 hν1 hν2 hμ0 hμ1 hPEc HΦ hzΦ hzs hPs hZ hZP haZ
        hhot hε0 hcold hM₀ hser hev hεA hPbig hηI (hjf y (le_of_lt hy)) hj'
      rw [hxy] at hbd
      exact hbd
    · simp only [hyw, ↓reduceIte]
      exact hjglob y (le_of_lt hy)
  -- Integral of `r(y) * D_bd y` over `Ioi 0`
  have hD_int_le : ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤
      ENNReal.ofReal (D_win * Rtot + Cglob * Rtail) := by
    have hsplit : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet Ps innerC0 Z) ∪ Ioo p q := by
      ext x
      simp only [mem_Ioi, mem_union, mem_inter_iff, tailSet, mem_Iic, mem_Ici, mem_Ioo]
      constructor
      · intro hx
        by_cases h1 : x ≤ p
        · exact Or.inl ⟨hx, Or.inl h1⟩
        · by_cases h2 : q ≤ x
          · exact Or.inl ⟨hx, Or.inr h2⟩
          · exact Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
      · rintro (⟨hx, -⟩ | ⟨h1, -⟩)
        · exact hx
        · have hp0 : 0 < p := by
            simp only [hpd, xof]
            have : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
              rw [le_div_iff₀ hPs]; linarith [le_abs_self innerC0]
            linarith
          linarith
    have hdisj : Disjoint (Ioi 0 ∩ tailSet Ps innerC0 Z) (Ioo p q) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, hxt⟩ ⟨h1, h2⟩
      rcases hxt with h | h
      · exact absurd h (not_le.mpr h1)
      · exact absurd h (not_le.mpr h2)
    rw [hsplit, lintegral_union measurableSet_Ioo hdisj]
    have hT1 : ∫⁻ y in Ioi 0 ∩ tailSet Ps innerC0 Z, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤
        ENNReal.ofReal (Cglob * Rtail) := by
      have hpt : ∀ y ∈ Ioi 0 ∩ tailSet Ps innerC0 Z,
          ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤ ENNReal.ofReal (Cglob * Sr.f y ^ 2) := by
        intro y hy
        have hnot : y ∉ Ioo p q := fun h => Set.disjoint_left.mp hdisj hy h
        simp only [hDbdd, hnot, ↓reduceIte]
        rw [mul_comm]
      have htm : MeasurableSet (Ioi 0 ∩ tailSet Ps innerC0 Z) :=
        measurableSet_Ioi.inter (measurableSet_Iic.union measurableSet_Ici)
      refine (setLIntegral_mono' htm hpt).trans ?_
      have hint_t : IntegrableOn (fun y => Cglob * Sr.f y ^ 2) (Ioi 0 ∩ tailSet Ps innerC0 Z) :=
        (hRi.mono_set inter_subset_left).const_mul Cglob
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => by positivity),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRtail hCglob)
    have hT2 : ∫⁻ y in Ioo p q, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤
        ENNReal.ofReal (D_win * Rtot) := by
      have hpt : ∀ y ∈ Ioo p q,
          ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) ≤ ENNReal.ofReal (D_win / Ps * Sr.f y ^ 2) := by
        intro y hy
        simp only [hDbdd, hy, ↓reduceIte]
        rw [mul_comm]
      have hsub : Ioo p q ⊆ Ioi 0 := by rw [hsplit]; exact subset_union_right
      refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
      refine (lintegral_mono_set hsub).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul (D_win / Ps))
        (ae_of_all _ fun _ => by positivity), integral_const_mul]
      apply ENNReal.ofReal_le_ofReal
      calc D_win / Ps * ∫ x in Ioi 0, Sr.f x ^ 2
          ≤ D_win / Ps * (Rtot * Ps) := mul_le_mul_of_nonneg_left hRtot (by positivity)
        _ = D_win * Rtot := by field_simp
    calc (∫⁻ y in Ioi 0 ∩ tailSet Ps innerC0 Z, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y)) +
            ∫⁻ y in Ioo p q, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y)
        ≤ ENNReal.ofReal (Cglob * Rtail) + ENNReal.ofReal (D_win * Rtot) := add_le_add hT1 hT2
      _ = ENNReal.ofReal (D_win * Rtot + Cglob * Rtail) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  -- Bound the base term `∫⁻ y, ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) ≤ ofReal (N₀² / Ps)`
  have hbase_le : ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) ≤
      ENNReal.ofReal (N₀ ^ 2 / Ps) := by
    rw [← hbase_id, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hHS0.1]
    apply ENNReal.ofReal_le_ofReal
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hHS0.2 2
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _), div_pow, Real.sq_sqrt hPs.le] at h1
    exact h1
  -- Master `ℝ≥0∞` inequality combining E1 + E2 + E3
  have hmaster :
      ENNReal.ofReal ν * (∑' n, ENNReal.ofReal (formNormSq ha (Φ z ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n))))) +
        ∑' n, ENNReal.ofReal (‖B (b n)‖ ^ 2) ≤ ENNReal.ofReal E_tot := by
    rw [hD_id, hSE_id, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hlhs : (∫⁻ y in Ioi 0, ENNReal.ofReal ν * ENNReal.ofReal (Sr.f y ^ 2 * formNormSq ha (j y))) +
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2) =
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * (ν * formNormSq ha (j y) +
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2)) := by
      rw [← lintegral_add_right' _ hSE_meas]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul hν0.le, ← ENNReal.ofReal_add (by
        have := formNormSq_nonneg' ha (j y); positivity) (by positivity)]
      congr 1; ring
    rw [hlhs]
    have hE1_pt : ∀ y ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Sr.f y ^ 2 * (ν * formNormSq ha (j y) +
          ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2)) ≤
        ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) +
          ENNReal.ofReal C0 * ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) := by
      intro y hy
      have hE1 := point_source_energy ha hν1 hν2 Pr HΦ hzΦ (le_of_lt hy)
        (hjf y (le_of_lt hy)) (hjg y (le_of_lt hy))
      have hre : (conjRep ha (j y) y).re ≤ D_bd y :=
        (Complex.re_le_norm _).trans (hdiag_le y hy)
      rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by
        have := hDbd_nonneg y; positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hr0 : 0 ≤ Sr.f y ^ 2 := sq_nonneg _
      have : ν * formNormSq ha (j y) + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2 ≤
          D_bd y + C0 * ‖j y‖ ^ 2 := by rw [hC0d]; linarith
      calc Sr.f y ^ 2 * (ν * formNormSq ha (j y) + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2)
          ≤ Sr.f y ^ 2 * (D_bd y + C0 * ‖j y‖ ^ 2) := mul_le_mul_of_nonneg_left this hr0
        _ = Sr.f y ^ 2 * D_bd y + C0 * (Sr.f y ^ 2 * ‖j y‖ ^ 2) := by ring
    have hDbd_aem : AEMeasurable (fun y => ENNReal.ofReal (Sr.f y ^ 2 * D_bd y))
        (volume.restrict (Ioi 0)) :=
      ((Sr.meas.pow_const 2).mul hDbd_meas).ennreal_ofReal.aemeasurable
    calc ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * (ν * formNormSq ha (j y) +
            ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (j y)‖ ^ 2))
        ≤ ∫⁻ y in Ioi 0, (ENNReal.ofReal (Sr.f y ^ 2 * D_bd y) +
            ENNReal.ofReal C0 * ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioi hE1_pt
      _ = (∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * D_bd y)) +
            ENNReal.ofReal C0 * ∫⁻ y in Ioi 0, ENNReal.ofReal (Sr.f y ^ 2 * ‖j y‖ ^ 2) := by
          rw [lintegral_add_left' hDbd_aem, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (D_win * Rtot + Cglob * Rtail) +
            ENNReal.ofReal C0 * ENNReal.ofReal (N₀ ^ 2 / Ps) :=
          add_le_add hD_int_le (mul_le_mul_of_nonneg_left hbase_le zero_le)
      _ = ENNReal.ofReal E_tot := by
          rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- Extract the three conclusions
  refine ⟨hHS0, ?_, ?_⟩
  · -- Bound #2: `SE ∘L Φ z ∘L Sr` is HS with `hsNorm ≤ √E_tot`
    exact isHS_of_sum_le ha B hEtot0 (le_self_add.trans (by rw [add_comm]; exact hmaster))
  · -- Bound #3: `∑' n, formNormSq ha (Φ z (Sr (b n))) ≤ 2 * E_tot`
    have hD_le_enn : ENNReal.ofReal ν *
        (∑' n, ENNReal.ofReal (formNormSq ha (Φ z ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n))))) ≤
        ENNReal.ofReal E_tot := le_add_right le_rfl |>.trans hmaster
    have hD_sum_le : ∑' n, ENNReal.ofReal (formNormSq ha (Φ z ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n)))) ≤
        ENNReal.ofReal (2 * E_tot) := by
      have h1 : ENNReal.ofReal (1 / 2) *
          (∑' n, ENNReal.ofReal (formNormSq ha (Φ z ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n))))) ≤
          ENNReal.ofReal E_tot :=
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hν1) zero_le).trans hD_le_enn
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_le (a := ENNReal.ofReal 2))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by norm_num)] at h2
      exact h2
    have hne : ∑' n, ENNReal.ofReal (formNormSq ha (Φ z ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n)))) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD_sum_le
    have hsumm : Summable (fun n => formNormSq ha (Φ z ((Sr.op : 𝓗 →L[ℂ] 𝓗) (b n)))) := by
      refine (ENNReal.summable_toReal hne).congr fun n => ?_
      exact ENNReal.toReal_ofReal (formNormSq_nonneg' ha _)
    refine ⟨hsumm, ?_⟩
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun n => formNormSq_nonneg' ha _) hsumm
    rw [← h1] at hD_sum_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hD_sum_le

end AtAPoint

end ThermoBlowup.BurnLowREnergy
