/-
# Task P (round 5), M1: Theorem `nativesectorv4:green` for the actual profile

For a profile with `DirectHyp` (Assumption `directv4:hyp:H` with the true scale `P`, the facts
of the constructed family, `directHyp_family`) and every `z` of the sector region
`Re z ≥ −σ|z|`, `0 ≤ σ ≤ 1/96`, `|z| ≥ 196a²`:

* `actual_green`: the native data `N = nativeAct …` (`N.P = P`, `N.a = a`, `N.ν = ν`,
  `N.μ = μ`, `q = E(x(·))/(νP²)`, `h = 20`, `c_h = 1/400`, `θ_c` the logarithmic Robin
  coefficient of the even cold solution at `b = x(−100 log P)`, `c_θ = 3/32`) satisfies
  `N.Cut Z` for `Z = 100 log P`, the cut identification `𝔑_z = νPΦ̂_z` with the scalar data
  `scalarAct` of the same profile (`cut_identification`), and the bounds `nativesectorv4:L1`,
  `nativesectorv4:L2` with explicit constants;
* `exists_cutRows`: for `|z| ≥ 38025a²`, all of this bundled as `CutRows` (the data of
  Tasks N, O: local rows, frame rows, feedback);
* `family_green`: the same for the constructed family, for all large `β` and all
  `ν ∈ [1/2, 1)`, with no hypothesis beyond `ColdFamily`.
-/
import ThermoBlowup.SectorRed

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.SectorRed

open SectorGreen SectorGreen.Robin AgmonScalar SectorFrame CutIdent

/-- The constant of `nativesectorv4:L1` for `c_h = 1/400` (`γ = 1/40`, `C_tr = 1606`). -/
noncomputable def CL1act : ℝ := 1606 * (360 + 36000 + 14400000000)

/-- The constant of `nativesectorv4:L2` for `c_h = 1/400`. -/
noncomputable def CL2act : ℝ := 1606 ^ 2 * (64800 + 12096000 + 32000000000000)

lemma γ_of_ch {N : Native} (h : N.ch = 1 / 400) : N.γ = 1 / 40 := by
  unfold Native.γ
  rw [h, show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

lemma Ctr_of_ch {N : Native} (h : N.ch = 1 / 400) : N.Ctr = 1606 := by
  unfold Native.Ctr; rw [h]; norm_num

/-- **The conclusions of Theorem `nativesectorv4:green` for the actual profile**, for the
native data `N`, the scalar data `D` of the same profile and the cut `Z = 100 log P`. -/
structure ActualGreen (a ν μ P c₀ : ℝ) (E : ℝ → ℝ) (D : ScalarData a) (σ : ℝ) (z : ℂ)
    (N : Native) : Prop where
  hP : N.P = P
  hc₀ : N.c₀ = c₀
  ha : N.a = a
  hν : N.ν = ν
  hμ : N.μ = μ
  hσ : N.σ = σ
  hz : N.z = z
  hh : N.h = 20
  hch : N.ch = 1 / 400
  hcθ : N.cθ = 3 / 32
  hq : ∀ t, N.q t = E (max (1 + (t - c₀) / P) 0) / (ν * P ^ 2)
  hDV : ∀ x, D.V x = μ - E (max x 0)
  hDν : D.ν = ν
  /-- `θ_c` is the Robin coefficient of the even cold solution at `b = x(−Z)`. -/
  hθc : ∃ g g1 g2 : ℝ → ℂ, EvenSol z a μ ν (coldE E (bAct P c₀)) g g1 g2 ∧
    g (bAct P c₀) ≠ 0 ∧
    N.θc = (g1 (bAct P c₀) / g (bAct P c₀) + ((a * bAct P c₀ / (2 * ν) : ℝ) : ℂ)) / (P : ℂ)
  /-- The Robin coefficient is `O(κ)`, `κ = √|z|/P`. -/
  hθn : ‖N.θc‖ ≤ 37 * (√‖z‖ / P)
  hcut : N.Cut (100 * Real.log P)
  hident : ∀ η y, -(100 * Real.log P) ≤ η → -(100 * Real.log P) ≤ y →
    N.frak (100 * Real.log P) η y = ((ν * P : ℝ) : ℂ) * D.kernel z (N.xx η) (N.xx y)
  hL1 : ∀ y, -(100 * Real.log P) ≤ y → y ≤ 100 * Real.log P →
    IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak (100 * Real.log P) η y‖)
      (Ioi (-(100 * Real.log P))) ∧
    ∫ η in Ioi (-(100 * Real.log P)), (1 + N.xx η ^ 2) * ‖N.frak (100 * Real.log P) η y‖ ≤
      CL1act * (100 * Real.log P) ^ 2
  hL2 : ∀ y, -(100 * Real.log P) ≤ y → y ≤ 100 * Real.log P →
    IntegrableOn (fun η => (1 + N.xx η ^ 2) * ‖N.frak (100 * Real.log P) η y‖ ^ 2)
      (Ioi (-(100 * Real.log P))) ∧
    ∫ η in Ioi (-(100 * Real.log P)), (1 + N.xx η ^ 2) * ‖N.frak (100 * Real.log P) η y‖ ^ 2 ≤
      CL2act * (100 * Real.log P) ^ 3

section Actual

variable {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- The cut `Z = 100 log P` is admissible for the native data of the actual profile, with
`2aZ ≤ P` and `4a ≤ γP`. -/
lemma act_cut (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2) {N : Native}
    (hNP : N.P = P) (hNc : N.c₀ = c₀) (hNa : N.a = a) (hNh : N.h = 20) (hNch : N.ch = 1 / 400) :
    N.Cut (100 * Real.log P) ∧ 2 * N.a * (100 * Real.log P) ≤ N.P ∧ 4 * N.a ≤ N.γ * N.P ∧
      |N.c₀| ≤ 100 * Real.log P := by
  obtain ⟨hP8, hlog, -, -⟩ := scale_facts h
  have ha := h.ha
  obtain ⟨hw1, hw2, hw3, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hNh]; norm_num; linarith
  · rw [hNc, hNP]; linarith
  · rw [hNa, hNP]; exact hw2
  · rw [γ_of_ch hNch, hNa, hNP]; linarith
  · rw [hNc]; linarith

/-- The fuel coefficient of `nativeAct` is the potential of `scalarAct` in the native variable. -/
lemma nativeAct_hq (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2) {σ : ℝ} {z : ℂ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (θc : ℂ) (hθ : 3 / 32 * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) * θc).re)
    (η : ℝ) :
    (nativeAct h hc₀ hσ0 hσ hre hR θc hθ).q η =
      ((nativeAct h hc₀ hσ0 hσ hre hR θc hθ).μ -
        (scalarAct h).V ((nativeAct h hc₀ hσ0 hσ hre hR θc hθ).xx η)) /
        ((scalarAct h).ν * (nativeAct h hc₀ hσ0 hσ hre hR θc hθ).P ^ 2) := by
  show E (max (1 + (η - c₀) / P) 0) / (ν * P ^ 2) =
    (μ - (μ - E (max (1 + (η - c₀) / P) 0))) / (ν * P ^ 2)
  ring

/-- The cold equation of `CutRows` for the even solution of the clipped equation. -/
lemma nativeAct_ode (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2) {σ : ℝ} {z : ℂ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 196 * a ^ 2 ≤ ‖z‖)
    (θc : ℂ) (hθ : 3 / 32 * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) * θc).re)
    {g g1 g2 : ℝ → ℂ} (hS : EvenSol z a μ ν (coldE E (bAct P c₀)) g g1 g2)
    (hb2 : bAct P c₀ ≤ 1) :
    ∀ x ∈ Icc 0 ((nativeAct h hc₀ hσ0 hσ hre hR θc hθ).xx (-(100 * Real.log P))),
      ((scalarAct h).ν : ℂ) * g2 x + ((a * x : ℝ) : ℂ) * g1 x -
        (((nativeAct h hc₀ hσ0 hσ hre hR θc hθ).μ - (scalarAct h).V x : ℝ) : ℂ) * g x =
      ((nativeAct h hc₀ hσ0 hσ hre hR θc hθ).z -
        ((a + (nativeAct h hc₀ hσ0 hσ hre hR θc hθ).μ : ℝ) : ℂ)) * g x := by
  intro x hx
  have hx' : x ∈ Icc 0 (bAct P c₀) := hx
  have e : (nativeAct h hc₀ hσ0 hσ hre hR θc hθ).μ - (scalarAct h).V x =
      coldE E (bAct P c₀) x := by
    rw [coldE_eq hx']
    show μ - (μ - E (max x 0)) = E (max x 0)
    ring
  rw [e]
  exact hS.hode x ⟨hx'.1, hx'.2.trans hb2⟩

/-- **`ActualGreen` for the native data built from the cold solution.** -/
theorem actualGreen_nativeAct (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    {σ : ℝ} {z : ℂ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 196 * a ^ 2 ≤ ‖z‖) {g g1 g2 : ℝ → ℂ}
    (hS : EvenSol z a μ ν (coldE E (bAct P c₀)) g g1 g2) (hnz : ∀ x ∈ Icc 0 1, g x ≠ 0)
    (hθ : 3 / 32 * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) *
        ((g1 (bAct P c₀) / g (bAct P c₀) + ((a * bAct P c₀ / (2 * ν) : ℝ) : ℂ)) /
          (P : ℂ))).re)
    (hθn : ‖(g1 (bAct P c₀) / g (bAct P c₀) + ((a * bAct P c₀ / (2 * ν) : ℝ) : ℂ)) / (P : ℂ)‖ ≤
        37 * (√‖z‖ / P)) :
    ActualGreen a ν μ P c₀ E (scalarAct h) σ z (nativeAct h hc₀ hσ0 hσ hre hR _ hθ) := by
  set N : Native := nativeAct h hc₀ hσ0 hσ hre hR _ hθ with hN
  have ha := h.ha
  obtain ⟨hP8, hlog, -, -⟩ := scale_facts h
  obtain ⟨hw1, -, -, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  have hP0 := P_pos h
  obtain ⟨hb1, hb2, -, -⟩ := cut_points hP0 hw1 (by linarith : |c₀| ≤ 100 * Real.log P)
  have hb0 : 0 ≤ bAct P c₀ := by unfold bAct; linarith
  obtain ⟨hcut, haZ, haP, -⟩ := act_cut h hc₀ (N := N) rfl rfl rfl rfl rfl
  have hRa : 10 * a ≤ ‖z‖ := by nlinarith
  have hgb : g (N.xx (-(100 * Real.log P))) ≠ 0 := hnz _ ⟨hb0, hb2⟩
  exact {
    hP := rfl
    hc₀ := rfl
    ha := rfl
    hν := rfl
    hμ := rfl
    hσ := rfl
    hz := rfl
    hh := rfl
    hch := rfl
    hcθ := rfl
    hq := fun t => rfl
    hDV := fun x => rfl
    hDν := rfl
    hθc := ⟨g, g1, g2, hS, hgb, rfl⟩
    hθn := hθn
    hcut := hcut
    hident := fun η y hη hy => cut_identification N (scalarAct h) rfl rfl hcut
      (fun η _ => nativeAct_hq h hc₀ hσ0 hσ hre hR _ hθ η) hRa hS.hg hS.hg1
      (nativeAct_ode h hc₀ hσ0 hσ hre hR _ hθ hS hb2) hS.hneu hgb rfl hη hy
    hL1 := fun y hy hyZ => by
      have := Native.native_L1 hcut haP haZ hy hyZ
      rwa [Ctr_of_ch (N := N) rfl, γ_of_ch (N := N) rfl, show (1606 : ℝ) *
        (360 + 900 / (1 / 40) + 9 * 10 ^ 6 / (1 / 40) ^ 2) = CL1act by unfold CL1act; norm_num]
        at this
    hL2 := fun y hy hyZ => by
      have := Native.native_L2 hcut haP haZ hy hyZ
      rwa [Ctr_of_ch (N := N) rfl, γ_of_ch (N := N) rfl, show (1606 : ℝ) ^ 2 *
        (64800 + 302400 / (1 / 40) + 2 * 10 ^ 10 / (1 / 40) ^ 2) = CL2act by
          unfold CL2act; norm_num] at this }

/-- **Theorem `nativesectorv4:green` for the actual profile.** For `DirectHyp` with
`|c₀| ≤ 2` (`c₀ = innerC0` in the family) and `C_q ≤ P`, and every `z` with
`Re z ≥ −σ|z|`, `0 ≤ σ ≤ 1/96`, `|z| ≥ 196a²`, there are native data `N` with the true scale
`P` (`N.a = a`, `N.ν = ν`, `N.μ = μ`, `q = E(x(·))/(νP²)`, `h = 20`, `c_h = 1/400`,
`θ_c` from the even cold solution, `c_θ = 3/32`) such that, on the cut `Z = 100 log P`,
`N.Cut Z`, `𝔑_z(η, y) = νPΦ̂_z(x(η), x(y))` for the scalar data `scalarAct` of the same
profile, and `nativesectorv4:L1`, `nativesectorv4:L2` hold with the constants `CL1act`,
`CL2act`. -/
theorem actual_green (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2) (hCq : Cq ≤ P)
    {σ : ℝ} {z : ℂ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 196 * a ^ 2 ≤ ‖z‖) :
    ∃ N : Native, ActualGreen a ν μ P c₀ E (scalarAct h) σ z N := by
  obtain ⟨g, g1, g2, hS, hnz, hθ, hθn⟩ := cold_data h hc₀ hCq hσ0 hσ hre hR
  exact ⟨_, actualGreen_nativeAct h hc₀ hσ0 hσ hre hR hS hnz hθ hθn⟩

/-- **The data of the sector rows for the actual profile** (`CutRows`, Tasks N, O): for
`|z| ≥ 38025a²` (so that the Agmon decay `√|z|/65` beats the weight `2ax(Z) ≤ 5a/2`), the
native data of `actual_green`, the scalar data `scalarAct`, the cut `Z = 100 log P`, the even
cold solution, the cold smallness `ε_E = C_qP²e^{−100 log P} ≤ 1` (`hH4`) and the hot lower
bound `E(y) ≥ P²/(800(1 + y)²)` beyond `x(Z)` (`c² = 1/800`, `hH3i`, `hH3ii`). -/
theorem exists_cutRows (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    (hCq : Cq ≤ P) {σ : ℝ} {z : ℂ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 96)
    (hre : -(σ * ‖z‖) ≤ z.re) (hR : 38025 * a ^ 2 ≤ ‖z‖) :
    ∃ C : CutRows a, ActualGreen a ν μ P c₀ E C.D σ z C.N ∧ C.D = scalarAct h ∧
      C.Z = 100 * Real.log P ∧ C.εE = Cq * P ^ 2 * Real.exp (-(100 * Real.log P)) ∧
      C.c ^ 2 = 1 / 800 := by
  have ha := h.ha
  have ha2 : (400 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
  have hR196 : 196 * a ^ 2 ≤ ‖z‖ := by nlinarith
  obtain ⟨g, g1, g2, hS, hnz, hθ, hθn⟩ := cold_data h hc₀ hCq hσ0 hσ hre hR196
  have hG := actualGreen_nativeAct h hc₀ hσ0 hσ hre hR196 hS hnz hθ hθn
  set N : Native := nativeAct h hc₀ hσ0 hσ hre hR196 _ hθ with hN
  obtain ⟨hP8, hlog, hμ0, hμ1⟩ := scale_facts h
  obtain ⟨hw1, -, -, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  have hP0 := P_pos h
  have hcZ : |c₀| ≤ 100 * Real.log P := by linarith
  obtain ⟨hb1, hb2, hB1, hB2⟩ := cut_points hP0 hw1 hcZ
  have hb0 : 0 ≤ bAct P c₀ := by unfold bAct; linarith
  obtain ⟨hcut, haZ, haP, hc₀Z⟩ := act_cut h hc₀ (N := N) rfl rfl rfl rfl rfl
  have hRa : 10 * a ≤ ‖z‖ := by nlinarith
  have hsz : (195 : ℝ) * a ≤ √‖z‖ := by
    have h1 : (195 * a) ^ 2 ≤ ‖z‖ := by nlinarith
    calc 195 * a = √((195 * a) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √‖z‖ := Real.sqrt_le_sqrt h1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(1 / 800) := ⟨_, rfl⟩
  have hc2 : c ^ 2 = 1 / 800 := by rw [hc, Real.sq_sqrt (by norm_num)]
  have hc0 : 0 < c := by rw [hc]; positivity
  have hεE := epsE_le_one (by linarith : (1 : ℝ) ≤ P) hCq
  have hgb : g (N.xx (-(100 * Real.log P))) ≠ 0 := hnz _ ⟨hb0, hb2⟩
  let C : CutRows a := {
    N := N
    D := scalarAct h
    Z := 100 * Real.log P
    hNa := rfl
    hNν := rfl
    hc := hcut
    haZ := haZ
    hc₀Z := hc₀Z
    hq := fun η _ => nativeAct_hq h hc₀ hσ0 hσ hre hR196 _ hθ η
    hRa := hRa
    hμμ := rfl
    gc := g
    gc1 := g1
    gc2 := g2
    hgc := hS.hg
    hgc1 := hS.hg1
    hode := nativeAct_ode h hc₀ hσ0 hσ hre hR196 _ hθ hS hb2
    hneu := hS.hneu
    hg0 := hS.hg0
    hgb := hgb
    hθ := rfl
    hσ96 := hσ
    ha4 := by linarith
    hR196 := hR196
    εE := Cq * P ^ 2 * Real.exp (-(100 * Real.log P))
    hεE := hεE
    hVc := by
      have : ContinuousOn (fun x => E (max x 0)) (Icc 0 (N.xx (-(100 * Real.log P)))) :=
        (E_max_continuous h).continuousOn
      refine this.congr fun x _ => ?_
      show μ - (μ - E (max x 0)) = E (max x 0)
      ring
    hV0 := fun x _ => by
      show 0 ≤ μ - (μ - E (max x 0))
      have := (h.hE (max x 0) (le_max_right _ _)).1
      linarith
    hVε := fun x hx => by
      have hx' : x ∈ Icc 0 (bAct P c₀) := hx
      show μ - (μ - E (max x 0)) ≤ Cq * P ^ 2 * Real.exp (-(100 * Real.log P))
      have := h.hH4 x hx'
      rw [max_eq_left hx'.1]
      linarith
    hR4225 := by
      show (4225 : ℝ) ≤ ‖z‖
      nlinarith
    haB := by
      show 2 * (a * (1 + (100 * Real.log P - c₀) / P)) ≤ √‖z‖ / 65
      have : a * (1 + (100 * Real.log P - c₀) / P) ≤ a * (5 / 4) :=
        mul_le_mul_of_nonneg_left hB2 (by linarith)
      linarith
    c := c
    hc0 := hc0
    hhot := fun y hy => by
      have hy' : 1 + (100 * Real.log P - c₀) / P < y := hy
      show c ^ 2 * P ^ 2 / (1 + y) ^ 2 ≤ μ - (μ - E (max y 0))
      have := hot_lower h (by linarith) hcZ hy'
      rw [hc2]
      linarith }
  exact ⟨C, hG, rfl, rfl, rfl, hc2⟩

end Actual

section Family

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `nativesectorv4:green` for the constructed family**: for all large `β` and every
`ν ∈ [1/2, 1)`, the profile at the matching zero (`a = famA`, `μ = famMu`, `E = profE`,
`c₀ = innerC0`, the true scale `P`) satisfies `DirectHyp`, and for every `z` with
`Re z ≥ −σ|z|`, `0 ≤ σ ≤ 1/96`, `|z| ≥ 196a²`, the conclusions `ActualGreen` hold for native
data `N` built from it and the scalar data `scalarAct` of the same profile. -/
theorem family_green (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∃ P Cq : ℝ,
      ∃ h : DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
        (profE K K' β ν (mZero K K' β ν))
        (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
        (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)),
      ∀ σ : ℝ, ∀ z : ℂ, 0 ≤ σ → σ ≤ 1 / 96 → -(σ * ‖z‖) ≤ z.re →
        196 * (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ‖z‖ →
        ∃ N : Native, ActualGreen (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0
          (profE K K' β ν (mZero K K' β ν)) (scalarAct h) σ z N := by
  obtain ⟨Cq, hCq0, β₀, hβ₀⟩ := directHyp_family hF
  obtain ⟨β₁, hβ₁⟩ := core_facts hF
  refine ⟨max (max β₀ β₁) (Real.exp (3 * Cq)), fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ0, hβ1⟩, hβe⟩ := hβ
  obtain ⟨P, h⟩ := hβ₀ β hβ0 ν hν1 hν2
  obtain ⟨-, hlogA, -⟩ := hβ₁ β hβ1 ν ⟨hν1, hν2.le⟩
  -- `C_q ≤ P`: `log β ≥ 3C_q`, `a ≥ log β`, `P ≥ e^{a/3}`
  have hCqP : Cq ≤ P := by
    have h1 : 3 * Cq ≤ Real.log β := by
      rw [← Real.log_exp (3 * Cq)]; exact Real.log_le_log (Real.exp_pos _) hβe
    have h2 : Cq ≤ (mZero K K' β ν).2.2.2.1 / 3 := by
      have : Real.log β ≤ (mZero K K' β ν).2.2.2.1 := hlogA
      linarith
    have h3 := Real.add_one_le_exp ((mZero K K' β ν).2.2.2.1 / 3)
    linarith [h.hPa.1]
  have hc₀ : |innerC0| ≤ 2 := by
    have := innerC0_bounds
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  exact ⟨P, Cq, h, fun σ z hσ0 hσ hre hR => actual_green h hc₀ hCqP hσ0 hσ hre hR⟩

end Family

end ThermoBlowup.SectorRed
