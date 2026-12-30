import ThermoBlowup.ConvFinal
import Batteries.Tactic.OpenPrivate

/-!
# The actual multiplier and the actual tube scale in the frozen convolution statements

* `omegaStar_out`: under the scalar hypotheses `(depthobsv4:assumptions)` the boosted observations with the actual multiplier
  `ω_*` of Theorem `depthobsv4:upgrade` belong to the kernels `OutKernel` of the convolution theorems;
* `deltaScale_amplitude`: the tube scale `Δ = M₀(a)β^{1−p}` is an admissible amplitude.
-/

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup.Conv

open ThermoBlowup.Dyn ThermoBlowup.Actual

open private observation_upgrade' measurable_omegaStar Pstar_hPlow Pstar_hPup from ThermoBlowup.ActualK9

/-- **The boosted observation with the actual multiplier `ω_*`** of Theorem `depthobsv4:upgrade` is one of the kernels of the
convolution statements, for all large parameters, on every measurable set `V` on which the scalar hypotheses
`(depthobsv4:assumptions)` hold at the output profile. The constants `K_up, m_up` depend on the fixed data only. -/
theorem omegaStar_out {M c₀ K₀ m₀ : ℝ} {ρ j : ℕ} {ω B Δ : ℝ → ℝ} (hρ : 2 ≤ ρ) (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (hB : ∀ Kb kb : ℝ, ∀ᶠ a in atTop, Kb * (1 + a) ^ kb ≤ B a) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hΔlog : Tendsto (fun a => Δ a * Real.log (Pstar a)) atTop (𝓝 0)) :
    ∃ K_up m_up : ℝ, 0 ≤ K_up ∧ ∀ {ν : ℝ}, 1 / 2 ≤ ν → ν < 1 → ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ x, a₁ ≤ x →
      ∀ {V : Set ℝ} {d A wf : ℝ → ℝ}, MeasurableSet V → Measurable d → Measurable A →
        (∀ y ∈ V, 0 ≤ d y ∧ -B x ≤ A y - d y ∧ |A y| ≤ K₀ * (1 + x) ^ m₀ ∧
          Real.exp (wf y / 2) ≤ K₀ * (1 + x) ^ m₀ * Pstar x ∧
          (Actual.prof canonK canonK' ν (betaOfA canonK canonK' ν x)).E y = Real.exp (wf y - d y)) →
        ∀ ϖ : ℝ,
          OutKernel ν (betaOfA canonK canonK' ν x) M ω ϖ K_up m_up (fun τ =>
            boostK (omegaStarOp canonK canonK' ν (betaOfA canonK canonK' ν x) ρ j c₀ B Δ V d A)
              (Kord canonK canonK' ν (betaOfA canonK canonK' ν x) M ω ϖ τ) (KW canonK canonK' ν (betaOfA canonK canonK' ν x) M ω ϖ τ)) ∧
          OutKernel ν (betaOfA canonK canonK' ν x) M ω ϖ K_up m_up (fun τ =>
            boostK (omegaStarOp canonK canonK' ν (betaOfA canonK canonK' ν x) ρ j c₀ B Δ V d A)
              (KordFull canonK canonK' ν (betaOfA canonK canonK' ν x) M ω ϖ τ)
              (KWFull canonK canonK' ν (betaOfA canonK canonK' ν x) M ω ϖ τ)) := by
  obtain ⟨K_up, m_up, hKup0, hev⟩ :=
    observation_upgrade' (m₀ := m₀) hρ j hc₀ hK₀ hB Pstar_hPlow Pstar_hPup hΔ hΔlog (H := 3) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨A_up, hAup⟩ := hev
  refine ⟨K_up, m_up, hKup0, fun {ν} hν1 hν2 => ?_⟩
  obtain ⟨A₁, hA₁, -, hbl⟩ := beta_large hν1 hν2.le 0
  refine ⟨max A₁ A_up, hA₁.trans (le_max_left _ _), fun x hx {V d A wf} hVm hdm hAm hV ϖ => ?_⟩
  have hx1 : A₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : A_up ≤ x := (le_max_right _ _).trans hx
  have hx100 : 100 ≤ x := hA₁.trans hx1
  obtain ⟨β, hβ⟩ : ∃ β, β = betaOfA canonK canonK' ν x := ⟨_, rfl⟩
  have hax : Actual.famA canonK canonK' ν β = x := by rw [hβ]; exact (hbl x hx1).2
  rw [← hβ] at hV ⊢
  have hP0 : 0 < Pstar x := Pstar_pos (by linarith)
  have hωm : Measurable (omegaStar canonK canonK' ν β ρ j c₀ B Δ V d A) := measurable_omegaStar hVm hdm hAm
  have hN3 : 0 ≤ K_up * (1 + x) ^ m_up := mul_nonneg hKup0 (Real.rpow_nonneg (by linarith) _)
  have hnn : ∀ y, 0 ≤ omegaStar canonK canonK' ν β ρ j c₀ B Δ V d A y := fun y => by
    unfold omegaStar
    by_cases hy : y ∈ V
    · rw [Set.indicator_of_mem hy]
      have hd0 : 0 ≤ d y := (hV y hy).1
      positivity
    · rw [Set.indicator_of_notMem hy]
  have hup : ∀ y, |omegaStar canonK canonK' ν β ρ j c₀ B Δ V d A y| ≤
      K_up * (1 + x) ^ m_up * √((Actual.prof canonK canonK' ν β).E y) + Pstar x ^ (-(3 : ℝ)) := fun y => by
    rw [abs_of_nonneg (hnn y)]
    unfold omegaStar
    by_cases hy : y ∈ V
    · rw [Set.indicator_of_mem hy]
      obtain ⟨hd0, hzB, hAb, hwf, hEv⟩ := hV y hy
      have h1 := hAup x hx2 (d y) (A y) (wf y) hd0 hzB hAb hwf
      rw [hax, hEv]; exact h1
    · rw [Set.indicator_of_notMem hy]
      have h2 : 0 ≤ Pstar x ^ (-(3 : ℝ)) := Real.rpow_nonneg hP0.le _
      have h3 := mul_nonneg hN3 (Real.sqrt_nonneg ((Actual.prof canonK canonK' ν β).E y))
      linarith
  obtain ⟨Kω, hKω⟩ : ∃ Kω : ℝ, Kω = K_up * (1 + x) ^ m_up * √(Actual.prof canonK canonK' ν β).KE + Pstar x ^ (-(3 : ℝ)) := ⟨_, rfl⟩
  have hKω0 : 0 ≤ Kω := by
    rw [hKω]; exact add_nonneg (mul_nonneg hN3 (Real.sqrt_nonneg _)) (Real.rpow_nonneg hP0.le _)
  have hωb : ∀ y, |omegaStar canonK canonK' ν β ρ j c₀ B Δ V d A y| ≤ Kω := fun y => by
    refine (hup y).trans ?_
    rw [hKω]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((Actual.prof canonK canonK' ν β).hEb y)) hN3) le_rfl
  have hup' : ∀ y, |omegaStar canonK canonK' ν β ρ j c₀ B Δ V d A y| ≤
      K_up * (1 + refA ν β) ^ m_up * √((Actual.prof canonK canonK' ν β).E y) + Dyn.refP ν β ^ (-(3 : ℝ)) := fun y => by
    have e1 : refA ν β = x := hax
    unfold Dyn.refP
    rw [e1]; exact hup y
  rw [omegaStarOp_eq_mulOp hωm hKω0 hωb]
  exact ⟨OutKernel.boostReduced hωm hKω0 hωb hup', OutKernel.boostFull hωm hKω0 hωb hup'⟩

/-- **The tube scale** `Δ = M₀(a)β^{1−p}` is an admissible amplitude in all convolution statements. -/
theorem deltaScale_amplitude {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (M₀ : PosPoly) (ρ : ℕ) :
    ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ →
      Amplitude (M₀.deg + |1 - pExp ρ|) a₀ (fun x => deltaScale M₀ ρ x (betaOfA canonK canonK' ν x)) := by
  obtain ⟨βS, hβS, hS⟩ := Dyn.V.ref_scale_bounds
  obtain ⟨βi, -, hmono, hcA, hleft, hright, hmono', hcont, -⟩ := betaOfA_family_props canonColdFamily hν1 hν2
  obtain ⟨A₁, hA₁, -, hbl⟩ := beta_large hν1 hν2 (max βS βi + 1)
  refine ⟨max A₁ (Actual.famA canonK canonK' ν βi) + 1, by linarith [le_max_left A₁ (Actual.famA canonK canonK' ν βi)],
    fun a₀ ha₀ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  all_goals
    have hx1 : A₁ ≤ x := by linarith [le_max_left A₁ (Actual.famA canonK canonK' ν βi)]
    have hx2 : Actual.famA canonK canonK' ν βi < x := by linarith [le_max_right A₁ (Actual.famA canonK canonK' ν βi)]
    have hx100 : 100 ≤ x := hA₁.trans hx1
    obtain ⟨g1, g2⟩ := hbl x hx1
    have hβpos : 0 < betaOfA canonK canonK' ν x := by linarith [le_max_left βS βi]
  · unfold deltaScale
    exact mul_pos (M₀.eval_pos (by linarith)) (Real.rpow_pos_of_pos hβpos _)
  · obtain ⟨-, -, -, -, -, -, -, -, hd, hd1, hd2, -⟩ := hS ν ⟨hν1, hν2⟩ _ ((by linarith [le_max_left βS βi]) : βS ≤ betaOfA canonK canonK' ν x)
    obtain ⟨b, hb⟩ : ∃ b, b = betaOfA canonK canonK' ν x := ⟨_, rfl⟩
    rw [← hb] at hd hd1 hd2 hβpos g2 g1
    have ha'0 : deriv (refA ν) b ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hd1; linarith
    -- the derivative of the inverse function
    have hβd : HasDerivAt (betaOfA canonK canonK' ν) (deriv (refA ν) b)⁻¹ x := by
      have hc : ContinuousAt (betaOfA canonK canonK' ν) x := hcont.continuousAt (Ici_mem_nhds hx2)
      refine HasDerivAt.of_local_left_inverse hc (by rw [← hb]; exact hd) ha'0 ?_
      filter_upwards [Ioi_mem_nhds hx2] with y hy
      exact (hright y (le_of_lt hy)).2
    have h1 : HasDerivAt (fun x => deltaScale M₀ ρ x (betaOfA canonK canonK' ν x))
        (M₀.derivEval x * b ^ (1 - pExp ρ) + M₀.eval x * ((deriv (refA ν) b)⁻¹ * (1 - pExp ρ) * b ^ (1 - pExp ρ - 1))) x := by
      have h2 := hβd.rpow_const (p := 1 - pExp ρ) (Or.inl (by rw [← hb]; exact hβpos.ne'))
      have h3 := (M₀.hasDerivAt_eval x).mul h2
      rw [← hb] at h3
      exact h3
    refine ⟨_, h1.hasDerivWithinAt, ?_⟩
    have hM0 : 0 < M₀.eval x := M₀.eval_pos (by linarith)
    have hbp : 0 < b ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβpos _
    have e1 : b ^ (1 - pExp ρ - 1) = b ^ (1 - pExp ρ) / b := by rw [Real.rpow_sub_one hβpos.ne']
    have e2 : (M₀.derivEval x * b ^ (1 - pExp ρ) + M₀.eval x * ((deriv (refA ν) b)⁻¹ * (1 - pExp ρ) * b ^ (1 - pExp ρ - 1))) /
        deltaScale M₀ ρ x (betaOfA canonK canonK' ν x) =
        M₀.derivEval x / M₀.eval x + (1 - pExp ρ) * (b * deriv (refA ν) b)⁻¹ := by
      unfold deltaScale
      rw [← hb, e1]; field_simp
    rw [e2]
    have h4 : |M₀.derivEval x / M₀.eval x| ≤ M₀.deg := by
      rw [abs_of_nonneg (div_nonneg (M₀.derivEval_nonneg (by linarith)) hM0.le)]
      refine (M₀.derivEval_div_eval_le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    have h5 : |(b * deriv (refA ν) b)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ (by linarith)
    refine (abs_add_le _ _).trans (add_le_add h4 ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h5

end ThermoBlowup.Conv
