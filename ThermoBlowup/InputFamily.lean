/-
# The regional premises, IV: the hot and middle solution maps

The regional solution maps of Proposition `inputv3:all-premises` on the hot side: in the regime
`HotReg`, the hot half-line problem has a solution in the uniqueness class
(`hot_region_bvp_log`), whose edge data feed the reaction-interval problem (`hot_zoneHyp`), which
has a unique solution on `[-Z, Z]` (`zone_nonlinear`). The maps `hotSol` and `zoneAt` choose these
solutions; by uniqueness the choice does not matter. Along every curve `r ↦ (a, μ, λ, s)` in the
regime with `μ' = 0` (resp. only `μ' ≠ 0`), Lemma `zonev3:C1` applies to the composed family with
`C₀ = 3·10⁹` (`zoneAt_C1`, `zoneAt_C1_mu`), the hot-edge hypotheses being supplied by
`hot_kappa_C1` and `hot_edge_temperature_C1`.
-/
import ThermoBlowup.InputZone

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

/-- Quadruples `(f, f', w, w')` or `(f, f', d, d')`. -/
abbrev Fun4 := (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)

lemma HotReg.exists_sol {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    ∃ X : Fun4, HotRegionSol ν a μ c₀ β lam s X.1 X.2.1 X.2.2.1 X.2.2.2 := by
  obtain ⟨hβ, hν, ha, ha3, hP, hμ0, hμC, hlam, hs⟩ := h
  obtain ⟨f, f', w, w', hsol⟩ := hot_region_bvp_log hβ hν ha ha3 hP hμ0 hμC hlam hs
  exact ⟨(f, f', w, w'), hsol⟩

/-- The hot solution map (any solution in the uniqueness class). -/
noncomputable def hotSol (C₀ c₀ β ν a μ lam s : ℝ) : Fun4 := by
  classical
  exact if h : HotReg C₀ c₀ β ν a μ lam s then Classical.choose h.exists_sol else (0, 0, 0, 0)

lemma hotSol_spec {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    HotRegionSol ν a μ c₀ β lam s (hotSol C₀ c₀ β ν a μ lam s).1
      (hotSol C₀ c₀ β ν a μ lam s).2.1 (hotSol C₀ c₀ β ν a μ lam s).2.2.1
      (hotSol C₀ c₀ β ν a μ lam s).2.2.2 := by
  unfold hotSol
  rw [dif_pos h]
  exact Classical.choose_spec h.exists_sol

/-- The hot edge fuel slope `u₊ = -f'(R)/(Pf(R))`. -/
noncomputable def hotU (C₀ c₀ β ν a μ lam s : ℝ) : ℝ :=
  -(hotSol C₀ c₀ β ν a μ lam s).2.1 (hotR c₀ β a) /
    (Pstar a * (hotSol C₀ c₀ β ν a μ lam s).1 (hotR c₀ β a))

/-- The hot edge temperature slope `p₊ = w'(R)/P`. -/
noncomputable def hotPp (C₀ c₀ β ν a μ lam s : ℝ) : ℝ :=
  (hotSol C₀ c₀ β ν a μ lam s).2.2.2 (hotR c₀ β a) / Pstar a

/-- The conclusions of `zone_nonlinear` for a quadruple. -/
def ZoneOut (ν a P μ c Z s lam C₀ u p : ℝ) (X : Fun4) : Prop :=
  ZoneSol ν a P μ c (Icc (-Z) Z) X.1 X.2.1 X.2.2.1 X.2.2.2 ∧
    X.1 Z = zA lam Z s ∧ X.2.1 Z = -(u * zA lam Z s) ∧ X.2.2.1 Z = 2 * log lam ∧
    X.2.2.2 Z = p - u * zA lam Z s ∧
    (∀ η ∈ Icc (-Z) Z, 0 < X.1 η ∧ X.2.1 η < 0 ∧
      |X.2.2.1 η - 2 * log lam| ≤ 2 * (C₀ + 13) * zEps a P Z ∧
      |X.2.2.2 η| ≤ (C₀ + 13) * zEps a P Z / Z ∧
      ∃ Δ, X.1 η = innerTheta (lam * (η + Δ - s)) ∧ |Δ| ≤ 70 * (C₀ + 5) * zEps a P Z * Z) ∧
    |X.1 (-Z) - (innerC0 + lam * (Z + s))| ≤
      80 * (C₀ + 5) * zEps a P Z * Z + 400 * Z * exp (-(4 / 5 * Z)) ∧
    |-X.2.1 (-Z) - lam| ≤ 40 * (C₀ + 5) * zEps a P Z + 60 * Z * exp (-(4 / 5 * Z))

lemma ZoneHyp.exists_out {ν a P μ c Z s lam C₀ u p : ℝ} (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    ∃ X : Fun4, ZoneOut ν a P μ c Z s lam C₀ u p X := by
  obtain ⟨f, f', d, d', hsol, h1, h2, h3, h4, h5, h6, h7, -⟩ := zone_nonlinear H
  refine ⟨(f, f', d, d'), hsol, h1, h2, h3, h4, fun η hη => ?_, h6, h7⟩
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := h5 η hη
  exact ⟨a1, a2, a3, a4, a6⟩

/-- The middle solution map. -/
noncomputable def zoneSol (ν a P μ c Z s lam C₀ u p : ℝ) : Fun4 := by
  classical
  exact if h : ZoneHyp ν a P μ c Z s lam C₀ u p then Classical.choose h.exists_out
    else (0, 0, 0, 0)

lemma zoneSol_spec {ν a P μ c Z s lam C₀ u p : ℝ} (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    ZoneOut ν a P μ c Z s lam C₀ u p (zoneSol ν a P μ c Z s lam C₀ u p) := by
  unfold zoneSol
  rw [dif_pos H]
  exact Classical.choose_spec H.exists_out

/-- The middle solution at the hot edge data of the parameters `(a, μ, λ, s)`, with `c = c₀`,
`Z = 6 log β` and `C₀ = 3·10⁹`. -/
noncomputable def zoneAt (C₀ c₀ β ν a μ lam s : ℝ) : Fun4 :=
  zoneSol ν a (Pstar a) μ c₀ (cutZ β) s lam (3 * 10 ^ 9) (hotU C₀ c₀ β ν a μ lam s)
    (hotPp C₀ c₀ β ν a μ lam s)

lemma HotReg.zoneHyp {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    ZoneHyp ν a (Pstar a) μ c₀ (cutZ β) s lam (3 * 10 ^ 9) (hotU C₀ c₀ β ν a μ lam s)
      (hotPp C₀ c₀ β ν a μ lam s) :=
  hot_zoneHyp h (hotSol_spec h)

lemma zoneAt_spec {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    ZoneOut ν a (Pstar a) μ c₀ (cutZ β) s lam (3 * 10 ^ 9) (hotU C₀ c₀ β ν a μ lam s)
      (hotPp C₀ c₀ β ν a μ lam s) (zoneAt C₀ c₀ β ν a μ lam s) :=
  zoneSol_spec h.zoneHyp

/-- The smallness `5000(C₀ + 13)εZ³ ≤ 1` of Lemma `zonev3:C1` in the regime. -/
lemma HotReg.zone_small {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    5000 * (3 * 10 ^ 9 + 13) * zEps a (Pstar a) (cutZ β) * cutZ β ^ 3 ≤ 1 := by
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := h.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := h.zone_facts
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := by nlinarith
  unfold zEps
  have hZ5 : cutZ β ^ 5 ≤ (6 * a) ^ 5 := pow_le_pow_left₀ (by linarith) hZa 5
  have e : 5000 * (3 * 10 ^ 9 + 13) * (a * cutZ β ^ 2 / Pstar a) * cutZ β ^ 3 =
      5000 * (3 * 10 ^ 9 + 13) * (a * cutZ β ^ 5) / Pstar a := by ring
  rw [e, div_le_one hP0]
  have h1 : a * cutZ β ^ 5 ≤ a * (6 * a) ^ 5 := mul_le_mul_of_nonneg_left hZ5 ha0.le
  have h2 : a * (6 * a) ^ 5 = 7776 * a ^ 6 := by ring
  have h3 : (0 : ℝ) ≤ a ^ 6 := by positivity
  nlinarith

/-! ### Lemma `zonev3:C1` along curves of hot parameters -/

/-- The hot families along a curve satisfy the hot hypotheses eventually. -/
lemma hotSol_eventually {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ : ℝ}
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∀ᶠ r in 𝓝 r₀, HotRegionSol ν (a r) (μ r) c₀ β (lam r) (s r)
      (hotSol C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1
      (hotSol C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1
      (hotSol C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1
      (hotSol C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 :=
  hreg.mono fun _ h => hotSol_spec h

set_option maxHeartbeats 16000000 in
/-- **Lemma `zonev3:C1` for the composed middle solutions, `r ∈ {a, λ, s}`** (`μ' = 0`). -/
theorem zoneAt_C1 {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ a' lam' s' : ℝ}
    (ha : HasDerivAt a a' r₀) (hμ : HasDerivAt μ 0 r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (ha' : |a'| ≤ 1) (hl' : |lam'| ≤ 1) (hs' : |s'| ≤ 1)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∀ η ∈ Icc (-cutZ β) (cutZ β), ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η) Φ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η) Φ₁ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) Θ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) Θ₁ r₀ ∧
      HasDerivAt (fun r => innerTheta (lam r * (η - s r))) (zPhi0 (lam r₀) (s r₀) lam' s' η) r₀ ∧
      HasDerivAt (fun r => lam r * -√(innerF (innerTheta (lam r * (η - s r)))))
        (zPhi01 (lam r₀) (s r₀) lam' s' η) r₀ ∧
      |Φ - zPhi0 (lam r₀) (s r₀) lam' s' η| + |Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' η| ≤
        10000 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) * cutZ β ^ 4 *
          thw (lam r₀ * (η - s r₀)) ∧
      |Θ - 2 * (lam' / lam r₀)| ≤
        20 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) * cutZ β ∧
      |Θ₁| ≤ 10 * (3 * 10 ^ 9 + 13) * zEps (a r₀) (Pstar (a r₀)) (cutZ β) := by
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  obtain ⟨hP6, hZa, hZ0, hμ1, hAZ⟩ := hreg0.zone_facts
  have ha0 : 0 < a r₀ := by linarith
  have hP0 : 0 < Pstar (a r₀) := by nlinarith
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.mp hreg
  have hsolH := hotSol_eventually hreg
  -- the hot-edge derivatives
  obtain ⟨κD, hκ, hκb⟩ := hot_kappa_C1 ha hμ hl hs hreg hsolH
  obtain ⟨pD, hp, hpb⟩ := hot_edge_temperature_C1 ha hμ hl hs hreg hsolH
  have hPd := hasDerivAt_Pstar_curve ha ha0
  have hH3 : |a'| + |(0 : ℝ)| + |lam'| + |s'| ≤ 3 := by rw [abs_zero]; linarith
  refine zone_C1 (c := c₀) (Z := cutZ β) (C₀ := 3 * 10 ^ 9) (P := fun r => Pstar (a r))
    (u := fun r => hotU C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (p := fun r => hotPp C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (f := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η)
    (f₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η)
    (d := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η)
    (d₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) hρ₀
    (fun r hr => (hball hr).zoneHyp) (fun r hr => (zoneAt_spec (hball hr)).1)
    (fun r hr => (zoneAt_spec (hball hr)).2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.1)
    (fun r hr => (zoneAt_spec (hball hr)).2.2.2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.2.2.1)
    hreg0.zone_small ha hPd hμ hl hs hκ hp ha' hl' hs' ?_ ?_ ?_
  · -- `|P'| ≤ C₀P`
    rw [abs_mul, abs_of_pos (PstarD_pos ha0)]
    have h1 := PstarD_le (by linarith) (by nlinarith : (4 : ℝ) ≤ Pstar (a r₀))
    have h2 : PstarD (a r₀) * |a'| ≤ Pstar (a r₀) * 1 :=
      mul_le_mul h1 ha' (abs_nonneg _) hP0.le
    nlinarith
  · -- `|κ'| ≤ C₀(ZA + a/P)`
    refine hκb.trans ?_
    have h1 : 2 * 10 ^ 9 * (|a'| + |(0 : ℝ)| + |lam'| + |s'|) / Pstar (a r₀) ≤
        2 * 10 ^ 9 * 3 / Pstar (a r₀) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH3 (by norm_num)) hP0.le
    have h2 : 2 * a r₀ * |a'| / Pstar (a r₀) ≤ 2 * (a r₀ / Pstar (a r₀)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg a']) hP0.le
    have h3 : 3 * cutZ β * zA (lam r₀) (cutZ β) (s r₀) * (|lam'| + |s'|) ≤
        6 * (cutZ β * zA (lam r₀) (cutZ β) (s r₀)) := by
      have : 0 ≤ cutZ β * zA (lam r₀) (cutZ β) (s r₀) :=
        mul_nonneg (by linarith) (innerTheta_pos _).le
      nlinarith [abs_nonneg lam', abs_nonneg s']
    have h4 : 2 * 10 ^ 9 * 3 / Pstar (a r₀) ≤ 120000 * (a r₀ / Pstar (a r₀)) := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hP0.le
      linarith
    have h5 : 0 ≤ a r₀ / Pstar (a r₀) := by positivity
    have h6 : 0 ≤ cutZ β * zA (lam r₀) (cutZ β) (s r₀) :=
      mul_nonneg (by linarith) (innerTheta_pos _).le
    linarith
  · -- `|p'| ≤ C₀/P`
    refine hpb.trans ?_
    apply div_le_div_of_nonneg_right _ hP0.le
    nlinarith [abs_nonneg a', abs_nonneg lam', abs_nonneg s']

set_option maxHeartbeats 16000000 in
/-- **Lemma `zonev3:C1` for the composed middle solutions, `r = μ`.** -/
theorem zoneAt_C1_mu {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ μ' : ℝ}
    (ha : HasDerivAt a 0 r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam 0 r₀)
    (hs : HasDerivAt s 0 r₀) (hμ' : |μ'| ≤ 1)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∀ η ∈ Icc (-cutZ β) (cutZ β), ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η) Φ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η) Φ₁ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) Θ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) Θ₁ r₀ ∧
      |Φ| + |Φ₁| ≤ 1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) *
        thw (lam r₀ * (η - s r₀)) ∧
      |Θ| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) ∧
      |Θ₁| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) := by
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have ha0 : 0 < a r₀ := by linarith
  have hP0 : 0 < Pstar (a r₀) := by nlinarith
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.mp hreg
  have hsolH := hotSol_eventually hreg
  obtain ⟨κD, hκ, hκb⟩ := hot_kappa_C1 ha hμ hl hs hreg hsolH
  obtain ⟨pD, hp, hpb⟩ := hot_edge_temperature_C1 ha hμ hl hs hreg hsolH
  have hPd : HasDerivAt (fun r => Pstar (a r)) 0 r₀ := by
    have := hasDerivAt_Pstar_curve ha ha0
    simpa using this
  refine zone_C1_mu (c := c₀) (Z := cutZ β) (C₀ := 3 * 10 ^ 9) (P := fun r => Pstar (a r))
    (u := fun r => hotU C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (p := fun r => hotPp C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (f := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η)
    (f₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η)
    (d := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η)
    (d₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) hρ₀
    (fun r hr => (hball hr).zoneHyp) (fun r hr => (zoneAt_spec (hball hr)).1)
    (fun r hr => (zoneAt_spec (hball hr)).2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.1)
    (fun r hr => (zoneAt_spec (hball hr)).2.2.2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.2.2.1)
    hreg0.zone_small ha hPd hμ hl hs hκ hp hμ' ?_
  have h1 : |κD| ≤ 2 * 10 ^ 9 / Pstar (a r₀) := by
    refine hκb.trans ?_
    simp only [abs_zero, add_zero, zero_add, mul_zero, zero_div]
    apply div_le_div_of_nonneg_right _ hP0.le
    nlinarith [abs_nonneg μ']
  have h2 : |pD| ≤ 11 / Pstar (a r₀) := by
    refine hpb.trans ?_
    simp only [abs_zero, add_zero, zero_add]
    apply div_le_div_of_nonneg_right _ hP0.le
    nlinarith [abs_nonneg μ']
  have h3 : 2 * 10 ^ 9 / Pstar (a r₀) + 11 / Pstar (a r₀) ≤ 3 * 10 ^ 9 / Pstar (a r₀) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hP0.le
  linarith

/-! ### One-dimensional Lipschitz bounds on a closed window -/

/-- Continuity at the right end of a window from a curve that touches it from inside. -/
lemma continuousWithinAt_of_touch_right {g : ℝ → ℝ} {hi : ℝ}
    (h : ContinuousAt (fun r => g (hi - (r - hi) ^ 2)) hi) :
    ContinuousWithinAt g (Iic hi) hi := by
  have hφ : ContinuousWithinAt (fun x => hi + √(hi - x)) (Iic hi) hi :=
    (continuous_const.add (continuous_const.sub continuous_id).sqrt).continuousWithinAt
  have hφ0 : hi + √(hi - hi) = hi := by simp
  have hcomp := ContinuousAt.comp_continuousWithinAt (g := fun r => g (hi - (r - hi) ^ 2))
    (by rw [hφ0]; exact h) hφ
  refine hcomp.congr (fun x hx => ?_) ?_
  · simp only [Function.comp]
    have hx' : 0 ≤ hi - x := by have := hx.out; linarith
    rw [show hi + √(hi - x) - hi = √(hi - x) by ring, sq_sqrt hx']
    ring_nf
  · simp only [Function.comp, sub_self, sqrt_zero, add_zero]
    ring_nf

/-- Continuity at the left end of a window from a curve that touches it from inside. -/
lemma continuousWithinAt_of_touch_left {g : ℝ → ℝ} {lo : ℝ}
    (h : ContinuousAt (fun r => g (lo + (r - lo) ^ 2)) lo) :
    ContinuousWithinAt g (Ici lo) lo := by
  have hφ : ContinuousWithinAt (fun x => lo + √(x - lo)) (Ici lo) lo :=
    (continuous_const.add (continuous_id.sub continuous_const).sqrt).continuousWithinAt
  have hφ0 : lo + √(lo - lo) = lo := by simp
  have hcomp := ContinuousAt.comp_continuousWithinAt (g := fun r => g (lo + (r - lo) ^ 2))
    (by rw [hφ0]; exact h) hφ
  refine hcomp.congr (fun x hx => ?_) ?_
  · simp only [Function.comp]
    have hx' : 0 ≤ x - lo := by have := hx.out; linarith
    rw [show lo + √(x - lo) - lo = √(x - lo) by ring, sq_sqrt hx']
    ring_nf
  · simp only [Function.comp, sub_self, sqrt_zero, add_zero]
    ring_nf

/-- **A Lipschitz bound on a closed window** `[lo, hi]` from derivative bounds at interior points
and continuity at the ends (supplied by curves touching the ends from inside). -/
lemma lip_of_deriv_window {g : ℝ → ℝ} {lo hi K x₀ x₁ : ℝ} (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc lo hi) (hx₁ : x₁ ∈ Icc lo hi)
    (hd : ∀ x ∈ Ioo lo hi, ∃ g', HasDerivAt g g' x ∧ |g'| ≤ K)
    (hlo : ContinuousAt (fun r => g (lo + (r - lo) ^ 2)) lo)
    (hhi : ContinuousAt (fun r => g (hi - (r - hi) ^ 2)) hi) :
    |g x₁ - g x₀| ≤ K * |x₁ - x₀| := by
  -- continuity on the window
  have hc : ContinuousOn g (Icc lo hi) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · subst h1
      exact (continuousWithinAt_of_touch_left hlo).mono Icc_subset_Ici_self
    rcases eq_or_lt_of_le hx.2 with h2 | h2
    · subst h2
      exact (continuousWithinAt_of_touch_right hhi).mono Icc_subset_Iic_self
    obtain ⟨g', hg', -⟩ := hd x ⟨h1, h2⟩
    exact hg'.continuousAt.continuousWithinAt
  -- a derivative function on the interior
  classical
  set g' : ℝ → ℝ := fun x => if h : x ∈ Ioo lo hi then Classical.choose (hd x h) else 0 with hg'
  have hg'd : ∀ x ∈ Ioo lo hi, HasDerivAt g (g' x) x ∧ |g' x| ≤ K := by
    intro x hx
    simp only [hg', dif_pos hx]
    exact Classical.choose_spec (hd x hx)
  -- the mean value theorem
  have key : ∀ u v, u ∈ Icc lo hi → v ∈ Icc lo hi → u ≤ v → |g v - g u| ≤ K * (v - u) := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with he | hlt
    · subst he; simp
    have hcuv : ContinuousOn g (Icc u v) := hc.mono (Icc_subset_Icc hu.1 hv.2)
    obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcuv
      (fun x hx => (hg'd x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩).1)
    have hb := (hg'd c ⟨lt_of_le_of_lt hu.1 hc'.1, lt_of_lt_of_le hc'.2 hv.2⟩).2
    have hpos : 0 < v - u := by linarith
    rw [hslope, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hb
    exact hb
  rcases le_total x₀ x₁ with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x₁ - x₀)]
    exact key x₀ x₁ hx₀ hx₁ h
  · rw [abs_sub_comm, abs_sub_comm x₁, abs_of_nonneg (by linarith : 0 ≤ x₀ - x₁)]
    exact key x₁ x₀ hx₁ hx₀ h

end ThermoBlowup
