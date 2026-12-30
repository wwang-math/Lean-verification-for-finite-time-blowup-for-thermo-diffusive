/-
# Lemma `zonev3:C1` along general parameter curves

`zone_C1` and `zoneAt_C1` (`ZoneC1.lean`, `InputFamily.lean`) differentiate the middle solution
along curves with `μ' = 0`. Along a general curve of `(a, μ, λ, s)` the only change is the
forcing coefficient `β₃ = (μ'P - 2μP')/P³` of the differentiated equations, which still satisfies
`|β₃| ≤ 2C₀/P²` when `|μ'| ≤ C₀` and `μ ≤ 1/2`; the core estimate `c1_core` is abstract in
`β₁, β₂, β₃`, so the same bounds hold.
-/
import ThermoBlowup.InputFamily

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

lemma zParD_bounds_gen (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {a' P' μ' : ℝ} (ha' : |a'| ≤ 1)
    (hP' : |P'| ≤ C₀ * P) (hμ' : |μ'| ≤ C₀) (hμh : μ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc (-Z) Z) :
    |(zParD a P μ a' P' μ').1 + (zParD a P μ a' P' μ').2.1 * (t - c)| ≤
        3 / 2 * (C₀ + 13) * (a / P) ∧
      |(zParD a P μ a' P' μ').2.1| ≤ (1 + 2 * C₀) * (a / P) / P ∧
      |(zParD a P μ a' P' μ').2.2| ≤ 2 * C₀ / P ^ 2 := by
  have hP := H.P_pos
  have hPge := H.P_ge
  have ha := H.ha
  have hC := H.hC₀
  have hμ1 := H.hμ2
  have hμ0 := H.hμ1
  have hZP := H.Z_div_P
  have hc := abs_le.mp H.hc
  have hiP := H.inv_P_le
  have hρ := H.rho_pos
  have hP'0 : 0 ≤ C₀ * P := (abs_nonneg _).trans hP'
  simp only [zParD]
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hP2 : 0 < P ^ 2 := pow_pos hP 2
  have hP3 : 0 < P ^ 3 := pow_pos hP 3
  have hnum1 : |a' * P - a * P'| ≤ P + a * (C₀ * P) := by
    have h1 : |a' * P| ≤ P := by rw [abs_mul, abs_of_pos hP]; nlinarith [abs_nonneg a']
    have h2 : |a * P'| ≤ a * (C₀ * P) := by
      rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_mul_of_nonneg_left hP' ha0
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hnum2 : |a' * P - 2 * a * P'| ≤ P + 2 * a * (C₀ * P) := by
    have h1 : |a' * P| ≤ P := by rw [abs_mul, abs_of_pos hP]; nlinarith [abs_nonneg a']
    have h2 : |2 * a * P'| ≤ 2 * a * (C₀ * P) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a)]
      exact mul_le_mul_of_nonneg_left hP' (by linarith)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hb1 : |(a' * P - a * P') / P ^ 2| ≤ (1 + C₀) * (a / P) := by
    rw [abs_div, abs_of_pos hP2, div_le_iff₀ hP2]
    have e : (1 + C₀) * (a / P) * P ^ 2 = a * P + a * (C₀ * P) := by field_simp
    rw [e]
    have : P ≤ a * P := le_mul_of_one_le_left hP.le ha
    linarith
  have hb2 : |(a' * P - 2 * a * P') / P ^ 3| ≤ (1 + 2 * C₀) * (a / P) / P := by
    rw [abs_div, abs_of_pos hP3, div_le_iff₀ hP3]
    have e : (1 + 2 * C₀) * (a / P) / P * P ^ 3 = a * P + 2 * a * (C₀ * P) := by field_simp
    rw [e]
    have : P ≤ a * P := le_mul_of_one_le_left hP.le ha
    linarith
  have hb3 : |(μ' * P - 2 * μ * P') / P ^ 3| ≤ 2 * C₀ / P ^ 2 := by
    rw [abs_div, abs_of_pos hP3, div_le_iff₀ hP3]
    have e : 2 * C₀ / P ^ 2 * P ^ 3 = 2 * (C₀ * P) := by field_simp
    rw [e]
    have h1 : |μ' * P| ≤ C₀ * P := by
      rw [abs_mul, abs_of_pos hP]; exact mul_le_mul_of_nonneg_right hμ' hP.le
    have h2 : |2 * μ * P'| ≤ C₀ * P := by
      rw [abs_mul, abs_mul, abs_of_nonneg hμ0, abs_two]
      have h3 : 2 * μ ≤ 1 := by linarith
      have h4 : 2 * μ * |P'| ≤ 1 * (C₀ * P) :=
        mul_le_mul h3 hP' (abs_nonneg _) (by norm_num)
      linarith
    have h5 := abs_sub (μ' * P) (2 * μ * P')
    linarith
  refine ⟨?_, hb2, hb3⟩
  have htc : |t - c| ≤ 2 * Z := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h2 : |(a' * P - 2 * a * P') / P ^ 3 * (t - c)| ≤ (1 + 2 * C₀) * (a / P) / 5 := by
    rw [abs_mul]
    have h3 : (1 + 2 * C₀) * (a / P) / P * (2 * Z) ≤ (1 + 2 * C₀) * (a / P) / 5 := by
      have : 2 * Z / P ≤ 1 / 5 := by rw [div_le_iff₀ hP]; linarith [H.hZP]
      have e : (1 + 2 * C₀) * (a / P) / P * (2 * Z) = (1 + 2 * C₀) * (a / P) * (2 * Z / P) := by
        ring
      rw [e]
      have h4 : 0 ≤ (1 + 2 * C₀) * (a / P) := by positivity
      nlinarith
    exact (mul_le_mul hb2 htc (abs_nonneg _) (by positivity)).trans h3
  calc _ ≤ |(a' * P - a * P') / P ^ 2| + |(a' * P - 2 * a * P') / P ^ 3 * (t - c)| :=
        abs_add_le _ _
    _ ≤ (1 + C₀) * (a / P) + (1 + 2 * C₀) * (a / P) / 5 := add_le_add hb1 h2
    _ ≤ 3 / 2 * (C₀ + 13) * (a / P) := by nlinarith

end ZoneHyp

set_option maxHeartbeats 16000000 in
/-- **Lemma `zonev3:C1` along a general curve** (`μ'` arbitrary with `|μ'| ≤ C₀`, `μ ≤ 1/2`). -/
theorem zone_C1_gen {ν c Z C₀ r₀ ρ₀ : ℝ} {a P μ lam s u p : ℝ → ℝ}
    {a' P' μ' lam' s' κ' p' : ℝ} {f f₁ d d₁ : ℝ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hH : ∀ r ∈ ball r₀ ρ₀, ZoneHyp ν (a r) (P r) (μ r) c Z (s r) (lam r) C₀ (u r) (p r))
    (hsol : ∀ r ∈ ball r₀ ρ₀, ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) (fun η => f η r)
      (fun η => f₁ η r) (fun η => d η r) (fun η => d₁ η r))
    (hf0 : ∀ r ∈ ball r₀ ρ₀, f Z r = zA (lam r) Z (s r))
    (hf₁0 : ∀ r ∈ ball r₀ ρ₀, f₁ Z r = -(u r * zA (lam r) Z (s r)))
    (hd0 : ∀ r ∈ ball r₀ ρ₀, d Z r = 2 * log (lam r))
    (hd₁0 : ∀ r ∈ ball r₀ ρ₀, d₁ Z r = p r - u r * zA (lam r) Z (s r))
    (hsm : 5000 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ^ 3 ≤ 1)
    (ha : HasDerivAt a a' r₀) (hP : HasDerivAt P P' r₀) (hμ : HasDerivAt μ μ' r₀)
    (hlam : HasDerivAt lam lam' r₀) (hs : HasDerivAt s s' r₀)
    (hκ : HasDerivAt (fun r => u r - lam r * √(innerF (zA (lam r) Z (s r))) /
      zA (lam r) Z (s r)) κ' r₀)
    (hp : HasDerivAt p p' r₀)
    (ha' : |a'| ≤ 1) (hlam' : |lam'| ≤ 1) (hs' : |s'| ≤ 1) (hP' : |P'| ≤ C₀ * P r₀)
    (hκ' : |κ'| ≤ C₀ * (Z * zA (lam r₀) Z (s r₀) + a r₀ / P r₀)) (hp' : |p'| ≤ C₀ / P r₀)
    (hμ' : |μ'| ≤ C₀) (hμh : μ r₀ ≤ 1 / 2) :
    ∀ η ∈ Icc (-Z) Z, ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => f η r) Φ r₀ ∧ HasDerivAt (fun r => f₁ η r) Φ₁ r₀ ∧
      HasDerivAt (fun r => d η r) Θ r₀ ∧ HasDerivAt (fun r => d₁ η r) Θ₁ r₀ ∧
      HasDerivAt (fun r => innerTheta (lam r * (η - s r)))
        (zPhi0 (lam r₀) (s r₀) lam' s' η) r₀ ∧
      HasDerivAt (fun r => lam r * -√(innerF (innerTheta (lam r * (η - s r)))))
        (zPhi01 (lam r₀) (s r₀) lam' s' η) r₀ ∧
      |Φ - zPhi0 (lam r₀) (s r₀) lam' s' η| + |Φ₁ - zPhi01 (lam r₀) (s r₀) lam' s' η| ≤
        10000 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ^ 4 * thw (lam r₀ * (η - s r₀)) ∧
      |Θ - 2 * (lam' / lam r₀)| ≤ 20 * (C₀ + 13) * zEps (a r₀) (P r₀) Z * Z ∧
      |Θ₁| ≤ 10 * (C₀ + 13) * zEps (a r₀) (P r₀) Z := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  have H₀ := hH r₀ hr₀
  -- the derivative of `u = κ + λ√F(A)/A`
  have hAd : HasDerivAt (fun r => zA (lam r) Z (s r)) (zAD (lam r₀) Z (s r₀) lam' s') r₀ :=
    hasDerivAt_zPhi0_r hlam hs Z
  have hApos : ∀ r, 0 < zA (lam r) Z (s r) := fun r => innerTheta_pos _
  have hFd := (hasDerivAt_innerF (zA (lam r₀) Z (s r₀))).comp r₀ hAd
  have hsqd := hFd.sqrt (innerF_pos (hApos r₀)).ne'
  have hgd := (hlam.mul hsqd).div hAd (hApos r₀).ne'
  obtain ⟨g', hg'⟩ : ∃ g', HasDerivAt (fun r => lam r * √(innerF (zA (lam r) Z (s r))) /
      zA (lam r) Z (s r)) g' r₀ := ⟨_, hgd⟩
  have hu : HasDerivAt u (κ' + g') r₀ := by
    have h := hκ.add hg'
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp
  -- `g'A + gA' = -∂_rF₀'(Z)`
  have hgA : g' * zA (lam r₀) Z (s r₀) + lam r₀ * √(innerF (zA (lam r₀) Z (s r₀))) /
      zA (lam r₀) Z (s r₀) * zAD (lam r₀) Z (s r₀) lam' s' =
      -zPhi01 (lam r₀) (s r₀) lam' s' Z := by
    have h1 := hg'.mul hAd
    have h2 := (hasDerivAt_zPhi01_r hlam hs Z).neg
    have h3 : HasDerivAt (fun r => lam r * √(innerF (zA (lam r) Z (s r))) /
        zA (lam r) Z (s r) * zA (lam r) Z (s r)) (-zPhi01 (lam r₀) (s r₀) lam' s' Z) r₀ := by
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      show lam r * √(innerF (zA (lam r) Z (s r))) / zA (lam r) Z (s r) * zA (lam r) Z (s r) =
        -(lam r * -√(innerF (innerTheta (lam r * (Z - s r)))))
      rw [div_mul_cancel₀ _ (hApos r).ne']
      simp [zA]
    exact h1.unique h3
  obtain ⟨Φ, Φ₁, Θ, Θ₁, hder, hvar, hΦZ, hΦ₁Z, hΘZ, hΘ₁Z⟩ :=
    zone_param_deriv hρ₀ hH hsol hf0 hf₁0 hd0 hd₁0 ha hP hμ hlam hs hu hp
  -- the edge bounds
  have hZ := H₀.hZ
  have hZ0 : 0 < Z := H₀.Z_pos
  have hC := H₀.hC₀
  have hP0 := H₀.P_pos
  have hρ0 := H₀.rho_pos
  have hiP := H₀.inv_P_le
  have hZmem : Z ∈ Icc (-Z) Z := ⟨by linarith, le_rfl⟩
  obtain ⟨hsA1, hsA2⟩ := H₀.sqrtF_A
  have hA0 := H₀.A_pos
  have hAZ := H₀.hAZ
  have hκ0 := H₀.kappa_le
  set A₀ := zA (lam r₀) Z (s r₀) with hA₀
  set WZ := √(innerF A₀) with hWZ
  set ρ := a r₀ / P r₀ with hρdef
  have hWZ0 : 0 < WZ := sqrt_pos.mpr (innerF_pos hA0)
  have hWZt : thw (lam r₀ * (Z - s r₀)) = WZ := rfl
  have hZA : Z * A₀ ≤ ρ := by linarith
  have hDZ : |lam' * (Z - s r₀) - lam r₀ * s'| ≤ Z + 3 := by
    have hss := abs_le.mp H₀.hs
    have hl0 := H₀.lam_pos
    have h1 : |Z - s r₀| ≤ Z + 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |lam' * (Z - s r₀)| ≤ Z + 1 := by
      rw [abs_mul]
      have := mul_le_mul hlam' h1 (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |lam r₀ * s'| ≤ 2 := by
      rw [abs_mul, abs_of_pos hl0]
      have := mul_le_mul H₀.hlam2 hs' (abs_nonneg _) (by norm_num)
      linarith
    have h4 := abs_sub (lam' * (Z - s r₀)) (lam r₀ * s')
    linarith
  have hAD : |zAD (lam r₀) Z (s r₀) lam' s'| ≤ WZ * (Z + 3) := by
    rw [zAD, abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hDZ hWZ0.le
  have hΨ₁Z : Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z = -(κ' * A₀ + (u r₀ - lam r₀ * WZ / A₀) *
      zAD (lam r₀) Z (s r₀) lam' s') := by
    rw [hΦ₁Z]; linarith [hgA]
  have hb₁ : |Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z| ≤
      4 * (C₀ + 13) * ρ * Z * thw (lam r₀ * (Z - s r₀)) := by
    rw [hΨ₁Z, abs_neg, hWZt]
    have h1 : |κ'| ≤ 2 * C₀ * ρ := by
      have : C₀ * (Z * A₀ + ρ) ≤ C₀ * (ρ + ρ) := mul_le_mul_of_nonneg_left (by linarith) hC
      linarith
    have h2 : |κ' * A₀| ≤ 2 * C₀ * ρ * (5 / 2 * WZ) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul h1 (by linarith) hA0.le (by positivity)
    have h3 : |(u r₀ - lam r₀ * WZ / A₀) * zAD (lam r₀) Z (s r₀) lam' s'| ≤
        2 * C₀ * ρ * (WZ * (Z + 3)) := by
      rw [abs_mul]
      exact mul_le_mul hκ0 hAD (abs_nonneg _) (by positivity)
    have h4 := abs_add_le (κ' * A₀) ((u r₀ - lam r₀ * WZ / A₀) * zAD (lam r₀) Z (s r₀) lam' s')
    have h5 : 2 * C₀ * ρ * (5 / 2 * WZ) + 2 * C₀ * ρ * (WZ * (Z + 3)) ≤
        4 * (C₀ + 13) * ρ * Z * WZ := by
      have e : 2 * C₀ * ρ * (5 / 2 * WZ) + 2 * C₀ * ρ * (WZ * (Z + 3)) =
          C₀ * ρ * WZ * (2 * Z + 11) := by ring
      rw [e]
      have h6 : 0 ≤ C₀ * ρ * WZ := by positivity
      have h7 : C₀ * ρ * WZ * (2 * Z + 11) ≤ C₀ * ρ * WZ * (4 * Z) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      have h8 : 0 ≤ 13 * ρ * WZ * (4 * Z) := by positivity
      nlinarith
    linarith
  have hb₂ : |Θ₁ Z| ≤ (C₀ + 13) * ρ := by
    have e : Θ₁ Z = p' + (Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z) +
        zPhi01 (lam r₀) (s r₀) lam' s' Z := by rw [hΘ₁Z, hΦ₁Z]; ring
    rw [e]
    have h2 := (H₀.zPhi_bounds hlam' hs' hZmem).2
    rw [hWZt] at h2 hb₁
    have hZW : Z * WZ ≤ ρ := by
      have := mul_le_mul_of_nonneg_left hsA2 hZ0.le
      linarith
    have hKρ : (C₀ + 13) * ρ ≤ 1 / 1000 := by
      have h3 := H₀.C₀rho_small
      linarith
    have h3 : 4 * (C₀ + 13) * ρ * Z * WZ ≤ ρ / 250 := by
      have e2 : 4 * (C₀ + 13) * ρ * Z * WZ = 4 * ((C₀ + 13) * ρ) * (Z * WZ) := by ring
      rw [e2]
      have := mul_le_mul hKρ hZW (by positivity) (by norm_num)
      linarith
    have h4 : |p'| ≤ C₀ * ρ := by
      have e3 : C₀ / P r₀ = C₀ * (1 / P r₀) := by ring
      rw [e3] at hp'
      exact hp'.trans (mul_le_mul_of_nonneg_left hiP hC)
    have h5 := abs_add_le (p' + (Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z))
      (zPhi01 (lam r₀) (s r₀) lam' s' Z)
    have h6 := abs_add_le p' (Φ₁ Z - zPhi01 (lam r₀) (s r₀) lam' s' Z)
    linarith
  have hbb := fun t (ht : t ∈ Icc (-Z) Z) => H₀.zParD_bounds_gen ha' hP' hμ' hμh ht
  have hcore := H₀.c1_core hsm (hsol r₀ hr₀) (hf0 r₀ hr₀) (hf₁0 r₀ hr₀) (hd0 r₀ hr₀)
    (hd₁0 r₀ hr₀) hlam' hs' (fun t ht => (hbb t ht).1) (hbb Z hZmem).2.1 (hbb Z hZmem).2.2
    hvar (by rw [hΦZ]; rfl) hΘZ hb₁ hb₂
  intro η hη
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hder η hη
  exact ⟨Φ η, Φ₁ η, Θ η, Θ₁ η, hd1, hd2, hd3, hd4, hasDerivAt_zPhi0_r hlam hs η,
    hasDerivAt_zPhi01_r hlam hs η, hcore η hη⟩


set_option maxHeartbeats 16000000 in
/-- **Lemma `zonev3:C1` for the composed middle solutions along a general curve** of
`(a, μ, λ, s)` with `|a'|, |μ'|, |λ'|, |s'| ≤ 1` and `μ ≤ 1/2`. -/
theorem zoneAt_C1_gen {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀) (ha' : |a'| ≤ 1) (hμ' : |μ'| ≤ 1) (hl' : |lam'| ≤ 1) (hs' : |s'| ≤ 1)
    (hμh : μ r₀ ≤ 1 / 2)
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
  have hH3 : |a'| + |μ'| + |lam'| + |s'| ≤ 4 := by linarith
  refine zone_C1_gen (c := c₀) (Z := cutZ β) (C₀ := 3 * 10 ^ 9) (P := fun r => Pstar (a r))
    (u := fun r => hotU C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (p := fun r => hotPp C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (f := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η)
    (f₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η)
    (d := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η)
    (d₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) hρ₀
    (fun r hr => (hball hr).zoneHyp) (fun r hr => (zoneAt_spec (hball hr)).1)
    (fun r hr => (zoneAt_spec (hball hr)).2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.1)
    (fun r hr => (zoneAt_spec (hball hr)).2.2.2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.2.2.1)
    hreg0.zone_small ha hPd hμ hl hs hκ hp ha' hl' hs' ?_ ?_ ?_ (by linarith) hμh
  · -- `|P'| ≤ C₀P`
    rw [abs_mul, abs_of_pos (PstarD_pos ha0)]
    have h1 := PstarD_le (by linarith) (by nlinarith : (4 : ℝ) ≤ Pstar (a r₀))
    have h2 : PstarD (a r₀) * |a'| ≤ Pstar (a r₀) * 1 :=
      mul_le_mul h1 ha' (abs_nonneg _) hP0.le
    nlinarith
  · -- `|κ'| ≤ C₀(ZA + a/P)`
    refine hκb.trans ?_
    have h1 : 2 * 10 ^ 9 * (|a'| + |μ'| + |lam'| + |s'|) / Pstar (a r₀) ≤
        2 * 10 ^ 9 * 4 / Pstar (a r₀) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH3 (by norm_num)) hP0.le
    have h2 : 2 * a r₀ * |a'| / Pstar (a r₀) ≤ 2 * (a r₀ / Pstar (a r₀)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg a']) hP0.le
    have h3 : 3 * cutZ β * zA (lam r₀) (cutZ β) (s r₀) * (|lam'| + |s'|) ≤
        6 * (cutZ β * zA (lam r₀) (cutZ β) (s r₀)) := by
      have : 0 ≤ cutZ β * zA (lam r₀) (cutZ β) (s r₀) :=
        mul_nonneg (by linarith) (innerTheta_pos _).le
      nlinarith [abs_nonneg lam', abs_nonneg s']
    have h4 : 2 * 10 ^ 9 * 4 / Pstar (a r₀) ≤ 160000 * (a r₀ / Pstar (a r₀)) := by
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
    nlinarith [abs_nonneg a', abs_nonneg μ', abs_nonneg lam', abs_nonneg s']


end ThermoBlowup
