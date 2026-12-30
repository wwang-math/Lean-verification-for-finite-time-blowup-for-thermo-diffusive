import ThermoBlowup.InnerFinite

/-!
# The fast eigenvalue, the five eigenvalues and the reduced strip: `fasttransferv4:ordinary`,
`fasttransferv4:theorem`, `frozenallv4:five`, `frozenallv4:strip`, `directv4:actual`

* Lemma `fasttransferv4:ordinary`: `fast_ordinary_chain` (equation
  `fasttransferv4:ordinary-bound`, `‖(z - 𝓛)⁻¹‖ ≤ C'/R + C''P²M_z/R²`), `fast_ordinary_scale`
  (`P²/R² ≤ a²⁴/P²` for `R ≥ P²a⁻¹²`).
* Theorem `fasttransferv4:theorem`: `fast_circle_positive` (`|w - Ω₁| ≤ ρ < Ω₁/4 ⟹ Re w ≥ 3Ω₁/4`),
  `fast_projection_chain` (`ρP²·C/P² = ρC`).
* Theorem `frozenallv4:five`: `amp_eigenvalue_positive`, `fast_eigenvalue_positive`.
* Proposition `frozenallv4:strip`: `cauchy_strip_chain`, `inv_le_rpow_three_quarters`
  (`R⁻¹ ≤ R^{-3/4}` for `R ≥ 1`), `resolvent_power_norms` (`‖R²‖ ≤ ‖R‖²`, `‖2R³‖ ≤ 2‖R‖³`),
  `rpow_power_identity`.
* Corollary `directv4:actual`: `flux_nonpos_of_deriv` (`(m_νU₀')' < 0`, `m_νU₀'(0) = 0` ⟹
  `m_νU₀' ≤ 0`), `cold_E_small` (`P^{2-M} ≤ P^{-L}/P` for `M ≥ L + 3`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `fasttransferv4:ordinary` -/

/-- **Lemma `fasttransferv4:ordinary`, equation `fasttransferv4:ordinary-bound`.** With the scalar
norms `≤ C/R`, `‖√r‖ ≤ CP`, `‖v₀‖ ≤ ‖Γ‖g + L(‖Γ‖ + ‖𝒦‖)g`, `‖h‖ ≤ M‖√r‖‖v₀‖`,
`‖u‖ ≤ ‖Φ‖g + ν‖Φ‖‖√r‖‖h‖` and `‖v‖ ≤ ‖v₀‖ + ‖𝒦‖‖√r‖‖h‖`:
`‖u‖ + ‖v‖ ≤ (C + C(1 + 2L))g/R + (ν + 1)C⁴(1 + 2L)P²Mg/R²`. -/
theorem fast_ordinary_chain {nΦ nΓ nK nsr nv0 nh nu nv g C R P M L ν : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hM : 0 ≤ M) (hL : 0 ≤ L) (hν : 0 ≤ ν) (hg : 0 ≤ g)
    (hΦ0 : 0 ≤ nΦ) (hK0 : 0 ≤ nK) (hsr0 : 0 ≤ nsr) (hnh0 : 0 ≤ nh)
    (hΦ : nΦ ≤ C / R) (hΓ : nΓ ≤ C / R) (hK : nK ≤ C / R) (hsr : nsr ≤ C * P)
    (hv0 : nv0 ≤ nΓ * g + L * (nΓ + nK) * g) (hh : nh ≤ M * (nsr * nv0))
    (hu : nu ≤ nΦ * g + ν * (nΦ * (nsr * nh))) (hv : nv ≤ nv0 + nK * (nsr * nh)) :
    nu + nv ≤ (C + C * (1 + 2 * L)) * g / R + (ν + 1) * C ^ 4 * (1 + 2 * L) * P ^ 2 * M * g / R ^ 2 := by
  set A := C * (1 + 2 * L) * g / R with hA
  set T := C ^ 4 * (1 + 2 * L) * P ^ 2 * M * g / R ^ 2 with hT
  have hA0 : 0 ≤ A := by positivity
  have hv0' : nv0 ≤ A := by
    have h1 : nΓ * g ≤ C / R * g := mul_le_mul_of_nonneg_right hΓ hg
    have h2 : L * (nΓ + nK) * g ≤ L * (C / R + C / R) * g := by
      apply mul_le_mul_of_nonneg_right _ hg
      exact mul_le_mul_of_nonneg_left (by linarith) hL
    have e : C / R * g + L * (C / R + C / R) * g = A := by rw [hA]; ring
    linarith
  have hh' : nh ≤ M * (C * P * A) := by
    have h1 : nsr * nv0 ≤ C * P * A := by
      rcases le_or_gt 0 nv0 with hv0n | hv0n
      · exact mul_le_mul hsr hv0' hv0n (by positivity)
      · have : nsr * nv0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsr0 hv0n.le
        have : 0 ≤ C * P * A := by positivity
        linarith
    exact hh.trans (mul_le_mul_of_nonneg_left h1 hM)
  have hT' : C / R * (C * P * (M * (C * P * A))) = T := by
    rw [hT, hA]; field_simp
  have hterm : ∀ n : ℝ, 0 ≤ n → n ≤ C / R → n * (nsr * nh) ≤ T := by
    intro n hn0 hn
    have h1 : nsr * nh ≤ C * P * (M * (C * P * A)) := mul_le_mul hsr hh' hnh0 (by positivity)
    have h2 : n * (nsr * nh) ≤ C / R * (C * P * (M * (C * P * A))) :=
      mul_le_mul hn h1 (mul_nonneg hsr0 hnh0) (by positivity)
    linarith
  have hu' : nu ≤ C / R * g + ν * T := by
    have h1 := mul_le_mul_of_nonneg_right hΦ hg
    have h2 := mul_le_mul_of_nonneg_left (hterm nΦ hΦ0 hΦ) hν
    linarith
  have hv' : nv ≤ A + T := by
    have h1 := hterm nK hK0 hK
    linarith
  have e : (C + C * (1 + 2 * L)) * g / R = C / R * g + A := by rw [hA]; ring
  have e2 : (ν + 1) * C ^ 4 * (1 + 2 * L) * P ^ 2 * M * g / R ^ 2 = ν * T + T := by rw [hT]; ring
  rw [e, e2]
  linarith

/-- **Lemma `fasttransferv4:ordinary`.** For `R ≥ P²/a¹²` (`a, P > 0`): `P²/R² ≤ a²⁴/P²`, so a
bounded Birman–Schwinger inverse gives `Ca²⁴/P²`. -/
theorem fast_ordinary_scale {P R a : ℝ} (hP : 0 < P) (ha : 0 < a) (hR : P ^ 2 / a ^ 12 ≤ R) :
    P ^ 2 / R ^ 2 ≤ a ^ 24 / P ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (P ^ 2 / a ^ 12) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
  have e : (P ^ 2 / a ^ 12) ^ 2 * a ^ 24 = P ^ 4 := by field_simp
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ a ^ 24)
  nlinarith

/-! ### Theorem `fasttransferv4:theorem` -/

/-- **Theorem `fasttransferv4:theorem`, the contour `𝒞_f`.** If `|w - Ω₁| ≤ ρ < Ω₁/4`
(`Ω₁ > 0`), then `Re w ≥ 3Ω₁/4 > 0`. -/
theorem fast_circle_positive {w : ℂ} {Ω ρ : ℝ} (hρ : ρ < Ω / 4) (hw : ‖w - Ω‖ ≤ ρ) :
    3 * Ω / 4 ≤ w.re := by
  have h1 : |(w - Ω).re| ≤ ‖w - Ω‖ := Complex.abs_re_le_norm _
  have h2 : (w - (Ω : ℂ)).re = w.re - Ω := by simp
  rw [h2] at h1
  have := (abs_le.mp (h1.trans hw)).1
  linarith

/-- **Theorem `fasttransferv4:theorem`, equation `fasttransferv4:contour`.** The circle has radius
`ρP²` and the resolvent is `≤ C/P²` there, so `‖Π_f‖ ≤ ρP²·C/P² = ρC`. -/
theorem fast_projection_chain {ρ P C : ℝ} (hP : 0 < P) : ρ * P ^ 2 * (C / P ^ 2) = ρ * C := by
  field_simp

/-! ### Theorem `frozenallv4:five` -/

/-- **Theorem `frozenallv4:five`, `λ_amp > 0`.** `λ_amp = ν⁻¹μ(1 + ε)` with `|ε| < 1`, `ν, μ > 0`. -/
theorem amp_eigenvalue_positive {lam ν μ ε : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (hε : |ε| < 1)
    (h : lam = ν⁻¹ * μ * (1 + ε)) : 0 < lam := by
  have : 0 < 1 + ε := by linarith [neg_abs_le ε]
  rw [h]; positivity

/-- **Theorem `frozenallv4:five`, `λ_f > 0`.** `|λ_f/P² - Ω₁| ≤ N/P < Ω₁` (`P > 0`) gives
`λ_f > 0`. -/
theorem fast_eigenvalue_positive {lf P Ω N : ℝ} (hP : 0 < P) (h : |lf / P ^ 2 - Ω| ≤ N / P)
    (hN : N / P < Ω) : 0 < lf := by
  have h1 := (abs_le.mp h).1
  have h2 : 0 < lf / P ^ 2 := by linarith
  have := mul_pos h2 (by positivity : (0 : ℝ) < P ^ 2)
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-! ### Proposition `frozenallv4:strip` -/

/-- **Proposition `frozenallv4:strip`, the Cauchy formula.** For `|z| ≤ R/2` and `|w| = R`:
`R·N/(R - |z|) ≤ 2N`. -/
theorem cauchy_strip_chain {R N z : ℝ} (hR : 0 < R) (hN : 0 ≤ N) (hz : z ≤ R / 2) :
    R * (N / (R - z)) ≤ 2 * N := by
  have hd : 0 < R - z := by linarith
  rw [mul_div_assoc', div_le_iff₀ hd]
  nlinarith

/-- **Proposition `frozenallv4:strip`.** For `R ≥ 1`: `R⁻¹ ≤ R^{-3/4}`. -/
theorem inv_le_rpow_three_quarters {R : ℝ} (hR : 1 ≤ R) : R⁻¹ ≤ R ^ (-((3 : ℝ) / 4)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)

/-- **Proposition `frozenallv4:strip`, equation `frozenallv4:derivatives`.** Since
`∂R = -R²` and `∂²R = 2R³`: `‖R²‖ ≤ ‖R‖²` and `‖2R³‖ ≤ 2‖R‖³`. -/
theorem resolvent_power_norms {A : Type*} [NormedRing A] (R : A) :
    ‖R * R‖ ≤ ‖R‖ ^ 2 ∧ ‖(2 : A) * (R * R * R)‖ ≤ ‖(2 : A)‖ * ‖R‖ ^ 3 := by
  constructor
  · calc ‖R * R‖ ≤ ‖R‖ * ‖R‖ := norm_mul_le _ _
      _ = ‖R‖ ^ 2 := by ring
  · calc ‖(2 : A) * (R * R * R)‖ ≤ ‖(2 : A)‖ * ‖R * R * R‖ := norm_mul_le _ _
      _ ≤ ‖(2 : A)‖ * (‖R‖ * ‖R‖ * ‖R‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          calc ‖R * R * R‖ ≤ ‖R * R‖ * ‖R‖ := norm_mul_le _ _
            _ ≤ ‖R‖ * ‖R‖ * ‖R‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖(2 : A)‖ * ‖R‖ ^ 3 := by ring

/-- **Proposition `frozenallv4:strip`.** `(x^{-3/4})^{j+1} = x^{-3(j+1)/4}` for `x > 0`. -/
theorem rpow_power_identity {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (x ^ (-((3 : ℝ) / 4))) ^ (j + 1) = x ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

/-! ### Corollary `directv4:actual` -/

/-- **Corollary `directv4:actual`, the cold fuel is decreasing.** If `g = m_νU₀'` has
`g' ≤ 0` on `[0, X]` and `g(0) = 0`, then `g ≤ 0` on `[0, X]`. -/
theorem flux_nonpos_of_deriv {g g' : ℝ → ℝ} {X : ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hneg : ∀ x ∈ Icc 0 X, g' x ≤ 0) (h0 : g 0 = 0) : ∀ x ∈ Icc 0 X, g x ≤ 0 := by
  have hanti : AntitoneOn g (Icc 0 X) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 X)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    exact hneg x (interior_subset hx)
  intro x hx
  have h := hanti ⟨le_refl 0, le_trans hx.1 hx.2⟩ hx hx.1
  rw [h0] at h
  exact h

/-- **Corollary `directv4:actual`, the cold reaction.** For `P ≥ 1` and `M ≥ L + 3`:
`P^{2-M} ≤ P^{-L}/P`, so `sup E ≤ CP^{2-M} = o(μ)`. -/
theorem cold_E_small {P M L : ℝ} (hP : 1 ≤ P) (hM : L + 3 ≤ M) : P ^ (2 - M) ≤ P ^ (-L) / P := by
  have hP0 : 0 < P := by linarith
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP0]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

end ThermoBlowup
