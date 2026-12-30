import ThermoBlowup.SemigroupVOC

/-!
# The estimate chains of `uc8:E3frame`, `fimiv7:cutprepared`, `rc9:initialstate` and the
logarithmic derivative in `fimiv7:allpairinterface`

The analytic inputs (the reduced-resolvent bounds of `uc8:Sj`, `(uc8:Dbound)`, `(uc8:rj)`,
`(uc8:hY)`, the cutoff estimates of `cutresv6:small`, the hot profile bounds, the cut choices
`(K1)`, `(K2)` and the smallness of the initial amplitudes) are hypotheses; the proofs below are
the inequality chains of the paper, with the polynomial factors `N(a)` replaced by one constant
`N ≥ 1` and all constants explicit.

* `logderiv_sum_bound`, `allpair_logderiv` (Corollary `fimiv7:allpairinterface`): `𝒜 =
  M₀²β^{2-2p} + (ρK₊)^pβ^{-p}` has `|𝒜'/𝒜| ≤ 2c₁ + (|2 - 2p| + |p|)c₂` when
  `|M₀'/M₀| ≤ c₁`, `|β'/β| ≤ c₂`.
* `E3_DY`, `E3_drift`, `E3_reaction`, `E3_Fa`, `E3_mu`, `E3_total` (Proposition `uc8:E3frame`):
  the three terms and the `μ̇` term, each `≤ Kϖa²(a_X + a_𝒢/√P)`, and their sum.
* `cut_annulus_weight`, `cut_power_small`, `cut_far_weight`, `cutprepared_assembly`
  (Lemma `fimiv7:cutprepared`): `(1+x)^{-J}(A/Ξ² + B(1+x)^m/Ξ) ≤ AΞ^{-J-2} + 3^mBΞ^{m-J-1}` on
  `Ξ ≤ x ≤ 2Ξ`; `Ξ^{-γ} ≤ P^{-Aγ}` for `Ξ ≥ P^A`; `(1+x)^{-J}P^{-B}(1+x)^{5/2} ≤ P^{-B}` for
  `J ≥ 5/2`; and `√P·G + 0 + P^H·T ≤ P^{-H'}`.
* `initialstate_W_norm`, `initialstate_k_bound`, `initialstate_c_bound`
  (Proposition `rc9:initialstate`): `‖Σⱼαⱼχⱼ + q - (ℓq)F_a‖ ≤ Σⱼ|αⱼ|‖χⱼ‖ + ‖q‖ + |ℓq|‖F_a‖`,
  `|Σⱼαⱼcⱼ + ℓq| ≤ Σⱼ|αⱼ||cⱼ| + |ℓq|`, and `|c| ≤ 2a|b₀| + |h'| ≤ (2a + 1)Δ ≤ ½N_cΔ`.
-/

namespace ThermoBlowup

/-! ### `fimiv7:allpairinterface` -/

/-- The logarithmic derivative of a sum of positive functions is a convex combination of the
logarithmic derivatives. -/
theorem logderiv_sum_bound {A₁ A₂ X Y K : ℝ} (h1 : 0 < A₁) (h2 : 0 < A₂) (hX : |X| ≤ K)
    (hY : |Y| ≤ K) : |(A₁ * X + A₂ * Y) / (A₁ + A₂)| ≤ K := by
  have hA : (0 : ℝ) < A₁ + A₂ := by linarith
  rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
  calc |A₁ * X + A₂ * Y| ≤ |A₁ * X| + |A₂ * Y| := abs_add_le _ _
    _ = A₁ * |X| + A₂ * |Y| := by rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
    _ ≤ A₁ * K + A₂ * K := add_le_add (mul_le_mul_of_nonneg_left hX h1.le)
        (mul_le_mul_of_nonneg_left hY h2.le)
    _ = K * (A₁ + A₂) := by ring

/-- **Corollary `fimiv7:allpairinterface`, the logarithmic derivative of `𝒜`.** -/
theorem allpair_logderiv {M₀ β : ℝ → ℝ} {M₀' β' a p c₁ c₂ ρK : ℝ}
    (hM : HasDerivAt M₀ M₀' a) (hβ : HasDerivAt β β' a) (hM0 : 0 < M₀ a) (hβ0 : 0 < β a)
    (hρK : 0 < ρK) (hm : |M₀' / M₀ a| ≤ c₁) (hb : |β' / β a| ≤ c₂) :
    HasDerivAt (fun x => M₀ x ^ 2 * β x ^ (2 - 2 * p) + ρK ^ p * β x ^ (-p))
      ((M₀ a ^ 2 * β a ^ (2 - 2 * p)) * (2 * (M₀' / M₀ a) + (2 - 2 * p) * (β' / β a)) +
        (ρK ^ p * β a ^ (-p)) * (-p * (β' / β a))) a ∧
    |((M₀ a ^ 2 * β a ^ (2 - 2 * p)) * (2 * (M₀' / M₀ a) + (2 - 2 * p) * (β' / β a)) +
        (ρK ^ p * β a ^ (-p)) * (-p * (β' / β a))) /
      (M₀ a ^ 2 * β a ^ (2 - 2 * p) + ρK ^ p * β a ^ (-p))| ≤
        2 * c₁ + (|2 - 2 * p| + |p|) * c₂ := by
  have hc₁ : 0 ≤ c₁ := le_trans (abs_nonneg _) hm
  have hc₂ : 0 ≤ c₂ := le_trans (abs_nonneg _) hb
  refine ⟨?_, ?_⟩
  · have h0 : HasDerivAt (fun x => M₀ x ^ 2) (2 * M₀ a * M₀') a := by
      have h : HasDerivAt (fun x => M₀ x * M₀ x) (M₀' * M₀ a + M₀ a * M₀') a := hM.mul hM
      have e : (fun x => M₀ x * M₀ x) = fun x => M₀ x ^ 2 := funext fun x => (sq (M₀ x)).symm
      rw [e] at h
      convert h using 1
      ring
    have h1 := h0.mul (hβ.rpow_const (p := 2 - 2 * p) (Or.inl hβ0.ne'))
    have h2 := (hβ.rpow_const (p := -p) (Or.inl hβ0.ne')).const_mul (ρK ^ p)
    convert h1.add h2 using 1
    rw [Real.rpow_sub_one hβ0.ne', Real.rpow_sub_one hβ0.ne']
    field_simp
  · apply logderiv_sum_bound (by positivity) (by positivity)
    · calc |2 * (M₀' / M₀ a) + (2 - 2 * p) * (β' / β a)|
          ≤ |2 * (M₀' / M₀ a)| + |(2 - 2 * p) * (β' / β a)| := abs_add_le _ _
        _ = 2 * |M₀' / M₀ a| + |2 - 2 * p| * |β' / β a| := by
          rw [abs_mul, abs_mul, abs_two]
        _ ≤ 2 * c₁ + |2 - 2 * p| * c₂ := by
          have := mul_le_mul_of_nonneg_left hb (abs_nonneg (2 - 2 * p))
          linarith
        _ ≤ 2 * c₁ + (|2 - 2 * p| + |p|) * c₂ := by nlinarith [abs_nonneg p]
    · calc |-p * (β' / β a)| = |p| * |β' / β a| := by rw [abs_mul, abs_neg]
        _ ≤ |p| * c₂ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ ≤ 2 * c₁ + (|2 - 2 * p| + |p|) * c₂ := by nlinarith [abs_nonneg (2 - 2 * p)]

/-! ### `uc8:E3frame` -/

section E3

variable {a p ϖ N : ℝ}

/-- **Proposition `uc8:E3frame`, the dilation of the corrector.** From `(uc8:Dbound)`,
`‖(1+x)g̃‖ ≤ N√Pa_X + Naa_𝒢`, `‖Y‖_{X²} ≤ N(a_X + a_𝒢)`, `‖Y‖_{Y₀} ≤ Na_𝒢/P`:
`‖DY‖ ≤ 3N²(√Pa_X + aa_𝒢)` (here `p = √P`). -/
theorem E3_DY {aX aG gt YX Yn DY : ℝ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hN : 1 ≤ N) (haX : 0 ≤ aX)
    (haG : 0 ≤ aG) (hgt : gt ≤ N * p * aX + N * a * aG) (hYX : YX ≤ N * (aX + aG))
    (hYn : Yn ≤ N * aG / p ^ 2) (hDY : DY ≤ N * (gt + YX + p ^ 2 * Yn)) :
    DY ≤ 3 * N ^ 2 * (p * aX + a * aG) := by
  have hp0 : 0 < p := by linarith
  have e1 : p ^ 2 * Yn ≤ N * aG := by
    calc p ^ 2 * Yn ≤ p ^ 2 * (N * aG / p ^ 2) := mul_le_mul_of_nonneg_left hYn (by positivity)
      _ = N * aG := by field_simp
  have hsum : gt + YX + p ^ 2 * Yn ≤ N * (p * aX + a * aG + aX + 2 * aG) := by nlinarith
  have hpaX : aX ≤ p * aX := by nlinarith
  have haaG : aG ≤ a * aG := by nlinarith
  have hN0 : 0 ≤ N := by linarith
  calc DY ≤ N * (gt + YX + p ^ 2 * Yn) := hDY
    _ ≤ N * (N * (p * aX + a * aG + aX + 2 * aG)) := mul_le_mul_of_nonneg_left hsum hN0
    _ ≤ N * (N * (3 * (p * aX + a * aG))) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        apply mul_le_mul_of_nonneg_left _ hN0
        linarith
    _ = 3 * N ^ 2 * (p * aX + a * aG) := by ring

/-- **Proposition `uc8:E3frame`, (1) the drift term.** With `|ȧ| ≤ C₁`, `𝔯ⱼ ≤ Nϖa/√P` and the
bound of `E3_DY`: `|ȧ|𝔯ⱼ‖DY‖ ≤ 3C₁N³ϖa²(a_X + a_𝒢/√P)`. -/
theorem E3_drift {aX aG DY r ad C₁ t1 : ℝ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hϖ : 0 ≤ ϖ)
    (hN : 1 ≤ N) (haX : 0 ≤ aX) (hDY : DY ≤ 3 * N ^ 2 * (p * aX + a * aG))
    (hr : r ≤ N * ϖ * a / p) (hr0 : 0 ≤ r) (had : |ad| ≤ C₁) (hDY0 : 0 ≤ DY)
    (ht1 : t1 ≤ |ad| * r * DY) :
    t1 ≤ 3 * C₁ * N ^ 3 * ϖ * a ^ 2 * (aX + aG / p) := by
  have hp0 : 0 < p := by linarith
  have hC : 0 ≤ C₁ := le_trans (abs_nonneg _) had
  have h1 : |ad| * r * DY ≤ C₁ * (N * ϖ * a / p) * (3 * N ^ 2 * (p * aX + a * aG)) := by
    apply mul_le_mul (mul_le_mul had hr hr0 hC) hDY hDY0
    exact mul_nonneg hC (by positivity)
  have e : C₁ * (N * ϖ * a / p) * (3 * N ^ 2 * (p * aX + a * aG)) =
      3 * C₁ * N ^ 3 * ϖ * a * (aX + a * aG / p) := by
    field_simp
  have hN0 : 0 ≤ N := by linarith
  have h2 : 3 * C₁ * N ^ 3 * ϖ * a * (aX + a * aG / p) ≤
      3 * C₁ * N ^ 3 * ϖ * a ^ 2 * (aX + aG / p) := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have h3 : a * (aX + a * aG / p) ≤ a ^ 2 * (aX + aG / p) := by
      have h4 : a * aX ≤ a ^ 2 * aX := mul_le_mul_of_nonneg_right ha2 haX
      have h5 : a * (aX + a * aG / p) = a * aX + a ^ 2 * (aG / p) := by ring
      have h6 : a ^ 2 * (aX + aG / p) = a ^ 2 * aX + a ^ 2 * (aG / p) := by ring
      linarith
    have h7 : 0 ≤ 3 * C₁ * N ^ 3 * ϖ := by positivity
    calc 3 * C₁ * N ^ 3 * ϖ * a * (aX + a * aG / p)
        = (3 * C₁ * N ^ 3 * ϖ) * (a * (aX + a * aG / p)) := by ring
      _ ≤ (3 * C₁ * N ^ 3 * ϖ) * (a ^ 2 * (aX + aG / p)) := mul_le_mul_of_nonneg_left h3 h7
      _ = 3 * C₁ * N ^ 3 * ϖ * a ^ 2 * (aX + aG / p) := by ring
  linarith

/-- **Proposition `uc8:E3frame`, (2) the reaction term.** With `t₂ ≤ N‖h[Y]‖`,
`‖h[Y]‖ ≤ N‖Y‖_{Y₀} + P⁻³(‖Y‖_{X²} + ‖xY‖_{X²})` (`uc8:hY`) and the bounds of `E3_DY`:
`t₂ ≤ 5N³ϖa²(a_X + a_𝒢/√P)` (`ϖ ≥ 1`). -/
theorem E3_reaction {aX aG Yn YX xY hY t2 : ℝ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hϖ : 1 ≤ ϖ)
    (hN : 1 ≤ N) (haX : 0 ≤ aX) (haG : 0 ≤ aG) (hYn : Yn ≤ N * aG / p ^ 2)
    (hYX : YX ≤ N * (aX + aG)) (hxY : xY ≤ 3 * N ^ 2 * (p * aX + a * aG))
    (hhY : hY ≤ N * Yn + (YX + xY) / p ^ 6) (ht2 : t2 ≤ N * hY) :
    t2 ≤ 5 * N ^ 3 * ϖ * a ^ 2 * (aX + aG / p) := by
  have hp0 : 0 < p := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hp6pos : 0 < p ^ 6 := by positivity
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp6 : p ≤ p ^ 6 := by
    have h5 : 1 ≤ p ^ 5 := one_le_pow₀ hp
    have h6 : p ^ 6 = p * p ^ 5 := by ring
    rw [h6]
    exact le_mul_of_one_le_right hp0.le h5
  have hp61 : 1 ≤ p ^ 6 := one_le_pow₀ hp
  have hgp : 0 ≤ aG / p := div_nonneg haG hp0.le
  set T := aX + aG / p with hT
  have hT0 : 0 ≤ T := by rw [hT]; linarith
  have hgT : aG / p ≤ T := by rw [hT]; linarith
  have hA : N * Yn ≤ N ^ 2 * T := by
    have h1 : N * Yn ≤ N * (N * aG / p ^ 2) := mul_le_mul_of_nonneg_left hYn hN0
    have h2 : aG / p ^ 2 ≤ aG / p := div_le_div_of_nonneg_left haG hp0 hp2
    have h3 : N * (N * aG / p ^ 2) = N ^ 2 * (aG / p ^ 2) := by ring
    have h4 : N ^ 2 * (aG / p ^ 2) ≤ N ^ 2 * T :=
      mul_le_mul_of_nonneg_left (le_trans h2 hgT) (sq_nonneg N)
    linarith
  have hB : YX / p ^ 6 ≤ N * T := by
    have h1 : YX / p ^ 6 ≤ N * (aX + aG) / p ^ 6 := div_le_div_of_nonneg_right hYX hp6pos.le
    have h2 : N * (aX + aG) / p ^ 6 = N * (aX / p ^ 6 + aG / p ^ 6) := by ring
    have h3 : aX / p ^ 6 ≤ aX := div_le_self haX hp61
    have h4 : aG / p ^ 6 ≤ aG / p := div_le_div_of_nonneg_left haG hp0 hp6
    have h5 : N * (aX / p ^ 6 + aG / p ^ 6) ≤ N * T :=
      mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hN0
    linarith
  have hC : xY / p ^ 6 ≤ 3 * N ^ 2 * (a * T) := by
    have h1 : xY / p ^ 6 ≤ 3 * N ^ 2 * (p * aX + a * aG) / p ^ 6 :=
      div_le_div_of_nonneg_right hxY hp6pos.le
    have h2 : 3 * N ^ 2 * (p * aX + a * aG) / p ^ 6 =
        3 * N ^ 2 * (p * aX / p ^ 6 + a * (aG / p ^ 6)) := by ring
    have h3 : p * aX / p ^ 6 ≤ aX := by
      rw [div_le_iff₀ hp6pos]
      exact (mul_le_mul_of_nonneg_right hp6 haX).trans_eq (mul_comm _ _)
    have h4 : a * (aG / p ^ 6) ≤ a * (aG / p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left haG hp0 hp6) (by linarith)
    have h5 : aX ≤ a * aX := le_mul_of_one_le_left haX ha
    have h6 : p * aX / p ^ 6 + a * (aG / p ^ 6) ≤ a * T := by
      rw [hT, mul_add]
      linarith
    have h7 : 3 * N ^ 2 * (p * aX / p ^ 6 + a * (aG / p ^ 6)) ≤ 3 * N ^ 2 * (a * T) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hD : hY ≤ 5 * N ^ 2 * (a * T) := by
    have h1 : (YX + xY) / p ^ 6 = YX / p ^ 6 + xY / p ^ 6 := add_div _ _ _
    have hNN : N ≤ N ^ 2 := by nlinarith
    have hTa : T ≤ a * T := le_mul_of_one_le_left hT0 ha
    have h2 : N ^ 2 * T ≤ N ^ 2 * (a * T) := mul_le_mul_of_nonneg_left hTa (sq_nonneg N)
    have h3 : N * T ≤ N ^ 2 * (a * T) :=
      le_trans (mul_le_mul_of_nonneg_right hNN hT0) h2
    linarith
  have hE1 : t2 ≤ N * (5 * N ^ 2 * (a * T)) := le_trans ht2 (mul_le_mul_of_nonneg_left hD hN0)
  have hE2 : a ≤ ϖ * a ^ 2 := by
    have h1 : a ≤ a ^ 2 := by nlinarith
    have h2 : a ^ 2 ≤ ϖ * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) hϖ
    linarith
  have hE3 : N * (5 * N ^ 2 * (a * T)) ≤ 5 * N ^ 3 * ϖ * a ^ 2 * T := by
    have h1 : N * (5 * N ^ 2 * (a * T)) = 5 * N ^ 3 * T * a := by ring
    have h2 : 5 * N ^ 3 * ϖ * a ^ 2 * T = 5 * N ^ 3 * T * (ϖ * a ^ 2) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hE2 (by positivity)
  linarith

/-- **Proposition `uc8:E3frame`, (3) the `F_a` term.** With `|ϖ₀| ≤ Na_𝒢/P` and
`‖Φⱼ‖|ψⱼ(𝓛̇F_a)| ≤ Nϖa²√P`: `t₃ ≤ N²ϖa²(a_X + a_𝒢/√P)`. -/
theorem E3_Fa {aX aG ϖ₀ t3 : ℝ} (hp : 1 ≤ p) (hϖ : 0 ≤ ϖ) (hN : 1 ≤ N) (haX : 0 ≤ aX)
    (hϖ₀ : |ϖ₀| ≤ N * aG / p ^ 2)
    (ht3 : t3 ≤ |ϖ₀| * (N * ϖ * a ^ 2 * p)) :
    t3 ≤ N ^ 2 * ϖ * a ^ 2 * (aX + aG / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : |ϖ₀| * (N * ϖ * a ^ 2 * p) ≤ N * aG / p ^ 2 * (N * ϖ * a ^ 2 * p) :=
    mul_le_mul_of_nonneg_right hϖ₀ (by positivity)
  have e : N * aG / p ^ 2 * (N * ϖ * a ^ 2 * p) = N ^ 2 * ϖ * a ^ 2 * (aG / p) := by
    field_simp
  have h2 : N ^ 2 * ϖ * a ^ 2 * (aG / p) ≤ N ^ 2 * ϖ * a ^ 2 * (aX + aG / p) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Proposition `uc8:E3frame`, the `μ̇` term.** `|μ̇|𝔯ⱼ‖Y‖_{X²} ≤ C₂N²ϖa²(a_X + a_𝒢/√P)`. -/
theorem E3_mu {aX aG YX r μd C₂ t4 : ℝ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hϖ : 0 ≤ ϖ) (hN : 1 ≤ N)
    (haX : 0 ≤ aX) (haG : 0 ≤ aG) (hYX : YX ≤ N * (aX + aG)) (hYX0 : 0 ≤ YX)
    (hr : r ≤ N * ϖ * a / p) (hr0 : 0 ≤ r) (hμd : |μd| ≤ C₂) (ht4 : t4 ≤ |μd| * r * YX) :
    t4 ≤ C₂ * N ^ 2 * ϖ * a ^ 2 * (aX + aG / p) := by
  have hp0 : 0 < p := by linarith
  have hC : 0 ≤ C₂ := le_trans (abs_nonneg _) hμd
  have h1 : |μd| * r * YX ≤ C₂ * (N * ϖ * a / p) * (N * (aX + aG)) :=
    mul_le_mul (mul_le_mul hμd hr hr0 hC) hYX hYX0 (mul_nonneg hC (by positivity))
  have e : C₂ * (N * ϖ * a / p) * (N * (aX + aG)) = C₂ * N ^ 2 * ϖ * a * (aX / p + aG / p) := by
    field_simp
  have h2 : aX / p ≤ aX := div_le_self haX hp
  have h3 : C₂ * N ^ 2 * ϖ * a * (aX / p + aG / p) ≤ C₂ * N ^ 2 * ϖ * a ^ 2 * (aX + aG / p) := by
    have h4 : a * (aX / p + aG / p) ≤ a ^ 2 * (aX + aG / p) := by
      have h5 : aX / p + aG / p ≤ aX + aG / p := by linarith
      have h6 : 0 ≤ aX + aG / p := by positivity
      calc a * (aX / p + aG / p) ≤ a * (aX + aG / p) :=
            mul_le_mul_of_nonneg_left h5 (by linarith)
        _ ≤ a ^ 2 * (aX + aG / p) := mul_le_mul_of_nonneg_right (by nlinarith) h6
    have h7 : 0 ≤ C₂ * N ^ 2 * ϖ := by positivity
    nlinarith
  linarith

/-- **Proposition `uc8:E3frame`, equation `uc8:E3bound`.** Adding (1)–(3) and the `μ̇` term:
`t₁ + t₂ + t₃ + t₄ ≤ (3C₁N³ + 5N³ + N² + C₂N²)ϖa²(a_X + a_𝒢/√P)`. -/
theorem E3_total {aX aG t1 t2 t3 t4 C₁ C₂ : ℝ}
    (h1 : t1 ≤ 3 * C₁ * N ^ 3 * ϖ * a ^ 2 * (aX + aG / p))
    (h2 : t2 ≤ 5 * N ^ 3 * ϖ * a ^ 2 * (aX + aG / p))
    (h3 : t3 ≤ N ^ 2 * ϖ * a ^ 2 * (aX + aG / p))
    (h4 : t4 ≤ C₂ * N ^ 2 * ϖ * a ^ 2 * (aX + aG / p)) :
    t1 + t2 + t3 + t4 ≤
      (3 * C₁ * N ^ 3 + 5 * N ^ 3 + N ^ 2 + C₂ * N ^ 2) * ϖ * a ^ 2 * (aX + aG / p) := by
  nlinarith

end E3

/-! ### `fimiv7:cutprepared` -/

/-- **Lemma `fimiv7:cutprepared`, the annulus weight.** For `1 ≤ Ξ ≤ x ≤ 2Ξ`, `J, m ≥ 0`:
`(1+x)^{-J}(A/Ξ² + B(1+x)^m/Ξ) ≤ AΞ^{-J}/Ξ² + 3^mBΞ^mΞ^{-J}/Ξ`. -/
theorem cut_annulus_weight {Ξ x A B J m : ℝ} (hΞ : 1 ≤ Ξ) (hx1 : Ξ ≤ x) (hx2 : x ≤ 2 * Ξ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hm : 0 ≤ m) :
    (1 + x) ^ (-J) * (A / Ξ ^ 2 + B * (1 + x) ^ m / Ξ) ≤
      A * Ξ ^ (-J) / Ξ ^ 2 + 3 ^ m * B * Ξ ^ m * Ξ ^ (-J) / Ξ := by
  have hΞ0 : 0 < Ξ := by linarith
  have hx0 : 0 < 1 + x := by linarith
  have hu : (1 + x) ^ (-J) ≤ Ξ ^ (-J) :=
    Real.rpow_le_rpow_of_nonpos hΞ0 (by linarith) (by linarith)
  have hw : (1 + x) ^ m ≤ 3 ^ m * Ξ ^ m := by
    rw [← Real.mul_rpow (by norm_num) hΞ0.le]
    exact Real.rpow_le_rpow hx0.le (by linarith) hm
  have hu0 : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg hx0.le _
  have hv0 : 0 ≤ Ξ ^ (-J) := Real.rpow_nonneg hΞ0.le _
  have hw0 : 0 ≤ (1 + x) ^ m := Real.rpow_nonneg hx0.le _
  have h1 : (1 + x) ^ (-J) * (A / Ξ ^ 2) ≤ Ξ ^ (-J) * (A / Ξ ^ 2) :=
    mul_le_mul_of_nonneg_right hu (by positivity)
  have h2 : (1 + x) ^ (-J) * (B * (1 + x) ^ m / Ξ) ≤ Ξ ^ (-J) * (B * (3 ^ m * Ξ ^ m) / Ξ) := by
    apply mul_le_mul hu _ (by positivity) hv0
    apply div_le_div_of_nonneg_right _ hΞ0.le
    exact mul_le_mul_of_nonneg_left hw hB
  calc (1 + x) ^ (-J) * (A / Ξ ^ 2 + B * (1 + x) ^ m / Ξ)
      = (1 + x) ^ (-J) * (A / Ξ ^ 2) + (1 + x) ^ (-J) * (B * (1 + x) ^ m / Ξ) := by ring
    _ ≤ Ξ ^ (-J) * (A / Ξ ^ 2) + Ξ ^ (-J) * (B * (3 ^ m * Ξ ^ m) / Ξ) := add_le_add h1 h2
    _ = A * Ξ ^ (-J) / Ξ ^ 2 + 3 ^ m * B * Ξ ^ m * Ξ ^ (-J) / Ξ := by ring

/-- **Lemma `fimiv7:cutprepared`, the cut is far.** If `Ξ ≥ P^A` with `P ≥ 1`, then
`Ξ^{-γ} ≤ P^{-Aγ}` for `γ ≥ 0`: any fixed negative power of `Ξ` beats any power of `P`. -/
theorem cut_power_small {Ξ P A γ : ℝ} (hP : 1 ≤ P) (hΞ : P ^ A ≤ Ξ)
    (hγ : 0 ≤ γ) : Ξ ^ (-γ) ≤ P ^ (-(A * γ)) := by
  have hPA : 0 < P ^ A := Real.rpow_pos_of_pos (by linarith) _
  calc Ξ ^ (-γ) ≤ (P ^ A) ^ (-γ) := Real.rpow_le_rpow_of_nonpos hPA hΞ (by linarith)
    _ = P ^ (-(A * γ)) := by rw [← Real.rpow_mul (by linarith)]; ring_nf

/-- **Lemma `fimiv7:cutprepared`, the far reference term.** For `x ≥ 0` and `J ≥ 5/2`,
`(1+x)^{-J}P^{-B}(1+x)^{5/2} ≤ P^{-B}`. -/
theorem cut_far_weight {x J PB : ℝ} (hx : 0 ≤ x) (hJ : 5 / 2 ≤ J) (hPB : 0 ≤ PB) :
    (1 + x) ^ (-J) * (PB * (1 + x) ^ (5 / 2 : ℝ)) ≤ PB := by
  have hx1 : 1 ≤ 1 + x := by linarith
  have e : (1 + x) ^ (-J) * (PB * (1 + x) ^ (5 / 2 : ℝ)) = PB * (1 + x) ^ (5 / 2 - J) := by
    rw [mul_left_comm, ← Real.rpow_add (by linarith)]
    ring_nf
  rw [e]
  have h : (1 + x) ^ (5 / 2 - J) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  nlinarith

/-- **Lemma `fimiv7:cutprepared`, the assembly.** With the prepared norm
`‖g‖_𝒢 = √P‖g‖_{X²} + sup_{[0,3]}|g| + P^H sup_{x≥x_g}(1+x)^{-J}|g_u|`: if the Gaussian part is
`≤ P^{-(H'+1)}/2`, the compact supremum vanishes (support in `x ≥ Ξ ≫ 3`) and the weighted tail
is `≤ P^{-(H+H')}/2`, then `‖ℐ_cut‖_𝒢 ≤ P^{-H'}`. -/
theorem cutprepared_assembly {P H H' G S3 T : ℝ} (hP : 1 ≤ P)
    (hG : G ≤ P ^ (-(H' + 1)) / 2) (hS3 : S3 = 0) (hT : T ≤ P ^ (-(H + H')) / 2) :
    Real.sqrt P * G + S3 + P ^ H * T ≤ P ^ (-H') := by
  have hP0 : 0 < P := by linarith
  have hsq : Real.sqrt P ≤ P := by
    calc Real.sqrt P ≤ Real.sqrt (P ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = P := Real.sqrt_sq hP0.le
  have e1 : P * P ^ (-(H' + 1)) = P ^ (-H') := by
    have h := Real.rpow_add hP0 1 (-(H' + 1))
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have e2 : P ^ H * P ^ (-(H + H')) = P ^ (-H') := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have hb0 : 0 ≤ P ^ (-(H' + 1)) / 2 := by positivity
  have h1 : Real.sqrt P * G ≤ P ^ (-H') / 2 := by
    calc Real.sqrt P * G ≤ Real.sqrt P * (P ^ (-(H' + 1)) / 2) :=
          mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)
      _ ≤ P * (P ^ (-(H' + 1)) / 2) := mul_le_mul_of_nonneg_right hsq hb0
      _ = P ^ (-H') / 2 := by rw [← mul_div_assoc, e1]
  have h2 : P ^ H * T ≤ P ^ (-H') / 2 := by
    calc P ^ H * T ≤ P ^ H * (P ^ (-(H + H')) / 2) :=
          mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hP0.le _)
      _ = P ^ (-H') / 2 := by rw [← mul_div_assoc, e2]
  rw [hS3]
  linarith

/-! ### `rc9:initialstate` -/

/-- **Proposition `rc9:initialstate`, the field.** `‖Σⱼαⱼχⱼ + q - (ℓq)F_a‖ ≤
Σⱼ|αⱼ|‖χⱼ‖ + ‖q‖ + |ℓq|‖F_a‖`. -/
theorem initialstate_W_norm {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} (S : Finset ι) (α : ι → ℝ) (χ : ι → X) (q F : X) (ℓq : ℝ) :
    ‖∑ j ∈ S, α j • χ j + q - ℓq • F‖ ≤ ∑ j ∈ S, |α j| * ‖χ j‖ + ‖q‖ + |ℓq| * ‖F‖ := by
  calc ‖∑ j ∈ S, α j • χ j + q - ℓq • F‖ ≤ ‖∑ j ∈ S, α j • χ j + q‖ + ‖ℓq • F‖ :=
        norm_sub_le _ _
    _ ≤ ‖∑ j ∈ S, α j • χ j‖ + ‖q‖ + ‖ℓq • F‖ := by
        have := norm_add_le (∑ j ∈ S, α j • χ j) q
        linarith
    _ ≤ ∑ j ∈ S, |α j| * ‖χ j‖ + ‖q‖ + |ℓq| * ‖F‖ := by
        have h1 : ‖∑ j ∈ S, α j • χ j‖ ≤ ∑ j ∈ S, |α j| * ‖χ j‖ := by
          calc ‖∑ j ∈ S, α j • χ j‖ ≤ ∑ j ∈ S, ‖α j • χ j‖ := norm_sum_le _ _
            _ = ∑ j ∈ S, |α j| * ‖χ j‖ := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [norm_smul, Real.norm_eq_abs]
        rw [norm_smul, Real.norm_eq_abs]
        linarith

/-- **Proposition `rc9:initialstate`, the filter variable.**
`|k(s₀)| = |Σⱼαⱼcⱼ + ℓq| ≤ Σⱼ|αⱼ||cⱼ| + |ℓq|`. -/
theorem initialstate_k_bound {ι : Type*} (S : Finset ι) (α c : ι → ℝ) (ℓq : ℝ) :
    |∑ j ∈ S, α j * c j + ℓq| ≤ ∑ j ∈ S, |α j| * |c j| + |ℓq| := by
  calc |∑ j ∈ S, α j * c j + ℓq| ≤ |∑ j ∈ S, α j * c j| + |ℓq| := abs_add_le _ _
    _ ≤ ∑ j ∈ S, |α j| * |c j| + |ℓq| := by
        have h : |∑ j ∈ S, α j * c j| ≤ ∑ j ∈ S, |α j| * |c j| := by
          calc |∑ j ∈ S, α j * c j| ≤ ∑ j ∈ S, |α j * c j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j ∈ S, |α j| * |c j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        linarith

/-- **Proposition `rc9:initialstate`, the phase velocity.** If the bracket of `fimiv7:hs` is at
least `½` and `|𝔥⁰| ≤ Δ/2`, then `|h'(s₀)| ≤ Δ`; with `|b₀| ≤ Δ` and `N_c ≥ 4a + 2`,
`|c(s₀)| ≤ 2a|b₀| + |h'| ≤ (2a + 1)Δ ≤ ½N_cΔ`. -/
theorem initialstate_c_bound {hs Bk H a b c Δ Nc : ℝ} (hB : 1 / 2 ≤ Bk) (hH : hs * Bk = H)
    (ha : 0 ≤ a) (hc : c = 2 * a * b - hs) (hHΔ : |H| ≤ Δ / 2) (hb : |b| ≤ Δ)
    (hNc : 4 * a + 2 ≤ Nc) (hΔ : 0 ≤ Δ) :
    |hs| ≤ Δ ∧ |c| ≤ (2 * a + 1) * Δ ∧ (2 * a + 1) * Δ ≤ Nc * Δ / 2 := by
  obtain ⟨h1, h2⟩ := phase_bound hB hH ha hc
  have hs' : |hs| ≤ Δ := by linarith
  refine ⟨hs', ?_, by nlinarith⟩
  have := mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 2 * a)
  nlinarith

end ThermoBlowup
