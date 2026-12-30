import ThermoBlowup.CentralGraph

/-!
# Local column derivatives and the amplitude parameter lemmas: `pinmodesv4:ordinary`,
`pinmodesv4:theorem`, `ampparamv4:reaction`, `ampparamv4:domain`, `ampparamv4:lambda`,
`ampparamv4:functional`, `centralspacev4:dilationnorm`, `centralspacev4:ampdrift`

* `cauchy_inner_bound`: the operator-valued Cauchy formula on `|ζ| = r` bounds
  `(2πi)⁻¹∮R(ζ)/(ζ - z)dζ` by `2M` for `|z| ≤ r/2` (`pinmodesv4:ordinary`, and the bound
  `‖𝓡_Q(z)‖ ≤ N(a)` of `ampdiagv4:column`).
* `ordinary_reconstruction`: the exact reconstruction `u = Φg_u - νΦ√rh`,
  `v = v₀ + 𝒦√rh` with the local row bounds gives `sup_{I_K}|R(z)g| ≤ N√P‖g‖`.
* `pin_local_derivative`, `pin_c_deriv`, `pin_c_bound` (`pinmodesv4:theorem`).
* `reaction_hot_u`, `reaction_hot_v`, `reaction_cold` (`ampparamv4:reaction`).
* `relative_xv_bound`, `ring_inverse_hasDerivAt`, `resolvent_param_deriv`, `neumann_bound`,
  `perturbed_factor`, `perturbed_inverse_bound` (`ampparamv4:domain`).
* `amp_numerator_bound` (`ampparamv4:lambda`, with `eigenvalue_deriv`).
* `core_row_deriv`, `one_connection_bound`, `rescale_connection` (`ampparamv4:functional`).
* `two_region_norm` (`centralspacev4:dilationnorm`), `ampdrift_bound` (`centralspacev4:ampdrift`).
-/

open Real Set MeasureTheory Metric

namespace ThermoBlowup

/-! ### Lemma `pinmodesv4:ordinary` -/

/-- **Lemma `pinmodesv4:ordinary`, the Cauchy formula.** If `‖R(ζ)‖ ≤ M` on `|ζ| = r`, then for
`|z| ≤ r/2`, `‖(2πi)⁻¹∮_{|ζ|=r}(ζ - z)⁻¹R(ζ)dζ‖ ≤ 2M`. -/
theorem cauchy_inner_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Rf : ℂ → F} {r M : ℝ} (hr : 0 < r) (hM : ∀ ζ ∈ sphere (0 : ℂ) r, ‖Rf ζ‖ ≤ M) {z : ℂ}
    (hz : ‖z‖ ≤ r / 2) :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, r), (ζ - z)⁻¹ • Rf ζ‖ ≤ 2 * M := by
  have hM' : ∀ ζ ∈ sphere (0 : ℂ) r, ‖(ζ - z)⁻¹ • Rf ζ‖ ≤ 2 / r * M := by
    intro ζ hζ
    have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hd : r / 2 ≤ ‖ζ - z‖ := by
      have := norm_sub_norm_le ζ z
      linarith
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ζ hζ)
    rw [norm_smul, norm_inv]
    calc ‖ζ - z‖⁻¹ * ‖Rf ζ‖ ≤ (r / 2)⁻¹ * M :=
          mul_le_mul (inv_anti₀ (by positivity) hd) (hM ζ hζ) (norm_nonneg _) (by positivity)
      _ = 2 / r * M := by field_simp
  have h := reduced_residue (Res := fun ζ => (ζ - z)⁻¹ • Rf ζ) (lam := 0) hr.le rfl hM'
  calc _ ≤ r * (2 / r * M) := h
    _ = 2 * M := by field_simp

/-- **Lemma `pinmodesv4:ordinary`, the reconstruction.** If `u = Φg_u - νΦ√rh`,
`v = Γg_v + ν⁻¹(Γ - 𝒦)g_u + 𝒦√rh` pointwise on `I_K`, the local rows are `≤ A‖g‖`, the
Birman–Schwinger solution has `‖h‖ ≤ B‖g‖` and the local columns are `≤ C‖h‖`, then
`|u| + |v| ≤ (2A + 2A/ν + (ν + 1)CB)‖g‖`. -/
theorem ordinary_reconstruction {u v Φgu Γgv Γgu Kgu Φh Kh g h ν A B C : ℝ} (hν : 0 < ν)
    (hu : u = Φgu - ν * Φh) (hv : v = Γgv + ν⁻¹ * (Γgu - Kgu) + Kh)
    (h1 : |Φgu| ≤ A * g) (h2 : |Γgv| ≤ A * g) (h3 : |Γgu| ≤ A * g) (h4 : |Kgu| ≤ A * g)
    (hh : h ≤ B * g) (hC : 0 ≤ C) (h5 : |Φh| ≤ C * h) (h6 : |Kh| ≤ C * h) :
    |u| + |v| ≤ (2 * A + 2 * A / ν + (ν + 1) * C * B) * g := by
  have hCh : C * h ≤ C * (B * g) := mul_le_mul_of_nonneg_left hh hC
  have hu' : |u| ≤ A * g + ν * (C * h) := by
    rw [hu]
    calc |Φgu - ν * Φh| ≤ |Φgu| + |ν * Φh| := abs_sub _ _
      _ = |Φgu| + ν * |Φh| := by rw [abs_mul, abs_of_pos hν]
      _ ≤ A * g + ν * (C * h) := by
          have := mul_le_mul_of_nonneg_left h5 hν.le
          linarith
  have hv' : |v| ≤ A * g + ν⁻¹ * (2 * (A * g)) + C * h := by
    rw [hv]
    have hνi : 0 < ν⁻¹ := inv_pos.mpr hν
    calc |Γgv + ν⁻¹ * (Γgu - Kgu) + Kh| ≤ |Γgv| + |ν⁻¹ * (Γgu - Kgu)| + |Kh| := by
          have a1 := abs_add_le (Γgv + ν⁻¹ * (Γgu - Kgu)) Kh
          have a2 := abs_add_le Γgv (ν⁻¹ * (Γgu - Kgu))
          linarith
      _ = |Γgv| + ν⁻¹ * |Γgu - Kgu| + |Kh| := by rw [abs_mul, abs_of_pos hνi]
      _ ≤ A * g + ν⁻¹ * (2 * (A * g)) + C * h := by
          have a3 : |Γgu - Kgu| ≤ 2 * (A * g) := by linarith [abs_sub Γgu Kgu]
          have := mul_le_mul_of_nonneg_left a3 hνi.le
          linarith
  have e : (2 * A + 2 * A / ν + (ν + 1) * C * B) * g =
      A * g + ν * (C * (B * g)) + (A * g + ν⁻¹ * (2 * (A * g)) + C * (B * g)) := by
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hCh hν.le
  linarith

/-! ### Theorem `pinmodesv4:theorem` -/

/-- **Theorem `pinmodesv4:theorem`, equation `pinmodesv4:localderivative`.** Pointwise on `I_K`,
`φ̇ᵢ = γᵢφᵢ + dⱼᵢφⱼ + Wᵢ` with `Wᵢ = ȧw₁ + μ̇w₂ + w₃`; with `|w₁| ≤ N`, `|w₂| ≤ N√P·N`,
`|w₃| ≤ N`, `|ȧ| ≤ C`, `|μ̇| ≤ Cμ`, `μ√P ≤ 1` and `|φᵢ|, |φⱼ| ≤ S`:
`|φ̇ᵢ| ≤ (|γᵢ| + |dⱼᵢ|)S + CN + CN² + N`. -/
theorem pin_local_derivative {φd γ φi d φj w₁ w₂ w₃ ad μd N C μ sP S : ℝ}
    (hdec : φd = γ * φi + d * φj + (ad * w₁ + μd * w₂ + w₃)) (hφi : |φi| ≤ S) (hφj : |φj| ≤ S)
    (hw₁ : |w₁| ≤ N) (hw₂ : |w₂| ≤ N * sP * N) (hw₃ : |w₃| ≤ N) (had : |ad| ≤ C)
    (hμd : |μd| ≤ C * μ) (hμP : μ * sP ≤ 1) :
    |φd| ≤ (|γ| + |d|) * S + C * N + C * N ^ 2 + N := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) had
  have t1 : |γ * φi| ≤ |γ| * S := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφi (abs_nonneg _)
  have t2 : |d * φj| ≤ |d| * S := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφj (abs_nonneg _)
  have t3 : |ad * w₁| ≤ C * N := by rw [abs_mul]; exact mul_le_mul had hw₁ (abs_nonneg _) hC
  have t4 : |μd * w₂| ≤ C * N ^ 2 := by
    rw [abs_mul]
    have hCμ : 0 ≤ C * μ := le_trans (abs_nonneg _) hμd
    have hsP : 0 ≤ N * sP * N := le_trans (abs_nonneg _) hw₂
    calc |μd| * |w₂| ≤ C * μ * (N * sP * N) := mul_le_mul hμd hw₂ (abs_nonneg _) hCμ
      _ = C * N ^ 2 * (μ * sP) := by ring
      _ ≤ C * N ^ 2 * 1 := mul_le_mul_of_nonneg_left hμP (by positivity)
      _ = C * N ^ 2 := mul_one _
  rw [hdec]
  have a1 := abs_add_le (γ * φi + d * φj) (ad * w₁ + μd * w₂ + w₃)
  have a2 := abs_add_le (γ * φi) (d * φj)
  have a3 := abs_add_le (ad * w₁ + μd * w₂) w₃
  have a4 := abs_add_le (ad * w₁) (μd * w₂)
  nlinarith

section PinDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem `pinmodesv4:theorem`, `ċᵢ = (ℓ̇)φᵢ + ℓφ̇ᵢ`** for `cᵢ = ℓφᵢ`. -/
theorem pin_c_deriv {ℓ : ℝ → E →L[ℝ] ℝ} {ℓd : E →L[ℝ] ℝ} {φ : ℝ → E} {φd : E} {s : ℝ}
    (hℓ : HasDerivAt ℓ ℓd s) (hφ : HasDerivAt φ φd s) :
    HasDerivAt (fun t => ℓ t (φ t)) (ℓd (φ s) + ℓ s φd) s := hℓ.clm_apply hφ

end PinDeriv

/-- **Theorem `pinmodesv4:theorem`, equation `pinmodesv4:c`.** If `|c| ≤ N/P`,
`|ℓφ̇| ≤ N/P` and `|(ℓ̇)φ| ≤ N/P`, then `|c| + |ℓφ̇| + |ċ| ≤ 4N/P` for `ċ = (ℓ̇)φ + ℓφ̇`. -/
theorem pin_c_bound {c ℓφd ℓdφ cd N P : ℝ} (hcd : cd = ℓdφ + ℓφd) (hc : |c| ≤ N / P)
    (h1 : |ℓφd| ≤ N / P) (h2 : |ℓdφ| ≤ N / P) : |c| + |ℓφd| + |cd| ≤ 4 * (N / P) := by
  rw [hcd]
  linarith [abs_add_le ℓdφ ℓφd]

/-! ### Lemma `ampparamv4:reaction` -/

/-- **Lemma `ampparamv4:reaction`, the hot fuel term.** If `√E ≤ CP/(1+x)`, `|ẇ| ≤ C` and
`|u| ≤ NP^{-H}(1+x)^{1/2}`, then `√E|ẇu| ≤ C²NP^{1-H}(1+x)^{-1/2}`. -/
theorem reaction_hot_u {sE wd u C N P H x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hsE : sE ≤ C * P / (1 + x)) (hwd : |wd| ≤ C)
    (hu : |u| ≤ N * P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 2)) :
    sE * |wd * u| ≤ C ^ 2 * N * P ^ (1 - H) * (1 + x) ^ (-(1 : ℝ) / 2) := by
  have h1x : 0 < 1 + x := by linarith
  have hNP : 0 ≤ N * P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 2) := le_trans (abs_nonneg _) hu
  have e1 : P ^ (1 - H) = P * P ^ (-H) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, Real.rpow_one]
  have e2 : (1 + x) ^ (-(1 : ℝ) / 2) = (1 + x) ^ ((1 : ℝ) / 2) / (1 + x) := by
    rw [show (-(1 : ℝ) / 2) = 1 / 2 - 1 by norm_num, Real.rpow_sub h1x, Real.rpow_one]
  rw [abs_mul, e1, e2]
  calc sE * (|wd| * |u|) ≤ C * P / (1 + x) * (C * (N * P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 2))) :=
        mul_le_mul hsE (mul_le_mul hwd hu (abs_nonneg _) hC) (by positivity) (by positivity)
    _ = C ^ 2 * N * (P * P ^ (-H)) * ((1 + x) ^ ((1 : ℝ) / 2) / (1 + x)) := by ring

/-- **Lemma `ampparamv4:reaction`, the hot temperature term.** If `√E ≤ CP/(1+x)`,
`0 ≤ f ≤ P^{-H}(1+x)^{1/4}`, `|ṙ/r| ≤ CP(1+x)` and `|v| ≤ N(1+x)^{1/4}`, then
`√Ef|ṙ/r||v| ≤ C²NP^{2-H}(1+x)^{1/2}`. -/
theorem reaction_hot_v {sE f rr v C N P H x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hf0 : 0 ≤ f) (hsE : sE ≤ C * P / (1 + x))
    (hf : f ≤ P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 4)) (hrr : |rr| ≤ C * P * (1 + x))
    (hv : |v| ≤ N * (1 + x) ^ ((1 : ℝ) / 4)) :
    sE * f * |rr| * |v| ≤ C ^ 2 * N * P ^ (2 - H) * (1 + x) ^ ((1 : ℝ) / 2) := by
  have h1x : 0 < 1 + x := by linarith
  have hN : 0 ≤ N * (1 + x) ^ ((1 : ℝ) / 4) := le_trans (abs_nonneg _) hv
  have e1 : P ^ (2 - H) = P * P * P ^ (-H) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.rpow_add hP, Real.rpow_one]
  have e2 : (1 + x) ^ ((1 : ℝ) / 2) = (1 + x) ^ ((1 : ℝ) / 4) * (1 + x) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add h1x]; norm_num
  have hq : 0 ≤ (1 + x) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg h1x.le _
  have hPH : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP.le _
  rw [e1, e2]
  calc sE * f * |rr| * |v| ≤ C * P / (1 + x) * (P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 4)) *
        (C * P * (1 + x)) * (N * (1 + x) ^ ((1 : ℝ) / 4)) := by
        have s1 := mul_le_mul hsE hf hf0 (by positivity)
        have s2 := mul_le_mul s1 hrr (abs_nonneg _) (by positivity)
        exact mul_le_mul s2 hv (abs_nonneg _) (by positivity)
    _ = C ^ 2 * N * (P * P * P ^ (-H)) *
        ((1 + x) ^ ((1 : ℝ) / 4) * (1 + x) ^ ((1 : ℝ) / 4)) := by field_simp

/-- **Lemma `ampparamv4:reaction`, the cold interval.** If `sup_{[0,x_c]}√E ≤ P^{-2}`, then
`N P²sup√E ≤ N`. -/
theorem reaction_cold {N P s : ℝ} (hN : 0 ≤ N) (hP : 0 < P) (hs : s ≤ (P ^ 2)⁻¹) :
    N * P ^ 2 * s ≤ N := by
  have h := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ N * P ^ 2)
  have e : N * P ^ 2 * (P ^ 2)⁻¹ = N := by field_simp
  linarith

/-! ### Lemma `ampparamv4:domain` -/

/-- **Lemma `ampparamv4:domain`, the relative bound of the drift** on the core:
`‖xv'‖² = -⟨v'', x²v⟩ + ‖v‖² ≤ ½‖v''‖² + ½‖x²v‖² + ‖v‖²`. -/
theorem relative_xv_bound {R : ℝ} (hR : 0 ≤ R) {v v' v'' : ℝ → ℝ}
    (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : ∀ x, HasDerivAt v' (v'' x) x) (hc : Continuous v'')
    (hR0 : v R = 0) :
    ∫ x in (0 : ℝ)..R, x ^ 2 * v' x ^ 2 ≤
      1 / 2 * (∫ x in (0 : ℝ)..R, v'' x ^ 2) + 1 / 2 * (∫ x in (0 : ℝ)..R, (x ^ 2 * v x) ^ 2) +
        ∫ x in (0 : ℝ)..R, v x ^ 2 := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hibp := oscillator_ibp hv hv' hc hR0
  have hmono : -(∫ x in (0 : ℝ)..R, x ^ 2 * v x * v'' x) ≤
      ∫ x in (0 : ℝ)..R, (1 / 2 * v'' x ^ 2 + 1 / 2 * (x ^ 2 * v x) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hR
      ((by fun_prop : Continuous fun x => -(x ^ 2 * v x * v'' x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x =>
        1 / 2 * v'' x ^ 2 + 1 / 2 * (x ^ 2 * v x) ^ 2).intervalIntegrable _ _) fun x _ => ?_
    nlinarith [sq_nonneg (v'' x + x ^ 2 * v x)]
  have i1 : IntervalIntegrable (fun x => 1 / 2 * v'' x ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun x => 1 / 2 * v'' x ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 1 / 2 * (x ^ 2 * v x) ^ 2) volume 0 R :=
    (by fun_prop : Continuous fun x => 1 / 2 * (x ^ 2 * v x) ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  linarith

section RingInverse

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

/-- **Lemma `ampparamv4:domain`, the derivative of an inverse.** If `A(t)` is differentiable at `s`
and `A(s) = u` is a unit, then `(A⁻¹)˙ = -u⁻¹Ȧu⁻¹`. -/
theorem ring_inverse_hasDerivAt {A : ℝ → R} {Ad : R} {s : ℝ} (u : Rˣ) (hA : HasDerivAt A Ad s)
    (hu : A s = u) :
    HasDerivAt (fun t => Ring.inverse (A t)) (-(↑u⁻¹ * Ad * ↑u⁻¹)) s := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u)
  rw [← hu] at h
  have h2 := h.comp_hasDerivAt s hA
  have e : (-((ContinuousLinearMap.mulLeftRight ℝ R) ↑u⁻¹) ↑u⁻¹) Ad = -(↑u⁻¹ * Ad * ↑u⁻¹) := by
    simp
  rw [e] at h2
  exact h2

/-- **Lemma `ampparamv4:domain`, `Ṙ(z) = R(z)𝓛̇R(z)`.** For `A(β) = z - 𝓛(β)` with
`A(β₀) = u` a unit: `(A⁻¹)˙ = u⁻¹𝓛̇u⁻¹`. -/
theorem resolvent_param_deriv {L : ℝ → R} {Ld z : R} {s : ℝ} (u : Rˣ) (hL : HasDerivAt L Ld s)
    (hu : z - L s = u) :
    HasDerivAt (fun t => Ring.inverse (z - L t)) (↑u⁻¹ * Ld * ↑u⁻¹) s := by
  have hA : HasDerivAt (fun t => z - L t) (-Ld) s := (hasDerivAt_const s z).sub hL |>.congr_deriv
    (by simp)
  have h := ring_inverse_hasDerivAt u hA hu
  convert h using 1
  noncomm_ring

end RingInverse

/-- **Lemma `ampparamv4:domain`, the Neumann inverse.** If `‖K‖ < 1/2`, then `1 - K` is a unit and
`‖(1 - K)⁻¹‖ ≤ ‖1‖ + 1`. -/
theorem neumann_bound {R : Type*} [NormedRing R] [HasSummableGeomSeries R] {K : R} (hK : ‖K‖ < 1 / 2) :
    IsUnit (1 - K) ∧ ‖Ring.inverse (1 - K)‖ ≤ ‖(1 : R)‖ + 1 := by
  have hK1 : ‖K‖ < 1 := by linarith
  refine ⟨isUnit_one_sub_of_norm_lt_one hK1, ?_⟩
  rw [← geom_series_eq_inverse K hK1]
  have h := tsum_geometric_le_of_norm_lt_one K hK1
  have h2 : (1 - ‖K‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith


/-- **Lemma `ampparamv4:domain`, the factorization** `z - 𝓛_β = (1 - (𝓛_β - 𝓛₀)R₀)(z - 𝓛₀)` when
`R₀(z - 𝓛₀) = 1`. -/
theorem perturbed_factor {R : Type*} [Ring R] {M0 R0 L L0 : R} (hR0 : R0 * M0 = 1) :
    (1 - (L - L0) * R0) * M0 = M0 - (L - L0) := by
  rw [sub_mul, one_mul, mul_assoc, hR0, mul_one]

/-- **Lemma `ampparamv4:domain`, the perturbed resolvent.** If `M₀` is a unit with inverse `R₀`
and `‖(𝓛 - 𝓛₀)R₀‖ < 1/2`, then `M₀ - (𝓛 - 𝓛₀)` is a unit with
`‖(M₀ - (𝓛 - 𝓛₀))⁻¹‖ ≤ ‖R₀‖(‖1‖ + 1)`. -/
theorem perturbed_inverse_bound {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {L L0 : R} (u : Rˣ) (hK : ‖(L - L0) * ↑u⁻¹‖ < 1 / 2) :
    IsUnit ((u : R) - (L - L0)) ∧
      ‖Ring.inverse ((u : R) - (L - L0))‖ ≤ ‖(↑u⁻¹ : R)‖ * (‖(1 : R)‖ + 1) := by
  have hK1 : ‖(L - L0) * ↑u⁻¹‖ < 1 := by linarith
  set w : Rˣ := Units.oneSub ((L - L0) * ↑u⁻¹) hK1 with hw
  have hfac : (u : R) - (L - L0) = ((w * u : Rˣ) : R) := by
    rw [Units.val_mul, hw, Units.val_oneSub]
    exact (perturbed_factor (M0 := (u : R)) (R0 := ↑u⁻¹) (Units.inv_mul u)).symm
  refine ⟨by rw [hfac]; exact Units.isUnit _, ?_⟩
  rw [hfac, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  have hw' : ((w⁻¹ : Rˣ) : R) = Ring.inverse (1 - (L - L0) * ↑u⁻¹) := by
    rw [← geom_series_eq_inverse _ hK1]
    rfl
  calc ‖(↑u⁻¹ : R) * ↑w⁻¹‖ ≤ ‖(↑u⁻¹ : R)‖ * ‖((w⁻¹ : Rˣ) : R)‖ := norm_mul_le _ _
    _ ≤ ‖(↑u⁻¹ : R)‖ * (‖(1 : R)‖ + 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [hw', ← geom_series_eq_inverse _ hK1]
        have h := tsum_geometric_le_of_norm_lt_one _ hK1
        have h2 : (1 - ‖(L - L0) * ↑u⁻¹‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        linarith

/-! ### Theorem `ampparamv4:lambda` -/

/-- **Theorem `ampparamv4:lambda`, equation `ampparamv4:numerator`.** If
`ψ_amp(𝓛̇φ) = ȧψ(Dφ) + μ̇ψ(Mφ) + ψ(C_r𝓑φ)` with `|ψ(Dφ)| ≤ Nμ` (the sharp dilation pairing),
`|ψ(Mφ)| ≤ N`, `|ψ(C_r𝓑φ)| ≤ ‖C_r^*ψ‖‖𝓑φ‖ ≤ Nμ·N`, `|ȧ| ≤ C`, `|μ̇| ≤ Cμ`, then
`|ψ_amp(𝓛̇φ)| ≤ (2CN + N²)μ`. -/
theorem amp_numerator_bound {v ad μd pD pM pB C N μ : ℝ} (hv : v = ad * pD + μd * pM + pB)
    (had : |ad| ≤ C) (hμd : |μd| ≤ C * μ) (hD : |pD| ≤ N * μ) (hM : |pM| ≤ N)
    (hB : |pB| ≤ N * μ * N) : |v| ≤ (2 * C * N + N ^ 2) * μ := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) had
  have h1 : |ad * pD| ≤ C * (N * μ) := by
    rw [abs_mul]; exact mul_le_mul had hD (abs_nonneg _) hC
  have h2 : |μd * pM| ≤ C * μ * N := by
    rw [abs_mul]; exact mul_le_mul hμd hM (abs_nonneg _) (le_trans (abs_nonneg _) hμd)
  rw [hv]
  have a1 := abs_add_le (ad * pD + μd * pM) pB
  have a2 := abs_add_le (ad * pD) (μd * pM)
  nlinarith

/-! ### Lemma `ampparamv4:functional` -/

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma `ampparamv4:functional`, the core row.** `ℓ_βU = [Π_amp(β)U]_u(0)` is `C¹` as a
functional: its derivative is `ev ∘ Π̇`. -/
theorem core_row_deriv {Pr : ℝ → E →L[ℝ] E} {Prd : E →L[ℝ] E} {s : ℝ} (ev : E →L[ℝ] ℝ)
    (hPr : HasDerivAt Pr Prd s) : HasDerivAt (fun t => ev.comp (Pr t)) (ev.comp Prd) s := by
  have h := (hasDerivAt_const s ev).clm_comp hPr
  simpa using h

/-- **Lemma `ampparamv4:functional`, rescaling.** If `ψ(φ(s)) = 0` and `κ(s) = 1`, then the
connection of the rescaled column `κφ` is unchanged: `ψ((κφ)˙) = ψ(φ̇)`. -/
theorem rescale_connection {κ : ℝ → ℝ} {κd : ℝ} {φ : ℝ → E} {φd : E} {s : ℝ}
    (ψ : E →L[ℝ] ℝ) (hκ : HasDerivAt κ κd s) (hφ : HasDerivAt φ φd s) (hκ1 : κ s = 1)
    (horth : ψ (φ s) = 0) :
    HasDerivAt (fun t => κ t • φ t) (κ s • φd + κd • φ s) s ∧ ψ (κ s • φd + κd • φ s) = ψ φd := by
  refine ⟨hκ.smul hφ, ?_⟩
  rw [map_add, map_smul, map_smul, horth, hκ1, one_smul, smul_zero, add_zero]

end Functional

/-- **Lemma `ampparamv4:functional`, equation `ampparamv4:oneconnection`.** If
`(λ_s - λ_amp)ψ_amp(φ̇_s) = ψ_amp(𝓛̇φ_s)` with `|λ_s - λ_amp| ≥ a⁴/(2(1-ν)P)` and numerator
`≤ Nμ`, then `|ψ_amp(φ̇_s)| ≤ 2(1-ν)NμP/a⁴`. -/
theorem one_connection_bound {gap d num a ν N μ P : ℝ} (ha : 0 < a) (hν : ν < 1) (hP : 0 < P)
    (hd : gap * d = num) (hgap : a ^ 4 / (2 * (1 - ν) * P) ≤ |gap|) (hnum : |num| ≤ N * μ) :
    |d| ≤ 2 * (1 - ν) * (N * μ * P) / a ^ 4 := by
  have hnum' : |num| ≤ N * μ * P / P := by rwa [mul_div_assoc, div_self hP.ne', mul_one]
  have h := column_d_bound (lam := gap) (lams := 0) ha hν hP (by rw [sub_zero]; exact hd)
    (by rw [sub_zero]; exact hgap) hnum'
  exact h

/-! ### Corollaries `centralspacev4:dilationnorm`, `centralspacev4:ampdrift` -/

/-- **Corollary `centralspacev4:dilationnorm`, two regions.** If `F² = I₁ + I₂` with `I₁ ≤ A²`,
`I₂ ≤ B²` (`F, A, B ≥ 0`), then `F ≤ A + B`. -/
theorem two_region_norm {F I₁ I₂ A B : ℝ} (hF : 0 ≤ F) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsq : F ^ 2 = I₁ + I₂) (h1 : I₁ ≤ A ^ 2) (h2 : I₂ ≤ B ^ 2) : F ≤ A + B := by
  have : F ^ 2 ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA hB]
  exact (sq_le_sq₀ hF (by positivity)).mp this

/-- **Corollary `centralspacev4:ampdrift`.** If `ψ_amp(Dφ) = c(H_c + H_s + H_h) + J_c + J_s + J_h + J_v`
with `|c| ≤ N` and each regional pairing `≤ Nμ`, then `|ψ_amp(Dφ)| ≤ (3N² + 4N)μ`. -/
theorem ampdrift_bound {v c Hc Hs Hh Jc Js Jh Jv N μ : ℝ}
    (hv : v = c * (Hc + Hs + Hh) + (Jc + Js + Jh + Jv)) (hc : |c| ≤ N) (h1 : |Hc| ≤ N * μ)
    (h2 : |Hs| ≤ N * μ) (h3 : |Hh| ≤ N * μ) (h4 : |Jc| ≤ N * μ) (h5 : |Js| ≤ N * μ)
    (h6 : |Jh| ≤ N * μ) (h7 : |Jv| ≤ N * μ) : |v| ≤ (3 * N ^ 2 + 4 * N) * μ := by
  have hN : 0 ≤ N := le_trans (abs_nonneg _) hc
  have hH : |Hc + Hs + Hh| ≤ 3 * (N * μ) := by
    have := abs_add_le (Hc + Hs) Hh
    have := abs_add_le Hc Hs
    linarith
  have hJ : |Jc + Js + Jh + Jv| ≤ 4 * (N * μ) := by
    have := abs_add_le (Jc + Js + Jh) Jv
    have := abs_add_le (Jc + Js) Jh
    have := abs_add_le Jc Js
    linarith
  rw [hv]
  have a1 := abs_add_le (c * (Hc + Hs + Hh)) (Jc + Js + Jh + Jv)
  have a2 : |c * (Hc + Hs + Hh)| ≤ N * (3 * (N * μ)) := by
    rw [abs_mul]; exact mul_le_mul hc hH (abs_nonneg _) hN
  nlinarith

end ThermoBlowup
