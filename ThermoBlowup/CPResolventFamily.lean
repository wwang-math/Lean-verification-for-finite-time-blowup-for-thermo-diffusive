/-
Copyright (c) 2026. All rights reserved.

# The coupled resolvent on the pocket annulus (Proposition `centralprojv4:resolvent`)

At a point `z = 2ab` of the pocket annulus `𝒜₀` of the constructed family where `I - S_z` is
invertible with `‖(I - S_z)⁻¹‖ ≤ M_w`, the elimination bound (`circle_resolvent_bound`) with

* the pole split `Φ_z = P_f/z + R_f(z)` of the fuel resolvent (`fuel_resolvent_eq`), `‖P_f‖ ≤ C₁`,
  `‖R_f‖ ≤ 12(1 + C₁)/a`, `D(R_fg) ≤ 130(1 + C₁)²‖g‖²/a` (`regRes_energy`),
* the double pole `‖DP_f‖ ≤ (C₁/‖F‖)·2aνC₀` from the exact reaction mass `∫rm = 2aC₀²`
  (`frameD_commonProj_le`), and the residue row from the Gaussian closeness of `F` to `βν`
  (`sr_frameBreg_commonProj_le`),
* the columns of Lemma `centralprojv4:fuelcolumn` (`pocket_column_at`),
* the total reaction `∫_0^∞ r ≤ 1 + 800ZP` (tails and strip, `integral_Ioi_tail_strip`),
* the Kummer scale `P ≤ 7aG(a/2)` (`P_le_kumG_half`), which gives `μP ≤ 28a` and
  `P|z| ≤ 14a⁴/(1 - ν)`,

gives `‖R(z)‖ ≤ N/|z|` with an explicit `N` polynomial in `a`, `Z = (K_N + 96) log P` and the
fixed constants (`pocket_resolvent_at`, equation `centralprojv4:coupledresolvent`).
-/
import ThermoBlowup.CPColumnFamily
import ThermoBlowup.CPFamilyRows

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section ResolventAux

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma rf_t_le {t C₁ : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht : t ≤ a / 16) (hC₁ : 0 ≤ C₁) :
    12 * (1 + C₁) / a * t ≤ 1 + C₁ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_left (show 12 * t ≤ a by linarith) (show 0 ≤ 1 + C₁ by linarith)]

lemma Ps_t_le {ν Ps kG nb : ℝ} (ha : 0 < a) (hν2 : ν < 1) (hnb0 : 0 ≤ nb)
    (hb2 : nb * kG ≤ a ^ 2 / (1 - ν)) (hPk : Ps ≤ 7 * a * kG) (hPs0 : 0 ≤ Ps) :
    Ps * (2 * a * nb) ≤ 14 * a ^ 4 / (1 - ν) := by
  have h1ν : 0 < 1 - ν := by linarith
  calc Ps * (2 * a * nb) ≤ 7 * a * kG * (2 * a * nb) :=
        mul_le_mul_of_nonneg_right hPk (by positivity)
    _ = 14 * a ^ 2 * (nb * kG) := by ring
    _ ≤ 14 * a ^ 2 * (a ^ 2 / (1 - ν)) := mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ = 14 * a ^ 4 / (1 - ν) := by ring

lemma mu_t_le {μ kG Ps t κ : ℝ} (ha1 : 1 ≤ a) (hμ0 : 0 ≤ μ) (hμE : μ * kG ≤ 4)
    (hPk : Ps ≤ 7 * a * kG) (hPs0 : 0 < Ps) (ht : a ^ 2 / Ps ≤ t) (hκ : 0 ≤ κ) :
    μ * κ ≤ 28 * κ * t := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 : μ * Ps ≤ 28 * a := by
    calc μ * Ps ≤ μ * (7 * a * kG) := mul_le_mul_of_nonneg_left hPk hμ0
      _ = 7 * a * (μ * kG) := by ring
      _ ≤ 7 * a * 4 := mul_le_mul_of_nonneg_left hμE (by positivity)
      _ = 28 * a := by ring
  have h2 : a ^ 2 ≤ t * Ps := by rwa [div_le_iff₀ hPs0] at ht
  have h3 : (μ * a) * a ≤ (28 * t) * a := by
    calc (μ * a) * a = μ * a ^ 2 := by ring
      _ ≤ μ * (t * Ps) := mul_le_mul_of_nonneg_left h2 hμ0
      _ = t * (μ * Ps) := by ring
      _ ≤ t * (28 * a) := mul_le_mul_of_nonneg_left h1 ht0
      _ = (28 * t) * a := by ring
  have h4 : μ * a ≤ 28 * t := le_of_mul_le_mul_right h3 ha0
  have h5 : μ ≤ μ * a := le_mul_of_one_le_right hμ0 ha1
  calc μ * κ ≤ 28 * t * κ := mul_le_mul_of_nonneg_right (h5.trans h4) hκ
    _ = 28 * κ * t := by ring

lemma mu_t_le' {μ Ps t κ : ℝ} (ha1 : 1 ≤ a) (hμ0 : 0 ≤ μ) (hμP : μ * Ps ≤ 28 * a)
    (hPs0 : 0 < Ps) (ht : a ^ 2 / Ps ≤ t) (hκ : 0 ≤ κ) :
    μ * κ ≤ 28 * κ * t := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h2 : a ^ 2 ≤ t * Ps := by rwa [div_le_iff₀ hPs0] at ht
  have h3 : (μ * a) * a ≤ (28 * t) * a := by
    calc (μ * a) * a = μ * a ^ 2 := by ring
      _ ≤ μ * (t * Ps) := mul_le_mul_of_nonneg_left h2 hμ0
      _ = t * (μ * Ps) := by ring
      _ ≤ t * (28 * a) := mul_le_mul_of_nonneg_left hμP ht0
      _ = (28 * t) * a := by ring
  have h4 : μ * a ≤ 28 * t := le_of_mul_le_mul_right h3 ha0
  have h5 : μ ≤ μ * a := le_mul_of_one_le_right hμ0 ha1
  calc μ * κ ≤ 28 * t * κ := mul_le_mul_of_nonneg_right (h5.trans h4) hκ
    _ = 28 * κ * t := by ring

lemma m_t_le {Ps t M : ℝ} (ha1 : 1 ≤ a) (hPs0 : 0 < Ps) (ht : a ^ 2 / Ps ≤ t) (hM : 0 ≤ M) :
    a * (M / Ps) ≤ M * t := by
  have h2 : a ^ 2 ≤ t * Ps := by rwa [div_le_iff₀ hPs0] at ht
  rw [mul_div_assoc', div_le_iff₀ hPs0]
  have h3 : a ≤ t * Ps := le_trans (by nlinarith) h2
  calc a * M ≤ t * Ps * M := mul_le_mul_of_nonneg_right h3 hM
    _ = M * t * Ps := by ring

lemma R_t_le {ν Ps t Z : ℝ} (ha : 0 < a) (hν2 : ν < 1) (ht0 : 0 ≤ t) (ht : t ≤ a / 16)
    (hPt : Ps * t ≤ 14 * a ^ 4 / (1 - ν)) (hZ : 0 ≤ Z) :
    (1 + 800 * Z * Ps) * t ^ 2 ≤ a ^ 2 + 700 * Z * a ^ 5 / (1 - ν) := by
  have h1ν : 0 < 1 - ν := by linarith
  have h1 : t ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ht0 (by linarith) 2
  have h2 : 800 * Z * Ps * t ^ 2 ≤ 700 * Z * a ^ 5 / (1 - ν) := by
    have e : 800 * Z * Ps * t ^ 2 = 800 * Z * (Ps * t) * t := by ring
    rw [e]
    calc 800 * Z * (Ps * t) * t ≤ 800 * Z * (14 * a ^ 4 / (1 - ν)) * (a / 16) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hPt (by positivity)) ht ht0
            (by positivity)
      _ = 700 * Z * a ^ 5 / (1 - ν) := by field_simp; ring
  have e2 : (1 + 800 * Z * Ps) * t ^ 2 = t ^ 2 + 800 * Z * Ps * t ^ 2 := by ring
  rw [e2]; linarith

lemma delta_t_le {ν β Ps t C₁ C₀ nF : ℝ} (ha1 : 1 ≤ a) (hν0 : 0 < ν) (hβ0 : 0 < β)
    (hC₀ : 0 < C₀) (hnF : β * ν * C₀ / 2 ≤ nF) (hPβ : Ps ≤ 2 * (a + 4) * β) (hPs0 : 0 < Ps)
    (ht : a ^ 2 / Ps ≤ t) (hC₁ : 0 ≤ C₁) :
    C₁ / nF * (ν * (2 * a * C₀ ^ 2) / C₀) ≤ 40 * C₁ * t := by
  have ha0 : 0 < a := by linarith
  have hnF0 : 0 < nF := lt_of_lt_of_le (by positivity) hnF
  have e1 : ν * (2 * a * C₀ ^ 2) / C₀ = 2 * a * ν * C₀ := by field_simp
  rw [e1]
  have h1 : C₁ / nF ≤ C₁ / (β * ν * C₀ / 2) := div_le_div_of_nonneg_left hC₁ (by positivity) hnF
  have h2 : C₁ / (β * ν * C₀ / 2) * (2 * a * ν * C₀) = 4 * a * C₁ / β := by
    field_simp; ring
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h3 : 4 * a * C₁ / β ≤ 40 * C₁ * t := by
    rw [div_le_iff₀ hβ0]
    have h4 : a ^ 2 ≤ t * Ps := by rwa [div_le_iff₀ hPs0] at ht
    have h5 : a ^ 2 ≤ t * (2 * (a + 4) * β) := le_trans h4 (mul_le_mul_of_nonneg_left hPβ ht0)
    have hβt : 0 ≤ β * t := by positivity
    have h6 : a ^ 2 ≤ 10 * a * (β * t) := by nlinarith
    have h7 : a ≤ 10 * (β * t) := by
      have : a * a ≤ a * (10 * (β * t)) := by nlinarith
      exact le_of_mul_le_mul_left this ha0
    nlinarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * C₁ by linarith)]
  calc C₁ / nF * (2 * a * ν * C₀) ≤ C₁ / (β * ν * C₀ / 2) * (2 * a * ν * C₀) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 4 * a * C₁ / β := h2
    _ ≤ 40 * C₁ * t := h3

lemma norm_F_lower (ha : 0 < a) (F : 𝓗) {k η : ℝ} (hk : 0 ≤ k)
    (hn : ‖F - ((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ ≤ k * η)
    (hη : η ≤ hermC a 0 / 2) : k * hermC a 0 / 2 ≤ ‖F‖ := by
  have hC := hermC_pos ha 0
  have h1 : ‖((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ = k * hermC a 0 := by
    rw [norm_smul, (hermiteBasis ha).orthonormal.1 0, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 := norm_sub_norm_le (((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)) F
  rw [norm_sub_rev] at h2
  have h3 : k * η ≤ k * (hermC a 0 / 2) := mul_le_mul_of_nonneg_left hη hk
  linarith

lemma norm_sub_const_le (ha : 0 < a) (F : 𝓗) {φ : ℝ → ℝ}
    (hφ : (F : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ)) {k η : ℝ} (hk : 0 ≤ k) (hη : 0 ≤ η)
    (hcl : ∫ x in Ioi 0, ouW a x * (φ x - k) ^ 2 ≤ (k * η) ^ 2) :
    ‖F - ((k * hermC a 0 : ℝ) : ℂ) • (hermiteBasis ha 0 : 𝓗)‖ ≤ k * η := by
  have h := norm_sub_const_sq ha F hφ k
  rw [← h] at hcl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hcl

lemma one_le_a_hermC0_sq (ha1 : 1 ≤ a) : 1 ≤ a * hermC a 0 ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [hermC_sq ha0 0]
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hsa1 : 1 ≤ Real.sqrt a := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
  have hpi : 2 ≤ Real.sqrt (2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

lemma tau_le {k η Rint C₁ C₀ nF P Z Kη : ℝ} (ha1 : 1 ≤ a) (hk : 0 < k) (hη0 : 0 ≤ η)
    (hC₀ : 0 < C₀) (hC₀a : 1 ≤ a * C₀ ^ 2) (hη : η ≤ C₀ / 2) (hηP : η ^ 2 * P ≤ Kη)
    (hnF : k * C₀ / 2 ≤ nF) (hC₁ : 0 ≤ C₁) (hZ : 0 ≤ Z) (hRint : Rint = 1 + 800 * Z * P)
    (hP0 : 0 ≤ P) :
    C₁ / nF * (|k| * Real.sqrt (2 * a * C₀ ^ 2) +
      Real.sqrt (Real.sqrt (4 * (4 * (k * η)) ^ 2 * (16 * (k * η) ^ 2 +
        a / 2 * (4 * (k * η)) ^ 2))) * Real.sqrt Rint) ≤
      2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z * Kη * a)) := by
  have ha0 : 0 < a := by linarith
  have hkη : 0 ≤ k * η := by positivity
  have hX : 4 * (4 * (k * η)) ^ 2 * (16 * (k * η) ^ 2 + a / 2 * (4 * (k * η)) ^ 2) =
      ((k * η) ^ 2) ^ 2 * (64 * (16 + 8 * a)) := by ring
  have hs1 : Real.sqrt (Real.sqrt (4 * (4 * (k * η)) ^ 2 * (16 * (k * η) ^ 2 +
      a / 2 * (4 * (k * η)) ^ 2))) = k * η * Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) := by
    rw [hX, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hkη]
  have hs2 : Real.sqrt (2 * a * C₀ ^ 2) = Real.sqrt (2 * a) * C₀ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC₀.le]
  have hR0 : 0 ≤ Rint := by rw [hRint]; positivity
  have hK0 : 0 ≤ Kη := le_trans (by positivity) hηP
  have hs3 : η * Real.sqrt Rint / C₀ ≤ Real.sqrt (1 / 4 + 800 * Z * Kη * a) := by
    rw [div_le_iff₀ hC₀]
    have h1 : (η * Real.sqrt Rint) ^ 2 ≤ (Real.sqrt (1 / 4 + 800 * Z * Kη * a) * C₀) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hR0, Real.sq_sqrt (by positivity), hRint]
      have h2 : η ^ 2 ≤ C₀ ^ 2 / 4 := by nlinarith
      have h3 : 800 * Z * (η ^ 2 * P) ≤ 800 * Z * Kη :=
        mul_le_mul_of_nonneg_left hηP (by positivity)
      have h4 : 800 * Z * Kη * 1 ≤ 800 * Z * Kη * (a * C₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hC₀a (by positivity)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hnF0 : 0 < nF := lt_of_lt_of_le (by positivity) hnF
  have hC1nF : C₁ / nF ≤ 2 * C₁ / (k * C₀) := by
    rw [div_le_div_iff₀ hnF0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hnF (show 0 ≤ 2 * C₁ by linarith)]
  rw [hs1, hs2, abs_of_pos hk]
  have hpos : 0 ≤ k * (Real.sqrt (2 * a) * C₀) +
      k * η * Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) * Real.sqrt Rint := by positivity
  calc C₁ / nF * (k * (Real.sqrt (2 * a) * C₀) +
        k * η * Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) * Real.sqrt Rint)
      ≤ 2 * C₁ / (k * C₀) * (k * (Real.sqrt (2 * a) * C₀) +
          k * η * Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) * Real.sqrt Rint) :=
        mul_le_mul_of_nonneg_right hC1nF hpos
    _ = 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
          (η * Real.sqrt Rint / C₀)) := by
        field_simp
    _ ≤ 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
          Real.sqrt (1 / 4 + 800 * Z * Kη * a)) := by gcongr

lemma rint_bound {P Ps Z : ℝ} (hPs1 : 1 ≤ Ps) (hP0 : 0 ≤ P) (hP : P ≤ 2 * Ps) (hZ : 1 ≤ Z) :
    1 / Ps ^ 20 + 100 * P ^ 2 * (2 * (Z - 1) / Ps) ≤ 1 + 800 * Z * Ps := by
  have hPs0 : 0 < Ps := by linarith
  have h1 : 1 / Ps ^ 20 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
  have h2 : P ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith
  have h3 : 100 * P ^ 2 * (2 * (Z - 1) / Ps) ≤ 800 * Z * Ps := by
    rw [mul_div_assoc', div_le_iff₀ hPs0]
    have h4 : 0 ≤ Z - 1 := by linarith
    have h5 : 100 * P ^ 2 * (2 * (Z - 1)) ≤ 100 * (4 * Ps ^ 2) * (2 * (Z - 1)) := by gcongr
    nlinarith
  linarith

end ResolventAux

section PocketResolventCore

variable {K K' : ℝ → ℝ → ℝ}

/-- The total reaction `∫_0^∞ r ≤ 1 + 800ZP` of the constructed profile (tails and strip). -/
lemma family_rint {β ν a : ℝ} {y : V5} (Fa : AsmFacts K K' β ν y) (Pr : CoupledProfile)
    (hν0 : 0 < ν) (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar a ^ 2) (hPstar0 : 0 ≤ Pstar a)
    {Ps KN : ℝ} (hPs0 : 0 < Ps) (hP1 : 1 ≤ Ps) (hPstar : Pstar a ≤ 2 * Ps) (hKN0 : 0 < KN)
    (hlog1 : 1 ≤ Real.log Ps) (hc0 : innerC0 - Ps < -(KN * Real.log Ps))
    (htail : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
      (∫ η in Ioi (KN * Real.log Ps), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤
      Ps ^ (-(((20 : ℕ) : ℝ) + 1))) :
    IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ 1 + 800 * ((KN + 96) * Real.log Ps) * Ps := by
  have hSf : ∀ x, (Pr.Sr hν0).f x ^ 2 = ν⁻¹ * Pr.F x := fun x =>
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
  set Z := (KN + 96) * Real.log Ps with hZdef
  have hKNZ : KN * Real.log Ps ≤ Z - 1 := by rw [hZdef]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0
    rw [hPF]
    unfold profE asmR
    rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail hFR
  have hle : xof Ps innerC0 (-(Z - 1)) ≤ xof Ps innerC0 (Z - 1) := by
    unfold xof
    have : (-(Z - 1) - innerC0) / Ps ≤ (Z - 1 - innerC0) / Ps :=
      div_le_div_of_nonneg_right (by nlinarith) hPs0.le
    linarith
  have hfm : Measurable (fun x => ν⁻¹ * Pr.F x) := measurable_const.mul Pr.hF
  have hfB : ∀ x, ν⁻¹ * Pr.F x ≤ 100 * Pstar a ^ 2 := by
    intro x
    calc ν⁻¹ * Pr.F x ≤ ν⁻¹ * (100 * ν * Pstar a ^ 2) :=
          mul_le_mul_of_nonneg_left (hPFb x) (inv_nonneg.mpr hν0.le)
      _ = 100 * Pstar a ^ 2 := by field_simp
  have hRintI := integral_Ioi_tail_strip hfm
    (fun x => mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x)) hfB hTi hT hle
  simp_rw [hSf]
  refine ⟨hRintI.1, hRintI.2.trans ?_⟩
  have hxd : xof Ps innerC0 (Z - 1) - xof Ps innerC0 (-(Z - 1)) = 2 * (Z - 1) / Ps := by
    unfold xof; ring
  rw [hxd]
  exact rint_bound hP1 hPstar0 hPstar (by nlinarith)

/-- The reaction mass against `Eφ`: `∫_0^∞ mEφ = ν∫_0^∞ rm`. -/
lemma family_mass_E {β ν a : ℝ} {y : V5} (Pr : CoupledProfile) (hν0 : 0 < ν)
    (hPE : Pr.E = profE K K' β ν y)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) {Rm : ℝ}
    (hm : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 * ouW a x = Rm) :
    ∫ x in Ioi 0, ouW a x * (Pr.E x * asmF K K' β ν y x) = ν * Rm := by
  rw [← hm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : 0 < x := hx
  have hν' : ν ≠ 0 := hν0.ne'
  have hSf : (Pr.Sr hν0).f x ^ 2 = ν⁻¹ * Pr.F x :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
  show ouW a x * (Pr.E x * asmF K K' β ν y x) = ν * ((Pr.Sr hν0).f x ^ 2 * ouW a x)
  rw [hSf, hPF x, max_eq_left hx0.le, hPE]
  field_simp

end PocketResolventCore

section ResolventCore

set_option maxHeartbeats 4000000 in
/-- **The coupled resolvent at one point from the explicit inputs** (Proposition
`centralprojv4:resolvent` at the point): the elimination bound with the pole split, the double
pole, the residue row, the columns and the total reaction, assembled by `cp_rhs_le`. -/
theorem pocket_resolvent_core (Pr : CoupledProfile) {a ν : ℝ} (ha : 0 < a) (ha400 : 400 ≤ a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)} {μc : ℝ}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μc Fd hvec) (hμc : μc = Pr.μ) (hVm : Pr.Vm.f = V)
    {C₁ : ℝ} (hC₁ : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁)
    {φ φ₁ : ℝ → ℝ}
    (hFd : ((Fd : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (φ x : ℂ))
    (hFform : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) = ∫ x in Ioi 0, ouW a x * φ₁ x ^ 2)
    {β η Kη Ps Z κ₁ M Mw : ℝ} (hβ0 : 0 < β) (hPs0 : 0 < Ps) (hPβ : Ps ≤ 2 * (a + 4) * β)
    (hcl1 : ∫ x in Ioi 0, ouW a x * (φ x - β * ν) ^ 2 ≤ (β * ν * η) ^ 2)
    (hcl2 : ∫ x in Ioi 0, ouW a x * φ₁ x ^ 2 ≤ (β * ν * η) ^ 2)
    (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2) (hηP : η ^ 2 * Ps ≤ Kη)
    (hEφ : ∫ x in Ioi 0, ouW a x * (Pr.E x * φ x) = ν * (2 * a * hermC a 0 ^ 2))
    (hZ0 : 0 ≤ Z)
    (hSi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2) (Ioi 0))
    (hS : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ 1 + 800 * Z * Ps)
    (hmi : IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 * ouW a x = 2 * a * hermC a 0 ^ 2)
    {z : ℂ} (hzlow : a ^ 2 / Ps ≤ ‖z‖) (hzs16 : ‖z‖ ≤ a / 16) (hzre : -(a / 16) ≤ z.re)
    (hPt : Ps * ‖z‖ ≤ 14 * a ^ 4 / (1 - ν)) (hμP : Pr.μ * Ps ≤ 28 * a)
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    (hMw : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Mw)
    (hκ : ‖(Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ κ₁)
    (hm₁ : ‖(innerSL ℂ (hermiteBasis ha 1 : Lp ℂ 2 (ouMeasure a))).comp ((Φ z).comp
      ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)))‖ ≤ M / Ps)
    (hM0 : 0 ≤ M) :
    ‖R z‖ ≤ cpNres a C₁ (1 + C₁) (40 * C₁) κ₁ M (28 * κ₁) (a ^ 2 + 700 * Z * a ^ 5 / (1 - ν))
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z * Kη * a))) Mw / ‖z‖ := by
  subst hμc
  have ha1 : 1 ≤ a := by linarith
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  have hC₀ := hermC_pos ha 0
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith) hz0
  have hz8 : -(a / 8) ≤ z.re := by linarith
  have hzs : ‖z‖ ≤ a / 2 := by linarith
  have hμa : Pr.μ ≤ a := by linarith
  have hzn0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hκ0 : 0 ≤ κ₁ := (norm_nonneg _).trans hκ
  -- the fuel resolvent split
  have hsplitΦ := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hzre
  -- `F` near the constant `βν`
  have hk0 : 0 < β * ν := by positivity
  have hn₀ := norm_sub_const_le ha _ hFd hk0.le hη0 hcl1
  have hd₀ : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) ≤ (β * ν * η) ^ 2 := by
    rw [hFform]; exact hcl2
  have hnF := norm_F_lower ha _ hk0.le hn₀ hη
  -- the regular resolvent
  have hid : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hC₁)
  have hρf : ‖H.regRes z hzre‖ ≤ 12 * (1 + C₁) / a := by
    refine (H.norm_regRes_le z hzre).trans ?_
    have h1 : 12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
        commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ 12 * (1 + C₁) := by linarith
    calc 12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
          commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ / (a + ‖z‖)
        ≤ 12 * (1 + C₁) / (a + ‖z‖) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 12 * (1 + C₁) / a := div_le_div_of_nonneg_left (by positivity) ha (by linarith)
  have hRfE : ∀ g, H.regRes z hzre g ∈ formDomain ha ∧
      formNormSq ha (H.regRes z hzre g) ≤ 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 := by
    intro g
    obtain ⟨hmem, -, -, -⟩ := H.regRes_spec z hzre g
    refine ⟨mem_formDomain_of_ouDomain ha ⟨_, hmem⟩, ?_⟩
    refine (H.regRes_energy z hzre g).trans ?_
    have hPg : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ≤ C₁ * ‖g‖ :=
      ((commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg g))
    have h1 : ‖g - commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ≤ (1 + C₁) * ‖g‖ := by
      have := norm_sub_le g (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g)
      linarith
    have h2 : ‖g - commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 ≤ ((1 + C₁) * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc 130 * ‖g - commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g‖ ^ 2 / (a + ‖z‖)
        ≤ 130 * ((1 + C₁) * ‖g‖) ^ 2 / a :=
          div_le_div₀ (by positivity) (by linarith) ha (by linarith)
      _ = 130 * (1 + C₁) ^ 2 / a * ‖g‖ ^ 2 := by ring
  -- the double pole and the residue row
  have hFn : 0 ≤ ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ := norm_nonneg _
  have h3 : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ ≤
      C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ := div_le_div_of_nonneg_right hC₁ hFn
  have hDP : ∀ g, ‖frameD ha ν Pr.μ (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g)‖ ≤
      C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ * (ν * (2 * a * hermC a 0 ^ 2) / hermC a 0) * ‖g‖ := by
    intro g
    have h := frameD_commonProj_le H (E := Pr.E) (fun x => by rw [← hVm]; rfl) hFd g
    rw [hEφ, abs_of_nonneg (by positivity)] at h
    refine h.trans ?_
    have hX : 0 ≤ ν * (2 * a * hermC a 0 ^ 2) / hermC a 0 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hX) (norm_nonneg g)
  have hτ : ∀ g, ‖((Pr.Sr hν0).op (frameBreg ha ν Pr.μ z
      (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) g)) : Lp ℂ 2 (ouMeasure a))‖ ≤
      C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ * (|β * ν| * Real.sqrt (2 * a * hermC a 0 ^ 2) +
        Real.sqrt (Real.sqrt (4 * (4 * (β * ν * η)) ^ 2 * (16 * (β * ν * η) ^ 2 +
          a / 2 * (4 * (β * ν * η)) ^ 2))) * Real.sqrt (1 + 800 * Z * Ps)) * ‖g‖ := by
    intro g
    have h := sr_frameBreg_commonProj_le H hν1 hν2.le hPμ0 hμa z (Pr.Sr hν0) (β * ν)
      hn₀ hd₀ hSi hS hmi (le_of_eq hm) g
    refine h.trans ?_
    have hX : 0 ≤ |β * ν| * Real.sqrt (2 * a * hermC a 0 ^ 2) +
        Real.sqrt (Real.sqrt (4 * (4 * (β * ν * η)) ^ 2 * (16 * (β * ν * η) ^ 2 +
          a / 2 * (4 * (β * ν * η)) ^ 2))) * Real.sqrt (1 + 800 * Z * Ps) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hX) (norm_nonneg g)
  -- the assembled bound at the point
  have hbound := circle_resolvent_bound Pr ha ha1 hν1 hν2.le hν0 hPμ0 hμa HΓ HΦ HR hzΓ hzΦ hzR
    hz8 hz0 hzs hu hMw (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))) (H.regRes z hzre)
    (fun x => by rw [hsplitΦ]; rfl) hC₁ hρf hRfE hDP hτ hκ hm₁ hSi hS hmi (le_of_eq hm)
  refine hbound.trans ?_
  -- the normalized inputs
  have hδ := delta_t_le ha1 hν0 hβ0 hC₀ hnF hPβ hPs0 hzlow hC₁0
  have hτ' := tau_le ha1 hk0 hη0 hC₀ (one_le_a_hermC0_sq ha1) hη hηP hnF hC₁0 hZ0 rfl hPs0.le
  have hm' := m_t_le ha1 hPs0 hzlow hM0
  have hμκ := mu_t_le' ha1 hPμ0 hμP hPs0 hzlow hκ0
  have hR := R_t_le ha hν2 hzn0 hzs16 hPt hZ0
  exact cp_rhs_le (p := C₁) ha1 hν1 hν2.le hPμ0 hPμ1 hzpos hC₁0 hC₁0 le_rfl (by positivity)
    le_rfl (rf_t_le ha hzn0 hzs16 hC₁0) (by positivity) le_rfl (by positivity) hδ
    (by positivity) hτ' hκ0 le_rfl (by positivity) hm' hμκ (by positivity) hR (by positivity)
    le_rfl ((norm_nonneg _).trans hMw) le_rfl

end ResolventCore

section PocketResolventAt

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The coupled resolvent at one point of the pocket annulus** (Proposition
`centralprojv4:resolvent`, equation `centralprojv4:coupledresolvent` at the point). -/
theorem pocket_resolvent_at {β ν N₀ a : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (ha : 0 < a) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPstar0 : 0 ≤ Pstar a)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {Cf0 : ℝ} (hCf00 : 0 ≤ Cf0) {ξm KN C : ℝ}
    (hzΦ : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * asmP K K' β ν y ξm ^ 4 * ‖g‖)
    (hout : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 →
        serSol ν a 0 (2 * a * b - a - Pr.μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧
        ‖evenV ν a (2 * a * b - a - Pr.μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x =
          (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν Pr.μ (2 * a * b) gm gm1 x -
            cOut a ν Pr.μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1|) ∧
        ‖cOut a ν Pr.μ (2 * a * b)‖ ≤ 100)
    (hsc : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG (a / 2) →
      a ^ 2 / asmP K K' β ν y ξm ≤ ‖2 * (a : ℂ) * b‖ ∧
      (hermC a 0)⁻¹ ^ 2 *
          Real.sqrt (2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) / asmP K K' β ν y ξm) *
          Real.exp (-(a * xof (asmP K K' β ν y ξm) innerC0
            (-((KN + 96) * Real.log (asmP K K' β ν y ξm))) ^ 2) / 2) ≤
        (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
      Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        ‖2 * (a : ℂ) * b‖ * (8 / a))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm) (ha64 : 64 ≤ a)
    (hPstar : Pstar a ≤ 2 * asmP K K' β ν y ξm)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN *
        Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(((20 : ℕ) : ℝ) + 1)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * 8 + 30 : ℝ)))
    (hKN0 : 0 < KN) (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (8 + a) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * a * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * a ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp a * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * 8 + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) /
          (2 * (1 + 8 + 2 * a) ^ 2))
    (hwide : a ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) ≤
      asmP K K' β ν y ξm)
    (hfin : ∀ Ks Kn Cf : ℝ, 0 ≤ Ks → Ks ≤ 7 * a * asmP K K' β ν y ξm → 0 ≤ Kn →
      Kn ≤ 2 * asmP K K' β ν y ξm → 0 ≤ Cf → Cf ≤ Cf0 * asmP K K' β ν y ξm ^ 4 →
      blockErrG a (asmP K K' β ν y ξm) innerC0
          ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * a ^ 6 / asmP K K' β ν y ξm)
          8 (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13)
          (2400000 * a * (((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) /
            asmP K K' β ν y ξm)) 100 +
        2 * tailErrG a Ks Kn (10 * Pstar a)
          (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2)) (asmP K K' β ν y ξm) Cf
          (1 / asmP K K' β ν y ξm ^ 20) ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) 100 ≤
        1 / a ^ 3)
    (ha3 : a ≤ 3 * Real.log (asmP K K' β ν y ξm))
    (hPup : asmP K K' β ν y ξm ≤ 2 * Pstar a)
    (hμE : Pr.μ * kumG (a / 2) ≤ 4) (ha400 : 400 ≤ a)
    (hkum : ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ∀ s : ℝ, a / (2 * ν) - 2 / a ≤ s → s ≤ a / (2 * ν) →
      ‖2 * (a : ℂ) * b - μ‖ ≤ 1 ∧
      ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ ≤ 1 / 4 ∧
      16 * ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumW ((2 * (a : ℂ) * b - μ) / (2 * a)) s ≤ 1 ∧
      4 ≤ ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumG s ∧
      12 ≤ s ∧ 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ s ^ 3 ∧
      8 * (‖2 * (a : ℂ) * b‖ + μ) ≤ a ^ 2)
    {Γ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith)))) R)
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar a ^ 2)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)} {μc : ℝ}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μc Fd hvec) (hμc : μc = Pr.μ) (hVm : Pr.Vm.f = V)
    {C₁ : ℝ} (hC₁ : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁)
    (hFd : ((Fd : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (asmF K K' β ν y x : ℂ))
    (hFform : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) =
      ∫ x in Ioi 0, ouW a x * asmF' K K' β ν y x ^ 2)
    {η Kη : ℝ} (hβ0 : 0 < β) (hPβ : asmP K K' β ν y ξm ≤ 2 * (a + 4) * β)
    (hcl1 : ∫ x in Ioi 0, ouW a x * (asmF K K' β ν y x - β * ν) ^ 2 ≤ (β * ν * η) ^ 2)
    (hcl2 : ∫ x in Ioi 0, ouW a x * asmF' K K' β ν y x ^ 2 ≤ (β * ν * η) ^ 2)
    (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2) (hηP : η ^ 2 * asmP K K' β ν y ξm ≤ Kη)
    (hmi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 * ouW a x =
      2 * a * hermC a 0 ^ 2)
    (b : ℂ) (hb1 : N₀ ≤ ‖b‖ * kumG (a / 2)) (hb2 : ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν))
    (hzR : 2 * (a : ℂ) * b ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith))))
    (hu : IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ (2 * a * b))
      (Φ (2 * a * b)))) {Mw : ℝ}
    (hMw : ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ (2 * a * b))
      (Φ (2 * a * b)))‖ ≤ Mw) :
    ‖R (2 * a * b)‖ ≤ cpNres a C₁ (1 + C₁) (40 * C₁)
      (7 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) * Real.sqrt Crho + 1) + Cf0)
      (221 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) * Real.sqrt Crho + 1) *
        (a + 1) ^ 4 + Cf0)
      (28 * (7 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) * Real.sqrt Crho + 1) +
        Cf0))
      (a ^ 2 + 700 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) * a ^ 5 / (1 - ν))
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) * Kη * a)))
      Mw / ‖2 * (a : ℂ) * b‖ := by
  have hν0 : 0 < ν := by linarith
  -- the columns at this point
  obtain ⟨hκ, hm₁⟩ := pocket_column_at hν1 hν2 ha Pr hPE hPμ0 hPμ1 hPF hPEc hPFc hPstar0 HΦ
    hCf00 hzΦ hΦadj hout hsc hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail hcold hKN0 hlog1 hwin
    hwide hfin ha3 hPup hμE ha400 hkum b hb1 hb2
  have hP1 : 1 ≤ asmP K K' β ν y ξm := hwin.2.2.2.2.2.2.2.2.1
  have hZ21 : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) := hwin.1
  have ha1 : 1 ≤ a := by linarith
  -- the point
  have hbsmall : ‖b‖ ≤ 1 / 8064 := (hout b hb1 hb2).1
  have hzlow := (hsc b hb1).1
  have hz : ‖2 * (a : ℂ) * b‖ = 2 * a * ‖b‖ := scaled_norm ha.le b
  have hzs16 : ‖2 * (a : ℂ) * b‖ ≤ a / 16 := by
    rw [hz]
    calc 2 * a * ‖b‖ ≤ 2 * a * (1 / 8064) := mul_le_mul_of_nonneg_left hbsmall (by positivity)
      _ ≤ a / 16 := by linarith
  have hzre : -(a / 16) ≤ (2 * (a : ℂ) * b).re := by
    have h := Complex.abs_re_le_norm (2 * (a : ℂ) * b)
    have := (abs_le.mp h).1
    linarith
  have hzpos : 0 < ‖2 * (a : ℂ) * b‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : 2 * (a : ℂ) * b ≠ 0 := norm_pos_iff.mp hzpos
  have hzΦ' := hzΦ _ hzre hz0
  -- the Kummer scale
  have hPs8 : asmP K K' β ν y ξm ≤ 8 * Real.sqrt a * Real.exp (a / 2) := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds ha1
    linarith
  have hPk := P_le_kumG_half ha400 hPs8
  have hPt : asmP K K' β ν y ξm * ‖2 * (a : ℂ) * b‖ ≤ 14 * a ^ 4 / (1 - ν) := by
    rw [hz]; exact Ps_t_le ha hν2 (norm_nonneg b) hb2 hPk hPs0.le
  have hμP : Pr.μ * asmP K K' β ν y ξm ≤ 28 * a := by
    calc Pr.μ * asmP K K' β ν y ξm ≤ Pr.μ * (7 * a * kumG (a / 2)) :=
          mul_le_mul_of_nonneg_left hPk hPμ0
      _ = 7 * a * (Pr.μ * kumG (a / 2)) := by ring
      _ ≤ 7 * a * 4 := mul_le_mul_of_nonneg_left hμE (by positivity)
      _ = 28 * a := by ring
  -- the total reaction and the reaction mass
  obtain ⟨hSi, hS⟩ := family_rint Fa Pr hν0 hPF hPFb hPstar0 hPs0 hP1 hPstar hKN0 hlog1 hc0 htail
  have hEφ := family_mass_E Pr hν0 hPE hPF hm
  have hM0 : 0 ≤ 221 * (6 * (1 + (KN + 96) * Real.log (asmP K K' β ν y ξm)) *
      Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0 := by
    have := Crho_nonneg
    have : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) := by linarith
    positivity
  exact pocket_resolvent_core Pr ha ha400 hν1 hν2 hν0 hPμ0 hPμ1 HΓ HΦ HR H hμc hVm hC₁ hFd hFform
    hβ0 hPs0 hPβ hcl1 hcl2 hη0 hη hηP hEφ (by linarith) hSi hS hmi hm hzlow hzs16 hzre hPt hμP hzR
    hzΦ' hu hMw hκ hm₁ hM0

end PocketResolventAt

end ThermoBlowup
