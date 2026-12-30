/-
# Lemma `mixedsourcev4:gaussian` as stated: vector functions, polynomial scale relations

`GaussianTransfer.lean` proves the Gaussian transfer for one scalar component under the scale
relation `P_s ≤ c_P√a_s e^{a_s/2}`. The paper only uses that the scale is `e^{a/2}` up to a fixed
polynomial factor in `a` ("only polynomial factors in `a_j` would be needed"). Here:

* `gaussian_transfer_tail_poly`, `gaussian_transfer_poly`: the same statements under
  `P_s ≤ c_P(1 + a_s)^k e^{a_s/2}` for any fixed `k ≥ 0`;
* `gaussian_transfer_vec`, `gaussian_transfer_tail_vec`: the vector form for `g = (g_u, g_v)` with
  `‖g‖²_{X²} = ∫(g_u² + g_v²)m`, as in the paper;
* `DirectHyp.scale_poly` and `Pstar_le_poly`: both scales of the constructed family, the true
  scale `P = √(2 max E/ν)` (`DirectHyp`) and `P_*(a)`, satisfy the relation with `k = 2`
  (`P ≤ 120(1 + a)²e^{a/2}`, `P_* ≤ 4(1 + a)²e^{a/2}`), and they are `≥ 1`.
-/
import ThermoBlowup.GaussianTransfer
import ThermoBlowup.ActualB2
import ThermoBlowup.ColdMatching

open Real Set Filter MeasureTheory

namespace ThermoBlowup

/-- The scale relation turns the Gaussian factor into a power of `P_s`:
`e^{-(a_s-1)ρ/2} ≤ e^{ρ/2} (c_P(1 + a_s)^k)^ρ P_s^{-ρ}` when `P_s ≤ c_P(1 + a_s)^k e^{a_s/2}`. -/
lemma exp_le_scale_poly {as Ps cP ρ k : ℝ} (has : 1 ≤ as) (hPs : 0 < Ps) (hcP : 0 < cP) (hρ : 0 ≤ ρ)
    (hscale : Ps ≤ cP * (1 + as) ^ k * exp (as / 2)) :
    exp (-((as - 1) * ρ) / 2) ≤ exp (ρ / 2) * ((cP * (1 + as) ^ k) ^ ρ * Ps ^ (-ρ)) := by
  have hsa : 0 < (1 + as) ^ k := rpow_pos_of_pos (by linarith) _
  have hc : 0 < cP * (1 + as) ^ k := mul_pos hcP hsa
  have h1 : exp (-((as - 1) * ρ) / 2) = exp (ρ / 2) * exp (as / 2) ^ (-ρ) := by
    rw [← exp_mul, ← exp_add]; congr 1; ring
  have h2 : Ps / (cP * (1 + as) ^ k) ≤ exp (as / 2) := by
    rw [div_le_iff₀ hc]; linarith
  have h3 : exp (as / 2) ^ (-ρ) ≤ (Ps / (cP * (1 + as) ^ k)) ^ (-ρ) :=
    rpow_le_rpow_of_nonpos (div_pos hPs hc) h2 (by linarith)
  have h4 : (Ps / (cP * (1 + as) ^ k)) ^ (-ρ) = (cP * (1 + as) ^ k) ^ ρ * Ps ^ (-ρ) := by
    rw [div_rpow hPs.le hc.le, rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (h3.trans h4.le) (exp_pos _).le

/-- **Lemma `mixedsourcev4:gaussian`, physical tail, with a polynomial scale relation** (squared
norms, one component). Fix `R ≥ 1`,
`B, q₀, q, A ≥ 0`, `c_P > 0` and `N₀(a) = K₀(1+a)^{m₀}`, and let `R₀ = √(2B + 2A) + 3`. There
are `C, m ≥ 0` such that for every pair with `a_s ≥ 1`, `|a_s - a_t| ≤ 1`, `P_t/P_s ≤ R`,
`1 ≤ P_s ≤ c_P(1 + a_s)^k e^{a_s/2}` (`k ≥ 0`), and every measurable `g` with
`|g(x)| ≤ N₀(a_t) P_t^B (1+x)^{q₀}` (`x ≥ 0`), the function `1_{x > R₀}(1+x)^q g` lies in `X_s`
and `‖1_{x > R₀}(1+x)^q g‖²_{X_s} ≤ C(1+a_s)^m P_s^{-2A}`. Only the envelope bound is used. -/
theorem gaussian_transfer_tail_poly {R B q₀ q A cP K₀ m₀ k : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hA : 0 ≤ A) (hcP : 0 < cP) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (hk : 0 ≤ k) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {g : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Pt / Ps ≤ R → Ps ≤ cP * (1 + as) ^ k * exp (as / 2) → Measurable g →
        (∀ x, 0 ≤ x → |g x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ B * (1 + x) ^ q₀) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x)
            (Ioi (transferRadius B A)) ∧
          ∫ x in Ioi (transferRadius B A), (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
  have hR₀3 : 3 ≤ transferRadius B A := three_le_transferRadius B A
  have hR₀2 : 2 * B + 2 * A ≤ transferRadius B A ^ 2 := transferRadius_sq (by linarith)
  set R₀ := transferRadius B A with hR₀
  set ρ := R₀ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hMi : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * (q + q₀)) * gw 1 x) (Ioi 0) :=
    integrableOn_poly_gw (by linarith)
  set M := ∫ x in Ioi 0, (1 + x) ^ (2 * (q + q₀)) * gw 1 x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have h1x : 0 < 1 + x := by have : (0 : ℝ) < x := hx; linarith
    exact mul_nonneg (rpow_nonneg h1x.le _) (gw_pos 1 x).le
  set K₁ := K₀ * 2 ^ m₀ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hR0 : 0 < R := by linarith
  refine ⟨K₁ ^ 2 * R ^ (2 * B) * exp (ρ / 2) * M * cP ^ ρ, 2 * m₀ + k * ρ, by positivity,
    by positivity, ?_⟩
  intro as at' Ps Pt g has hdiff hPs hPt hn2 hscale hg henv
  have hPs0 : 0 < Ps := by linarith
  have has0 : 0 < as := by linarith
  have h1as : 0 < 1 + as := by linarith
  obtain ⟨hK0, hKK2⟩ := poly_shift hK₀ hm₀ has0.le hdiff
  set K := K₀ * (1 + at') ^ m₀ with hK
  have hPtPs : Pt ≤ R * Ps := (div_le_iff₀ hPs0).mp hn2
  have hPt2B : Pt ^ (2 * B) ≤ R ^ (2 * B) * Ps ^ (2 * B) := by
    rw [← mul_rpow hR0.le hPs0.le]
    exact rpow_le_rpow hPt.le hPtPs (by linarith)
  have hexp := exp_le_scale_poly has hPs0 hcP hρ0 hscale
  have hsqa : (cP * (1 + as) ^ k) ^ ρ ≤ cP ^ ρ * (1 + as) ^ (k * ρ) := by
    rw [mul_rpow hcP.le (rpow_nonneg h1as.le _), ← rpow_mul h1as.le]
  set E := exp (-((as - 1) * ρ) / 2) with hEdef
  have hE0 : 0 ≤ E := (exp_pos _).le
  have hE : E ≤ exp (ρ / 2) * (cP ^ ρ * (1 + as) ^ (k * ρ) * Ps ^ (-ρ)) := by
    refine hexp.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    exact mul_le_mul_of_nonneg_right hsqa (rpow_nonneg hPs0.le _)
  -- the pointwise tail bound
  have hpt : ∀ x : ℝ, R₀ < x → (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      K ^ 2 * Pt ^ (2 * B) * E * ((1 + x) ^ (2 * (q + q₀)) * gw 1 x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have h1x : 0 < 1 + x := by linarith
    have hg2 : g x ^ 2 ≤ K ^ 2 * Pt ^ (2 * B) * (1 + x) ^ (2 * q₀) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (henv x hx0) 2
      rw [sq_abs, mul_pow, mul_pow, rpow_sq_eq hPt.le, rpow_sq_eq h1x.le] at h
      exact h
    have hgw : gw as x ≤ E * gw 1 x := gw_tail_le has (by linarith) hx.le
    have hq1 : 0 ≤ (1 + x) ^ (2 * q) := rpow_nonneg h1x.le _
    have hcomb : (1 + x) ^ (2 * q) * (1 + x) ^ (2 * q₀) = (1 + x) ^ (2 * (q + q₀)) := by
      rw [← rpow_add h1x]; congr 1; ring
    calc (1 + x) ^ (2 * q) * g x ^ 2 * gw as x
        ≤ (1 + x) ^ (2 * q) * (K ^ 2 * Pt ^ (2 * B) * (1 + x) ^ (2 * q₀)) * (E * gw 1 x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg2 hq1) hgw (gw_pos as x).le
            (mul_nonneg hq1 (mul_nonneg (mul_nonneg (sq_nonneg K) (rpow_nonneg hPt.le _))
              (rpow_nonneg h1x.le _)))
      _ = K ^ 2 * Pt ^ (2 * B) * E * ((1 + x) ^ (2 * q) * (1 + x) ^ (2 * q₀) * gw 1 x) := by
          ring
      _ = _ := by rw [hcomb]
  have hgm : Measurable (gw as) := (continuous_gw as).measurable
  have hfm : Measurable fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x := by fun_prop
  have hdomI : IntegrableOn (fun x : ℝ => K ^ 2 * Pt ^ (2 * B) * E *
      ((1 + x) ^ (2 * (q + q₀)) * gw 1 x)) (Ioi R₀) :=
    Integrable.const_mul (hMi.mono_set (Ioi_subset_Ioi (by linarith))) _
  have hI : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x) (Ioi R₀) := by
    refine Integrable.mono' hdomI hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1x : 0 < 1 + x := by have : R₀ < x := hx; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg h1x.le _) (sq_nonneg _))
      (gw_pos as x).le)]
    exact hpt x hx
  refine ⟨hI, ?_⟩
  have hint1 : ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      ∫ x in Ioi R₀, K ^ 2 * Pt ^ (2 * B) * E * ((1 + x) ^ (2 * (q + q₀)) * gw 1 x) :=
    setIntegral_mono_on hI hdomI measurableSet_Ioi fun x hx => hpt x hx
  have hint2 : ∫ x in Ioi R₀, (1 + x) ^ (2 * (q + q₀)) * gw 1 x ≤ M := by
    refine setIntegral_mono_set hMi ?_ (ae_of_all _ (Ioi_subset_Ioi (by linarith)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1x : 0 < 1 + x := by have : (0 : ℝ) < x := hx; linarith
    exact mul_nonneg (rpow_nonneg h1x.le _) (gw_pos 1 x).le
  rw [integral_const_mul] at hint1
  have hstep : K ^ 2 * Pt ^ (2 * B) * E * M ≤
      K₁ ^ 2 * (1 + as) ^ (2 * m₀) * (R ^ (2 * B) * Ps ^ (2 * B)) *
        (exp (ρ / 2) * (cP ^ ρ * (1 + as) ^ (k * ρ) * Ps ^ (-ρ))) * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    apply mul_le_mul _ hE hE0 (by positivity)
    exact mul_le_mul hKK2 hPt2B (rpow_nonneg hPt.le _) (by positivity)
  have heq : K₁ ^ 2 * (1 + as) ^ (2 * m₀) * (R ^ (2 * B) * Ps ^ (2 * B)) *
        (exp (ρ / 2) * (cP ^ ρ * (1 + as) ^ (k * ρ) * Ps ^ (-ρ))) * M =
      K₁ ^ 2 * R ^ (2 * B) * exp (ρ / 2) * M * cP ^ ρ * (1 + as) ^ (2 * m₀ + k * ρ) *
        Ps ^ (2 * B + -ρ) := by
    rw [rpow_add h1as, rpow_add hPs0]; ring
  have hfin : Ps ^ (2 * B + -ρ) ≤ Ps ^ (-(2 * A)) :=
    rpow_le_rpow_of_exponent_le hPs (by linarith)
  calc ∫ x in Ioi R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x
      ≤ K ^ 2 * Pt ^ (2 * B) * E * M :=
        hint1.trans (mul_le_mul_of_nonneg_left hint2 (by positivity))
    _ ≤ _ := hstep
    _ = _ := heq
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (by positivity)

/-- **Lemma `mixedsourcev4:gaussian` with a polynomial scale relation** (squared norms, one
component). Fix `R ≥ 1`,
`α, B, q₀, q ≥ 0`, `c_P > 0` and `N₀(a) = K₀(1+a)^{m₀}`. There are `C, m ≥ 0` such that for every
pair with `a_s ≥ 1`, `|a_s - a_t| ≤ 1`, `R^{-1} ≤ P_s/P_t ≤ R`,
`1 ≤ P_s ≤ c_P(1 + a_s)^k e^{a_s/2}` (`k ≥ 0`), and every measurable `g ∈ X_t` with
`‖g‖²_{X_t} ≤ (N₀(a_t) P_t^{-α})²` and `|g(x)| ≤ N₀(a_t) P_t^B (1+x)^{q₀}` (`x ≥ 0`), the function
`(1+x)^q g` lies in `X_s` and `‖(1+x)^q g‖²_{X_s} ≤ C(1+a_s)^m P_s^{-2α}`. -/
theorem gaussian_transfer_poly {R α B q₀ q cP K₀ m₀ k : ℝ} (hR : 1 ≤ R) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hcP : 0 < cP) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (hk : 0 ≤ k) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {g : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R → Ps ≤ cP * (1 + as) ^ k * exp (as / 2) → Measurable g →
        IntegrableOn (fun x => g x ^ 2 * gw at' x) (Ioi 0) →
        ∫ x in Ioi 0, g x ^ 2 * gw at' x ≤ (K₀ * (1 + at') ^ m₀ * Pt ^ (-α)) ^ 2 →
        (∀ x, 0 ≤ x → |g x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ B * (1 + x) ^ q₀) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x) (Ioi 0) ∧
          ∫ x in Ioi 0, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * α)) := by
  obtain ⟨Ct, mt, hCt, hmt, htail⟩ := gaussian_transfer_tail_poly hR hB hq₀ hq hα hcP hK₀ hm₀ hk
  have hR₀3 : 3 ≤ transferRadius B α := three_le_transferRadius B α
  set R₀ := transferRadius B α with hR₀
  have hR₀0 : 0 < R₀ := by linarith
  set ρ := R₀ ^ 2 with hρ
  set K₁ := K₀ * 2 ^ m₀ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hR0 : 0 < R := by linarith
  set Cc := (1 + R₀) ^ (2 * q) * exp (ρ / 2) * K₁ ^ 2 * R ^ (2 * α) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨Ct + Cc, max mt (2 * m₀), by positivity, le_max_of_le_left hmt, ?_⟩
  intro as at' Ps Pt g has hdiff hPs hPt hn1 hn2 hscale hg hgi hgt henv
  obtain ⟨hIt, hIntt⟩ := htail has hdiff hPs hPt hn2 hscale hg henv
  have hPs0 : 0 < Ps := by linarith
  have h1as : 0 < 1 + as := by linarith
  have hat1 : at' - 1 ≤ as := by have := (abs_le.mp hdiff).1; linarith
  obtain ⟨hK0, hKK2⟩ := poly_shift hK₀ hm₀ (by linarith) hdiff
  set K := K₀ * (1 + at') ^ m₀ with hK
  -- the compact part
  have hcpt : ∀ x ∈ Ioc (0 : ℝ) R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      (1 + R₀) ^ (2 * q) * exp (ρ / 2) * (g x ^ 2 * gw at' x) := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h1 : (1 + x) ^ (2 * q) ≤ (1 + R₀) ^ (2 * q) :=
      rpow_le_rpow h1x.le (by linarith [hx.2]) (by linarith)
    have h2 : gw as x ≤ exp (ρ / 2) * gw at' x :=
      gw_ratio_le hat1 (by rw [abs_of_pos hx.1]; exact hx.2)
    calc (1 + x) ^ (2 * q) * g x ^ 2 * gw as x
        ≤ (1 + R₀) ^ (2 * q) * g x ^ 2 * (exp (ρ / 2) * gw at' x) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h2 (gw_pos _ _).le
            (mul_nonneg (rpow_nonneg (by linarith) _) (sq_nonneg _))
      _ = _ := by ring
  have hgm : Measurable (gw as) := (continuous_gw as).measurable
  have hfm : Measurable fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x := by fun_prop
  have hdomc : IntegrableOn (fun x : ℝ => (1 + R₀) ^ (2 * q) * exp (ρ / 2) *
      (g x ^ 2 * gw at' x)) (Ioc 0 R₀) :=
    Integrable.const_mul (hgi.mono_set Ioc_subset_Ioi_self) _
  have hIc : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * q) * g x ^ 2 * gw as x) (Ioc 0 R₀) := by
    refine Integrable.mono' hdomc hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg h1x.le _) (sq_nonneg _))
      (gw_pos as x).le)]
    exact hcpt x hx
  have hsplit : Ioc (0 : ℝ) R₀ ∪ Ioi R₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hR₀0.le
  refine ⟨by rw [← hsplit]; exact hIc.union hIt, ?_⟩
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIc hIt]
  -- the L² hypothesis at the nearby parameter
  have hPsPt : Ps / R ≤ Pt := by
    rw [div_le_iff₀ hR0]; have := (div_le_iff₀ hPt).mp hn1; linarith
  have hPtα : Pt ^ (-α) ≤ R ^ α * Ps ^ (-α) := by
    have h1 : Pt ^ (-α) ≤ (Ps / R) ^ (-α) :=
      rpow_le_rpow_of_nonpos (div_pos hPs0 hR0) hPsPt (by linarith)
    rwa [div_rpow hPs0.le hR0.le, rpow_neg hR0.le (α), div_inv_eq_mul, mul_comm] at h1
  have hL2 : (K * Pt ^ (-α)) ^ 2 ≤ K₁ ^ 2 * (1 + as) ^ (2 * m₀) * R ^ (2 * α) *
      Ps ^ (-(2 * α)) := by
    have h1 : (Pt ^ (-α)) ^ 2 ≤ (R ^ α * Ps ^ (-α)) ^ 2 :=
      pow_le_pow_left₀ (rpow_nonneg hPt.le _) hPtα 2
    rw [mul_pow, rpow_sq_eq hR0.le, rpow_sq_eq hPs0.le, show 2 * -α = -(2 * α) by ring] at h1
    rw [mul_pow]
    calc K ^ 2 * (Pt ^ (-α)) ^ 2
        ≤ (K₁ ^ 2 * (1 + as) ^ (2 * m₀)) * (R ^ (2 * α) * Ps ^ (-(2 * α))) :=
          mul_le_mul hKK2 h1 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hcomp : ∫ x in Ioc 0 R₀, (1 + x) ^ (2 * q) * g x ^ 2 * gw as x ≤
      Cc * (1 + as) ^ (2 * m₀) * Ps ^ (-(2 * α)) := by
    have h1 := setIntegral_mono_on hIc hdomc measurableSet_Ioc hcpt
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioc 0 R₀, g x ^ 2 * gw at' x ≤ ∫ x in Ioi 0, g x ^ 2 * gw at' x :=
      setIntegral_mono_set hgi (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos _ _).le)
        (ae_of_all _ Ioc_subset_Ioi_self)
    have hc0 : 0 ≤ (1 + R₀) ^ (2 * q) * exp (ρ / 2) := by positivity
    calc _ ≤ _ := h1
      _ ≤ (1 + R₀) ^ (2 * q) * exp (ρ / 2) *
            (K₁ ^ 2 * (1 + as) ^ (2 * m₀) * R ^ (2 * α) * Ps ^ (-(2 * α))) :=
          mul_le_mul_of_nonneg_left ((h2.trans hgt).trans hL2) hc0
      _ = _ := by rw [hCc]; ring
  have hpow1 : (1 + as) ^ (2 * m₀) ≤ (1 + as) ^ max mt (2 * m₀) :=
    rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  have hpow2 : (1 + as) ^ mt ≤ (1 + as) ^ max mt (2 * m₀) :=
    rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hPsα : 0 ≤ Ps ^ (-(2 * α)) := rpow_nonneg hPs0.le _
  calc _ ≤ Cc * (1 + as) ^ (2 * m₀) * Ps ^ (-(2 * α)) + Ct * (1 + as) ^ mt * Ps ^ (-(2 * α)) :=
        add_le_add hcomp hIntt
    _ ≤ Cc * (1 + as) ^ max mt (2 * m₀) * Ps ^ (-(2 * α)) +
          Ct * (1 + as) ^ max mt (2 * m₀) * Ps ^ (-(2 * α)) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hCc0) hPsα)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCt) hPsα)
    _ = (Ct + Cc) * (1 + as) ^ max mt (2 * m₀) * Ps ^ (-(2 * α)) := by ring


/-! ### The vector form -/

lemma sq_le_sum_sq_left (u v : ℝ) : u ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]

lemma sq_le_sum_sq_right (u v : ℝ) : v ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u]

/-- The components of an `X²` function: `g_u² m, g_v² m` are integrable with integrals at most
that of `(g_u² + g_v²)m`. -/
lemma components_of_vec {b : ℝ} {gu gv : ℝ → ℝ} (hu : Measurable gu) (hv : Measurable gv)
    (hI : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw b x) (Ioi 0)) :
    IntegrableOn (fun x => gu x ^ 2 * gw b x) (Ioi 0) ∧
    IntegrableOn (fun x => gv x ^ 2 * gw b x) (Ioi 0) ∧
    ∫ x in Ioi 0, gu x ^ 2 * gw b x ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw b x ∧
    ∫ x in Ioi 0, gv x ^ 2 * gw b x ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw b x := by
  have hgm : Measurable (gw b) := (continuous_gw b).measurable
  have hIu : IntegrableOn (fun x => gu x ^ 2 * gw b x) (Ioi 0) := by
    refine Integrable.mono' hI (by fun_prop : Measurable fun x => gu x ^ 2 * gw b x).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos b x).le)]
    exact mul_le_mul_of_nonneg_right (sq_le_sum_sq_left _ _) (gw_pos b x).le
  have hIv : IntegrableOn (fun x => gv x ^ 2 * gw b x) (Ioi 0) := by
    refine Integrable.mono' hI (by fun_prop : Measurable fun x => gv x ^ 2 * gw b x).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos b x).le)]
    exact mul_le_mul_of_nonneg_right (sq_le_sum_sq_right _ _) (gw_pos b x).le
  refine ⟨hIu, hIv, ?_, ?_⟩
  · exact setIntegral_mono_on hIu hI measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (sq_le_sum_sq_left _ _) (gw_pos b x).le
  · exact setIntegral_mono_on hIv hI measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (sq_le_sum_sq_right _ _) (gw_pos b x).le

/-- `|g_u|, |g_v| ≤ |g| = √(g_u² + g_v²)`. -/
lemma abs_le_vec_norm (u v : ℝ) : |u| ≤ √(u ^ 2 + v ^ 2) ∧ |v| ≤ √(u ^ 2 + v ^ 2) :=
  ⟨Real.abs_le_sqrt (sq_le_sum_sq_left u v), Real.abs_le_sqrt (sq_le_sum_sq_right u v)⟩

/-- **Lemma `mixedsourcev4:gaussian`, equation `(mixedsourcev4:gaussianbound)`, for vector
functions** (squared norms). Fix `R ≥ 1`, `α, B, q₀, q ≥ 0`, `c_P > 0`, `k ≥ 0` and
`N₀(a) = K₀(1 + a)^{m₀}`. There are `C, m ≥ 0` such that for every pair with `a_s ≥ 1`,
`|a_s − a_t| ≤ 1`, `R⁻¹ ≤ P_s/P_t ≤ R`, `1 ≤ P_s ≤ c_P(1 + a_s)^ke^{a_s/2}`, and every measurable
`g = (g_u, g_v)` with `‖g‖²_{X_t²} ≤ (N₀(a_t)P_t^{−α})²` and `|g(x)| ≤ N₀(a_t)P_t^B(1 + x)^{q₀}`,
`(1 + x)^qg ∈ X_s²` and `‖(1 + x)^qg‖²_{X_s²} ≤ C(1 + a_s)^mP_s^{−2α}`. -/
theorem gaussian_transfer_vec {R α B q₀ q cP K₀ m₀ k : ℝ} (hR : 1 ≤ R) (hα : 0 ≤ α)
    (hB : 0 ≤ B) (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hcP : 0 < cP) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀)
    (hk : 0 ≤ k) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {gu gv : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R → Ps ≤ cP * (1 + as) ^ k * exp (as / 2) →
        Measurable gu → Measurable gv →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw at' x) (Ioi 0) →
        ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x ≤ (K₀ * (1 + at') ^ m₀ * Pt ^ (-α)) ^ 2 →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + at') ^ m₀ * Pt ^ B * (1 + x) ^ q₀) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
          ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * α)) := by
  obtain ⟨C, m, hC, hm, H⟩ := gaussian_transfer_poly hR hα hB hq₀ hq hcP hK₀ hm₀ hk
  refine ⟨2 * C, m, by positivity, hm, ?_⟩
  intro as at' Ps Pt gu gv has hdiff hPs hPt hn1 hn2 hscale hu hv hgi hgt henv
  obtain ⟨hIu, hIv, hiu, hiv⟩ := components_of_vec hu hv hgi
  obtain ⟨h1, h2⟩ := H has hdiff hPs hPt hn1 hn2 hscale hu hIu (hiu.trans hgt)
    (fun x hx => (abs_le_vec_norm _ _).1.trans (henv x hx))
  obtain ⟨h3, h4⟩ := H has hdiff hPs hPt hn1 hn2 hscale hv hIv (hiv.trans hgt)
    (fun x hx => (abs_le_vec_norm _ _).2.trans (henv x hx))
  have e : (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) =
      fun x => (1 + x) ^ (2 * q) * gu x ^ 2 * gw as x + (1 + x) ^ (2 * q) * gv x ^ 2 * gw as x := by
    funext x; ring
  rw [e]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3]
  linarith

/-- **Lemma `mixedsourcev4:gaussian`, equation `(mixedsourcev4:physicaltail)`, for vector
functions** (squared norms): with `R₀ = √(2B + 2A) + 3`,
`‖1_{x > R₀}(1 + x)^qg‖²_{X_s²} ≤ C(1 + a_s)^mP_s^{−2A}`, from the envelope bound alone. -/
theorem gaussian_transfer_tail_vec {R B q₀ q A cP K₀ m₀ k : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (hA : 0 ≤ A) (hcP : 0 < cP) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀)
    (hk : 0 ≤ k) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {gu gv : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Pt / Ps ≤ R → Ps ≤ cP * (1 + as) ^ k * exp (as / 2) → Measurable gu → Measurable gv →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + at') ^ m₀ * Pt ^ B * (1 + x) ^ q₀) →
        IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x)
            (Ioi (transferRadius B A)) ∧
          ∫ x in Ioi (transferRadius B A), (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
  obtain ⟨C, m, hC, hm, H⟩ := gaussian_transfer_tail_poly hR hB hq₀ hq hA hcP hK₀ hm₀ hk
  refine ⟨2 * C, m, by positivity, hm, ?_⟩
  intro as at' Ps Pt gu gv has hdiff hPs hPt hn2 hscale hu hv henv
  obtain ⟨h1, h2⟩ := H has hdiff hPs hPt hn2 hscale hu
    (fun x hx => (abs_le_vec_norm _ _).1.trans (henv x hx))
  obtain ⟨h3, h4⟩ := H has hdiff hPs hPt hn2 hscale hv
    (fun x hx => (abs_le_vec_norm _ _).2.trans (henv x hx))
  have e : (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) =
      fun x => (1 + x) ^ (2 * q) * gu x ^ 2 * gw as x + (1 + x) ^ (2 * q) * gv x ^ 2 * gw as x := by
    funext x; ring
  rw [e]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3]
  linarith

/-! ### The scale relations of the constructed family -/

/-- **The true scale** `P = √(2 max E/ν)` of a profile under `DirectHyp` satisfies
`1 ≤ P ≤ 120(1 + a)²e^{a/2}`. -/
lemma DirectHyp.scale_poly {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P c₀ Cq E F f f') :
    1 ≤ P ∧ P ≤ 120 * (1 + a) ^ (2 : ℝ) * exp (a / 2) := by
  have hPl := P_large H.ha H.hPa.1
  have ha : 0 ≤ a := by linarith [H.ha]
  refine ⟨by linarith, ?_⟩
  have h1 := H.hm1.2
  have e : P = P * exp (-(a / 2)) * exp (a / 2) := by rw [mul_assoc, ← exp_add]; simp
  rw [e, rpow_two]
  have h2 : a ^ 2 ≤ (1 + a) ^ 2 := pow_le_pow_left₀ ha (by linarith) 2
  calc P * exp (-(a / 2)) * exp (a / 2) ≤ 120 * a ^ 2 * exp (a / 2) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ ≤ 120 * (1 + a) ^ 2 * exp (a / 2) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith

/-- **The differentiable scale** `P_*(a)` satisfies `1 ≤ P_* ≤ 4(1 + a)²e^{a/2}` for `a ≥ 1`. -/
lemma Pstar_le_poly {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ Pstar a ∧ Pstar a ≤ 4 * (1 + a) ^ (2 : ℝ) * exp (a / 2) := by
  obtain ⟨h1, h2⟩ := Pstar_bounds ha
  have ha0 : 0 ≤ a := by linarith
  have hs1 : 1 ≤ √a := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha
  have hsa : √a ≤ (1 + a) ^ 2 := by
    calc √a ≤ √(a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a := Real.sqrt_sq ha0
      _ ≤ (1 + a) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have := one_le_exp (by positivity : (0 : ℝ) ≤ a / 2)
    nlinarith
  · rw [rpow_two]
    calc Pstar a ≤ 4 * √a * exp (a / 2) := h2
      _ ≤ 4 * (1 + a) ^ 2 * exp (a / 2) := by
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          linarith

end ThermoBlowup
