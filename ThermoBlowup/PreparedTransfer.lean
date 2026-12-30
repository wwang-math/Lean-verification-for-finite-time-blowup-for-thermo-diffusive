/-
# Nearby transfer of prepared sources
(Corollaries `rawprepv5:transfer`, `filteredprepv6:nearby`, and the transfer step of
Theorem `mixedsourcev4:theorem`)

For two profiles `s, t` write `m_j = e^{-a_j x²/2}`, `X_j = L²(m_j dx)` on `(0, ∞)`,
`η_j = c₀ + P_j(x-1)` and `x_j(K) = 1 + (K log P_j - c₀)/P_j` (`cutX c₀ P_j K`). For a vector
source `g = (g_u, g_v)` the concrete prepared norm is
`‖g‖_{𝒢_j^{H,J,K}} = √P_j ‖g‖_{X_j²} + sup_{[0,3]}|g| + P_j^H sup_{x ≥ x_j(K)}(1+x)^{-J}|g_u(x)|`.

> **Corollary `rawprepv5:transfer`.** Let `s` be a sufficiently large profile with
> `|a_s - a_t| ≤ 1` and `R₀^{-1} ≤ P_s/P_t ≤ R₀`, and order the output cut `K_out` after the input
> cut as in Lemma `mixedsourcev4:cuts`. Then the unchanged physical source `g_t` satisfies
> `‖g_t‖_{𝒢_s^{H,J,K_out}} ≤ N(a_s)` and `‖(1+x)^q g_t‖_{X_s²} ≤ N_q(a_s)/√P_s`; for every fixed
> `A > 0` its Gaussian tail beyond a fixed radius is at most `N_A(a_s)P_s^{-A}`.

> **Corollary `filteredprepv6:nearby`** is the same statement for the filtered source
> `g_t = DW(t)/(P_tΔ_t)`, and **Theorem `mixedsourcev4:theorem`** proves it, with `‖g_t‖_{X_s²} ≤
> N(a_s)/P_s`, for the normalized geometric and modal columns, after verifying their own-profile
> envelope inputs.

All three proofs apply Lemma `mixedsourcev4:gaussian` (with `B = 0` and `α = 1/2` or `α = 1`),
keep the compact supremum, and use the ordered cuts of Lemma `mixedsourcev4:cuts` together with
`(P_s/P_t)^H ≤ R^H` for the hot fuel term. `prepared_transfer` is this common step, for any
`α ≥ 1/2` and envelope power `q₀ ≥ 0`. Its hypotheses are the own-profile inputs supplied by the
respective source theorems: `‖g_t‖_{X_t²} ≤ N₀(a_t)P_t^{-α}`, `sup_{[0,3]}|g_t| ≤ N₀(a_t)`, the hot
fuel bound `|g_{t,u}| ≤ N₀(a_t)P_t^{-H}(1+x)^J` beyond `x_t(K_in)`, and the physical envelope
`|g_t| ≤ N₀(a_t)(1+x)^{q₀}`, with `N₀(a) = K₀(1+a)^{m₀}`. The prepared bound is recorded unbundled
(`PreparedBound`): each of the three terms is at most `N`, so `‖g‖_𝒢 ≤ 3N`. Norms of weighted
functions are squared.
-/
import ThermoBlowup.GaussianTransfer
import ThermoBlowup.LogCutoffs

open Real Set Filter MeasureTheory

namespace ThermoBlowup

/-- The prepared bound of `g = (g_u, g_v)` at the profile `(a, P)` with hot cut `K`: `g ∈ X²`,
`√P‖g‖_{X²} ≤ N`, `sup_{[0,3]}|g| ≤ N` and `P^H sup_{x ≥ x(K)}(1+x)^{-J}|g_u| ≤ N`. -/
def PreparedBound (a P c₀ H J K N : ℝ) (gu gv : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) ∧
    √P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ N ∧
    (∀ x ∈ Icc (0 : ℝ) 3, √(gu x ^ 2 + gv x ^ 2) ≤ N) ∧
    (∀ x, 0 ≤ x → cutX c₀ P K ≤ x → P ^ H * ((1 + x) ^ (-J) * |gu x|) ≤ N)

/-- Unsquared polynomial shift: `K₀(1+a_t)^{m₀} ≤ K₀2^{m₀}(1+a_s)^{m₀}` for `|a_s - a_t| ≤ 1`. -/
lemma poly_shift_le {K₀ m₀ as at' : ℝ} (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (has : 0 ≤ as)
    (hdiff : |as - at'| ≤ 1) : K₀ * (1 + at') ^ m₀ ≤ K₀ * 2 ^ m₀ * (1 + as) ^ m₀ := by
  have hat0 : 0 ≤ 1 + at' := by have := (abs_le.mp hdiff).2; linarith
  have h1 : 1 + at' ≤ 2 * (1 + as) := by have := (abs_le.mp hdiff).1; linarith
  have h2 : (1 + at') ^ m₀ ≤ (2 * (1 + as)) ^ m₀ := rpow_le_rpow hat0 h1 hm₀
  rw [mul_rpow (by norm_num) (by linarith)] at h2
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK₀

lemma abs_le_vec (u v : ℝ) : |u| ≤ √(u ^ 2 + v ^ 2) := by
  rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg v])

/-- The two components of an `X²` function lie in `X`, with smaller norms. -/
lemma component_bounds {a : ℝ} {gu gv : ℝ → ℝ} (hu : Measurable gu) (hv : Measurable gv)
    (hI : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0)) :
    IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) ∧
      ∫ x in Ioi 0, gu x ^ 2 * gw a x ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x ∧
      ∫ x in Ioi 0, gv x ^ 2 * gw a x ≤ ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x := by
  have hgm : Measurable (gw a) := (continuous_gw a).measurable
  have hpu : ∀ x, gu x ^ 2 * gw a x ≤ (gu x ^ 2 + gv x ^ 2) * gw a x := fun x =>
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gv x)]) (gw_pos _ _).le
  have hpv : ∀ x, gv x ^ 2 * gw a x ≤ (gu x ^ 2 + gv x ^ 2) * gw a x := fun x =>
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (gu x)]) (gw_pos _ _).le
  have hIu : IntegrableOn (fun x => gu x ^ 2 * gw a x) (Ioi 0) :=
    Integrable.mono' hI (by fun_prop : Measurable fun x => gu x ^ 2 * gw a x).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]; exact hpu x)
  have hIv : IntegrableOn (fun x => gv x ^ 2 * gw a x) (Ioi 0) :=
    Integrable.mono' hI (by fun_prop : Measurable fun x => gv x ^ 2 * gw a x).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]; exact hpv x)
  exact ⟨hIu, hIv, setIntegral_mono_on hIu hI measurableSet_Ioi fun x _ => hpu x,
    setIntegral_mono_on hIv hI measurableSet_Ioi fun x _ => hpv x⟩

/-- Adding the two components of a weighted squared norm. -/
lemma integral_vec_split {s : Set ℝ} {w gu gv : ℝ → ℝ}
    (hu : IntegrableOn (fun x => w x * gu x ^ 2) s) (hv : IntegrableOn (fun x => w x * gv x ^ 2) s) :
    IntegrableOn (fun x => w x * (gu x ^ 2 + gv x ^ 2)) s ∧
      ∫ x in s, w x * (gu x ^ 2 + gv x ^ 2) = (∫ x in s, w x * gu x ^ 2) + ∫ x in s, w x * gv x ^ 2 := by
  have e : (fun x => w x * (gu x ^ 2 + gv x ^ 2)) = fun x => w x * gu x ^ 2 + w x * gv x ^ 2 :=
    funext fun x => by ring
  rw [e]
  exact ⟨hu.add hv, integral_add hu hv⟩

/-- **The nearby transfer of a prepared source** (Corollaries `rawprepv5:transfer`,
`filteredprepv6:nearby`; the transfer step of Theorem `mixedsourcev4:theorem`). -/
theorem prepared_transfer {R c₀ H J Kin Kout α q₀ q A K₀ m₀ cP : ℝ} (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hKin : 0 < Kin) (hKout : 4 * R * (Kin + |c₀| + 1) ≤ Kout) (hα : 1 / 2 ≤ α) (hq₀ : 0 ≤ q₀)
    (hq : 0 ≤ q) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (hcP : 0 < cP) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {gu gv : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R → max 1 (log R) ≤ log Ps → max 1 (log R) ≤ log Pt →
        Ps ≤ cP * √as * exp (as / 2) → Measurable gu → Measurable gv →
        IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw at' x) (Ioi 0) →
        ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x ≤ (K₀ * (1 + at') ^ m₀ * Pt ^ (-α)) ^ 2 →
        (∀ x ∈ Icc (0 : ℝ) 3, √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + at') ^ m₀) →
        (∀ x, 0 ≤ x → cutX c₀ Pt Kin ≤ x →
          |gu x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ (-H) * (1 + x) ^ J) →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + at') ^ m₀ * (1 + x) ^ q₀) →
        PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) gu gv ∧
          IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
          ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * α)) ∧
          ∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨C0, m0, hC0, hm0, hT0⟩ := gaussian_transfer (q := 0) hR hα0 le_rfl hq₀ le_rfl hcP hK₀ hm₀
  obtain ⟨Cq, mq, hCq, hmq, hTq⟩ := gaussian_transfer (q := q) hR hα0 le_rfl hq₀ hq hcP hK₀ hm₀
  obtain ⟨CA, mA, hCA, hmA, hTA⟩ := gaussian_transfer_tail (q := q) hR le_rfl hq₀ hq hA hcP hK₀ hm₀
  have hR0 : 0 < R := by linarith
  have hRH : 1 ≤ R ^ H := one_le_rpow hR hH
  set m := max (max (m0 / 2) m₀) (max mq mA) with hm
  set C := √(2 * C0) + K₀ * 2 ^ m₀ * R ^ H + 2 * Cq + 2 * CA with hC
  have hsC0 := sqrt_nonneg (2 * C0)
  have hK2 : 0 ≤ K₀ * 2 ^ m₀ * R ^ H := by positivity
  refine ⟨C, m, by positivity, le_trans hm₀ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro as at' Ps Pt gu gv has hdiff hPs hPt hn1 hn2 hls hlt hscale hu hv hI hL2 hcpt htail henv
  have hPs0 : 0 < Ps := by linarith
  have h1as : 1 ≤ 1 + as := by linarith
  have hpow : ∀ e, e ≤ m → (1 + as) ^ e ≤ (1 + as) ^ m := fun e he =>
    rpow_le_rpow_of_exponent_le h1as he
  have hm_0 : m0 / 2 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_1 : m₀ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_q : mq ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_A : mA ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNs := poly_shift_le hK₀ hm₀ (by linarith) hdiff
  -- the component inputs for Lemma `mixedsourcev4:gaussian`
  obtain ⟨hIu, hIv, hLu, hLv⟩ := component_bounds (a := at') hu hv hI
  have henv' : ∀ (f : ℝ → ℝ), (∀ x, |f x| ≤ √(gu x ^ 2 + gv x ^ 2)) →
      ∀ x, 0 ≤ x → |f x| ≤ K₀ * (1 + at') ^ m₀ * Pt ^ (0 : ℝ) * (1 + x) ^ q₀ := by
    intro f hf x hx
    rw [rpow_zero, mul_one]; exact (hf x).trans (henv x hx)
  have heu := henv' gu fun x => abs_le_vec (gu x) (gv x)
  have hev := henv' gv fun x => by rw [add_comm]; exact abs_le_vec (gv x) (gu x)
  have T0u := hT0 has hdiff hPs hPt hn1 hn2 hscale hu hIu (hLu.trans hL2) heu
  have T0v := hT0 has hdiff hPs hPt hn1 hn2 hscale hv hIv (hLv.trans hL2) hev
  have Tqu := hTq has hdiff hPs hPt hn1 hn2 hscale hu hIu (hLu.trans hL2) heu
  have Tqv := hTq has hdiff hPs hPt hn1 hn2 hscale hv hIv (hLv.trans hL2) hev
  have TAu := hTA has hdiff hPs hPt hn2 hscale hu heu
  have TAv := hTA has hdiff hPs hPt hn2 hscale hv hev
  -- weighted sums
  have hshape : ∀ (s : Set ℝ) (c : ℝ),
      (∫ x in s, (1 + x) ^ (2 * c) * (gu x ^ 2 + gv x ^ 2) * gw as x) =
        ∫ x in s, ((1 + x) ^ (2 * c) * gw as x) * (gu x ^ 2 + gv x ^ 2) :=
    fun s c => by congr 1; funext x; ring
  have hshape' : ∀ (c : ℝ) (f : ℝ → ℝ),
      (fun x => (1 + x) ^ (2 * c) * f x ^ 2 * gw as x) =
        fun x => ((1 + x) ^ (2 * c) * gw as x) * f x ^ 2 := fun c f => funext fun x => by ring
  have hshapeI : ∀ (s : Set ℝ) (c : ℝ),
      IntegrableOn (fun x => ((1 + x) ^ (2 * c) * gw as x) * (gu x ^ 2 + gv x ^ 2)) s →
      IntegrableOn (fun x => (1 + x) ^ (2 * c) * (gu x ^ 2 + gv x ^ 2) * gw as x) s :=
    fun s c h => by
      have e : (fun x => (1 + x) ^ (2 * c) * (gu x ^ 2 + gv x ^ 2) * gw as x) =
          fun x => ((1 + x) ^ (2 * c) * gw as x) * (gu x ^ 2 + gv x ^ 2) := funext fun x => by ring
      rw [e]; exact h
  -- the weighted Gaussian norm for `q`
  rw [hshape'] at Tqu Tqv TAu TAv
  obtain ⟨hIq, hEq⟩ := integral_vec_split Tqu.1 Tqv.1
  obtain ⟨hIA, hEA⟩ := integral_vec_split TAu.1 TAv.1
  have hPα : 0 ≤ Ps ^ (-(2 * α)) := (rpow_pos_of_pos hPs0 _).le
  have hPA : 0 ≤ Ps ^ (-(2 * A)) := (rpow_pos_of_pos hPs0 _).le
  have cq : ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
      C * (1 + as) ^ m * Ps ^ (-(2 * α)) := by
    rw [hshape, hEq]
    have h1 := Tqu.2
    have h2 := Tqv.2
    have hb : 2 * (Cq * (1 + as) ^ mq * Ps ^ (-(2 * α))) ≤ C * (1 + as) ^ m * Ps ^ (-(2 * α)) := by
      have : 2 * Cq ≤ C := by rw [hC]; linarith [hsC0, hK2, hCA]
      calc 2 * (Cq * (1 + as) ^ mq * Ps ^ (-(2 * α))) = 2 * Cq * (1 + as) ^ mq * Ps ^ (-(2 * α)) := by
            ring
        _ ≤ C * (1 + as) ^ m * Ps ^ (-(2 * α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul this (hpow mq hm_q)
              (rpow_nonneg (by linarith) _) (by positivity)) hPα
    linarith
  have cA : ∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
      C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
    rw [hshape, hEA]
    have h1 := TAu.2
    have h2 := TAv.2
    have hb : 2 * (CA * (1 + as) ^ mA * Ps ^ (-(2 * A))) ≤ C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
      have : 2 * CA ≤ C := by rw [hC]; linarith [hsC0, hK2, hCq]
      calc 2 * (CA * (1 + as) ^ mA * Ps ^ (-(2 * A))) = 2 * CA * (1 + as) ^ mA * Ps ^ (-(2 * A)) := by
            ring
        _ ≤ C * (1 + as) ^ m * Ps ^ (-(2 * A)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul this (hpow mA hm_A)
              (rpow_nonneg (by linarith) _) (by positivity)) hPA
    linarith
  -- the prepared terms
  have hX : √Ps * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x) ≤ C * (1 + as) ^ m := by
    have h1 := T0u.2
    have h2 := T0v.2
    simp only [mul_zero, rpow_zero, one_mul] at h1 h2
    have hIu' := T0u.1
    have hIv' := T0v.1
    simp only [mul_zero, rpow_zero, one_mul] at hIu' hIv'
    have hsum : ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x ≤
        2 * C0 * (1 + as) ^ m0 * Ps ^ (-(2 * α)) := by
      have e : (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) =
          fun x => gu x ^ 2 * gw as x + gv x ^ 2 * gw as x := funext fun x => by ring
      rw [e, integral_add hIu' hIv']
      linarith
    have hPP : Ps * Ps ^ (-(2 * α)) ≤ 1 := by
      have e : Ps * Ps ^ (-(2 * α)) = Ps ^ (1 + -(2 * α)) := by rw [rpow_add hPs0, rpow_one]
      rw [e]
      exact rpow_le_one_of_one_le_of_nonpos hPs (by linarith)
    have hY0 : 0 ≤ √(2 * C0) * (1 + as) ^ (m0 / 2) := by positivity
    have hY : √Ps * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x) ≤
        √(2 * C0) * (1 + as) ^ (m0 / 2) := by
      rw [← sqrt_mul hPs0.le, sqrt_le_left hY0, mul_pow, sq_sqrt (by positivity),
        rpow_sq_eq (by linarith), show 2 * (m0 / 2) = m0 by ring]
      have h0 : 0 ≤ 2 * C0 * (1 + as) ^ m0 := by positivity
      calc Ps * ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw as x
          ≤ Ps * (2 * C0 * (1 + as) ^ m0 * Ps ^ (-(2 * α))) :=
            mul_le_mul_of_nonneg_left hsum hPs0.le
        _ = 2 * C0 * (1 + as) ^ m0 * (Ps * Ps ^ (-(2 * α))) := by ring
        _ ≤ 2 * C0 * (1 + as) ^ m0 * 1 := mul_le_mul_of_nonneg_left hPP h0
        _ = 2 * C0 * (1 + as) ^ m0 := mul_one _
    refine hY.trans ?_
    have : √(2 * C0) ≤ C := by rw [hC]; linarith [hK2, hCq, hCA]
    exact mul_le_mul this (hpow _ hm_0) (by positivity) (by positivity)
  have hsupN : K₀ * (1 + at') ^ m₀ ≤ C * (1 + as) ^ m := by
    calc K₀ * (1 + at') ^ m₀ ≤ K₀ * 2 ^ m₀ * (1 + as) ^ m₀ := hNs
      _ ≤ K₀ * 2 ^ m₀ * R ^ H * (1 + as) ^ m := by
          have h1 : K₀ * 2 ^ m₀ ≤ K₀ * 2 ^ m₀ * R ^ H := le_mul_of_one_le_right (by positivity) hRH
          exact mul_le_mul h1 (hpow _ hm_1) (by positivity) hK2
      _ ≤ C * (1 + as) ^ m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hC]; linarith [hsC0, hCq, hCA]
  have hcuts := (log_cutoffs hR hKin hKout hPs0 hPt hn1 hn2 hls hlt).1
  have hhot : ∀ x, 0 ≤ x → cutX c₀ Ps Kout ≤ x →
      Ps ^ H * ((1 + x) ^ (-J) * |gu x|) ≤ C * (1 + as) ^ m := by
    intro x hx hxc
    have h1x : 0 < 1 + x := by linarith
    have hg := htail x hx (hcuts.trans hxc)
    have hJ : (1 + x) ^ (-J) * (1 + x) ^ J = 1 := by
      rw [rpow_neg h1x.le, inv_mul_cancel₀ (rpow_pos_of_pos h1x _).ne']
    have hratio : Ps ^ H * Pt ^ (-H) ≤ R ^ H := by
      rw [rpow_neg hPt.le, ← div_eq_mul_inv, ← div_rpow hPs0.le hPt.le]
      exact rpow_le_rpow (div_nonneg hPs0.le hPt.le) hn1 hH
    have hN0 : 0 ≤ K₀ * (1 + at') ^ m₀ :=
      mul_nonneg hK₀ (rpow_nonneg (by have := (abs_le.mp hdiff).2; linarith) _)
    calc Ps ^ H * ((1 + x) ^ (-J) * |gu x|)
        ≤ Ps ^ H * ((1 + x) ^ (-J) * (K₀ * (1 + at') ^ m₀ * Pt ^ (-H) * (1 + x) ^ J)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (rpow_nonneg h1x.le _))
            (rpow_nonneg hPs0.le _)
      _ = K₀ * (1 + at') ^ m₀ * (Ps ^ H * Pt ^ (-H)) * ((1 + x) ^ (-J) * (1 + x) ^ J) := by ring
      _ ≤ K₀ * (1 + at') ^ m₀ * R ^ H * 1 := by
          rw [hJ]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio hN0) zero_le_one
      _ ≤ K₀ * 2 ^ m₀ * (1 + as) ^ m₀ * R ^ H := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hNs (by positivity)
      _ = K₀ * 2 ^ m₀ * R ^ H * (1 + as) ^ m₀ := by ring
      _ ≤ C * (1 + as) ^ m := by
          apply mul_le_mul _ (hpow _ hm_1) (by positivity) (by positivity)
          rw [hC]; linarith [hsC0, hCq, hCA]
  have hI0 : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) := by
    have hIu' := T0u.1
    have hIv' := T0v.1
    simp only [mul_zero, rpow_zero, one_mul] at hIu' hIv'
    have e : (fun x => (gu x ^ 2 + gv x ^ 2) * gw as x) =
        fun x => gu x ^ 2 * gw as x + gv x ^ 2 * gw as x := funext fun x => by ring
    rw [e]; exact hIu'.add hIv'
  exact ⟨⟨hI0, hX, fun x hx => (hcpt x hx).trans hsupN, hhot⟩, hshapeI _ _ hIq, cq, cA⟩

/-- **Corollaries `rawprepv5:transfer` and `filteredprepv6:nearby`.** If `g_t` is prepared at its
own profile, `‖g_t‖_{𝒢_t^{H,J,K_in}} ≤ N₀(a_t)` (unbundled: each term at most `N₀(a_t)`), and has
the physical envelope `|g_t| ≤ N₀(a_t)(1+x)^{q₀}`, then for nearby profiles it is prepared at `s`
with the ordered output cut, `‖(1+x)^q g_t‖²_{X_s²} ≤ C(1+a_s)^m/P_s`, and its Gaussian tail
beyond `R₀ = √(2A) + 3` is at most `C(1+a_s)^m P_s^{-2A}` (squared). -/
theorem prepared_transfer_of_prepared {R c₀ H J Kin Kout q₀ q A K₀ m₀ cP : ℝ} (hR : 1 ≤ R)
    (hH : 0 ≤ H) (hKin : 0 < Kin) (hKout : 4 * R * (Kin + |c₀| + 1) ≤ Kout) (hq₀ : 0 ≤ q₀)
    (hq : 0 ≤ q) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hm₀ : 0 ≤ m₀) (hcP : 0 < cP) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧
      ∀ {as at' Ps Pt : ℝ} {gu gv : ℝ → ℝ}, 1 ≤ as → |as - at'| ≤ 1 → 1 ≤ Ps → 0 < Pt →
        Ps / Pt ≤ R → Pt / Ps ≤ R → max 1 (log R) ≤ log Ps → max 1 (log R) ≤ log Pt →
        Ps ≤ cP * √as * exp (as / 2) → Measurable gu → Measurable gv →
        PreparedBound at' Pt c₀ H J Kin (K₀ * (1 + at') ^ m₀) gu gv →
        (∀ x, 0 ≤ x → √(gu x ^ 2 + gv x ^ 2) ≤ K₀ * (1 + at') ^ m₀ * (1 + x) ^ q₀) →
        PreparedBound as Ps c₀ H J Kout (C * (1 + as) ^ m) gu gv ∧
          IntegrableOn (fun x => (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x) (Ioi 0) ∧
          ∫ x in Ioi 0, (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-1 : ℝ) ∧
          ∫ x in Ioi (transferRadius 0 A), (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw as x ≤
            C * (1 + as) ^ m * Ps ^ (-(2 * A)) := by
  obtain ⟨C, m, hC, hm, hT⟩ := prepared_transfer (α := 1 / 2) hR hH hKin hKout le_rfl hq₀ hq hA
    hK₀ hm₀ hcP
  refine ⟨C, m, hC, hm, ?_⟩
  intro as at' Ps Pt gu gv has hdiff hPs hPt hn1 hn2 hls hlt hscale hu hv hp henv
  obtain ⟨hI, hX, hcpt, htl⟩ := hp
  set N₀ := K₀ * (1 + at') ^ m₀ with hN₀
  set I := ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw at' x with hIdef
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun x _ =>
    mul_nonneg (by positivity) (gw_pos _ _).le
  have hN0 : 0 ≤ N₀ := (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)).trans hX
  have hL2 : I ≤ (N₀ * Pt ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [← sqrt_mul hPt.le, sqrt_le_left hN0] at hX
    rw [mul_pow, rpow_sq_eq hPt.le, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, rpow_neg_one]
    rw [← div_eq_mul_inv, le_div_iff₀ hPt]
    linarith
  have htail : ∀ x, 0 ≤ x → cutX c₀ Pt Kin ≤ x →
      |gu x| ≤ N₀ * Pt ^ (-H) * (1 + x) ^ J := by
    intro x hx hxc
    have h := htl x hx hxc
    have h1x : 0 < 1 + x := by linarith
    have e1 : Pt ^ (-H) * Pt ^ H = 1 := by
      rw [rpow_neg hPt.le, inv_mul_cancel₀ (rpow_pos_of_pos hPt _).ne']
    have e2 : (1 + x) ^ J * (1 + x) ^ (-J) = 1 := by
      rw [rpow_neg h1x.le, mul_inv_cancel₀ (rpow_pos_of_pos h1x _).ne']
    have hpos : 0 ≤ Pt ^ (-H) * (1 + x) ^ J := by positivity
    calc |gu x| = (Pt ^ (-H) * Pt ^ H) * ((1 + x) ^ J * (1 + x) ^ (-J)) * |gu x| := by
          rw [e1, e2]; ring
      _ = Pt ^ (-H) * (1 + x) ^ J * (Pt ^ H * ((1 + x) ^ (-J) * |gu x|)) := by ring
      _ ≤ Pt ^ (-H) * (1 + x) ^ J * N₀ := mul_le_mul_of_nonneg_left h hpos
      _ = N₀ * Pt ^ (-H) * (1 + x) ^ J := by ring
  obtain ⟨h1, h2, h3, h4⟩ := hT has hdiff hPs hPt hn1 hn2 hls hlt hscale hu hv hI hL2 hcpt htail henv
  refine ⟨h1, h2, ?_, h4⟩
  rwa [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num] at h3

end ThermoBlowup
