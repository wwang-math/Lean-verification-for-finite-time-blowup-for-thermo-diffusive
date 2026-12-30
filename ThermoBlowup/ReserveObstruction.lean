/-
# Why the ordinary input norm and local observation alone fail
(Proposition `reactbridgev5:obstruction`)

> **Proposition `reactbridgev5:obstruction`.** For some sufficiently large nearby profiles with
> `a_t = a_s + 1/2`, there are nonnegative smooth temperature-only columns `W_n = (0, v_n)`,
> vanishing near `x = 0`, such that `‖W_n‖_{X_t²} = 1`, `sup_{I_{K,t}}|W_n| = 0`,
> `‖√E_t (W_n)_u‖_{X_t} = 0`, but `‖H_{t,s}(W_n)‖_{X_s} → ∞`.

Here `H_{t,s}(W) = E_s^{-1/2}[(E_t - E_s)W_u + (E_tf_t - E_sf_s)W_v]`, so on a temperature-only
column `H_{t,s}(0, v) = h v` with `h = (E_tf_t - E_sf_s)/√E_s` (`reactCoeff`). The proof is the
paper's. The hot-branch asymptotics `E_jf_j ~ A_jB_j x^{-2+α_j}` and `√E_s ~ √B_s x^{-1}`
(Lemma `htail:asymptotics`) and `α_t < α_s` (from the asymptotics of `μ`) are hypotheses; from them
`|h| ≥ (A_s√B_s/2) x^{-1+α_s}` for large `x` (`reactCoeff_lower`). The columns are smooth bumps
supported in `(b_n, b_n + 1/(n+1))`, `b_n = n + 1 + X₀`, normalized in `X_t`; then
`‖h v_n‖²_{X_s} ≥ (A_s√B_s/2)² (b_n+1)^{-2(1-α_s)} e^{(a_t-a_s)b_n²/2} → ∞`. Any `a_s < a_t` works
(the paper uses `a_t = a_s + 1/2`). Since `W_n` has zero fuel component, the fuel observation
vanishes, and since `v_n = 0` on `(-∞, n]`, so does the supremum over the bounded strip `I_{K,t}`
for large `n`.
-/
import ThermoBlowup.GaussianReserve
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Real Set Filter MeasureTheory Topology

namespace ThermoBlowup

/-- The coefficient `(E_tf_t - E_sf_s)/√E_s` of `H_{t,s}` on temperature-only columns. -/
noncomputable def reactCoeff (Es Et fs ft : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Et x * ft x - Es x * fs x) / √(Es x)

/-- From the hot-branch asymptotics and `α_t < α_s`:
`|(E_tf_t - E_sf_s)/√E_s| ≥ (A_s√B_s/2) x^{-1+α_s}` for all large `x`. -/
lemma reactCoeff_lower {αs αt As At Bs Bt : ℝ} {Es Et fs ft : ℝ → ℝ} (hα : αt < αs)
    (hAs : 0 < As) (hAt : 0 < At) (hBs : 0 < Bs) (hBt : 0 < Bt)
    (ht : Tendsto (fun x => Et x * ft x / (At * Bt * x ^ (-2 + αt))) atTop (𝓝 1))
    (hs : Tendsto (fun x => Es x * fs x / (As * Bs * x ^ (-2 + αs))) atTop (𝓝 1))
    (hE : Tendsto (fun x => √(Es x) / (√Bs * x ^ (-1 : ℝ))) atTop (𝓝 1)) :
    ∃ X₀, 0 < X₀ ∧ ∀ x, X₀ ≤ x →
      As * √Bs / 2 * x ^ (-1 + αs) ≤ |reactCoeff Es Et fs ft x| := by
  set Rt := fun x => Et x * ft x / (At * Bt * x ^ (-2 + αt)) with hRt
  set Rs := fun x => Es x * fs x / (As * Bs * x ^ (-2 + αs)) with hRs
  set RE := fun x => √(Es x) / (√Bs * x ^ (-1 : ℝ)) with hRE
  have hsB : 0 < √Bs := sqrt_pos.mpr hBs
  have hκ : 0 < As * √Bs := mul_pos hAs hsB
  have hpow : Tendsto (fun x : ℝ => x ^ (αt - αs)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (sub_pos.mpr hα)
    simpa [neg_sub] using this
  have hG : Tendsto (fun x => (Rt x * (At * Bt) * x ^ (αt - αs) - Rs x * (As * Bs)) /
      (RE x * √Bs)) atTop (𝓝 ((1 * (At * Bt) * 0 - 1 * (As * Bs)) / (1 * √Bs))) :=
    (((ht.mul_const _).mul hpow).sub (hs.mul_const _)).div (hE.mul_const _) (by positivity)
  have hlim : (1 * (At * Bt) * 0 - 1 * (As * Bs)) / (1 * √Bs) = -(As * √Bs) := by
    rw [div_eq_iff (by positivity)]
    have := mul_self_sqrt hBs.le
    linear_combination As * this
  rw [hlim] at hG
  have hev : ∀ᶠ x in atTop, (Rt x * (At * Bt) * x ^ (αt - αs) - Rs x * (As * Bs)) /
      (RE x * √Bs) < -(As * √Bs) / 2 := hG.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
  refine ⟨max N 1, by positivity, fun x hx => ?_⟩
  obtain ⟨hGx, hx0⟩ := hN x ((le_max_left _ _).trans hx)
  set G := (Rt x * (At * Bt) * x ^ (αt - αs) - Rs x * (As * Bs)) / (RE x * √Bs) with hGdef
  have hREx : RE x ≠ 0 := by
    intro h0
    rw [hGdef, h0, zero_mul, div_zero] at hGx
    linarith
  have hxpos : ∀ y : ℝ, 0 < x ^ y := fun y => rpow_pos_of_pos hx0 y
  have eT : Et x * ft x = Rt x * (At * Bt * x ^ (-2 + αt)) := by
    simp only [hRt]
    rw [div_mul_cancel₀]
    exact (mul_pos (mul_pos hAt hBt) (hxpos _)).ne'
  have eS : Es x * fs x = Rs x * (As * Bs * x ^ (-2 + αs)) := by
    simp only [hRs]
    rw [div_mul_cancel₀]
    exact (mul_pos (mul_pos hAs hBs) (hxpos _)).ne'
  have eE : √(Es x) = RE x * (√Bs * x ^ (-1 : ℝ)) := by
    simp only [hRE]
    rw [div_mul_cancel₀]
    exact (mul_pos hsB (hxpos _)).ne'
  have p1 : x ^ (-2 + αt) = x ^ (αt - αs) * x ^ (-1 + αs) * x ^ (-1 : ℝ) := by
    rw [← rpow_add hx0, ← rpow_add hx0]; congr 1; ring
  have p2 : x ^ (-2 + αs) = x ^ (-1 + αs) * x ^ (-1 : ℝ) := by
    rw [← rpow_add hx0]; congr 1; ring
  have hrc : reactCoeff Es Et fs ft x = x ^ (-1 + αs) * G := by
    unfold reactCoeff
    rw [eT, eS, eE, p1, p2, hGdef]
    have h1 := (hxpos (-1 : ℝ)).ne'
    have h2 := hsB.ne'
    field_simp
  rw [hrc, abs_mul, abs_of_pos (hxpos _)]
  have hG' : As * √Bs / 2 ≤ |G| := by
    rw [abs_of_neg (by linarith : G < 0)]; linarith
  calc As * √Bs / 2 * x ^ (-1 + αs) = x ^ (-1 + αs) * (As * √Bs / 2) := by ring
    _ ≤ x ^ (-1 + αs) * |G| := mul_le_mul_of_nonneg_left hG' (hxpos _).le

/-! ### The bumps -/

/-- The left end `b_n = n + 1 + X₀` of the `n`-th bump. -/
noncomputable def obsBase (X₀ : ℝ) (n : ℕ) : ℝ := (n : ℝ) + 1 + X₀

/-- The width `1/(n+1)` of the `n`-th bump. -/
noncomputable def obsWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma obsWidth_pos (n : ℕ) : 0 < obsWidth n := by unfold obsWidth; positivity

lemma obsWidth_le_one (n : ℕ) : obsWidth n ≤ 1 := by
  unfold obsWidth
  rw [div_le_one (by positivity)]
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- A smooth bump with support `(b_n, b_n + 1/(n+1))`. -/
noncomputable def obsBump (X₀ : ℝ) (n : ℕ) : ContDiffBump (obsBase X₀ n + obsWidth n / 2) :=
  ⟨obsWidth n / 4, obsWidth n / 2, by have := obsWidth_pos n; positivity,
    by have := obsWidth_pos n; linarith⟩

lemma obsBump_eq_zero {X₀ : ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∉ Ioo (obsBase X₀ n) (obsBase X₀ n + obsWidth n)) : obsBump X₀ n x = 0 := by
  rw [← Function.notMem_support, (obsBump X₀ n).support_eq, Real.ball_eq_Ioo]
  intro hm
  apply hx
  have hr : (obsBump X₀ n).rOut = obsWidth n / 2 := rfl
  rw [hr] at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

lemma obsBump_center (X₀ : ℝ) (n : ℕ) :
    obsBump X₀ n (obsBase X₀ n + obsWidth n / 2) = 1 :=
  (obsBump X₀ n).one_of_mem_closedBall
    (Metric.mem_closedBall_self (by have := obsWidth_pos n; show (0 : ℝ) ≤ obsWidth n / 4; positivity))

/-- **Proposition `reactbridgev5:obstruction`.** -/
theorem reserve_obstruction {as at' αs αt As At Bs Bt : ℝ} {Es Et fs ft : ℝ → ℝ}
    (hlt : as < at') (hα : αt < αs) (hαs : αs ≤ 1) (hAs : 0 < As) (hAt : 0 < At)
    (hBs : 0 < Bs) (hBt : 0 < Bt) (hEs : ∀ x, 0 < x → 0 < Es x)
    (hcEs : ContinuousOn Es (Ioi 0)) (hcEt : ContinuousOn Et (Ioi 0))
    (hcfs : ContinuousOn fs (Ioi 0)) (hcft : ContinuousOn ft (Ioi 0))
    (ht : Tendsto (fun x => Et x * ft x / (At * Bt * x ^ (-2 + αt))) atTop (𝓝 1))
    (hs : Tendsto (fun x => Es x * fs x / (As * Bs * x ^ (-2 + αs))) atTop (𝓝 1))
    (hE : Tendsto (fun x => √(Es x) / (√Bs * x ^ (-1 : ℝ))) atTop (𝓝 1)) :
    ∃ v : ℕ → ℝ → ℝ, (∀ n (k : ℕ∞), ContDiff ℝ k (v n)) ∧ (∀ n x, 0 ≤ v n x) ∧
      (∀ (n : ℕ) (x : ℝ), x ≤ n → v n x = 0) ∧ (∀ n, ∫ x in Ioi 0, v n x ^ 2 * gw at' x = 1) ∧
      Tendsto (fun n => ∫ x in Ioi 0, (reactCoeff Es Et fs ft x * v n x) ^ 2 * gw as x)
        atTop atTop := by
  obtain ⟨X₀, hX₀, hlow⟩ := reactCoeff_lower hα hAs hAt hBs hBt ht hs hE
  set κ := As * √Bs / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set h := reactCoeff Es Et fs ft with hh
  have hch : ContinuousOn h (Ioi 0) := by
    refine ContinuousOn.div ((hcEt.mul hcft).sub (hcEs.mul hcfs)) hcEs.sqrt ?_
    intro x hx; exact (sqrt_pos.mpr (hEs x hx)).ne'
  have hb : ∀ n : ℕ, 1 + X₀ ≤ obsBase X₀ n := fun n => by
    unfold obsBase; have := Nat.cast_nonneg (α := ℝ) n; linarith
  -- the normalizing integrals
  set S : ℕ → ℝ := fun n => ∫ x, obsBump X₀ n x ^ 2 * gw at' x with hS
  have hsuppφ : ∀ n x, obsBump X₀ n x ≠ 0 → x ∈ Ioo (obsBase X₀ n) (obsBase X₀ n + obsWidth n) :=
    fun n x hx => by_contra fun hm => hx (obsBump_eq_zero hm)
  have hcomp : ∀ n, HasCompactSupport fun x => obsBump X₀ n x ^ 2 * gw at' x := fun n =>
    (obsBump X₀ n).hasCompactSupport.mono (Function.support_subset_iff'.mpr fun x hx => by
      rw [Function.notMem_support.mp hx]; ring)
  have hcont : ∀ n, Continuous fun x => obsBump X₀ n x ^ 2 * gw at' x := fun n =>
    ((obsBump X₀ n).continuous.pow 2).mul (continuous_gw at')
  have hSpos : ∀ n, 0 < S n := by
    intro n
    refine (hcont n).integral_pos_of_hasCompactSupport_nonneg_ne_zero (hcomp n) (fun x => ?_)
      (x := obsBase X₀ n + obsWidth n / 2) ?_
    · show 0 ≤ obsBump X₀ n x ^ 2 * gw at' x
      exact mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    · rw [obsBump_center]; simp only [one_pow, one_mul]; exact (gw_pos _ _).ne'
  set v : ℕ → ℝ → ℝ := fun n x => obsBump X₀ n x / √(S n) with hv
  have hv0 : ∀ n x, x ∉ Ioo (obsBase X₀ n) (obsBase X₀ n + obsWidth n) → v n x = 0 :=
    fun n x hx => by simp only [hv, obsBump_eq_zero hx, zero_div]
  have hset : ∀ n (F : ℝ → ℝ), (∀ x, v n x = 0 → F x = 0) → ∫ x in Ioi 0, F x = ∫ x, F x := by
    intro n F hF
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x (hv0 n x ?_)
    intro hm; apply hx; show (0 : ℝ) < x; linarith [hm.1, hb n]
  -- the normalization
  have hnorm : ∀ n, ∫ x in Ioi 0, v n x ^ 2 * gw at' x = 1 := by
    intro n
    rw [hset n _ (fun x hx => by rw [hx]; ring)]
    have e : (fun x => v n x ^ 2 * gw at' x) =
        fun x => (S n)⁻¹ * (obsBump X₀ n x ^ 2 * gw at' x) := by
      funext x; simp only [hv]; rw [div_pow, sq_sqrt (hSpos n).le]; ring
    rw [e, integral_const_mul]
    exact inv_mul_cancel₀ (hSpos n).ne'
  -- the lower bound for each bump
  set L : ℕ → ℝ := fun n => κ ^ 2 * (obsBase X₀ n + 1) ^ (2 * (-1 + αs)) *
    exp ((at' - as) * obsBase X₀ n ^ 2 / 2) with hL
  have hgrowth : ∀ n, L n ≤ ∫ x in Ioi 0, (h x * v n x) ^ 2 * gw as x := by
    intro n
    set b := obsBase X₀ n with hbdef
    set δ := obsWidth n with hδdef
    have hδ0 : 0 < δ := obsWidth_pos n
    have hδ1 : δ ≤ 1 := obsWidth_le_one n
    have hb0 : 0 < b := by linarith [hb n]
    have hL0 : 0 ≤ L n := by simp only [hL]; positivity
    have hpt : ∀ x, L n * (v n x ^ 2 * gw at' x) ≤ (h x * v n x) ^ 2 * gw as x := by
      intro x
      by_cases hx : x ∈ Ioo b (b + δ)
      · have hx0 : 0 < x := by linarith [hx.1]
        have hxX : X₀ ≤ x := by linarith [hx.1, hb n]
        have hhx := hlow x hxX
        have h1 : κ ^ 2 * x ^ (2 * (-1 + αs)) ≤ h x ^ 2 := by
          rw [← rpow_sq_eq hx0.le, ← mul_pow, ← sq_abs (h x)]
          exact pow_le_pow_left₀ (by positivity) hhx 2
        have h2 : (b + 1) ^ (2 * (-1 + αs)) ≤ x ^ (2 * (-1 + αs)) :=
          rpow_le_rpow_of_nonpos hx0 (by linarith [hx.2]) (by linarith)
        have h3 : exp ((at' - as) * b ^ 2 / 2) * gw at' x ≤ gw as x := by
          unfold gw
          rw [← exp_add]
          apply exp_le_exp.mpr
          have hx2 : b ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hb0.le hx.1.le 2
          have := mul_le_mul_of_nonneg_left hx2 (by linarith : (0 : ℝ) ≤ at' - as)
          nlinarith
        have h4 : κ ^ 2 * (b + 1) ^ (2 * (-1 + αs)) ≤ h x ^ 2 :=
          (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
        calc L n * (v n x ^ 2 * gw at' x)
            = (κ ^ 2 * (b + 1) ^ (2 * (-1 + αs))) * v n x ^ 2 *
                (exp ((at' - as) * b ^ 2 / 2) * gw at' x) := by simp only [hL]; ring
          _ ≤ h x ^ 2 * v n x ^ 2 * gw as x := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)) h3
                (mul_nonneg (exp_pos _).le (gw_pos _ _).le) (by positivity)
          _ = (h x * v n x) ^ 2 * gw as x := by ring
      · rw [hv0 n x hx]; simp
    -- integrability
    have hGi : Integrable fun x => L n * (v n x ^ 2 * gw at' x) := by
      refine Integrable.const_mul ?_ _
      have e : (fun x => v n x ^ 2 * gw at' x) =
          fun x => (S n)⁻¹ * (obsBump X₀ n x ^ 2 * gw at' x) := by
        funext x; simp only [hv]; rw [div_pow, sq_sqrt (hSpos n).le]; ring
      rw [e]
      exact ((hcont n).integrable_of_hasCompactSupport (hcomp n)).const_mul _
    have hFi : Integrable fun x => (h x * v n x) ^ 2 * gw as x := by
      have hsub : Function.support (fun x => (h x * v n x) ^ 2 * gw as x) ⊆ Icc b (b + δ) := by
        refine Function.support_subset_iff'.mpr fun x hx => ?_
        rw [hv0 n x (fun hm => hx ⟨hm.1.le, hm.2.le⟩)]; ring
      refine (integrableOn_iff_integrable_of_support_subset hsub).mp ?_
      apply ContinuousOn.integrableOn_Icc
      have hIcc : Icc b (b + δ) ⊆ Ioi 0 := fun x hx => by show (0 : ℝ) < x; linarith [hx.1]
      have hvc : Continuous (v n) := by
        simp only [hv]; exact (obsBump X₀ n).continuous.div_const _
      exact (((hch.mono hIcc).mul hvc.continuousOn).pow 2).mul (continuous_gw as).continuousOn
    rw [hset n _ (fun x hx => by rw [hx]; ring)]
    have hmono := integral_mono hGi hFi hpt
    rw [integral_const_mul, ← hset n _ (fun x hx => by rw [hx]; ring), hnorm n, mul_one] at hmono
    exact hmono
  -- `L_n → ∞`
  have hT := tendsto_exp_mul_div_rpow_atTop (2 * (1 - αs)) ((at' - as) / 4) (by linarith)
  have hy : Tendsto (fun n : ℕ => obsBase X₀ n + 1) atTop atTop := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + (2 + X₀)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine this.congr fun n => ?_
    unfold obsBase; ring
  have hLlow : ∀ n, κ ^ 2 * (exp ((at' - as) / 4 * (obsBase X₀ n + 1)) /
      (obsBase X₀ n + 1) ^ (2 * (1 - αs))) ≤ L n := by
    intro n
    set y := obsBase X₀ n + 1 with hydef
    have hy2 : 2 ≤ y := by linarith [hb n]
    have hy0 : 0 < y := by linarith
    have hyb : obsBase X₀ n = y - 1 := by rw [hydef]; ring
    have e1 : (obsBase X₀ n + 1) ^ (2 * (-1 + αs)) = (y ^ (2 * (1 - αs)))⁻¹ := by
      rw [← hydef, ← rpow_neg hy0.le]; congr 1; ring
    have e2 : exp ((at' - as) / 4 * y) ≤ exp ((at' - as) * obsBase X₀ n ^ 2 / 2) := by
      apply exp_le_exp.mpr
      rw [hyb]
      have : y / 2 ≤ (y - 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ at' - as)
      linarith
    simp only [hL]
    rw [e1, div_eq_mul_inv]
    have hinv : 0 ≤ (y ^ (2 * (1 - αs)))⁻¹ := (inv_pos.mpr (rpow_pos_of_pos hy0 _)).le
    calc κ ^ 2 * (exp ((at' - as) / 4 * y) * (y ^ (2 * (1 - αs)))⁻¹)
        = κ ^ 2 * (y ^ (2 * (1 - αs)))⁻¹ * exp ((at' - as) / 4 * y) := by ring
      _ ≤ κ ^ 2 * (y ^ (2 * (1 - αs)))⁻¹ * exp ((at' - as) * obsBase X₀ n ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
  have hLinf : Tendsto L atTop atTop :=
    tendsto_atTop_mono hLlow (((hT.comp hy).const_mul_atTop (by positivity)))
  refine ⟨v, fun n k => ?_, fun n x => ?_, fun n x hx => ?_, hnorm,
    tendsto_atTop_mono hgrowth hLinf⟩
  · simp only [hv]; exact (obsBump X₀ n).contDiff.div_const _
  · simp only [hv]; exact div_nonneg (obsBump X₀ n).nonneg (sqrt_nonneg _)
  · apply hv0
    intro hm
    have := hm.1
    unfold obsBase at this
    linarith

end ThermoBlowup
