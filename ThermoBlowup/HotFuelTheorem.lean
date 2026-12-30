/-
Copyright (c) 2026. All rights reserved.

# Hot fuel and compensated fuel gradients (`hotfuelgradv5:theorem`)

On the backward cylinders of `hotfuelgradv5:cylinders`, the local gradient estimate with
diffusion `ν` (`region_local_gradient_nu`) bounds `D𝓕 = -x∂_x𝓕` by the value barrier; the
reference subtraction `f ≤ F̄` and the hot Riccati bound `|Df| ≤ CPf` give `Du = D𝓕 - Df`; the
polynomial bound uses `E₀ ≥ E ≥ c_EP²/x²` and the compensated bound the exact identity
`√E e^{Q_B(y_h)}/E₀ = 1/√E`.
-/
import ThermoBlowup.HotFuelCylinders
import ThermoBlowup.HotGaussianNorms

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

section HotFuelTheorem

/-- `x^{n + 1/2} = xⁿ√x`. -/
lemma rpow_nat_add_half {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ ((n : ℝ) + 1 / 2) = x ^ n * √x := by
  rw [Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- `exp(½(log b - log x)) = √b/√x`. -/
lemma exp_half_log_sub {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    exp (1 / 2 * (log b - log x)) = √b / √x := by
  rw [show 1 / 2 * (log b - log x) = log b * (1 / 2) - log x * (1 / 2) by ring, exp_sub,
    ← Real.rpow_def_of_pos hb, ← Real.rpow_def_of_pos hx, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]

/-- The barrier in closed form: `F̄ = C_*aδ²P^{-J}e^{-(w₀ + Q_B(y_h))}√b₀/√x`, i.e.
`E₀ = e^{w₀}e^{Q_B(y_h)}`. -/
lemma fuelBar_eq {ρ J Cst K₀ c₀ : ℝ} {a P δ W B : ℝ → ℝ} {w₀ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hb : 0 < stripCut K₀ c₀ (P t)) (hx : 0 < x) :
    fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t x = Cst * a t * δ t ^ 2 * P t ^ (-J) *
      exp (-(w₀ t x + QBf ρ (B t) (w₀ t x - W t))) * (√(stripCut K₀ c₀ (P t)) / √x) := by
  show Cst * a t * δ t ^ 2 * P t ^ (-J) *
    exp (-(hbL ρ W B w₀ t x) + 1 / 2 * (log (stripCut K₀ c₀ (P t)) - log x)) = _
  rw [exp_add, hbL_eq_QBf, exp_half_log_sub hb hx]
  ring

set_option maxHeartbeats 4000000 in
/-- **Theorem `hotfuelgradv5:theorem`, as stated** (hot fuel and compensated fuel gradients).
Let `𝓕` be a nonnegative classical solution of the raw fuel equation
`𝓕_s = ν𝓕_xx - a_effx𝓕_x + (ε - 𝒜)𝓕` (`ν ∈ [ν₀, 1]`, `|ε| ≤ 1`) on the value domain
`b₀(s) ≤ x ≤ X_e(s) = R_eΞ(s)` with the chart and profile facts `HotFuelChart`, for large
parameters (`P ≥ P₀a²`). Assume the value barrier `0 ≤ 𝓕 ≤ F̄ = C_*aδ²P^{-J}E₀^{-1}(b₀/x)^{1/2}`
(`hotfuelgradv5:value`), the potential bound `0 ≤ 𝒜 ≤ C_pP²` (`hotfuelgradv5:potential`) and the
initial gradient bound `|∂_x𝓕(s₀, y)| ≤ N_in a₀^k(P₀ + a₀y)F̄(s₀, y)`
(`hotfuelgradv5:initialgradient`), and the reference facts used in the proof: `0 ≤ f ≤ F̄`
(`hotfuelgradv5:referencesubtraction`), the hot Riccati bound `|xf'| ≤ C_RPf` and
`E = e^{w₀} ≥ c_EP²/x²`. Then on `b₁(s) ≤ x ≤ R_gΞ(s)`, for all `s ∈ [s₀, s₁]`, with
`u = 𝓕 - f` and `N(a) = Na^k` (`N` independent of the time-interval length):
* `(hotfuelgradv5:barriergradient)`: `|D𝓕| + |Du| ≤ N(a)x(P + ax)F̄`;
* `(hotfuelgradv5:polynomial)`: `|Du| ≤ N(a)aδ²P^{-J-1}{x^{5/2} + (a/P)x^{7/2}}`;
* `(hotfuelgradv5:compensated)`: `√Ee^{Q_B(y_h)}|Du| ≤ N(a)aδ²P^{-J}{x^{3/2} + (a/P)x^{5/2}}`. -/
theorem hot_fuel_gradient {ρ ν₀ J Cst K₀ K₁ c₀ Cl C₁ Rg Re Cp Nin CR cE : ℝ} {kin : ℕ}
    (hρ : 2 ≤ ρ) (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 1) (hJ : 0 ≤ J) (hCst : 0 < Cst) (hK₀ : 0 < K₀)
    (hK : K₀ < K₁) (hCl : 0 ≤ Cl) (hC₁ : 0 ≤ C₁) (hRg : 0 < Rg) (hRe : Rg < Re) (hCp : 0 ≤ Cp)
    (hNin : 0 ≤ Nin) (hCR : 0 ≤ CR) (hcE : 0 < cE) :
    ∃ P₀ N : ℝ, 0 ≤ N ∧
      ∀ {ν s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd ε : ℝ → ℝ}
        {w₀ wt w1 F Ab f f1 : ℝ → ℝ → ℝ},
      ν₀ ≤ ν → ν ≤ 1 →
      HotFuelChart s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (F t) (Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t))) →
      ContinuousOn (Function.uncurry (dSpace F))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        HasDerivAt (fun t' => F t' y) (dTime F t y) t) →
      ContinuousOn (Function.uncurry (dTime F))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} →
      ContinuousOn (Function.uncurry fun t y => ε t - Ab t y)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        dTime F t y = ν * dSpace2 F t y - aeff t * y * dSpace F t y + (ε t - Ab t y) * F t y) →
      (∀ t ∈ Icc s₀ s₁, |ε t| ≤ 1) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) ≤ y → y ≤ Re * Ξ t →
        0 ≤ F t y ∧ F t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        0 ≤ Ab t y ∧ Ab t y ≤ Cp * P t ^ 2) →
      (∀ y ∈ Ioo (stripCut K₀ c₀ (P s₀)) (Re * Ξ s₀),
        HasDerivAt (F s₀) (deriv (F s₀) y) y ∧
          |deriv (F s₀) y| ≤
            Nin * a s₀ ^ kin * (P s₀ + a s₀ * y) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₁ c₀ (P t) ≤ y → y ≤ Rg * Ξ t →
        HasDerivAt (f t) (f1 t y) y ∧ 0 ≤ f t y ∧ f t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y ∧
          |y * f1 t y| ≤ CR * P t * f t y ∧ cE * P t ^ 2 / y ^ 2 ≤ exp (w₀ t y)) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, stripCut K₁ c₀ (P s) ≤ x → x ≤ Rg * Ξ s →
        |x * deriv (F s) x| + |x * deriv (fun y => F s y - f s y) x| ≤
            N * a s ^ kin * x * (P s + a s * x) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x ∧
          |x * deriv (fun y => F s y - f s y) x| ≤
            N * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
              (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) ∧
          √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
              |x * deriv (fun y => F s y - f s y) x| ≤
            N * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
              (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
  obtain ⟨Cloc, hCloc1, hloc⟩ := region_local_gradient_nu
  obtain ⟨P₀, c, Cx, Ct, Λ, hc0, hc1, hΛ, hcyl⟩ :=
    hot_fuel_cylinders (Cst := Cst) (c₀ := c₀) hρ hν₀ hν₀1 hJ hCst hK₀ hK hCl hC₁ hRg hRe
  have hsν₀ : 0 < √ν₀ := Real.sqrt_pos.mpr hν₀
  have hCloc0 : 0 ≤ Cloc := by linarith
  obtain ⟨N₀, hN₀def⟩ : ∃ N₀ : ℝ,
      N₀ = Cloc / √ν₀ * exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) := ⟨_, rfl⟩
  have hN₀ : 0 ≤ N₀ := by rw [hN₀def]; positivity
  obtain ⟨N₁, hN₁def⟩ : ∃ N₁ : ℝ, N₁ = 2 * N₀ + CR := ⟨_, rfl⟩
  have hN₁ : 0 ≤ N₁ := by rw [hN₁def]; positivity
  obtain ⟨K₂, hK₂def⟩ : ∃ K₂ : ℝ, K₂ = 1 + Cst * √2 / cE + Cst * √2 / √cE := ⟨_, rfl⟩
  have hK₂a : 0 ≤ Cst * √2 / cE := by positivity
  have hK₂b : 0 ≤ Cst * √2 / √cE := by positivity
  have hK₂1 : 1 ≤ K₂ := by rw [hK₂def]; linarith
  refine ⟨P₀, N₁ * K₂, by positivity, ?_⟩
  intro ν s₀ s₁ a P δ Ξ aeff e W B Wd Bd ε w₀ wt w1 F Ab f f1 hνν hν1 hH hbig hFc hC2 hdxc
    htd hdtc hεAc hpde hε hval hpot hinit href s hs x hx1 hx2
  have hS := hH.slow
  obtain ⟨-, -, hcylpt, hcut⟩ := hcyl hH hbig
  obtain ⟨hr0, h8r, hx1', hcylS⟩ := hcylpt s hs x hx1 hx2 _ rfl
  set r := c / (P s + a s * x) with hr
  obtain ⟨has, hPs, hδs, hΞs, -, -, -⟩ := hS.pos s hs
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  have hPs0 : 0 < P s := by linarith
  have has0 : 0 < a s := by linarith
  have hD : 0 < P s + a s * x := by positivity
  -- the barrier at the point
  set Fb := fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s x with hFb
  have hPi : 0 < Cst * a s * δ s ^ 2 * P s ^ (-J) := by
    have : 0 < P s ^ (-J) := Real.rpow_pos_of_pos hPs0 _
    positivity
  have hFb0 : 0 < Fb := by
    show 0 < Cst * a s * δ s ^ 2 * P s ^ (-J) *
      exp (-(hbL ρ W B w₀ s x) + 1 / 2 * (log (stripCut K₀ c₀ (P s)) - log x))
    exact mul_pos hPi (exp_pos _)
  -- the data of the local estimate
  set M := exp Λ * Fb with hM
  set Hm := (1 + 4 * Cp * P s ^ 2) * M with hHm
  set L₀ := Nin * 2 ^ kin * a s ^ kin * (4 * (P s + a s * x)) * M with hL₀
  have hM0 : 0 < M := by positivity
  -- containment in the open value domain at time `s`
  obtain ⟨hcuts, houts, -, -, -, -, -⟩ := hcylS s ⟨hs.1, le_rfl⟩ (by
    have := sq_nonneg r; linarith)
  have hxin1 : stripCut K₀ c₀ (P s) < x := by linarith
  have hxin2 : x < Re * Ξ s := by linarith
  -- the derivative of `𝓕(s, ·)` at `x`
  have hFd : HasDerivAt (F s) (deriv (F s) x) x := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      exact (hinit x ⟨hxin1, hxin2⟩).1
    · have hd := (hC2 s ⟨h, hs.2⟩).differentiableOn (by norm_num)
      exact ((hd x ⟨hxin1, hxin2⟩).differentiableAt (Ioo_mem_nhds hxin1 hxin2)).hasDerivAt
  -- the local gradient estimate
  have hreg : {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} ⊆
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} :=
    fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩
  have hHc : ContinuousOn (Function.uncurry fun t y => (ε t - Ab t y) * F t y)
      {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} :=
    hεAc.mul (hFc.mono hreg)
  have hsqν : √ν₀ ≤ √ν := Real.sqrt_le_sqrt hνν
  have hloc' := hloc (lo := fun t => stripCut K₀ c₀ (P t)) (hi := fun t => Re * Ξ t) (A := aeff)
    (v := F) (H := fun t y => (ε t - Ab t y) * F t y) (M := M) (Hm := Hm) (L₀ := L₀)
    hν0 hν1 hFc hC2 hdxc htd hdtc hHc hpde hH.aeffc hs hr0
    (fun t ht htr => ⟨(hcylS t ht htr).1, (hcylS t ht htr).2.1⟩)
    (fun t ht htr => ⟨(hcylS t ht htr).2.2.1.trans (by linarith),
      (hcylS t ht htr).2.2.2.1⟩)
    (fun t ht htr y hy => by
      obtain ⟨h1, h2, -, -, -, -, h7⟩ := hcylS t ht htr
      have htI : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs.2⟩
      obtain ⟨hF0, hF1⟩ := hval t htI y (by linarith [hy.1]) (by linarith [hy.2])
      rw [abs_of_nonneg hF0]
      exact hF1.trans (h7 y hy).1)
    (by positivity)
    (fun t ht0 htr hts y hy => by
      have hts' : t ∈ Icc s₀ s := ⟨ht0.le, hts.le⟩
      obtain ⟨h1, h2, -, -, h5, -, h7⟩ := hcylS t hts' htr.le
      have htI : t ∈ Icc s₀ s₁ := ⟨ht0.le, hts.le.trans hs.2⟩
      have hyin1 : stripCut K₀ c₀ (P t) < y := by linarith [hy.1]
      have hyin2 : y < Re * Ξ t := by linarith [hy.2]
      obtain ⟨hF0, hF1⟩ := hval t htI y hyin1.le hyin2.le
      obtain ⟨hA0, hA1⟩ := hpot t ⟨ht0, lt_of_lt_of_le hts hs.2⟩ y ⟨hyin1, hyin2⟩
      have hPt0 : 0 ≤ P t := by linarith [(hS.pos t htI).2.1]
      have hP2 : P t ^ 2 ≤ 4 * P s ^ 2 := by nlinarith
      have hco : |ε t - Ab t y| ≤ 1 + 4 * Cp * P s ^ 2 := by
        have h8 := hε t htI
        have h9 : Cp * P t ^ 2 ≤ Cp * (4 * P s ^ 2) := mul_le_mul_of_nonneg_left hP2 hCp
        rw [abs_le] at h8 ⊢; constructor <;> nlinarith
      have hFM : |F t y| ≤ M := by
        rw [abs_of_nonneg hF0]; exact hF1.trans (h7 y (Ioo_subset_Icc_self hy)).1
      show |(ε t - Ab t y) * F t y| ≤ Hm
      rw [abs_mul]
      exact mul_le_mul hco hFM (abs_nonneg _) (by positivity))
    (by positivity)
    (fun hs0 y hy => by
      have hts : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1⟩
      obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := hcylS s₀ hts (by linarith)
      obtain ⟨hd, hb⟩ := hinit y ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨hd, hb.trans ?_⟩
      have hy0 : 0 < y := by linarith [hy.1]
      have ha0 : 0 ≤ a s₀ := by linarith [(hS.pos s₀ ⟨le_rfl, hs.1.trans hs.2⟩).1]
      have hP00 : 0 ≤ P s₀ := by linarith [(hS.pos s₀ ⟨le_rfl, hs.1.trans hs.2⟩).2.1]
      have hak : a s₀ ^ kin ≤ 2 ^ kin * a s ^ kin := by
        rw [← mul_pow]; exact pow_le_pow_left₀ ha0 h6 kin
      have hPy : P s₀ + a s₀ * y ≤ 4 * (P s + a s * x) := by
        have : a s₀ * y ≤ (2 * a s) * (2 * x) :=
          mul_le_mul h6 (by linarith [hy.2]) hy0.le (by linarith)
        nlinarith
      have hFb' := (h7 y (Ioo_subset_Icc_self hy)).1
      have hF0 : 0 ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y := by
        show 0 ≤ Cst * a s₀ * δ s₀ ^ 2 * P s₀ ^ (-J) *
          exp (-(hbL ρ W B w₀ s₀ y) + 1 / 2 * (log (stripCut K₀ c₀ (P s₀)) - log y))
        have : 0 ≤ P s₀ ^ (-J) := Real.rpow_nonneg hP00 _
        have : 0 ≤ δ s₀ ^ 2 := sq_nonneg _
        positivity
      calc Nin * a s₀ ^ kin * (P s₀ + a s₀ * y) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y
          ≤ Nin * (2 ^ kin * a s ^ kin) * (4 * (P s + a s * x)) * M := by
            apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hak hNin) hPy
              (by positivity) (by positivity)) hFb' hF0 (by positivity)
        _ = L₀ := by rw [hL₀]; ring)
    hFd
  -- the arithmetic of the local bound
  have hak1 : 1 ≤ a s ^ kin := one_le_pow₀ has
  have hdF : |deriv (F s) x| ≤ N₀ * a s ^ kin * (P s + a s * x) * Fb := by
    have hMr : M / r = M * (P s + a s * x) / c := by rw [hr]; field_simp
    have hrHm : r * Hm ≤ (1 + 4 * Cp) * (P s + a s * x) * M := by
      have h1 : c * (1 + 4 * Cp * P s ^ 2) ≤ (1 + 4 * Cp) * (P s + a s * x) ^ 2 := by
        have h2 : P s ^ 2 ≤ (P s + a s * x) ^ 2 :=
          pow_le_pow_left₀ hPs0.le (by linarith [mul_pos has0 hx0]) 2
        have h3 : 1 ≤ P s ^ 2 := by nlinarith
        have h4 : c * (1 + 4 * Cp * P s ^ 2) ≤ 1 + 4 * Cp * P s ^ 2 := by
          have : 0 ≤ 1 + 4 * Cp * P s ^ 2 := by positivity
          nlinarith
        nlinarith
      rw [hr, hHm, div_mul_eq_mul_div, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_right h1 hM0.le
      nlinarith
    have hS1 : M / r + r * Hm + L₀ ≤
        exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) * a s ^ kin * (P s + a s * x) * Fb := by
      rw [hMr]
      have e1 : M * (P s + a s * x) / c = 1 / c * (P s + a s * x) * M := by ring
      rw [e1, hL₀]
      have hX : 0 ≤ (P s + a s * x) * M := by positivity
      have h5 : (1 / c + (1 + 4 * Cp)) * ((P s + a s * x) * M) ≤
          (1 / c + (1 + 4 * Cp)) * ((P s + a s * x) * M) * a s ^ kin :=
        le_mul_of_one_le_right (by positivity) hak1
      have e2 : exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) * a s ^ kin *
          (P s + a s * x) * Fb = (1 / c + (1 + 4 * Cp)) * ((P s + a s * x) * M) * a s ^ kin +
            Nin * 2 ^ kin * a s ^ kin * (4 * (P s + a s * x)) * M := by rw [hM]; ring
      rw [e2]
      nlinarith
    have hS0 : 0 ≤ M / r + r * Hm + L₀ := by positivity
    calc |deriv (F s) x| ≤ Cloc * (M / r + r * Hm + L₀) / √ν := hloc'
      _ ≤ Cloc * (M / r + r * Hm + L₀) / √ν₀ :=
          div_le_div_of_nonneg_left (by positivity) hsν₀ hsqν
      _ ≤ Cloc * (exp Λ * (1 / c + 1 + 4 * Cp + 4 * Nin * 2 ^ kin) * a s ^ kin *
            (P s + a s * x) * Fb) / √ν₀ := by
          apply div_le_div_of_nonneg_right _ hsν₀.le
          exact mul_le_mul_of_nonneg_left hS1 hCloc0
      _ = N₀ * a s ^ kin * (P s + a s * x) * Fb := by rw [hN₀def]; ring
  -- the reference profile at the point
  obtain ⟨hfd, hf0, hfF, hRic, hE⟩ := href s hs x hx1 hx2
  have hud : HasDerivAt (fun y => F s y - f s y) (deriv (F s) x - f1 s x) x := hFd.sub hfd
  rw [hud.deriv]
  have hDF : |x * deriv (F s) x| ≤ N₀ * a s ^ kin * x * (P s + a s * x) * Fb := by
    rw [abs_mul, abs_of_pos hx0]
    calc x * |deriv (F s) x| ≤ x * (N₀ * a s ^ kin * (P s + a s * x) * Fb) :=
          mul_le_mul_of_nonneg_left hdF hx0.le
      _ = N₀ * a s ^ kin * x * (P s + a s * x) * Fb := by ring
  have hPx : P s ≤ a s ^ kin * x * (P s + a s * x) := by
    have h1 : P s ≤ x * (P s + a s * x) := by nlinarith
    calc P s ≤ x * (P s + a s * x) := h1
      _ ≤ a s ^ kin * (x * (P s + a s * x)) := le_mul_of_one_le_left (by positivity) hak1
      _ = a s ^ kin * x * (P s + a s * x) := by ring
  have hDu : |x * (deriv (F s) x - f1 s x)| ≤ (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := by
    have h1 : |x * (deriv (F s) x - f1 s x)| ≤ |x * deriv (F s) x| + |x * f1 s x| := by
      rw [show x * (deriv (F s) x - f1 s x) = x * deriv (F s) x - x * f1 s x by ring]
      exact abs_sub _ _
    have h2 : |x * f1 s x| ≤ CR * P s * Fb := hRic.trans
      (mul_le_mul_of_nonneg_left hfF (by positivity))
    have h3 : CR * P s * Fb ≤ CR * (a s ^ kin * x * (P s + a s * x)) * Fb :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPx hCR) hFb0.le
    calc |x * (deriv (F s) x - f1 s x)| ≤ N₀ * a s ^ kin * x * (P s + a s * x) * Fb +
          CR * (a s ^ kin * x * (P s + a s * x)) * Fb := by linarith
      _ = (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := by ring
  have hG0 : 0 ≤ a s ^ kin * x * (P s + a s * x) * Fb := by positivity
  -- the closed form of the barrier
  have hb0 : 0 < stripCut K₀ c₀ (P s) := by linarith [(hcut s hs).1]
  have hFbeq := fuelBar_eq (ρ := ρ) (J := J) (Cst := Cst) (a := a) (δ := δ) (W := W) (B := B)
    (w₀ := w₀) hb0 hx0
  rw [← hFb] at hFbeq
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsb : √(stripCut K₀ c₀ (P s)) ≤ √2 := Real.sqrt_le_sqrt (hcut s hs).2
  have hQ : 0 ≤ QBf ρ (B s) (w₀ s x - W s) := by
    obtain ⟨-, hr1, -, -⟩ := hH.px s hs x hxin1 hxin2
    have hB1 := hH.B1 s hs
    exact QBf_nonneg (by linarith) (by linarith) (by nlinarith)
  have hcEP : 0 < cE * P s ^ 2 / x ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- `(hotfuelgradv5:barriergradient)`
    have h := add_le_add hDF hDu
    calc |x * deriv (F s) x| + |x * (deriv (F s) x - f1 s x)|
        ≤ N₀ * a s ^ kin * x * (P s + a s * x) * Fb +
          (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := h
      _ = N₁ * (a s ^ kin * x * (P s + a s * x) * Fb) := by rw [hN₁def]; ring
      _ ≤ N₁ * K₂ * (a s ^ kin * x * (P s + a s * x) * Fb) := by
          rw [mul_assoc N₁ K₂]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG0 hK₂1) hN₁
      _ = N₁ * K₂ * a s ^ kin * x * (P s + a s * x) * Fb := by ring
  · -- `(hotfuelgradv5:polynomial)`, from `E₀ ≥ E ≥ c_EP²/x²`
    have hexp : exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) ≤ x ^ 2 / (cE * P s ^ 2) := by
      have h1 : exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) ≤ exp (-(w₀ s x)) :=
        exp_le_exp.mpr (by linarith)
      have h2 : exp (-(w₀ s x)) = 1 / exp (w₀ s x) := by rw [exp_neg, one_div]
      have h3 : 1 / exp (w₀ s x) ≤ 1 / (cE * P s ^ 2 / x ^ 2) := one_div_le_one_div_of_le hcEP hE
      have h4 : 1 / (cE * P s ^ 2 / x ^ 2) = x ^ 2 / (cE * P s ^ 2) := by field_simp
      linarith
    have hFbp : Fb ≤ Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x * √x) := by
      rw [hFbeq]
      have hxs : x ^ 2 / √x = x * √x := by
        rw [div_eq_iff hsx.ne']
        have := Real.mul_self_sqrt hx0.le
        linear_combination (-x) * this
      calc Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) *
            (√(stripCut K₀ c₀ (P s)) / √x)
          ≤ Cst * a s * δ s ^ 2 * P s ^ (-J) * (x ^ 2 / (cE * P s ^ 2)) * (√2 / √x) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp hPi.le)
              (div_le_div_of_nonneg_right hsb hsx.le) (by positivity) (by positivity)
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x ^ 2 / √x) := by
            field_simp
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x * √x) := by rw [hxs]
    have h5 : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
      rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 2
    have h7 : x ^ (7 / 2 : ℝ) = x ^ 3 * √x := by
      rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 3
    have hPJ : P s ^ (-J - 1) = P s ^ (-J) / P s := by
      rw [Real.rpow_sub_one hPs0.ne']
    calc |x * (deriv (F s) x - f1 s x)| ≤ (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb := hDu
      _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x) * Fb) := by
          rw [hN₁def]
          have : (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb =
              (N₀ + CR) * (a s ^ kin * x * (P s + a s * x) * Fb) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) hG0
      _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x) *
            (Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (cE * P s ^ 2)) * (x * √x))) := by
          apply mul_le_mul_of_nonneg_left _ hN₁
          exact mul_le_mul_of_nonneg_left hFbp (by positivity)
      _ = N₁ * (Cst * √2 / cE) * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
            (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := by
          rw [h5, h7, hPJ, pow_succ]
          field_simp
          ring
      _ ≤ N₁ * K₂ * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
            (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := by
          have hK : N₁ * (Cst * √2 / cE) ≤ N₁ * K₂ :=
            mul_le_mul_of_nonneg_left (by rw [hK₂def]; linarith) hN₁
          have hT : 0 ≤ a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
              (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := by
            have : 0 ≤ P s ^ (-J - 1) := Real.rpow_nonneg hPs0.le _
            have : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            have : 0 ≤ x ^ (7 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            positivity
          have := mul_le_mul_of_nonneg_right hK hT
          linarith
  · -- `(hotfuelgradv5:compensated)`, from `√Ee^{Q_B(y_h)}/E₀ = 1/√E`
    have hw : √(exp (w₀ s x)) = exp (w₀ s x / 2) := (exp_half _).symm
    have hcomp : √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * Fb =
        Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x / 2)) *
          (√(stripCut K₀ c₀ (P s)) / √x) := by
      rw [hFbeq, hw]
      have e : exp (w₀ s x / 2) * exp (QBf ρ (B s) (w₀ s x - W s)) *
          exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) = exp (-(w₀ s x / 2)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      calc exp (w₀ s x / 2) * exp (QBf ρ (B s) (w₀ s x - W s)) *
            (Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s))) *
              (√(stripCut K₀ c₀ (P s)) / √x))
          = Cst * a s * δ s ^ 2 * P s ^ (-J) * (exp (w₀ s x / 2) *
              exp (QBf ρ (B s) (w₀ s x - W s)) *
                exp (-(w₀ s x + QBf ρ (B s) (w₀ s x - W s)))) *
              (√(stripCut K₀ c₀ (P s)) / √x) := by ring
        _ = _ := by rw [e]
    have hexp2 : exp (-(w₀ s x / 2)) ≤ x / (√cE * P s) := by
      have h1 : √(cE * P s ^ 2 / x ^ 2) ≤ exp (w₀ s x / 2) := by
        rw [exp_half]; exact Real.sqrt_le_sqrt hE
      have h2 : √(cE * P s ^ 2 / x ^ 2) = √cE * P s / x := by
        rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ x ^ 2), Real.sqrt_sq hx0.le,
          Real.sqrt_mul hcE.le, Real.sqrt_sq hPs0.le]
      rw [h2] at h1
      have h3 : 0 < √cE * P s / x := by positivity
      rw [exp_neg]
      calc (exp (w₀ s x / 2))⁻¹ ≤ (√cE * P s / x)⁻¹ := inv_anti₀ h3 h1
        _ = x / (√cE * P s) := by rw [inv_div]
    have hcompb : √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * Fb ≤
        Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * √x := by
      rw [hcomp]
      have hxs : x / √x = √x := by
        rw [div_eq_iff hsx.ne']; exact (Real.mul_self_sqrt hx0.le).symm
      calc Cst * a s * δ s ^ 2 * P s ^ (-J) * exp (-(w₀ s x / 2)) *
            (√(stripCut K₀ c₀ (P s)) / √x)
          ≤ Cst * a s * δ s ^ 2 * P s ^ (-J) * (x / (√cE * P s)) * (√2 / √x) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hexp2 hPi.le)
              (div_le_div_of_nonneg_right hsb hsx.le) (by positivity) (by positivity)
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * (x / √x) := by
            field_simp
        _ = Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * √x := by rw [hxs]
    have h3 : x ^ (3 / 2 : ℝ) = x ^ 1 * √x := by
      rw [show (3 / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 1
    have h5 : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
      rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num]; exact rpow_nat_add_half hx0 2
    have hwgt : 0 ≤ √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) := by positivity
    calc √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * |x * (deriv (F s) x - f1 s x)|
        ≤ √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
            (N₁ * (a s ^ kin * x * (P s + a s * x) * Fb)) := by
          apply mul_le_mul_of_nonneg_left _ hwgt
          calc |x * (deriv (F s) x - f1 s x)| ≤ (N₀ + CR) * a s ^ kin * x * (P s + a s * x) * Fb :=
                hDu
            _ = (N₀ + CR) * (a s ^ kin * x * (P s + a s * x) * Fb) := by ring
            _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x) * Fb) :=
                mul_le_mul_of_nonneg_right (by rw [hN₁def]; linarith) hG0
      _ = N₁ * (a s ^ kin * x * (P s + a s * x)) *
            (√(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) * Fb) := by ring
      _ ≤ N₁ * (a s ^ kin * x * (P s + a s * x)) *
            (Cst * a s * δ s ^ 2 * P s ^ (-J) * (√2 / (√cE * P s)) * √x) :=
          mul_le_mul_of_nonneg_left hcompb (by positivity)
      _ = N₁ * (Cst * √2 / √cE) * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
            (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
          rw [h3, h5, pow_succ]
          field_simp
          ring
      _ ≤ N₁ * K₂ * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
            (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
          have hK : N₁ * (Cst * √2 / √cE) ≤ N₁ * K₂ :=
            mul_le_mul_of_nonneg_left (by rw [hK₂def]; linarith) hN₁
          have hT : 0 ≤ a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
              (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
            have : 0 ≤ P s ^ (-J) := Real.rpow_nonneg hPs0.le _
            have : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            have : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
            positivity
          have := mul_le_mul_of_nonneg_right hK hT
          linarith

set_option maxHeartbeats 4000000 in
/-- **Corollary `hotfuelgradv5:gaussian`, as stated** (hot common and natural Gaussian norms).
Under the hypotheses of `hot_fuel_gradient`, with the proved scale `P ≤ c_P√a e^{a/2}` and the
two-sided comparison `P^{-L} ≤ N'μ` (the facts the corollary's proof quotes), on
`ℋ(s) = [b₁(s), R_g/λ(s)]`, `m₁ = e^{-ax²/2}`, `m_ν = e^{-aLx²/2}` and with `N(a) = Na^{k+1}` times
a fixed power of `1 + a`:
`‖Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P^{-J-3/2}` (`hotfuelgradv5:common`),
`∫_ℋ m_ν|Du| ≤ N(a)δ²P^{-J-1-L} ≤ N(a)δ²P^{-J-1}μ` (`hotfuelgradv5:naturalmass`),
`‖Du‖_{L²(m_ν;ℋ)} ≤ N(a)δ²P^{-J-1-L/2} ≤ N(a)δ²P^{-J-1}√μ` (`hotfuelgradv5:naturalnorm`),
`‖√Ee^{Q_B(y_h)}Du‖_{L²(m₁;ℋ)} ≤ N(a)δ²P^{-J-1/2}` (`hotfuelgradv5:boostnorm`). -/
theorem hot_fuel_gaussian {ρ ν₀ J Cst K₀ K₁ c₀ Cl C₁ Rg Re Cp Nin CR cE L cP : ℝ} {kin : ℕ}
    (hρ : 2 ≤ ρ) (hν₀ : 0 < ν₀) (hν₀1 : ν₀ ≤ 1) (hJ : 0 ≤ J) (hCst : 0 < Cst) (hK₀ : 0 < K₀)
    (hK : K₀ < K₁) (hCl : 0 ≤ Cl) (hC₁ : 0 ≤ C₁) (hRg : 0 < Rg) (hRe : Rg < Re) (hCp : 0 ≤ Cp)
    (hNin : 0 ≤ Nin) (hCR : 0 ≤ CR) (hcE : 0 < cE) (hL : 0 < L) (hcP : 0 < cP) :
    ∃ P₀ N : ℝ, 0 ≤ N ∧
      ∀ {ν s₀ s₁ : ℝ} {a P δ Ξ aeff e W B Wd Bd ε N' μ : ℝ → ℝ}
        {w₀ wt w1 F Ab f f1 : ℝ → ℝ → ℝ},
      ν₀ ≤ ν → ν ≤ 1 →
      HotFuelChart s₀ s₁ Cl K₀ c₀ C₁ Re a P δ Ξ aeff e W B Wd Bd w₀ wt w1 →
      (∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t) →
      ContinuousOn (Function.uncurry F)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} →
      (∀ t ∈ Ioc s₀ s₁, ContDiffOn ℝ 2 (F t) (Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t))) →
      ContinuousOn (Function.uncurry (dSpace F))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        HasDerivAt (fun t' => F t' y) (dTime F t y) t) →
      ContinuousOn (Function.uncurry (dTime F))
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} →
      ContinuousOn (Function.uncurry fun t y => ε t - Ab t y)
        {p : ℝ × ℝ | p.1 ∈ Ioo s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) < p.2 ∧ p.2 < Re * Ξ p.1} →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        dTime F t y = ν * dSpace2 F t y - aeff t * y * dSpace F t y + (ε t - Ab t y) * F t y) →
      (∀ t ∈ Icc s₀ s₁, |ε t| ≤ 1) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₀ c₀ (P t) ≤ y → y ≤ Re * Ξ t →
        0 ≤ F t y ∧ F t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y) →
      (∀ t ∈ Ioo s₀ s₁, ∀ y ∈ Ioo (stripCut K₀ c₀ (P t)) (Re * Ξ t),
        0 ≤ Ab t y ∧ Ab t y ≤ Cp * P t ^ 2) →
      (∀ y ∈ Ioo (stripCut K₀ c₀ (P s₀)) (Re * Ξ s₀),
        HasDerivAt (F s₀) (deriv (F s₀) y) y ∧
          |deriv (F s₀) y| ≤
            Nin * a s₀ ^ kin * (P s₀ + a s₀ * y) * fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ s₀ y) →
      (∀ t ∈ Icc s₀ s₁, ∀ y, stripCut K₁ c₀ (P t) ≤ y → y ≤ Rg * Ξ t →
        HasDerivAt (f t) (f1 t y) y ∧ 0 ≤ f t y ∧ f t y ≤ fuelBar ρ J Cst K₀ c₀ a P δ W B w₀ t y ∧
          |y * f1 t y| ≤ CR * P t * f t y ∧ cE * P t ^ 2 / y ^ 2 ≤ exp (w₀ t y)) →
      (∀ t ∈ Icc s₀ s₁, P t ≤ cP * √(a t) * exp (a t / 2) ∧ 0 ≤ N' t ∧ 0 ≤ μ t ∧
        P t ^ (-L) ≤ N' t * μ t) →
      ∀ s ∈ Icc s₀ s₁,
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (x * deriv (fun y => F s y - f s y) x) ^ 2 * gw (a s) x) ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (1 / 4 : ℝ) * δ s ^ 2 * P s ^ (-J - 3 / 2) ∧
        ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            |x * deriv (fun y => F s y - f s y) x| * gw (L * a s) x ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (L / 2) * δ s ^ 2 * P s ^ (-J - 1 - L) ∧
        ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            |x * deriv (fun y => F s y - f s y) x| * gw (L * a s) x ≤
          N * N' s * a s ^ (kin + 1) * (1 + a s) ^ (L / 2) * δ s ^ 2 * P s ^ (-J - 1) * μ s ∧
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (x * deriv (fun y => F s y - f s y) x) ^ 2 * gw (L * a s) x) ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (L / 4) * δ s ^ 2 * P s ^ (-J - 1 - L / 2) ∧
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (x * deriv (fun y => F s y - f s y) x) ^ 2 * gw (L * a s) x) ≤
          N * √(N' s) * a s ^ (kin + 1) * (1 + a s) ^ (L / 4) * δ s ^ 2 * P s ^ (-J - 1) *
            √(μ s) ∧
        √(∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
            (√(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
              (x * deriv (fun y => F s y - f s y) x)) ^ 2 * gw (a s) x) ≤
          N * a s ^ (kin + 1) * (1 + a s) ^ (1 / 4 : ℝ) * δ s ^ 2 * P s ^ (-J - 1 / 2) := by
  classical
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨P₀, Nt, hNt, hgrad⟩ := hot_fuel_gradient (kin := kin) (Cl := Cl) (C₁ := C₁)
    hρ hν₀ hν₀1 hJ hCst hK₀ hK hCl hC₁ hRg hRe hCp hNin hCR hcE
  obtain ⟨P₁, c, Cx, Ct, Λ, -, -, -, hcylT⟩ := hot_fuel_cylinders (Cst := Cst) (c₀ := c₀) (J := J)
    hρ hν₀ hν₀1 hJ hCst hK₀ hK hCl hC₁ hRg hRe
  obtain ⟨C, hC, hgn⟩ := hot_gaussian_norms hL hcP
  refine ⟨max (max P₀ P₁) 1, C * Nt, by positivity, ?_⟩
  intro ν s₀ s₁ a P δ Ξ aeff e W B Wd Bd ε N' μ w₀ wt w1 F Ab f f1 hνν hν1 hH hbig hFc hC2
    hdxc htd hdtc hεAc hpde hε hval hpot hinit href hscale s hs
  have hS := hH.slow
  have hbig₀ : ∀ t ∈ Icc s₀ s₁, P₀ * a t ^ 2 ≤ P t := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (sq_nonneg _)) (hbig t ht)
  have hbig₁ : ∀ t ∈ Icc s₀ s₁, P₁ * a t ^ 2 ≤ P t := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (sq_nonneg _)) (hbig t ht)
  have hpt := hgrad hνν hν1 hH hbig₀ hFc hC2 hdxc htd hdtc hεAc hpde hε hval hpot hinit href
  obtain ⟨-, -, -, hcutR⟩ := hcylT hH hbig₁
  obtain ⟨has, hPs, hδs, hΞs, -, -, -⟩ := hS.pos s hs
  obtain ⟨hPsc, hN'0, hμ0, hPL⟩ := hscale s hs
  have haP : a s ≤ P s := by
    have h1 : a s ≤ a s ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) has
    have h2 : 1 * a s ^ 2 ≤ max (max P₀ P₁) 1 * a s ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith [hbig s hs]
  -- the cuts
  obtain ⟨hb01, hb02⟩ := hcutR s hs
  have hb₁ : stripCut K₀ c₀ (P s) ≤ stripCut K₁ c₀ (P s) := by
    unfold stripCut
    have hlog : 0 ≤ log (P s) := Real.log_nonneg hPs
    have hP0 : 0 < P s := by linarith
    have : (K₀ * log (P s) - c₀) / P s ≤ (K₁ * log (P s) - c₀) / P s :=
      div_le_div_of_nonneg_right (by nlinarith) hP0.le
    linarith
  have hb₁1 : 1 ≤ stripCut K₁ c₀ (P s) := le_trans hb01 hb₁
  -- the measurable data
  set Du : ℝ → ℝ := fun x => x * deriv (fun y => F s y - f s y) x with hDu
  have hDum : Measurable Du := measurable_id.mul (measurable_deriv _)
  set wf : ℝ → ℝ := fun x => √(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) with hwf
  have hwc : ContinuousOn wf (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)) := by
    have hmap : MapsTo (fun x : ℝ => (s, x)) (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s))
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ stripCut K₀ c₀ (P p.1) ≤ p.2 ∧ p.2 ≤ Re * Ξ p.1} :=
      fun x hx => ⟨hs, le_trans hb₁ hx.1, le_trans hx.2
        (mul_le_mul_of_nonneg_right hRe.le hΞs.le)⟩
    have hw0 : ContinuousOn (fun x => w₀ s x) (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)) :=
      hH.w₀c.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    have hB0 : 0 < B s := by linarith [hH.B1 s hs]
    have eQ : (fun x => QBf ρ (B s) (w₀ s x - W s)) = fun x =>
        B s * ((1 + (w₀ s x - W s) / (ρ * B s)) ^ ρ - 1) - (w₀ s x - W s) := by
      funext x; simp only [QBf]
    have hQ : ContinuousOn (fun x => QBf ρ (B s) (w₀ s x - W s))
        (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)) := by
      rw [eQ]
      exact (continuousOn_const.mul (((continuousOn_const.add ((hw0.sub continuousOn_const).div_const
        _)).rpow_const fun _ _ => Or.inr hρ0.le).sub continuousOn_const)).sub
          (hw0.sub continuousOn_const)
    exact (hw0.rexp.sqrt).mul hQ.rexp
  set w' : ℝ → ℝ := (Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s)).piecewise wf (fun _ => 0) with hw'
  have hwm : Measurable w' := hwc.measurable_piecewise continuousOn_const measurableSet_Icc
  have hw'eq : ∀ x ∈ Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), w' x = wf x := fun x hx => by
    rw [hw']; exact Set.piecewise_eq_of_mem _ _ _ hx
  -- the pointwise bounds of `hotfuelgradv5:theorem`
  have pt1 : ∀ x ∈ Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), |Du x| ≤
      Nt * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J - 1) *
        (x ^ (5 / 2 : ℝ) + a s / P s * x ^ (7 / 2 : ℝ)) := fun x hx =>
    (hpt s hs x hx.1 hx.2).2.1
  have pt2 : ∀ x ∈ Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), |w' x * Du x| ≤
      Nt * a s ^ (kin + 1) * δ s ^ 2 * P s ^ (-J) *
        (x ^ (3 / 2 : ℝ) + a s / P s * x ^ (5 / 2 : ℝ)) := by
    intro x hx
    rw [hw'eq x hx, abs_mul, abs_of_nonneg (by rw [hwf]; positivity)]
    exact (hpt s hs x hx.1 hx.2).2.2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgn (N := Nt * a s ^ (kin + 1)) (N' := N' s) (μ := μ s)
    has hPs haP hPsc hb₁1 (by positivity) hN'0 hμ0 hDum hwm pt1 pt2 hPL
  have e6 : ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s), (w' x * Du x) ^ 2 * gw (a s) x =
      ∫ x in Icc (stripCut K₁ c₀ (P s)) (Rg * Ξ s),
        (√(exp (w₀ s x)) * exp (QBf ρ (B s) (w₀ s x - W s)) *
          (x * deriv (fun y => F s y - f s y) x)) ^ 2 * gw (a s) x :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hw'eq x hx]
  rw [e6] at g6
  refine ⟨le_of_le_of_eq g1 (by ring), le_of_le_of_eq g2 (by ring), le_of_le_of_eq g3 (by ring),
    le_of_le_of_eq g4 (by ring), le_of_le_of_eq g5 (by ring), le_of_le_of_eq g6 (by ring)⟩

end HotFuelTheorem

end ThermoBlowup
