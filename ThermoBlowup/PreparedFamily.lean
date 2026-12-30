/-
# The prepared norms of the profile columns (Lemma `fimiv7:P32`, `(fimiv7:P32profiles)`)

The concrete prepared norm of a vector field `g = (g_u, g_v)` (Section `filteredkernelv4`):
`‖g‖_𝒢 = √P‖g‖_{X²} + sup_{[0,3]}|g| + P^H sup_{x ≥ x(K)}(1 + x)^{-J}|g_u(x)|`,
`x(K) = 1 + (K log P - c₀)/P` (here `|g| = |g_u| + |g_v|`). For the constructed family, with a
hot cut `K ≥ 20(H + 1) + 6` and `J ≥ 5/4`:
`‖F₀/P^{3/2}‖_𝒢 + ‖Ṡ/P^{3/2}‖_𝒢 ≤ N(a)` with `N(a) = C(1 + a)`, from
* `‖f‖_X + ‖ḟ‖_X ≤ C(1 + a)P` (`F0_family`), `‖ẇ‖_X ≤ CP` (`Wdot_family`);
* on `[0, 3]`: `f ≤ P`, `|ḟ| ≤ 2·10⁶aP` (`param_fuel_sharp`, `Ẑ₁ ≤ 6a + 1/4`), `|ẇ| ≤ 650P`;
* past `x(K) ≥ x_h = R + 20(H + 1)log P/P` (`η(R) = Z ≤ 6 log P`): `f ≤ P^{-H-1}(1 + x)^{μ/a}`
  and `|ḟ| ≤ 10⁵P^{-H}(1 + x)^{1+μ/a}` (`hot_profile_family`, `hot_fdot_family`).
-/
import ThermoBlowup.HotProfileFamily
import ThermoBlowup.SdotFamily
import ThermoBlowup.F0Family

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The concrete prepared norm `‖(g_u, g_v)‖_{𝒢^{H,J,K}}`. -/
noncomputable def prepNorm (a P H J Kc : ℝ) (gu gv : ℝ → ℝ) : ℝ :=
  √P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) +
    sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) +
    P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (Kc * log P - innerC0) / P))

/-- Bounding the prepared norm by its three pieces. -/
lemma prepNorm_le {a P H J Kc A S T : ℝ} {gu gv : ℝ → ℝ} (hP : 0 ≤ P)
    (hX : √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ A)
    (hS : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ S)
    (hT : ∀ x ≥ 1 + (Kc * log P - innerC0) / P, (1 + x) ^ (-J) * |gu x| ≤ T) :
    prepNorm a P H J Kc gu gv ≤ √P * A + S + P ^ H * T := by
  unfold prepNorm
  have h1 := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg P)
  have h2 : sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) ≤ S :=
    csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)
  have h3 : sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (Kc * log P - innerC0) / P)) ≤
      T :=
    csSup_le (nonempty_Ici.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hT x hx)
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hP H)
  linarith

/-- `P^{3/2} = P√P`. -/
lemma rpow_three_halves_eq {P : ℝ} (hP : 0 ≤ P) : P ^ (3 / 2 : ℝ) = P * √P := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hP (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- `√(x + y) ≤ √x + √y`. -/
lemma sqrt_add_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, mul_nonneg (Real.sqrt_nonneg x)
    (Real.sqrt_nonneg y)]

/-- Scaling inside the Gaussian norm: `√(∫ ((u/c)² + (v/c)²)m) = √(∫(u² + v²)m)/c`. -/
lemma sqrt_integral_div_sq {a c : ℝ} (hc : 0 < c) (u v : ℝ → ℝ) :
    √(∫ x in Ioi 0, ((u x / c) ^ 2 + (v x / c) ^ 2) * gw a x) =
      √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) / c := by
  have e : ∀ x, ((u x / c) ^ 2 + (v x / c) ^ 2) * gw a x = (u x ^ 2 + v x ^ 2) * gw a x / c ^ 2 := by
    intro x; field_simp
  simp only [e]
  rw [integral_div, Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]

set_option maxHeartbeats 80000000 in
/-- **Lemma `fimiv7:P32`, `(fimiv7:P32profiles)` for `F₀` and `Ṡ`, for the constructed family**:
for `H ≥ 0`, `J ≥ 5/4` and a hot cut `K ≥ 20(H + 1) + 6`, `‖F₀/P^{3/2}‖_𝒢 ≤ C(1 + a)` and
`‖Ṡ/P^{3/2}‖_𝒢 ≤ C(1 + a)`, with `F₀ = (f, 0)` and `Ṡ = (ḟ, ẇ)`, `ḟ = β∂_βf`, `ẇ = β∂_βw`. -/
theorem P32_family (hF : ColdFamily K K') {H J Kc : ℝ} (hH : 0 ≤ H) (hJ : 5 / 4 ≤ J)
    (hK : 20 * (H + 1) + 6 ≤ Kc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      prepNorm (mZero K K' β₀ ν).2.2.2.1 (Pstar (mZero K K' β₀ ν).2.2.2.1) H J Kc
          (fun x => asmF K K' β₀ ν (mZero K K' β₀ ν) x /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (3 / 2 : ℝ)) (fun _ => 0) ≤
        C * (1 + (mZero K K' β₀ ν).2.2.2.1) ∧
      prepNorm (mZero K K' β₀ ν).2.2.2.1 (Pstar (mZero K K' β₀ ν).2.2.2.1) H J Kc
          (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (3 / 2 : ℝ))
          (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (3 / 2 : ℝ)) ≤
        C * (1 + (mZero K K' β₀ ν).2.2.2.1) := by
  obtain ⟨C0, hC0, β0, hF0⟩ := F0_family hF
  obtain ⟨Cw, hCw, βw, hW⟩ := Wdot_family hF
  obtain ⟨βh, hhot⟩ := hot_profile_family hF (B := H + 1) (by linarith)
  obtain ⟨βd, hdot⟩ := hot_fdot_family hF (B := H + 1) (by linarith)
  obtain ⟨βs, hsharp⟩ := param_fuel_sharp hF
  obtain ⟨βp, hpar⟩ := param_functions hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨C0 + Cw + 4 * 10 ^ 6, by positivity,
    max (max (max β0 βw) (max βh βd)) (max (max βs βp) (max βZ βA)), fun β₀ hβ₀ ν hν => ?_⟩
  have hm1 := le_max_left (max (max β0 βw) (max βh βd)) (max (max βs βp) (max βZ βA))
  have hm2 := le_max_right (max (max β0 βw) (max βh βd)) (max (max βs βp) (max βZ βA))
  have b0 : β0 ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ₀
  have bw : βw ≤ β₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ₀
  have bh : βh ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ₀
  have bd : βd ≤ β₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ₀
  have bs : βs ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ₀
  have bp : βp ≤ β₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ₀
  have bZ : βZ ≤ β₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ₀
  have bA : βA ≤ β₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ₀
  obtain ⟨hy, hy0⟩ := hZ β₀ bZ ν hν
  have F := hA β₀ bA ν hν _ hy hy0
  obtain ⟨hfI, hfdI, hF0b⟩ := hF0 β₀ b0 ν hν
  obtain ⟨hwI, hWb⟩ := hW β₀ bw ν hν
  obtain ⟨hμa, hhotpt⟩ := hhot β₀ bh ν hν
  have hdotpt := hdot β₀ bd ν hν
  set y := mZero K K' β₀ ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hβ0 : 0 < β₀ := F.hβ
  have ha : 50000 ≤ a := F.ha
  have ha1 : 1 ≤ a := by linarith
  obtain ⟨hμ0, -⟩ := F.hμ
  have hμa0 : 0 ≤ μ / a := div_nonneg hμ0.le (by linarith)
  have hsP : 0 < √P := Real.sqrt_pos.mpr hP0
  have hsP1 : 1 ≤ √P := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hP32 : P ^ (3 / 2 : ℝ) = P * √P := rpow_three_halves_eq hP0.le
  have hP32pos : 0 < P * √P := by positivity
  -- `β₀ ≤ P ≤ e^a`, so `log β₀ ≤ a`
  have hPβ : β₀ ≤ P := by
    have h := (abs_le.mp F.hPβ).1
    nlinarith
  have hPea : P ≤ exp a := by
    obtain ⟨-, hPs2⟩ := Pstar_scale ha1
    have hsa : 4 * √a ≤ a / 2 := by
      have h8 : 8 ≤ √a := by
        rw [show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ a)
      nlinarith
    have hea : a / 2 ≤ exp (a / 2) := by linarith [Real.add_one_le_exp (a / 2)]
    calc P ≤ 4 * √a * exp (a / 2) := hPs2
      _ ≤ a / 2 * exp (a / 2) := mul_le_mul_of_nonneg_right hsa (exp_pos _).le
      _ ≤ exp (a / 2) * exp (a / 2) := mul_le_mul_of_nonneg_right hea (exp_pos _).le
      _ = exp a := by rw [← Real.exp_add]; ring_nf
  have hlogβ : log β₀ ≤ a := by
    have := Real.log_le_log hβ0 (hPβ.trans hPea)
    rwa [Real.log_exp] at this
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hlogβP : log β₀ ≤ log P := Real.log_le_log hβ0 hPβ
  -- the hot cut: `x(K) ≥ x_h`
  have hcut : ∀ x ≥ 1 + (Kc * log P - innerC0) / P,
      x ≥ aR β₀ y + 20 * (H + 1) * log P / P := by
    intro x hx
    have hR := F.hηR
    have hRe : aR β₀ y = 1 + (cutZ β₀ - innerC0) / P := by
      field_simp; linarith
    have hZ6 : cutZ β₀ = 6 * log β₀ := rfl
    have h1 : aR β₀ y + 20 * (H + 1) * log P / P ≤ 1 + (Kc * log P - innerC0) / P := by
      rw [hRe, hZ6]
      have h2 : (6 * log β₀ - innerC0) / P + 20 * (H + 1) * log P / P =
          (6 * log β₀ - innerC0 + 20 * (H + 1) * log P) / P := by ring
      have h3 : 6 * log β₀ - innerC0 + 20 * (H + 1) * log P ≤ Kc * log P - innerC0 := by
        have := mul_le_mul_of_nonneg_right hK hlogP
        nlinarith
      have h4 := div_le_div_of_nonneg_right h3 hP0.le
      linarith
    linarith
  -- the cutoff exponents
  have hexpJ : ∀ x : ℝ, 0 ≤ x → ∀ e : ℝ, e ≤ J → (1 + x) ^ (-J) * (1 + x) ^ e ≤ 1 := by
    intro x hx e he
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hJpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + x) ^ (-J) := fun x hx => Real.rpow_nonneg (by linarith) _
  have hPHB : P ^ H * P ^ (-(H + 1)) = P⁻¹ := by
    rw [← Real.rpow_add hP0, show H + -(H + 1) = -1 by ring, Real.rpow_neg_one]
  have hPHB' : P ^ H * P ^ (1 - (H + 1)) = 1 := by
    rw [← Real.rpow_add hP0, show H + (1 - (H + 1)) = 0 by ring, Real.rpow_zero]
  -- `f ≤ P` on `[0, 3]`
  have hf03 : ∀ x ∈ Icc (0 : ℝ) 3, asmF K K' β₀ ν y x ≤ P := by
    intro x hx
    have hfe := F.f_envelope hx.1
    rcases le_total x 1 with h | h
    · exact hfe.1 h
    · have h4 := hfe.2 h
      have h5 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h5
      linarith [hx.2]
  constructor
  · -- `F₀ / P^{3/2}`
    rw [hP32]
    refine (prepNorm_le (A := C0 * (1 + a) * P / (P * √P)) (S := P / (P * √P))
      (T := P ^ (-(H + 1)) / (P * √P)) hP0.le ?_ ?_ ?_).trans ?_
    · have e := sqrt_integral_div_sq (a := a) hP32pos (fun x => asmF K K' β₀ ν y x) (fun _ => 0)
      simp only [zero_div] at e
      simp only [zero_pow two_ne_zero, add_zero] at e ⊢
      rw [e]
      apply div_le_div_of_nonneg_right _ hP32pos.le
      have h1 : √(∫ x in Ioi 0, asmF K K' β₀ ν y x ^ 2 * gw a x) ≤ C0 * (1 + a) * P := by
        have := Real.sqrt_nonneg (∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν
          (mZero K K' β ν) x) β₀) ^ 2 * gw a x)
        linarith
      exact h1
    · intro x hx
      simp only [abs_zero, add_zero]
      rw [abs_div, abs_of_pos hP32pos, abs_of_pos (F.fpos x hx.1)]
      exact div_le_div_of_nonneg_right (hf03 x hx) hP32pos.le
    · intro x hx
      have hx0 : 0 ≤ x := by
        have := hcut x hx
        have : 1 ≤ aR β₀ y := F.hR1
        have : 0 ≤ 20 * (H + 1) * log P / P := by positivity
        linarith
      obtain ⟨hfx, -, -, -⟩ := hhotpt x (hcut x hx)
      rw [abs_div, abs_of_pos hP32pos, abs_of_pos (F.fpos x hx0)]
      have h1 : (1 + x) ^ (-J) * asmF K K' β₀ ν y x ≤ P ^ (-(H + 1)) := by
        calc (1 + x) ^ (-J) * asmF K K' β₀ ν y x
            ≤ (1 + x) ^ (-J) * (P ^ (-(H + 1)) * (1 + x) ^ (μ / a)) :=
              mul_le_mul_of_nonneg_left hfx (hJpos x hx0)
          _ = P ^ (-(H + 1)) * ((1 + x) ^ (-J) * (1 + x) ^ (μ / a)) := by ring
          _ ≤ P ^ (-(H + 1)) * 1 :=
              mul_le_mul_of_nonneg_left (hexpJ x hx0 _ (by linarith)) (Real.rpow_nonneg hP0.le _)
          _ = P ^ (-(H + 1)) := mul_one _
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 hP32pos.le
    · -- the arithmetic
      have e1 : √P * (C0 * (1 + a) * P / (P * √P)) = C0 * (1 + a) := by field_simp
      have e2 : P / (P * √P) = 1 / √P := by field_simp
      have e3 : P ^ H * (P ^ (-(H + 1)) / (P * √P)) = P⁻¹ / (P * √P) := by
        rw [mul_div_assoc', hPHB]
      rw [e1, e2, e3]
      have h1 : 1 / √P ≤ 1 := by rw [div_le_one hsP]; exact hsP1
      have h2 : P⁻¹ / (P * √P) ≤ 1 := by
        rw [div_le_one hP32pos]
        have : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith
      have h3 : C0 * (1 + a) ≤ C0 * (1 + a) := le_rfl
      have h4 : 0 ≤ Cw * (1 + a) := by positivity
      have h5 : 2 ≤ 4 * 10 ^ 6 * (1 + a) := by nlinarith
      nlinarith
  · -- `Ṡ / P^{3/2}`
    rw [hP32]
    refine (prepNorm_le (A := (C0 * (1 + a) + Cw) * P / (P * √P))
      (S := (2 * 10 ^ 6 * a + 650) * P / (P * √P))
      (T := 100000 * P ^ (1 - (H + 1)) / (P * √P)) hP0.le ?_ ?_ ?_).trans ?_
    · rw [sqrt_integral_div_sq (a := a) hP32pos]
      apply div_le_div_of_nonneg_right _ hP32pos.le
      have hsplit : ∫ x in Ioi 0, ((β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 +
          (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2) * gw a x =
          (∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
            gw a x) +
          ∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
            gw a x := by
        rw [← integral_add hfdI hwI]
        congr 1; funext x; ring
      rw [hsplit]
      have hA1 : 0 ≤ ∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw a x := setIntegral_nonneg measurableSet_Ioi fun x _ => by
            have := gw_pos a x; positivity
      have hA2 : 0 ≤ ∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw a x := setIntegral_nonneg measurableSet_Ioi fun x _ => by
            have := gw_pos a x; positivity
      refine (sqrt_add_le_add hA1 hA2).trans ?_
      have h1 := Real.sqrt_nonneg (∫ x in Ioi 0, asmF K K' β₀ ν y x ^ 2 * gw a x)
      have h2 : √(∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw a x) ≤ Cw * P := hWb
      nlinarith
    · intro x hx
      obtain ⟨fd, hfd, hfdb⟩ := hsharp β₀ bs ν hν x hx.1
      obtain ⟨wd, -, -, hwd, -, -, hwdb, -, -⟩ := hpar β₀ bp ν hν x hx.1
      rw [hfd.deriv, hwd.deriv, abs_div, abs_div, abs_of_pos hP32pos, ← add_div]
      apply div_le_div_of_nonneg_right _ hP32pos.le
      have hC := innerC0_bounds
      have hfx0 := F.fpos x hx.1
      have hZ1 : cutZ (β₀ * exp (1 / 24)) = 6 * log β₀ + 1 / 4 := by
        unfold cutZ; rw [Real.log_mul hβ0.ne' (exp_pos _).ne', Real.log_exp]; ring
      -- `|ẇ| ≤ 650P`
      have hw : |β₀ * wd| ≤ 650 * P := by
        refine hwdb.trans ?_
        have hm : max 0 (-(innerC0 + P * (x - 1))) ≤ 5 / 4 + P := by
          refine max_le (by positivity) ?_
          have := mul_nonneg hP0.le hx.1
          linarith [hC.1]
        nlinarith
      -- `|ḟ| ≤ 2·10⁶aP`
      have hf : |β₀ * fd| ≤ 2 * 10 ^ 6 * a * P := by
        refine hfdb.trans ?_
        rw [hZ1]
        rcases le_total x 1 with h | h
        · have hm : max 0 (innerC0 + P * (x - 1)) ≤ 1 := by
            refine max_le (by norm_num) ?_
            have : P * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith)
            linarith [hC.2]
          have hfP := hf03 x hx
          have h1 : 1 + (6 * log β₀ + 1 / 4) + max 0 (innerC0 + P * (x - 1)) ≤ 3 + 6 * a := by
            linarith
          calc 10000 * (1 + (6 * log β₀ + 1 / 4) + max 0 (innerC0 + P * (x - 1))) *
                asmF K K' β₀ ν y x ≤ 10000 * (3 + 6 * a) * P :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hfP hfx0.le (by positivity)
            _ ≤ 2 * 10 ^ 6 * a * P := by nlinarith
        · have hm : max 0 (innerC0 + P * (x - 1)) ≤ 1 + 2 * P := by
            refine max_le (by positivity) ?_
            have : P * (x - 1) ≤ P * 2 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hP0.le
            linarith [hC.2]
          have hf16 : asmF K K' β₀ ν y x ≤ 16 := by
            have h4 := (F.f_envelope hx.1).2 h
            have h5 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            rw [Real.rpow_one] at h5
            linarith [hx.2]
          have h1 : 1 + (6 * log β₀ + 1 / 4) + max 0 (innerC0 + P * (x - 1)) ≤
              3 + 6 * a + 2 * P := by linarith
          calc 10000 * (1 + (6 * log β₀ + 1 / 4) + max 0 (innerC0 + P * (x - 1))) *
                asmF K K' β₀ ν y x ≤ 10000 * (3 + 6 * a + 2 * P) * 16 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hf16 hfx0.le (by positivity)
            _ ≤ 2 * 10 ^ 6 * a * P := by nlinarith
      nlinarith
    · intro x hx
      have hx0 : 0 ≤ x := by
        have := hcut x hx
        have : 1 ≤ aR β₀ y := F.hR1
        have : 0 ≤ 20 * (H + 1) * log P / P := by positivity
        linarith
      obtain ⟨fd, hfd, hfdb, -⟩ := hdotpt x (hcut x hx)
      rw [hfd.deriv, abs_div, abs_of_pos hP32pos]
      have h1 : (1 + x) ^ (-J) * |β₀ * fd| ≤ 100000 * P ^ (1 - (H + 1)) := by
        calc (1 + x) ^ (-J) * |β₀ * fd|
            ≤ (1 + x) ^ (-J) * (100000 * P ^ (1 - (H + 1)) * (1 + x) ^ (1 + μ / a)) :=
              mul_le_mul_of_nonneg_left hfdb (hJpos x hx0)
          _ = 100000 * P ^ (1 - (H + 1)) * ((1 + x) ^ (-J) * (1 + x) ^ (1 + μ / a)) := by ring
          _ ≤ 100000 * P ^ (1 - (H + 1)) * 1 :=
              mul_le_mul_of_nonneg_left (hexpJ x hx0 _ (by linarith))
                (by have := Real.rpow_nonneg hP0.le (1 - (H + 1)); positivity)
          _ = 100000 * P ^ (1 - (H + 1)) := mul_one _
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 hP32pos.le
    · have e1 : √P * ((C0 * (1 + a) + Cw) * P / (P * √P)) = C0 * (1 + a) + Cw := by field_simp
      have e2 : (2 * 10 ^ 6 * a + 650) * P / (P * √P) = (2 * 10 ^ 6 * a + 650) / √P := by
        field_simp
      have e3 : P ^ H * (100000 * P ^ (1 - (H + 1)) / (P * √P)) = 100000 / (P * √P) := by
        rw [show P ^ H * (100000 * P ^ (1 - (H + 1)) / (P * √P)) =
          100000 * (P ^ H * P ^ (1 - (H + 1))) / (P * √P) by ring, hPHB', mul_one]
      rw [e1, e2, e3]
      have h1 : (2 * 10 ^ 6 * a + 650) / √P ≤ 2 * 10 ^ 6 * a + 650 := by
        rw [div_le_iff₀ hsP]; nlinarith
      have h2 : 100000 / (P * √P) ≤ 100000 := by
        rw [div_le_iff₀ hP32pos]; nlinarith
      have h3 : Cw ≤ Cw * (1 + a) := le_mul_of_one_le_right hCw (by linarith)
      nlinarith

end ThermoBlowup
