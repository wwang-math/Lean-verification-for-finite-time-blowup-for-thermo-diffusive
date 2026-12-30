/-
# Lemma `cutv3:overlap`, II: the recut parameters solve the matching equations of the new cut

For the matching zero `y` at the standard cut `Z = 6 log β` and a larger admissible cut
`Ẑ = 6 log βh` (`0 < Ẑ - Z ≤ 1/2`), the recut parameters `ŷ = rcY` lie in the matching box of the
cut `Ẑ` and are a zero of its five matching equations; the assembled profile of the cut `Ẑ` at `ŷ`
is the assembled profile of the standard cut at `y` (`recut_zero`).

This file: generic lemmas (monotonicity of `W'`, the hot radius at the new cut, logarithmic
Lipschitz inverse of `ϑ`, the middle region by initial value uniqueness, the four interface
equations from matching values).
-/
import ThermoBlowup.Recut
import ThermoBlowup.ExtExplicit

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Generic lemmas -/

/-- `W'` is nondecreasing on `[0, ∞)`. -/
lemma Wd_mono {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hst : s ≤ t) : Wd a s ≤ Wd a t := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := Wd a) (ψ' := fun x => a * x * Wd a x + 2 * a) hst
    (fun x _ => hasDerivAt_const x 0) (fun x _ => hasDerivAt_Wd a x)
    (fun x hx => by
      have h1 : 0 ≤ Wd a x := Wd_nonneg ha (hs.trans hx.1)
      have h2 : 0 ≤ x := hs.trans hx.1
      have : 0 ≤ a * x * Wd a x := mul_nonneg (mul_nonneg ha h2) h1
      linarith)
  simp only [sub_self] at h
  linarith

/-- The depth across an interval near the edge is at most `P` times its length:
`d(t) ≤ P(ℓ - t)` for `0 ≤ t ≤ ℓ ≤ 1`, `P = W'(1)`. -/
lemma depth_le_of_le_one {a ℓ t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (htℓ : t ≤ ℓ) (hℓ : ℓ ≤ 1) :
    depth a ℓ t ≤ Wd a 1 * (ℓ - t) := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun x => -(Wd a 1 * x)) (φ' := fun _ => -Wd a 1)
    (ψ := depth a ℓ) (ψ' := fun x => -Wd a x) htℓ
    (fun x _ => ((hasDerivAt_id x).const_mul (Wd a 1)).neg.congr_deriv (by simp))
    (fun x _ => hasDerivAt_depth a ℓ x)
    (fun x hx => neg_le_neg (Wd_mono ha (ht.trans hx.1) (hx.2.trans hℓ)))
  simp only [depth_self] at h
  linarith

/-- **The hot temperature bound is below the radius of the larger cut**:
`11P²A/a ≤ δ(βh) = βh^{-1.7}` when `A ≤ 4β^{-3.8}`, `P ≤ 32βa`, `a ≤ 3 log β`,
`log βh ≤ log β + 1/12` and `log β ≥ 10⁶`. -/
lemma recut_delta {β βh a P A : ℝ} (hβ : 0 < β) (hlog : 10 ^ 6 ≤ log β)
    (hh : log βh ≤ log β + 1 / 12) (ha0 : 0 < a) (ha : a ≤ 3 * log β) (hP0 : 0 ≤ P)
    (hP : P ≤ 32 * β * a) (hA0 : 0 ≤ A) (hA : A ≤ 4 * exp (-(38 / 10 * log β))) :
    11 * (P ^ 2 * A / a) ≤ hotδ βh := by
  obtain ⟨L, hL⟩ : ∃ L, L = log β := ⟨_, rfl⟩
  rw [← hL] at hlog hh ha hA
  have hβL : β = exp L := by rw [hL, exp_log hβ]
  have hL0 : 0 < L := by linarith
  -- `11P²A/a ≤ 135168 L e^{-1.8L}`
  have h1 : 11 * (P ^ 2 * A / a) ≤ 135168 * L * exp (-(18 / 10 * L)) := by
    have hP2 : P ^ 2 ≤ (32 * β * a) ^ 2 := pow_le_pow_left₀ hP0 hP 2
    have e1 : 11 * (P ^ 2 * A / a) = 11 * P ^ 2 * A / a := by ring
    rw [e1, div_le_iff₀ ha0]
    have h2 : 11 * P ^ 2 * A ≤ 11 * (32 * β * a) ^ 2 * (4 * exp (-(38 / 10 * L))) := by
      have := mul_le_mul hP2 hA hA0 (by positivity)
      nlinarith
    have e2 : β ^ 2 * exp (-(38 / 10 * L)) = exp (-(18 / 10 * L)) := by
      rw [hβL, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    have h3 : 11 * (32 * β * a) ^ 2 * (4 * exp (-(38 / 10 * L))) =
        45056 * a * a * (β ^ 2 * exp (-(38 / 10 * L))) := by ring
    rw [h3, e2] at h2
    have h4 : 45056 * a * a * exp (-(18 / 10 * L)) ≤ 135168 * L * exp (-(18 / 10 * L)) * a := by
      have h5 : 45056 * a ≤ 135168 * L := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg ha0.le (exp_pos (-(18 / 10 * L))).le)
      linarith
    linarith
  -- `135168 L ≤ e^{L/10 - 17/120}`
  have h2 : 135168 * L ≤ exp (L / 10 - 17 / 120) := by
    have hx : 0 ≤ 9 / 100 * L := by positivity
    have h3 := Real.pow_div_factorial_le_exp _ hx 3
    have h4 : exp (9 / 100 * L) ≤ exp (L / 10 - 17 / 120) := exp_le_exp.mpr (by linarith)
    have h5 : 135168 * L ≤ (9 / 100 * L) ^ 3 / (Nat.factorial 3) := by
      rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]
      have hL2 : (10 : ℝ) ^ 12 ≤ L ^ 2 := by nlinarith
      have h6 : L * 10 ^ 12 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hL0.le
      have e : (9 / 100 * L) ^ 3 / 6 = 729 / 6000000 * (L * L ^ 2) := by ring
      rw [e]
      nlinarith
    linarith
  have h3 : 135168 * L * exp (-(18 / 10 * L)) ≤ exp (-(17 / 10 * (L + 1 / 12))) := by
    have e : exp (-(17 / 10 * (L + 1 / 12))) = exp (L / 10 - 17 / 120) * exp (-(18 / 10 * L)) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  have h4 : exp (-(17 / 10 * (L + 1 / 12))) ≤ hotδ βh := by
    unfold hotδ
    exact exp_le_exp.mpr (by linarith)
  linarith

/-- **`log ϑ` has slope at most `-1/2` where `ϑ ≤ 1/10`**: the inverse of `ϑ` is logarithmically
Lipschitz there, `|t₁ - t₂| ≤ 2|log ϑ(t₁) - log ϑ(t₂)|` for `t₁, t₂ ≥ T`, `ϑ(T) ≤ 1/10`. -/
lemma theta_log_lip {T t₁ t₂ : ℝ} (hT : innerTheta T ≤ 1 / 10) (h1 : T ≤ t₁) (h2 : T ≤ t₂) :
    |t₁ - t₂| ≤ 2 * |log (innerTheta t₁) - log (innerTheta t₂)| := by
  have hs : (1 : ℝ) / 2 + 1 / 10 ≤ 1 / √2 := by
    rw [le_div_iff₀ (by positivity)]
    have := sqrt_two_le
    have h3 : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  -- the slope bound on `[T, ∞)`
  have hd : ∀ t, HasDerivAt (fun t => log (innerTheta t)) (-thw t / innerTheta t) t := fun t =>
    ((hasDerivAt_innerTheta' t).log (innerTheta_pos t).ne').congr_deriv (by ring)
  have hsl : ∀ t, T ≤ t → -thw t / innerTheta t ≤ -(1 / 2) := by
    intro t ht
    have hle : innerTheta t ≤ innerTheta T := innerTheta_strictAnti.antitone ht
    have hr := hot_thw_ratio (show innerTheta t ≤ 1 by linarith)
    have := (abs_le.mp hr).1
    rw [neg_div]
    linarith
  have key : ∀ u v, T ≤ u → u ≤ v →
      (v - u) / 2 ≤ log (innerTheta u) - log (innerTheta v) := by
    intro u v hu huv
    have h := sub_le_sub_of_hasDerivAt_le (φ := fun t => log (innerTheta t))
      (φ' := fun t => -thw t / innerTheta t) (ψ := fun t => -(t / 2)) (ψ' := fun _ => -(1 / 2))
      huv (fun t _ => hd t)
      (fun t _ => ((hasDerivAt_id t).div_const 2).neg.congr_deriv (by simp))
      (fun t ht => hsl t (hu.trans ht.1))
    linarith
  rcases le_total t₁ t₂ with h | h
  · have := key t₁ t₂ h1 h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have := key t₂ t₁ h2 h
    rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

/-- **The middle region of a recut** (`cutv3:overlap`, uniqueness for the middle initial value
problem): if a solution of the physical system on `[0, ∞)` has at `ξ(Z) = 1 + (Z - c)/P` the edge
data of the middle problem, the middle solution is its zone form
`(f(ξ), f'(ξ)/P, w(ξ) - w_* + f(ξ), (w'(ξ) + f'(ξ))/P)`, `ξ = ξ(η)`, on `[-Z, Z]`. -/
lemma recut_zone {ν a P μ c Z s lam C₀ u p : ℝ} {f f' w w' : ℝ → ℝ} {X : Fun4}
    (H : ZoneHyp ν a P μ c Z s lam C₀ u p) (hX : ZoneOut ν a P μ c Z s lam C₀ u p X)
    (hode : ∀ ξ ≥ 0, PhysODE a μ ν f f' w w' ξ) (hξ0 : 0 ≤ zXi P c (-Z))
    (h0 : f (zXi P c Z) = zA lam Z s) (h1 : f' (zXi P c Z) / P = -(u * zA lam Z s))
    (h2 : w (zXi P c Z) - log (ν * P ^ 2 / 2) + f (zXi P c Z) = 2 * log lam)
    (h3 : (w' (zXi P c Z) + f' (zXi P c Z)) / P = p - u * zA lam Z s) :
    ∀ η ∈ Icc (-Z) Z, X.1 η = f (zXi P c η) ∧ X.2.1 η = f' (zXi P c η) / P ∧
      X.2.2.1 η = w (zXi P c η) - log (ν * P ^ 2 / 2) + f (zXi P c η) ∧
      X.2.2.2 η = (w' (zXi P c η) + f' (zXi P c η)) / P := by
  have hP := H.P_pos
  have hν := H.nu_pos
  have hsol : ZoneSol ν a P μ c (Icc (-Z) Z) (fun η => f (zXi P c η))
      (fun η => f' (zXi P c η) / P)
      (fun η => w (zXi P c η) - log (ν * P ^ 2 / 2) + f (zXi P c η))
      (fun η => (w' (zXi P c η) + f' (zXi P c η)) / P) := by
    intro η hη
    have hξ : 0 ≤ zXi P c η := by
      have : zXi P c (-Z) ≤ zXi P c η := by
        unfold zXi
        have := div_le_div_of_nonneg_right (sub_le_sub_right hη.1 c) hP.le
        linarith
      linarith
    exact phys_to_zone hP hν (hode _ hξ)
  obtain ⟨hXs, hX0, hX1, hX2, hX3, -⟩ := hX
  exact H.unique hXs hsol (by rw [hX0, h0]) (by rw [hX1, h1]) (by rw [hX2, h2])
    (by rw [hX3, h3])

/-- **The four interface equations from matching values** (the converse of
`match_cold_middle`): if the cold data and the middle data come from one `C¹` profile at the cold
interface (`bU₀ = F₀`, `bU₁ = PF₁`, `W₀ = w_* - F₀ + D₀`, `W₁ = P(-F₁ + D₁)`, `Zy₅ = W₀`) and the
flux normalization `e^Λ = bk/P` holds, then `G₁ = G₂ = G₃ = G₄ = 0`. -/
lemma match_of_values (M : MatchInputs) (y : V5) {P b k U₀ U₁ W₀ W₁ F₀ F₁ D₀ D₁ : ℝ}
    (hP : 0 < P) (hb : 0 < b) (hk : 0 < k) (hU₀ : 0 < U₀) (hh : 0 < M.hh y) (hlam : 0 < y.1)
    (el1 : M.l1 y = log (U₀ / (k * M.hh y / P)))
    (el2 : M.l2 y = M.hh y * (-U₁ / U₀) / P - 1)
    (el3 : M.l3 y = W₁ / P - 1)
    (ee1 : M.e1 y = F₀ - (M.c₀ + y.1 * (M.Z + y.2.1)))
    (ee2 : M.e2 y = -F₁ / y.1 - 1)
    (ede : M.de y = D₀ - 2 * log y.1)
    (edEta : M.dEta y = D₁)
    (eΛ : exp (M.Λ y.2.2.2.1 y.2.2.1) = b * k / P)
    (h1 : b * U₀ = F₀) (h2 : b * U₁ = P * F₁) (h3 : W₀ = M.ws y.2.2.2.1 - F₀ + D₀)
    (h4 : W₁ = P * (-F₁ + D₁)) (h5 : M.Z * y.2.2.2.2 = W₀) :
    M.G1 y = 0 ∧ M.G2 y = 0 ∧ M.G3 y = 0 ∧ M.G4 y = 0 := by
  have hF₀ : 0 < F₀ := by rw [← h1]; positivity
  have efzo : M.fzo y = F₀ := by
    show M.c₀ + y.1 * (M.Z + y.2.1) + M.e1 y = F₀
    rw [ee1]; ring
  have efzoEta : M.fzoEta y = F₁ := by
    show -(y.1 * (1 + M.e2 y)) = F₁
    rw [ee2]; field_simp; ring
  have euzo : M.uzo y = -F₁ / F₀ := by
    show -M.fzoEta y / M.fzo y = _
    rw [efzoEta, efzo]
  have eupo : M.upo y = -F₁ / F₀ := by
    show (1 + M.l2 y) / M.hh y = _
    rw [el2, ← h1]
    have hF1 : F₁ = b * U₁ / P := by field_simp; linarith
    rw [hF1]
    field_simp
    ring
  have efpo : M.fpo y = F₀ := by
    show exp (M.Λ y.2.2.2.1 y.2.2.1) * M.hh y * exp (M.l1 y) = F₀
    rw [eΛ, el1, exp_log (by positivity), ← h1]
    field_simp
  have hlog0 : ∀ x : ℝ, log (x / x) = 0 := by
    intro x
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · rw [div_self hx, log_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show log (M.fzo y * M.uzo y / (M.fpo y * M.upo y)) = 0
    rw [efzo, euzo, efpo, eupo]
    exact hlog0 _
  · show log (M.uzo y / M.upo y) = 0
    rw [euzo, eupo]
    exact hlog0 _
  · show M.Z * y.2.2.2.2 - (M.ws y.2.2.2.1 - M.fzo y + (2 * log y.1 + M.de y)) = 0
    rw [efzo, ede, h5, h3]
    ring
  · show -M.fzoEta y + M.dEta y - (1 + M.l3 y) = 0
    rw [efzoEta, edEta, el3, h4]
    field_simp
    ring

/-! ### The recut parameters at the matching zero -/

namespace AsmFacts

variable {β βh ν : ℝ} {y : V5}

/-- **The geometry of the recut**: `0 < ℓ̂ < ℓ ≤ R < R̂ ≤ 2`, the interfaces move by
`(Ẑ - Z)/P`, and `η(ℓ̂) = -Ẑ`, `η(R̂) = Ẑ`. -/
lemma recut_geom (F : AsmFacts K K' β ν y) (hd0 : 0 < cutZ βh - cutZ β)
    (hd1 : cutZ βh - cutZ β ≤ 1 / 2) :
    0 < rcEll βh y ∧ rcEll βh y < aEll β y ∧ aR β y < rcR βh y ∧ rcR βh y ≤ 2 ∧
      Pstar y.2.2.2.1 * (aEll β y - rcEll βh y) = cutZ βh - cutZ β ∧
      Pstar y.2.2.2.1 * (rcR βh y - aR β y) = cutZ βh - cutZ β ∧
      innerC0 + Pstar y.2.2.2.1 * (rcEll βh y - 1) = -cutZ βh ∧
      innerC0 + Pstar y.2.2.2.1 * (rcR βh y - 1) = cutZ βh ∧
      zXi (Pstar y.2.2.2.1) innerC0 (-cutZ βh) = rcEll βh y ∧
      zXi (Pstar y.2.2.2.1) innerC0 (cutZ βh) = rcR βh y := by
  have hP := F.Pb_pos
  have hPZ := F.hPZ
  have hZ := F.Z_ge
  have hc := innerC0_bounds
  have hPne : Pstar y.2.2.2.1 ≠ 0 := hP.ne'
  have e1 : Pstar y.2.2.2.1 * (aEll β y - rcEll βh y) = cutZ βh - cutZ β := by
    unfold aEll rcEll ellZ; field_simp; ring
  have e2 : Pstar y.2.2.2.1 * (rcR βh y - aR β y) = cutZ βh - cutZ β := by
    unfold aR rcR hotR; field_simp; ring
  have e3 : innerC0 + Pstar y.2.2.2.1 * (rcEll βh y - 1) = -cutZ βh := by
    unfold rcEll ellZ; field_simp; ring
  have e4 : innerC0 + Pstar y.2.2.2.1 * (rcR βh y - 1) = cutZ βh := by
    unfold rcR hotR; field_simp; ring
  have h1 : 0 < aEll β y - rcEll βh y := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hP.le h; linarith
  have h2 : 0 < rcR βh y - aR β y := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hP.le h; linarith
  have h3 : 0 < rcEll βh y := by
    unfold rcEll ellZ
    have : (cutZ βh + innerC0) / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
    linarith
  have h4 : rcR βh y ≤ 2 := by
    unfold rcR hotR
    have : (cutZ βh - innerC0) / Pstar y.2.2.2.1 ≤ 1 := by rw [div_le_one hP]; linarith
    linarith
  refine ⟨h3, by linarith, by linarith, h4, e1, e2, e3, e4, ?_, ?_⟩
  · unfold zXi rcEll ellZ; ring
  · unfold zXi rcR hotR; ring

/-- `11P²A/a ≤ δ(βh)`: the finer hot temperature bound of the standard cut lies in the class of
the larger cut. -/
lemma recut_hot_delta (F : AsmFacts K K' β ν y) (hd1 : cutZ βh - cutZ β ≤ 1 / 2) :
    11 * (Pstar y.2.2.2.1 ^ 2 * hotA β y.1 y.2.1 / y.2.2.2.1) ≤ hotδ βh := by
  have hb := F.hβ
  have ha := F.ha
  have hP := F.Pb_pos
  have haZ := F.a_le_half_Z
  have hPβ := (abs_le.mp F.hPβ).2
  have hlam := F.hlam1
  have hs := F.hs1
  have hA := hotA_bounds (β := β) (lam := y.1) (s := y.2.1) (by linarith [F.hlog])
    (abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩)
    (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  refine recut_delta hb F.hlog ?_ (by linarith) ?_ hP.le ?_ hA.1.le hA.2.2
  · unfold cutZ at hd1; linarith
  · unfold cutZ at haZ; linarith
  · nlinarith

set_option maxHeartbeats 4000000 in
/-- **The recut rate** `λ̂ = λe^D` with `|D| ≤ A + 1/P`; in particular `|λ̂ - 1|Ẑ ≤ 1/10`. -/
lemma recut_lam (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y)
    (hd0 : 0 < cutZ βh - cutZ β) (hd1 : cutZ βh - cutZ β ≤ 1 / 2) :
    0 < asmF K K' β ν y (rcR βh y) ∧ asmF K K' β ν y (rcR βh y) ≤ hotA β y.1 y.2.1 ∧
      |rcLam K K' β βh ν y - 1| * cutZ βh ≤ 1 / 10 := by
  obtain ⟨-, -, hRR, hR2, -, eR, -, -, -, -⟩ := F.recut_geom hd0 hd1
  have hP := F.Pb_pos
  have hPZ := F.Pb_ge_Z
  have hR1 := F.hR1
  have hZ := F.Z_ge
  have hb := F.hβ
  set R := aR β y with hRdef
  set R' := rcR βh y with hR'def
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set A := hotA β y.1 y.2.1 with hAdef
  set ws := log (ν * P ^ 2 / 2) with hws
  -- the fuel at `R̂`
  have hf0 : 0 < asmF K K' β ν y R' := F.fpos R' (by linarith)
  have hfA : asmF K K' β ν y R' ≤ A := by
    have h := F.hotf12 R' ⟨hRR, hR2⟩
    have : exp (-(P * (R' - R) / 20)) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ P * (R' - R) := mul_nonneg hP.le (by linarith)
      linarith)
    have hA0 : 0 < A := F.hA.1
    nlinarith
  refine ⟨hf0, hfA, ?_⟩
  -- the temperature at `R̂`
  have hw : |asmW K K' β ν y R' - asmW K K' β ν y R| ≤ 3 * (R' - R) := by
    refine abs_sub_le_of_hasDerivAt_Ioo hRR.le (φ' := asmW' K K' β ν y)
      (fun t ht => (F.ode t (by linarith [ht.1])).2.2.1) (fun t ht => ?_)
    have h := G.hotW' t ht.1
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have : 3 / t ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hRR' : R' - R = (cutZ βh - cutZ β) / P := by
    obtain ⟨-, -, -, -, -, e2, -⟩ := F.recut_geom hd0 hd1
    field_simp; linarith
  have hRRP : R' - R ≤ 1 / (2 * P) := by
    rw [hRR', div_le_div_iff₀ hP (by positivity)]; nlinarith
  -- the exponent
  set D := (asmF K K' β ν y R' + asmW K K' β ν y R' - ws) / 2 - log y.1 with hD
  have hlam := F.hlam1
  have hlam0 : 0 < y.1 := by linarith [hlam.1]
  have hwR := F.hwR
  have hDb : |D| ≤ A + 1 / P := by
    have e : D = (asmF K K' β ν y R' - A + (asmW K K' β ν y R' - asmW K K' β ν y R)) / 2 := by
      rw [hD, hwR]; ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |asmF K K' β ν y R' - A| ≤ A := by
      rw [abs_le]; constructor <;> linarith
    have h2 := abs_add_le (asmF K K' β ν y R' - A) (asmW K K' β ν y R' - asmW K K' β ν y R)
    have h3 : 3 * (R' - R) ≤ 2 * (1 / P) := by
      have : 3 * (1 / (2 * P)) ≤ 2 * (1 / P) := by
        rw [show 3 * (1 / (2 * P)) = 3 / 2 * (1 / P) by field_simp]
        have : 0 ≤ 1 / P := by positivity
        linarith
      linarith
    have hA0 : 0 < A := F.hA.1
    have hP1 : 0 ≤ 1 / P := by positivity
    linarith
  have hlamE : rcLam K K' β βh ν y = y.1 * exp D := by
    show exp ((asmF K K' β ν y R' + asmW K K' β ν y R' - ws) / 2) = _
    have e : (asmF K K' β ν y R' + asmW K K' β ν y R' - ws) / 2 = log y.1 + D := by
      rw [hD]; ring
    rw [e, exp_add, exp_log hlam0]
  -- sizes
  have hAsm : A ≤ 6 / β ^ 3 := F.hA.2
  have hβ28 : (10 : ℝ) ^ 28 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
    linarith [F.hbig]
  have hZβ : cutZ β + 1 ≤ β := by
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [F.hbig]
  have hAZ : A * (cutZ β + 1) ≤ 1 / 1000 := by
    have h1 : A * (cutZ β + 1) ≤ 6 / β ^ 3 * β :=
      mul_le_mul hAsm hZβ (by linarith) (by positivity)
    have h2 : 6 / β ^ 3 * β = 6 / β ^ 2 := by field_simp
    have h3 : 6 / β ^ 2 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hZP : (cutZ β + 1) / P ≤ 1 / 50 := by
    rw [div_le_div_iff₀ hP (by norm_num)]; linarith
  have hD1 : |D| ≤ 1 := by
    have : 1 / P ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hP (by norm_num)]; linarith
    have : A ≤ 1 / 1000 := by
      have : A ≤ A * (cutZ β + 1) := le_mul_of_one_le_right F.hA.1.le (by linarith)
      linarith
    linarith
  have hexp := Real.abs_exp_sub_one_le hD1
  have hlam1 : |y.1 - 1| * (cutZ β + 1) ≤ 1 / 1000 := by
    have h := F.hlam
    have ht := F.eps_tiny
    have hε0 := F.hε0
    have : |y.1 - 1| * (cutZ β + 1) ≤ 40 * (10 ^ 25 * asmEps K K' β ν) * (cutZ β + 1) :=
      mul_le_mul_of_nonneg_right h (by linarith)
    nlinarith
  have hkey : |rcLam K K' β βh ν y - 1| ≤ |y.1 - 1| + 22 / 10 * (2 * |D|) := by
    rw [hlamE]
    have e : y.1 * exp D - 1 = (y.1 - 1) + y.1 * (exp D - 1) := by ring
    rw [e]
    have h1 := abs_add_le (y.1 - 1) (y.1 * (exp D - 1))
    have h2 : |y.1 * (exp D - 1)| ≤ 22 / 10 * (2 * |D|) := by
      rw [abs_mul, abs_of_pos hlam0]
      have : y.1 ≤ 22 / 10 := by linarith [hlam.2]
      nlinarith [abs_nonneg (exp D - 1)]
    linarith
  have hZh : cutZ βh ≤ cutZ β + 1 := by linarith
  have hZh0 : 0 ≤ cutZ βh := by linarith
  calc |rcLam K K' β βh ν y - 1| * cutZ βh
      ≤ (|y.1 - 1| + 22 / 10 * (2 * |D|)) * (cutZ β + 1) :=
        mul_le_mul hkey hZh hZh0 (by positivity)
    _ = |y.1 - 1| * (cutZ β + 1) + 44 / 10 * (|D| * (cutZ β + 1)) := by ring
    _ ≤ 1 / 1000 + 44 / 10 * ((A + 1 / P) * (cutZ β + 1)) := by
        have := mul_le_mul_of_nonneg_right hDb (by linarith : (0 : ℝ) ≤ cutZ β + 1)
        linarith
    _ = 1 / 1000 + 44 / 10 * (A * (cutZ β + 1) + (cutZ β + 1) / P) := by ring
    _ ≤ 1 / 10 := by linarith

end AsmFacts

/-- `ϑ(10) ≤ 1/10`. -/
lemma innerTheta_ten_le : innerTheta 10 ≤ 1 / 10 := by
  have h1 := innerTheta_le_two_exp (t := 10) (by norm_num)
  have hs := sqrt_two_le
  have hs0 : (0 : ℝ) < √2 := by positivity
  have h2 : (7 : ℝ) ≤ 10 / √2 := by rw [le_div_iff₀ hs0]; linarith
  have h3 : exp (-(10 / √2)) ≤ exp (-7) := exp_le_exp.mpr (by linarith)
  have h4 : (7 : ℝ) ^ 3 / (Nat.factorial 3) ≤ exp 7 := Real.pow_div_factorial_le_exp _ (by norm_num) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h4
  have h5 : exp (-7) * exp 7 = 1 := by rw [← exp_add]; simp
  have h6 := exp_pos (-7 : ℝ)
  nlinarith

/-- `ϑ(Z) ≤ 4/Z` for `Z > 0`. -/
lemma innerTheta_le_four_div {Z : ℝ} (hZ : 0 < Z) : innerTheta Z ≤ 4 / Z := by
  have h1 := innerTheta_le_two_exp hZ.le
  have hs := sqrt_two_le
  have hs0 : (0 : ℝ) < √2 := by positivity
  have h2 : Z / 2 ≤ Z / √2 := div_le_div_of_nonneg_left hZ.le hs0 (by linarith)
  have h3 : exp (-(Z / √2)) ≤ exp (-(Z / 2)) := exp_le_exp.mpr (by linarith)
  have h4 : 1 + Z / 2 ≤ exp (Z / 2) := by have := Real.add_one_le_exp (Z / 2); linarith
  have h5 : exp (-(Z / 2)) * exp (Z / 2) = 1 := by rw [← exp_add]; simp
  have h6 : exp (-(Z / 2)) ≤ 2 / Z := by
    rw [le_div_iff₀ hZ]
    have h7 := exp_pos (-(Z / 2))
    nlinarith
  calc innerTheta Z ≤ 2 * exp (-(Z / √2)) := h1
    _ ≤ 2 * (2 / Z) := by linarith
    _ = 4 / Z := by ring

namespace AsmFacts

variable {β βh ν : ℝ} {y : V5}

set_option maxHeartbeats 4000000 in
/-- **The recut shift** `ŝ = Ẑ - ϑ⁻¹(f(R̂))/λ̂` satisfies `|ŝ| ≤ 1/4`: on the extended hot interval
`f(R̂) = ϑ(Ẑ)(1 + O(Ω))` (`hot_rel`), so `ϑ⁻¹(f(R̂)) = Ẑ + O(Ω)`. -/
lemma recut_s (F : AsmFacts K K' β ν y) (G : RelFacts K K' β ν y)
    (hd0 : 0 < cutZ βh - cutZ β) (hd1 : cutZ βh - cutZ β ≤ 1 / 2) :
    |rcS K K' β βh ν y| ≤ 1 / 4 := by
  obtain ⟨-, -, hRR, hR2, -, eR, -, eζ, -, -⟩ := F.recut_geom hd0 hd1
  obtain ⟨hf0, hfA, hlamZ⟩ := F.recut_lam G hd0 hd1
  have hP := F.Pb_pos
  have hZ := F.Z_ge
  have hZh : 6 * 10 ^ 6 ≤ cutZ βh := by linarith
  -- the extended hot estimate at `R̂`
  have hΩ : 1000 * (1 : ℝ) ^ 2 * (10 ^ 29 * asmEps K K' β ν * cutZ β + 3 / Pstar y.2.2.2.1 +
      innerTheta (cutZ β) + y.2.2.2.1 / Pstar y.2.2.2.1) ≤ 3 / 1000 := by
    have h1 := F.eps_tiny.1
    have h2 : 3 / Pstar y.2.2.2.1 ≤ 3 / 10 ^ 30 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) F.Pb_huge
    have h3 : innerTheta (cutZ β) ≤ 1 / 10 ^ 6 := by
      have := innerTheta_le_four_div (by linarith : (0 : ℝ) < cutZ β)
      have : 4 / cutZ β ≤ 1 / 10 ^ 6 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have h4 : y.2.2.2.1 / Pstar y.2.2.2.1 ≤ 1 / 10 ^ 6 := by
      rw [div_le_div_iff₀ hP (by norm_num)]; have := F.a_le_Pb; linarith
    nlinarith
  have hrel := (F.hot_rel G (ξ := rcR βh y) (L := 1) hRR.le hR2 le_rfl (by linarith)
    (by linarith)).2.1
  rw [eζ] at hrel
  have hδ : |asmF K K' β ν y (rcR βh y) / innerTheta (cutZ βh) - 1| ≤ 3 / 1000 := by linarith
  -- the inverse of `ϑ`
  set t := thetaInv (asmF K K' β ν y (rcR βh y)) with ht
  have hθt : innerTheta t = asmF K K' β ν y (rcR βh y) := innerTheta_thetaInv hf0
  have hA10 : hotA β y.1 y.2.1 ≤ innerTheta 10 := by
    unfold hotA
    apply innerTheta_strictAnti.antitone
    have hlam := F.hlam1
    have hs := F.hs1
    nlinarith [hlam.1, hs.2]
  have ht10 : 10 ≤ t := by
    by_contra h
    push Not at h
    have := innerTheta_strictAnti h
    linarith
  have hlip := theta_log_lip innerTheta_ten_le ht10 (by linarith : (10 : ℝ) ≤ cutZ βh)
  have hlog : log (innerTheta t) - log (innerTheta (cutZ βh)) =
      log (asmF K K' β ν y (rcR βh y) / innerTheta (cutZ βh)) := by
    rw [hθt, Real.log_div hf0.ne' (innerTheta_pos _).ne']
  rw [hlog] at hlip
  have hl2 := abs_log_le_two_mul (show |asmF K K' β ν y (rcR βh y) / innerTheta (cutZ βh) - 1| ≤
    1 / 2 by linarith)
  have htZ : |t - cutZ βh| ≤ 12 / 1000 := by linarith
  -- assembling `ŝ`
  have hZ1 : 1 ≤ cutZ βh := by linarith
  have hlam1 : |rcLam K K' β βh ν y - 1| ≤ 1 / 10 := by
    have : |rcLam K K' β βh ν y - 1| ≤ |rcLam K K' β βh ν y - 1| * cutZ βh :=
      le_mul_of_one_le_right (abs_nonneg _) hZ1
    linarith
  have hlam0 : 9 / 10 ≤ rcLam K K' β βh ν y := by linarith [(abs_le.mp hlam1).1]
  have e : rcS K K' β βh ν y * rcLam K K' β βh ν y =
      (rcLam K K' β βh ν y - 1) * cutZ βh + (cutZ βh - t) := by
    unfold rcS
    rw [← ht]
    field_simp
    ring
  have h1 : |rcS K K' β βh ν y| * rcLam K K' β βh ν y ≤ 1 / 10 + 12 / 1000 := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < rcLam K K' β βh ν y), ← abs_mul, e]
    have h2 := abs_add_le ((rcLam K K' β βh ν y - 1) * cutZ βh) (cutZ βh - t)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < cutZ βh)] at h2
    rw [abs_sub_comm] at htZ
    linarith
  nlinarith [abs_nonneg (rcS K K' β βh ν y)]

/-- **The recut edge temperature** `θ̂ = w(ℓ̂)`: `θ̂ - θ̂_c ∈ [θ - θ_c, θ - θ_c + (Ẑ - Z) + 800βq]`,
so `|θ̂ - θ̂_c| ≤ 1` (`θ̂_c = w_*(a_c) - c₀ - Ẑ`), and `θ̂ ≤ θ + 800βq`. -/
lemma recut_theta (F : AsmFacts K K' β ν y)
    (hC : ColdRegionSol K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
      (cPiece K K' β ν y).1 (cPiece K K' β ν y).2.1 (cPiece K K' β ν y).2.2.1
      (cPiece K K' β ν y).2.2.2)
    (hθ : |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β))
    (hd0 : 0 < cutZ βh - cutZ β) (hd1 : cutZ βh - cutZ β ≤ 1 / 2) :
    |asmW K K' β ν y (rcEll βh y) - mThcF K K' β βh ν| ≤ 1 ∧
      |asmW K K' β ν y (rcEll βh y) - mThcF K K' β βh ν| ≤ cutZ βh - cutZ β + 1 / 50 ∧
      asmW K K' β ν y (rcEll βh y) ≤
        cutZ β * y.2.2.2.2 + 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) := by
  obtain ⟨hℓ0, hℓℓ, -, -, e1, -⟩ := F.recut_geom hd0 hd1
  obtain ⟨-, -, -, -, -, hcls, -⟩ := hC
  have hℓ' : ellC innerC0 β y.2.2.2.1 = aEll β y := rfl
  rw [hℓ'] at hcls
  have hmem : rcEll βh y ∈ Icc 0 (aEll β y) := ⟨hℓ0.le, hℓℓ.le⟩
  obtain ⟨c1, c2⟩ := hcls _ hmem
  have hw : asmW K K' β ν y (rcEll βh y) = (cPiece K K' β ν y).2.2.1 (rcEll βh y) :=
    (F.cold _ hmem).2.1
  have ha : (0 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
  have hd_nn := depth_nonneg ha hmem
  have hd_le := depth_le_of_le_one ha hℓ0.le hℓℓ.le F.hℓ1.le
  rw [Wd_one (by linarith [F.ha]), e1] at hd_le
  have hq := F.hq
  have hb := F.hβ
  have hβ28 : (10 : ℝ) ^ 28 ≤ β := by
    have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith [F.Z_ge])
    linarith [F.hbig]
  have hq8 : 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 1 / 100 := by
    have h1 : 800 * β * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) ≤ 800 * β * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : 800 * β * (10 ^ 4 / β ^ 6) = 8 * 10 ^ 6 / β ^ 5 := by field_simp; ring
    have h3 : 8 * 10 ^ 6 / β ^ 5 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (10 : ℝ) ^ 28 ≤ β ^ 5 := by
        calc (10 : ℝ) ^ 28 ≤ β := hβ28
          _ ≤ β ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hq' : exp (cutZ β * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2) =
      coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) := rfl
  rw [hq'] at c2
  have eT : mThcF K K' β βh ν = mThc K K' β ν - (cutZ βh - cutZ β) := by
    unfold mThcF mThc; ring
  have hε := F.eps_tiny.1
  have hθ' := abs_le.mp hθ
  rw [hw, eT]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · linarith

end AsmFacts

end ThermoBlowup
