import ThermoBlowup.ConvKernel
import ThermoBlowup.ConvSource
import ThermoBlowup.SupplAllPair
import Batteries.Tactic.OpenPrivate

/-!
# Frozen convolutions of prepared, burning, reaction and ordinary inputs along a slow path

* `SlowPath`: the path of `(allpairv4:speed)`; `Amplitude`: a positive amplitude with bounded logarithmic derivative;
* `FrozenMoments`: the moments of a frozen kernel on prepared, burning and ordinary sources of one profile;
* `FrozenBound`: the convolution bounds of the paper: Bochner integrability, all time weights, the separated part;
* `prep_conv`, `burn_conv`, `react_conv`, `ord_conv`: the bounds for the four kinds of inputs, for every kernel with
  `FrozenMoments`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Conv

open ThermoBlowup.Dyn ThermoBlowup.Actual

open private profEvalE_global_le from ThermoBlowup.DynVI_5

/-! ### Paths, amplitudes, kernels, bounds -/

/-- A path with the speed bound `(allpairv4:speed)`: locally absolutely continuous on the interval `I`, with values in
`[a₀, ∞)` and `|a'(t)| ≤ C_v a(t)^k P_*(a(t))^{-p}` for almost every `t`. -/
structure SlowPath (p k Cv a₀ : ℝ) (I : Set ℝ) (a : ℝ → ℝ) : Prop where
  conn : I.OrdConnected
  ac : ∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v
  low : ∀ t ∈ I, a₀ ≤ a t
  speed : ∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)

/-- A positive amplitude on `[a₀, ∞)` with `|∂_a log 𝒜| ≤ C_A`. -/
structure Amplitude (C_A a₀ : ℝ) (𝒜 : ℝ → ℝ) : Prop where
  pos : ∀ x, a₀ ≤ x → 0 < 𝒜 x
  logDeriv : ∀ x, a₀ ≤ x → ∃ d : ℝ, HasDerivWithinAt 𝒜 d (Ici a₀) x ∧ |d / 𝒜 x| ≤ C_A

lemma Amplitude.ratio {C_A a₀ : ℝ} {𝒜 : ℝ → ℝ} (h : Amplitude C_A a₀ 𝒜) {x y : ℝ} (hx : a₀ ≤ x) (hy : a₀ ≤ y) :
    𝒜 y ≤ Real.exp (C_A * |y - x|) * 𝒜 x := by
  choose! 𝒜' h1 using h.logDeriv
  obtain ⟨B, B', b1, b2, b3, b4⟩ := exists_amp_ext h.pos (fun x hx => (h1 x hx).1) fun x hx => (h1 x hx).2
  rw [← b4 x hx, ← b4 y hy]
  exact amplitude_ratio b1 b2 b3

/-- The constant of the endpoint velocity. -/
noncomputable def spC (p k Cv : ℝ) : ℝ := Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k

lemma spC_pos {p k Cv : ℝ} (hCv : 0 < Cv) : 0 < spC p k Cv := by unfold spC; positivity

lemma SlowPath.near {p k Cv a₀ : ℝ} {I : Set ℝ} {a : ℝ → ℝ} (h : SlowPath p k Cv a₀ I a) (hp : 0 < p) (hk : 0 ≤ k)
    (hCv : 0 < Cv) (ha₀ : 2 ≤ a₀) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hn : |a t - a s| ≤ 1) :
    |a t - a s| ≤ spC p k Cv * a s ^ k * Pstar (a s) ^ (-p) * |s - t| :=
  Wave2.modalpairv4_nearvelocity hp hk hCv ha₀ h.conn h.ac h.low h.speed hs ht hn

lemma SlowPath.cont {p k Cv a₀ : ℝ} {I : Set ℝ} {a : ℝ → ℝ} (h : SlowPath p k Cv a₀ I a) : ContinuousOn a I :=
  Wave2.continuousOn_of_ac_ordConnected h.ac

/-- **The moments of a frozen kernel** `K_s : 𝒳 → 𝒴` at one profile with parameter `A`: on prepared sources with the cut
`Kg`, on burning sources `C_b h`, and on ordinary sources, with all time weights `|τ|^q e^{cA|τ|}`. -/
structure FrozenMoments {A : ℝ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴] (H J Kg c : ℝ)
    (Cb : XSpace A →L[ℂ] X2Space A) (Np Nb No : ℕ → ℝ) (Ks : ℝ → X2Space A →L[ℂ] 𝒴) : Prop where
  meas : AEStronglyMeasurable Ks volume
  prep : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) *
      ‖(Ks τ).comp (BurnRows.embX A (Pstar A) H J Kg)‖) ∧
    ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖(Ks τ).comp (BurnRows.embX A (Pstar A) H J Kg)‖ ≤ Np q
  burn : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖(Ks τ).comp Cb‖) ∧
    ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖(Ks τ).comp Cb‖ ≤ Nb q
  ord : ∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖Ks τ‖) ∧
    ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖Ks τ‖ ≤ No q

/-- **The frozen convolution bounds** of the source `g(t)` for the kernel `K_s(s − t)`: the vector convolution is a Bochner
integral, and for all weights `|s − t|^q e^{σa_s|s−t|}`, `0 ≤ σ ≤ c_*`, the separated part `|a_t − a_s| > 1` is at most
`Far q` and the whole integral over `E` is at most `Tot q`. -/
def FrozenBound {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
    (Ks : ℝ → 𝒳 →L[ℂ] 𝒴) (g : ℝ → 𝒳) (a : ℝ → ℝ) (s : ℝ) (E : Set ℝ) (cs : ℝ) (Tot Far : ℕ → ℝ) : Prop :=
  IntegrableOn (fun t => Ks (s - t) (g t)) E ∧
  ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ cs →
    IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) E ∧
    (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|}, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) ≤ Far q ∧
    (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) ≤ Tot q

section FB

variable {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
  {Ks : ℝ → 𝒳 →L[ℂ] 𝒴} {g g' : ℝ → 𝒳} {a : ℝ → ℝ} {s : ℝ} {E : Set ℝ} {cs cs' : ℝ} {Tot Tot' Far Far' : ℕ → ℝ}

lemma FrozenBound.mono (h : FrozenBound Ks g a s E cs Tot Far) (hc : cs' ≤ cs) (hT : ∀ q, Tot q ≤ Tot' q)
    (hF : ∀ q, Far q ≤ Far' q) : FrozenBound Ks g a s E cs' Tot' Far' :=
  ⟨h.1, fun q σ h0 h1 => ⟨(h.2 q σ h0 (h1.trans hc)).1, (h.2 q σ h0 (h1.trans hc)).2.1.trans (hF q),
    (h.2 q σ h0 (h1.trans hc)).2.2.trans (hT q)⟩⟩

lemma FrozenBound.congr (h : FrozenBound Ks g a s E cs Tot Far) (hE : MeasurableSet E) (hg : ∀ t ∈ E, g t = g' t) :
    FrozenBound Ks g' a s E cs Tot Far := by
  have e1 : ∀ (q : ℕ) (σ : ℝ), EqOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖)
      (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g' t)‖) E := fun q σ t ht => by
    simp only [hg t ht]
  refine ⟨h.1.congr_fun (fun t ht => by simp only [hg t ht]) hE, fun q σ h0 h1 => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h.2 q σ h0 h1
  have h5 := h2.congr_fun (e1 q σ) hE
  refine ⟨h5, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) h3
    refine (integral_congr_ae ?_).symm
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_restrict_mem hE)] with t ht
    exact e1 q σ ht
  · exact (setIntegral_congr_fun hE (e1 q σ)).symm.le.trans h4

lemma FrozenBound.add (h : FrozenBound Ks g a s E cs Tot Far) (h' : FrozenBound Ks g' a s E cs Tot' Far') :
    FrozenBound Ks (fun t => g t + g' t) a s E cs (fun q => Tot q + Tot' q) (fun q => Far q + Far' q) := by
  have hv : (fun t => Ks (s - t) (g t + g' t)) = fun t => Ks (s - t) (g t) + Ks (s - t) (g' t) := by
    funext t; rw [map_add]
  have hI : IntegrableOn (fun t => Ks (s - t) (g t + g' t)) E := by rw [hv]; exact h.1.add h'.1
  refine ⟨hI, fun q σ h0 h1 => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h.2 q σ h0 h1
  obtain ⟨h2', h3', h4'⟩ := h'.2 q σ h0 h1
  have hle : ∀ t, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t + g' t)‖ ≤
      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖ +
        |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g' t)‖ := fun t => by
    rw [← mul_add, map_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have hw : AEStronglyMeasurable (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|)) (volume.restrict E) :=
    (by fun_prop : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * a s * |s - t|)).aestronglyMeasurable
  have hint : IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t + g' t)‖) E := by
    refine Integrable.mono' (h2.add h2') (hw.mul hI.aestronglyMeasurable.norm) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle t
  refine ⟨hint, ?_, ?_⟩
  · refine (integral_mono_ae (hint.mono_set inter_subset_left)
      ((h2.mono_set inter_subset_left).add (h2'.mono_set inter_subset_left)) (ae_of_all _ hle)).trans ?_
    rw [integral_add' (h2.mono_set inter_subset_left) (h2'.mono_set inter_subset_left)]
    exact add_le_add h3 h3'
  · refine (integral_mono_ae hint (h2.add h2') (ae_of_all _ hle)).trans ?_
    rw [integral_add' h2 h2']
    exact add_le_add h4 h4'

end FB

/-! ### The core estimate -/

/-- **The convolution estimate with an amplitude.** -/
theorem conv_core {p k Cv C_A c d D J : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hc : 0 < c)
    (hd : 0 ≤ d) (hD : 0 < D) (hJ : 0 < J) :
    ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ 𝒜 : ℝ → ℝ, Amplitude C_A a₀ 𝒜 →
      ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → MeasurableSet E → E ⊆ I → ∀ s ∈ I, ∀ A : ℝ, A = a s →
      ∀ {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
        (Ks : ℝ → 𝒳 →L[ℂ] 𝒴) (g : ℝ → 𝒳) (κ : ℝ → ℝ) (Nκ No : ℕ → ℝ) (i : ℕ) (Bn Bf : ℝ), 0 ≤ Bn → 0 ≤ Bf →
        AEStronglyMeasurable Ks volume → AEStronglyMeasurable g (volume.restrict E) → (∀ τ, 0 ≤ κ τ) →
        (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * κ τ) ∧
          ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * κ τ ≤ Nκ q) →
        (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖Ks τ‖) ∧
          ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖Ks τ‖ ≤ No q) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          ‖Ks (s - t) (g t)‖ ≤ Bn * (|s - t| ^ i * Real.exp (c / 2 * a s * |s - t|) * κ (s - t))) →
        (∀ t ∈ E, 1 < |a t - a s| →
          ‖g t‖ ≤ Bf * 𝒜 (a t) * (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t))) →
        FrozenBound Ks g a s E (c / 2) (fun q => Bn * Nκ (q + i) + Bf * 𝒜 (a s) * Pstar (a s) ^ (-J) * No q)
          (fun q => Bf * 𝒜 (a s) * Pstar (a s) ^ (-J) * No q) := by
  obtain ⟨a₁, ha₁, h⟩ := conv_main (D := D + C_A) hp hk hCv hc hd (by linarith) hJ
  refine ⟨max a₁ 100, le_max_right _ _, fun a₀ ha₀ 𝒜 h𝒜 I E a hpath hE hEI s hs A hA 𝒳 𝒴 _ _ _ _ Ks g κ Nκ No i Bn Bf hBn hBf
    hKm hgm hκ0 hκ hK hnear hfar => ?_⟩
  subst hA
  have h1 : a₁ ≤ a₀ := (le_max_left _ _).trans ha₀
  have h100 : 100 ≤ a₀ := (le_max_right _ _).trans ha₀
  have has := hpath.low s hs
  have hAs : 0 < 𝒜 (a s) := h𝒜.pos _ has
  have hP0 : 0 < Pstar (a s) := Pstar_pos (by linarith)
  have hfar' : ∀ t ∈ E, 1 < |a t - a s| →
      ‖g t‖ ≤ (Bf * 𝒜 (a s)) * (1 + max (a s) (a t)) ^ d * Real.exp ((D + C_A) * max (a s) (a t)) := fun t ht hsep => by
    have hat := hpath.low t (hEI ht)
    refine (hfar t ht hsep).trans ?_
    have h2 := h𝒜.ratio has hat
    have h3 : |a t - a s| ≤ max (a s) (a t) := by
      rw [abs_le]
      constructor
      · linarith [le_max_left (a s) (a t)]
      · linarith [le_max_right (a s) (a t)]
    have h4 : 𝒜 (a t) ≤ Real.exp (C_A * max (a s) (a t)) * 𝒜 (a s) :=
      h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h3 hCA)) hAs.le)
    have h5 : 0 ≤ (1 + max (a s) (a t)) ^ d :=
      Real.rpow_nonneg (by linarith [le_max_left (a s) (a t)]) _
    have h6 : Real.exp ((D + C_A) * max (a s) (a t)) = Real.exp (D * max (a s) (a t)) * Real.exp (C_A * max (a s) (a t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h6]
    calc Bf * 𝒜 (a t) * (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t))
        ≤ Bf * (Real.exp (C_A * max (a s) (a t)) * 𝒜 (a s)) * (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t)) := by
          gcongr
      _ = _ := by ring
  obtain ⟨h7, h8⟩ := h a₀ h1 I E hpath.conn hE hEI a hpath.ac hpath.low hpath.speed s hs Ks g κ i Bn (Bf * 𝒜 (a s)) hBn
    (by positivity) hKm hgm hκ0 (fun q => (hκ q).1) (fun q => (hK q).1) hnear hfar'
  refine ⟨h7, fun q σ h0 h1 => ?_⟩
  obtain ⟨h9, h10, h11⟩ := h8 q σ h0 h1
  have hc0 : 0 ≤ Bf * 𝒜 (a s) * Pstar (a s) ^ (-J) := by positivity
  refine ⟨h9, h10.trans (mul_le_mul_of_nonneg_left (hK q).2 hc0), h11.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hκ (q + i)).2 hBn) (mul_le_mul_of_nonneg_left (hK q).2 hc0)

/-! ### Elementary bounds -/

/-- `P_*(a) ≤ e^{2a}` for large `a`. -/
lemma Pstar_le_exp {a : ℝ} (ha : 100 ≤ a) : Pstar a ≤ Real.exp (2 * a) := by
  refine ((Pstar_scale (a := a) (by linarith)).2).trans ?_
  have h1 : 4 * √a ≤ Real.exp a := by
    have h2 : √a ≤ a := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have h3 := Real.quadratic_le_exp_of_nonneg (x := a) (by linarith)
    nlinarith
  calc 4 * √a * Real.exp (a / 2) ≤ Real.exp a * Real.exp a :=
        mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (2 * a) := by rw [← Real.exp_add]; congr 1; ring

/-- Powers of `P_*` at the smaller parameter. -/
lemma Pstar_rpow_le {x A B : ℝ} (hx : 100 ≤ x) (hxA : x ≤ A) (hB : 0 ≤ B) : Pstar x ^ B ≤ Real.exp (2 * B * A) := by
  have h1 : Pstar x ^ B ≤ Real.exp (2 * x) ^ B :=
    Real.rpow_le_rpow (Pstar_pos (by linarith)).le (Pstar_le_exp hx) hB
  rw [← Real.exp_mul] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  nlinarith [mul_nonneg hB (sub_nonneg.mpr hxA)]

/-- A polynomial times a negative power of `P_*` is eventually small. -/
lemma poly_Pstar_small {C r ε : ℝ} (n : ℕ) (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε) :
    ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a, a₁ ≤ a → C * (1 + a) ^ n * Pstar a ^ (-r) ≤ ε := by
  have h1 : Tendsto (fun x : ℝ => x ^ n * Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h2 : Tendsto (fun a : ℝ => r / 2 * (1 + a)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop (by positivity)
  have h3 := (h1.comp h2).const_mul (C * (2 / r) ^ n * Real.exp (r / 2))
  rw [mul_zero] at h3
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.mp (h3.eventually (ge_mem_nhds hε))
  refine ⟨max a₁ 100, le_max_right _ _, fun a ha => ?_⟩
  have h4 := ha₁ a ((le_max_left _ _).trans ha)
  have h100 : 100 ≤ a := (le_max_right _ _).trans ha
  refine le_trans ?_ h4
  simp only [Function.comp_apply]
  have h5 : Pstar a ^ (-r) ≤ Real.exp (-(r / 2 * a)) := by
    have h6 := (Pstar_scale (a := a) (by linarith)).1
    rw [one_mul] at h6
    have h7 : Pstar a ^ (-r) ≤ Real.exp (a / 2) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h6 (by linarith)
    rw [← Real.exp_mul] at h7
    refine h7.trans (le_of_eq ?_); congr 1; ring
  have h8 : C * (2 / r) ^ n * Real.exp (r / 2) * ((r / 2 * (1 + a)) ^ n * Real.exp (-(r / 2 * (1 + a)))) =
      C * (1 + a) ^ n * Real.exp (-(r / 2 * a)) := by
    have h9 : Real.exp (-(r / 2 * a)) = Real.exp (r / 2) * Real.exp (-(r / 2 * (1 + a))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h10 : (2 / r) ^ n * (r / 2 * (1 + a)) ^ n = (1 + a) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [h9, ← h10]; ring
  rw [h8]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- Scaling of the prepared class. -/
lemma PreparedBound.smul {a P c₀ H J K N r : ℝ} {gu gv : ℝ → ℝ} (hr : 0 ≤ r) (h : PreparedBound a P c₀ H J K N gu gv) :
    PreparedBound a P c₀ H J K (r * N) (fun x => r * gu x) (fun x => r * gv x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ∀ x, (r * gu x) ^ 2 + (r * gv x) ^ 2 = r ^ 2 * (gu x ^ 2 + gv x ^ 2) := fun x => by ring
  have e2 : ∀ y : ℝ, √(r ^ 2 * y) = r * √y := fun y => by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have e3 : (fun x => ((r * gu x) ^ 2 + (r * gv x) ^ 2) * gw a x) = fun x => r ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by
    funext x; rw [e1]; ring
  refine ⟨by rw [e3]; exact h1.const_mul _, ?_, fun x hx => ?_, fun x hx hc => ?_⟩
  · rw [e3, integral_const_mul, e2]
    calc √P * (r * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x)) =
        r * (√P * √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x)) := by ring
      _ ≤ r * N := mul_le_mul_of_nonneg_left h2 hr
  · rw [e1, e2]; exact mul_le_mul_of_nonneg_left (h3 x hx) hr
  · rw [abs_mul, abs_of_nonneg hr]
    calc P ^ H * ((1 + x) ^ (-J) * (r * |gu x|)) = r * (P ^ H * ((1 + x) ^ (-J) * |gu x|)) := by ring
      _ ≤ r * N := mul_le_mul_of_nonneg_left (h4 x hx hc) hr

/-- The polynomial factors of nearby parameters. -/
lemma one_add_pow_near {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |y - x| ≤ 1) (n : ℕ) :
    (1 + y) ^ n ≤ 2 ^ n * (1 + x) ^ n := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.mp h).2]) _

lemma rpow_le_one_add_pow {x k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) : x ^ k ≤ (1 + x) ^ ⌈k⌉₊ := by
  calc x ^ k ≤ (1 + x) ^ k := Real.rpow_le_rpow hx (by linarith) hk
    _ ≤ (1 + x) ^ ((⌈k⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil k)
    _ = _ := Real.rpow_natCast _ _

/-! ### The parameter along the path -/

/-- For large values of the parameter `a` the profile parameter is large, and it is the inverse function. -/
lemma beta_large {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (β₁ : ℝ) :
    ∃ A₁ : ℝ, 100 ≤ A₁ ∧ ContinuousOn (betaOfA canonK canonK' ν) (Ici A₁) ∧
      ∀ x, A₁ ≤ x → β₁ ≤ betaOfA canonK canonK' ν x ∧ refA ν (betaOfA canonK canonK' ν x) = x := by
  obtain ⟨βi, -, hmono, -, hleft, hright, hmono', hcont, -⟩ := betaOfA_family_props canonColdFamily hν1 hν2
  have hle : βi ≤ max βi β₁ := le_max_left _ _
  have h1 : refA ν βi ≤ refA ν (max βi β₁) := hmono.monotoneOn (mem_Ici.mpr le_rfl) hle hle
  refine ⟨max 100 (refA ν (max βi β₁)), le_max_left _ _,
    hcont.mono (Ici_subset_Ici.mpr (h1.trans (le_max_right _ _))), fun x hx => ?_⟩
  have h2 : refA ν (max βi β₁) ≤ x := (le_max_right _ _).trans hx
  refine ⟨?_, (hright x (h1.trans h2)).2⟩
  calc β₁ ≤ max βi β₁ := le_max_right _ _
    _ = betaOfA canonK canonK' ν (refA ν (max βi β₁)) := (hleft _ hle).symm
    _ ≤ betaOfA canonK canonK' ν x := hmono'.monotoneOn (show refA ν βi ≤ _ from h1) (show refA ν βi ≤ x from h1.trans h2) h2

/-- A measurable extension of the profile parameter along a path. -/
lemma beta_path {ν A₁ : ℝ} (hcont : ContinuousOn (betaOfA canonK canonK' ν) (Ici A₁)) {I E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ I) {a : ℝ → ℝ} (ha : ContinuousOn a I) (hlow : ∀ t ∈ I, A₁ ≤ a t) {b₀ : ℝ}
    (hb : ∀ x, A₁ ≤ x → b₀ ≤ betaOfA canonK canonK' ν x) :
    ∃ b : ℝ → ℝ, Measurable b ∧ (∀ t, b₀ ≤ b t) ∧ ∀ t ∈ E, b t = betaOfA canonK canonK' ν (a t) := by
  classical
  refine ⟨E.piecewise (fun t => betaOfA canonK canonK' ν (a t)) fun _ => b₀, ?_, fun t => ?_, fun t ht => ?_⟩
  · refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hE
    exact hcont.comp (ha.mono hEI) fun t ht => hlow t (hEI ht)
  · by_cases ht : t ∈ E
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]; exact hb _ (hlow t (hEI ht))
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
  · rw [Set.piecewise_eq_of_mem _ _ _ ht]

/-! ### Prepared inputs -/

/-- The class of a multiple. -/
lemma pairToX2_smul {A r : ℝ} {gu gv : ℝ → ℝ} (hu : MemLp (fun x => (gu x : ℂ)) 2 (ouMeasure A))
    (hv : MemLp (fun x => (gv x : ℂ)) 2 (ouMeasure A)) :
    pairToX2 A (fun x => r * gu x) (fun x => r * gv x) = (r : ℂ) • pairToX2 A gu gv := by
  have key : ∀ {f : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure A) →
      R10.toLpOU A (fun x => ((r * f x : ℝ) : ℂ)) = (r : ℂ) • R10.toLpOU A (fun x => (f x : ℂ)) := fun {f} hf => by
    have e1 : (fun x => ((r * f x : ℝ) : ℂ)) = (r : ℂ) • (fun x => (f x : ℂ)) := by funext x; simp
    have h1 : MemLp (fun x => ((r * f x : ℝ) : ℂ)) 2 (ouMeasure A) := by rw [e1]; exact hf.const_smul _
    rw [R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp h1]
    refine Lp.ext ?_
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp h1, Lp.coeFn_smul (r : ℂ) (hf.toLp _), MeasureTheory.MemLp.coeFn_toLp hf]
      with x h2 h3 h4
    rw [h2, h3, Pi.smul_apply, h4, smul_eq_mul, Complex.ofReal_mul]
  exact Prod.ext (key hu) (key hv)

/-- **Frozen convolutions of prepared inputs** with a scalar factor `φ(t)` that is at most `|a_t − a_s|^i` at nearby
parameters. -/
theorem prep_conv {p k Cv C_A c B K₀ H J Kin Kout : ℝ} {m n₀ i : ℕ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv)
    (hCA : 0 ≤ C_A) (hc : 0 < c) (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) (hH : 0 < H) (hJ : 0 ≤ J) (hKin : 0 < Kin)
    (hKout : 8 * (Kin + |innerC0| + 1) ≤ Kout) :
    ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ 𝒜 : ℝ → ℝ,
      Amplitude C_A a₀ 𝒜 → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → MeasurableSet E → E ⊆ I → ∀ s ∈ I,
      ∀ (φ : ℝ → ℝ) (Gu Gv : ℝ → ℝ → ℝ), AEStronglyMeasurable φ (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → |φ t| ≤ |a t - a s| ^ i) → (∀ t ∈ E, |φ t| ≤ (1 + max (a s) (a t)) ^ i) →
        Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
        (∀ t ∈ E, PreparedBound (a t) (Pstar (a t)) innerC0 H J Kin (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) (Gu t) (Gv t)) →
        (∀ t ∈ E, ∀ x, 0 ≤ x → |Gu t x| + |Gv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) →
      ∀ A : ℝ, A = a s → ∀ {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴] (Ks : ℝ → X2Space A →L[ℂ] 𝒴)
        (Cb : XSpace A →L[ℂ] X2Space A) (Np Nb No : ℕ → ℝ), FrozenMoments H J Kout c Cb Np Nb No Ks →
        FrozenBound Ks (fun t => (φ t : ℂ) • pairToX2 A (Gu t) (Gv t)) a s E (c / 2)
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * ((Pstar (a s) ^ (-p)) ^ i * Np (q + i) + Pstar (a s) ^ (-J') * No q))
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-J') * No q)) := by
  obtain ⟨C₁, n₁, hC₁, hnear⟩ := prep_near (H := H) (J := J) (m := m) (n₀ := n₀) hH.le hKin hKout hB hK₀
  have hKout0 : 0 < Kout := by nlinarith [abs_nonneg innerC0]
  obtain ⟨A₀, hA₀, hop⟩ := op_prep hH hJ hKout0
  obtain ⟨Cm, hCm, hEnv⟩ := ord_env m
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = spC p k Cv ^ i * Real.exp C_A * ((2 + 2 ^ J) * (4 * C₁)) + Cm * K₀ + 1 := ⟨_, rfl⟩
  have h2J : (0 : ℝ) < 2 + 2 ^ J := by have := Real.rpow_pos_of_pos (two_pos (α := ℝ)) J; linarith
  have hsp := spC_pos (p := p) (k := k) hCv
  have hT1 : 0 ≤ spC p k Cv ^ i * Real.exp C_A * ((2 + 2 ^ J) * (4 * C₁)) := by positivity
  have hT2 : 0 ≤ Cm * K₀ := by positivity
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, n₁ + ⌈k⌉₊ * i, hC0, fun J' hJ' => ?_⟩
  obtain ⟨a₁, ha₁, hcore⟩ := conv_core (d := ((n₀ + i : ℕ) : ℝ)) (D := 2 * B + 1) hp hk hCv hCA hc (Nat.cast_nonneg _)
    (by linarith) hJ'
  refine ⟨max a₁ A₀, ha₁.trans (le_max_left _ _), fun a₀ ha₀ 𝒜 h𝒜 I E a hpath hE hEI s hs φ Gu Gv hφm hφn hφf hGu hGv hpb henv
    A hA 𝒴 _ _ Ks Cb Np Nb No hK => ?_⟩
  subst hA
  have h1 : a₁ ≤ a₀ := (le_max_left _ _).trans ha₀
  have h2 : A₀ ≤ a₀ := (le_max_right _ _).trans ha₀
  have hlow100 : ∀ t ∈ I, 100 ≤ a t := fun t ht => (hA₀.trans h2).trans (hpath.low t ht)
  have has100 := hlow100 s hs
  have hAs : 0 < 𝒜 (a s) := h𝒜.pos _ (hpath.low s hs)
  have hP0 : 0 < Pstar (a s) := Pstar_pos (by linarith)
  have hAt : ∀ t ∈ E, 0 < 𝒜 (a t) := fun t ht => h𝒜.pos _ (hpath.low t (hEI ht))
  have hgm : ∀ t, Measurable (Gu t) := fun t => hGu.comp measurable_prodMk_left
  have hgm' : ∀ t, Measurable (Gv t) := fun t => hGv.comp measurable_prodMk_left
  have hord : ∀ t ∈ E, IntegrableOn (fun x => Gu t x ^ 2 * gw (a s) x) (Ioi 0) ∧
      IntegrableOn (fun x => Gv t x ^ 2 * gw (a s) x) (Ioi 0) ∧
      ‖pairToX2 (a s) (Gu t) (Gv t)‖ ≤ Cm * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B) := fun t ht => by
    have h3 := hlow100 t (hEI ht)
    have h4 := hAt t ht
    have h5 : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    have h6 : 0 ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B := by positivity
    exact hEnv (by linarith) h6 (hgm t) (hgm' t) (henv t ht)
  have hmeas : AEStronglyMeasurable (fun t => (φ t : ℂ) • pairToX2 (a s) (Gu t) (Gv t)) (volume.restrict E) := by
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hφm).smul (aesm_pair (by linarith) hE ?_ ?_
      (fun t ht => (hord t ht).1) fun t ht => (hord t ht).2.1)
    · exact hGu.indicator (hE.prod measurableSet_Ioi)
    · exact hGv.indicator (hE.prod measurableSet_Ioi)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + a s) ^ (n₁ + ⌈k⌉₊ * i) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (by linarith)
  obtain ⟨Pp, hPp⟩ : ∃ Pp : ℝ, Pp = (Pstar (a s) ^ (-p)) ^ i := ⟨_, rfl⟩
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℝ, Bn = spC p k Cv ^ i * Real.exp C_A * ((2 + 2 ^ J) * (4 * C₁)) * X * 𝒜 (a s) * Pp := ⟨_, rfl⟩
  have hBn0 : 0 ≤ Bn := by rw [hBn]; positivity
  have hmain := hcore a₀ h1 𝒜 h𝒜 I E a hpath hE hEI s hs (a s) rfl Ks
    (fun t => (φ t : ℂ) • pairToX2 (a s) (Gu t) (Gv t)) (fun τ => ‖(Ks τ).comp (BurnRows.embX (a s) (Pstar (a s)) H J Kout)‖)
    Np No i Bn (Cm * K₀) hBn0 (by positivity) hK.meas hmeas (fun τ => norm_nonneg _) hK.prep hK.ord ?_ ?_
  · refine hmain.mono le_rfl (fun q => ?_) fun q => ?_
    · have hNp : 0 ≤ Np (q + i) := (integral_nonneg fun τ => by positivity).trans (hK.prep (q + i)).2
      have hNo : 0 ≤ No q := (integral_nonneg fun τ => by positivity).trans (hK.ord q).2
      have e1 : 0 ≤ Pstar (a s) ^ (-J') * No q := by positivity
      rw [← hPp, ← hX, hBn, mul_add]
      refine add_le_add ?_ ?_
      · calc spC p k Cv ^ i * Real.exp C_A * ((2 + 2 ^ J) * (4 * C₁)) * X * 𝒜 (a s) * Pp * Np (q + i)
            = spC p k Cv ^ i * Real.exp C_A * ((2 + 2 ^ J) * (4 * C₁)) * (X * 𝒜 (a s) * (Pp * Np (q + i))) := by ring
          _ ≤ C * (X * 𝒜 (a s) * (Pp * Np (q + i))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hC]; linarith
          _ = _ := by ring
      · calc Cm * K₀ * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q = Cm * K₀ * (1 * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by ring
          _ ≤ C * (X * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)) (by positivity) hC0.le
              rw [hC]; linarith
          _ = _ := by ring
    · have hNo : 0 ≤ No q := (integral_nonneg fun τ => by positivity).trans (hK.ord q).2
      have e1 : 0 ≤ Pstar (a s) ^ (-J') * No q := by positivity
      rw [← hX]
      calc Cm * K₀ * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q = Cm * K₀ * (1 * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by ring
        _ ≤ C * (X * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)) (by positivity) hC0.le
            rw [hC]; linarith
        _ = _ := by ring
  · -- nearby parameters
    intro t ht hd
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    obtain ⟨ku, hku⟩ : ∃ ku : ℝ → ℝ, ku = fun x => (𝒜 (a t))⁻¹ * Gu t x := ⟨_, rfl⟩
    obtain ⟨kv, hkv⟩ : ∃ kv : ℝ → ℝ, kv = fun x => (𝒜 (a t))⁻¹ * Gv t x := ⟨_, rfl⟩
    have hkum : Measurable ku := by rw [hku]; exact (hgm t).const_mul _
    have hkvm : Measurable kv := by rw [hkv]; exact (hgm' t).const_mul _
    have hpb' : PreparedBound (a t) (Pstar (a t)) innerC0 H J Kin (K₀ * (1 + a t) ^ n₀) ku kv := by
      have h3 := PreparedBound.smul (inv_nonneg.mpr hA0.le) (hpb t ht)
      rw [show (𝒜 (a t))⁻¹ * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) = K₀ * (1 + a t) ^ n₀ by field_simp] at h3
      rw [hku, hkv]; exact h3
    have henv' : ∀ x, 0 ≤ x → |ku x| + |kv x| ≤ K₀ * (1 + a t) ^ n₀ * Pstar (a t) ^ B * (1 + x) ^ m := fun x hx => by
      have h3 := mul_le_mul_of_nonneg_left (henv t ht x hx) (inv_nonneg.mpr hA0.le)
      rw [show (𝒜 (a t))⁻¹ * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) =
        K₀ * (1 + a t) ^ n₀ * Pstar (a t) ^ B * (1 + x) ^ m by field_simp] at h3
      rw [hku, hkv]; dsimp only
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hA0), ← mul_add]; exact h3
    have hps := hnear has100 hat hd hkum hkvm hpb' henv'
    have h4 := hop (h2.trans (hpath.low s hs)) (Ks (s - t)) (by positivity : 0 ≤ C₁ * (1 + a s) ^ n₁) hkum hkvm hps
    have e2 : pairToX2 (a s) (Gu t) (Gv t) = (𝒜 (a t) : ℂ) • pairToX2 (a s) ku kv := by
      obtain ⟨iu, iv, -⟩ := hord t ht
      have m1 : IntegrableOn (fun x => ku x ^ 2 * gw (a s) x) (Ioi 0) := by
        rw [hku]
        have : (fun x => ((𝒜 (a t))⁻¹ * Gu t x) ^ 2 * gw (a s) x) = fun x => ((𝒜 (a t))⁻¹) ^ 2 * (Gu t x ^ 2 * gw (a s) x) := by
          funext x; ring
        rw [this]; exact iu.const_mul _
      have m2 : IntegrableOn (fun x => kv x ^ 2 * gw (a s) x) (Ioi 0) := by
        rw [hkv]
        have : (fun x => ((𝒜 (a t))⁻¹ * Gv t x) ^ 2 * gw (a s) x) = fun x => ((𝒜 (a t))⁻¹) ^ 2 * (Gv t x ^ 2 * gw (a s) x) := by
          funext x; ring
        rw [this]; exact iv.const_mul _
      rw [← pairToX2_smul (memLp_of_sq hkum m1) (memLp_of_sq hkvm m2), hku, hkv]
      congr 1 <;> · funext x; field_simp
    rw [e2, map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hA0]
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖(Ks (s - t)).comp (BurnRows.embX (a s) (Pstar (a s)) H J Kout)‖ := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
    rw [← hκ] at h4 ⊢
    have hφ1 : |φ t| ≤ spC p k Cv ^ i * (1 + a s) ^ (⌈k⌉₊ * i) * Pp * |s - t| ^ i := by
      refine (hφn t ht hd).trans ?_
      have h5 := hpath.near hp hk hCv (by linarith [hA₀.trans h2]) hs (hEI ht) hd
      have h6 : |a t - a s| ≤ spC p k Cv * (1 + a s) ^ ⌈k⌉₊ * Pstar (a s) ^ (-p) * |s - t| := by
        refine h5.trans ?_
        have := rpow_le_one_add_pow (x := a s) (by linarith) hk
        gcongr
      calc |a t - a s| ^ i ≤ (spC p k Cv * (1 + a s) ^ ⌈k⌉₊ * Pstar (a s) ^ (-p) * |s - t|) ^ i :=
            pow_le_pow_left₀ (abs_nonneg _) h6 i
        _ = _ := by rw [hPp, mul_pow, mul_pow, mul_pow, ← pow_mul]
    have hrat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) := by
      refine (h𝒜.ratio (hpath.low s hs) (hpath.low t (hEI ht))).trans (mul_le_mul_of_nonneg_right ?_ hAs.le)
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hexp1 : 1 ≤ Real.exp (c / 2 * a s * |s - t|) := Real.one_le_exp (by positivity)
    have hXe : X = (1 + a s) ^ n₁ * (1 + a s) ^ (⌈k⌉₊ * i) := by rw [hX, pow_add]
    calc |φ t| * (𝒜 (a t) * ‖(Ks (s - t)) (pairToX2 (a s) ku kv)‖)
        ≤ (spC p k Cv ^ i * (1 + a s) ^ (⌈k⌉₊ * i) * Pp * |s - t| ^ i) *
            ((Real.exp C_A * 𝒜 (a s)) * (κ * ((2 + 2 ^ J) * (4 * (C₁ * (1 + a s) ^ n₁))))) := by
          gcongr
      _ = Bn * (|s - t| ^ i * 1 * κ) := by rw [hBn, hXe]; ring
      _ ≤ Bn * (|s - t| ^ i * Real.exp (c / 2 * a s * |s - t|) * κ) := by gcongr
  · -- separated parameters
    intro t ht hsep
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (a s) (a t) := ⟨_, rfl⟩
    rw [← hM]
    have h3 : a t ≤ M := by rw [hM]; exact le_max_right _ _
    have h4 : Pstar (a t) ^ B ≤ Real.exp ((2 * B + 1) * M) :=
      (Pstar_rpow_le hat h3 hB).trans (Real.exp_le_exp.mpr (by nlinarith))
    have h5 := (hord t ht).2.2
    have h6 := hφf t ht
    rw [← hM] at h6
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast, pow_add]
    have h7 : (1 + a t) ^ n₀ ≤ (1 + M) ^ n₀ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hM1 : 0 ≤ 1 + M := by linarith
    have hPt : 0 < Pstar (a t) := Pstar_pos (by linarith)
    calc |φ t| * ‖pairToX2 (a s) (Gu t) (Gv t)‖
        ≤ (1 + M) ^ i * (Cm * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B)) := by gcongr
      _ ≤ (1 + M) ^ i * (Cm * (K₀ * (1 + M) ^ n₀ * 𝒜 (a t) * Real.exp ((2 * B + 1) * M))) := by gcongr
      _ = _ := by ring

/-- **The growth factor of a nearby transfer** `e^{NP_s|a_t − a_s|}` uses an arbitrarily small part of the exponential
margin `e^{ca_s|s−t|}`, since `p > 1`. -/
lemma exp_absorb {p k Cv c C₂ : ℝ} (n₂ : ℕ) (hp : 1 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hc : 0 < c) (hC₂ : 0 ≤ C₂) :
    ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ (I : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → ∀ s ∈ I, ∀ t ∈ I,
      |a t - a s| ≤ 1 →
      Real.exp (C₂ * (1 + a s) ^ n₂ * Pstar (a s) * |a t - a s|) ≤ Real.exp (c / 2 * a s * |s - t|) := by
  have hsp := spC_pos (p := p) (k := k) hCv
  obtain ⟨A₂, hA₂, hsmall⟩ := poly_Pstar_small (C := C₂ * spC p k Cv) (r := p - 1) (ε := c / 2) (n₂ + ⌈k⌉₊) (by positivity)
    (by linarith) (by linarith)
  refine ⟨A₂, hA₂, fun a₀ ha₀ I a hpath s hs t ht hd => Real.exp_le_exp.mpr ?_⟩
  have has : 100 ≤ a s := (hA₂.trans ha₀).trans (hpath.low s hs)
  have hP0 : 0 < Pstar (a s) := Pstar_pos (by linarith)
  have h5 := hpath.near (by linarith) hk hCv (by linarith) hs ht hd
  have h6 := hsmall (a s) (ha₀.trans (hpath.low s hs))
  have h7 := rpow_le_one_add_pow (x := a s) (by linarith) hk
  have h8 : Pstar (a s) * Pstar (a s) ^ (-p) = Pstar (a s) ^ (-(p - 1)) := by
    rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hP0, Real.rpow_one]
  have h9 : 0 ≤ Pstar (a s) ^ (-(p - 1)) := Real.rpow_nonneg hP0.le _
  calc C₂ * (1 + a s) ^ n₂ * Pstar (a s) * |a t - a s|
      ≤ C₂ * (1 + a s) ^ n₂ * Pstar (a s) * (spC p k Cv * a s ^ k * Pstar (a s) ^ (-p) * |s - t|) := by gcongr
    _ = C₂ * spC p k Cv * (1 + a s) ^ n₂ * a s ^ k * (Pstar (a s) * Pstar (a s) ^ (-p)) * |s - t| := by ring
    _ ≤ C₂ * spC p k Cv * (1 + a s) ^ n₂ * (1 + a s) ^ ⌈k⌉₊ * (Pstar (a s) * Pstar (a s) ^ (-p)) * |s - t| := by gcongr
    _ = (C₂ * spC p k Cv * (1 + a s) ^ (n₂ + ⌈k⌉₊) * Pstar (a s) ^ (-(p - 1))) * |s - t| := by rw [h8, pow_add]; ring
    _ ≤ c / 2 * |s - t| := mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
    _ ≤ c / 2 * a s * |s - t| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact le_mul_of_one_le_right (by linarith) (by linarith)

/-! ### Burning inputs -/

/-- The burning column `C_{r,t}h = (−1, L)ᵀ√E_t h`, `L = ν⁻¹`, at the parameter `b = a_t`, in the space of the parameter `A`. -/
noncomputable def burnCol (ν b A : ℝ) (h : ℝ → ℝ) : X2Space A :=
  pairToX2 A (fun x => -(√(profEvalE ν (betaOfA canonK canonK' ν b) x) * h x))
    (fun x => ν⁻¹ * (√(profEvalE ν (betaOfA canonK canonK' ν b) x) * h x))

set_option maxHeartbeats 1000000 in
/-- **Frozen convolutions of burning inputs** `C_{r,t}h_t`. -/
theorem burn_conv {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {p k Cv C_A c B K₀ : ℝ} {m n₀ : ℕ} (hp : 1 < p) (hk : 0 ≤ k)
    (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hc : 0 < c) (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) :
    ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ 𝒜 : ℝ → ℝ,
      Amplitude C_A a₀ 𝒜 → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → MeasurableSet E → E ⊆ I → ∀ s ∈ I,
      ∀ h : ℝ → ℝ → ℝ, Measurable (Function.uncurry h) →
        (∀ t ∈ E, xNorm (a t) (h t) ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) →
        (∀ t ∈ E, ∀ x, 0 ≤ x → |h t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) →
      ∀ {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
        (Ks : ℝ → X2Space (refA ν (betaOfA canonK canonK' ν (a s))) →L[ℂ] 𝒴) (H J Kg : ℝ) (Np Nb No : ℕ → ℝ),
        FrozenMoments H J Kg c (burnOp canonK canonK' ν (betaOfA canonK canonK' ν (a s))) Np Nb No Ks →
        FrozenBound Ks (fun t => burnCol ν (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (h t)) a s E (c / 2)
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * (Nb q + Pstar (a s) ^ (-J') * No q))
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-J') * No q)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hνi0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  obtain ⟨C₁, n₁, β₁, hC₁, hnear⟩ := burn_near hν1 hν2 (m := m) (n₀ := n₀) hB hK₀
  obtain ⟨βEg, -, hEg⟩ := profEvalE_global_le
  obtain ⟨βAs, hjm⟩ := prof_joint_meas hν
  obtain ⟨βsm, -, hsm⟩ := continuous_profEvalE
  obtain ⟨A₁, hA₁, hbc, hbl⟩ := beta_large hν1 hν2.le (max (max β₁ βEg) (max βAs βsm))
  obtain ⟨Cm, hCm, hEnv⟩ := ord_env m
  obtain ⟨A₂, hA₂, habs⟩ := exp_absorb (C₂ := 700) 0 hp hk hCv hc (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.exp C_A * C₁ + Cm * (3 * K₀) + 1 := ⟨_, rfl⟩
  have hT1 : 0 ≤ Real.exp C_A * C₁ := by positivity
  have hT2 : 0 ≤ Cm * (3 * K₀) := by positivity
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, n₁, hC0, fun J' hJ' => ?_⟩
  obtain ⟨a₁, ha₁, hcore⟩ := conv_core (d := ((n₀ : ℕ) : ℝ)) (D := 2 * B + 1) (by linarith : 0 < p) hk hCv hCA hc
    (Nat.cast_nonneg _) (by linarith) hJ'
  refine ⟨max a₁ (max A₁ A₂), ha₁.trans (le_max_left _ _), fun a₀ ha₀ 𝒜 h𝒜 I E a hpath hE hEI s hs h hhm hhx henv
    𝒴 _ _ Ks H J Kg Np Nb No hK => ?_⟩
  have h1 : a₁ ≤ a₀ := (le_max_left _ _).trans ha₀
  have h2 : A₁ ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha₀
  have h3 : A₂ ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha₀
  have hlow1 : ∀ t ∈ I, A₁ ≤ a t := fun t ht => h2.trans (hpath.low t ht)
  have hlow100 : ∀ t ∈ I, 100 ≤ a t := fun t ht => hA₁.trans (hlow1 t ht)
  obtain ⟨βt, hβt⟩ : ∃ βt : ℝ → ℝ, βt = fun t => betaOfA canonK canonK' ν (a t) := ⟨_, rfl⟩
  have hβ : ∀ t ∈ I, β₁ ≤ βt t ∧ βEg ≤ βt t ∧ βAs ≤ βt t ∧ βsm ≤ βt t ∧ refA ν (βt t) = a t := fun t ht => by
    obtain ⟨g1, g2⟩ := hbl (a t) (hlow1 t ht)
    rw [hβt]
    simp only [max_le_iff] at g1
    exact ⟨g1.1.1, g1.1.2, g1.2.1, g1.2.2, g2⟩
  have hβs' : betaOfA canonK canonK' ν (a s) = βt s := by rw [hβt]
  have hcol : ∀ t, burnCol ν (a t) (refA ν (βt s)) (h t) = pairToX2 (refA ν (βt s))
      (fun x => -(√(profEvalE ν (βt t) x) * h t x)) (fun x => ν⁻¹ * (√(profEvalE ν (βt t) x) * h t x)) := fun t => by
    rw [hβt]; rfl
  revert Ks
  rw [hβs']
  intro Ks hK
  obtain ⟨hs1, hs2, hs3, hs4, hsA⟩ := hβ s hs
  have has100 := hlow100 s hs
  have hAs : 0 < 𝒜 (a s) := h𝒜.pos _ (hpath.low s hs)
  have hP0 : 0 < Pstar (a s) := Pstar_pos (by linarith)
  have hAt : ∀ t ∈ E, 0 < 𝒜 (a t) := fun t ht => h𝒜.pos _ (hpath.low t (hEI ht))
  have hhm' : ∀ t, Measurable (h t) := fun t => hhm.comp measurable_prodMk_left
  -- the ordinary bound
  have hrm : ∀ t ∈ E, Measurable fun x => √(profEvalE ν (βt t) x) * h t x := fun t ht =>
    ((Real.continuous_sqrt.comp (hsm ν hν _ (hβ t (hEI ht)).2.2.2.1).1).measurable).mul (hhm' t)
  have hord : ∀ t ∈ E, IntegrableOn (fun x => (-(√(profEvalE ν (βt t) x) * h t x)) ^ 2 * gw (refA ν (βt s)) x) (Ioi 0) ∧
      IntegrableOn (fun x => (ν⁻¹ * (√(profEvalE ν (βt t) x) * h t x)) ^ 2 * gw (refA ν (βt s)) x) (Ioi 0) ∧
      ‖pairToX2 (refA ν (βt s)) (fun x => -(√(profEvalE ν (βt t) x) * h t x)) (fun x => ν⁻¹ * (√(profEvalE ν (βt t) x) * h t x))‖ ≤
        Cm * (3 * Real.exp (a t) * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B)) := fun t ht => by
    have g3 := hlow100 t (hEI ht)
    have g4 := hAt t ht
    have g5 : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    obtain ⟨-, k2, -, -, k5⟩ := hβ t (hEI ht)
    refine hEnv (by rw [hsA]; linarith) (by positivity) (hrm t ht).neg ((hrm t ht).const_mul _) fun x hx => ?_
    have g6 : √(profEvalE ν (βt t) x) ≤ Real.exp (a t) := by
      have g7 := Real.sqrt_le_sqrt (hEg ν hν _ k2 x hx)
      rwa [← Real.exp_half, k5, show 2 * a t / 2 = a t by ring] at g7
    have g8 : |√(profEvalE ν (βt t) x) * h t x| ≤
        Real.exp (a t) * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul g6 (henv t ht x hx) (abs_nonneg _) (Real.exp_pos _).le
    have g9 := abs_nonneg (√(profEvalE ν (βt t) x) * h t x)
    have g10 : |ν⁻¹ * (√(profEvalE ν (βt t) x) * h t x)| = ν⁻¹ * |√(profEvalE ν (βt t) x) * h t x| := by
      rw [abs_mul ν⁻¹, abs_of_pos hνi0]
    rw [abs_neg, g10]
    calc |√(profEvalE ν (βt t) x) * h t x| + ν⁻¹ * |√(profEvalE ν (βt t) x) * h t x|
        ≤ 3 * |√(profEvalE ν (βt t) x) * h t x| := by nlinarith
      _ ≤ 3 * (Real.exp (a t) * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m)) := by linarith
      _ = _ := by ring
  -- measurability
  have hmeas : AEStronglyMeasurable (fun t => burnCol ν (a t) (refA ν (βt s)) (h t)) (volume.restrict E) := by
    simp_rw [hcol]
    obtain ⟨b, hb1, hb2, hb3⟩ := beta_path hbc hE hEI hpath.cont hlow1 (b₀ := βAs) fun x hx => by
      have := (hbl x hx).1
      simp only [max_le_iff] at this
      exact this.2.1
    have hj := (hjm hb1 hb2).2
    have hb3' : ∀ t ∈ E, b t = βt t := fun t ht => by rw [hb3 t ht, hβt]
    have hbase : Measurable fun q : ℝ × ℝ => √((Ioi (0 : ℝ)).indicator (profEvalE ν (b q.1)) q.2) * h q.1 q.2 :=
      hj.sqrt.mul hhm
    have hind : ∀ r : ℝ, (E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => r * (√(profEvalE ν (βt t) x) * h t x)) =
        (E ×ˢ Ioi (0 : ℝ)).indicator
          (fun q : ℝ × ℝ => r * (√((Ioi (0 : ℝ)).indicator (profEvalE ν (b q.1)) q.2) * h q.1 q.2)) := fun r => by
      refine Set.indicator_congr ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      simp only [Function.uncurry_apply_pair]
      rw [Set.indicator_of_mem hx, hb3' t ht]
    have hr1 : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => -(√(profEvalE ν (βt t) x) * h t x))) := by
      have e1 := hind (-1)
      simp only [neg_one_mul] at e1
      rw [e1]
      exact hbase.neg.indicator (hE.prod measurableSet_Ioi)
    have hr2 : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator
        (Function.uncurry fun t x => ν⁻¹ * (√(profEvalE ν (βt t) x) * h t x))) := by
      rw [hind]; exact (hbase.const_mul _).indicator (hE.prod measurableSet_Ioi)
    exact aesm_pair (by rw [hsA]; linarith) hE hr1 hr2 (fun t ht => (hord t ht).1) fun t ht => (hord t ht).2.1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + a s) ^ n₁ := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (by linarith)
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℝ, Bn = Real.exp C_A * C₁ * X * 𝒜 (a s) := ⟨_, rfl⟩
  have hBn0 : 0 ≤ Bn := by rw [hBn]; positivity
  have hmain := hcore a₀ h1 𝒜 h𝒜 I E a hpath hE hEI s hs (refA ν (βt s)) hsA Ks
    (fun t => burnCol ν (a t) (refA ν (βt s)) (h t)) (fun τ => ‖(Ks τ).comp (burnOp canonK canonK' ν (βt s))‖)
    Nb No 0 Bn (Cm * (3 * K₀)) hBn0 (by positivity) hK.meas hmeas (fun τ => norm_nonneg _) hK.burn hK.ord ?_ ?_
  · refine hmain.mono le_rfl (fun q => ?_) fun q => ?_
    · have hNb : 0 ≤ Nb q := (integral_nonneg fun τ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hK.burn q).2
      have hNo : 0 ≤ No q := (integral_nonneg fun τ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hK.ord q).2
      have e1 : 0 ≤ Pstar (a s) ^ (-J') * No q := by positivity
      rw [← hX, hBn, mul_add, add_zero]
      refine add_le_add ?_ ?_
      · calc Real.exp C_A * C₁ * X * 𝒜 (a s) * Nb q = Real.exp C_A * C₁ * (X * 𝒜 (a s) * Nb q) := by ring
          _ ≤ C * (X * 𝒜 (a s) * Nb q) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hC]; linarith
          _ = _ := by ring
      · calc Cm * (3 * K₀) * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q =
              Cm * (3 * K₀) * (1 * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by ring
          _ ≤ C * (X * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)) (by positivity) hC0.le
              rw [hC]; linarith
          _ = _ := by ring
    · have hNo : 0 ≤ No q := (integral_nonneg fun τ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hK.ord q).2
      have e1 : 0 ≤ Pstar (a s) ^ (-J') * No q := by positivity
      rw [← hX]
      calc Cm * (3 * K₀) * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q =
            Cm * (3 * K₀) * (1 * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by ring
        _ ≤ C * (X * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)) (by positivity) hC0.le
            rw [hC]; linarith
        _ = _ := by ring
  · -- nearby parameters
    intro t ht hd
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    obtain ⟨k1, k2, -, k4, k5⟩ := hβ t (hEI ht)
    obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun x => (𝒜 (a t))⁻¹ * h t x := ⟨_, rfl⟩
    have hwm : Measurable w := by rw [hw]; exact (hhm' t).const_mul _
    have hwx : xNorm (refA ν (βt t)) w ≤ K₀ * (1 + refA ν (βt t)) ^ n₀ := by
      rw [k5]
      have e1 : (fun x => w x ^ 2 * gw (a t) x) = fun x => ((𝒜 (a t))⁻¹) ^ 2 * (h t x ^ 2 * gw (a t) x) := by
        rw [hw]; funext x; ring
      have e2 : xNorm (a t) w = (𝒜 (a t))⁻¹ * xNorm (a t) (h t) := by
        unfold xNorm
        rw [e1, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hA0.le)]
      rw [e2]
      refine (mul_le_mul_of_nonneg_left (hhx t ht) (inv_nonneg.mpr hA0.le)).trans (le_of_eq ?_)
      field_simp
    have hwe : ∀ x, 0 ≤ x → |w x| ≤ K₀ * (1 + refA ν (βt t)) ^ n₀ * Dyn.refP ν (βt t) ^ B * (1 + x) ^ m := fun x hx => by
      have e1 : Dyn.refP ν (βt t) = Pstar (a t) := by unfold Dyn.refP; rw [k5]
      rw [k5, e1, hw]
      have h4 := mul_le_mul_of_nonneg_left (henv t ht x hx) (inv_nonneg.mpr hA0.le)
      rw [show (𝒜 (a t))⁻¹ * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) =
        K₀ * (1 + a t) ^ n₀ * Pstar (a t) ^ B * (1 + x) ^ m by field_simp] at h4
      dsimp only
      rw [abs_mul, abs_of_pos (inv_pos.mpr hA0)]; exact h4
    obtain ⟨g, hg1, hg2⟩ := hnear (βt s) (βt t) hs1 k1 (by rw [k5, hsA]; exact hd) w hwm hwx hwe
    obtain ⟨y, hy⟩ : ∃ y : X2Space (refA ν (βt s)), y = burnOp canonK canonK' ν (βt s) g := ⟨_, rfl⟩
    have e3 : burnCol ν (a t) (refA ν (βt s)) (h t) = (𝒜 (a t) : ℂ) • y := by
      rw [hcol, hy, hg2]
      obtain ⟨iu, iv, -⟩ := hord t ht
      have hwr : ∀ x, 𝒜 (a t) * w x = h t x := fun x => by rw [hw]; field_simp
      have hsw : Measurable fun x => √(profEvalE ν (βt t) x) * w x :=
        ((Real.continuous_sqrt.comp (hsm ν hν _ k4).1).measurable).mul hwm
      have m1 : IntegrableOn (fun x => (-(√(profEvalE ν (βt t) x) * w x)) ^ 2 * gw (refA ν (βt s)) x) (Ioi 0) := by
        have : (fun x => (-(√(profEvalE ν (βt t) x) * w x)) ^ 2 * gw (refA ν (βt s)) x) =
            fun x => ((𝒜 (a t))⁻¹) ^ 2 * ((-(√(profEvalE ν (βt t) x) * h t x)) ^ 2 * gw (refA ν (βt s)) x) := by
          rw [hw]; funext x; ring
        rw [this]; exact iu.const_mul _
      have m2 : IntegrableOn (fun x => (ν⁻¹ * (√(profEvalE ν (βt t) x) * w x)) ^ 2 * gw (refA ν (βt s)) x) (Ioi 0) := by
        have : (fun x => (ν⁻¹ * (√(profEvalE ν (βt t) x) * w x)) ^ 2 * gw (refA ν (βt s)) x) =
            fun x => ((𝒜 (a t))⁻¹) ^ 2 * ((ν⁻¹ * (√(profEvalE ν (βt t) x) * h t x)) ^ 2 * gw (refA ν (βt s)) x) := by
          rw [hw]; funext x; ring
        rw [this]; exact iv.const_mul _
      refine Eq.trans ?_ (pairToX2_smul (A := refA ν (βt s)) (r := 𝒜 (a t))
        (gu := fun x => -(√(profEvalE ν (βt t) x) * w x)) (gv := fun x => ν⁻¹ * (√(profEvalE ν (βt t) x) * w x))
        (memLp_of_sq hsw.neg m1) (memLp_of_sq (hsw.const_mul _) m2))
      congr 1 <;> · funext x; rw [← hwr x]; ring
    rw [e3, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0, hy]
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖(Ks (s - t)).comp (burnOp canonK canonK' ν (βt s))‖ := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
    have h4 : ‖Ks (s - t) (burnOp canonK canonK' ν (βt s) g)‖ ≤ κ * ‖g‖ := by
      rw [hκ]; exact ((Ks (s - t)).comp (burnOp canonK canonK' ν (βt s))).le_opNorm g
    rw [← hκ]
    have hrat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) := by
      refine (h𝒜.ratio (hpath.low s hs) (hpath.low t (hEI ht))).trans (mul_le_mul_of_nonneg_right ?_ hAs.le)
      exact Real.exp_le_exp.mpr (by nlinarith)
    have eP : Dyn.refP ν (βt s) = Pstar (a s) := by unfold Dyn.refP; rw [hsA]
    have hg1' : ‖g‖ ≤ Real.exp (c / 2 * a s * |s - t|) * (C₁ * (1 + a s) ^ n₁) := by
      refine hg1.trans ?_
      have e4 : Real.exp (700 * Dyn.refP ν (βt s) * |refA ν (βt t) - refA ν (βt s)|) * (C₁ * (1 + refA ν (βt s)) ^ n₁) =
          Real.exp (700 * (1 + a s) ^ 0 * Pstar (a s) * |a t - a s|) * (C₁ * (1 + a s) ^ n₁) := by
        rw [eP, k5, hsA, pow_zero, mul_one]
      rw [e4]
      exact mul_le_mul_of_nonneg_right (habs a₀ h3 I a hpath s hs t (hEI ht) hd) (by positivity)
    calc 𝒜 (a t) * ‖Ks (s - t) (burnOp canonK canonK' ν (βt s) g)‖
        ≤ (Real.exp C_A * 𝒜 (a s)) * (κ * (Real.exp (c / 2 * a s * |s - t|) * (C₁ * (1 + a s) ^ n₁))) := by
          exact mul_le_mul hrat (h4.trans (mul_le_mul_of_nonneg_left hg1' hκ0)) (norm_nonneg _) (by positivity)
      _ = Bn * (|s - t| ^ 0 * Real.exp (c / 2 * a s * |s - t|) * κ) := by rw [hBn, hX, pow_zero]; ring
  · -- separated parameters
    intro t ht hsep
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (a s) (a t) := ⟨_, rfl⟩
    rw [← hM]
    have h5 : a t ≤ M := by rw [hM]; exact le_max_right _ _
    have h6 : Real.exp (a t) * Pstar (a t) ^ B ≤ Real.exp ((2 * B + 1) * M) := by
      calc Real.exp (a t) * Pstar (a t) ^ B ≤ Real.exp M * Real.exp (2 * B * M) :=
            mul_le_mul (Real.exp_le_exp.mpr h5) (Pstar_rpow_le hat h5 hB) (Real.rpow_nonneg (Pstar_pos (by linarith)).le _)
              (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h7 := (hord t ht).2.2
    rw [← hcol] at h7
    refine h7.trans ?_
    rw [Real.rpow_natCast]
    have h8 : (1 + a t) ^ n₀ ≤ (1 + M) ^ n₀ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hPB : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    have hPB' : 0 ≤ Real.exp (a t) * Pstar (a t) ^ B := mul_nonneg (Real.exp_pos _).le hPB
    have hM1 : 0 ≤ (1 + M) ^ n₀ := pow_nonneg (by linarith) _
    calc Cm * (3 * Real.exp (a t) * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B))
        = Cm * (3 * K₀) * 𝒜 (a t) * (1 + a t) ^ n₀ * (Real.exp (a t) * Pstar (a t) ^ B) := by ring
      _ ≤ Cm * (3 * K₀) * 𝒜 (a t) * (1 + M) ^ n₀ * Real.exp ((2 * B + 1) * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) h6 hPB' (by positivity)

/-! ### Ordinary inputs -/

/-- **Frozen convolutions of ordinary inputs** with a physical envelope and a scalar factor `φ(t)` that is at most
`M_φ|a_t − a_s|^i` at nearby parameters. -/
theorem ord_conv {p k Cv C_A c B K₀ : ℝ} {m n₀ i : ℕ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hc : 0 < c)
    (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) :
    ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ 𝒜 : ℝ → ℝ,
      Amplitude C_A a₀ 𝒜 → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → MeasurableSet E → E ⊆ I → ∀ s ∈ I,
      ∀ (φ : ℝ → ℝ) (Mφ : ℝ) (Gu Gv : ℝ → ℝ → ℝ), 0 ≤ Mφ → AEStronglyMeasurable φ (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 → |φ t| ≤ Mφ * |a t - a s| ^ i) → (∀ t ∈ E, |φ t| ≤ (1 + max (a s) (a t)) ^ i) →
        Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
        (∀ t ∈ E, ∀ x, 0 ≤ x → |Gu t x| + |Gv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) →
      ∀ A : ℝ, A = a s → ∀ {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴] (Ks : ℝ → X2Space A →L[ℂ] 𝒴)
        (No : ℕ → ℝ), AEStronglyMeasurable Ks volume →
        (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * A * |τ|) * ‖Ks τ‖) ∧
          ∫ τ, |τ| ^ q * Real.exp (c * A * |τ|) * ‖Ks τ‖ ≤ No q) →
        FrozenBound Ks (fun t => (φ t : ℂ) • pairToX2 A (Gu t) (Gv t)) a s E (c / 2)
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) *
            (Mφ * (Pstar (a s) ^ (-p)) ^ i * Pstar (a s) ^ B * No (q + i) + Pstar (a s) ^ (-J') * No q))
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-J') * No q)) := by
  obtain ⟨Cm, hCm, hEnv⟩ := ord_env m
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = spC p k Cv ^ i * Real.exp C_A * (Cm * (K₀ * 2 ^ n₀ * 2 ^ B)) + Cm * K₀ + 1 := ⟨_, rfl⟩
  have hsp := spC_pos (p := p) (k := k) hCv
  have h2B : (0 : ℝ) ≤ 2 ^ B := Real.rpow_nonneg (by norm_num) _
  have hT1 : 0 ≤ spC p k Cv ^ i * Real.exp C_A * (Cm * (K₀ * 2 ^ n₀ * 2 ^ B)) := by positivity
  have hT2 : 0 ≤ Cm * K₀ := by positivity
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨C, n₀ + ⌈k⌉₊ * i, hC0, fun J' hJ' => ?_⟩
  obtain ⟨a₁, ha₁, hcore⟩ := conv_core (d := ((n₀ + i : ℕ) : ℝ)) (D := 2 * B + 1) hp hk hCv hCA hc (Nat.cast_nonneg _)
    (by linarith) hJ'
  refine ⟨a₁, ha₁, fun a₀ h1 𝒜 h𝒜 I E a hpath hE hEI s hs φ Mφ Gu Gv hMφ hφm hφn hφf hGu hGv henv
    A hA 𝒴 _ _ Ks No hKm hK => ?_⟩
  subst hA
  have hlow100 : ∀ t ∈ I, 100 ≤ a t := fun t ht => (ha₁.trans h1).trans (hpath.low t ht)
  have has100 := hlow100 s hs
  have hAs : 0 < 𝒜 (a s) := h𝒜.pos _ (hpath.low s hs)
  have hP0 : 0 < Pstar (a s) := Pstar_pos (by linarith)
  have hAt : ∀ t ∈ E, 0 < 𝒜 (a t) := fun t ht => h𝒜.pos _ (hpath.low t (hEI ht))
  have hgm : ∀ t, Measurable (Gu t) := fun t => hGu.comp measurable_prodMk_left
  have hgm' : ∀ t, Measurable (Gv t) := fun t => hGv.comp measurable_prodMk_left
  have hord : ∀ t ∈ E, IntegrableOn (fun x => Gu t x ^ 2 * gw (a s) x) (Ioi 0) ∧
      IntegrableOn (fun x => Gv t x ^ 2 * gw (a s) x) (Ioi 0) ∧
      ‖pairToX2 (a s) (Gu t) (Gv t)‖ ≤ Cm * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B) := fun t ht => by
    have h3 := hlow100 t (hEI ht)
    have h4 := hAt t ht
    have h5 : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    have h6 : 0 ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B := by positivity
    exact hEnv (by linarith) h6 (hgm t) (hgm' t) (henv t ht)
  have hmeas : AEStronglyMeasurable (fun t => (φ t : ℂ) • pairToX2 (a s) (Gu t) (Gv t)) (volume.restrict E) := by
    refine (Complex.continuous_ofReal.comp_aestronglyMeasurable hφm).smul (aesm_pair (by linarith) hE ?_ ?_
      (fun t ht => (hord t ht).1) fun t ht => (hord t ht).2.1)
    · exact hGu.indicator (hE.prod measurableSet_Ioi)
    · exact hGv.indicator (hE.prod measurableSet_Ioi)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + a s) ^ (n₀ + ⌈k⌉₊ * i) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (by linarith)
  obtain ⟨Pp, hPp⟩ : ∃ Pp : ℝ, Pp = (Pstar (a s) ^ (-p)) ^ i := ⟨_, rfl⟩
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  obtain ⟨PB, hPB⟩ : ∃ PB : ℝ, PB = Pstar (a s) ^ B := ⟨_, rfl⟩
  have hPB0 : 0 ≤ PB := by rw [hPB]; positivity
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℝ, Bn = spC p k Cv ^ i * Real.exp C_A * (Cm * (K₀ * 2 ^ n₀ * 2 ^ B)) * X * 𝒜 (a s) * (Mφ * Pp * PB) :=
    ⟨_, rfl⟩
  have hBn0 : 0 ≤ Bn := by rw [hBn]; positivity
  have hmain := hcore a₀ h1 𝒜 h𝒜 I E a hpath hE hEI s hs (a s) rfl Ks
    (fun t => (φ t : ℂ) • pairToX2 (a s) (Gu t) (Gv t)) (fun τ => ‖Ks τ‖)
    No No i Bn (Cm * K₀) hBn0 (by positivity) hKm hmeas (fun τ => norm_nonneg _) hK hK ?_ ?_
  · have hNo : ∀ q, 0 ≤ No q := fun q =>
      (integral_nonneg fun τ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hK q).2
    have hfar : ∀ q, Cm * K₀ * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q ≤ C * X * 𝒜 (a s) * (Pstar (a s) ^ (-J') * No q) := fun q => by
      have e1 : 0 ≤ Pstar (a s) ^ (-J') * No q := mul_nonneg (Real.rpow_nonneg hP0.le _) (hNo q)
      calc Cm * K₀ * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q = Cm * K₀ * (1 * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by ring
        _ ≤ C * (X * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)) (by positivity) hC0.le
            rw [hC]; linarith
        _ = _ := by ring
    refine hmain.mono le_rfl (fun q => ?_) fun q => ?_
    · rw [← hPp, ← hX, ← hPB, hBn, mul_add]
      refine add_le_add ?_ (hfar q)
      have h9 := hNo (q + i)
      calc spC p k Cv ^ i * Real.exp C_A * (Cm * (K₀ * 2 ^ n₀ * 2 ^ B)) * X * 𝒜 (a s) * (Mφ * Pp * PB) * No (q + i)
          = spC p k Cv ^ i * Real.exp C_A * (Cm * (K₀ * 2 ^ n₀ * 2 ^ B)) * (X * 𝒜 (a s) * (Mφ * Pp * PB * No (q + i))) := by ring
        _ ≤ C * (X * 𝒜 (a s) * (Mφ * Pp * PB * No (q + i))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hC]; linarith
        _ = _ := by ring
    · rw [← hX]; exact hfar q
  · -- nearby parameters
    intro t ht hd
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    have h4 := (hord t ht).2.2
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖Ks (s - t)‖ := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
    have h4' : ‖Ks (s - t) (pairToX2 (a s) (Gu t) (Gv t))‖ ≤ κ * (Cm * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B)) := by
      rw [hκ]; exact ((Ks (s - t)).le_opNorm _).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    rw [← hκ]
    have hφ1 : |φ t| ≤ Mφ * (spC p k Cv ^ i * (1 + a s) ^ (⌈k⌉₊ * i) * Pp * |s - t| ^ i) := by
      refine (hφn t ht hd).trans (mul_le_mul_of_nonneg_left ?_ hMφ)
      have h5 := hpath.near hp hk hCv (by linarith) hs (hEI ht) hd
      have h6 : |a t - a s| ≤ spC p k Cv * (1 + a s) ^ ⌈k⌉₊ * Pstar (a s) ^ (-p) * |s - t| := by
        refine h5.trans ?_
        have := rpow_le_one_add_pow (x := a s) (by linarith) hk
        gcongr
      calc |a t - a s| ^ i ≤ (spC p k Cv * (1 + a s) ^ ⌈k⌉₊ * Pstar (a s) ^ (-p) * |s - t|) ^ i :=
            pow_le_pow_left₀ (abs_nonneg _) h6 i
        _ = _ := by rw [hPp, mul_pow, mul_pow, mul_pow, ← pow_mul]
    have hrat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) := by
      refine (h𝒜.ratio (hpath.low s hs) (hpath.low t (hEI ht))).trans (mul_le_mul_of_nonneg_right ?_ hAs.le)
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpowt := one_add_pow_near (x := a s) (y := a t) (by linarith) (by linarith) hd n₀
    have hPt : Pstar (a t) ^ B ≤ 2 ^ B * PB := by
      obtain ⟨-, hPt0, -, hr, -⟩ := near_scales has100 hat hd
      rw [hPB, ← Real.mul_rpow (by norm_num) hP0.le]
      exact Real.rpow_le_rpow hPt0.le ((div_le_iff₀ hP0).mp hr) hB
    have hPt0 : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    have hexp1 : 1 ≤ Real.exp (c / 2 * a s * |s - t|) := Real.one_le_exp (by positivity)
    have hXe : X = (1 + a s) ^ n₀ * (1 + a s) ^ (⌈k⌉₊ * i) := by rw [hX, pow_add]
    calc |φ t| * ‖(Ks (s - t)) (pairToX2 (a s) (Gu t) (Gv t))‖
        ≤ (Mφ * (spC p k Cv ^ i * (1 + a s) ^ (⌈k⌉₊ * i) * Pp * |s - t| ^ i)) *
            (κ * (Cm * (K₀ * (2 ^ n₀ * (1 + a s) ^ n₀) * (Real.exp C_A * 𝒜 (a s)) * (2 ^ B * PB)))) := by
          refine mul_le_mul hφ1 (h4'.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = Bn * (|s - t| ^ i * 1 * κ) := by rw [hBn, hXe]; ring
      _ ≤ Bn * (|s - t| ^ i * Real.exp (c / 2 * a s * |s - t|) * κ) := by gcongr
  · -- separated parameters
    intro t ht hsep
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (a s) (a t) := ⟨_, rfl⟩
    rw [← hM]
    have h3 : a t ≤ M := by rw [hM]; exact le_max_right _ _
    have h4 : Pstar (a t) ^ B ≤ Real.exp ((2 * B + 1) * M) :=
      (Pstar_rpow_le hat h3 hB).trans (Real.exp_le_exp.mpr (by nlinarith))
    have h5 := (hord t ht).2.2
    have h6 := hφf t ht
    rw [← hM] at h6
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast, pow_add]
    have h7 : (1 + a t) ^ n₀ ≤ (1 + M) ^ n₀ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hM1 : 0 ≤ 1 + M := by linarith
    have hPt : 0 < Pstar (a t) := Pstar_pos (by linarith)
    calc |φ t| * ‖pairToX2 (a s) (Gu t) (Gv t)‖
        ≤ (1 + M) ^ i * (Cm * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B)) := by gcongr
      _ ≤ (1 + M) ^ i * (Cm * (K₀ * (1 + M) ^ n₀ * 𝒜 (a t) * Real.exp ((2 * B + 1) * M))) := by gcongr
      _ = _ := by ring

/-! ### The reaction difference -/

/-- **The reaction difference column** `𝒟^reac_{t,s}W = (−1, L)ᵀ[(E_t − E_s)W_u + (E_tf_t − E_sf_s)W_v]`, `L = ν⁻¹`, for the
parameters `b = a_t` and `b' = a_s`, in the space of the parameter `A`. -/
noncomputable def reactCol (ν b' b A : ℝ) (Wu Wv : ℝ → ℝ) : X2Space A :=
  pairToX2 A (fun x => -(reactDiff ν (betaOfA canonK canonK' ν b') (betaOfA canonK canonK' ν b) Wu Wv x))
    (fun x => ν⁻¹ * reactDiff ν (betaOfA canonK canonK' ν b') (betaOfA canonK canonK' ν b) Wu Wv x)

lemma stripSet_mono {P K K' : ℝ} (hP : 1 ≤ P) (h : K ≤ K') : stripSet P K ⊆ stripSet P K' := fun _ hx =>
  ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right h (Real.log_nonneg hP))⟩

/-- A global bound of the reaction difference: the reference reaction matrices have polynomial bounds. -/
lemma react_far {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt → ∀ M : ℝ,
    refA ν βs ≤ M → refA ν βt ≤ M → ∀ (Wu Wv : ℝ → ℝ) (x : ℝ), 0 ≤ x →
      |reactDiff ν βs βt Wu Wv x| ≤ 2 * Real.exp (4 * M) * (1 + x) * (|Wu x| + |Wv x|) := by
  obtain ⟨βEg, -, hEg⟩ := profEvalE_global_le
  obtain ⟨βF, -, hF⟩ := Dyn.V.profF_global_upper
  obtain ⟨βS, -, hS⟩ := Dyn.V.ref_scale_bounds
  refine ⟨max βEg (max βF βS), fun βs βt hs ht M hsM htM Wu Wv x hx => ?_⟩
  simp only [max_le_iff] at hs ht
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨t1, t2, t3⟩ := ht
  have key : ∀ β, βEg ≤ β → βF ≤ β → βS ≤ β → refA ν β ≤ M →
      (0 ≤ profEvalE ν β x ∧ profEvalE ν β x ≤ Real.exp (2 * M)) ∧
      0 ≤ profEvalE ν β x * Dyn.profF ν β x ∧ profEvalE ν β x * Dyn.profF ν β x ≤ 2 * Real.exp (4 * M) * (1 + x) :=
    fun β h1 h2 h3 hM => by
    have e1 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
    have e2 : profEvalE ν β x ≤ Real.exp (2 * M) :=
      (hEg ν hν β h1 x hx).trans (Real.exp_le_exp.mpr (by linarith))
    obtain ⟨f1, f2⟩ := (hF ν hν β h2).1 x hx
    obtain ⟨a1, -, -, -, -, a2, -⟩ := hS ν hν β h3
    have h4 : β ≤ Real.exp (2 * M) :=
      (a2.trans (Pstar_le_exp (a := refA ν β) (by linarith))).trans (Real.exp_le_exp.mpr (by linarith))
    have h5 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + x := Real.rpow_one _
    have h6 : Dyn.profF ν β x ≤ 2 * Real.exp (2 * M) * (1 + x) :=
      f2.trans (mul_le_mul (by linarith) h5 (Real.rpow_nonneg (by linarith) _) (by positivity))
    refine ⟨⟨e1, e2⟩, mul_nonneg e1 f1.le, ?_⟩
    calc profEvalE ν β x * Dyn.profF ν β x ≤ Real.exp (2 * M) * (2 * Real.exp (2 * M) * (1 + x)) :=
          mul_le_mul e2 h6 f1.le (Real.exp_pos _).le
      _ = 2 * (Real.exp (2 * M) * Real.exp (2 * M)) * (1 + x) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := key βs s1 s2 s3 hsM
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := key βt t1 t2 t3 htM
  have hM : 0 ≤ M := by linarith [(hS ν hν βs s3).1]
  have h7 : Real.exp (2 * M) ≤ 2 * Real.exp (4 * M) * (1 + x) := by
    have e1 : Real.exp (2 * M) ≤ Real.exp (4 * M) := Real.exp_le_exp.mpr (by linarith)
    have e2 := Real.exp_pos (4 * M)
    nlinarith
  have h8 : |profEvalE ν βt x - profEvalE ν βs x| ≤ 2 * Real.exp (4 * M) * (1 + x) := by
    rw [abs_le]; constructor <;> linarith
  have h9 : |profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x| ≤ 2 * Real.exp (4 * M) * (1 + x) := by
    rw [abs_le]; constructor <;> linarith
  unfold reactDiff
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h8 (abs_nonneg _)) (mul_le_mul_of_nonneg_right h9 (abs_nonneg _))

set_option maxHeartbeats 1000000 in
/-- **Frozen convolutions of the reaction difference** (Corollary `reactbridgev5:convolution`) for every kernel with
`FrozenMoments`. -/
theorem react_conv {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {p k Cv C_A c B K₀ : ℝ} {m n₀ : ℕ} (hp : 1 < p) (hk : 0 ≤ k)
    (hCv : 0 < Cv) (hCA : 0 ≤ C_A) (hc : 0 < c) (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) :
    ∃ (K₁ C : ℝ) (n : ℕ), 0 < K₁ ∧ 0 < C ∧ ∀ J' : ℝ, 0 < J' → ∃ a₁ : ℝ, 100 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ 𝒜 : ℝ → ℝ,
      Amplitude C_A a₀ 𝒜 → ∀ (I E : Set ℝ) (a : ℝ → ℝ), SlowPath p k Cv a₀ I a → MeasurableSet E → E ⊆ I → ∀ s ∈ I,
      ∀ (K : ℝ) (Wu Wv : ℝ → ℝ → ℝ), K₁ ≤ K → Measurable (Function.uncurry Wu) → Measurable (Function.uncurry Wv) →
        (∀ t ∈ E, ∀ x ∈ stripSet (Pstar (a t)) K, |Wv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) →
        (∀ t ∈ E, xNorm (a t) (fun x => √(profEvalE ν (betaOfA canonK canonK' ν (a t)) x) * Wu t x) ≤
          K₀ * (1 + a t) ^ n₀ * 𝒜 (a t)) →
        (∀ t ∈ E, ∀ x, 0 ≤ x → |Wu t x| + |Wv t x| ≤ K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m) →
      ∀ {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
        (Ks : ℝ → X2Space (refA ν (betaOfA canonK canonK' ν (a s))) →L[ℂ] 𝒴) (H J Kg : ℝ) (Np Nb No : ℕ → ℝ),
        FrozenMoments H J Kg c (burnOp canonK canonK' ν (betaOfA canonK canonK' ν (a s))) Np Nb No Ks →
        FrozenBound Ks (fun t => reactCol ν (a s) (a t) (refA ν (betaOfA canonK canonK' ν (a s))) (Wu t) (Wv t)) a s E (c / 2)
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-p) * Nb (q + 1) + Pstar (a s) ^ (-J') * No q))
          (fun q => C * (1 + a s) ^ n * 𝒜 (a s) * (Pstar (a s) ^ (-J') * No q)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hνi0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  obtain ⟨K₁, C₁, n₁, β₁, hK₁, hC₁, hnear⟩ := react_near hν1 hν2 (B := B) (m := m) hB
  obtain ⟨βFar, hFar⟩ := react_far hν
  obtain ⟨βAs, hjm⟩ := prof_joint_meas hν
  obtain ⟨βsm, -, hsm⟩ := continuous_profEvalE
  obtain ⟨βmr, -, hmr⟩ := measurable_reactDiff
  obtain ⟨A₁, hA₁, hbc, hbl⟩ := beta_large hν1 hν2.le (max (max β₁ βFar) (max βAs (max βsm βmr)))
  obtain ⟨Cm, hCm, hEnv⟩ := ord_env (m + 1)
  have hsp := spC_pos (p := p) (k := k) hCv
  obtain ⟨A₂, hA₂, habs⟩ := exp_absorb (C₂ := C₁) n₁ hp hk hCv hc hC₁.le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₁ * spC p k Cv * (K₀ * 2 ^ n₀ * Real.exp C_A) + Cm * (6 * K₀) + 1 := ⟨_, rfl⟩
  have hT1 : 0 ≤ C₁ * spC p k Cv * (K₀ * 2 ^ n₀ * Real.exp C_A) := by positivity
  have hT2 : 0 ≤ Cm * (6 * K₀) := by positivity
  have hC0 : 0 < C := by rw [hC]; linarith
  refine ⟨K₁, C, n₁ + ⌈k⌉₊ + n₀, hK₁, hC0, fun J' hJ' => ?_⟩
  obtain ⟨a₁, ha₁, hcore⟩ := conv_core (d := ((n₀ : ℕ) : ℝ)) (D := 2 * B + 4) (by linarith : 0 < p) hk hCv hCA hc
    (Nat.cast_nonneg _) (by linarith) hJ'
  refine ⟨max a₁ (max A₁ A₂), ha₁.trans (le_max_left _ _), fun a₀ ha₀ 𝒜 h𝒜 I E a hpath hE hEI s hs K Wu Wv hK1 hWu hWv
    hstrip hsE henv 𝒴 _ _ Ks H J Kg Np Nb No hK => ?_⟩
  have h1 : a₁ ≤ a₀ := (le_max_left _ _).trans ha₀
  have h2 : A₁ ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha₀
  have h3 : A₂ ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha₀
  have hlow1 : ∀ t ∈ I, A₁ ≤ a t := fun t ht => h2.trans (hpath.low t ht)
  have hlow100 : ∀ t ∈ I, 100 ≤ a t := fun t ht => hA₁.trans (hlow1 t ht)
  obtain ⟨βt, hβt⟩ : ∃ βt : ℝ → ℝ, βt = fun t => betaOfA canonK canonK' ν (a t) := ⟨_, rfl⟩
  have hβ : ∀ t ∈ I, β₁ ≤ βt t ∧ βFar ≤ βt t ∧ βAs ≤ βt t ∧ βsm ≤ βt t ∧ βmr ≤ βt t ∧ refA ν (βt t) = a t := fun t ht => by
    obtain ⟨g1, g2⟩ := hbl (a t) (hlow1 t ht)
    rw [hβt]
    simp only [max_le_iff] at g1
    exact ⟨g1.1.1, g1.1.2, g1.2.1, g1.2.2.1, g1.2.2.2, g2⟩
  have hβs' : betaOfA canonK canonK' ν (a s) = βt s := by rw [hβt]
  have hcol : ∀ t, reactCol ν (a s) (a t) (refA ν (βt s)) (Wu t) (Wv t) = pairToX2 (refA ν (βt s))
      (fun x => -(reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x)) (fun x => ν⁻¹ * reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x) :=
    fun t => by rw [hβt]; rfl
  revert Ks
  rw [hβs']
  intro Ks hK
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hsA⟩ := hβ s hs
  have has100 := hlow100 s hs
  have hAs : 0 < 𝒜 (a s) := h𝒜.pos _ (hpath.low s hs)
  have hP0 : 0 < Pstar (a s) := Pstar_pos (by linarith)
  have hAt : ∀ t ∈ E, 0 < 𝒜 (a t) := fun t ht => h𝒜.pos _ (hpath.low t (hEI ht))
  have hWu' : ∀ t, Measurable (Wu t) := fun t => hWu.comp measurable_prodMk_left
  have hWv' : ∀ t, Measurable (Wv t) := fun t => hWv.comp measurable_prodMk_left
  -- the ordinary bound
  have hrm : ∀ t ∈ E, Measurable (reactDiff ν (βt s) (βt t) (Wu t) (Wv t)) := fun t ht =>
    hmr ν hν _ _ hs5 (hβ t (hEI ht)).2.2.2.2.1 _ _ (hWu' t) (hWv' t)
  have hord : ∀ t ∈ E, IntegrableOn (fun x => (-(reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x)) ^ 2 * gw (refA ν (βt s)) x) (Ioi 0) ∧
      IntegrableOn (fun x => (ν⁻¹ * reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x) ^ 2 * gw (refA ν (βt s)) x) (Ioi 0) ∧
      ‖pairToX2 (refA ν (βt s)) (fun x => -(reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x))
          (fun x => ν⁻¹ * reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x)‖ ≤
        Cm * (6 * Real.exp (4 * max (a s) (a t)) * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B)) := fun t ht => by
    have g3 := hlow100 t (hEI ht)
    have g4 := hAt t ht
    have g5 : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    obtain ⟨-, k2, -, -, -, k5⟩ := hβ t (hEI ht)
    refine hEnv (by rw [hsA]; linarith) (by positivity) (hrm t ht).neg ((hrm t ht).const_mul _) fun x hx => ?_
    have g6 := hFar (βt s) (βt t) hs2 k2 (max (a s) (a t)) (by rw [hsA]; exact le_max_left _ _)
      (by rw [k5]; exact le_max_right _ _) (Wu t) (Wv t) x hx
    have g9 := abs_nonneg (reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x)
    have g10 : |ν⁻¹ * reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x| = ν⁻¹ * |reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x| := by
      rw [abs_mul ν⁻¹, abs_of_pos hνi0]
    rw [abs_neg, g10]
    calc |reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x| + ν⁻¹ * |reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x|
        ≤ 3 * |reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x| := by nlinarith
      _ ≤ 3 * (2 * Real.exp (4 * max (a s) (a t)) * (1 + x) *
            (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B * (1 + x) ^ m)) := by
          refine mul_le_mul_of_nonneg_left (g6.trans (mul_le_mul_of_nonneg_left (henv t ht x hx) (by positivity))) (by norm_num)
      _ = _ := by rw [pow_succ]; ring
  -- measurability
  have hmeas : AEStronglyMeasurable (fun t => reactCol ν (a s) (a t) (refA ν (βt s)) (Wu t) (Wv t)) (volume.restrict E) := by
    simp_rw [hcol]
    obtain ⟨b, hb1, hb2, hb3⟩ := beta_path hbc hE hEI hpath.cont hlow1 (b₀ := βAs) fun x hx => by
      have := (hbl x hx).1
      simp only [max_le_iff] at this
      exact this.2.1
    obtain ⟨hjf, hje⟩ := hjm hb1 hb2
    have hb3' : ∀ t ∈ E, b t = βt t := fun t ht => by rw [hb3 t ht, hβt]
    obtain ⟨sE, sF⟩ := hsm ν hν _ hs4
    have hEt : Measurable fun q : ℝ × ℝ => profEvalE ν (βt s) q.2 := sE.measurable.comp measurable_snd
    have hFt : Measurable fun q : ℝ × ℝ => Dyn.profF ν (βt s) q.2 := sF.measurable.comp measurable_snd
    have hbase : Measurable fun q : ℝ × ℝ => ((Ioi (0 : ℝ)).indicator (profEvalE ν (b q.1)) q.2 - profEvalE ν (βt s) q.2) *
        Wu q.1 q.2 + ((Ioi (0 : ℝ)).indicator (profEvalE ν (b q.1)) q.2 * (Ioi (0 : ℝ)).indicator (Dyn.profF ν (b q.1)) q.2 -
          profEvalE ν (βt s) q.2 * Dyn.profF ν (βt s) q.2) * Wv q.1 q.2 :=
      ((hje.sub hEt).mul hWu).add (((hje.mul hjf).sub (hEt.mul hFt)).mul hWv)
    have hind : ∀ r : ℝ, (E ×ˢ Ioi (0 : ℝ)).indicator
        (Function.uncurry fun t x => r * reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x) =
        (E ×ˢ Ioi (0 : ℝ)).indicator (fun q : ℝ × ℝ => r *
          (((Ioi (0 : ℝ)).indicator (profEvalE ν (b q.1)) q.2 - profEvalE ν (βt s) q.2) *
        Wu q.1 q.2 + ((Ioi (0 : ℝ)).indicator (profEvalE ν (b q.1)) q.2 * (Ioi (0 : ℝ)).indicator (Dyn.profF ν (b q.1)) q.2 -
          profEvalE ν (βt s) q.2 * Dyn.profF ν (βt s) q.2) * Wv q.1 q.2)) := fun r => by
      refine Set.indicator_congr ?_
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      simp only [Function.uncurry_apply_pair]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hb3' t ht]
      rfl
    have hr1 : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator
        (Function.uncurry fun t x => -(reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x))) := by
      have e1 := hind (-1)
      simp only [neg_one_mul] at e1
      rw [e1]
      exact hbase.neg.indicator (hE.prod measurableSet_Ioi)
    have hr2 : Measurable ((E ×ˢ Ioi (0 : ℝ)).indicator
        (Function.uncurry fun t x => ν⁻¹ * reactDiff ν (βt s) (βt t) (Wu t) (Wv t) x)) := by
      rw [hind]; exact (hbase.const_mul _).indicator (hE.prod measurableSet_Ioi)
    exact aesm_pair (by rw [hsA]; linarith) hE hr1 hr2 (fun t ht => (hord t ht).1) fun t ht => (hord t ht).2.1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + a s) ^ (n₁ + ⌈k⌉₊ + n₀) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (by linarith)
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℝ, Bn = C₁ * spC p k Cv * (K₀ * 2 ^ n₀ * Real.exp C_A) * X * 𝒜 (a s) * Pstar (a s) ^ (-p) := ⟨_, rfl⟩
  have hPp0 : 0 ≤ Pstar (a s) ^ (-p) := Real.rpow_nonneg hP0.le _
  have hBn0 : 0 ≤ Bn := by rw [hBn]; positivity
  have hmain := hcore a₀ h1 𝒜 h𝒜 I E a hpath hE hEI s hs (refA ν (βt s)) hsA Ks
    (fun t => reactCol ν (a s) (a t) (refA ν (βt s)) (Wu t) (Wv t))
    (fun τ => ‖(Ks τ).comp (burnOp canonK canonK' ν (βt s))‖)
    Nb No 1 Bn (Cm * (6 * K₀)) hBn0 (by positivity) hK.meas hmeas (fun τ => norm_nonneg _) hK.burn hK.ord ?_ ?_
  · have hNo : ∀ q, 0 ≤ No q := fun q =>
      (integral_nonneg fun τ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hK.ord q).2
    have hfar : ∀ q, Cm * (6 * K₀) * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q ≤
        C * X * 𝒜 (a s) * (Pstar (a s) ^ (-J') * No q) := fun q => by
      have e1 : 0 ≤ Pstar (a s) ^ (-J') * No q := mul_nonneg (Real.rpow_nonneg hP0.le _) (hNo q)
      calc Cm * (6 * K₀) * 𝒜 (a s) * Pstar (a s) ^ (-J') * No q =
            Cm * (6 * K₀) * (1 * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by ring
        _ ≤ C * (X * (𝒜 (a s) * (Pstar (a s) ^ (-J') * No q))) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hX1 (by positivity)) (by positivity) hC0.le
            rw [hC]; linarith
        _ = _ := by ring
    refine hmain.mono le_rfl (fun q => ?_) fun q => ?_
    · have hNb : 0 ≤ Nb (q + 1) := (integral_nonneg fun τ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hK.burn (q + 1)).2
      rw [← hX, hBn, mul_add]
      refine add_le_add ?_ (hfar q)
      calc C₁ * spC p k Cv * (K₀ * 2 ^ n₀ * Real.exp C_A) * X * 𝒜 (a s) * Pstar (a s) ^ (-p) * Nb (q + 1)
          = C₁ * spC p k Cv * (K₀ * 2 ^ n₀ * Real.exp C_A) * (X * 𝒜 (a s) * (Pstar (a s) ^ (-p) * Nb (q + 1))) := by ring
        _ ≤ C * (X * 𝒜 (a s) * (Pstar (a s) ^ (-p) * Nb (q + 1))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hC]; linarith
        _ = _ := by ring
    · rw [← hX]; exact hfar q
  · -- nearby parameters
    intro t ht hd
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    obtain ⟨k1, k2, -, k4, -, k5⟩ := hβ t (hEI ht)
    have eP : Dyn.refP ν (βt s) = Pstar (a s) := by unfold Dyn.refP; rw [hsA]
    have eP' : Dyn.refP ν (βt t) = Pstar (a t) := by unfold Dyn.refP; rw [k5]
    have hPt1 : 1 ≤ Pstar (a t) := (near_scales hat has100 (by rw [abs_sub_comm]; exact hd)).1
    obtain ⟨Lt, hLt⟩ : ∃ Lt : ℝ, Lt = K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) := ⟨_, rfl⟩
    have hLt0 : 0 ≤ Lt := by rw [hLt]; positivity
    have hx1 : xNorm (refA ν (βt t)) (fun x => √(profEvalE ν (βt t) x) * Wu t x) ≤ Lt := by
      rw [k5, hLt]
      have := hsE t ht
      rw [hβt]; exact this
    obtain ⟨g, hg1, hg2⟩ := hnear (βt s) (βt t) hs1 k1 (by rw [k5, hsA]; exact hd) (Wu t) (Wv t) (hWu' t) (hWv' t) Lt hLt0
      (fun x hx => by rw [hLt]; rw [eP'] at hx; exact hstrip t ht x (stripSet_mono hPt1 hK1 hx)) hx1
      (fun x hx => by rw [eP', hLt]; exact henv t ht x hx)
    have e3 : reactCol ν (a s) (a t) (refA ν (βt s)) (Wu t) (Wv t) = burnOp canonK canonK' ν (βt s) g := by rw [hcol, hg2]
    rw [e3]
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖(Ks (s - t)).comp (burnOp canonK canonK' ν (βt s))‖ := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
    have h4 : ‖Ks (s - t) (burnOp canonK canonK' ν (βt s) g)‖ ≤ κ * ‖g‖ := by
      rw [hκ]; exact ((Ks (s - t)).comp (burnOp canonK canonK' ν (βt s))).le_opNorm g
    rw [← hκ]
    have hLt1 : Lt ≤ K₀ * (2 ^ n₀ * (1 + a s) ^ n₀) * (Real.exp C_A * 𝒜 (a s)) := by
      have hrat : 𝒜 (a t) ≤ Real.exp C_A * 𝒜 (a s) := by
        refine (h𝒜.ratio (hpath.low s hs) (hpath.low t (hEI ht))).trans (mul_le_mul_of_nonneg_right ?_ hAs.le)
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hpowt := one_add_pow_near (x := a s) (y := a t) (by linarith) (by linarith) hd n₀
      rw [hLt]; gcongr
    have hδ : |a t - a s| ≤ spC p k Cv * (1 + a s) ^ ⌈k⌉₊ * Pstar (a s) ^ (-p) * |s - t| := by
      refine (hpath.near (by linarith) hk hCv (by linarith) hs (hEI ht) hd).trans ?_
      have := rpow_le_one_add_pow (x := a s) (by linarith) hk
      gcongr
    have hg1' : ‖g‖ ≤ C₁ * (1 + a s) ^ n₁ * (spC p k Cv * (1 + a s) ^ ⌈k⌉₊ * Pstar (a s) ^ (-p) * |s - t|) *
        Real.exp (c / 2 * a s * |s - t|) * (K₀ * (2 ^ n₀ * (1 + a s) ^ n₀) * (Real.exp C_A * 𝒜 (a s))) := by
      refine hg1.trans ?_
      have e4 : C₁ * (1 + refA ν (βt s)) ^ n₁ * |refA ν (βt t) - refA ν (βt s)| *
          Real.exp (C₁ * (1 + refA ν (βt s)) ^ n₁ * Dyn.refP ν (βt s) * |refA ν (βt t) - refA ν (βt s)|) * Lt =
          C₁ * (1 + a s) ^ n₁ * |a t - a s| * Real.exp (C₁ * (1 + a s) ^ n₁ * Pstar (a s) * |a t - a s|) * Lt := by
        rw [eP, k5, hsA]
      rw [e4]
      have h5 := habs a₀ h3 I a hpath s hs t (hEI ht) hd
      gcongr
    refine (h4.trans (mul_le_mul_of_nonneg_left hg1' hκ0)).trans (le_of_eq ?_)
    rw [hBn, hX, pow_add, pow_add, pow_one]; ring
  · -- separated parameters
    intro t ht hsep
    have hat := hlow100 t (hEI ht)
    have hA0 := hAt t ht
    have h7 := (hord t ht).2.2
    rw [← hcol] at h7
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (a s) (a t) := ⟨_, rfl⟩
    rw [← hM] at h7 ⊢
    have h5 : a t ≤ M := by rw [hM]; exact le_max_right _ _
    have h6 : Real.exp (4 * M) * Pstar (a t) ^ B ≤ Real.exp ((2 * B + 4) * M) := by
      calc Real.exp (4 * M) * Pstar (a t) ^ B ≤ Real.exp (4 * M) * Real.exp (2 * B * M) :=
            mul_le_mul_of_nonneg_left (Pstar_rpow_le hat h5 hB) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    refine h7.trans ?_
    rw [Real.rpow_natCast]
    have h8 : (1 + a t) ^ n₀ ≤ (1 + M) ^ n₀ := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hPB : 0 ≤ Pstar (a t) ^ B := Real.rpow_nonneg (Pstar_pos (by linarith)).le _
    have hPB' : 0 ≤ Real.exp (4 * M) * Pstar (a t) ^ B := mul_nonneg (Real.exp_pos _).le hPB
    have hM1 : 0 ≤ (1 + M) ^ n₀ := pow_nonneg (by linarith) _
    calc Cm * (6 * Real.exp (4 * M) * (K₀ * (1 + a t) ^ n₀ * 𝒜 (a t) * Pstar (a t) ^ B))
        = Cm * (6 * K₀) * 𝒜 (a t) * (1 + a t) ^ n₀ * (Real.exp (4 * M) * Pstar (a t) ^ B) := by ring
      _ ≤ Cm * (6 * K₀) * 𝒜 (a t) * (1 + M) ^ n₀ * Real.exp ((2 * B + 4) * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) h6 hPB' (by positivity)

end ThermoBlowup.Conv
