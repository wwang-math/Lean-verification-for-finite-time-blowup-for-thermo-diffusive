/-
# Selection of a trapped trajectory (Steps 1–4 of the proof of Theorem `rc9:main`)

The paper selects the four initial parameters `θ ∈ 𝒬 = [-1,1]^4` by a finite-dimensional
shooting (Ważewski) argument: if every trajectory left the tube, the point of first exit would
define a continuous retraction of the cube onto its boundary, which Brouwer's theorem forbids.

We formalize this argument in an abstract form, for any dimension `n`:

* `cube n` is `[-1,1]^n`, the closed unit ball of the sup norm on `Fin n → ℝ`, and
  `cubeBoundary n` its boundary sphere;
* `NoRetraction n` is Brouwer's no-retraction theorem for `cube n`. It is stated here and used
  as a hypothesis of `ShootingData.exists_trapped`; it is proved in `Brouwer.lean`
  (`noRetraction`);
* `ShootingData n` packages the objects of Steps 1–2 of the proof of `rc9:main`: the relatively
  open domain `𝒟` of the chart trajectories, the selected coordinates `Y`, a continuous function
  `φ` measuring the remaining tube conditions (P1)–(P4) (normalized so that they read `φ ≤ 1`),
  the initial state (Proposition `rc9:initialstate`), continuation while in the tube
  (Step 1, via Proposition `rc9:chart` (d)), strict improvement of (P1)–(P4) on the tube
  (Step 1, via Theorem `uc8:ambient` and Proposition `uc8:weak`) and the outgoing property of
  the selected coordinates (Step 2, via `uc8:outgoing` and `uc8:amp`);
* `ShootingData.exists_trapped` (Steps 3–4): some `θ ∈ 𝒬` has its trajectory in the tube for all
  chart times.

`outgoing_of_sq_deriv` derives the outgoing property in the form used by the paper
("`d/ds Y_i² > 0` whenever `|Y_i| = 1`").
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

open Set Filter Topology Metric

set_option linter.unusedSectionVars false

namespace ThermoBlowup

/-- The cube `[-1,1]^n` (closed unit ball of the sup norm). -/
def cube (n : ℕ) : Set (Fin n → ℝ) := closedBall 0 1

/-- The boundary of the cube (unit sphere of the sup norm). -/
def cubeBoundary (n : ℕ) : Set (Fin n → ℝ) := sphere 0 1

lemma cubeBoundary_subset_cube (n : ℕ) : cubeBoundary n ⊆ cube n := sphere_subset_closedBall

lemma isClosed_cube (n : ℕ) : IsClosed (cube n) := isClosed_closedBall

/-- **Brouwer's no-retraction theorem** for the cube `[-1,1]^n`: there is no continuous map of
the cube onto its boundary which fixes the boundary pointwise. -/
def NoRetraction (n : ℕ) : Prop :=
  ¬ ∃ r : (Fin n → ℝ) → (Fin n → ℝ), ContinuousOn r (cube n) ∧
    MapsTo r (cube n) (cubeBoundary n) ∧ ∀ x ∈ cubeBoundary n, r x = x

/-- **The outgoing property from a derivative condition** (Step 2 of the proof of `rc9:main`):
if `Y(s)` is on the boundary of the cube and, for every coordinate with `|Y_i(s)| = 1`, the
right derivative of `Y_i²` at `s` is positive, then `Y(t)` leaves the cube for `t` slightly
larger than `s`. -/
theorem outgoing_of_sq_deriv {n : ℕ} {Y : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hY : Y s ∈ cubeBoundary n)
    (hder : ∀ i, |Y s i| = 1 → ∃ d > 0, HasDerivWithinAt (fun t => (Y t i) ^ 2) d (Ici s) s) :
    ∃ η > 0, ∀ t ∈ Ioo s (s + η), Y t ∉ cube n := by
  have hnorm : ‖Y s‖ = 1 := by simpa [cubeBoundary] using hY
  -- some coordinate has modulus one
  obtain ⟨i, hi⟩ : ∃ i, |Y s i| = 1 := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ i, ‖Y s i‖ < 1 := fun i => by
      have h1 : ‖Y s i‖ ≤ ‖Y s‖ := norm_le_pi_norm (Y s) i
      rw [Real.norm_eq_abs] at h1 ⊢
      exact lt_of_le_of_ne (by linarith) (hcon i)
    have := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr hlt
    linarith
  obtain ⟨d, hd, hderiv⟩ := hder i hi
  -- the slopes of `Y_i²` from the right tend to `d > 0`
  have hslope : Tendsto (slope (fun t => (Y t i) ^ 2) s) (𝓝[>] s) (𝓝 d) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    refine h.mono_left (nhdsWithin_mono _ ?_)
    intro t ht
    exact ⟨mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)),
      fun h => (ne_of_gt (mem_Ioi.mp ht)) (mem_singleton_iff.mp h)⟩
  have hev : ∀ᶠ t in 𝓝[>] s, 0 < slope (fun t => (Y t i) ^ 2) s t :=
    hslope.eventually (lt_mem_nhds hd)
  obtain ⟨η, hη, hηsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  refine ⟨η - s, by linarith [mem_Ioi.mp hη], fun t ht => ?_⟩
  have hts : s < t := ht.1
  have hpos : 0 < slope (fun t => (Y t i) ^ 2) s t := hηsub ⟨ht.1, by linarith [ht.2]⟩
  rw [slope_def_field] at hpos
  have hsq : (Y s i) ^ 2 < (Y t i) ^ 2 := by
    have := (div_pos_iff.mp hpos)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hsi : (Y s i) ^ 2 = 1 := by rw [← sq_abs, hi]; norm_num
  have habs : 1 < |Y t i| := by
    have h1 : 1 < (Y t i) ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have : |Y t i| ^ 2 ≤ 1 := by
      have := abs_nonneg (Y t i)
      nlinarith
    rw [sq_abs] at this
    linarith
  intro hQ
  have h1 : ‖Y t‖ ≤ 1 := by simpa [cube] using hQ
  have h2 : ‖Y t i‖ ≤ ‖Y t‖ := norm_le_pi_norm (Y t) i
  rw [Real.norm_eq_abs] at h2
  linarith

/-- The abstract input of the selection argument (Steps 1–2 of the proof of `rc9:main`). -/
structure ShootingData (n : ℕ) where
  /-- the initial chart time -/
  s₀ : ℝ
  /-- the domain `𝒟 = {(θ, s) : s₀ ≤ s < s_max(θ)}` of the chart trajectories -/
  D : Set ((Fin n → ℝ) × ℝ)
  /-- the selected coordinates `Y = (𝔞₁/Δ♭, 𝔞₂/Δ♭, P 𝔷_f/(ε_f Δ), q_amp/(ε_amp P Δ))` -/
  Y : (Fin n → ℝ) → ℝ → (Fin n → ℝ)
  /-- the remaining tube conditions (P1)–(P4), normalized to read `φ ≤ 1` -/
  φ : (Fin n → ℝ) → ℝ → ℝ
  mem_init : ∀ θ ∈ cube n, (θ, s₀) ∈ D
  /-- `𝒟` is relatively open in `𝒬 × [s₀, ∞)` (Proposition `rc9:chart` (e)) -/
  relOpen : ∀ p ∈ D, p.1 ∈ cube n →
    ∃ U ∈ 𝓝 p, ∀ q ∈ U, q.1 ∈ cube n → s₀ ≤ q.2 → q ∈ D
  /-- continuity of the tube quantities on `𝒟` (Propositions `rc9:chart` (e), `rc9:cont`) -/
  contY : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => Y p.1 p.2) D
  contφ : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => φ p.1 p.2) D
  /-- initial state (Proposition `rc9:initialstate`) -/
  Y_init : ∀ θ ∈ cube n, Y θ s₀ = θ
  φ_init : ∀ θ ∈ cube n, φ θ s₀ ≤ 1
  /-- Step 1: a trajectory staying in the tube on `[s₀, s)` exists at time `s` -/
  exists_of_tube : ∀ θ ∈ cube n, ∀ s > s₀,
    (∀ t ∈ Ico s₀ s, (θ, t) ∈ D ∧ Y θ t ∈ cube n ∧ φ θ t ≤ 1) → (θ, s) ∈ D
  /-- Step 1: on the tube, (P1)–(P4) hold with strict inequality -/
  strict : ∀ θ ∈ cube n, ∀ s ≥ s₀,
    (∀ t ∈ Icc s₀ s, (θ, t) ∈ D ∧ Y θ t ∈ cube n ∧ φ θ t ≤ 1) → φ θ s < 1
  /-- Step 2 (Theorem `uc8:outgoing`, Proposition `uc8:amp`): if the tube conditions hold on
  `[s₀, s]` and `|Y_i(s)| = 1`, then `d/ds Y_i² > 0` at `s` (right derivative) -/
  outgoing : ∀ θ ∈ cube n, ∀ s ≥ s₀,
    (∀ t ∈ Icc s₀ s, (θ, t) ∈ D ∧ Y θ t ∈ cube n ∧ φ θ t ≤ 1) →
      ∀ i, |Y θ s i| = 1 → ∃ d > 0, HasDerivWithinAt (fun t => (Y θ t i) ^ 2) d (Ici s) s

namespace ShootingData

variable {n : ℕ} (S : ShootingData n)

/-- The tube conditions (P1)–(P5) at time `t` (including existence of the trajectory). -/
def tube (θ : Fin n → ℝ) (t : ℝ) : Prop :=
  (θ, t) ∈ S.D ∧ S.Y θ t ∈ cube n ∧ S.φ θ t ≤ 1

/-- The tube conditions on `[s₀, s]`. -/
def good (θ : Fin n → ℝ) (s : ℝ) : Prop := ∀ t ∈ Icc S.s₀ s, S.tube θ t

/-- The set of `s ≥ s₀` up to which the tube conditions hold. -/
def goodSet (θ : Fin n → ℝ) : Set ℝ := {s | S.s₀ ≤ s ∧ S.good θ s}

/-- The exit time `s_*(θ) = sup {s : (P1)–(P5) hold on [s₀, s]}`. -/
noncomputable def exitTime (θ : Fin n → ℝ) : ℝ := sSup (S.goodSet θ)

variable {S}

lemma tube_init {θ : Fin n → ℝ} (hθ : θ ∈ cube n) : S.tube θ S.s₀ :=
  ⟨S.mem_init θ hθ, by rw [S.Y_init θ hθ]; exact hθ, S.φ_init θ hθ⟩

lemma good_init {θ : Fin n → ℝ} (hθ : θ ∈ cube n) : S.good θ S.s₀ := by
  intro t ht
  rw [show t = S.s₀ from le_antisymm ht.2 ht.1]
  exact tube_init hθ

lemma good_mono {θ : Fin n → ℝ} {s s' : ℝ} (h : S.good θ s) (hs : s' ≤ s) : S.good θ s' :=
  fun t ht => h t ⟨ht.1, le_trans ht.2 hs⟩

/-- The outgoing property in the form used below: a trajectory reaching the boundary of the
cube from inside the tube leaves the cube immediately afterwards. -/
lemma exit_of_boundary {θ : Fin n → ℝ} (hθ : θ ∈ cube n) {s : ℝ} (hs : S.s₀ ≤ s)
    (hg : ∀ t ∈ Icc S.s₀ s, (θ, t) ∈ S.D ∧ S.Y θ t ∈ cube n ∧ S.φ θ t ≤ 1)
    (hY : S.Y θ s ∈ cubeBoundary n) :
    ∃ η > 0, ∀ t ∈ Ioo s (s + η), (θ, t) ∈ S.D → S.Y θ t ∉ cube n := by
  obtain ⟨η, hη, h⟩ := outgoing_of_sq_deriv hY (S.outgoing θ hθ s hs hg)
  exact ⟨η, hη, fun t ht _ => h t ht⟩

lemma goodSet_nonempty {θ : Fin n → ℝ} (hθ : θ ∈ cube n) : (S.goodSet θ).Nonempty :=
  ⟨S.s₀, le_rfl, good_init hθ⟩

lemma goodSet_bddAbove {θ : Fin n → ℝ} (hnot : ∃ s ≥ S.s₀, ¬ S.tube θ s) :
    BddAbove (S.goodSet θ) := by
  obtain ⟨s₁, hs₁, hn⟩ := hnot
  refine ⟨s₁, fun s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hn (hs.2 s₁ ⟨hs₁, hlt.le⟩)

section Exit

variable {θ : Fin n → ℝ} (hθ : θ ∈ cube n) (hnot : ∃ s ≥ S.s₀, ¬ S.tube θ s)
include hθ hnot

lemma le_exitTime : S.s₀ ≤ S.exitTime θ :=
  le_csSup (goodSet_bddAbove hnot) ⟨le_rfl, good_init hθ⟩

lemma le_exitTime_of_good {s : ℝ} (hs : S.s₀ ≤ s) (hg : S.good θ s) : s ≤ S.exitTime θ :=
  le_csSup (goodSet_bddAbove hnot) ⟨hs, hg⟩

lemma tube_of_lt_exitTime {t : ℝ} (ht0 : S.s₀ ≤ t) (ht : t < S.exitTime θ) : S.tube θ t := by
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup (goodSet_nonempty hθ) ht
  exact hs.2 t ⟨ht0, hts.le⟩

/-- Claim 1: the tube conditions hold up to and including the exit time. -/
lemma good_exitTime : S.good θ (S.exitTime θ) := by
  set e := S.exitTime θ with he
  have he0 : S.s₀ ≤ e := le_exitTime hθ hnot
  intro t ht
  rcases ht.2.lt_or_eq with hlt | heq
  · exact tube_of_lt_exitTime hθ hnot ht.1 hlt
  · rw [heq]
    rcases he0.lt_or_eq with hgt | heq0
    · -- `e > s₀`: existence, then closedness of the tube conditions
      have hIco : ∀ t ∈ Ico S.s₀ e, S.tube θ t := fun t ht =>
        tube_of_lt_exitTime hθ hnot ht.1 ht.2
      have hD : (θ, e) ∈ S.D := S.exists_of_tube θ hθ e hgt hIco
      have hmaps : MapsTo (fun t : ℝ => (θ, t)) {t | (θ, t) ∈ S.D} S.D := fun t ht => ht
      have hcY : ContinuousWithinAt (fun t => S.Y θ t) (Ico S.s₀ e) e :=
        ((S.contY.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
          e hD).mono fun t ht => (hIco t ht).1
      have hcφ : ContinuousWithinAt (fun t => S.φ θ t) (Ico S.s₀ e) e :=
        ((S.contφ.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
          e hD).mono fun t ht => (hIco t ht).1
      have hcl : e ∈ closure (Ico S.s₀ e) := by
        rw [closure_Ico hgt.ne]; exact ⟨hgt.le, le_rfl⟩
      refine ⟨hD, ?_, ?_⟩
      · have h1 := hcY.mem_closure_image hcl
        have h2 : (fun t => S.Y θ t) '' Ico S.s₀ e ⊆ cube n := by
          rintro _ ⟨t, ht, rfl⟩; exact (hIco t ht).2.1
        exact (closure_minimal h2 (isClosed_cube n)) h1
      · have h1 := hcφ.mem_closure_image hcl
        have h2 : (fun t => S.φ θ t) '' Ico S.s₀ e ⊆ Iic 1 := by
          rintro _ ⟨t, ht, rfl⟩; exact (hIco t ht).2.2
        exact (closure_minimal h2 isClosed_Iic) h1
    · rw [← heq0]; exact tube_init hθ

end Exit

/-- Near a point of `𝒟` over the cube where `‖Y‖ < 1` and `φ < 1`, these strict conditions and
membership in `𝒟` persist (for parameters in the cube and times `≥ s₀`). -/
lemma nhds_strict {p : (Fin n → ℝ) × ℝ} (hp : p ∈ S.D) (hp1 : p.1 ∈ cube n)
    (hY : ‖S.Y p.1 p.2‖ < 1) (hφ : S.φ p.1 p.2 < 1) :
    ∃ W ∈ 𝓝 p, ∀ q ∈ W, q.1 ∈ cube n → S.s₀ ≤ q.2 →
      q ∈ S.D ∧ ‖S.Y q.1 q.2‖ < 1 ∧ S.φ q.1 q.2 < 1 := by
  obtain ⟨U, hU, hUD⟩ := S.relOpen p hp hp1
  have h1 : {q : (Fin n → ℝ) × ℝ | ‖S.Y q.1 q.2‖ < 1} ∈ 𝓝[S.D] p := by
    have hopen : IsOpen {y : Fin n → ℝ | ‖y‖ < 1} := isOpen_lt continuous_norm continuous_const
    exact (S.contY p hp).preimage_mem_nhdsWithin (hopen.mem_nhds hY)
  have h2 : {q : (Fin n → ℝ) × ℝ | S.φ q.1 q.2 < 1} ∈ 𝓝[S.D] p :=
    (S.contφ p hp).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hφ)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem h1 h2)
  refine ⟨U ∩ V, inter_mem hU hV, fun q hq hq1 hq2 => ?_⟩
  have hqD := hUD q hq.1 hq1 hq2
  exact ⟨hqD, (hVsub ⟨hq.2, hqD⟩).1, (hVsub ⟨hq.2, hqD⟩).2⟩

/-- Near a point of `𝒟` over the cube where `‖Y‖ > 1`, this persists. -/
lemma nhds_outside {p : (Fin n → ℝ) × ℝ} (hp : p ∈ S.D) (hp1 : p.1 ∈ cube n)
    (hY : 1 < ‖S.Y p.1 p.2‖) :
    ∃ W ∈ 𝓝 p, ∀ q ∈ W, q.1 ∈ cube n → S.s₀ ≤ q.2 → q ∈ S.D ∧ 1 < ‖S.Y q.1 q.2‖ := by
  obtain ⟨U, hU, hUD⟩ := S.relOpen p hp hp1
  have h1 : {q : (Fin n → ℝ) × ℝ | 1 < ‖S.Y q.1 q.2‖} ∈ 𝓝[S.D] p := by
    have hopen : IsOpen {y : Fin n → ℝ | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    exact (S.contY p hp).preimage_mem_nhdsWithin (hopen.mem_nhds hY)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h1
  refine ⟨U ∩ V, inter_mem hU hV, fun q hq hq1 hq2 => ?_⟩
  have hqD := hUD q hq.1 hq1 hq2
  exact ⟨hqD, hVsub ⟨hq.2, hqD⟩⟩

/-- A neighbourhood of `(θ, t)` contains `{θ} × (t - δ, t + δ)` for some `δ > 0`. -/
lemma exists_delta_of_mem_nhds {θ : Fin n → ℝ} {t : ℝ} {W : Set ((Fin n → ℝ) × ℝ)}
    (hW : W ∈ 𝓝 (θ, t)) : ∃ δ > 0, ∀ t', |t' - t| < δ → (θ, t') ∈ W := by
  have hc : Continuous fun t' : ℝ => (θ, t') := continuous_const.prodMk continuous_id
  have := hc.continuousAt.preimage_mem_nhds (x := t) hW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp this
  exact ⟨δ, hδ, fun t' ht' => hball (by simpa [Real.dist_eq] using ht')⟩

section Exit2

variable {θ : Fin n → ℝ} (hθ : θ ∈ cube n) (hnot : ∃ s ≥ S.s₀, ¬ S.tube θ s)
include hθ hnot

/-- Claim 2: at the exit time the selected coordinates lie on the boundary of the cube. -/
lemma exitTime_mem_boundary : S.Y θ (S.exitTime θ) ∈ cubeBoundary n := by
  set e := S.exitTime θ with he
  have hg := good_exitTime hθ hnot
  have he0 : S.s₀ ≤ e := le_exitTime hθ hnot
  obtain ⟨hD, hQ, -⟩ := hg e ⟨he0, le_rfl⟩
  have hφ : S.φ θ e < 1 := S.strict θ hθ e he0 hg
  by_contra hbd
  have hY : ‖S.Y θ e‖ < 1 := by
    have h1 : ‖S.Y θ e‖ ≤ 1 := by simpa [cube] using hQ
    have h2 : ‖S.Y θ e‖ ≠ 1 := fun h => hbd (by simpa [cubeBoundary] using h)
    exact lt_of_le_of_ne h1 h2
  obtain ⟨W, hW, hWp⟩ := nhds_strict (p := (θ, e)) hD hθ hY hφ
  obtain ⟨δ, hδ, hδW⟩ := exists_delta_of_mem_nhds hW
  have hgood : S.good θ (e + δ / 2) := by
    intro t ht
    rcases le_or_gt t e with hte | hte
    · exact hg t ⟨ht.1, hte⟩
    · have hdist : |t - e| < δ := by
        rw [abs_lt]; constructor <;> linarith [ht.2]
      obtain ⟨h1, h2, h3⟩ := hWp (θ, t) (hδW t hdist) hθ ht.1
      exact ⟨h1, by simpa [cube] using h2.le, h3.le⟩
  have := le_exitTime_of_good hθ hnot (by linarith) hgood
  linarith

/-- Claim 4: strictly before the exit time (and after `s₀`) the trajectory is in the open cube. -/
lemma norm_lt_one_of_lt_exitTime {t : ℝ} (ht0 : S.s₀ < t) (ht : t < S.exitTime θ) :
    ‖S.Y θ t‖ < 1 := by
  have htube := tube_of_lt_exitTime hθ hnot ht0.le ht
  have hgood : S.good θ t := fun t' ht' =>
    tube_of_lt_exitTime hθ hnot ht'.1 (lt_of_le_of_lt ht'.2 ht)
  have h1 : ‖S.Y θ t‖ ≤ 1 := by simpa [cube] using htube.2.1
  refine lt_of_le_of_ne h1 fun heq => ?_
  obtain ⟨η, hη, hout⟩ := exit_of_boundary hθ ht0.le hgood (by simpa [cubeBoundary] using heq)
  set t' := t + min η (S.exitTime θ - t) / 2 with ht'
  have hm : 0 < min η (S.exitTime θ - t) := lt_min hη (by linarith)
  have hm1 : min η (S.exitTime θ - t) ≤ η := min_le_left _ _
  have hm2 : min η (S.exitTime θ - t) ≤ S.exitTime θ - t := min_le_right _ _
  have htube' := tube_of_lt_exitTime hθ hnot (show S.s₀ ≤ t' by linarith) (by linarith)
  exact hout t' ⟨by linarith, by linarith⟩ htube'.1 htube'.2.1

end Exit2

/-- Claim 3: trajectories starting on the boundary exit immediately. -/
lemma exitTime_eq_of_boundary {θ : Fin n → ℝ} (hθ : θ ∈ cubeBoundary n)
    (hnot : ∃ s ≥ S.s₀, ¬ S.tube θ s) : S.exitTime θ = S.s₀ := by
  have hθQ := cubeBoundary_subset_cube n hθ
  have he0 := le_exitTime hθQ hnot
  refine le_antisymm ?_ he0
  by_contra hlt
  push Not at hlt
  obtain ⟨η, hη, hout⟩ := exit_of_boundary hθQ le_rfl (good_init hθQ)
    (by rw [S.Y_init θ hθQ]; exact hθ)
  set t' := S.s₀ + min η (S.exitTime θ - S.s₀) / 2 with ht'
  have hm : 0 < min η (S.exitTime θ - S.s₀) := lt_min hη (by linarith)
  have hm1 : min η (S.exitTime θ - S.s₀) ≤ η := min_le_left _ _
  have hm2 : min η (S.exitTime θ - S.s₀) ≤ S.exitTime θ - S.s₀ := min_le_right _ _
  have htube := tube_of_lt_exitTime hθQ hnot (show S.s₀ ≤ t' by linarith) (by linarith)
  exact hout t' ⟨by linarith, by linarith⟩ htube.1 htube.2.1

/-- Under the contradiction hypothesis, the exit time is continuous on the cube (Step 3). -/
lemma continuousOn_exitTime (hall : ∀ θ ∈ cube n, ∃ s ≥ S.s₀, ¬ S.tube θ s) :
    ContinuousOn S.exitTime (cube n) := by
  intro θ₀ hθ₀
  set e₀ := S.exitTime θ₀ with he₀
  have hg₀ := good_exitTime hθ₀ (hall θ₀ hθ₀)
  have he₀s := le_exitTime hθ₀ (hall θ₀ hθ₀)
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · -- lower semicontinuity
    intro a ha
    by_cases has : a < S.s₀
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact lt_of_lt_of_le has (le_exitTime hθ (hall θ hθ))
    push Not at has
    set s₁ := (a + e₀) / 2 with hs₁
    have hs₁a : a < s₁ := by linarith
    have hs₁e : s₁ < e₀ := by linarith
    have hs₁0 : S.s₀ ≤ s₁ := by linarith
    have he₀gt : S.s₀ < e₀ := by linarith
    -- at every `t ∈ [s₀, s₁]`, the strict conditions hold for `θ₀`
    have hstrictpt : ∀ t ∈ Icc S.s₀ s₁, ∃ W ∈ 𝓝 (θ₀, t), ∀ q ∈ W, q.1 ∈ cube n → S.s₀ ≤ q.2 →
        q ∈ S.D ∧ ‖S.Y q.1 q.2‖ < 1 ∧ S.φ q.1 q.2 < 1 := by
      intro t ht
      have htube := tube_of_lt_exitTime hθ₀ (hall θ₀ hθ₀) ht.1 (lt_of_le_of_lt ht.2 hs₁e)
      have hgood : S.good θ₀ t := fun t' ht' =>
        tube_of_lt_exitTime hθ₀ (hall θ₀ hθ₀) ht'.1 (by linarith [ht'.2, ht.2])
      have hY : ‖S.Y θ₀ t‖ < 1 := by
        rcases ht.1.lt_or_eq with h | h
        · exact norm_lt_one_of_lt_exitTime hθ₀ (hall θ₀ hθ₀) h (by linarith [ht.2])
        · -- `t = s₀`: the initial point is interior, since otherwise `e₀ = s₀`
          rw [← h, S.Y_init θ₀ hθ₀]
          have h1 : ‖θ₀‖ ≤ 1 := by simpa [cube] using hθ₀
          refine lt_of_le_of_ne h1 fun heq => ?_
          have := exitTime_eq_of_boundary (S := S) (by simpa [cubeBoundary] using heq)
            (hall θ₀ hθ₀)
          linarith
      exact nhds_strict (p := (θ₀, t)) htube.1 hθ₀ hY (S.strict θ₀ hθ₀ t ht.1 hgood)
    choose! W hW hWp using hstrictpt
    set N := ⋃ t ∈ Icc S.s₀ s₁, interior (W t) with hN
    have hNo : IsOpen N := isOpen_biUnion fun t _ => isOpen_interior
    have hsub : ({θ₀} : Set (Fin n → ℝ)) ×ˢ Icc S.s₀ s₁ ⊆ N := by
      rintro ⟨θ, t⟩ ⟨hθ, ht⟩
      have hθ' : θ = θ₀ := hθ
      subst hθ'
      exact mem_biUnion ht (mem_interior_iff_mem_nhds.mpr (hW t ht))
    obtain ⟨u, v, hu, -, hθu, hv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hNo hsub
    filter_upwards [nhdsWithin_le_nhds (hu.mem_nhds (hθu rfl)), self_mem_nhdsWithin]
      with θ hθ hθQ
    have hgood : S.good θ s₁ := by
      intro t ht
      have hmem : (θ, t) ∈ N := huv ⟨hθ, hv ht⟩
      rw [hN, mem_iUnion₂] at hmem
      obtain ⟨t', ht', hint⟩ := hmem
      obtain ⟨h1, h2, h3⟩ := hWp t' ht' (θ, t) (interior_subset hint) hθQ ht.1
      exact ⟨h1, by simpa [cube] using h2.le, h3.le⟩
    exact lt_of_lt_of_le hs₁a (le_exitTime_of_good hθQ (hall θ hθQ) hs₁0 hgood)
  · -- upper semicontinuity
    intro b hb
    obtain ⟨η, hη, hout⟩ := exit_of_boundary hθ₀ he₀s hg₀
      (exitTime_mem_boundary hθ₀ (hall θ₀ hθ₀))
    obtain ⟨U, hU, hUD⟩ := S.relOpen (θ₀, e₀) (hg₀ e₀ ⟨he₀s, le_rfl⟩).1 hθ₀
    obtain ⟨δ, hδ, hδU⟩ := exists_delta_of_mem_nhds hU
    set m := min (min (b - e₀) η) δ with hm
    have hm0 : 0 < m := lt_min (lt_min (by linarith) hη) hδ
    have hm1 : m ≤ b - e₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hm2 : m ≤ η := le_trans (min_le_left _ _) (min_le_right _ _)
    have hm3 : m ≤ δ := min_le_right _ _
    set t₁ := e₀ + m / 2 with ht₁
    have hD₁ : (θ₀, t₁) ∈ S.D :=
      hUD _ (hδU t₁ (by rw [abs_lt]; constructor <;> linarith)) hθ₀ (by simp; linarith)
    have hout₁ : S.Y θ₀ t₁ ∉ cube n := hout t₁ ⟨by linarith, by linarith⟩ hD₁
    have hY₁ : 1 < ‖S.Y θ₀ t₁‖ := by
      simpa [cube] using hout₁
    obtain ⟨W, hW, hWp⟩ := nhds_outside (p := (θ₀, t₁)) hD₁ hθ₀ hY₁
    have hc : Continuous fun θ : Fin n → ℝ => (θ, t₁) := continuous_id.prodMk continuous_const
    have hpre : {θ | (θ, t₁) ∈ W} ∈ 𝓝 θ₀ := hc.continuousAt.preimage_mem_nhds hW
    filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with θ hθ hθQ
    obtain ⟨-, hY⟩ := hWp (θ, t₁) hθ hθQ (by simp; linarith)
    by_contra hge
    push Not at hge
    have hlt : t₁ < S.exitTime θ := lt_of_lt_of_le (by linarith) hge
    have := (good_exitTime hθQ (hall θ hθQ)) t₁ ⟨by linarith, hlt.le⟩
    have h1 : ‖S.Y θ t₁‖ ≤ 1 := by simpa [cube] using this.2.1
    linarith

/-- **Steps 3–4 of the proof of Theorem `rc9:main`.** Assuming Brouwer's no-retraction theorem,
some initial parameter `θ` in the cube has a trajectory which satisfies the tube conditions for
all chart times `s ≥ s₀`. -/
theorem exists_trapped (hB : NoRetraction n) :
    ∃ θ ∈ cube n, ∀ s ≥ S.s₀, S.tube θ s := by
  by_contra hcon
  push Not at hcon
  apply hB
  have hcont := continuousOn_exitTime (S := S) hcon
  refine ⟨fun θ => S.Y θ (S.exitTime θ), ?_, ?_, ?_⟩
  · have hmaps : MapsTo (fun θ => (θ, S.exitTime θ)) (cube n) S.D := fun θ hθ =>
      (good_exitTime hθ (hcon θ hθ) _ ⟨le_exitTime hθ (hcon θ hθ), le_rfl⟩).1
    exact S.contY.comp (continuousOn_id.prodMk hcont) hmaps
  · intro θ hθ
    exact exitTime_mem_boundary hθ (hcon θ hθ)
  · intro θ hθ
    simp only
    rw [exitTime_eq_of_boundary hθ (hcon θ (cubeBoundary_subset_cube n hθ)),
      S.Y_init θ (cubeBoundary_subset_cube n hθ)]

end ShootingData

end ThermoBlowup
