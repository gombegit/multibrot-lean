/-
Private general-degree Multibrot bounded satellite formalization.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/WdB.lean (Cyc.half,
Cyc.inj_near), MLC/RayLA.lean (log branch) and MLC/Loop.lean (local lift);
Apache-2.0, see reference LICENSE. The present proof replaces square roots
and the two-sign argument with actual d-th roots, connectedness, and exact
cyclic winding. Ordinary single-step degree d is not confused with the
first-return or global covering degree.
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import GeneralMultibrot.Base
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.BoundedCoverWidth
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology Complex
open GeneralMultibrot.PowerCovering GeneralMultibrot.BoundedCoverWidth

namespace GeneralMultibrot.BoundedLocalBranches

/-- The strict derivative of the actual single-step unicritical polynomial. -/
theorem critical_map_strictDeriv (d : ℕ) (c z : ℂ) :
    HasStrictDerivAt (criticalIter d c) ((d : ℂ) * z ^ (d - 1)) z :=
  (hasStrictDerivAt_pow d z).add_const c

/-- The actual unicritical map has no other critical point for d ≥ 2. -/
theorem critical_map_deriv_ne_zero {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    (d : ℂ) * z ^ (d - 1) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hz)

/-- A continuous inverse branch of the polynomial on an open region avoiding
    the critical value is holomorphic with its true inverse derivative. -/
theorem holomorphic_inverse_branch {d : ℕ} (hd : 0 < d) {c : ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hc : c ∉ W) {r : ℂ → ℂ} (hr : ContinuousOn r W)
    (hInv : ∀ w ∈ W, criticalIter d c (r w) = w) {w : ℂ} (hw : w ∈ W) :
    HasStrictDerivAt r (((d : ℂ) * (r w) ^ (d - 1))⁻¹) w := by
  have hne : r w ≠ 0 := fun h0 => hc (by
    rw [← hInv w hw, h0, criticalIter, zero_pow hd.ne', zero_add] at hw
    exact hw)
  exact HasStrictDerivAt.of_local_left_inverse (hr.continuousAt (hW.mem_nhds hw))
    (critical_map_strictDeriv d c (r w)) (critical_map_deriv_ne_zero hd hne)
    (Filter.eventually_of_mem (hW.mem_nhds hw) fun v hv => hInv v hv)

/-- Inverse branches exist on any simply connected open W avoiding c. This
    uses the actual Mathlib covering construction, not an assumed logarithm.
    A globally single-valued logarithm on the punctured plane is never used. -/
theorem exists_holomorphic_inverse_branch {d : ℕ} (hd : 0 < d) {c : ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hsc : IsSimplyConnected W) (hc : c ∉ W) :
    ∃ r : ℂ → ℂ, DifferentiableOn ℂ r W ∧
      ∀ w ∈ W, criticalIter d c (r w) = w := by
  have hn : (0 : ℂ) ∉ (fun w : ℂ => w - c) '' W := by
    rintro ⟨w, hw, he⟩
    exact hc (sub_eq_zero.mp he ▸ hw)
  obtain ⟨r, hr, hpow⟩ := Complex.exists_continuousOn_pow_eq hsc hW
    (continuousOn_id.sub continuousOn_const) hn hd.ne'
  have hInv : ∀ w ∈ W, criticalIter d c (r w) = w := fun w _ => by
    rw [criticalIter, hpow]
    exact sub_add_cancel w c
  exact ⟨r, fun w hw => (holomorphic_inverse_branch hd hW hc hr hInv hw).hasDerivAt.differentiableAt.differentiableWithinAt, hInv⟩

/-- An actual connected lifted noncritical compactum stays in *one* inverse
    branch, for every degree. There is an open neighbourhood O of the entire
    connected set on which the polynomial is a bijection onto W. Unlike the
    quadratic sign argument, this treats all d branches. Compactness of B is
    not required; its preconnectedness and nonemptiness suffice. -/
theorem noncritical_branch_neighborhood {d : ℕ} (hd : 0 < d) {c : ℂ} {W B : Set ℂ}
    (hW : IsOpen W) (hsc : IsSimplyConnected W) (hc : c ∉ W)
    (hB : IsConnected B) (hBW : MapsTo (criticalIter d c) B W) :
    ∃ O : Set ℂ, IsOpen O ∧ B ⊆ O ∧ O ⊆ (criticalIter d c) ⁻¹' W ∧
      BijOn (criticalIter d c) O W := by
  obtain ⟨r, hr, hInv⟩ := exists_holomorphic_inverse_branch hd hW hsc hc
  let f := criticalIter d c
  have hf : Continuous f := by
    change Continuous (fun z : ℂ => z ^ d + c)
    fun_prop
  let A := f ⁻¹' W
  have hAo : IsOpen A := hW.preimage hf
  have hBA : B ⊆ A := hBW
  have hpow : ∀ z ∈ A, z ^ d = (r (f z)) ^ d := fun z hz => by
    have e := hInv (f z) hz
    exact add_right_cancel e.symm
  have hs0 : ∀ z ∈ A, r (f z) ≠ 0 := fun z hz h => hc (by
    have h1 := hInv (f z) hz
    change r (f z) ^ d + c = f z at h1
    rw [h, zero_pow hd.ne', zero_add] at h1
    exact h1 ▸ hz)
  have hrc : ContinuousOn (fun z => r (f z)) A := hr.continuousOn.comp hf.continuousOn fun _ hz => hz
  let ratio : ℂ → ℂ := fun z => z / r (f z)
  have hrat : ContinuousOn ratio A := continuousOn_id.div hrc hs0
  let roots : Set ℂ := {ζ | ζ ^ d = 1}
  have hroots : MapsTo ratio A roots := fun z hz => by
    change (z / r (f z)) ^ d = 1
    rw [div_pow, hpow z hz, div_self (pow_ne_zero _ (hs0 z hz))]
  obtain ⟨z₀, hz₀⟩ := hB.nonempty
  let ζ := ratio z₀
  have hζ : ζ ∈ roots := hroots (hBA hz₀)
  have hconst : ∀ z ∈ B, ratio z = ζ :=
    fun z hz => root_ratio_eqOn hd hB.isPreconnected continuousOn_id (hrc.mono hBA)
      (fun x hx => hpow x (hBA hx)) (fun x hx => hs0 x (hBA hx)) hz₀ z hz
  obtain ⟨U, hU, hUζ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (powerFiber_finite d hd 1 one_ne_zero).isDiscrete ζ hζ
  have hζU : ζ ∈ U := (show ζ ∈ U ∩ roots by rw [hUζ]; exact mem_singleton ζ).1
  let O := A ∩ ratio ⁻¹' U
  have hO : IsOpen O := hrat.isOpen_inter_preimage hAo hU
  have hOζ : ∀ z ∈ O, ratio z = ζ := fun z hz => by
    have h := show ratio z ∈ U ∩ roots from ⟨hz.2, hroots hz.1⟩
    exact mem_singleton_iff.mp (hUζ ▸ h)
  have hζpow : ζ ^ d = 1 := hζ
  refine ⟨O, hO, fun z hz => ⟨hBA hz, by change ratio z ∈ U; rw [hconst z hz]; exact hζU⟩,
    inter_subset_left, fun z hz => hz.1, ?_, ?_⟩
  · intro z hz v hv heq
    have e := (hOζ z hz).trans (hOζ v hv).symm
    change z / r (f z) = v / r (f v) at e
    change f z = f v at heq
    rw [heq] at e
    exact (div_left_inj₀ (hs0 v hv.1)).mp e
  · intro w hw
    let z := ζ * r w
    have hfz : f z = w := by
      change (ζ * r w) ^ d + c = w
      rw [mul_pow, hζpow, one_mul]
      exact hInv w hw
    have hzA : z ∈ A := by
      change f z ∈ W
      rwa [hfz]
    have hzratio : ratio z = ζ := by
      change ζ * r w / r (f z) = ζ
      rw [hfz]
      exact mul_div_cancel_right₀ _ (by simpa [hfz] using hs0 z hzA)
    exact ⟨z, ⟨hzA, by change ratio z ∈ U; rw [hzratio]; exact hζU⟩, hfz⟩

/-! The critical collar: one turn in the preimage requires d turns in the
    target. In vertical-strip coordinates the deck group acts by adding I.
    The normalized logarithmic lift F is assumed to have the actual winding
    F(s+I)=F(s)+I. No assertion about landing, LC, or a formal rotation model
    replaces that explicit winding datum. -/

lemma strip_add_nat_deck {h : ℝ} {s : ℂ} (hs : s ∈ verticalStrip h) (m : ℕ) :
    s + (m : ℂ) * I ∈ verticalStrip h := by
  simpa [verticalStrip] using hs

lemma extend_deck_period {h : ℝ} {F : ℂ → ℂ}
    (hF : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    {s : ℂ} (hs : s ∈ verticalStrip h) (m : ℕ) :
    F (s + (m : ℂ) * I) = F s + (m : ℂ) * I := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show s + ((m + 1 : ℕ) : ℂ) * I = (s + (m : ℂ) * I) + I by push_cast; ring,
      hF _ (strip_add_nat_deck hs m), ih]
    push_cast
    ring

lemma strip_scale_mem {h : ℝ} {d : ℕ} (hd : 0 < d) {s : ℂ}
    (hs : s ∈ verticalStrip (h / d)) : (d : ℂ) * s ∈ verticalStrip h := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < s.re := hs.1
  have h2 : s.re < h / d := hs.2
  change 0 < ((d : ℂ) * s).re ∧ ((d : ℂ) * s).re < h
  simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  exact ⟨mul_pos hd' h1, by rw [mul_comm]; exact (lt_div_iff₀ hd').mp h2⟩

/-- Normalized logarithm of the critical lift. -/
noncomputable def rescaledLog (d : ℕ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  F ((d : ℂ) * s) / (d : ℂ)

/-- The actual lifted ring, with normalized exponential and deck period I. -/
noncomputable def rescaledRing (d : ℕ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  exp ((2 * (Real.pi : ℂ)) * rescaledLog d F s)

lemma rescaledLog_holomorphic {h : ℝ} {d : ℕ} (hd : 0 < d) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStrip h)) :
    DifferentiableOn ℂ (rescaledLog d F) (verticalStrip (h / d)) :=
  (hF.comp (by fun_prop) fun _ hs => strip_scale_mem hd hs).div_const _

lemma rescaledLog_period {h : ℝ} {d : ℕ} (hd : 0 < d) {F : ℂ → ℂ}
    (hF : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    {s : ℂ} (hs : s ∈ verticalStrip (h / d)) :
    rescaledLog d F (s + I) = rescaledLog d F s + I := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold rescaledLog
  rw [mul_add, extend_deck_period hF (strip_scale_mem hd hs) d]
  field_simp

lemma rescaledRing_period {h : ℝ} {d : ℕ} (hd : 0 < d) {F : ℂ → ℂ}
    (hF : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    {s : ℂ} (hs : s ∈ verticalStrip (h / d)) :
    rescaledRing d F (s + I) = rescaledRing d F s := by
  rw [rescaledRing, rescaledLog_period hd hF hs, mul_add, exp_add, exp_two_pi_mul_I, mul_one]
  rfl

/-- Critical-step lift with exact winding one and the smaller source strip
    height h/d. It is a holomorphic ring, and under z^d+c maps to the target
    ring parameterized by d*s. This is the general-degree replacement of the
    square-root construction in WdB.Cyc.half. -/
theorem critical_ring_lift {h : ℝ} {d : ℕ} (hd : 0 < d) {c : ℂ} {F P : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStrip h))
    (hperiod : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    (hLog : ∀ s ∈ verticalStrip h, exp ((2 * (Real.pi : ℂ)) * F s) = P s - c) :
    DifferentiableOn ℂ (rescaledRing d F) (verticalStrip (h / d)) ∧
    (∀ s ∈ verticalStrip (h / d), rescaledRing d F (s + I) = rescaledRing d F s) ∧
    (∀ s ∈ verticalStrip (h / d), criticalIter d c (rescaledRing d F s) = P ((d : ℂ) * s)) ∧
    (∀ s ∈ verticalStrip (h / d), rescaledLog d F (s + I) = rescaledLog d F s + I) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨((rescaledLog_holomorphic hd hF).const_mul _).cexp,
    fun s hs => rescaledRing_period hd hperiod hs, ?_, fun s hs => rescaledLog_period hd hperiod hs⟩
  intro s hs
  unfold criticalIter rescaledRing rescaledLog
  rw [← exp_natCast_mul]
  have e : (d : ℂ) * ((2 * (Real.pi : ℂ)) * (F ((d : ℂ) * s) / (d : ℂ))) =
    (2 * (Real.pi : ℂ)) * F ((d : ℂ) * s) := by field_simp
  rw [e, hLog _ (strip_scale_mem hd hs), sub_add_cancel]


/-- Exact fractional deck translates of the lifted logarithm. Each of the d
    steps is distinct in the cyclic group, rather than merely a choice of
    one inverse branch. -/
lemma rescaledLog_fraction_turn {h : ℝ} {d : ℕ} (hd : 0 < d) {F : ℂ → ℂ}
    (hF : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    {s : ℂ} (hs : s ∈ verticalStrip (h / d)) (j : ℕ) :
    rescaledLog d F (s + (j : ℂ) * I / (d : ℂ)) =
      rescaledLog d F s + (j : ℂ) * I / (d : ℂ) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold rescaledLog
  rw [show (d : ℂ) * (s + (j : ℂ) * I / (d : ℂ)) = (d : ℂ) * s + (j : ℂ) * I by field_simp,
    extend_deck_period hF (strip_scale_mem hd hs) j]
  rw [add_div]

/-- The j-th translated root is exactly the initial root multiplied by the
    j-th power of the canonical primitive d-th root of unity. This fixes the
    branch order and forbids the use of a quadratic two-branch shortcut. -/
theorem rescaledRing_fraction_turn {h : ℝ} {d : ℕ} (hd : 0 < d) {F : ℂ → ℂ}
    (hF : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    {s : ℂ} (hs : s ∈ verticalStrip (h / d)) (j : ℕ) :
    rescaledRing d F (s + (j : ℂ) * I / (d : ℂ)) =
      rescaledRing d F s * (exp (2 * (Real.pi : ℂ) * I / (d : ℂ))) ^ j := by
  rw [rescaledRing, rescaledLog_fraction_turn hd hF hs j, mul_add, exp_add, ← exp_natCast_mul]
  unfold rescaledRing
  congr 2
  ring

/-- Every actual complex preimage of the target point belongs to exactly one
    of the d translated branches of the critical collar. The domain is the
    exact set of branch indices 0 ≤ j < d; the target is the full polynomial
    fiber, not a formal model's root set. -/
theorem critical_ring_sheet_marking {h : ℝ} {d : ℕ} (hd : 0 < d)
    {c : ℂ} {F P : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStrip h))
    (hperiod : ∀ s ∈ verticalStrip h, F (s + I) = F s + I)
    (hLog : ∀ s ∈ verticalStrip h, exp ((2 * (Real.pi : ℂ)) * F s) = P s - c)
    {s : ℂ} (hs : s ∈ verticalStrip (h / d)) :
    BijOn (fun j : ℕ => rescaledRing d F (s + (j : ℂ) * I / (d : ℂ)))
      (Iio d) {z | criticalIter d c z = P ((d : ℂ) * s)} := by
  let : NeZero d := ⟨hd.ne'⟩
  set ζ : ℂ := exp (2 * (Real.pi : ℂ) * I / (d : ℂ))
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  set E := rescaledRing d F s
  have hE : E ≠ 0 := exp_ne_zero _
  have hbase : criticalIter d c E = P ((d : ℂ) * s) :=
    (critical_ring_lift hd hF hperiod hLog).2.2.1 s hs
  have hshift : ∀ j : ℕ, rescaledRing d F (s + (j : ℂ) * I / (d : ℂ)) = E * ζ ^ j :=
    rescaledRing_fraction_turn hd hperiod hs
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    change criticalIter d c (rescaledRing d F (s + (j : ℂ) * I / (d : ℂ))) = _
    rw [hshift, criticalIter, mul_pow, ← pow_mul, mul_comm j d, pow_mul, hζ.pow_eq_one,
      one_pow, mul_one]
    exact hbase
  · intro j hj k hk he
    change rescaledRing d F (s + (j : ℂ) * I / (d : ℂ)) =
      rescaledRing d F (s + (k : ℂ) * I / (d : ℂ)) at he
    rw [hshift, hshift] at he
    exact hζ.pow_inj hj hk (mul_left_cancel₀ hE he)
  · intro w hw
    have hpow : w ^ d = E ^ d := add_right_cancel (hw.trans hbase.symm)
    have hratio : (w / E) ^ d = 1 := by rw [div_pow, hpow, div_self (pow_ne_zero _ hE)]
    obtain ⟨j, hj, hje⟩ := hζ.eq_pow_of_pow_eq_one hratio
    refine ⟨j, hj, ?_⟩
    change rescaledRing d F (s + (j : ℂ) * I / (d : ℂ)) = w
    rw [hshift, hje, mul_comm, div_mul_cancel₀ _ hE]


/-! The preceding logarithmic hypothesis can be obtained from a single
actual degree-one winding witness for the target collar, with no appeal to
continuity at the physical boundary. This closes the global deck-lift
compatibility step on the simply connected strip. -/

lemma exp_fiber_const {T : Type*} [TopologicalSpace T] {A : Set T} {D : T → ℂ}
    (hA : IsPreconnected A) (hD : ContinuousOn D A)
    (hE : ∀ t ∈ A, exp (D t) = 1) {x y : T} (hx : x ∈ A) (hy : y ∈ A) : D x = D y := by
  have hdis : DiscreteTopology (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I : ℂ)) :=
    NormedSpace.discreteTopology_zmultiples _
  refine hA.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I : ℂ) : Set ℂ))
    ⟨hdis⟩ hD (fun t ht => ?_) hx hy
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hE t ht)
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by rw [hn]; simp⟩

/-- Obtain a holomorphic logarithm on an open simply connected complex
    domain by upgrading an actual continuous logarithmic covering lift. -/
theorem holomorphic_log {W : Set ℂ} (hW : IsOpen W) (hsc : IsSimplyConnected W)
    {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p W) (hpn : ∀ s ∈ W, p s ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L W ∧ ∀ s ∈ W, exp (L s) = p s := by
  obtain ⟨L, hL, hEq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hW hp.continuousOn
    (by rintro ⟨s, hs, he⟩; exact hpn s hs he)
  refine ⟨L, fun s hs => ?_, hEq⟩
  have he := (Complex.hasStrictDerivAt_exp (L s)).hasDerivAt
  have hlift : exp ∘ L =ᶠ[𝓝 s] p := Filter.eventually_of_mem (hW.mem_nhds hs) fun v hv => hEq hv
  exact (HasDerivAt.of_comp_left (hL.continuousAt (hW.mem_nhds hs)) he
      (hp.differentiableAt (hW.mem_nhds hs)).hasDerivAt (exp_ne_zero _) hlift).differentiableAt.differentiableWithinAt

lemma strip_convex (h : ℝ) : Convex ℝ (verticalStrip h) :=
  (convex_Ioo 0 h).linear_preimage Complex.reLm

lemma strip_open (h : ℝ) : IsOpen (verticalStrip h) := isOpen_Ioo.preimage continuous_re

lemma strip_add_real_deck {h : ℝ} {s : ℂ} (hs : s ∈ verticalStrip h) (t : ℝ) :
    s + (t : ℂ) * I ∈ verticalStrip h := by
  simpa [verticalStrip] using hs

/-- The normalization F(s+I)=F(s)+I follows from one genuine closed-loop
    winding witness ℓ, defined on the actual geometric loop P(s₀+tI)-c.
    In particular, the integer deck phase cannot be silently changed when
    passing from this one path to the full annular parametrization. -/
theorem normalized_log_from_actual_winding {h : ℝ} {c s₀ : ℂ} {P : ℂ → ℂ} {ℓ : ℝ → ℂ}
    (hs₀ : s₀ ∈ verticalStrip h) (hP : DifferentiableOn ℂ P (verticalStrip h))
    (hPn : ∀ s ∈ verticalStrip h, P s ≠ c)
    (hper : ∀ s ∈ verticalStrip h, P (s + I) = P s)
    (hℓ : ContinuousOn ℓ (Icc (0 : ℝ) 1))
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, exp (ℓ t) = P (s₀ + (t : ℂ) * I) - c)
    (hwind : ℓ 1 = ℓ 0 + 2 * (Real.pi : ℂ) * I) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (verticalStrip h) ∧
      (∀ s ∈ verticalStrip h, exp ((2 * (Real.pi : ℂ)) * F s) = P s - c) ∧
      ∀ s ∈ verticalStrip h, F (s + I) = F s + I := by
  have : ContractibleSpace (verticalStrip h) := (strip_convex h).contractibleSpace ⟨s₀, hs₀⟩
  have hsc : IsSimplyConnected (verticalStrip h) := (inferInstance : SimplyConnectedSpace (verticalStrip h))
  obtain ⟨L, hL, hLE⟩ := holomorphic_log (strip_open h) hsc (hP.sub_const c)
    (fun s hs => sub_ne_zero.mpr (hPn s hs))
  have hLE' : ∀ s ∈ verticalStrip h, exp (L s) = P s - c := hLE
  let D : ℝ → ℂ := fun t => L (s₀ + (t : ℂ) * I) - ℓ t
  have hDc : ContinuousOn D (Icc (0 : ℝ) 1) :=
    (hL.continuousOn.comp (by fun_prop) (fun t _ => strip_add_real_deck hs₀ t)).sub hℓ
  have hDe : ∀ t ∈ Icc (0 : ℝ) 1, exp (D t) = 1 := fun t ht => by
    dsimp [D]
    rw [exp_sub, hLE' _ (strip_add_real_deck hs₀ t), ← hpath t ht, div_self (exp_ne_zero _)]
  have hDconst := exp_fiber_const (convex_Icc (0 : ℝ) 1).isPreconnected hDc hDe
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  have hbase : L (s₀ + I) - L s₀ = 2 * (Real.pi : ℂ) * I := by
    dsimp [D] at hDconst
    simp only [one_mul, zero_mul, add_zero] at hDconst
    linear_combination hDconst + hwind
  let Q : ℂ → ℂ := fun s => L (s + I) - L s
  have hmem : ∀ s ∈ verticalStrip h, s + I ∈ verticalStrip h := fun s hs => by
    simpa using strip_add_real_deck hs 1
  have hQc : ContinuousOn Q (verticalStrip h) :=
    (hL.continuousOn.comp (by fun_prop) hmem).sub hL.continuousOn
  have hQe : ∀ s ∈ verticalStrip h, exp (Q s) = 1 := fun s hs => by
    dsimp [Q]
    rw [exp_sub, hLE' _ (hmem s hs), hLE' _ hs, hper s hs]
    exact div_self (sub_ne_zero.mpr (hPn s hs))
  have hQ : ∀ s ∈ verticalStrip h, L (s + I) - L s = 2 * (Real.pi : ℂ) * I := fun s hs =>
    (exp_fiber_const (strip_convex h).isPreconnected hQc hQe hs hs₀).trans hbase
  let F : ℂ → ℂ := fun s => L s / (2 * (Real.pi : ℂ))
  have hp0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp' : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hp0
  refine ⟨F, hL.div_const _, ?_, ?_⟩
  · intro s hs
    change exp ((2 * (Real.pi : ℂ)) * (L s / (2 * (Real.pi : ℂ)))) = P s - c
    rw [show (2 * (Real.pi : ℂ)) * (L s / (2 * (Real.pi : ℂ))) = L s by field_simp, hLE' _ hs]
  · intro s hs
    have he : L (s + I) = L s + 2 * (Real.pi : ℂ) * I := by linear_combination hQ s hs
    dsimp [F]
    rw [he, add_div]
    congr 1
    field_simp

/-- Critical-ring lift stated directly for the original target ring and an
    actual degree-one winding witness. It produces a holomorphic critical
    collar, exact deck period and all d branches of each actual fiber. -/
theorem critical_ring_from_actual_winding {h : ℝ} {d : ℕ} (hd : 0 < d)
    {c s₀ : ℂ} {P : ℂ → ℂ} {ℓ : ℝ → ℂ}
    (hs₀ : s₀ ∈ verticalStrip h) (hP : DifferentiableOn ℂ P (verticalStrip h))
    (hPn : ∀ s ∈ verticalStrip h, P s ≠ c)
    (hper : ∀ s ∈ verticalStrip h, P (s + I) = P s)
    (hℓ : ContinuousOn ℓ (Icc (0 : ℝ) 1))
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, exp (ℓ t) = P (s₀ + (t : ℂ) * I) - c)
    (hwind : ℓ 1 = ℓ 0 + 2 * (Real.pi : ℂ) * I) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ (rescaledRing d F) (verticalStrip (h / d)) ∧
      (∀ s ∈ verticalStrip (h / d), rescaledRing d F (s + I) = rescaledRing d F s) ∧
      (∀ s ∈ verticalStrip (h / d), criticalIter d c (rescaledRing d F s) = P ((d : ℂ) * s)) ∧
      (∀ s ∈ verticalStrip (h / d), rescaledLog d F (s + I) = rescaledLog d F s + I) ∧
      ∀ s ∈ verticalStrip (h / d), BijOn
        (fun j : ℕ => rescaledRing d F (s + (j : ℂ) * I / (d : ℂ)))
        (Iio d) {z | criticalIter d c z = P ((d : ℂ) * s)} := by
  obtain ⟨F, hF, hLog, hFp⟩ := normalized_log_from_actual_winding hs₀ hP hPn hper hℓ hpath hwind
  obtain ⟨hh, hP', hf, hp'⟩ := critical_ring_lift hd hF hFp hLog
  exact ⟨F, hh, hP', hf, hp', fun s hs => critical_ring_sheet_marking hd hF hFp hLog hs⟩

end GeneralMultibrot.BoundedLocalBranches


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
