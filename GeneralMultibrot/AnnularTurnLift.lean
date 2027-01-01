/-
Private general-degree Multibrot bounded satellite formalization.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/WdA.lean (cov_lift,
cov_uniq, width_le_of_cover), MLC/WdB.lean (turn_lift, turn_le),
MLC/Loop.lean (holomorphic lift), Apache-2.0. The actual covering in
normalized strip coordinates and one marked loop lift are explicit data.
No global deck-period assertion for the lifted ring is assumed.
-/
module
public import GeneralMultibrot.BoundedLocalBranches
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter Topology Complex
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches

namespace GeneralMultibrot.AnnularTurnLift

/-- An actual covering of a plane region by a normalized universal strip.
    The designated peripheral deck transformation is z ↦ z+I. The condition
    `cover` refers to the actual subtype covering map (not merely a map with
    the intended local degree). `deriv_ne` is the unramified holomorphic
    structure in the source strip. It is not asserted that all fibers of P
    consist solely of the translates z+kI. -/
structure AnnularStripCover (h : ℝ) (X : Set ℂ) (P : ℂ → ℂ) : Prop where
  pos : 0 < h
  maps : MapsTo P (verticalStrip h) X
  cover : IsCoveringMap maps.restrict
  holo : DifferentiableOn ℂ P (verticalStrip h)
  deriv_ne : ∀ z ∈ verticalStrip h, deriv P z ≠ 0
  period : ∀ z ∈ verticalStrip h, P (z + I) = P z

variable {h : ℝ} {X : Set ℂ} {P : ℂ → ℂ}

/-- Independent of the other deck transformations that may exist. -/
lemma cover_period_nat (A : AnnularStripCover h X P) {z : ℂ}
    (hz : z ∈ verticalStrip h) (e : ℕ) : P (z + (e : ℂ) * I) = P z := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show z + ((e + 1 : ℕ) : ℂ) * I = (z + (e : ℂ) * I) + I by push_cast; ring,
      A.period _ (strip_add_nat_deck hz e), ih]

/-- Actual covering-space lift from a simply connected vertical strip.
    The specified value of the lift at one point is kept. -/
theorem exists_continuous_lift (A : AnnularStripCover h X P)
    {m : ℝ} {E : ℂ → ℂ} {s₀ a₀ : ℂ}
    (hE : ContinuousOn E (verticalStrip m))
    (hm : MapsTo E (verticalStrip m) X)
    (hs₀ : s₀ ∈ verticalStrip m) (ha₀ : a₀ ∈ verticalStrip h)
    (hbase : P a₀ = E s₀) :
    ∃ T : ℂ → ℂ, ContinuousOn T (verticalStrip m) ∧
      MapsTo T (verticalStrip m) (verticalStrip h) ∧
      (∀ s ∈ verticalStrip m, P (T s) = E s) ∧ T s₀ = a₀ := by
  classical
  have : ContractibleSpace (verticalStrip m) := (strip_convex m).contractibleSpace ⟨s₀, hs₀⟩
  have : LocallyPathConnectedSpace (verticalStrip m) := (strip_open m).locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ := A.cover.existsUnique_continuousMap_lifts
    (⟨fun y : verticalStrip m => (⟨E y, hm y.2⟩ : ↥X),
      (continuousOn_iff_continuous_domRestrict.1 hE).subtype_mk _⟩ : C(verticalStrip m, ↥X))
    (⟨s₀, hs₀⟩ : verticalStrip m) ⟨a₀, ha₀⟩ (Subtype.ext hbase)
  have h2' : ∀ y : verticalStrip m, P (L y) = E y := fun y => congrArg Subtype.val (congrFun h2 y)
  refine ⟨fun y => if hmem : y ∈ verticalStrip m then L ⟨y, hmem⟩ else 0,
    ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : ((verticalStrip m).domRestrict fun y =>
      if hmem : y ∈ verticalStrip m then (L ⟨y, hmem⟩ : ℂ) else 0) = fun y => (L y : ℂ) := by
      ext y
      simp [Set.domRestrict]
    rw [e]
    exact continuous_subtype_val.comp L.continuous
  · simp only [hy, dite_true]
    exact (L ⟨y, hy⟩).2
  · simp only [hy, dite_true, h2']
  · simp only [hs₀, dite_true, h1]

/-- Covering uniqueness on any preconnected parameter domain, including the
    actual path interval. Neither path-connectedness of the landing continua
    nor continuity of P on those continua enters this argument. -/
theorem lift_unique_on (A : AnnularStripCover h X P)
    {U : Type*} [TopologicalSpace U] {C : Set U} (hC : IsPreconnected C)
    {F G : U → ℂ} (hF : ContinuousOn F C) (hG : ContinuousOn G C)
    (hFm : MapsTo F C (verticalStrip h)) (hGm : MapsTo G C (verticalStrip h))
    (hEq : ∀ t ∈ C, P (F t) = P (G t)) {t₀ : U} (ht₀ : t₀ ∈ C)
    (h0 : F t₀ = G t₀) : EqOn F G C := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have h := A.cover.eq_of_comp_eq
    (g₁ := fun y : C => (⟨F y, hFm y.2⟩ : ↥(verticalStrip h)))
    (g₂ := fun y : C => (⟨G y, hGm y.2⟩ : ↥(verticalStrip h)))
    ((continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _)
    ((continuousOn_iff_continuous_domRestrict.1 hG).subtype_mk _)
    (funext fun y => Subtype.ext (hEq y y.2)) ⟨t₀, ht₀⟩ (Subtype.ext h0)
  intro t ht
  exact congrArg Subtype.val (congrFun h ⟨t, ht⟩)

/-- The continuous lift is differentiable, with the exact derivative formula
    through the unramified local inverse of the covering. -/
theorem lift_hasDerivAt (A : AnnularStripCover h X P)
    {m : ℝ} {E T : ℂ → ℂ} (hE : DifferentiableOn ℂ E (verticalStrip m))
    (hTc : ContinuousOn T (verticalStrip m))
    (hTm : MapsTo T (verticalStrip m) (verticalStrip h))
    (hTE : ∀ s ∈ verticalStrip m, P (T s) = E s)
    {s : ℂ} (hs : s ∈ verticalStrip m) :
    HasDerivAt T (deriv E s / deriv P (T s)) s := by
  have he := (hE.differentiableAt ((strip_open m).mem_nhds hs)).hasDerivAt
  have hp := (A.holo.differentiableAt ((strip_open h).mem_nhds (hTm hs))).hasDerivAt
  exact HasDerivAt.of_comp_left (hTc.continuousAt ((strip_open m).mem_nhds hs)) hp he
    (A.deriv_ne _ (hTm hs)) (Filter.eventually_of_mem ((strip_open m).mem_nhds hs) fun v hv => hTE v hv)

/-- The marked loop lift witnesses an actual peripheral turn. The loop itself
    is the closed quotient loop t ↦ E(s₀+tI). A lift is an ordinary continuous
    path in the physical cover's source strip, and its two endpoints specify
    the deck translation. We make *no* supposition about other points in the
    starting fiber. -/
structure MarkedLoopLift (h : ℝ) (P E : ℂ → ℂ) (s₀ a₀ : ℂ) (e : ℕ)
    (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc (0 : ℝ) 1)
  maps : MapsTo γ (Icc (0 : ℝ) 1) (verticalStrip h)
  lifts : ∀ t ∈ Icc (0 : ℝ) 1, P (γ t) = E (s₀ + (t : ℂ) * I)
  start : γ 0 = a₀
  finish : γ 1 = a₀ + (e : ℂ) * I

/-- A single marked actual loop and its endpoint lift force the exact global
    deck period of the holomorphic ring lift. This is the covering-space core
    of the annular turn lemma; existence of the physical cover and correct
    identification of the marked peripheral loop are the explicit geometric
    inputs. -/
theorem annular_turn_lift (A : AnnularStripCover h X P)
    {m : ℝ} {E : ℂ → ℂ} {s₀ a₀ : ℂ} {e : ℕ} {γ : ℝ → ℂ}
    (hE : DifferentiableOn ℂ E (verticalStrip m))
    (hm : MapsTo E (verticalStrip m) X)
    (hEp : ∀ s ∈ verticalStrip m, E (s + I) = E s)
    (hs₀ : s₀ ∈ verticalStrip m) (L : MarkedLoopLift h P E s₀ a₀ e γ) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (verticalStrip m) ∧
      MapsTo T (verticalStrip m) (verticalStrip h) ∧
      (∀ s ∈ verticalStrip m, P (T s) = E s) ∧ T s₀ = a₀ ∧
      ∀ s ∈ verticalStrip m, T (s + I) = T s + (e : ℂ) * I := by
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hone : (1 : ℝ) ∈ Icc 0 1 := by simp
  have ha₀ : a₀ ∈ verticalStrip h := L.start ▸ L.maps hzero
  have hbase : P a₀ = E s₀ := by simpa [L.start] using L.lifts 0 hzero
  obtain ⟨T, hTc, hTm, hTE, hT0⟩ := exists_continuous_lift A hE.continuousOn hm hs₀ ha₀ hbase
  have hTd : DifferentiableOn ℂ T (verticalStrip m) := fun s hs =>
    (lift_hasDerivAt A hE hTc hTm hTE hs).differentiableAt.differentiableWithinAt
  -- On the closed real path interval, the given actual path lift equals the
  -- restriction of the independently constructed global continuous lift.
  have hpathEq : EqOn (fun t : ℝ => T (s₀ + (t : ℂ) * I)) γ (Icc (0 : ℝ) 1) := by
    refine lift_unique_on A (convex_Icc (0 : ℝ) 1).isPreconnected
      (hTc.comp (by fun_prop) fun t _ => strip_add_real_deck hs₀ t) L.cont
      (fun t _ => hTm (strip_add_real_deck hs₀ t)) L.maps
      (fun t ht => (hTE _ (strip_add_real_deck hs₀ t)).trans (L.lifts t ht).symm)
      hzero ?_
    simpa [L.start] using hT0
  have hfirst : T (s₀ + I) = T s₀ + (e : ℂ) * I := by
    simpa [L.finish, hT0] using hpathEq hone
  have hshift : ∀ s ∈ verticalStrip m, s + I ∈ verticalStrip m := fun s hs => by
    simpa using strip_add_real_deck hs 1
  have hperiod : EqOn (fun s => T (s + I)) (fun s => T s + (e : ℂ) * I) (verticalStrip m) := by
    refine lift_unique_on A (strip_convex m).isPreconnected
      (hTc.comp (by fun_prop) hshift) (hTc.add continuousOn_const)
      (fun s hs => hTm (hshift s hs)) (fun s hs => strip_add_nat_deck (hTm hs) e)
      (fun s hs => ?_) hs₀ hfirst
    rw [hTE _ (hshift s hs), cover_period_nat A (hTm hs) e, hTE s hs, hEp s hs]
  exact ⟨T, hTd, hTm, hTE, hT0, fun s hs => hperiod hs⟩

/-- Actual annular turn inequality: a holomorphic ring with marked positive
    peripheral degree e cannot have strip height exceeding h/e. We do not
    postulate the existence of a holomorphic periodic lift; the preceding
    theorem constructs it and `strip_degree_bound` proves the analytic bound. -/
theorem annular_turn_height (A : AnnularStripCover h X P)
    {m : ℝ} {E : ℂ → ℂ} {s₀ a₀ : ℂ} {e : ℕ} {γ : ℝ → ℂ}
    (he : 0 < e) (hE : DifferentiableOn ℂ E (verticalStrip m))
    (hm : MapsTo E (verticalStrip m) X)
    (hEp : ∀ s ∈ verticalStrip m, E (s + I) = E s)
    (hs₀ : s₀ ∈ verticalStrip m) (L : MarkedLoopLift h P E s₀ a₀ e γ) :
    (e : ℝ) * m ≤ h := by
  obtain ⟨T, hTd, hTm, _, _, hTp⟩ := annular_turn_lift A hE hm hEp hs₀ L
  have hm' : 0 < m := lt_trans hs₀.1 hs₀.2
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  exact strip_degree_bound hm' he' hTd hTm (by simpa using hTp)

/-- Critical branch width comparison, replacing `w₀ ≤ 2 W₁` by
    `w₀ ≤ d W₁`. The target ring's actual degree-one logarithm, its critical
    ring's inclusion in the source covering region X, and the actual marked
    degree-one loop lift are the topological/geometry inputs. -/
theorem critical_step_width (A : AnnularStripCover h X P)
    {m : ℝ} {d : ℕ} (hd : 0 < d) {c s₀ a₀ : ℂ} {F R : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStrip m))
    (hper : ∀ s ∈ verticalStrip m, F (s + I) = F s + I)
    (hLog : ∀ s ∈ verticalStrip m, exp ((2 * (Real.pi : ℂ)) * F s) = R s - c)
    (hE : MapsTo (rescaledRing d F) (verticalStrip (m / d)) X)
    (hs₀ : s₀ ∈ verticalStrip (m / d))
    (L : MarkedLoopLift h P (rescaledRing d F) s₀ a₀ 1 γ) :
    1 / h ≤ (d : ℝ) * (1 / m) := by
  obtain ⟨hEd, hEp, _, _⟩ := critical_ring_lift hd hF hper hLog
  have hheight := annular_turn_height A Nat.one_pos hEd hE hEp hs₀ L
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : 0 < m := (div_pos_iff.mp (lt_trans hs₀.1 hs₀.2)).resolve_right
    (fun hn => not_lt_of_ge hd'.le hn.2) |>.1
  have hbound : m / (d : ℝ) ≤ h := by simpa using hheight
  calc
    1 / h ≤ 1 / (m / (d : ℝ)) := one_div_le_one_div_of_le (div_pos hm' hd') hbound
    _ = (d : ℝ) * (1 / m) := by field_simp


/-- Noncritical ring lift through the actual single-step polynomial. A full
    one-turn target loop in a simply connected open W avoiding the critical
    value has trivial monodromy on each of the d inverse branches. This
    theorem proves global period one after choosing the actual starting root.
    The region W and inclusion of the marked loop in it are geometric data;
    existence and period of the lift are conclusions. -/
theorem noncritical_ring_lift {d : ℕ} (hd : 0 < d) {c s₀ a₀ : ℂ}
    {m : ℝ} {R : ℂ → ℂ} {W : Set ℂ}
    (hR : DifferentiableOn ℂ R (verticalStrip m))
    (hRn : ∀ s ∈ verticalStrip m, R s ≠ c)
    (hRp : ∀ s ∈ verticalStrip m, R (s + I) = R s)
    (hs₀ : s₀ ∈ verticalStrip m) (hbase : criticalIter d c a₀ = R s₀)
    (hWo : IsOpen W) (hWsc : IsSimplyConnected W) (hWn : c ∉ W)
    (hloopW : ∀ t ∈ Icc (0 : ℝ) 1, R (s₀ + (t : ℂ) * I) ∈ W) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (verticalStrip m) ∧
      (∀ s ∈ verticalStrip m, criticalIter d c (E s) = R s) ∧
      E s₀ = a₀ ∧ ∀ s ∈ verticalStrip m, E (s + I) = E s := by
  have : ContractibleSpace (verticalStrip m) := (strip_convex m).contractibleSpace ⟨s₀, hs₀⟩
  have hsc : IsSimplyConnected (verticalStrip m) := (inferInstance : SimplyConnectedSpace (verticalStrip m))
  have hna : (0 : ℂ) ∉ (fun s : ℂ => R s - c) '' verticalStrip m := by
    rintro ⟨s, hs, hse⟩
    exact hRn s hs (sub_eq_zero.mp hse)
  obtain ⟨r, hrc, hrpow⟩ := Complex.exists_continuousOn_pow_eq hsc (strip_open m)
    (hR.continuousOn.sub continuousOn_const) hna hd.ne'
  have hrpow' : ∀ s, r s ^ d = R s - c := hrpow
  have hrne : ∀ s ∈ verticalStrip m, r s ≠ 0 := fun s hs h0 => by
    have h := hrpow' s
    rw [h0, zero_pow hd.ne'] at h
    exact hRn s hs (sub_eq_zero.mp h.symm)
  let α : ℂ := a₀ / r s₀
  have hα : α ^ d = 1 := by
    dsimp [α]
    rw [div_pow, eq_sub_of_add_eq hbase, ← hrpow' s₀, div_self (pow_ne_zero _ (hrne s₀ hs₀))]
  let E : ℂ → ℂ := fun s => α * r s
  have hEc : ContinuousOn E (verticalStrip m) := continuousOn_const.mul hrc
  have hE0 : E s₀ = a₀ := div_mul_cancel₀ _ (hrne s₀ hs₀)
  have hEpow : ∀ s, E s ^ d = R s - c := fun s => by
    change (α * r s) ^ d = _
    rw [mul_pow, hα, one_mul, hrpow']
  have hEeq : ∀ s, criticalIter d c (E s) = R s := fun s => by
    rw [criticalIter, hEpow, sub_add_cancel]
  have hEne : ∀ s ∈ verticalStrip m, E s ≠ 0 := fun s hs h0 => by
    have h := hEpow s
    rw [h0, zero_pow hd.ne'] at h
    exact hRn s hs (sub_eq_zero.mp h.symm)
  have hEd : DifferentiableOn ℂ E (verticalStrip m) := by
    intro s hs
    exact (HasDerivAt.of_comp_left (hEc.continuousAt ((strip_open m).mem_nhds hs))
      (critical_map_strictDeriv d c (E s)).hasDerivAt
      (hR.differentiableAt ((strip_open m).mem_nhds hs)).hasDerivAt
      (critical_map_deriv_ne_zero hd (hEne s hs)) (Filter.Eventually.of_forall hEeq)).differentiableAt.differentiableWithinAt
  -- The actual target loop stays inside W. Normalize the actual inverse
  -- branch over W to the prescribed starting root a₀.
  obtain ⟨u, hud, hu⟩ := exists_holomorphic_inverse_branch hd hWo hWsc hWn
  have huPow : ∀ w ∈ W, u w ^ d = w - c := fun w hw => eq_sub_of_add_eq (hu w hw)
  have hu0 : ∀ w ∈ W, u w ≠ 0 := fun w hw h0 => by
    have h := huPow w hw
    rw [h0, zero_pow hd.ne'] at h
    exact hWn (sub_eq_zero.mp h.symm ▸ hw)
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hone : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hR0W : R s₀ ∈ W := by simpa using hloopW 0 hzero
  let β : ℂ := a₀ / u (R s₀)
  have hβ : β ^ d = 1 := by
    dsimp [β]
    rw [div_pow, eq_sub_of_add_eq hbase, ← huPow _ hR0W, div_self (pow_ne_zero _ (hu0 _ hR0W))]
  let V : ℝ → ℂ := fun t => β * u (R (s₀ + (t : ℂ) * I))
  have hVc : ContinuousOn V (Icc (0 : ℝ) 1) := continuousOn_const.mul
    (hud.continuousOn.comp (hR.continuousOn.comp (by fun_prop) fun t _ => strip_add_real_deck hs₀ t) hloopW)
  have hVpow : ∀ t ∈ Icc (0 : ℝ) 1, V t ^ d = R (s₀ + (t : ℂ) * I) - c := fun t ht => by
    change (β * u (R (s₀ + (t : ℂ) * I))) ^ d = _
    rw [mul_pow, hβ, one_mul, huPow _ (hloopW t ht)]
  have hVne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0 := fun t ht h0 => by
    have h := hVpow t ht
    rw [h0, zero_pow hd.ne'] at h
    exact hRn _ (strip_add_real_deck hs₀ t) (sub_eq_zero.mp h.symm)
  have hV0 : V 0 = a₀ := by
    change a₀ / u (R s₀) * u (R (s₀ + ((0 : ℝ) : ℂ) * I)) = a₀
    simp only [ofReal_zero, zero_mul, add_zero]
    exact div_mul_cancel₀ _ (hu0 _ hR0W)
  have hV1 : V 1 = V 0 := by
    dsimp [V]
    simp only [one_mul, zero_mul, add_zero, hRp _ hs₀]
  have hpathEq : EqOn (fun t : ℝ => E (s₀ + (t : ℂ) * I)) V (Icc (0 : ℝ) 1) :=
    PowerCovering.eq_of_npow_eq hd (convex_Icc (0 : ℝ) 1).isPreconnected
      (hEc.comp (by fun_prop) (fun t _ => strip_add_real_deck hs₀ t)) hVc
      (fun t ht => (hEpow _).trans (hVpow t ht).symm) hVne hzero (by simpa [hV0] using hE0)
  have hfirst : E (s₀ + I) = E s₀ := by
    simpa [hV1, hV0, hE0] using hpathEq hone
  have hshift : ∀ s ∈ verticalStrip m, s + I ∈ verticalStrip m := fun s hs => by
    simpa using strip_add_real_deck hs 1
  have hp : EqOn (fun s => E (s + I)) E (verticalStrip m) :=
    PowerCovering.eq_of_npow_eq hd (strip_convex m).isPreconnected
      (hEc.comp (by fun_prop) hshift) hEc
      (fun s hs => by rw [hEpow, hEpow, hRp _ hs]) hEne hs₀ hfirst
  exact ⟨E, hEd, fun s _ => hEeq s, hE0, fun s hs => hp hs⟩

/-- Degree-one turn width comparison for a noncritical collar. The actual
    noncritical ring lift above supplies holomorphy and period. Its physical
    inclusion and marked loop remain explicit as in the critical case. -/
theorem noncritical_step_width (A : AnnularStripCover h X P)
    {m : ℝ} {E : ℂ → ℂ} {s₀ a₀ : ℂ} {γ : ℝ → ℂ}
    (hE : DifferentiableOn ℂ E (verticalStrip m))
    (hm : MapsTo E (verticalStrip m) X)
    (hEp : ∀ s ∈ verticalStrip m, E (s + I) = E s)
    (hs₀ : s₀ ∈ verticalStrip m) (L : MarkedLoopLift h P E s₀ a₀ 1 γ) :
    1 / h ≤ 1 / m := by
  have H := annular_turn_height A Nat.one_pos hE hm hEp hs₀ L
  have HH : m ≤ h := by simpa using H
  exact one_div_le_one_div_of_le (lt_trans hs₀.1 hs₀.2) HH

/-- Cycle comparison W₀/d ≤ Wᵢ ≤ W₀, for every i in a cycle of arbitrary
    period p. Here H are the actual annular heights, one critical transition
    has H₁/d ≤ H₀ and each noncritical transition is the degree-one inequality
    Hⱼ₊₁ ≤ Hⱼ. The period is not absorbed into the degree factor. -/
theorem cyclic_width_comparison {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (H : ℕ → ℝ) (hH : ∀ j ≤ p, 0 < H j) (hcycle : H p = H 0)
    (hcrit : H 1 / (d : ℝ) ≤ H 0)
    (hmono : ∀ j, 1 ≤ j → j < p → H (j + 1) ≤ H j)
    {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p) :
    (1 / H 0) / (d : ℝ) ≤ 1 / H i ∧ 1 / H i ≤ 1 / H 0 := by
  have hAnti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ p → H b ≤ H a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih => exact fun hbp => (hmono b (ha.trans hb) (by omega)).trans (ih (by omega))
  have hlow : H 0 ≤ H i := by simpa [hcycle] using hAnti i p hi hip le_rfl
  have hup : H i ≤ H 1 := hAnti 1 i (by simp) hi hip
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 < H 0 := hH 0 (by omega)
  have hi' : 0 < H i := hH i hip
  have hcrit' : H 1 ≤ H 0 * (d : ℝ) := (div_le_iff₀ hd').mp hcrit
  have HH : H i ≤ H 0 * (d : ℝ) := hup.trans hcrit'
  constructor
  · rw [div_div]
    exact one_div_le_one_div_of_le hi' HH
  · exact one_div_le_one_div_of_le h0 hlow

end GeneralMultibrot.AnnularTurnLift
