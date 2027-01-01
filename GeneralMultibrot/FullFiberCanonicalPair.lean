/-
A precise weaker predicate for the proposed rational-pair dispatcher
specialization. Exterior charts are NOT arbitrary: each chart must
be the actual normalized parameterPhi. Equality of actual closed
rays for two such charts is proved here, not assumed.
-/
module
public import GeneralMultibrot.ActualCharacteristicParameterWake
public import GeneralMultibrot.ActualParameterShiftedModel
public import GeneralMultibrot.FullFiberForbiddenCuts
public import GeneralMultibrot.FullFiberPeriodicPhase

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.FullFiberPeriodicPhase
open GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.FullFiberFiniteGraph

namespace GeneralMultibrot.FullFiberCanonicalPair

/-- New weaker replacement for the old arbitrary-finite-physical-cut
predicate. Each allowed chart is the true canonical normalization. -/
def CanonicalPairEquivalent (d : ℕ) (a b : ℂ) : Prop :=
  ∀ hd : 2≤d, ∀ E : ExteriorData d, (∀ c,E.chart c=parameterPhi d hd c) →
    PairEquivalent E a b

theorem canonicalPairEquivalent_refl (d : ℕ) (a : ℂ) :
    CanonicalPairEquivalent d a a := by
  intro hd E hE u v r hne hu hv ha _
  exact mem_connectedComponentIn ha

theorem canonicalPairEquivalent_symm {d : ℕ} {a b : ℂ}
    (h : CanonicalPairEquivalent d a b) : CanonicalPairEquivalent d b a := by
  intro hd E hE u v r hne hu hv hb ha
  have he := h hd E hE u v r hne hu hv ha hb
  rw [←connectedComponentIn_eq he]
  exact mem_connectedComponentIn ha

/-- The old stronger hypothesis implies the new weaker one; no
converse is claimed. -/
theorem canonicalPairEquivalent_of_indistinguishable {d : ℕ} {a b : ℂ}
    (h : Indistinguishable d a b) : CanonicalPairEquivalent d a b := by
  intro hd E hE u v r hne hu hv ha hb
  have hL := actual_ray_pair_line hd E hu.2.1 hv.2.1 hu.2.2 hv.2.2
  exact h _ hL.1 (by rw [hL.2];exact finite_singleton _) ha hb

/-- Phase normalization really determines the exterior rays.
The assertion is only for charts with pointwise identical forward
maps; no claim is made for arbitrary ExteriorData. -/
theorem rayPt_eq_of_chart_eq {d : ℕ} (hd : 2≤d) {E E' : ExteriorData d}
    (hEq : ∀ c,E.chart c=E'.chart c) {u : ℂ} (hu : ‖u‖=1)
    {t : ℝ} (ht : 0<t) : rayPt E u t=rayPt E' u t := by
  let c := rayPt E' u t
  have hc : c∉multibrotSet d := rayPt_not_mem hd E' hu ht
  have hsrc : c∈E.chart.source := by rwa [E.source_eq]
  have he := chart_rayPt hd E' hu ht
  change E'.chart c=(Real.exp ((d:ℝ)*t):ℂ)*u at he
  rw [←hEq c] at he
  change E.chart.symm (((Real.exp ((d:ℝ)*t)):ℂ)*u)=c
  rw [←he,E.chart.left_inv hsrc]

theorem rationalLanded_of_chart_eq {d : ℕ} (hd : 2≤d) {E E' : ExteriorData d}
    (hEq : ∀ c,E.chart c=E'.chart c) {u r : ℂ} (h : RationalLanded E u r) :
    RationalLanded E' u r := by
  refine ⟨h.1,h.2.1,h.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact rayPt_eq_of_chart_eq hd hEq h.2.1 ht

theorem closedRay_eq_of_chart_eq {d : ℕ} (hd : 2≤d) {E E' : ExteriorData d}
    (hEq : ∀ c,E.chart c=E'.chart c) {u r : ℂ} (hu : ‖u‖=1) :
    closedRay E u r=closedRay E' u r := by
  have h : EqOn (rayPt E u) (rayPt E' u) (Ioi 0) :=
    fun t ht=>rayPt_eq_of_chart_eq hd hEq hu ht
  unfold closedRay
  rw [h.image_eq]

/-- One actual normalized chart's ordinary pair equivalence implies
the canonical replacement predicate quantified over all true
normalized charts. -/
theorem canonicalPairEquivalent_of_pair {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {a b : ℂ} (h : PairEquivalent E a b) : CanonicalPairEquivalent d a b := by
  intro hd' E' hE' u v r hne hu hv ha hb
  have hEq (c : ℂ) : E'.chart c=E.chart c := (hE' c).trans (hE c).symm
  have hU := rationalLanded_of_chart_eq hd hEq hu
  have hV := rationalLanded_of_chart_eq hd hEq hv
  have hLu := closedRay_eq_of_chart_eq hd (r:=r) hEq hu.2.1
  have hLv := closedRay_eq_of_chart_eq hd (r:=r) hEq hv.2.1
  rw [hLu,hLv] at ha hb ⊢
  exact h u v r hne hU hV ha hb

/-- Exact periodic marked pair side conclusion of the narrow/satellite
leaf, with the necessary actual normalization premise explicit. -/
theorem normalized_periodic_pair_side {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {A B : ℝ} {a b r : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hA : PeriodicLanded E r (phaseAngle A))
    (hB : PeriodicLanded E r (phaseAngle B))
    (h : CanonicalPairEquivalent d a b)
    (ha : a∉actualClosedParameterRay E A r∪actualClosedParameterRay E B r)
    (hb : b∉actualClosedParameterRay E A r∪actualClosedParameterRay E B r) :
    b∈connectedComponentIn
      (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ a := by
  rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E] at ha hb ⊢
  exact h hd E hE _ _ r (phaseAngle_ne_of_strict_turn hAB hB1)
    ⟨periodic_landed_root_of_unity hd hA,hA.1,hA.2.2⟩
    ⟨periodic_landed_root_of_unity hd hB,hB.1,hB.2.2⟩ ha hb

end GeneralMultibrot.FullFiberCanonicalPair
