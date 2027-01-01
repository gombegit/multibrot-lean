/-
Specialization of the genuine finite rational graph bridge to the
actual forbidden sets used by periodic and eventual landing motions.
The dispatcher currently quantifies over arbitrary closed finite
physical cuts. This module establishes a strictly scoped replacement
input, not an assertion that the two relations are definitionally
or logically equivalent.
-/
module
public import GeneralMultibrot.FullFiberFiniteGraph
public import GeneralMultibrot.ActualParameterPuzzleGeometry
public import GeneralMultibrot.ActualFiniteCutPeriodicLamination

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.FullFiberFiniteGraph
open GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualParameterPuzzleGeometry
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnbrokenPeriodicProfile

namespace GeneralMultibrot.FullFiberForbiddenCuts
set_option maxHeartbeats 2400000

/-- Every actual eventual phase is a rational root of unity. -/
theorem eventualPhaseSet_root {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    {u : ℂ} (hu : u∈eventualPhaseSet d m n) :
    ∃ q : ℕ,0<q ∧ u^q=1 := by
  let q := d^m*(d^n-1)
  have hdm : 0<d^m := pow_pos (by omega) _
  have hdn : 1<d^n := one_lt_pow₀ (by omega:1<d) hn.ne'
  have hq : 0<q := Nat.mul_pos hdm (by omega)
  have hU : u≠0 := norm_ne_zero_iff.1 (by rw [hu.1];norm_num)
  have he : (u^(d^m))^(d^n-1+1)=u^(d^m) := by
    rw [Nat.sub_add_cancel hdn.le,hu.2]
  rw [pow_succ] at he
  have hE : (u^(d^m))^(d^n-1)=1 :=
    mul_right_cancel₀ (pow_ne_zero _ hU) (by simpa using he)
  refine ⟨q,hq,?_⟩
  rw [show q=d^m*(d^n-1) from rfl,pow_mul]
  exact hE

theorem eventualPhaseSet_landed {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : u∈eventualPhaseSet d m n) :
    RationalLanded E u (paramLanding E u) := by
  obtain ⟨z,_,_,hL⟩ := eventual_parameter_ray_lands hd E hE hu.1 hn hu.2
  exact ⟨eventualPhaseSet_root hd hn hu,hu.1,paramLanding_spec hL⟩

/-- The original eventual forbidden set is literally its finite
algebraic exceptional set plus the actual landed parameter-ray graph. -/
theorem eventualForbidden_eq_rayGraph {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c) :
    eventualForbidden d hd m n =
      eventualCriticalExceptions d m n ∪
        paramCuts E (eventualPhaseSet d m n) := by
  unfold eventualForbidden paramCuts
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := mem_iUnion.1 hz
    have hL := (eventualPhaseSet_landed hd hn E hE u.2).2
    rw [phaseParameters_eq_ray hd E hE hL.1,←closedRay_eq_closure hd E hL.1 hL.2] at hu
    exact mem_iUnion₂.2 ⟨u.val,u.2,hu⟩
  · intro hz
    obtain ⟨u,hu,hz⟩ := mem_iUnion₂.1 hz
    have hL := (eventualPhaseSet_landed hd hn E hE hu).2
    refine mem_iUnion.2 ⟨⟨u,hu⟩,?_⟩
    rw [phaseParameters_eq_ray hd E hE hL.1,←closedRay_eq_closure hd E hL.1 hL.2]
    exact hz

/-- Exact motion-domain component conclusion for the original
eventual forbidden set, now from actual rational pair equivalence.
The actual endpoints avoid the finite exceptions and the landed rays. -/
theorem eventualForbidden_same_component {d m n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {a b : ℂ} (ha : a∈RepellingInfinite d) (hb : b∈RepellingInfinite d)
    (hPair : PairEquivalent E a b) :
    b∈connectedComponentIn (eventualForbidden d hd m n)ᶜ a := by
  classical
  let Q := (eventualPhaseSet_finite (m:=m) hd hn).toFinset
  let R := paramCuts E (eventualPhaseSet d m n)
  let P := eventualCriticalExceptions d m n
  have hQ : ∀ u : ℂ,u∈Q ↔ u∈eventualPhaseSet d m n :=
    fun _ => (eventualPhaseSet_finite (m:=m) hd hn).mem_toFinset
  have hL : ∀ u∈Q,RationalLanded E u (paramLanding E u) :=
    fun u hu => eventualPhaseSet_landed hd hn E hE ((hQ u).1 hu)
  have hGraph : (⋃u∈Q,closedRay E u (paramLanding E u))=R := by
    unfold R paramCuts
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨u,(hQ u).1 hu,hz⟩
    · intro hz
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨u,(hQ u).2 hu,hz⟩
  have hF : eventualForbidden d hd m n = P∪R :=
    eventualForbidden_eq_rayGraph hd hn E hE
  have haF : a∉eventualForbidden d hd m n :=
    eventualForbidden_avoids_repelling hd hn ha
  have hbF : b∉eventualForbidden d hd m n :=
    eventualForbidden_avoids_repelling hd hn hb
  rw [hF] at haF hbF
  have haR : a∉⋃u∈Q,closedRay E u (paramLanding E u) := by
    rw [hGraph]
    exact fun h => haF (Or.inr h)
  have hbR : b∉⋃u∈Q,closedRay E u (paramLanding E u) := by
    rw [hGraph]
    exact fun h => hbF (Or.inr h)
  have hComp := actual_finite_rational_ray_graph_same_component hd E Q
    (paramLanding E) hL hPair haR hbR
  rw [hGraph] at hComp
  have hRc : IsClosed R := (eventualPhaseSet_finite hd hn).isClosed_biUnion
    (fun u hu => (isClosed_closedRay hd E
      (eventualPhaseSet_landed hd hn E hE hu).2.1
      (eventualPhaseSet_landed hd hn E hE hu).2.2))
  have h := finite_exceptions_do_not_separate hRc
    (eventualCriticalExceptions_finite hd hn) (fun h=>haF (Or.inl h))
    (fun h=>hbF (Or.inl h)) hComp
  rw [hF,union_comm]
  exact h

/-- Every periodic forbidden phase set is a subset of the actual
zero-preperiod forbidden graph with that period. -/
theorem forbiddenPeriodicPhaseSet_subset_eventual {d n : ℕ}
    (hd : 2≤d) (hn : 0<n) {u : ℂ} (hu : ‖u‖=1) (hp : u^(d^n)=u) :
    forbiddenPeriodicPhaseSet d hd n u ⊆ eventualForbidden d hd 0 n := by
  rintro z (hz|hz)
  · exact Or.inl (Or.inl hz)
  · obtain ⟨i,hi⟩ := mem_iUnion.1 hz
    have hU : u∈eventualPhaseSet d 0 n := by simpa [eventualPhaseSet,hu] using hp
    have hV := eventualPhaseSet_pow_forward hU i.val
    exact Or.inr (mem_iUnion.2 ⟨⟨u^(d^i.val),hV⟩,hi⟩)

/-- Exact original periodic two-phase motion-domain component
conclusion from the same actual rational pair equivalence. -/
theorem periodicForbidden_same_component {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hpu : u^(d^n)=u)
    (hpv : v^(d^n)=v) {a b : ℂ}
    (ha : a∈RepellingInfinite d) (hb : b∈RepellingInfinite d)
    (hPair : PairEquivalent E a b) :
    b∈connectedComponentIn
      (forbiddenPeriodicPhaseSet d hd n u∪forbiddenPeriodicPhaseSet d hd n v)ᶜ a := by
  have h := eventualForbidden_same_component (m:=0) hd hn E hE ha hb hPair
  exact connectedComponentIn_mono _ (compl_subset_compl.2 (union_subset
    (forbiddenPeriodicPhaseSet_subset_eventual hd hn hu hpu)
    (forbiddenPeriodicPhaseSet_subset_eventual hd hn hv hpv))) h

/-- Normalize a genuine exterior chart value to its actual unit phase. -/
private def exteriorPhase {d : ℕ} (E : ExteriorData d) (c : ℂ) : ℂ :=
  E.chart c / (‖E.chart c‖:ℝ)

private theorem exteriorPhase_norm {d : ℕ} (E : ExteriorData d)
    {c : ℂ} (hc : c∉multibrotSet d) : ‖exteriorPhase E c‖=1 := by
  have hsrc : c∈E.chart.source := by rwa [E.source_eq]
  have ht := E.chart.map_source hsrc
  rw [E.target_eq] at ht
  have hN : 0<‖E.chart c‖ := zero_lt_one.trans ht
  rw [exteriorPhase,norm_div,Complex.norm_real,Real.norm_of_nonneg hN.le,div_self hN.ne']

/-- Exact physical ray readout of the original exterior parameter. -/
private theorem exterior_eq_rayAtGreen {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {c : ℂ} (hc : c∉multibrotSet d) :
    rayPt E (exteriorPhase E c) (greenPotential d c 0)=c := by
  have hsrc : c∈E.chart.source := by rwa [E.source_eq]
  have hN : 0<‖E.chart c‖ := by
    have ht := E.chart.map_source hsrc
    rw [E.target_eq] at ht
    exact zero_lt_one.trans ht
  unfold exteriorPhase rayPt
  rw [← E.modulus_eq c hc,←mul_div_assoc,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hN.ne')]
  exact E.chart.left_inv hsrc

/-- Truncate Green height along its own actual parameter ray, fixing
the lower sublevel pointwise. -/
private def clipGreen {d : ℕ} (E : ExteriorData d) (ρ : ℝ) (c : ℂ) : ℂ :=
  if greenPotential d c 0≤ρ then c else rayPt E (exteriorPhase E c) ρ

private theorem clipGreen_continuous {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) {ρ : ℝ} (hρ : 0<ρ) :
    Continuous (clipGreen E ρ) := by
  let W : Set ℂ := {c | ρ≤greenPotential d c 0}
  have hOut (c : ℂ) (hc : c∈W) : c∉multibrotSet d := by
    intro h
    have he := greenPotential_zero_of_mem hd h
    change ρ≤greenPotential d c 0 at hc
    linarith
  have hChart : ContinuousOn E.chart W :=
    E.chart.continuousOn.mono (fun c hc=>by rw [E.source_eq];exact hOut c hc)
  have hPhase : ContinuousOn (exteriorPhase E) W := by
    unfold exteriorPhase
    exact hChart.div (continuous_ofReal.comp_continuousOn hChart.norm) (fun c hc=>by
      have hsrc : c∈E.chart.source := by rw [E.source_eq];exact hOut c hc
      have hval := E.chart.map_source hsrc
      rw [E.target_eq] at hval
      exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans hval).ne')
  have hRay : ContinuousOn (fun c=>rayPt E (exteriorPhase E c) ρ) W := by
    unfold rayPt
    exact E.chart.symm.continuousOn.comp
      (continuousOn_const.mul hPhase)
      (fun c hc=>rayPt_target hd E (exteriorPhase_norm E (hOut c hc)) hρ)
  unfold clipGreen
  apply continuous_if_le (continuous_parameterPotential d hd) continuous_const continuousOn_id hRay
  intro c hc
  have hcw : c∈W := hc.ge
  have he := exterior_eq_rayAtGreen hd E (hOut c hcw)
  rw [hc] at he
  exact he.symm

private theorem clipGreen_height {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) {ρ : ℝ} (hρ : 0<ρ) (c : ℂ) :
    greenPotential d (clipGreen E ρ c) 0≤ρ := by
  unfold clipGreen
  split_ifs with hc
  · exact hc
  · have hOut : c∉multibrotSet d := by
      intro h
      exact hc (by rw [greenPotential_zero_of_mem hd h];exact hρ.le)
    rw [rayPt_green hd E (exteriorPhase_norm E hOut) hρ]

/-- Clipping the actual exterior rays cannot put a previously off-ray
parameter onto a member of an actual landed ray family. -/
private theorem clipGreen_avoids_rayGraph {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) {A : Set ℂ} {ρ : ℝ} (hρ : 0<ρ)
    (hL : ∀ u∈A,RationalLanded E u (paramLanding E u))
    {c : ℂ} (hc : c∉paramCuts E A) : clipGreen E ρ c ∉ paramCuts E A := by
  unfold clipGreen
  split_ifs with h
  · exact hc
  · have hOut : c∉multibrotSet d := by
      intro he
      exact h (by rw [greenPotential_zero_of_mem hd he];exact hρ.le)
    have hU := exteriorPhase_norm E hOut
    intro he
    obtain ⟨u,hu,h⟩ := mem_iUnion₂.1 he
    have hP := (hL u hu).2
    rcases h with hr|⟨s,hs,he⟩
    · exact rayPt_not_mem hd E hU hρ
        ((show rayPt E (exteriorPhase E c) ρ=paramLanding E u from hr).symm ▸
          ray_landing_mem hd E hP.1 hP.2)
    · have hEq : exteriorPhase E c=u := by
        by_contra hne
        exact Set.disjoint_left.1 (rayPt_disjoint hd E hU hP.1 hne)
          ⟨ρ,hρ,rfl⟩ ⟨s,hs,he⟩
      have hcRay := exterior_eq_rayAtGreen hd E hOut
      rw [hEq] at hcRay
      exact hc (mem_iUnion₂.2 ⟨u,hu,Or.inr ⟨greenPotential d c 0,
        greenPotential_pos_of_not_mem hd hOut,hcRay⟩⟩)

/-- Exact bounded positive-height parameter puzzle component input,
with no all-finite-physical-cut assumption. Use the actual rational
ray graph and clip its exterior paths to a smaller Green height. -/
theorem parameterPuzzleRegion_same_component {d m n : ℕ}
    (hd : 2≤d) (hn : 0<n) (E : ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {A : Set ℂ} (hA : A⊆eventualPhaseSet d m n) {R : ℝ} (hR : 0<R)
    {a b : ℂ} (ha : a∈RepellingInfinite d) (hb : b∈RepellingInfinite d)
    (hPair : PairEquivalent E a b) :
    b∈connectedComponentIn (parameterPuzzleRegion E A R) a := by
  let G := paramCuts E A
  have hL : ∀ u∈A,RationalLanded E u (paramLanding E u) :=
    fun u hu=>eventualPhaseSet_landed hd hn E hE (hA hu)
  have hSub : G⊆eventualForbidden d hd m n := by
    intro z hz
    obtain ⟨u,hu,hz⟩ := mem_iUnion₂.1 hz
    rw [eventualForbidden_eq_rayGraph hd hn E hE]
    exact Or.inr (mem_iUnion₂.2 ⟨u,hA hu,hz⟩)
  let W := connectedComponentIn Gᶜ a
  have hbW : b∈W := connectedComponentIn_mono a (compl_subset_compl.2 hSub)
    (eventualForbidden_same_component hd hn E hE ha hb hPair)
  have haG : a∉G := fun h=>eventualForbidden_avoids_repelling hd hn ha (hSub h)
  have haW : a∈W := mem_connectedComponentIn haG
  let ρ := R/2
  have hρ : 0<ρ := half_pos hR
  let f := clipGreen E ρ
  have hfC := clipGreen_continuous hd E hρ
  have haFix : f a=a := by simp [f,clipGreen,greenPotential_zero_of_mem hd ha.1,hρ.le]
  have hbFix : f b=b := by simp [f,clipGreen,greenPotential_zero_of_mem hd hb.1,hρ.le]
  have hImage : f '' W⊆parameterPuzzleRegion E A R := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(clipGreen_height hd E hρ z).trans_lt (half_lt_self hR),
      clipGreen_avoids_rayGraph hd E hρ hL (connectedComponentIn_subset _ _ hz)⟩
  exact (isPreconnected_connectedComponentIn.image _ hfC.continuousOn).subset_connectedComponentIn
    ⟨a,haW,haFix⟩ hImage ⟨b,hbW,hbFix⟩

end GeneralMultibrot.FullFiberForbiddenCuts
