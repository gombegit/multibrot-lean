/-
Exact parameter-space reduction from rational-pair rigidity on
RepellingInfinite to ordinary full-fiber rigidity, using the real
hyperbolic closure attachment classification and Sierpinski's
countable closed partition theorem. No classical Branch Theorem is
assumed. The remaining dynamical rational-pair rigidity and the
ordinary interior-crosscut separation of points of a closed
hyperbolic component remain explicit theorem inputs at the end.
-/
module
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ActualCharacteristicParameterWake
public import GeneralMultibrot.ActualParameterShiftedModel
public import GeneralMultibrot.FullFiberFiniteGraph
public import GeneralMultibrot.FullFiberCountablePartition
public import GeneralMultibrot.FullFiberPeriodicPhase
public import GeneralMultibrot.ActualParameterCensus
public import GeneralMultibrot.ActualSatelliteRayGap
public import GeneralMultibrot.HyperbolicBoundaryAttachment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualParameterCensus
open GeneralMultibrot.NonrepellingClosure
open GeneralMultibrot.CutTopology
open GeneralMultibrot.FullFiberPeriodicPhase
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualSatelliteRayGap
open GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.FullParameterFiber
open GeneralMultibrot.FullFiberFiniteGraph
open GeneralMultibrot.FullFiberCountablePartition

namespace GeneralMultibrot.FullFiberClosureReduction
set_option maxHeartbeats 3000000

/-- Actual closures of actual hyperbolic components, as closed subsets
of the physical parameter plane. -/
def HyperbolicClosures (d : ℕ) : Set (Set ℂ) :=
  {H | ∃ a∈hyperbolicLocus d,H=closure (connectedComponentIn (hyperbolicLocus d) a)}

theorem hyperbolicClosures_closed {d : ℕ} {H : Set ℂ}
    (hH : H∈HyperbolicClosures d) : IsClosed H := by
  obtain ⟨a,ha,rfl⟩ := hH
  exact isClosed_closure

theorem hyperbolicClosures_countable {d : ℕ} (hd : 2≤d) :
    (HyperbolicClosures d).Countable := by
  refine ((repeatingCriticalExceptional_countable hd).image
    (fun a=>closure (connectedComponentIn (hyperbolicLocus d) a))).mono ?_
  rintro H ⟨a,ha,rfl⟩
  obtain ⟨n,b,hb,hCenter⟩ := hyperbolicComponent_contains_center hd ha
  have hbE : b∈repeatingCriticalExceptional d := by
    intro hInj
    have hEq : criticalOrbit d b n=criticalOrbit d b 0 := by
      have he := (ExactPeriodicPoint.periodic hCenter).2
      simpa [criticalOrbit,orbitPoint] using he
    exact hCenter.1.ne' (hInj hEq)
  exact ⟨b,hbE,congrArg closure (connectedComponentIn_eq hb).symm⟩

/-- At a fixed physical parameter at most two distinct closed
hyperbolic components can touch. This uses the actual period
attachment theorem, not a topological axiom about disks. -/
theorem hyperbolicClosures_at_most_two {d : ℕ} (hd : 2≤d) (c : ℂ) :
    ({H∈HyperbolicClosures d | c∈H}:Set (Set ℂ)).Finite := by
  classical
  let A : Set (Set ℂ) := {H∈HyperbolicClosures d | c∈H}
  have hThree (X Y Z : Set ℂ) (hX : X∈A) (hY : Y∈A) (hZ : Z∈A) :
      X=Y ∨ X=Z ∨ Y=Z := by
    obtain ⟨a,ha,hA⟩ := hX.1
    obtain ⟨b,hb,hB⟩ := hY.1
    obtain ⟨e,he,hE⟩ := hZ.1
    rw [hyperbolicLocus_eq_iUnion] at ha hb he
    obtain ⟨p,hp⟩ := mem_iUnion.1 ha
    obtain ⟨q,hq⟩ := mem_iUnion.1 hb
    obtain ⟨k,hk⟩ := mem_iUnion.1 he
    rcases three_hyperbolic_closures_meeting_not_pairwise_distinct hd hp hq hk
      (hA ▸ hX.2) (hB ▸ hY.2) (hE ▸ hZ.2) with h|h|h
    · exact Or.inl (hA.trans ((congrArg closure h).trans hB.symm))
    · exact Or.inr (Or.inl (hA.trans ((congrArg closure h).trans hE.symm)))
    · exact Or.inr (Or.inr (hB.trans ((congrArg closure h).trans hE.symm)))
  change A.Finite
  rcases A.eq_empty_or_nonempty with hA|⟨X,hX⟩
  · rw [hA]
    exact finite_empty
  · rcases (A\{X}).eq_empty_or_nonempty with hAX|⟨Y,hY⟩
    · exact (finite_singleton X).subset (fun Z hZ => by
        by_contra h
        exact Set.notMem_empty _ (hAX ▸ (show Z∈A\{X} from ⟨hZ,h⟩)))
    · refine ((finite_singleton X).insert Y).subset ?_
      intro Z hZ
      rcases hThree X Y Z hX hY.1 hZ with h|h|h
      · exact False.elim (hY.2 h.symm)
      · exact Or.inr h.symm
      · exact Or.inl h.symm

/-- Compactness of the actual common-landing ray-pair fiber. -/
theorem actualRationalFiber_compact {d : ℕ} (hd : 2≤d) (E : ExteriorData d) (c : ℂ) :
    IsCompact (actualRationalFiber E c) :=
  (isCompact_multibrotSet_of_two_le hd).of_isClosed_subset
    ((isClosed_multibrotSet d).inter (isClosed_biInter fun L hL =>
      isClosed_side ((actualRationalCuts_line hd E c L hL).2.choose_spec.1) c))
    inter_subset_left

theorem mem_actualRationalFiber_self {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    {c : ℂ} (hc : c∈multibrotSet d) : c∈actualRationalFiber E c :=
  mem_closedCutFiber hc (fun L hL=>(actualRationalCuts_line hd E c L hL).1)

/-- Symmetry holds for the old rational-pair-only fiber definition;
the cut is required to avoid the base point and a point on the cut is
not separated by that cut. We do not assume transitivity. -/
theorem actualRationalFiber_mem_symm {d : ℕ} {E : ExteriorData d} {a b : ℂ}
    (ha : a∈multibrotSet d) (hb : b∈actualRationalFiber E a) :
    a∈actualRationalFiber E b := by
  refine ⟨ha,mem_iInter₂.2 fun L hL=>?_⟩
  obtain ⟨u,v,r,huq,hvq,hu,hv,hLu,hLv,hEq,hbL⟩ := hL
  by_cases haL : a∈L
  · exact Or.inr haL
  · apply Or.inl
    have hSide := mem_iInter₂.1 hb.2 L
      (show L∈actualRationalCuts E a from ⟨u,v,r,huq,hvq,hu,hv,hLu,hLv,hEq,haL⟩)
    have hComp := hSide.resolve_right hbL
    rw [←connectedComponentIn_eq hComp]
    exact mem_connectedComponentIn haL

/-- A true repelling infinite-orbit parameter cannot belong to a
rational landed ray: actual eventual-phase landing gives a parabolic
return or an actual critical orbit repetition. -/
theorem repellingInfinite_avoids_rational_ray {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u r c : ℂ} (hL : RationalLanded E u r)
    (hc : c∈RepellingInfinite d) : c∉closedRay E u r := by
  intro hCut
  have hcEq : c=r := by
    have he : c∈multibrotSet d∩closedRay E u r := ⟨hc.1,hCut⟩
    rwa [closedRay_inter_multibrot hd E hL.2.1 hL.2.2,mem_singleton_iff] at he
  obtain ⟨q,hq,hRoot⟩ := hL.1
  obtain ⟨m,n,hn,hphase⟩ := root_of_unity_eventually_periodic d hq hRoot
  obtain ⟨s,_,hal,hLand⟩ := eventual_parameter_ray_lands hd E hE hL.2.1 hn hphase
  have he : c=s := hcEq.trans (tendsto_nhds_unique hL.2.2 hLand)
  rw [←he] at hal
  rcases hal with ⟨z,hz,hμ⟩|hRep
  · have h := hc.2.1 z n hz
    rw [hμ,norm_one] at h
    exact (lt_irrefl _) h
  · have h := hc.2.2 hRep
    omega

/-- Within one rational-pair fiber based at a repelling infinite-orbit
point, all actual repelling infinite-orbit members satisfy real
ordinary rational-pair equivalence. -/
theorem rationalFiber_repelling_pairEquivalent {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c a b : ℂ} (hc : c∈RepellingInfinite d)
    (ha : a∈actualRationalFiber E c) (hb : b∈actualRationalFiber E c) :
    PairEquivalent E a b := by
  intro u v r hne hu hv haL hbL
  let L := closedRay E u r∪closedRay E v r
  have hcL : c∉L := fun h=>h.elim
    (repellingInfinite_avoids_rational_ray hd E hE hu hc)
    (repellingInfinite_avoids_rational_ray hd E hE hv hc)
  have hCut : L∈actualRationalCuts E c :=
    ⟨u,v,r,hu.1,hv.1,hu.2.1,hv.2.1,hu.2.2,hv.2.2,rfl,hcL⟩
  have hA := (mem_iInter₂.1 ha.2 L hCut).resolve_right haL
  have hB := (mem_iInter₂.1 hb.2 L hCut).resolve_right hbL
  rw [←connectedComponentIn_eq hA]
  exact hB

/-- Contact of the parent's and its actual satellite child's
closures provides a rational pair cut. Away from the contact
parameter, their closures stay in distinct physical components.
Here periods and parameter witnesses are the actual named ones. -/
private theorem ordered_touching_closures_cut {d p q : ℕ}
    (hd : 2≤d) (hq : 2≤q) (E : ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {a b r z : ℂ} (ha : a∈attractingPeriodLocus d p)
    (hb : b∈attractingPeriodLocus d (p*q))
    (hxA : r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hxB : r∈closure (connectedComponentIn (hyperbolicLocus d) b))
    (hz : ExactPeriodicPoint d r z p)
    (hμ : IsPrimitiveRoot (cycleMultiplier d r z p) q) :
    ∃ u v : ℂ,u≠v ∧ RationalLanded E u r ∧ RationalLanded E v r ∧
    ∀ x∈closure (connectedComponentIn (hyperbolicLocus d) a),x≠r →
      ∀ y∈closure (connectedComponentIn (hyperbolicLocus d) b),y≠r →
        let G:=closedRay E u r∪closedRay E v r
        x∉G ∧ y∉G ∧ y∉connectedComponentIn Gᶜ x := by
  obtain ⟨A,B,a₀,b₀,hAB,hB1,hA,hB,_,ha₀,hb₀,hrA,hrB,hChild,hParent⟩ :=
    actual_satellite_parent_child_ray_gap hd hq E hE hz hμ
  rw [strip_zero_phaseAngle] at hA hB
  let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
  let H := connectedComponentIn (hyperbolicLocus d) a
  let J := connectedComponentIn (hyperbolicLocus d) b
  have hG : G=closedRay E (phaseAngle A) r∪closedRay E (phaseAngle B) r := by
    unfold G
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E]
  have hLine : Line (multibrotSet d) G r := by
    rw [hG]
    exact actual_ray_pair_line hd E hA.1 hB.1 hA.2.2 hB.2.2
  have hH : H=connectedComponentIn (hyperbolicLocus d) a₀ :=
    same_period_hyperbolic_closure_intersect_eq hd ha ha₀ hxA hrA
  have hJ : J=connectedComponentIn (hyperbolicLocus d) b₀ :=
    same_period_hyperbolic_closure_intersect_eq hd hb hb₀ hxB hrB
  have hHW : H⊆W := by rw [hH];exact hParent
  have hJU : J⊆U := by rw [hJ];exact hChild
  have hDis : Disjoint U W :=
    (parameter_ray_pair_two_components hd E hAB hB1
      (parameterStrip_lands_phase hd E hA.2.2)
      (parameterStrip_lands_phase hd E hB.2.2)).2.2.1
  refine ⟨phaseAngle A,phaseAngle B,phaseAngle_ne_of_strict_turn hAB hB1,
    ⟨periodic_landed_root_of_unity hd hA,hA.1,hA.2.2⟩,
    ⟨periodic_landed_root_of_unity hd hB,hB.1,hB.2.2⟩,?_⟩
  intro x hx hxNe y hy hyNe
  dsimp only
  rw [←hG]
  have hxM := hyperbolicComponent_closure_subset_multibrot hd a hx
  have hyM := hyperbolicComponent_closure_subset_multibrot hd b hy
  have hxG : x∉G := fun he=>hxNe (mem_singleton_iff.1 (hLine.2 ▸ ⟨hxM,he⟩))
  have hyG : y∉G := fun he=>hyNe (mem_singleton_iff.1 (hLine.2 ▸ ⟨hyM,he⟩))
  have hxW : x∈W := (closure_comp hLine.1 _ (closure_mono hHW hx)).resolve_right hxG
  have hyU : y∈U := (closure_comp hLine.1 _ (closure_mono hJU hy)).resolve_right hyG
  refine ⟨hxG,hyG,?_⟩
  intro h
  have he : y∈W := by
    change y∈connectedComponentIn Gᶜ (parameterStrip E (1,(B+A+1)/2))
    rw [connectedComponentIn_eq hxW]
    exact h
  exact disjoint_left.1 hDis hyU he

/-- In a ray-pair fiber, two distinct closed hyperbolic components
with nontrivial intersections may intersect inside the fiber only
at its base. Indeed a satellite attachment at any other point is
separated by an actual rational pair avoiding the base. -/
theorem touching_nontrivial_fiber_pieces_only_at_base {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c : ℂ} (hc : c∈multibrotSet d) {H J : Set ℂ}
    (hH : H∈HyperbolicClosures d) (hJ : J∈HyperbolicClosures d) (hne : H≠J)
    (hNH : (actualRationalFiber E c∩H).Nontrivial)
    (hNJ : (actualRationalFiber E c∩J).Nontrivial) :
    actualRationalFiber E c∩H∩J⊆{c} := by
  classical
  rintro r ⟨⟨hrF,hrH⟩,hrJ⟩
  by_contra hrc
  obtain ⟨a,ha,hA⟩ := hH
  obtain ⟨b,hb,hB⟩ := hJ
  rw [hyperbolicLocus_eq_iUnion] at ha hb
  obtain ⟨p,hp⟩ := mem_iUnion.1 ha
  obtain ⟨q,hq⟩ := mem_iUnion.1 hb
  have hCompNe : connectedComponentIn (hyperbolicLocus d) a≠connectedComponentIn (hyperbolicLocus d) b :=
    fun h=>hne (hA.trans ((congrArg closure h).trans hB.symm))
  obtain ⟨p₀,q₀,z,hq₀,hz,hμ,hOrder⟩ :=
    distinct_hyperbolic_closure_meeting_satellite hd hp hq hCompNe (hA ▸ hrH) (hB ▸ hrJ)
  obtain ⟨x,hxF,hxH,hxr⟩ : ∃ x,x∈actualRationalFiber E c ∧ x∈H ∧ x≠r := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hNH
    by_cases he:x=r
    · exact ⟨y,hy.1,hy.2,he ▸ hxy.symm⟩
    · exact ⟨x,hx.1,hx.2,he⟩
  obtain ⟨y,hyF,hyJ,hyr⟩ : ∃ y,y∈actualRationalFiber E c ∧ y∈J ∧ y≠r := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hNJ
    by_cases he:x=r
    · exact ⟨y,hy.1,hy.2,he ▸ hxy.symm⟩
    · exact ⟨x,hx.1,hx.2,he⟩
  have hCR : c≠r := fun he=>hrc (mem_singleton_iff.2 he.symm)
  have impossible (u v : ℂ) (hu : RationalLanded E u r) (hv : RationalLanded E v r)
      {s t : ℂ} (hs : s∈actualRationalFiber E c) (ht : t∈actualRationalFiber E c)
      (hsOff : s∉closedRay E u r∪closedRay E v r)
      (htOff : t∉closedRay E u r∪closedRay E v r)
      (hNo : t∉connectedComponentIn (closedRay E u r∪closedRay E v r)ᶜ s) : False := by
    let G := closedRay E u r∪closedRay E v r
    have hLine := actual_ray_pair_line hd E hu.2.1 hv.2.1 hu.2.2 hv.2.2
    have hcG : c∉G := fun h=>hCR (mem_singleton_iff.1 (hLine.2 ▸ ⟨hc,h⟩))
    have hCut : G∈actualRationalCuts E c :=
      ⟨u,v,r,hu.1,hv.1,hu.2.1,hv.2.1,hu.2.2,hv.2.2,rfl,hcG⟩
    have hS := (mem_iInter₂.1 hs.2 G hCut).resolve_right hsOff
    have hT := (mem_iInter₂.1 ht.2 G hCut).resolve_right htOff
    exact hNo (connectedComponentIn_eq hS ▸ hT)
  rcases hOrder with ⟨hp0,hq0⟩|⟨hq0,hp0⟩
  · obtain ⟨u,v,_,hu,hv,hCut⟩ := ordered_touching_closures_cut hd hq₀ E hE
      (hp0 ▸ hp) (hq0 ▸ hq) (hA ▸ hrH) (hB ▸ hrJ) hz hμ
    obtain ⟨hX,hY,hNo⟩ := hCut x (hA ▸ hxH) hxr y (hB ▸ hyJ) hyr
    exact impossible u v hu hv hxF hyF hX hY hNo
  · obtain ⟨u,v,_,hu,hv,hCut⟩ := ordered_touching_closures_cut hd hq₀ E hE
      (hq0 ▸ hq) (hp0 ▸ hp) (hB ▸ hrJ) (hA ▸ hrH) hz hμ
    obtain ⟨hY,hX,hNo⟩ := hCut y (hB ▸ hyJ) hyr x (hA ▸ hxH) hxr
    exact impossible u v hu hv hyF hxF hY hX hNo

/-- Countability of the points outside all hyperbolic closures, once
the repelling infinite-orbit members of a set are subsingleton.
The remaining points there necessarily repeat the true critical
orbit, by the actual nonrepelling-closure theorem. -/
theorem outside_hyperbolicClosures_countable {d : ℕ} (hd : 2≤d)
    {F : Set ℂ} (hFM : F⊆multibrotSet d)
    (hRP : (F∩RepellingInfinite d).Subsingleton) :
    (F\ ⋃ H∈HyperbolicClosures d,H).Countable := by
  refine (hRP.countable.union (repeatingCriticalExceptional_countable hd)).mono ?_
  rintro x ⟨hx,hNo⟩
  by_cases hE : x∈repeatingCriticalExceptional d
  · exact Or.inr hE
  · refine Or.inl ⟨hx,hFM hx,?_,?_⟩
    · intro z n hn
      by_contra! hμ
      obtain ⟨a,ha,hA⟩ := (nonrepelling_iff_in_hyperbolic_closure hd).1 ⟨n,z,hn,hμ⟩
      exact hNo (mem_iUnion₂.2 ⟨closure (connectedComponentIn (hyperbolicLocus d) a),
        ⟨a,ha,rfl⟩,hA⟩)
    · by_contra h
      exact hE h

/-- The genuinely connected rational-pair fiber is a singleton, lies in
one hyperbolic-component closure, or lies in the union of the closed
components at its base, provided its repelling infinite-orbit
members are subsingleton. No assertion of full-fiber connectedness. -/
theorem rationalFiber_in_closed_hyperbolic_pieces {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c : ℂ} (hc : c∈multibrotSet d)
    (hRP : (actualRationalFiber E c∩RepellingInfinite d).Subsingleton) :
    (actualRationalFiber E c).Subsingleton ∨
      (∃ H∈HyperbolicClosures d,actualRationalFiber E c⊆H) ∨
      actualRationalFiber E c⊆⋃ H∈({H∈HyperbolicClosures d | c∈H}:Set (Set ℂ)),H := by
  let F := actualRationalFiber E c
  have hCon := (actual_parameter_chart_bij_and_connected d hd).2
  exact continuum_partition_by_closed_pieces (actualRationalFiber_compact hd E c)
    (actualRationalFiber_connected hd E hCon hc) (mem_actualRationalFiber_self hd E hc)
    (HyperbolicClosures d) (hyperbolicClosures_countable hd)
    (fun H hH=>hyperbolicClosures_closed hH) (hyperbolicClosures_at_most_two hd c)
    (fun H hH J hJ hne hNH hNJ=>touching_nontrivial_fiber_pieces_only_at_base
      hd E hE hc hH hJ hne hNH hNJ)
    (outside_hyperbolicClosures_countable hd (fun _ h=>h.1) hRP)

/-- Conditional ordinary rational-pair rigidity on the actual
all-repelling infinite-orbit class. This is the precise missing
strengthening of the original arbitrary-finite-cut dispatcher. -/
def RationalPairRigidity {d : ℕ} (E : ExteriorData d) : Prop :=
  ∀ a b : ℂ,a∈RepellingInfinite d → b∈RepellingInfinite d →
    PairEquivalent E a b → a=b

theorem rationalFiber_singleton_of_repelling {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    (hRig : RationalPairRigidity E) {c : ℂ} (hc : c∈RepellingInfinite d) :
    actualRationalFiber E c={c} := by
  have hRP : (actualRationalFiber E c∩RepellingInfinite d).Subsingleton := by
    intro a ha b hb
    exact hRig a b ha.2 hb.2 (rationalFiber_repelling_pairEquivalent hd E hE hc ha.1 hb.1)
  have hcF := mem_actualRationalFiber_self hd E hc.1
  have hNo (H : Set ℂ) (hH : H∈HyperbolicClosures d) : c∉H := by
    intro h
    obtain ⟨a,ha,hA⟩ := hH
    exact repellingInfinite_outside_hyperbolic_closures hd hc ⟨a,ha,hA ▸ h⟩
  rcases rationalFiber_in_closed_hyperbolic_pieces hd E hE hc.1 hRP with h|h|h
  · exact subset_antisymm (fun x hx=>mem_singleton_iff.2 (h hx hcF))
      (singleton_subset_iff.2 hcF)
  · obtain ⟨H,hH,hsub⟩ := h
    exact False.elim (hNo H hH (hsub hcF))
  · obtain ⟨H,hH,hcH⟩ := mem_iUnion₂.1 (h hcF)
    exact False.elim (hNo H hH.1 hcH)

/-- The actual ordinary crosscut separation still required within
the closure of one genuine hyperbolic component. This premise is
not asserted to follow merely from density or the finite-cut theorem. -/
def ClosedHyperbolicFullSeparation {d : ℕ} (E : ExteriorData d) : Prop :=
  ∀ H∈HyperbolicClosures d,∀ a∈H,∀ b∈H,a≠b → Separated E a b

/-- Precise global assembly: the two remaining nontrivial inputs
are actual rational-pair rigidity among repelling infinite-orbit
points, and ordinary interior-crosscut separation inside a closed
hyperbolic component. If the base itself is an attachment point,
the merged finite closed pieces all contain the base, so the other
point belongs to at least one closed component common to both. -/
theorem ordinary_fullFiber_singleton_of_actual_pair_and_component_rigidity {d : ℕ}
    (hd : 2≤d) (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    (hRig : RationalPairRigidity E) (hHyp : ClosedHyperbolicFullSeparation E)
    {c : ℂ} (hc : c∈multibrotSet d) : fullFiber E c={c} := by
  let F := actualRationalFiber E c
  have hcF : c∈F := mem_actualRationalFiber_self hd E hc
  have hsub : fullFiber E c⊆F := fullFiber_subset_actualRationalFiber hd E c
  apply subset_antisymm
  · intro b hb
    apply mem_singleton_iff.2
    by_contra hne
    by_cases hHas : ∃ x∈F,x∈RepellingInfinite d
    · obtain ⟨x,hx,hRP⟩ := hHas
      have hcx := actualRationalFiber_mem_symm hc hx
      rw [rationalFiber_singleton_of_repelling hd E hE hRig hRP] at hcx
      have hcEq : c=x := mem_singleton_iff.1 hcx
      have hF : F={c} := by
        dsimp [F]
        rw [hcEq]
        exact rationalFiber_singleton_of_repelling hd E hE hRig hRP
      exact hne (mem_singleton_iff.1 (hF ▸ hsub hb))
    have hRP : (F∩RepellingInfinite d).Subsingleton := fun x hx =>
      False.elim (hHas ⟨x,hx.1,hx.2⟩)
    rcases rationalFiber_in_closed_hyperbolic_pieces hd E hE hc hRP with hF|hF|hF
    · exact hne (hF (hsub hb) hcF)
    · obtain ⟨H,hH,hFH⟩ := hF
      exact hb.2 (hHyp H hH c (hFH hcF) b (hFH (hsub hb)) (Ne.symm hne))
    · obtain ⟨H,hH,hbH⟩ := mem_iUnion₂.1 (hF (hsub hb))
      exact hb.2 (hHyp H hH.1 c hH.2 b hbH (Ne.symm hne))
  · exact singleton_subset_iff.2 (mem_fullFiber_self hc)

end GeneralMultibrot.FullFiberClosureReduction
