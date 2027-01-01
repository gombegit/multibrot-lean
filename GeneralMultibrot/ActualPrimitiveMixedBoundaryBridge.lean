/- Consolidated actual primitive mixed dynamic-to-analytic topology and boundary reduction. Original drafts SHA archived. -/
module
public import GeneralMultibrot.ActualGlobalMixedCensus
public import GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.LittleCycleDensity
public import GeneralMultibrot.ActualRepellingPairFiniteCutReduction
@[expose] public section
noncomputable section

section PartActualPrimitiveMixedDeepReturns
/- Actual global phase disjointness after any final primitive
   relative return, even after satellite ancestors. The old
   tracked marked intersection invariant suffices: every common
   point in phase zero and another parent phase is fixed by the
   physical parent-return map. Relative primitive disjointness
   excludes it. The resulting actual high-period cycles satisfy
   the full DeepLittleReturns topology required by analytic QC
   rigidity; no primitive parameter tuning or MLC is assumed. -/
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualPrimitiveLiftTrackedReturn GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSatelliteMarkedIntersections
open GeneralMultibrot.ActualHybridPhaseEquivariance GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleCycleDensity
namespace GeneralMultibrot.ActualPrimitiveMixedDeepReturns
set_option maxHeartbeats 2000000

/-- The actual periodic exterior phase at a previous marked
intersection forces the physical parent return to fix that point. -/
lemma actual_marked_parent_intersection_fixed {d n:ℕ}{hd:2 ≤ d}{c:ℂ}
    (hc:c ∈ multibrotSet d)(T:TrackedReturn d hd c n)
    {i:ℕ}(hi:0 < i)(hin:i < n){z:ℂ}
    (hz:z ∈ littleFill T.L∩((criticalIter d c)^[i] '' littleFill T.L)):
    (criticalIter d c)^[n] z=z:=by
  obtain ⟨u,hu,hP,hL⟩:=T.hMarks i hi hin z hz
  have hP':u^(d^n)=u:=by simpa only [Nat.mul_one] using hP
  have h:=image_ray_lands hd (globalChart d hd) hc hu n hL
  rw [hP'] at h
  exact tendsto_nhds_unique h hL

/-- If phase zero of a forward-invariant return is disjoint from
every other phase, all the physical phases are mutually disjoint.
This only uses the actual full iterate, not hypothetical inverse
sheets. -/
theorem all_phase_disjoint_of_zero {d p:ℕ}{c:ℂ}(L:LittleReturn d c p)
    (hZero:∀i:ℕ,0 < i→i < p→Disjoint (littleFill L) ((criticalIter d c)^[i] '' littleFill L)):
    ∀i < p,∀j < p,i ≠ j→Disjoint ((criticalIter d c)^[i] '' littleFill L)
      ((criticalIter d c)^[j] '' littleFill L):=by
  have hOrdered:∀i j:ℕ,i < j→j < p→Disjoint ((criticalIter d c)^[i] '' littleFill L)
      ((criticalIter d c)^[j] '' littleFill L):=by
    intro i j hij hj
    let f:=criticalIter d c
    apply disjoint_left.2
    intro z hzI hzJ
    obtain ⟨u,hu,huE⟩:=hzI
    obtain ⟨v,hv,hvE⟩:=hzJ
    have h0:f^[p] u ∈ littleFill L:=littleFill_return_invariant L hu
    have h1:f^[p] v ∈ littleFill L:=littleFill_return_invariant L hv
    have he:f^[j] v=f^[i] u:=hvE.trans huE.symm
    have hE:f^[p-i] (f^[j] v)=f^[p-i] (f^[i] u):=congrArg (f^[p-i]) he
    rw [←iterate_add_apply f (p-i) j v,←iterate_add_apply f (p-i) i u,
      show p-i+j=(j-i)+p by omega,show p-i+i=p by omega,iterate_add_apply f (j-i) p v] at hE
    exact disjoint_left.1 (hZero (j-i) (by omega) (by omega)) h0 ⟨f^[p] v,h1,hE⟩
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact hOrdered i j hij hj
  · exact (hOrdered j i hji hi).symm

/-- Same-parent relative primitive disjointness plus the actual
marked old intersections gives complete global disjointness of
physical phases at the new absolute period n*s. -/
theorem actual_primitive_child_global_phases_disjoint {d n s:ℕ}(hd:2 ≤ d)(hn:0 < n)(hs:2 ≤ s)
    {c:ℂ}(hc:c ∈ multibrotSet d)(T:TrackedReturn d hd c n)(C:ModelChart T)
    (Tnew:TrackedReturn d hd c (n*s))(N:LittleReturn d C.a s)
    (hNest:littleFill Tnew.L⊆littleFill T.L)
    (hImg:C.J '' littleFill Tnew.L=littleFill N)
    (hPrim:∀i < s,∀j < s,i ≠ j→Disjoint ((criticalIter d C.a)^[i] '' littleFill N)
      ((criticalIter d C.a)^[j] '' littleFill N)):
    ∀i < n*s,∀j < n*s,i ≠ j→Disjoint ((criticalIter d c)^[i] '' littleFill Tnew.L)
      ((criticalIter d c)^[j] '' littleFill Tnew.L):=by
  apply all_phase_disjoint_of_zero Tnew.L
  intro i hi hil
  apply disjoint_left.2
  intro z hzK hzI
  have hzOld:z ∈ littleFill T.L:=hNest hzK
  have hOut:z ∈ ((criticalIter d c)^[i] '' littleFill T.L):=image_mono hNest hzI
  have hzM:C.J z ∈ littleFill N:=hImg ▸ mem_image_of_mem C.J hzK
  have hzI0:C.J z ∈ (criticalIter d C.a)^[0] '' littleFill N:=by simpa using hzM
  by_cases hmod:i%n=0
  · let j:=i/n
    have hij:i=n*j:=by
      have e:=Nat.mod_add_div i n
      rw [hmod,zero_add] at e
      exact e.symm
    have hj:0 < j:=Nat.pos_of_ne_zero (fun hj0=>hi.ne' (by simpa [hj0] using hij))
    have hjs:j < s:=by
      by_contra h
      have e:=Nat.mul_le_mul_left n (show s ≤ j by omega)
      omega
    obtain ⟨w,hw,he⟩:=hzI
    have hwM:C.J w ∈ littleFill N:=hImg ▸ mem_image_of_mem C.J hw
    have hCJ:C.J z=(criticalIter d C.a)^[j] (C.J w):=by
      rw [←he,hij,iterate_mul]
      exact actual_old_fill_iterate_conjugacy C (hNest hw) j
    exact disjoint_left.1 (hPrim 0 (by omega) j hjs hj.ne) hzI0 ⟨C.J w,hwM,hCJ.symm⟩
  · have hM:=actual_little_phase_image_mod hd T.L T.hU T.hVc T.hVb T.h0 i
    rw [hM] at hOut
    have hFixed:=actual_marked_parent_intersection_fixed hc T
      (Nat.pos_of_ne_zero hmod) (Nat.mod_lt i hn) ⟨hzOld,hOut⟩
    have hModelFix:criticalIter d C.a (C.J z)=C.J z:=by
      rw [← C.Conj z (C.KV hzOld),hFixed]
    have hz1:C.J z ∈ (criticalIter d C.a)^[1] '' littleFill N:=
      ⟨C.J z,hzM,by simpa only [iterate_one] using hModelFix⟩
    exact disjoint_left.1 (hPrim 0 (by omega) 1 (by omega) (by omega)) hzI0 hz1

/-- Certified actual primitive-ending step, not merely a primitive
relative word. The data is the previously verified actual lifted
paired restriction. -/
def PhysicalPrimitiveStep {d:ℕ}{hd:2 ≤ d}{a b:ℂ}
    (A B:MixedState d hd a b):Prop:=
  ∃s:ℕ,2 ≤ s∧∃C:SharedRelativeCharts A.2,∃P:PrimitiveLiftData (s:=s) C,
    B=⟨A.1*s,P.new⟩

/-- A true final primitive lift yields actual deep-return conditions
on either side, including fullness of the whole little-cycle
complement. All phase intersections are empty. -/
theorem tracked_cycle_geometry_of_disjoint {d p:ℕ}(hd:2 ≤ d)(hp:0 < p){c:ℂ}
    (T:TrackedReturn d hd c p)
    (hDis:∀i < p,∀j < p,i ≠ j→Disjoint ((criticalIter d c)^[i] '' littleFill T.L)
      ((criticalIter d c)^[j] '' littleFill T.L)):
    (0:ℂ) ∈ littleFill T.L∧
    (∀ i,0 < i→i < p→∀z ∈ littleFill T.L,(criticalIter d c)^[i] z ≠ 0)∧
    IsPreconnected (littleCycle T.L)ᶜ∧
    (∀i j:ℕ,i < p→j < p→i ≠ j→
      (((criticalIter d c)^[i] '' littleFill T.L)∩((criticalIter d c)^[j] '' littleFill T.L)).Finite):=by
  have hFull:=actual_littleCycle_full_from_marking hd hp T.L T.hU T.hVb T.hVf T.hSkip T.h0
    (fun _=>0) (fun i j hij hj z hz=>
      (disjoint_left.1 (hDis i (hij.trans hj) j hj hij.ne) hz.1 hz.2).elim)
  refine ⟨T.h0,fun i hi hip z hz=>T.hSkip z (littleFill_subset_U T.L hz) i hi hip,hFull,?_⟩
  intro i j hi hj hij
  rw [disjoint_iff_inter_eq_empty.1 (hDis i hi j hj hij)]
  exact finite_empty

/-- Arbitrarily late genuine primitive steps in a mixed paired
census give actual DeepLittleReturns on BOTH original polynomials.
No hypothesis about the number or size of intervening satellite
steps occurs. -/
theorem actual_primitive_infinite_mixed_deep_returns {d:ℕ}(hd:2 ≤ d)
    {a b:ℂ}(ha:a ∈ multibrotSet d)(hb:b ∈ multibrotSet d)
    (V:ℕ→MixedState d hd a b)(hGrowth:∀i:ℕ,2^i ≤ (V i).1)
    (hMany:∀N:ℕ,∃i ≥ N,PhysicalPrimitiveStep (V i) (V (i+1))):
    DeepLittleReturns d a∧DeepLittleReturns d b:=by
  constructor
  · intro N
    obtain ⟨i,hi,hStep⟩:=hMany N
    obtain ⟨s,hs,C,P,hEq⟩:=hStep
    have hBound:N ≤ (V (i+1)).1:=hi.trans ((Nat.le_succ i).trans ((i+1).lt_two_pow_self.le.trans (hGrowth (i+1))))
    rw [hEq] at hBound
    have hn:= (V i).2.base.hn
    have hp:0 < (V i).1*s:=Nat.mul_pos hn (by omega)
    have hDis:=actual_primitive_child_global_phases_disjoint hd hn hs ha
      (V i).2.base.left C.Ca P.new.base.left P.Na P.nestA P.imageA P.primitiveA
    exact ⟨(V i).1*s,hBound,hp,P.new.base.left.L,tracked_cycle_geometry_of_disjoint hd hp P.new.base.left hDis⟩
  · intro N
    obtain ⟨i,hi,hStep⟩:=hMany N
    obtain ⟨s,hs,C,P,hEq⟩:=hStep
    have hBound:N ≤ (V (i+1)).1:=hi.trans ((Nat.le_succ i).trans ((i+1).lt_two_pow_self.le.trans (hGrowth (i+1))))
    rw [hEq] at hBound
    have hn:=(V i).2.base.hn
    have hp:0 < (V i).1*s:=Nat.mul_pos hn (by omega)
    have hDis:=actual_primitive_child_global_phases_disjoint hd hn hs hb
      (V i).2.base.right C.Cb P.new.base.right P.Nb P.nestB P.imageB P.primitiveB
    exact ⟨(V i).1*s,hBound,hp,P.new.base.right.L,tracked_cycle_geometry_of_disjoint hd hp P.new.base.right hDis⟩

end GeneralMultibrot.ActualPrimitiveMixedDeepReturns

namespace GeneralMultibrot.ActualPrimitiveMixedDeepReturns

/-- Actual satellite-tagged mixed step, including the previously
verified physical nesting and capture of both old dividing marks. -/
def PhysicalSatelliteStep {d:ℕ}{hd:2 ≤ d}{a b:ℂ}
    (A B:MixedState d hd a b):Prop:=
  ∃s:ℕ,2 ≤ s∧∃T:StrongPairedReturn d hd a b (A.1*s),
    B=⟨A.1*s,T⟩∧littleFill T.base.left.L⊆littleFill A.2.base.left.L∧
    littleFill T.base.right.L⊆littleFill A.2.base.right.L∧
    ∃C:SharedRelativeCharts A.2,C.x ∈ littleFill T.base.left.L∧C.y ∈ littleFill T.base.right.L

lemma physical_mixed_step_dichotomy {d:ℕ}{hd:2 ≤ d}{a b:ℂ}
    {A B:MixedState d hd a b}(h:MixedNext A B):
    PhysicalPrimitiveStep A B∨PhysicalSatelliteStep A B:=by
  obtain ⟨r,hr,T,hEq,hA,hB,C,hCase⟩:=h
  rcases hCase with hSat|hPrim
  · exact Or.inr ⟨r,hr,T,hEq,hA,hB,C,hSat⟩
  · obtain ⟨E,hE,m,W,hW,hNext,hMin,hTrap,P,hP⟩:=hPrim
    exact Or.inl ⟨r,hr,C,P,by rw [hEq,←hP]⟩

/-- The true infinite mixed census has either arbitrarily deep
actual globally disjoint primitive cycles on both polynomials
or an eventual pure physical satellite tail. This is an exact
analytic-input dichotomy, not a final MLC or size theorem. -/
theorem actual_mixed_infinite_deep_or_pure_satellite {d:ℕ}(hd:2 ≤ d)
    {a b:ℂ}(ha:a ∈ multibrotSet d)(hb:b ∈ multibrotSet d)
    (V:ℕ→MixedState d hd a b)(hNext:∀i:ℕ,MixedNext (V i) (V (i+1)))
    (hGrowth:∀i:ℕ,2^i ≤ (V i).1):
    (DeepLittleReturns d a∧DeepLittleReturns d b)∨
      ∃N:ℕ,∀i ≥ N,PhysicalSatelliteStep (V i) (V (i+1)):=by
  classical
  by_cases h:∀N:ℕ,∃i ≥ N,PhysicalPrimitiveStep (V i) (V (i+1))
  · exact Or.inl (actual_primitive_infinite_mixed_deep_returns hd ha hb V hGrowth h)
  · push_neg at h
    obtain ⟨N,hN⟩:=h
    exact Or.inr ⟨N,fun i hi=>(physical_mixed_step_dichotomy (hNext i)).resolve_left (hN i hi)⟩

end GeneralMultibrot.ActualPrimitiveMixedDeepReturns

namespace GeneralMultibrot.ActualPrimitiveMixedDeepReturns

/-- Exact analytic endpoint for the primitive-infinite mixed branch.
The remaining substantive input is the actual uniformly QC finite
comparison maps, agreeing on the whole exterior beyond shrinking
Green cutoffs. None of the deep-return topology or empty-interior
requirements is assumed. -/
theorem actual_primitive_infinite_mixed_rigidity_from_comparisons
    {d:ℕ}(hd:2 ≤ d){a b:ℂ}(ha:a ∈ frontier (multibrotSet d))(hb:b ∈ multibrotSet d)
    (V:ℕ→MixedState d hd a b)(hGrowth:∀i:ℕ,2^i ≤ (V i).1)
    (hMany:∀N:ℕ,∃i ≥ N,PhysicalPrimitiveStep (V i) (V (i+1)))
    {A:ℕ→ℂ→ℂ}{τ:ℕ→ℝ}{K:ℝ}
    (hQC:∀n,NoWanderingDomains.IsQCGeometric (A n) K)
    (hcut:∀n z,τ n < greenPotential d a z→
      A n z=globalChi d hd b (globalPhi d hd a z))
    (hτ:Tendsto τ atTop (𝓝 0)):a=b:=by
  have haM:a ∈ multibrotSet d:=(isClosed_multibrotSet d).frontier_subset ha
  have hDeep:DeepLittleReturns d a:=(actual_primitive_infinite_mixed_deep_returns
    hd haM hb V hGrowth hMany).1
  exact deep_boundary_rigidity_from_comparisons hd ha hb hDeep hQC hcut hτ

/-- Actual three-way mixed census, already carrying the physical deep
return input at the infinitely primitive branch, while retaining the
genuine paired states and exact period growth for further geometry. -/
theorem actual_global_mixed_three_branch_census {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      ((∃m:ℕ,(∀i < m,MixedNext (V i) (V (i+1)))∧MixedStop (V m))∨
        ((∀i:ℕ,MixedNext (V i) (V (i+1)))∧(∀i:ℕ,2^i≤(V i).1)∧
          ((DeepLittleReturns d a∧DeepLittleReturns d b)∨
            ∃N:ℕ,∀i≥N,PhysicalSatelliteStep (V i) (V (i+1))))):=by
  obtain ⟨V,hV,hA,hB,hCase⟩:=actual_global_mixed_finite_or_infinite hd ha hb hCut
  refine ⟨V,hV,hA,hB,?_⟩
  rcases hCase with hFinite|⟨hNext,hGrowth⟩
  · exact Or.inl hFinite
  · exact Or.inr ⟨hNext,hGrowth,actual_mixed_infinite_deep_or_pure_satellite hd ha.1 hb.1 V hNext hGrowth⟩

end GeneralMultibrot.ActualPrimitiveMixedDeepReturns
end PartActualPrimitiveMixedDeepReturns

section PartActualRepellingBoundaryPairReduction
/- Pointwise bad-continuum reduction restricted to the actual
boundary. All interior parameters have connected neighborhoods
by their genuine small Euclidean balls. Hence the analytic
boundary-rigidity endpoint can be applied to the two bad points
without assuming that every all-repelling parameter is boundary
or using absence of invariant line fields. -/
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ContinuumBadSet
open GeneralMultibrot.ActualParameterCensus GeneralMultibrot.ActualIrrationalNeutralMLC
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualRepellingBoundaryPairReduction
set_option maxHeartbeats 2200000

lemma complex_interior_connectedNeighborhoods {M:Set ℂ}{c:ℂ}
    (hc:c ∈ interior M):
    ConnectedNeighborhoods (⟨c,interior_subset hc⟩:M):=by
  apply connectedNeighborhoods_of_relative_metric
  intro ε hε
  obtain ⟨δ,hδ,hM⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  let r:=min ε δ
  have hr:0 < r:=lt_min hε hδ
  have hSub:ball c r⊆M:=(ball_subset_ball (min_le_right _ _)).trans hM
  have hEq:M∩ball c r=ball c r:=inter_eq_right.2 hSub
  refine ⟨ball c r,isOpen_ball,mem_ball_self hr,?_ ,?_⟩
  · rw [hEq]
    exact (convex_ball c r).isPreconnected
  · rw [hEq]
    exact ball_subset_ball (min_le_left _ _)

/-- Genuine nonlocal connectivity implies two distinct all-repelling,
infinite-critical-orbit boundary points indistinguishable by every
finite physical cut. The extra boundary conclusion is proved from
the bad-continuum property, not a density of hyperbolicity theorem. -/
theorem actual_bad_repelling_boundary_pair {d:ℕ}(hd:2 ≤ d)
    (hbad:¬LocallyConnectedSpace (multibrotSet d)):
    ∃a b:ℂ,a ∈ RepellingInfinite d∧b ∈ RepellingInfinite d∧
      a ∈ frontier (multibrotSet d)∧b ∈ frontier (multibrotSet d)∧
      a ≠ b∧Indistinguishable d a b:=by
  have hNot:¬∀x:multibrotSet d,ConnectedNeighborhoods x:=fun h=>
    hbad (locallyConnectedSpace_of_connectedNeighborhoods h)
  push Not at hNot
  obtain ⟨p,hp⟩:=hNot
  have hbadp:¬Cik (multibrotSet d) p:=fun h=>hp ((cik_iff_connectedNeighborhoods p).1 h)
  obtain ⟨L,hSub,_,hLC,_,hN,hB,hCut⟩:=bad_continuum
    (actual_parameter_chart_bij_and_connected d hd).2.isPreconnected
    (isCompact_multibrotSet_of_two_le hd) p.2 hbadp one_pos
  have hTwo:=nontrivial_diff_countable hLC hN (algebraicExceptional_countable hd)
  obtain ⟨a,ha,b,hb,hne⟩:=hTwo
  have hRep (c:ℂ)(hc:c ∈ L\algebraicExceptional d):c ∈ RepellingInfinite d:=by
    have hcM:c ∈ multibrotSet d:=(hSub hc.1).1
    rcases actual_parameter_census hd hcM with he|hAtt|hNeu|hRep
    · exact False.elim (hc.2 he)
    · exact False.elim (hB c hc.1 ((cik_iff_connectedNeighborhoods (⟨c,hcM⟩:multibrotSet d)).2
        (actual_hyperbolic_connectedNeighborhoods hd hAtt)))
    · exact False.elim (hB c hc.1 ((cik_iff_connectedNeighborhoods (⟨c,hcM⟩:multibrotSet d)).2
        (actual_irrational_neutral_connectedNeighborhoods hd hcM hNeu)))
    · exact hRep
  have hFront (c:ℂ)(hc:c ∈ L):c ∈ frontier (multibrotSet d):=by
    rw [frontier,(isClosed_multibrotSet d).closure_eq]
    refine ⟨(hSub hc).1,?_⟩
    intro hi
    exact hB c hc ((cik_iff_connectedNeighborhoods (⟨c,interior_subset hi⟩:multibrotSet d)).2
      (complex_interior_connectedNeighborhoods hi))
  exact ⟨a,b,hRep a ha,hRep b hb,hFront a ha.1,hFront b hb.1,hne,
    fun L hL hF hA hB=>hCut L hL hF a ha.1 hA b hb.1 hB⟩

theorem actual_multibrot_lc_of_boundary_repelling_pair_separation {d:ℕ}(hd:2 ≤ d)
    (hSep:∀a b:ℂ,a ∈ RepellingInfinite d→b ∈ RepellingInfinite d→
      a ∈ frontier (multibrotSet d)→b ∈ frontier (multibrotSet d)→
      Indistinguishable d a b→a=b):LocallyConnectedSpace (multibrotSet d):=by
  by_contra hbad
  obtain ⟨a,b,ha,hb,haB,hbB,hne,hCut⟩:=actual_bad_repelling_boundary_pair hd hbad
  exact hne (hSep a b ha hb haB hbB hCut)

end GeneralMultibrot.ActualRepellingBoundaryPairReduction
end PartActualRepellingBoundaryPairReduction
