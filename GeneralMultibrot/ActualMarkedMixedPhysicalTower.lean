/-
Genuine mixed census retaining the selected global satellite
portrait at the actual generating step. The old MixedNext tag
erased the minimal angular period and therefore cannot on its own
identify an arbitrary satellite-stage denominator. Here the exact
A,B and phase period n*r are retained, yielding the already checked
actual raw-to-physical Stage tower for any eventual pure satellite
tail after a finite mixed/primitive prefix. Primitive and finite-stop
branches retain their original audited interfaces by forgetting.
-/
module
public import GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
public import GeneralMultibrot.ActualPrimitiveMixedBoundaryBridge
public import GeneralMultibrot.ActualPairedPhysicalStageTowerMarked

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualGlobalInitialTracked
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualPrimitiveMixedDeepReturns GeneralMultibrot.ActualStrongPairedSatelliteCensus
open GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedPhysicalStageTowerMarked
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMarkedMixedPhysicalTower
set_option maxHeartbeats 2800000

/-- A true primitive mixed next step, retaining the exact failed
satellite test in the same model pair and with the same selected
old divider that enters the primitive lift. -/
def MarkedPhysicalPrimitiveStep {d:ℕ}{hd:2≤d}{a b:ℂ}(A B:MixedState d hd a b):Prop:=
  ∃s:ℕ,2≤s∧∃C:SharedRelativeCharts A.2,∃P:PrimitiveLiftData (s:=s) C,
    B=⟨A.1*s,P.new⟩∧Nonempty (ModelSatelliteTestFailure C)

theorem marked_physical_primitive_step_forget {d:ℕ}{hd:2≤d}{a b:ℂ}
    {A B:MixedState d hd a b}(h:MarkedPhysicalPrimitiveStep A B):PhysicalPrimitiveStep A B:=by
  obtain ⟨s,hs,C,P,hB,_⟩:=h
  exact ⟨s,hs,C,P,hB⟩

/-- At an actual mixed stop, retain the genuine same-model failed
characteristic satellite recurrence together with the exact initial
noncentral kingdom, and the finite/infinite principal nest. -/
def MarkedMixedStop {d:ℕ}{hd:2≤d}{a b:ℂ}(A:MixedState d hd a b):Prop:=
  ∃C:SharedRelativeCharts A.2,∃T:PrincipalState C 1 1,
    EntryStage T∧Nonempty (ModelSatelliteTestFailure C)∧
    ((∃m:ℕ,∃V:ℕ→PrincipalState C 1 1,V 0=T∧(∀i < m,PrincipalNext (V i) (V (i+1)))∧NoReturnAt (V m))∨
      (∃V:ℕ→PrincipalState C 1 1,V 0=T∧(∀i:ℕ,PrincipalNext (V i) (V (i+1)))∧∀i:ℕ,T.1+2*i≤(V i).1))

theorem marked_mixed_stop_forget {d:ℕ}{hd:2≤d}{a b:ℂ}
    {A:MixedState d hd a b}(h:MarkedMixedStop A):MixedStop A:=by
  obtain ⟨C,T,hE,_,hStop⟩:=h
  exact ⟨C,T,hE,hStop⟩

/-- Every marked next step retains the genuine original mixed
witness and either actual primitive lift data or the genuine raw
satellite step with exact angular period, not only its erased tag. -/
def MarkedMixedNext {d:ℕ}{hd:2≤d}{a b:ℂ}(A B:MixedState d hd a b):Prop:=
  MixedNext A B∧(MarkedPhysicalPrimitiveStep A B∨ActualSatelliteStep hd A B)

theorem actual_marked_mixed_stop_or_next {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:MixedState d hd a b):
    MarkedMixedStop A∨∃B:MixedState d hd a b,MarkedMixedNext A B:=by
  obtain ⟨C⟩:=actual_shared_relative_charts_exists hd ha hb hCut A.2
  rcases actual_shared_relative_satellite_or_primitive_entry_marked hd ha hb hCut C one_pos one_pos with hSat|hPrim
  · obtain ⟨r,hr,T,hA,hB,hx,hy,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩:=hSat
    let B:MixedState d hd a b:=⟨A.1*r,T⟩
    have hNext:MixedNext A B:=⟨r,hr,T,rfl,hA,hB,C,Or.inl ⟨hx,hy⟩⟩
    have hRaw:ActualSatelliteStep hd A B:=
      ⟨r,hr,rfl,hA,hB,C.x,hx,C.y,hy,C.hxP,C.hyP,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩
    exact Or.inr ⟨B,hNext,Or.inr hRaw⟩
  · obtain ⟨k,hk,hrA,hrB,hBefore,hDataA,hDataB,⟨N⟩,hFailure⟩:=hPrim
    let E:PrincipalState C 1 1:=⟨k,N⟩
    have hE:EntryStage E:=⟨hk,hrA,hrB,hBefore,hDataA,hDataB⟩
    rcases actual_principal_census hd ha hb hCut E with hFin|hInf
    · obtain ⟨m,V,hV,hStep,hStop⟩:=hFin
      rcases hStop with hNo|hTrap
      · exact Or.inl ⟨C,E,hE,hFailure,Or.inl ⟨m,V,hV,hStep,hNo⟩⟩
      · obtain ⟨r,hr,hMin,hOrb,⟨P⟩⟩:=hTrap
        let B:MixedState d hd a b:=⟨A.1*r,P.new⟩
        have hNext:MixedNext A B:=⟨r,hr,P.new,rfl,P.nestA,P.nestB,C,Or.inr ⟨E,hE,m,V,hV,hStep,hMin,hOrb,P,rfl⟩⟩
        have hPrim:MarkedPhysicalPrimitiveStep A B:=⟨r,hr,C,P,rfl,hFailure⟩
        exact Or.inr ⟨B,hNext,Or.inl hPrim⟩
    · exact Or.inl ⟨C,E,hE,hFailure,Or.inr hInf⟩

/-- Iterate the actual strengthened generator, retaining the true
selected witnesses at every successful finite depth. -/
theorem actual_marked_global_mixed_finite_or_infinite {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      ((∃m:ℕ,(∀i < m,MarkedMixedNext (V i) (V (i+1)))∧MarkedMixedStop (V m))∨
        ((∀i:ℕ,MarkedMixedNext (V i) (V (i+1)))∧∀i:ℕ,2^i≤(V i).1)):=by
  classical
  obtain ⟨S0,hA,hB⟩:=actual_global_strong_initial hd ha hb
  let A0:MixedState d hd a b:=⟨1,S0⟩
  let next(A:MixedState d hd a b):MixedState d hd a b:=
    if h:MarkedMixedStop A then A else Classical.choose ((actual_marked_mixed_stop_or_next hd ha hb hCut A).resolve_left h)
  let V:ℕ→MixedState d hd a b:=fun i=>next^[i] A0
  have hV0:V 0=A0:=rfl
  have hStep(i:ℕ)(h:¬MarkedMixedStop (V i)):MarkedMixedNext (V i) (V (i+1)):=by
    have he:V (i+1)=next (V i):=by simp only [V,iterate_succ_apply']
    rw [he]
    simpa only [next,dif_neg h] using Classical.choose_spec ((actual_marked_mixed_stop_or_next hd ha hb hCut (V i)).resolve_left h)
  refine ⟨V,by rw [hV0],hA,hB,?_⟩
  by_cases h:∃i:ℕ,MarkedMixedStop (V i)
  · let m:=Nat.find h
    exact Or.inl ⟨m,fun i hi=>hStep i (fun he=>(not_le_of_gt hi) (Nat.find_min' h he)),Nat.find_spec h⟩
  · have hN(i:ℕ):MarkedMixedNext (V i) (V (i+1)):=hStep i (fun e=>h ⟨i,e⟩)
    refine Or.inr ⟨hN,?_⟩
    intro i
    induction i with
    | zero=>simp [hV0,A0]
    | succ i ih=>
      have he:2*(V i).1≤(V (i+1)).1:=(actual_mixed_step_period_and_nest (hN i).1).1
      rw [pow_succ,Nat.mul_comm]
      exact (Nat.mul_le_mul_left 2 ih).trans he

/-- If primitive lifts are not arbitrarily late, the exact retained
raw satellite witnesses of the eventual tail yield one genuine
PhysicalTower based at the actual absolute period of the preceding
mixed state. Every source divider remains in the corresponding raw
value fill. Its first parent is genuinely fixed by that Stage's Link,
and all future centers and roots are aligned by the earlier verified
tower theorems. No inference of periods from erased satellite tags. -/
theorem actual_marked_mixed_infinite_deep_or_physical_tower {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)(hNext:∀i:ℕ,MarkedMixedNext (V i) (V (i+1)))
    (hGrowth:∀i:ℕ,2^i≤(V i).1):
    (DeepLittleReturns d a∧DeepLittleReturns d b)∨
      ∃ N:ℕ,∃ T:PhysicalTower d hd E a b (V N).1,
        (∀i:ℕ,towerPeriod (V N).1 T.q i=(V (N+i)).1)∧
        ∀i:ℕ,(T.stage i).S.x∈criticalIter d a '' littleFill (V (N+i+1)).2.base.left.L:=by
  classical
  by_cases hMany:∀N:ℕ,∃ i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))
  · apply Or.inl
    apply actual_primitive_infinite_mixed_deep_returns hd ha.1 hb.1 V hGrowth
    intro N
    obtain ⟨i,hi,hP⟩:=hMany N
    exact ⟨i,hi,marked_physical_primitive_step_forget hP⟩
  · push_neg at hMany
    obtain ⟨N,hN⟩:=hMany
    let s:ℕ→PairState d hd a b:=fun i=>V (N+i)
    have hStep(i:ℕ):ActualSatelliteStep hd (s i) (s (i+1)):=by
      change ActualSatelliteStep hd (V (N+i)) (V (N+(i+1)))
      rw [show N+(i+1)=N+i+1 by omega]
      exact (hNext (N+i)).2.resolve_left (hN _ (by omega))
    obtain ⟨T,hP,hMark⟩:=actual_marked_physical_tower_of_paired_recursion hd E hE ha hb hCut s hStep
    refine Or.inr ⟨N,T,hP,?_⟩
    intro i
    rw [show N+i+1=N+(i+1) by omega]
    exact hMark i

/-- The genuine global mixed census with the stronger eventual pure
satellite alternative bundled as a real physical tower of the actual
original two parameters. Existing finite/primitive analytic endpoints
consume the retained raw data directly. -/
theorem actual_global_marked_mixed_three_branch {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      ((∃m:ℕ,(∀i < m,MarkedMixedNext (V i) (V (i+1)))∧MarkedMixedStop (V m))∨
        ((∀i:ℕ,MarkedMixedNext (V i) (V (i+1)))∧(∀i:ℕ,2^i≤(V i).1)∧
          ((DeepLittleReturns d a∧DeepLittleReturns d b)∨
            ∃ N:ℕ,∃ T:PhysicalTower d hd E a b (V N).1,
              (∀i:ℕ,towerPeriod (V N).1 T.q i=(V (N+i)).1)∧
              ∀i:ℕ,(T.stage i).S.x∈criticalIter d a '' littleFill (V (N+i+1)).2.base.left.L))):=by
  obtain ⟨V,hV,hA,hB,hCase⟩:=actual_marked_global_mixed_finite_or_infinite hd ha hb hCut
  refine ⟨V,hV,hA,hB,?_⟩
  rcases hCase with hFinite|⟨hNext,hGrowth⟩
  · exact Or.inl hFinite
  · exact Or.inr ⟨hNext,hGrowth,actual_marked_mixed_infinite_deep_or_physical_tower hd E hE ha hb hCut V hNext hGrowth⟩

end GeneralMultibrot.ActualMarkedMixedPhysicalTower
