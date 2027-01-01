/- The same genuine normalized mixed generator with literal identity models at the genuine period-one start. -/
module
public import GeneralMultibrot.ActualMarkedMixedDividingCensus
public import GeneralMultibrot.ActualAKLSSharedNormalizedCharts
public import GeneralMultibrot.ActualAKLSPeriodOneIdentity
public import GeneralMultibrot.ActualMarkedMixedPhysicalTower
public import GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
public import GeneralMultibrot.ActualPrimitivePrefixResidue
public import GeneralMultibrot.ActualPrimitiveMixedBoundaryBridge
public import GeneralMultibrot.ActualPairedPhysicalStageTowerMarked

public import GeneralMultibrot.ActualAKLSIdentityDividingCensus
public import GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure
public import GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed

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
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
open GeneralMultibrot.ActualPrimitivePrefixResidue GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.ActualAKLSPeriodOneIdentity
open GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualPrimitivePrincipalWithEndpointClosure
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualSharedRelativeMixedEntryResiduesClosed
open GeneralMultibrot.ActualSatelliteStepPeriodicEndpoint
namespace GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
set_option maxHeartbeats 2800000

def EndpointPair {d:ℕ}{hd:2≤d}{a b:ℂ}(A:MixedState d hd a b):Prop:=
  PeriodicLandingClosed hd a (littleFill A.2.base.left.L)∧
  PeriodicLandingClosed hd b (littleFill A.2.base.right.L)

theorem actual_identity_normalized_endpoint_mixed_dividing_stop_or_next {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:MixedState d hd a b)(hOld:EndpointPair A):
    IdentityNormalizedMarkedMixedStop A∨∃B:MixedState d hd a b,DividingMixedNext A B∧EndpointPair B:=by
  obtain ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf⟩:=actual_normalized_charts_main_identity hd ha hb hCut A
  rcases actual_shared_relative_satellite_or_primitive_entry_residues_closed hd ha hb hCut C one_pos one_pos with hSat|hPrim
  · obtain ⟨r,hr,T,hA,hB,hx,hy,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB,hClA,hClB,hSa,hSb,X,hX,hSub,hResidue⟩:=hSat
    let B:MixedState d hd a b:=⟨A.1*r,T⟩
    have hNext:MixedNext A B:=⟨r,hr,T,rfl,hA,hB,C,Or.inl ⟨hx,hy⟩⟩
    have hRaw:ActualSatelliteStep hd A B:=
      ⟨r,hr,rfl,hA,hB,C.x,hx,C.y,hy,C.hxP,C.hyP,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩
    have hEvent:X⊆pulledPhases d 0 (dividingPhases d hd a (A.1*C.q)):=phase_subset_dividing_of_portrait C hSub
    have hNewA:PeriodicLandingClosed hd a (littleFill T.base.left.L):=by
      intro p w u hp hw E hE hEK hu hLand
      have hwOld:=hOld.1 hp hw hE (fun v hv=>by
        obtain ⟨z,hz,hzL⟩:=hEK v hv
        exact ⟨z,hA hz,hzL⟩) hu hLand
      exact actual_satellite_step_periodic_angle_landing hd A.2.base.hn hr hp ha
        A.2.base.left T.base.left hA hx C.hxP hG.2.2.1 hB1 hG.1 hG.2.1 hAP hClA hSa
        hwOld hw hE hEK hu hLand
    have hNewB:PeriodicLandingClosed hd b (littleFill T.base.right.L):=by
      intro p w u hp hw E hE hEK hu hLand
      have hwOld:=hOld.2 hp hw hE (fun v hv=>by
        obtain ⟨z,hz,hzL⟩:=hEK v hv
        exact ⟨z,hB hz,hzL⟩) hu hLand
      exact actual_satellite_step_periodic_angle_landing hd A.2.base.hn hr hp hb
        A.2.base.right T.base.right hB hy C.hyP hG'.2.2.1 hB1 hG'.1 hG'.2.1 hAP hClB hSb
        hwOld hw hE hEK hu hLand
    exact Or.inr ⟨B,⟨⟨hNext,Or.inr hRaw⟩,r,hr,rfl,0,A.1*C.q,
      Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩,hNewA,hNewB⟩
  · obtain ⟨k,hk,hrA,hrB,hBefore,hDataA,hDataB,⟨N⟩,hFailure⟩:=hPrim
    let E:PrincipalState C 1 1:=⟨k,N⟩
    have hE:EntryStage E:=⟨hk,hrA,hrB,hBefore,hDataA,hDataB⟩
    rcases actual_principal_census_closed hd ha hb hCut E hOld.1 hOld.2 with hFin|hInf
    · obtain ⟨m,V,hV,hStep,hStop⟩:=hFin
      rcases hStop with hNo|hTrap
      · exact Or.inl ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf,E,hE,hFailure,Or.inl ⟨m,V,hV,hStep,hNo⟩⟩
      · obtain ⟨r,hr,hMin,hOrb,P,hPA,hPB⟩:=hTrap
        let B:MixedState d hd a b:=⟨A.1*r,P.new⟩
        have hNext:MixedNext A B:=⟨r,hr,P.new,rfl,P.nestA,P.nestB,C,Or.inr ⟨E,hE,m,V,hV,hStep,hMin,hOrb,P,rfl⟩⟩
        have hPrim:MarkedPhysicalPrimitiveStep A B:=⟨r,hr,C,P,rfl,hFailure⟩
        obtain ⟨X,hX,hSub,hResidue⟩:=actual_shared_primitive_residue_physical_cut hd ha hb hCut (V m) (by omega:0<r) hMin hOrb
        have hEvent:=phase_subset_dividing_of_portrait C hSub
        exact Or.inr ⟨B,⟨⟨hNext,Or.inl hPrim⟩,r,hr,rfl,A.1*((V m).1+1),A.1*C.q,
          Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩,hPA,hPB⟩
    · exact Or.inl ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf,E,hE,hFailure,Or.inr hInf⟩

theorem actual_identity_normalized_endpoint_global_census {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      (∀i:ℕ,EndpointPair (V i))∧
      ((∃m:ℕ,(∀i < m,DividingMixedNext (V i) (V (i+1)))∧IdentityNormalizedMarkedMixedStop (V m))∨
        ((∀i:ℕ,DividingMixedNext (V i) (V (i+1)))∧∀i:ℕ,2^i≤(V i).1)):=by
  classical
  obtain ⟨S0,hA,hB⟩:=actual_global_strong_initial hd ha hb
  let A0:MixedState d hd a b:=⟨1,S0⟩
  let State:= {A:MixedState d hd a b // EndpointPair A}
  let A0':State:=⟨A0,⟨hA.symm ▸ actual_global_periodic_landing_closed hd ha.1,
    hB.symm ▸ actual_global_periodic_landing_closed hd hb.1⟩⟩
  let next(A:State):State:=
    if h:IdentityNormalizedMarkedMixedStop A.1 then A else
      let B:=Classical.choose ((actual_identity_normalized_endpoint_mixed_dividing_stop_or_next hd ha hb hCut A.1 A.2).resolve_left h)
      ⟨B,(Classical.choose_spec ((actual_identity_normalized_endpoint_mixed_dividing_stop_or_next hd ha hb hCut A.1 A.2).resolve_left h)).2⟩
  let W:ℕ→State:=fun i=>next^[i] A0'
  let V:ℕ→MixedState d hd a b:=fun i=>(W i).1
  have hV0:V 0=A0:=rfl
  have hStep(i:ℕ)(h:¬IdentityNormalizedMarkedMixedStop (V i)):DividingMixedNext (V i) (V (i+1)):=by
    have he:W (i+1)=next (W i):=by simp only [W,iterate_succ_apply']
    change DividingMixedNext (W i).1 (W (i+1)).1
    rw [he]
    change ¬IdentityNormalizedMarkedMixedStop (W i).1 at h
    simpa only [next,dite_eq_right h] using
      (Classical.choose_spec ((actual_identity_normalized_endpoint_mixed_dividing_stop_or_next hd ha hb hCut (W i).1 (W i).2).resolve_left h)).1
  refine ⟨V,by rw [hV0],hA,hB,fun i=>(W i).2,?_⟩
  by_cases h:∃i:ℕ,IdentityNormalizedMarkedMixedStop (V i)
  · let m:=Nat.find h
    exact Or.inl ⟨m,fun i hi=>hStep i (fun he=>(not_le_of_gt hi) (Nat.find_min' h he)),Nat.find_spec h⟩
  · have hN(i:ℕ):DividingMixedNext (V i) (V (i+1)):=hStep i (fun e=>h ⟨i,e⟩)
    refine Or.inr ⟨hN,?_⟩
    intro i
    induction i with
    | zero=>simp [hV0,A0]
    | succ i ih=>
      have he:2*(V i).1≤(V (i+1)).1:=(actual_mixed_step_period_and_nest (hN i).1.1).1
      rw [pow_succ,Nat.mul_comm]
      exact (Nat.mul_le_mul_left 2 ih).trans he

end GeneralMultibrot.ActualAKLSIdentityDividingEndpointCensus
