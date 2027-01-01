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
public import GeneralMultibrot.ActualDividingPeriodicPhases
public import GeneralMultibrot.ActualMarkedMixedPhysicalTower
public import GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
public import GeneralMultibrot.ActualPrimitivePrefixResidue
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
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSharedRelativeMixedEntryResidues
open GeneralMultibrot.ActualPrimitivePrefixResidue GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualDividingPeriodicPhases
namespace GeneralMultibrot.ActualMarkedMixedDividingCensus
set_option maxHeartbeats 2800000

/-- A literal finite phase cut excludes all old-return times not
divisible by the actual new relative return period. -/
def PrefixDividingCut {d:ℕ}{hd:2≤d}{a b:ℂ}(A B:MixedState d hd a b):Prop:=
  ∃r:ℕ,2≤r∧B.1=A.1*r∧∃D Q:ℕ,0<Q∧∃X:Set ℂ,X⊆pulledPhases d D (dividingPhases d hd a Q)∧
    ∀j:ℕ,¬r∣j → criticalOrbit d a (A.1*j)∉connectedComponentIn (puzzleRegion hd a X 1) 0

def DividingMixedNext {d:ℕ}{hd:2≤d}{a b:ℂ}(A B:MixedState d hd a b):Prop:=
  MarkedMixedNext A B∧PrefixDividingCut A B

theorem phase_subset_dividing_of_portrait {d n D:ℕ}{hd:2≤d}{a b:ℂ}
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S){X:Set ℂ}
    (h:X⊆pulledPhases d D (actualLandedPhases d hd a C.x)):
    X⊆pulledPhases d D (dividingPhases d hd a (n*C.q)):=by
  intro z hz
  exact ⟨(h hz).1,full_dividing_subset hd C.hPer C.hTwo (h hz).2⟩

theorem actual_marked_mixed_dividing_stop_or_next {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:MixedState d hd a b):
    MarkedMixedStop A∨∃B:MixedState d hd a b,DividingMixedNext A B:=by
  obtain ⟨C⟩:=actual_shared_relative_charts_exists hd ha hb hCut A.2
  rcases actual_shared_relative_satellite_or_primitive_entry_residues hd ha hb hCut C one_pos one_pos with hSat|hPrim
  · obtain ⟨r,hr,T,hA,hB,hx,hy,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB,X,hX,hSub,hResidue⟩:=hSat
    let B:MixedState d hd a b:=⟨A.1*r,T⟩
    have hNext:MixedNext A B:=⟨r,hr,T,rfl,hA,hB,C,Or.inl ⟨hx,hy⟩⟩
    have hRaw:ActualSatelliteStep hd A B:=
      ⟨r,hr,rfl,hA,hB,C.x,hx,C.y,hy,C.hxP,C.hyP,θ,φ,hG,hG',hB1,hAP,hAM,hCritA,hCritB,hOppA,hOppB⟩
    have hEvent:X⊆pulledPhases d 0 (dividingPhases d hd a (A.1*C.q)):=phase_subset_dividing_of_portrait C hSub
    exact Or.inr ⟨B,⟨hNext,Or.inr hRaw⟩,r,hr,rfl,0,A.1*C.q,
      Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩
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
        obtain ⟨X,hX,hSub,hResidue⟩:=actual_shared_primitive_residue_physical_cut hd ha hb hCut (V m) (by omega:0<r) hMin hOrb
        have hEvent:=phase_subset_dividing_of_portrait C hSub
        exact Or.inr ⟨B,⟨hNext,Or.inl hPrim⟩,r,hr,rfl,A.1*((V m).1+1),A.1*C.q,
          Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩
    · exact Or.inl ⟨C,E,hE,hFailure,Or.inr hInf⟩

/-- Iterate the actual strengthened generator, retaining the true
selected witnesses at every successful finite depth. -/
theorem actual_marked_dividing_global_mixed_finite_or_infinite {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      ((∃m:ℕ,(∀i < m,DividingMixedNext (V i) (V (i+1)))∧MarkedMixedStop (V m))∨
        ((∀i:ℕ,DividingMixedNext (V i) (V (i+1)))∧∀i:ℕ,2^i≤(V i).1)):=by
  classical
  obtain ⟨S0,hA,hB⟩:=actual_global_strong_initial hd ha hb
  let A0:MixedState d hd a b:=⟨1,S0⟩
  let next(A:MixedState d hd a b):MixedState d hd a b:=
    if h:MarkedMixedStop A then A else Classical.choose ((actual_marked_mixed_dividing_stop_or_next hd ha hb hCut A).resolve_left h)
  let V:ℕ→MixedState d hd a b:=fun i=>next^[i] A0
  have hV0:V 0=A0:=rfl
  have hStep(i:ℕ)(h:¬MarkedMixedStop (V i)):DividingMixedNext (V i) (V (i+1)):=by
    have he:V (i+1)=next (V i):=by simp only [V,iterate_succ_apply']
    rw [he]
    simpa only [next,dif_neg h] using Classical.choose_spec ((actual_marked_mixed_dividing_stop_or_next hd ha hb hCut (V i)).resolve_left h)
  refine ⟨V,by rw [hV0],hA,hB,?_⟩
  by_cases h:∃i:ℕ,MarkedMixedStop (V i)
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

end GeneralMultibrot.ActualMarkedMixedDividingCensus
