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
namespace GeneralMultibrot.ActualAKLSIdentityDividingCensus
set_option maxHeartbeats 2800000

/-- Literal original models at the genuine global period-one start. -/
def MainIdentity {d:ℕ}{hd:2≤d}{a b:ℂ}(A:MixedState d hd a b)(C:SharedRelativeCharts A.2):Prop:=
  A.1=1→littleFill A.2.base.left.L=filledJuliaSet d a→littleFill A.2.base.right.L=filledJuliaSet d b→
    C.Ca.a=a∧C.Cb.a=b∧C.Ca.J=id∧C.Cb.J=id

theorem actual_normalized_charts_main_identity {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:MixedState d hd a b):
    ∃C:SharedRelativeCharts A.2,MainIdentity A C∧
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
      NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
      α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 α)∧
      Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 β):=by
  rcases A with ⟨p,S⟩
  by_cases h:p=1∧littleFill S.base.left.L=filledJuliaSet d a∧littleFill S.base.right.L=filledJuliaSet d b
  · obtain ⟨hp,hA,hB⟩:=h
    subst p
    obtain ⟨C,hCa,hCb,hJA,hJB,bA,bB,hAQ,hBQ,hAi,hBi⟩:=actual_period_one_identity_shared_charts hd ha hb hCut S hA hB
    exact ⟨C,fun _ _ _=>⟨hCa,hCb,hJA,hJB⟩,bA,bB,1,1,hAQ,hBQ,one_ne_zero,one_ne_zero,hAi,hBi⟩
  · obtain ⟨C,bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi⟩:=actual_shared_global_normalized_charts_exists hd ha hb hCut S
    exact ⟨C,fun hp hA hB=>False.elim (h ⟨hp,hA,hB⟩),bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi⟩

def IdentityNormalizedMarkedMixedStop {d:ℕ}{hd:2≤d}{a b:ℂ}(A:MixedState d hd a b):Prop:=
  ∃C:SharedRelativeCharts A.2,MainIdentity A C∧
    ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
    NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
    α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 α)∧
    Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 β)∧∃T:PrincipalState C 1 1,
    EntryStage T∧Nonempty (ModelSatelliteTestFailure C)∧
    ((∃m:ℕ,∃V:ℕ→PrincipalState C 1 1,V 0=T∧(∀i < m,PrincipalNext (V i) (V (i+1)))∧NoReturnAt (V m))∨
      (∃V:ℕ→PrincipalState C 1 1,V 0=T∧(∀i:ℕ,PrincipalNext (V i) (V (i+1)))∧∀i:ℕ,T.1+2*i≤(V i).1))

theorem actual_identity_normalized_marked_mixed_dividing_stop_or_next {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:MixedState d hd a b):
    IdentityNormalizedMarkedMixedStop A∨∃B:MixedState d hd a b,DividingMixedNext A B:=by
  obtain ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf⟩:=actual_normalized_charts_main_identity hd ha hb hCut A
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
      · exact Or.inl ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf,E,hE,hFailure,Or.inl ⟨m,V,hV,hStep,hNo⟩⟩
      · obtain ⟨r,hr,hMin,hOrb,⟨P⟩⟩:=hTrap
        let B:MixedState d hd a b:=⟨A.1*r,P.new⟩
        have hNext:MixedNext A B:=⟨r,hr,P.new,rfl,P.nestA,P.nestB,C,Or.inr ⟨E,hE,m,V,hV,hStep,hMin,hOrb,P,rfl⟩⟩
        have hPrim:MarkedPhysicalPrimitiveStep A B:=⟨r,hr,C,P,rfl,hFailure⟩
        obtain ⟨X,hX,hSub,hResidue⟩:=actual_shared_primitive_residue_physical_cut hd ha hb hCut (V m) (by omega:0<r) hMin hOrb
        have hEvent:=phase_subset_dividing_of_portrait C hSub
        exact Or.inr ⟨B,⟨hNext,Or.inl hPrim⟩,r,hr,rfl,A.1*((V m).1+1),A.1*C.q,
          Nat.mul_pos A.2.base.hn (by have:=C.hq;omega),X,hEvent,hResidue⟩
    · exact Or.inl ⟨C,hMain,bA,bB,α,β,hAQC,hBQC,hα,hβ,hαInf,hβInf,E,hE,hFailure,Or.inr hInf⟩

/-- Iterate the actual strengthened generator, retaining the true
selected witnesses at every successful finite depth. -/
theorem actual_identity_normalized_marked_dividing_global_mixed_finite_or_infinite {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      ((∃m:ℕ,(∀i < m,DividingMixedNext (V i) (V (i+1)))∧IdentityNormalizedMarkedMixedStop (V m))∨
        ((∀i:ℕ,DividingMixedNext (V i) (V (i+1)))∧∀i:ℕ,2^i≤(V i).1)):=by
  classical
  obtain ⟨S0,hA,hB⟩:=actual_global_strong_initial hd ha hb
  let A0:MixedState d hd a b:=⟨1,S0⟩
  let next(A:MixedState d hd a b):MixedState d hd a b:=
    if h:IdentityNormalizedMarkedMixedStop A then A else Classical.choose ((actual_identity_normalized_marked_mixed_dividing_stop_or_next hd ha hb hCut A).resolve_left h)
  let V:ℕ→MixedState d hd a b:=fun i=>next^[i] A0
  have hV0:V 0=A0:=rfl
  have hStep(i:ℕ)(h:¬IdentityNormalizedMarkedMixedStop (V i)):DividingMixedNext (V i) (V (i+1)):=by
    have he:V (i+1)=next (V i):=by simp only [V,iterate_succ_apply']
    rw [he]
    simpa only [next,dif_neg h] using Classical.choose_spec ((actual_identity_normalized_marked_mixed_dividing_stop_or_next hd ha hb hCut (V i)).resolve_left h)
  refine ⟨V,by rw [hV0],hA,hB,?_⟩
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

end GeneralMultibrot.ActualAKLSIdentityDividingCensus
