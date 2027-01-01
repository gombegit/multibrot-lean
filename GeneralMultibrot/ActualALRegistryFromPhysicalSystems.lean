/- The AL exact one-step Registry constructed from genuine
complete actual physical coarse/fine annular end systems.
Marked covering isos, same exact old-to-inverse real mark
sets, all finite real marked side intervals and their local
ray-count bounds follow from the already checked geometry.
The actual third-inner-end condition is explicit. -/
module
public import GeneralMultibrot.ActualALInnerSysRestriction
public import GeneralMultibrot.ActualALAllMarkedInnerCovers
public import GeneralMultibrot.ActualALCompletePhysicalMarkList
public import GeneralMultibrot.ActualALGapRegistrySelection

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualALInnerSysRestriction GeneralMultibrot.ActualALAllMarkedInnerCovers
open GeneralMultibrot.ActualALCompletePhysicalMarkList GeneralMultibrot.ActualALGapRegistrySelection
noncomputable section
namespace GeneralMultibrot.ActualALRegistryFromPhysicalSystems
set_option maxHeartbeats 2600000

theorem actual_AL_registry_from_complete_physical_systems {d m p:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    (hm:3≤m)(hp:3≤p){U V:Set ℂ}{A:Fin m→Set ℂ}{B:Fin p→Set ℂ}
    (LA:PhysicalHoles U A)(LB:PhysicalHoles V B)
    (hAF:∀i,A i⊆filledJuliaSet d c)(hBF:∀i,B i⊆filledJuliaSet d c)
    {φ θ:Fin m→ℂ→ℂ}{ψ ξ:Fin p→ℂ→ℂ}
    (E:∀i,ExteriorPair (A i) (φ i) (θ i))(E':∀j,ExteriorPair (B j) (ψ j) (ξ j))
    {P:Option (Fin m)→ℂ→ℂ}{h:Option (Fin m)→ℝ}{Q:Option (Fin p)→ℂ→ℂ}{k:Option (Fin p)→ℝ}
    (HS:Sys (physicalDomain U A) (physicalF U A) P h)
    (HT:Sys (physicalDomain V B) (physicalF V B) Q k)
    (FA:∀i,UniversalEnd (physicalDomain U A) (𝓝ˢ (A i)) (θ i) (P (some i)) (h (some i)))
    (FB:∀j,UniversalEnd (physicalDomain V B) (𝓝ˢ (B j)) (ξ j) (Q (some j)) (k (some j)))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P (some i)) (h (some i)))
    (R':∀j,ReflectedOrdinaryEnd (ξ j) (Q (some j)) (k (some j)))
    (σ:Fin m→Fin p)(hF:∀i,MapsTo (criticalIter d c) (A i) (B (σ i)))
    (FM:MapsTo (criticalIter d c) (physicalDomain U A) (physicalDomain V B))
    (FC:IsCoveringMap FM.restrict)(FReg:∀z∈physicalDomain U A,deriv (criticalIter d c) z≠0)
    (M':Fin p→Set ℂ)(hM':∀j,M' j⊆B j)
    (M:Fin m→Set ℂ)(hM:∀i,M i=A i∩(criticalIter d c)⁻¹'M' (σ i))
    (hRay:∀i,(actualRayLandingPairs hd c (M i)).Finite)(hRayN:∀i,(actualRayLandingPairs hd c (M i)).Nonempty)
    (hRay':∀j,(actualRayLandingPairs hd c (M' j)).Finite)(hRayN':∀j,(actualRayLandingPairs hd c (M' j)).Nonempty)
    {bs bt:ℕ}(hSBound:∀i,(actualRayLandingPairs hd c (M i)).ncard≤bs)
    (hTBound:∀j,(actualRayLandingPairs hd c (M' j)).ncard≤bt):
    ∃G:Registry hd c (Y:=physicalDomain U A) (Y':=physicalDomain V B) (K:=A) (M:=M) (K':=B) (M':=M')
      (fun i=>P (some i)) (fun j=>Q (some j)) (fun i=>h (some i)) (fun j=>k (some j)) R R' (criticalIter d c),
      (∀i,0<G.num i)∧(∀i,G.num i≤bs)∧(∀j,0<G.targetNum j)∧(∀j,G.targetNum j≤bt)∧G.phaseMap=σ:=by
  have hF':∀i,MapsTo ((criticalIter d c)^[1]) (A i) (B (σ i)):=by simpa only[iterate_one] using hF
  have FM':MapsTo ((criticalIter d c)^[1]) (physicalDomain U A) (physicalDomain V B):=by simpa only[iterate_one] using FM
  have FC':IsCoveringMap FM'.restrict:=by
    convert FC using 1
    funext z
    apply Subtype.ext
    change ((criticalIter d c)^[1]) z=criticalIter d c z
    simp
  have FReg':∀z∈physicalDomain U A,deriv ((criticalIter d c)^[1]) z≠0:=by simpa only[iterate_one] using FReg
  obtain ⟨Cover,hCover⟩:=actual_all_physical_inner_marked_covers (n:=1) hd hc LA LB hAF hBF E E' FA FB R R' σ hF' FM' FC' FReg' M' hM'
  let hCo(i:Fin m):MarkedCoverIso (P (some i)) (Q (some (σ i))) (criticalIter d c) (h (some i)) (k (some (σ i))):=
    let D:=Cover i
    ⟨D.T,D.R,D.e,D.ep,D.Td,D.Rd,D.Tm,D.Rm,D.RT,D.TR,
      (by simpa only[iterate_one] using D.phys),D.per,D.low,D.rlow,D.b,D.a,D.bm,D.am,D.ab,D.ba,D.blo,D.alo,D.rup⟩
  have hMark:∀i x,x∈actualRealRayMarks hd c (M i) (R i)↔(hCo i).b x∈actualRealRayMarks hd c (M' (σ i)) (R' (σ i)):=by
    intro i x
    rw[hM]
    simpa only[iterate_one,hCo] using hCover i x
  have hMK:∀i,M i⊆A i:=fun i=>by rw[hM];exact inter_subset_left
  obtain ⟨num,r,hNum,hB,hLt,hPer,hMarks,hSide⟩:=actual_AL_complete_ordinary_mark_lists hd hc E R LA.compact hAF hMK hRay hRayN hSBound
  obtain ⟨num',r',hNum',hB',hLt',hPer',hMarks',hSide'⟩:=actual_AL_complete_ordinary_mark_lists hd hc E' R' LB.compact hBF hM' hRay' hRayN' hTBound
  refine ⟨{
    HS:=actual_inner_Sys hm HS
    HT:=actual_inner_Sys hp HT
    compact:=LA.compact
    targetCompact:=LB.compact
    targetDisjoint:=LB.disj
    phaseMap:=σ
    phaseMaps:=hF
    cover:=hCo
    marks:=hMark
    num:=num
    r:=r
    targetNum:=num'
    targetR:=r'
    lt:=hLt
    per:=hPer
    targetLt:=hLt'
    targetPer:=hPer'
    allMarks:=hMarks
    allTargetMarks:=hMarks'},hNum,hB,hNum',hB',rfl⟩

end GeneralMultibrot.ActualALRegistryFromPhysicalSystems
