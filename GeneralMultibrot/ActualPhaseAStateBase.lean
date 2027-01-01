/-
Private general-degree Multibrot. Initialization of the genuine marked
Phase A finite-cell system from the first actual satellite return,
including true raw strips, complete gap labels and one marked contact.
-/
module
public import GeneralMultibrot.ActualPhaseAStateStep
public import GeneralMultibrot.ActualPhaseABase
public import GeneralMultibrot.ActualSatelliteChildGapAssignment

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks GeneralMultibrot.ActualPhaseABase
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualSatelliteChildGapAssignment
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStateBase
set_option maxHeartbeats 3000000

/-- All initial cells from the first genuine satellite divisor of the
actual polynomial. The display uses period 1*q so that the same
genuine nested-return constructor applies literally. -/
theorem actual_phaseA_state_base_aux {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c b 1)
    {H:ℝ} (hH:0<H)
    (L0:LittleReturn d c (1*q)) (N:ReturnGeom L0) (hb:b∈littleFill L0)
    {θ θ':ℝ} (hθ:θ∈landingAngles d hd c b) (hθ':θ'∈landingAngles d hd c b)
    (hNe:phaseAngle θ≠phaseAngle θ')
    (hθP:(phaseAngle θ)^(d^(1*q))=phaseAngle θ)
    (hθM:∀k:ℕ,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→1*q≤k) :
    ∃ y:ℂ,ExactPeriodicPoint d c y 1∧Nonempty (CellSystem hd c H L0 {y}) := by
  classical
  let f:=criticalIter d c
  let n:=1*q
  have hn:2≤n:=by simpa only [n,one_mul] using hq
  have hRep:=hc.2.1 _ _ hPer.periodic
  obtain ⟨k,hk,A,B,hAB,hB1,hA,hB,hAP,hBP,hAM,hy,hcS,hAvoid,hRaw⟩:=
    actual_repelling_infinite_satellite_raw_strips hd hq hc hPer hRep L0
      N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hb hθ hθ' hNe hθP hθM
  let y:=orbitPoint d c b k
  have hyP:ExactPeriodicPoint d c y 1:=exact_periodic_shift hPer k
  have hyRep:=hc.2.1 _ _ hyP.periodic
  have hyFix:f y=y:=hyP.periodic.2
  have hGap:NextGap (landingAngles d hd c y) A B:=⟨hA,hB,hAB,hB1.le,fun s hs=>(hAvoid 0 s hs).1⟩
  let C0:=f^[1] '' littleFill L0
  let C:=fun j:Fin n=>f^[j.val+1] '' littleFill L0
  have hy0:y∈C0:=by simpa only [C0,iterate_one] using hy
  have hGeo:=actual_relative_child_all_phases_noncut (i:=1) hd (by decide:0<1) (by omega:0<q)
    hc.1 hyP.periodic.2 L0 N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hy0 hA hAP
  have hEq(j:Fin n):C j=f^[1*j.val] '' C0:=by
    change f^[j.val+1] '' littleFill L0=f^[1*j.val] '' (f^[1] '' littleFill L0)
    rw [show 1*j.val=j.val from one_mul _,image_image,show f^[j.val+1]=f^[j.val]∘f^[1] by rw [←iterate_add]]
    rfl
  have hK:littleFill L0⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled (by omega:0<n) L0 (mem_littleCycle.2 ⟨0,by omega,z,hz,rfl⟩)
  have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
  have hCglob(j:Fin n):C j⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hInv.iterate _) (hK hw)
  have hC0K:C0⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hInv.iterate _) (hK hw)
  have hC0:IsPreconnected C0:=by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.1
  have hC0ne:(C0\{y}).Nonempty:=by simpa only [Nat.mul_zero,iterate_zero,image_id] using (hGeo 0).2.2.2.1
  have hNC:∀j<n,IsPreconnected ((f^[1*j] '' C0)\{y}):=fun j _=>(hGeo j).2.2.2.2
  obtain ⟨L,R,hGR,hInj,hMat,hCov⟩:=actual_assign_satellite_children_to_distinct_gaps (q:=n) hd hn hc.1 hyP hyRep hA
    (by rw [one_mul];exact hAP) (by simp only [one_mul];exact hAM)
    subset_rfl (by simpa only [iterate_one] using hInv) hC0 hy0 hC0ne hC0K hNC
  have hCgeo(j:Fin n):y∈C j∧IsCompact (C j)∧IsPreconnected (C j)∧(C j\{y}).Nonempty:=by
    rw [hEq];exact ⟨(hGeo j.val).1,(hGeo j.val).2.1,(hGeo j.val).2.2.1,(hGeo j.val).2.2.2.1⟩
  have hCside(j:Fin n):C j\{y}⊆inside hd c y (L j) (R j):=by rw [hEq];exact (hMat j).2
  have hPR:(phaseAngle (L ⟨0,by omega⟩))^(d^n)=phaseAngle (L ⟨0,by omega⟩):=
    (actual_orbit_angle_exact_period hd hc.1 hyP (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne'))
      (by omega:0<n) hA hAP hAM 0 (hGR ⟨0,by omega⟩).1.1).1
  have hF:∀j:Fin n,∃ M:MarkedStrip hd c (n-j.val) y A B H (C j) (rawSource hd c y A B H n j.val),
      ∃ r:Fin d,M.x r=f^[j.val] y:=fun j=>hRaw H hH j.val j.isLt
  choose M r hR using hF
  have hyAll(j:ℕ):f^[j] y=y:=Function.iterate_fixed hyFix _
  obtain ⟨z,hRef,hDis,hCover,hAll⟩:=actual_first_star_cell_system hd hn hc.1 hyP hyRep hH hGR hInj hCov hPR M hCglob
    (fun j=>(hCgeo j).1) (fun j=>(hCgeo j).2.2.1) (fun j=>(hCgeo j).2.2.2) hCside r (fun j=>(hR j).trans (hyAll _))
  have hExclude:Disjoint (oldCuts d hd c {y}) (inside hd c y A B):=by
    refine disjoint_left.2 ?_
    intro w hw hws
    obtain ⟨x,hx,hxS⟩:=mem_iUnion₂.1 hw
    have e:x=y:=hx
    subst x
    obtain ⟨u,hu,hwu⟩:=mem_iUnion₂.1 hxS
    obtain ⟨s,hs⟩:=exists_real_angle hu.1
    have hS:s∈landingAngles d hd c y:=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle s)) _ _
      rw [hs];exact hu.2
    have hZ:w∈actualClosedRay hd c s y:=by rw [closedRay_phase_eq,hs];exact hwu
    exact disjoint_left.1 (hAvoid 0 s hS).2 hZ hws
  refine ⟨y,hyP,⟨{
    y:=y,A:=A,B:=B,oldPeriod:=1,per:=hyP,smaller:=by omega,returnFix:=hyAll n,gap:=hGap,gapWidth:=hB1,phaseFixed:=hAP,phaseMinimal:=hAM,valueIn:=hcS
    oldFinite:=finite_singleton y,oldPeriods:=?_,oldMap:=?_,oldDividing:=?_,oldFullReturn:=?_,exclude:=hExclude,
    W:=fun j=>rawSource hd c y A B H n j.val,m:=fun j=>n-j.val,mExact:=fun _=>rfl,WExact:=fun _=>rfl,marks:=M,reserved:=r,reserve:=hR,
    fullFiber:=?_,sample:=z,sampleFree:=?_,outerFullReturn:=?_,cellMark:=fun j=>Classical.choice (hAll j).2.2.2.2.1,
    capture:=fun j=>(hAll j).2.1,contact:=?_,disjoint:=hDis,cover:=hCover,jordan:=fun j=>(hAll j).1 }⟩⟩
  · intro x hx
    have he:x=y:=hx
    exact ⟨1,by omega,he.symm ▸ hyP⟩
  · intro x hx
    have he:x=y:=hx
    change f x=y
    rw [he,hyFix]
  · intro x hx
    have he:x=y:=hx
    subst x
    exact ⟨A,B,hA,hB,phaseAngle_ne_of_strict_turn hAB hB1⟩
  · intro x hx
    have he:x=y:=hx
    subst x
    refine ⟨hyAll n,fun α hα=>?_⟩
    exact (actual_orbit_angle_exact_period hd hc.1 hyP (norm_ne_zero_iff.1 ((zero_lt_one.trans hyRep).ne'))
      (by omega:0<n) hA hAP hAM 0 (show α∈landingAngles d hd c (orbitPoint d c y 0) from hα)).1
  · intro j
    exact marked_strip_full_relative_fiber hd (by omega:0<n) j.isLt L0 N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hy (M j)
  · intro j
    exact connectedComponentIn_nonempty_iff.1 (hAll j).1.nonempty
  · intro j x hx hNe
    have he:x=y:=hx.1
    exact (hNe (he.trans (hyAll _).symm)).elim
  · intro j
    rw [hyAll]
    exact (hAll j).2.2.1

/-- Base stated with the ordinary natural period q. -/
theorem actual_phaseA_state_base {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c b 1)
    {H:ℝ} (hH:0<H) :
    ∀(L0:LittleReturn d c q) (N:ReturnGeom L0) (hb:b∈littleFill L0)
    {θ θ':ℝ}, θ∈landingAngles d hd c b→θ'∈landingAngles d hd c b→
    phaseAngle θ≠phaseAngle θ'→(phaseAngle θ)^(d^q)=phaseAngle θ→
    (∀k:ℕ,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→q≤k)→
    ∃ y:ℂ,ExactPeriodicPoint d c y 1∧Nonempty (CellSystem hd c H L0 {y}) := by
  rw [←one_mul q]
  exact actual_phaseA_state_base_aux hd hq hc hPer hH

end GeneralMultibrot.ActualPhaseAStateBase
