/- The literal raw DH attached component has degree d, not the degree
of the whole p-fold polynomial. This follows by restricting the
already verified enlarged noncritical tail and using the true
connected one-step critical preimage of the actual sector. -/
module
public import GeneralMultibrot.ActualPrimitiveDHAttachedLocus
public import GeneralMultibrot.ActualRawReturnGeometry
public import GeneralMultibrot.ActualReturnDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRawReturnGeometry GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualPrimitiveDHAttachedDegree
set_option maxHeartbeats 3000000

theorem actual_attached_DH_tail_bijective {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y:ℂ}(hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k)
    (hFix:(criticalIter d c)^[p] y=y)(hRep:1<‖cycleMultiplier d c y p‖)
    (hcU:c∈gapSector hd c y A B)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B))
    {z:ℂ}
    (hz:(criticalIter d c)^[p] z∈sectorBelow hd c A B 1 y)
    (hContact:y∈closure (connectedComponentIn (((criticalIter d c)^[p])⁻¹'
      sectorBelow hd c A B 1 y) z)):
    let S:=sectorBelow hd c A B 1 y
    let W:=connectedComponentIn (((criticalIter d c)^[p])⁻¹' S) z
    BijOn ((criticalIter d c)^[p-1]) W ((criticalIter d c)⁻¹' S):=by
  dsimp only
  let f:=criticalIter d c
  let F:=f^[p]
  let T:=f^[p-1]
  let S:=sectorBelow hd c A B 1 y
  let W:=connectedComponentIn (F⁻¹' S) z
  obtain ⟨V,hVo,hVc,hVb,hVfull,hyV,hcV,hSV,hVcap,hEarlier,hNest,hTail⟩:=
    actual_characteristic_raw_return hd hp hc hAB hB1 one_pos hA hB hAP hAM hFix hRep hcU hEx hAvoid
  have hWsub:W⊆F⁻¹' V:=fun w hw=>hSV (connectedComponentIn_subset (F ⁻¹' S) z hw)
  have hIns:insert y W⊆F⁻¹' V:=by
    intro w hw
    rcases mem_insert_iff.1 hw with rfl|hw
    · change (criticalIter d c)^[p] w ∈ V; rw [hFix];exact hyV
    · exact hWsub hw
  have hPre:IsPreconnected (insert y W):=isPreconnected_connectedComponentIn.subset_closure
    (subset_insert y W) (by
      intro w hw
      rcases mem_insert_iff.1 hw with rfl|hw
      · exact hContact
      · exact subset_closure hw)
  have hWU:W⊆backwardSource d c p 0 V y:=by
    have h:W⊆connectedComponentIn (F⁻¹' V) y:=
      (subset_insert y W).trans (hPre.subset_connectedComponentIn (mem_insert y W) hIns)
    simpa only[backwardSource,Nat.sub_zero,iterate_zero,id_eq,F,f] using h
  have hTi:InjOn T W:=hTail.mono hWU
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,mem_ofPred_eq] using hB
  have hSo:IsOpen S:=(GeneralMultibrot.ActualSectorJordanApproach.actual_truncated_sector_jordan_domain hd hc one_pos hAB hB1 hAL hBL).isOpen
  have hSc:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hAB hB1 one_pos hAL hBL
  have hcS:c∈S:=by
    refine ⟨hcU,?_⟩
    change greenPotential d c c<1
    have h0:=greenPotential_step d hd c 0
    rw[criticalIter_zero (by omega:d>0),greenPotential_zero_of_mem hd hc,mul_zero] at h0
    rw[h0];norm_num
  have hP:=phase_image_component (n:=p) (i:=p-1) hd c (by omega)
    hSo (hVb.subset hSV) hz
  change T '' W=connectedComponentIn (f^[p-(p-1)]⁻¹' S) (T z) at hP
  rw[show p-(p-1)=1 by omega,iterate_one] at hP
  have hCon:IsPreconnected (f⁻¹' S):=critical_preimage_connected hd c hSo hSc hcS
  have hTz:T z∈f⁻¹' S:=by
    change f (f^[p-1] z)∈S
    rw[←iterate_succ_apply' f,show (p-1).succ=p by omega]
    exact hz
  have hEq:connectedComponentIn (f⁻¹' S) (T z)=f⁻¹' S:=
    subset_antisymm (connectedComponentIn_subset _ _) (hCon.subset_connectedComponentIn hTz subset_rfl)
  rw[hEq] at hP
  exact ⟨fun v hv=>hP ▸ mem_image_of_mem T hv,hTi,fun v hv=>hP.symm ▸ hv⟩

/-- Exact d different preimages of every noncritical value in the
literal open DH puzzle, preserving the same source component. -/
theorem actual_DH_degree_from_tail {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}{S W:Set ℂ}
    (hTail:BijOn ((criticalIter d c)^[p-1]) W ((criticalIter d c)⁻¹' S))
    {w:ℂ}(hw:w∈S)(hwc:w≠c):
    Nat.card {z:ℂ//z∈W∧(criticalIter d c)^[p] z=w}=d:=by
  let f:=criticalIter d c
  let T:=f^[p-1]
  have hEq( z:ℂ):f (T z)=f^[p] z:=by
    dsimp[T]
    rw[←iterate_succ_apply' f,show (p-1).succ=p by omega]
  let b:{z:ℂ//z∈W∧f^[p] z=w}→{u:ℂ//f u=w}:=
    fun z=>⟨T z.1,(hEq z.1).trans z.2.2⟩
  have hbi:Injective b:=by
    intro v u he
    exact Subtype.ext (hTail.injOn v.2.1 u.2.1 (congrArg Subtype.val he))
  have hbs:Surjective b:=by
    intro u
    have hu:u.1∈f⁻¹' S:=by change f u.1∈S;rw[u.2];exact hw
    obtain ⟨z,hz,he⟩:=hTail.surjOn hu
    have hz':f^[p] z=w:=(hEq z).symm.trans (by rw[show T z=u.1 from he,u.2])
    exact ⟨⟨z,hz,hz'⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective b ⟨hbi,hbs⟩)).trans (criticalIter_fiber_natCard d (by omega) c w hwc)

/-- The single critical target has precisely one preimage in the
same raw component (and the remaining fibers have d). -/
theorem actual_DH_critical_fiber_unique {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}{S W:Set ℂ}
    (hTail:BijOn ((criticalIter d c)^[p-1]) W ((criticalIter d c)⁻¹' S))
    (hcS:c∈S):
    ∃!z:ℂ,z∈W∧(criticalIter d c)^[p] z=c:=by
  let f:=criticalIter d c
  let T:=f^[p-1]
  have h0:(0:ℂ)∈f⁻¹' S:=by change criticalIter d c 0∈S;rw[criticalIter_zero (by omega:d>0)];exact hcS
  obtain ⟨z,hz,hz0⟩:=hTail.surjOn h0
  have hEq(u:ℂ):f (T u)=f^[p] u:=by
    dsimp[T];rw[←iterate_succ_apply' f,show (p-1).succ=p by omega]
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · rw[←hEq,show T z=0 from hz0]
    change criticalIter d c 0 = c
    rw [criticalIter_zero (by omega : d > 0)]
  · rintro u ⟨hu,huC⟩
    apply hTail.injOn hu hz
    have he:f (T u)=c:=(hEq u).trans huC
    have hpow:(T u)^d=0:=by
      change (T u)^d+c=c at he
      linear_combination he
    have hu0:T u=0:=by
      by_contra h
      exact pow_ne_zero _ h hpow
    exact hu0.trans hz0.symm

end GeneralMultibrot.ActualPrimitiveDHAttachedDegree
