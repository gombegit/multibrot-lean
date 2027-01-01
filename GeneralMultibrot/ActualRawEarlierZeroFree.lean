/-
Private general-degree Multibrot.
Actual earlier zero-free property of every narrow raw intermediate
source follows from the already proved enlarged characteristic
component chain and the true phase contact in its closure. It is
not assumed merely from a fiber count.
-/
module
public import GeneralMultibrot.ActualRawReturnGeometry
public import GeneralMultibrot.ActualRawChildStrip
public import GeneralMultibrot.ActualBackwardSectorChain

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRawReturnGeometry GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualRawChildStrip
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualLittlePhaseHomeomorph
noncomputable section
namespace GeneralMultibrot.ActualRawEarlierZeroFree
set_option maxHeartbeats 1800000

/-- The narrow actual raw component at residue i sits in the enlarged
marked backward component, even though its own boundary point is
outside the OPEN narrow target. Earlier c-free enlarged components
therefore rule out every earlier zero in the narrow source. -/
theorem actual_raw_earlier_zero_free {d n i:ℕ} (hd:2≤d) (hi:i<n)
    {c q a:ℂ} {A B H:ℝ} {V:Set ℂ}
    (hVo:IsOpen V) (hVb:Bornology.IsBounded V)
    (hqV:q∈V) (hFix:(criticalIter d c)^[n] q=q)
    (hR:sectorBelow hd c A B H q⊆V)
    (hLater:∀j,0<j→j<n→c∉backwardSource d c n j V q)
    (hqCl:(criticalIter d c)^[i] q∈closure
      (connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' (sectorBelow hd c A B H q)) a)) :
    ∀ z∈connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' (sectorBelow hd c A B H q)) a,
      ∀ k<n-i-1,(criticalIter d c)^[k] z≠0 := by
  let f:=criticalIter d c
  let W:=connectedComponentIn (f^[n-i]⁻¹' sectorBelow hd c A B H q) a
  let b:=f^[i] q
  have hbF:f^[n-i] b=q:=by
    dsimp [b];rw [←iterate_add_apply,Nat.sub_add_cancel hi.le];exact hFix
  have hWsub:W⊆f^[n-i]⁻¹' V:=by
    intro z hz
    exact hR (show z∈(f^[n-i]⁻¹' sectorBelow hd c A B H q) from connectedComponentIn_subset _ _ hz)
  have hIns:insert b W⊆f^[n-i]⁻¹' V:=by
    intro z hz
    rcases mem_insert_iff.1 hz with rfl|hz
    · change f^[n-i] b∈V;rw [hbF];exact hqV
    · exact hWsub hz
  have hPre:IsPreconnected (insert b W):=isPreconnected_connectedComponentIn.subset_closure (subset_insert b W)
    (by
      intro z hz;rcases mem_insert_iff.1 hz with rfl|hz
      · exact hqCl
      · exact subset_closure hz)
  have hWide:W⊆backwardSource d c n i V q:=
    (subset_insert b W).trans (hPre.subset_connectedComponentIn (mem_insert b W) hIns)
  intro z hz k hk he
  change f^[k] z=0 at he
  have hMap:=backwardSource_image (k:=i) hd c q hVo hVb hFix hqV (k+1) (by omega:i+(k+1)≤n)
  have hzImg:f^[k+1] z∈f^[k+1] '' backwardSource d c n i V q:=mem_image_of_mem _ (hWide hz)
  rw [hMap,iterate_succ_apply',he] at hzImg
  change criticalIter d c 0∈backwardSource d c n (i+(k+1)) V q at hzImg
  rw [criticalIter_zero (by omega:d>0) c] at hzImg
  exact hLater (i+(k+1)) (by omega) (by omega) hzImg

/-- The entire true actual satellite child phase meets the enlarged
marked-component chain through its genuine divider, proving the
earlier zero-free premise from the characteristic portrait and
actual little return. No degree count or intermediate survivor
identity is used for this preliminary capture. -/
theorem actual_child_raw_no_earlier_zero {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c q a:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L)
    (hNC:IsPreconnected ((criticalIter d c '' littleFill L)\{q}))
    {A B H:ℝ} (hAB:A<B) (hB1:B<A+1) (hH:0<H)
    (hA:A∈landingAngles d hd c q) (hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hAM:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix:orbitPoint d c q n=q) (hRep:1<‖cycleMultiplier d c q n‖)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c q j),α∉Ioo A B)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c q j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c q j))
        (connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (hReg:q∉criticalValueSet d c (n-i))
    (hcV:c∈sectorBelow hd c A B H q)
    (haC:a∈((criticalIter d c)^[i+1] '' littleFill L))
    (ha:(criticalIter d c)^[n-i] a∈sectorBelow hd c A B H q) :
    ∀ z∈connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' (sectorBelow hd c A B H q)) a,
      ∀ k<n-i-1,(criticalIter d c)^[k] z≠0 := by
  let f:=criticalIter d c
  let K:=littleFill L
  let K1:=f '' K
  let C:=f^[i+1] '' K
  let V:=sectorBelow hd c A B H q
  let F:=f^[n-i]
  let W:=connectedComponentIn (F⁻¹' V) a
  have hA':Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hB':Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hKglob:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hGlobal:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    have e:z∈f⁻¹' filledJuliaSet d c:=by change z∈criticalIter d c⁻¹' filledJuliaSet d c;rw [preimage_filledJuliaSet hd];exact hz
    exact e
  have hcK1:c∈K1:=⟨0,h0,criticalIter_zero (by omega:d>0) c⟩
  have hK1:=actual_little_phase_truncated_incidence hd hc hAB hB1 hH hA' hB' hcK1
    (image_subset_iff.mpr (hGlobal.comp hKglob)) hNC hcV
  have hCcon:IsPreconnected C:=(actual_littleFill_connected hd hn L hU hVb hVf hSkip h0).isPreconnected.image _
    (return_continuous d c (i+1)).continuousOn
  have hFimg:F '' C=K1:=by
    change f^[n-i] '' (f^[i+1] '' K)=f '' K
    have hImgComp(g h:ℂ→ℂ)(S:Set ℂ):g '' (h '' S)=(g∘h) '' S:=by
      ext z;constructor
      · rintro ⟨u,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
      · rintro ⟨w,hw,rfl⟩;exact ⟨h w,⟨w,hw,rfl⟩,rfl⟩
    have e:(f^[n-i])∘(f^[i+1])=f∘(f^[n]):=by
      funext z
      change f^[n-i] (f^[i+1] z)=f (f^[n] z)
      rw [←iterate_add_apply,show n-i+(i+1)=n+1 by omega,iterate_succ_apply']
    rw [hImgComp (f^[n-i]) (f^[i+1]) K,e,←hImgComp f (f^[n]) K]
    change f '' ((criticalIter d c)^[n] '' littleFill L)=f '' K
    rw [actual_return_image_little_fill hd L hU hVc hVb h0]
  have hCapture:C⊆closure W:=actual_phase_captured_in_raw_strip hd hc hAB hB1 hH hA' hB' hReg hCcon haC
    (fun z hz=>by rw [←hFimg];exact mem_image_of_mem F hz) hK1.2 ha
  have hqC:f^[i] q∈C:=by
    obtain ⟨w,hw,he⟩:=hq
    change f w=q at he
    exact ⟨w,hw,by rw [iterate_succ_apply,he]⟩
  obtain ⟨V',hV'o,hV'c,hV'b,hV'f,hqV,hcV',hSub,hCap,hLater,hNest,hTail⟩:=
    actual_characteristic_raw_return hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcV.1 hEx hAvoid
  exact actual_raw_earlier_zero_free hd hi hV'o hV'b hqV hFix hSub hLater (hCapture hqC)

end GeneralMultibrot.ActualRawEarlierZeroFree
