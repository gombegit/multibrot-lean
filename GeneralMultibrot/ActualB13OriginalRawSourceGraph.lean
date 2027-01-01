/- Genuine original raw source components as exact selected
finite pulled-ray graph cells. Hence the actual original ray
motion maps their entire open/closed sets at SAME physical
critical-orbit samples, including every selected boundary ray
rank endpoint. This does not require mapping arbitrary Julia
continua or assuming the raw return has only two sheets. -/
module
public import GeneralMultibrot.ActualB13ExactPullbackComponent
public import GeneralMultibrot.ActualB13SelectedOriginalCoarseGraph
public import GeneralMultibrot.ActualCommonMarkedSectorTransfer
public import GeneralMultibrot.ActualPhaseANestedRefinement
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000

theorem actual_truncated_sector_is_selected_ray_component {d:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈multibrotSet d){A B H:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    {z:ℂ}(hz:z∈sectorBelow hd c A B H y):
    connectedComponentIn (puzzleRegion hd c (range (pairPhases A B)) H) z=sectorBelow hd c A B H y:=by
  let χ := fun p : ℂ × ℂ => globalChi d hd p.1 p.2
  let u:=pairPhases A B
  let G:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let S:=sectorBelow hd c A B H y
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by
    simp only[physicalStrip_eq_angle_ray];exact hB
  have hLand(i:Fin 2):Tendsto (rayPt χ c (u i)) (𝓝[>]0) (𝓝 y):=by
    rcases fin_two_cases i with rfl|rfl
    · have hA' : Tendsto (rayPt χ c (phaseAngle A)) (𝓝[>]0) (𝓝 y) := hA
      simpa[u,pairPhases] using hA'
    · have hB' : Tendsto (rayPt χ c (phaseAngle B)) (𝓝[>]0) (𝓝 y) := hB
      simpa[u,pairPhases] using hB' 
  have hL:∀v∈range u,∃w:ℂ,Tendsto (rayPt χ c v) (𝓝[>]0) (𝓝 w):=by
    rintro v ⟨i,rfl⟩;exact ⟨y,hLand i⟩
  have hCut:completeRaySet hd c (range u)=G:=by
    rw[completeRaySet_eq_biUnion hd hL]
    change (⋃v∈range u,closedRay χ c v (landingPoint χ c v))=actualClosedRay hd c A y∪actualClosedRay hd c B y
    rw[closedRay_phase_eq,closedRay_phase_eq]
    ext w
    constructor
    · intro hw
      obtain ⟨v,⟨i,rfl⟩,hw⟩:=mem_iUnion₂.1 hw
      rw[landingPoint_eq (hLand i)] at hw
      rcases fin_two_cases i with rfl|rfl
      · exact Or.inl (by simpa[u,pairPhases] using hw)
      · exact Or.inr (by simpa[u,pairPhases] using hw)
    · rintro (hw|hw)
      · have h0:u 0=phaseAngle A:=by simp[u,pairPhases]
        refine mem_iUnion₂.2 ⟨u 0,mem_range_self 0,?_⟩
        rwa[landingPoint_eq (hLand 0),h0]
      · have h1:u 1=phaseAngle B:=by simp[u,pairPhases]
        refine mem_iUnion₂.2 ⟨u 1,mem_range_self 1,?_⟩
        rwa[landingPoint_eq (hLand 1),h1]
  have hRegion:puzzleRegion hd c (range u) H={w|greenPotential d c w<H}\G:=by rw[puzzleRegion,hCut]
  have hSConn:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  have hSsub:S⊆puzzleRegion hd c (range u) H:=by
    rw[hRegion]
    exact fun w hw=>⟨hw.2,connectedComponentIn_subset _ _ hw.1⟩
  apply subset_antisymm ?_ (hSConn.subset_connectedComponentIn hz hSsub)
  intro w hw
  have hWsub:connectedComponentIn (puzzleRegion hd c (range u) H) z⊆Gᶜ:=by
    apply (connectedComponentIn_subset _ _).trans
    rw[hRegion];exact fun z hz=>hz.2
  have hWg:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hSsub hz)) hWsub hw
  have he:connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))=connectedComponentIn Gᶜ z:=
    connectedComponentIn_eq hz.1
  refine ⟨he.symm ▸ hWg,?_⟩
  have h:=connectedComponentIn_subset _ _ hw
  rw[hRegion] at h
  exact h.1

theorem actual_original_raw_source_is_graph_cell {d n t:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈multibrotSet d){A B H:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hnon:(rawSource hd c y A B H n t).Nonempty):
    rawSource hd c y A B H n t=
      connectedComponentIn (puzzleRegion hd c (pulledPhases d (n-t) (range (pairPhases A B)))
        (H/(d:ℝ)^(n-t))) ((criticalIter d c)^[t+1] 0):=by
  let f:=criticalIter d c
  let F:=f^[n-t]
  let x:=f^[t+1] 0
  let U:=puzzleRegion hd c (range (pairPhases A B)) H
  have hS:F x∈sectorBelow hd c A B H y:=by
    have hX:x∈F⁻¹' sectorBelow hd c A B H y:=connectedComponentIn_nonempty_iff.1 hnon
    exact hX
  have hComp:=actual_truncated_sector_is_selected_ray_component hd hc hAB hB1 hH hA hB hS
  have hx:F x∈U:=by
    apply connectedComponentIn_nonempty_iff.1
    rw [show connectedComponentIn U (F x)=sectorBelow hd c A B H y from hComp]
    exact ⟨F x,hS⟩
  have hF:Continuous F:=(continuous_id.pow d |>.add continuous_const).iterate _
  have he:=actual_preimage_selected_component_eq hF hx
  rw[hComp] at he
  have hNorm:∀u∈range (pairPhases A B),‖u‖=1:=by
    rintro _ ⟨i,rfl⟩;rcases fin_two_cases i with rfl|rfl <;> simp[pairPhases,norm_phaseAngle]
  rw[actual_puzzle_region_preimage_exact hd hc hNorm H (n-t)] at he
  exact he

theorem actual_original_paired_raw_source_image {d n t:ℕ}(hd:2≤d){a b x y:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d){A B H:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hB':B∈landingAngles d hd b y)
    (hL:(rawSource hd a x A B H n t).Nonempty)
    (hR:(rawSource hd b y A B H n t).Nonempty)
    (F:ℂ≃ₜℂ)
    (hRay:∀u∈pulledPhases d (n-t) (range (pairPhases A B)),∀s:ℝ,0<s→
      F (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=rayPt (fun p=>globalChi d hd p.1 p.2) b u s)
    {R:ℝ}(hRpos:0<R)(hRH:R≤H/(d:ℝ)^(n-t))
    (hHigh:∀u:ℂ,‖u‖=1→∀s≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
       rayPt (fun p=>globalChi d hd p.1 p.2) b u s)
    (hSample:F ((criticalIter d a)^[t+1] 0)=(criticalIter d b)^[t+1] 0):
    F '' rawSource hd a x A B H n t=rawSource hd b y A B H n t∧
    F '' closure (rawSource hd a x A B H n t)=closure (rawSource hd b y A B H n t):=by
  have hEqA:=actual_original_raw_source_is_graph_cell hd ha hAB hB1 hH hA hB hL
  have hEqB:=actual_original_raw_source_is_graph_cell hd hb hAB hB1 hH hA' hB' hR
  have hSampleIn:((criticalIter d a)^[t+1] 0)∈puzzleRegion hd a
      (pulledPhases d (n-t) (range (pairPhases A B))) (H/(d:ℝ)^(n-t)):=
    connectedComponentIn_nonempty_iff.1 (hEqA ▸ hL)
  have hEq:F '' rawSource hd a x A B H n t=rawSource hd b y A B H n t:=by
    rw[hEqA,hEqB]
    exact actual_selected_coarse_component_image hd ha hb F hRay hRpos hRH hHigh hSampleIn hSample
  exact ⟨hEq,by rw[F.image_closure,hEq]⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
