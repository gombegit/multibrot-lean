/-
Private general-degree Multibrot.
All d selected raw-strip boundary vertices really belong to the
corresponding true little filled phase. This uses full degree-d
first-step fibers, exact noncritical tail homeomorphisms, and
connected capture in the closed genuine raw sector, not an
intermediate survivor identity.
-/
module
public import GeneralMultibrot.ActualRawStripMarkedLift
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
public import GeneralMultibrot.ActualLittleFillPreimageEquality

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualBoundaryFiberCount GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualRawStripExactSides GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualCharacteristicPath
noncomputable section
namespace GeneralMultibrot.ActualRawPhaseCapture
set_option maxHeartbeats 2300000

/-- The true critical-zero little fill contains the entire one-step
fiber of each point of its first critical-value phase. -/
theorem actual_first_phase_fill_full_preimage {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (h0:(0:ℂ)∈littleFill L) :
    (criticalIter d c) ⁻¹' (criticalIter d c '' littleFill L)=littleFill L := by
  let f:=criticalIter d c
  let F:=f^[n]
  let W:=f '' L.U
  have h0U:(0:ℂ)∈L.U:=littleFill_subset_U L h0
  have hFc:∀ {z w:ℂ},f z=f w→F z=F w:=by
    intro z w he
    change (f^[n]) z=(f^[n]) w
    rw [show n=(n-1)+1 by omega,iterate_succ_apply,iterate_succ_apply,he]
  have hWo:IsOpen W:=criticalIter_isOpenMap hd c _ L.Uopen
  have hUc:IsPreconnected L.U:=hU.symm ▸ isPreconnected_connectedComponentIn
  have hWc:IsPreconnected W:=hUc.image _ (by dsimp [f];unfold criticalIter;fun_prop : Continuous f).continuousOn
  have hcW:c∈W:=⟨0,h0U,criticalIter_zero (by omega:d>0) c⟩
  have hPreC:IsPreconnected (f⁻¹' W):=critical_preimage_connected hd c hWo hWc hcW
  have hPreSub:f⁻¹' W⊆F⁻¹' L.V:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hz
    have e:F z=F w:=hFc he.symm
    change F z∈L.V
    rw [e];exact L.maps hw
  have h0P:(0:ℂ)∈f⁻¹' W:=⟨0,h0U,rfl⟩
  have hPreU:f⁻¹' W⊆L.U:=by
    rw [hU];exact hPreC.subset_connectedComponentIn h0P hPreSub
  refine subset_antisymm ?_ (fun z hz=>mem_image_of_mem f hz)
  intro z hz
  obtain ⟨w,hw,he⟩:=hz
  have hzU:z∈L.U:=hPreU ⟨w,littleFill_subset_U L hw,he⟩
  have hFz:F z∈littleFill L:=by
    rw [hFc he.symm];exact littleFill_return_invariant L hw
  intro k
  cases k with
  | zero=>simpa using hzU
  | succ k=>rw [iterate_succ_apply];exact hFz k

/-- For each actual critical-value phase f^(i+1)(K) of a true period-n
return, the remaining n−i iterate has precisely d preimages of every
regular first critical-value point. This includes i=n−1, i.e. the
actual critical-zero phase, without treating its return as univalent. -/
theorem actual_value_phase_fill_fiber_natCard {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c q:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L) (hqc:q≠c) :
    Nat.card {z:ℂ // z∈((criticalIter d c)^[i+1] '' littleFill L)∧(criticalIter d c)^[n-i] z=q}=d := by
  let f:=criticalIter d c
  let K:=littleFill L
  let j:=i+1
  let C:=f^[j] '' K
  let G:=f^[n-j]
  let F:=f^[n-i]
  have hj:j≤n:=by dsimp [j];omega
  have hBij:BijOn G C K:=by
    by_cases h:j=n
    · dsimp [G,C]
      rw [h,Nat.sub_self,iterate_zero,actual_return_image_little_fill hd L hU hVc hVb h0]
      exact bijOn_id _
    · obtain ⟨e,hMap⟩:=actual_positive_little_phase_homeomorph hd hn (show 0<j by dsimp [j];omega)
        (lt_of_le_of_ne hj h) L hU hVc hVb hVf hSkip h0
      refine ⟨?_,?_,?_⟩
      · intro z hz
        change (criticalIter d c)^[n-j] z∈littleFill L
        rw [←hMap ⟨z,hz⟩];exact (e ⟨z,hz⟩).2
      · intro z hz w hw he
        have he':e ⟨z,hz⟩=e ⟨w,hw⟩:=Subtype.ext ((hMap ⟨z,hz⟩).trans (he.trans (hMap ⟨w,hw⟩).symm))
        exact congrArg Subtype.val (e.injective he')
      · intro w hw
        let v:=e.symm ⟨w,hw⟩
        refine ⟨v.1,v.2,?_⟩
        change (criticalIter d c)^[n-j] (v:ℂ)=w
        rw [←hMap v]
        change (e (e.symm ⟨w,hw⟩)).val=w
        rw [e.apply_symm_apply]
  have hFG(z:ℂ):f (G z)=F z:=by
    dsimp [G,F,j]
    rw [←iterate_succ_apply' f (n-(i+1)) z,show (n-(i+1)).succ=n-i by omega]
  let X:={z:ℂ // z∈C∧F z=q}
  let Y:={w:ℂ // f w=q}
  let g:X→Y:=fun z=>⟨G z.1,(hFG z.1).trans z.2.2⟩
  have hPre:=actual_first_phase_fill_full_preimage hd hn L hU h0
  have hG:Bijective g:=by
    refine ⟨?_,?_⟩
    · intro z w he
      exact Subtype.ext (hBij.injOn z.2.1 w.2.1 (congrArg Subtype.val he))
    · intro w
      have hw:w.1∈K:=by
        change w.1∈littleFill L
        rw [←hPre]
        change f w.1∈f '' K
        rw [w.2];exact hq
      obtain ⟨z,hz,he⟩:=hBij.surjOn hw
      have hFz:F z=q:=by rw [←hFG,he,w.2]
      exact ⟨⟨z,hz,hFz⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective g hG)).trans (criticalIter_fiber_natCard d (by omega) c q hqc)

/-- The true first critical-value phase, with a noncut marked vertex,
lies in the closed raw angular sector even after ANY positive Green
cutoff. Every other point of the filled phase lies strictly inside. -/
theorem actual_little_phase_truncated_incidence {d:ℕ} (hd:2≤d) {c q:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hAB:A<B) (hB1:B<A+1) (hH:0<H)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    {K:Set ℂ} (hcK:c∈K) (hKK:K⊆filledJuliaSet d c)
    (hNoncut:IsPreconnected (K\{q})) (hcV:c∈sectorBelow hd c A B H q) :
    K\{q}⊆sectorBelow hd c A B H q ∧ K⊆closure (sectorBelow hd c A B H q) := by
  let G:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  have hLine:=actual_closed_pair_line hd hc hA hB
  have hqG:q∈G:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hcne:c≠q:=by
    intro e
    have hcG:c∈G:=by rw [e];exact hqG
    exact connectedComponentIn_subset _ _ hcV.1 hcG
  have hSub:K\{q}⊆Gᶜ:=by
    intro z hz h
    have he:z∈filledJuliaSet d c∩G:=⟨hKK hz.1,h⟩
    rw [hLine.2] at he
    exact hz.2 he
  have hU:K\{q}⊆U:=by
    have e:=hNoncut.subset_connectedComponentIn ⟨hcK,hcne⟩ hSub
    have he:U=connectedComponentIn Gᶜ c:=connectedComponentIn_eq hcV.1
    exact Eq.mpr (congrArg (fun V:Set ℂ=>K\{q}⊆V) he) e
  have hS:K\{q}⊆sectorBelow hd c A B H q:=fun z hz=>⟨hU hz,by
    change greenPotential d c z<H;rw [greenPotential_zero_of_mem_filled hd (hKK hz.1)];exact hH⟩
  have hqS:q∈closure (sectorBelow hd c A B H q):=(actual_raw_sector_boundary_closure hd hc hAB hB1 hH hA hB).1
  exact ⟨hS,fun z hz=>by
    by_cases e:z=q
    · exact e.symm ▸ hqS
    · exact subset_closure (hS ⟨hz,e⟩)⟩

/-- Capture of every actual phase in the actual closed raw strip.
The image inclusion and genuine connectedness of the phase suffice.
No intermediate survivor identity is asserted. -/
theorem actual_phase_captured_in_raw_strip {d n:ℕ} (hd:2≤d) {c q a:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hAB:A<B) (hB1:B<A+1) (hH:0<H)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hReg:q∉criticalValueSet d c n)
    {C K:Set ℂ} (hC:IsPreconnected C) (haC:a∈C)
    (hImage:MapsTo ((criticalIter d c)^[n]) C K)
    (hK:K⊆closure (sectorBelow hd c A B H q))
    (ha:(criticalIter d c)^[n] a∈sectorBelow hd c A B H q) :
    C⊆closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a) := by
  have hV:=actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hA hB
  exact closed_inverse_connected_capture hd c hV.isOpen (jordan_traceConnected hV)
    (target_frontier_regular hd hc hH hAB hB1 hA hB hReg) hC (fun z hz=>hK (hImage hz))
    ⟨a,haC,subset_closure (mem_connectedComponentIn ha)⟩

/-- Exact equality of the chosen physical boundary fiber and the true
little phase fiber follows from closed raw capture and the two genuine
degree-d counts. In particular all actual strip-pair vertices lie in
the corresponding true child phase. -/
theorem actual_raw_boundary_fiber_eq_true_phase {d n:ℕ} (hd:2≤d)
    {c q a:ℂ} {A B H:ℝ} {C:Set ℂ}
    (hCapture:C⊆closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a))
    (hC:Nat.card {z:ℂ // z∈C∧(criticalIter d c)^[n] z=q}=d)
    (hR:Nat.card {z:ℂ // z∈closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a)∧(criticalIter d c)^[n] z=q}=d) :
    {z:ℂ|z∈C∧(criticalIter d c)^[n] z=q}=
      {z:ℂ|z∈closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a)∧(criticalIter d c)^[n] z=q} := by
  let S:Set ℂ:={z|z∈C∧(criticalIter d c)^[n] z=q}
  let T:Set ℂ:={z|z∈closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a)∧(criticalIter d c)^[n] z=q}
  have hS:S.ncard=d:=hC
  have hT:T.ncard=d:=hR
  exact eq_of_subset_of_ncard_le (show S⊆T from fun z hz=>⟨hCapture hz.1,hz.2⟩)
    (by rw [hT,hS]) (finite_of_ncard_ne_zero (by rw [hT];omega))

end GeneralMultibrot.ActualRawPhaseCapture
