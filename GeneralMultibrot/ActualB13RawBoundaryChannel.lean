/- Reconstructed exact full raw angular band at any selected
regular boundary preimage. No artificial branch choice. -/
module
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualAllDegreeRawChannel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualCompletedBoundaryLifts GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2900000

theorem actual_regular_boundary_raw_channel {d n:ℕ}(hd:2≤d)
    {c a z b:ℂ}(hc:c∈multibrotSet d){A B H U V:ℝ}{k:ℤ}
    (hH:0 < H)(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hReg:a∉criticalValueSet d c n)
    {W:Set ℂ}(hW:W=connectedComponentIn (((criticalIter d c)^[n])⁻¹' sectorBelow hd c A B H a) b)
    (hz:z∈closure W)(hU:U∈landingAngles d hd c z)
    (hUE:(d:ℝ)^n*U=A+k)(hVE:(d:ℝ)^n*V=B+k):
    physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^n)×ˢ Ioo U V)⊆W:=by
  let f:=criticalIter d c
  let D:ℝ:=(d:ℝ)^n
  let T:=sectorBelow hd c A B H a
  let S:=physicalStrip hd c '' (Ioo 0 (H/D)×ˢ Ioo U V)
  have hD:0 < D:=by dsimp[D];positivity
  have hUV:U < V:=by
    apply lt_of_mul_lt_mul_left _ hD.le
    change (d:ℝ)^n*U < (d:ℝ)^n*V
    rw[hUE,hVE];linarith
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact hB
  have hUL:Tendsto (fun t=>physicalStrip hd c (t,U)) (𝓝[>]0) (𝓝 z):=by simp only[physicalStrip_eq_angle_ray];exact hU
  have hJ:TauCeti.IsJordanDomain T:=actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hAL hBL
  obtain ⟨O,hO,hWO,hIso⟩:=any_preimage_component_isolated hd c hJ.isOpen (jordan_traceConnected hJ) b
    (target_frontier_regular hd hc hH hAB hB1 hAL hBL hReg)
  have hzO:z∈O:=hWO (hW ▸ hz)
  obtain ⟨t,ht,hOt⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 (H/D) from Ioo_mem_nhdsGT (div_pos hH hD)).and
    (hUL.eventually (hO.mem_nhds hzO))).exists
  have hPre:IsPreconnected S:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ h=>h.1.1)
  have hTwo:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hSmap:S⊆f^[n] ⁻¹' T:=by
    rintro w ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    change f^[n] (physicalStrip hd c (s,u))∈T
    rw[physicalStrip_iterate hd hc hs.1]
    have hLo:=mul_lt_mul_of_pos_left hu.1 hD
    have hHi:=mul_lt_mul_of_pos_left hu.2 hD
    rw[show D*U=A+k from hUE] at hLo
    rw[show D*V=B+k from hVE] at hHi
    have hAngle:D*u-k∈Ioo A B:=⟨by linarith,by linarith⟩
    have he:=physical_turn hd c (D*s) (D*u-k) k
    rw[show D*u-(k:ℝ)+k=D*u by ring] at he
    change physicalStrip hd c (D*s,D*u)∈T
    rw[he]
    refine ⟨hTwo.2.2.2.2.1 ⟨(D*s,D*u-k),⟨mul_pos hD hs.1,hAngle⟩,rfl⟩,?_⟩
    change greenPotential d c (physicalStrip hd c (D*s,D*u-k)) < H
    rw[physicalStrip_green hd hc (mul_pos hD hs.1),mul_comm D s]
    exact (lt_div_iff₀ hD).1 hs.2
  have hCl:physicalStrip hd c (t,U)∈closure S:=by
    have hF:ContinuousAt (fun u:ℝ=>physicalStrip hd c (t,u)) U:=
      ((continuousOn_physicalStrip hd hc).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun u (_:u∈univ)=>ht.1)).continuousAt (by simp)
    have hUr:U∈closure (Ioo U V):=by rw[closure_Ioo hUV.ne];exact ⟨le_rfl,hUV.le⟩
    exact closure_mono (show (fun u:ℝ=>physicalStrip hd c (t,u)) '' Ioo U V⊆S from
      by rintro _ ⟨u,hu,rfl⟩;exact ⟨(t,u),⟨ht,hu⟩,rfl⟩) (mem_closure_image hF hUr)
  obtain ⟨w,hwO,hwS⟩:=mem_closure_iff.1 hCl O hO hOt
  have hwR:w∈f^[n] ⁻¹' T:=hSmap hwS
  have hwCl:w∈closure W:=hW.symm ▸ hIso w hwO (subset_closure hwR)
  have hRo:IsOpen (f^[n] ⁻¹' T):=hJ.isOpen.preimage (return_continuous d c n)
  have hCut:closure W⊆W∪(f^[n] ⁻¹'T)ᶜ:=by
    rw[hW]
    change closure (connectedComponentIn (f^[n] ⁻¹' T) b)⊆
      connectedComponentIn (f^[n] ⁻¹' T) b ∪ (f^[n] ⁻¹' T)ᶜ
    simpa only[compl_compl] using CutTopology.closure_comp hRo.isClosed_compl b
  have hwW:w∈W:=(hCut hwCl).resolve_right fun h=>h hwR
  rw[hW,connectedComponentIn_eq (hW ▸ hwW)]
  exact hPre.subset_connectedComponentIn hwS hSmap

end GeneralMultibrot.ActualNormalizedFilledEnd
