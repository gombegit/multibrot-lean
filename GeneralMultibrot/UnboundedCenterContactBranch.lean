/-
The genuine shared-contact simple parent mark is continued through a
normalized actual child multiplier disk, with its physical boundary
germ identified by the checked radial contact matching.
-/
module
public import GeneralMultibrot.ActualSatelliteContactMarkMatching
public import GeneralMultibrot.UnboundedCenterOmission

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.UnboundedCenterOmission
open GeneralMultibrot.ActualSatelliteContactMarkMatching
namespace GeneralMultibrot.UnboundedCenterContactBranch
set_option maxHeartbeats 2000000

/-- Global actual periodic parent branch on the child chart. The
physical phase continued from the center agrees with the exact parent
germ along a genuine near-attachment ultrafilter. -/
theorem actual_center_chart_branch_from_contact_path {d p n:ℕ} (hd:2≤d) (hn:0<n)
    {c q r:ℂ} (hc:IsCenter d c n) (hq:ExactPeriodicPoint d c q p)
    (A:HyperbolicMultiplierChart d n c)
    {F:ℂ→ℂ} (hF:ContinuousOn F (closedBall (0:ℂ) 1))
    (hFEq:EqOn F A.ψ (ball 0 1)) (hFInj:InjOn F (closedBall (0:ℂ) 1)) (hF1:F 1=r)
    {C z:ℝ→ℂ} (hC0:C 0=c) (hz0:z 0=q)
    (hC:ContinuousOn C (Ico 0 1)) (hz:ContinuousOn z (Ico 0 1))
    (hH:∀t∈Ico (0:ℝ) 1,HasAttractingCycle d (C t))
    (hZ:∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) n=z t)
    (hEnd:Tendsto C (𝓝[<](1:ℝ)) (𝓝 r))
    {γ:ℂ→ℂ} {𝒰:Ultrafilter ℝ} (h𝒰:(𝒰:Filter ℝ)≤𝓝[<](1:ℝ))
    (hγT:∀ᶠ t in 𝒰,z t=γ (C t)):
    ∃ Y:ℂ→ℂ,AnalyticOnNhd ℂ Y (ball 0 1) ∧ Y 0=q ∧
      (∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ w) (Y w) p) ∧
      (∀ᶠ t in 𝒰,A.χ (C t)∈ball (0:ℂ) 1 ∧
        A.ψ (A.χ (C t))=C t ∧ Y (A.χ (C t))=γ (C t)) ∧
      Tendsto (fun t=>A.χ (C t)) 𝒰 (𝓝 1):=by
  have hcM:‖cycleMultiplier d c 0 n‖<1:=by rw [hc.multiplier_zero hd,norm_zero];norm_num
  have hcH:c∈hyperbolicLocus d:=hc.hasAttractingCycle hd
  have hCenterEq:A.center=c:= (A.center_unique hd (mem_connectedComponentIn hcH)
    ((attractingMultiplier_eq_of_exact_attracting hd hc hcM).trans (hc.multiplier_zero hd))).symm
  have hψ0:A.ψ 0=c:=A.ψ_zero.trans hCenterEq
  have hq':ExactPeriodicPoint d (A.ψ 0) q p:=hψ0.symm ▸ hq
  obtain ⟨Y,hY,hY0,hYM⟩:=actual_periodic_branch_on_component_chart hd A (mem_ball_self one_pos) hq'
  let H:=connectedComponentIn (hyperbolicLocus d) c
  have h0:(0:ℝ)∈Ico 0 1:=by norm_num
  have hCI:IsPreconnected (C '' Ico 0 1):=isPreconnected_Ico.image C hC
  have hCS:C '' Ico 0 1⊆hyperbolicLocus d:=by rintro _ ⟨t,ht,rfl⟩;exact hH t ht
  have hCH:∀t∈Ico (0:ℝ) 1,C t∈H:=by
    intro t ht
    have hcI:c∈C '' Ico 0 1:=⟨0,h0,hC0⟩
    exact hCI.subset_connectedComponentIn hcI hCS (mem_image_of_mem C ht)
  let w:=fun t:ℝ=>A.χ (C t)
  have hwC:ContinuousOn w (Ico 0 1):=A.χ_analytic.continuousOn.comp hC hCH
  have hwB:∀t∈Ico (0:ℝ) 1,w t∈ball (0:ℂ) 1:=fun t ht=>A.χ_maps (hCH t ht)
  have hwψ:∀t∈Ico (0:ℝ) 1,A.ψ (w t)=C t:=fun t ht=>A.right_inverse (hCH t ht)
  have hw0:w 0=0:=by
    calc w 0=A.χ (A.ψ 0):=congrArg A.χ (hC0.trans hψ0.symm)
      _=0:=A.left_inverse (mem_ball_self one_pos)
  have hYpathC:ContinuousOn (Y∘w) (Ico 0 1):=hY.continuousOn.comp hwC hwB
  have hZp:∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (z t) p=z t:=
    hyperbolic_path_return_persists hd hn hC hz hH hZ h0 (by rw [hC0,hz0];exact hq.periodic.2)
  have hYpathP:∀t∈Ico (0:ℝ) 1,orbitPoint d (C t) (Y (w t)) p=Y (w t):=by
    intro t ht
    have h:= (hYM _ (hwB t ht)).periodic.2
    rwa [hwψ t ht] at h
  let J:=Ico (0:ℝ) 1
  have hJ:IsConnected J:=⟨⟨0,h0⟩,isPreconnected_Ico⟩
  letI:ConnectedSpace J:=isConnected_iff_connectedSpace.1 hJ
  let x:J→ℂ:=fun t=>C t
  let y:J→ℂ:=fun t=>Y (w t)
  let v:J→ℂ:=fun t=>z t
  have hx:Continuous x:=continuousOn_iff_continuous_domRestrict.1 hC
  have hy:Continuous y:=continuousOn_iff_continuous_domRestrict.1 hYpathC
  have hv:Continuous v:=continuousOn_iff_continuous_domRestrict.1 hz
  have hM:∀t:J,cycleMultiplier d (x t) (y t) p≠1:=fun t he=>
    attracting_excludes_neutral hd (hH t t.2) ⟨p,y t,⟨hq.1,hYpathP t t.2⟩,by rw [he,norm_one]⟩
  have hStart:y ⟨0,h0⟩=v ⟨0,h0⟩:=by change Y (w 0)=z 0;rw [hw0,hY0,hz0]
  have hyEq:=continuous_mark_lifts_agree (d:=d) (n:=p) hx hy hv
    (fun t=>hYpathP t t.2) (fun t=>hZp t t.2) hM hStart
  have hYZ:∀t∈Ico (0:ℝ) 1,Y (w t)=z t:=fun t ht=>hyEq ⟨t,ht⟩
  have hev:∀ᶠ t in 𝒰,t∈Ico (0:ℝ) 1:=
    (show ∀ᶠ t:ℝ in 𝓝[<](1:ℝ),t∈Ico 0 1 from Ico_mem_nhdsLT zero_lt_one).filter_mono h𝒰
  obtain ⟨winf,hwinfT,hwinfN⟩:=RayNormalFamily.exists_lim (𝒰:=𝒰) (u:=w) (B:=1)
    (hev.mono fun t ht=>(mem_ball_zero_iff.1 (hwB t ht)).le)
  have hF0:Tendsto (fun t=>F (w t)) 𝒰 (𝓝 (F winf)):=
    (hF winf (mem_closedBall_zero_iff.2 hwinfN)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hwinfT,hev.mono fun t ht=>ball_subset_closedBall (hwB t ht)⟩)
  have hFEnd:Tendsto (fun t=>F (w t)) 𝒰 (𝓝 r):=by
    refine (hEnd.mono_left h𝒰).congr' (hev.mono fun t ht=>?_)
    change C t=F (w t)
    rw [hFEq (hwB t ht),hwψ t ht]
  have hFinf:F winf=r:=tendsto_nhds_unique hF0 hFEnd
  have hwinf:winf=1:=hFInj (mem_closedBall_zero_iff.2 hwinfN) (by simp) (hFinf.trans hF1.symm)
  refine ⟨Y,hY,hY0,hYM,?_,hwinf ▸ hwinfT⟩
  filter_upwards [hev,hγT] with t ht hG
  change w t∈ball 0 1 ∧ A.ψ (w t)=C t ∧ Y (w t)=γ (C t)
  exact ⟨hwB t ht,hwψ t ht,(hYZ t ht).trans hG⟩

end GeneralMultibrot.UnboundedCenterContactBranch
