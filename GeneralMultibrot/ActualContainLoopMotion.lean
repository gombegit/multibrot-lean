/- Private all-degree Multibrot. Actual single holomorphic-motion time step, through arbitrary true hyperbolic physical domains (not only punctured planes), transports the full free homotopy class to a genuinely smooth loop of controlled true metric length. No regularity of H applied directly to the physical old curve is assumed. -/
module
public import GeneralMultibrot.ActualContainLoopEndpoint
public import GeneralMultibrot.ActualContainLoopGeodesic
public import GeneralMultibrot.ActualMotionCoarseQI
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.ActualMotionCircularStrip (HL coarse)
open GeneralMultibrot.ActualMotionBersDifferential (motion_wq motion_an_three)
open GeneralMultibrot.ActualContainLoopEndpoint
open GeneralMultibrot.UnboundedMotionDisplaceAux (dD_eq_dd)
open GeneralMultibrot.Slod
set_option maxHeartbeats 3800000

/-- Normalize the genuine cover of any open connected hyperbolic plane
domain at the chosen actual physical mark. -/
theorem actual_based_plane_cover {Y:Set ℂ}(hY:IsOpen Y)(hC:IsConnected Y)(hN:Yᶜ.Nontrivial)
    {α:ℂ}(hα:α∈Y):∃ P:ℂ→ℂ,Based Y α P:=by
  obtain ⟨P,A⟩:=planeUnif Y hY hC hN
  obtain ⟨a,ha,he⟩:=A.surj hY hC.isPreconnected α hα
  refine ⟨fun z=>P (mob a z),⟨univ_mob A (mem_ball_zero_iff.1 ha),?_⟩⟩
  rw [mob_zero,he]

/-- Genuine short loop transport, valid for every actual motion of
norm at most 1/2 and every actual hyperbolic plane domain Y. -/
theorem actual_one_motion_short_loop (M:Motion){s:ℂ}(hs:‖s‖≤1/2)
    {Y:Set ℂ}(hY:IsOpen Y)(hYc:IsConnected Y)(hYn:Yᶜ.Nontrivial)
    {γ:ℝ→ℂ}(hγ:PwSmooth γ)(hγ0:γ 0=γ 1)(hγm:MapsTo γ (Icc 0 1) Y)
    {L:ℝ}(hL:0≤L)(hLen:len Y γ≤ENNReal.ofReal L):
    ∃ β:ℝ→ℂ,PwSmooth β∧β 0=β 1∧MapsTo β (Icc 0 1) (M.H s '' Y)∧
      FreeHtpy (M.H s '' Y) (fun t=>M.H s (γ t)) β∧
      len (M.H s '' Y) β≤ENNReal.ofReal (GeneralMultibrot.ActualMotionCircularStrip.C₀*(1+L)):=by
  let H:=M.H s
  let Y':=H '' Y
  have hY':IsOpen Y':=H.isOpenMap _ hY
  have hC':IsConnected Y':=hYc.image _ H.continuous.continuousOn
  have hN':Y'ᶜ.Nontrivial:=by
    rw [show Y'ᶜ=H '' Yᶜ by rw [image_compl_eq H.bijective]]
    exact hYn.image H.injective
  have h0:(0:ℝ)∈Icc 0 1:=left_mem_Icc.2 zero_le_one
  have hhα:γ 0∈Y:=hγm h0
  obtain ⟨P,B⟩:=actual_based_plane_cover hY hYc hYn hhα
  obtain ⟨Q,B'⟩:=actual_based_plane_cover hY' hC' hN' (mem_image_of_mem H hhα)
  have hH:MapsTo H Y Y':=fun _ hz=>mem_image_of_mem H hz
  have hHe:∀x,H x∈Y'↔x∈Y:=fun x=>H.injective.mem_set_image
  obtain ⟨h,U⟩:=actual_based_motion_lift B B' hY' hH rfl
  obtain ⟨k,V,e1,e2⟩:=U.inverse B B' hY hHe rfl
  have A:HL H P Q h k:=⟨B.diff,B'.diff,B.univ.deriv_ne,B'.univ.deriv_ne,U.cont,U.maps,V.cont,V.maps,e1,e2,U.eq⟩
  obtain ⟨C,hC,hWQ⟩:=motion_wq M hs
  have hAn:=motion_an_three M hs
  obtain ⟨δ,δc,δm,δe,δ0⟩:=actual_lift_convex B.univ hY (convex_Icc (0:ℝ) 1) hγ.1 hγm h0 (mem_ball_self one_pos) B.zero
  have hδm:∀t∈Icc (0:ℝ) 1,‖δ t‖<1:=fun _ hz=>mem_ball_zero_iff.1 (δm hz)
  have hOld:=actual_loop_endpoint_le_len B.univ hY hγ δc hδm δe δ0
  have hOld':dd 0 (δ 1)≤L:=(ENNReal.ofReal_le_ofReal_iff hL).1 (hOld.trans hLen)
  have hD:=coarse A hC hWQ hAn (u:=0) (v:=δ 1) (by simp) (hδm _ (right_mem_Icc.2 zero_le_one))
  rw [U.zero,dD_eq_dd,dD_eq_dd] at hD
  have hD':dd 0 (h (δ 1))≤GeneralMultibrot.ActualMotionCircularStrip.C₀*(1+L):=hD.trans (mul_le_mul_of_nonneg_left (by linarith [hOld'])  GeneralMultibrot.ActualMotionCircularStrip.C₀_nonneg)
  let δ':ℝ→ℂ:=h∘δ
  have hδ'c:ContinuousOn δ' (Icc 0 1):=U.cont.comp δc δm
  have hδ'm:∀t∈Icc (0:ℝ) 1,‖δ' t‖<1:=fun t ht=>mem_ball_zero_iff.1 (U.maps _ (δm ht))
  have hδ'e:∀t∈Icc (0:ℝ) 1,Q (δ' t)=H (γ t):=fun t ht=>by dsimp [δ'];rw [U.eq _ (δm ht),δe t ht]
  have hδ'0:δ' 0=0:=by dsimp [δ'];rw [δ0,U.zero]
  obtain ⟨β,hβ,hβ0,hHom,hβLen⟩:=actual_smooth_projected_loop B'.univ hY' (congrArg H hγ0) hδ'c hδ'm hδ'e hδ'0
  obtain ⟨F,Fc,Fm,Fa,Fb,Floop⟩:=hHom
  have hβm:MapsTo β (Icc 0 1) Y':=fun t ht=>by
    rw [←Fb t ht];exact Fm ⟨by simp,by simp [ht]⟩
  exact ⟨β,hβ,hβ0,hβm,⟨F,Fc,Fm,Fa,Fb,Floop⟩,hβLen.le.trans (ENNReal.ofReal_le_ofReal hD')⟩

end GeneralMultibrot.ActualContainLoopMotion
