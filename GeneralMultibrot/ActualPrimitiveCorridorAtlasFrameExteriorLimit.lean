/- Initial compact atlas model along ANY ultrafilter of genuine
regular-boundary normalized primitive frames. All degree-only
physical estimates are explicit input fields of the actual original
provider; the target boundary label guarantees genuine hybrid
identification of the limiting core. -/
module
public import GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
public import GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
public import GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveFrameNormalFamily GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.ActualPrimitiveCorridorFrameModelLimit GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
open GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
namespace GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameExteriorLimit
set_option maxHeartbeats 4200000

theorem actual_corridor_atlas_frame_exterior_limit
    {ι:Type*}(l:Ultrafilter ι){d:ℕ}(hd:2≤d)
    {f g P:ι→ℂ→ℂ}{ω:ι→ℂ}{b B C ρ:ℝ}(hb:0<b)(hρ:ρ<1)
    (hf:∀j,DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B)
    (hg:∀j,DifferentiableOn ℂ (g j) (ball 0 1)∧InjOn (g j) (ball 0 1)∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B)
    (hNest:∀j,f j ''ball (0:ℂ) 1⊆g j ''closedBall (0:ℂ) ρ)
    (hZero:∀j,f j 0=0)(hPhase:∀j,‖ω j‖=1)
    (hJet:∀j,(deriv (f j) 0)^d=ω j*deriv (g j) 0)
    (hPower:∀j w,w∈ball (0:ℂ) 1→P j (f j w)=g j (ω j*w^d))
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {a:ι→ℂ}(ha:∀j,a j∈Y)
    {K:ι→Set ℂ}{J:ι→ℂ≃ₜℂ}{Δ:ℝ}
    (hJ:∀j,IsQCGeometric (J j) Δ)(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''K j=filledJuliaSet d (a j))
    {βj:ι→BeltramiCoeff}(hJq:∀j,IsQCAnalytic (J j) (βj j))
    (hJhy:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    {bK CK:ℝ}(hbK:0<bK)(hBound:∀j,K j⊆closedBall (0:ℂ) CK)
    (hLarge:∀j,∃x∈K j,bK≤‖x‖)
    {ξ:ℝ}(hξ:0<ξ)
    (hCollar:∀j,{z:ℂ|greenPotential d (a j) (J j z)<ξ}⊆f j ''ball 0 1)
    (hConj:∀j z,greenPotential d (a j) (J j z)<ξ→
      J j (P j z)=criticalIter d (a j) (J j z)):
    ∃G:ℂ→ℂ,∃L:Frame d G,∃a₀:ℂ,∃J':ℂ≃ₜℂ,∃β':BeltramiCoeff,∃O:Set ℂ,
      a₀∈Y∧Tendsto a l (𝓝 a₀)∧
      IsQCAnalytic J' β'∧J' 0=0∧J' ''fill L=filledJuliaSet d a₀∧
      IsOpen O∧fill L⊆O∧O⊆L.U∧
      (∀z∈O,J' (G z)=criticalIter d a₀ (J' z))∧
      (∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J' z)∧
      DifferentiableOn ℂ G L.U∧
      TendstoLocallyUniformlyOn f L.source.φ l (ball 0 1)∧
      TendstoLocallyUniformlyOn g L.target.φ l (ball 0 1)∧
      Tendsto ω l (𝓝 L.ω)∧
      (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0∧
      TendstoLocallyUniformlyOn P G l L.U∧
      (∀Q:Set ℂ,IsOpen Q→fill L⊆Q→∀ᶠ j in l,K j⊆Q)∧
      (∃r:ℝ,r∈Ioo (0:ℝ) 1∧fill L⊆L.source.φ ''closedBall (0:ℂ) r)∧
      ∃J₀:ℂ≃ₜℂ,J₀ 0=0∧fill L=J₀.symm ''filledJuliaSet d a₀∧EqOn J' J₀ (fill L)ᶜ∧
        (∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (J₀ z)))∧
        (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (J₀.symm z))):=by
  let D:=ball (0:ℂ) 1
  obtain ⟨F,T,Fd,Td,Fi,Ti,hF,hT,hCl,hComp,hStrict⟩:=actual_nested_frame_limit l hb hρ
    (Eventually.of_forall hf) (Eventually.of_forall hg) (Eventually.of_forall hNest)
  have hD0:(0:ℂ)∈D:=mem_ball_self one_pos
  have hF0:F 0=0:=tendsto_nhds_unique (hF.tendsto_at hD0)
    (tendsto_const_nhds.congr (fun j=>(hZero j).symm))
  obtain ⟨ω₀,hω,hωB⟩:=exists_lim (𝒰:=l) (u:=ω) (Eventually.of_forall (fun j=>(hPhase j).le))
  have hωN:‖ω₀‖=1:=tendsto_nhds_unique hω.norm (tendsto_const_nhds.congr (fun j=>(hPhase j).symm))
  let U:=F ''D
  let V:=T ''D
  let C₁:DiskCoordinates U 0:=frameDiskCoordinates Fd Fi hF0
  let G:ℂ→ℂ:=fun z=>T (ω₀*(invFunOn F D z)^d)
  have hInv0:invFunOn F D 0=0:=by
    nth_rewrite 1 [←hF0]
    exact Fi.leftInvOn_invFunOn hD0
  have hP0:G 0=T 0:=by dsimp[G];rw[hInv0,zero_pow (by omega:d≠0),mul_zero]
  let C₂:DiskCoordinates V (G 0):=frameDiskCoordinates Td Ti hP0.symm
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Fd Fi
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Td Ti
  let L:Frame d G:=⟨U,V,hUo,hVo,hComp,hStrict,C₁,C₂,ω₀,hωN,fun z hz=>by
    change T (ω₀*(invFunOn F D (F z))^d)=T (ω₀*z^d)
    rw[show invFunOn F D (F z) = z from Fi.leftInvOn_invFunOn hz]⟩
  have hDerF:=(hF.deriv (Eventually.of_forall (fun j=>(hf j).1)) isOpen_ball).tendsto_at hD0
  have hDerT:=(hT.deriv (Eventually.of_forall (fun j=>(hg j).1)) isOpen_ball).tendsto_at hD0
  have hGJet:(deriv F 0)^d=ω₀*deriv T 0:=tendsto_nhds_unique (hDerF.pow _)
    ((hω.mul hDerT).congr' (Eventually.of_forall (fun j=>(hJet j).symm)))
  obtain ⟨_,hG,hP,_⟩:=actual_filter_return_limit_on_retained_source (show 0<d by omega)
    (fun j=>(hf j).1) (fun j=>(hf j).2.1) Fd Fi hF Td hT hωN hω hPower
  obtain ⟨a₀,ha₀,haConv⟩:=hY.ultrafilter_le_nhds (l.map a)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall ha)))
  have ha₀M:a₀∈multibrotSet d:=hYM ha₀
  have haM(j:ι):a j∈multibrotSet d:=hYM (ha j)
  have hAB(j:ι):‖a j‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd (haM j))
  obtain ⟨J₀,hJ₀Q,hJ₀0,hJJoint,hJInv⟩:=actual_frame_QC_compact_from_core_two_anchors l hd
    haM (by norm_num:0<(1/4:ℝ)) (Eventually.of_forall fun j=>actual_model_uniform_filled_anchor hd (haM j))
    hAB hJ hJ0 hMap hbK hBound hLarge
  obtain ⟨β,_,hJ₀⟩:=isQCAnalytic_of_isQCGeometric hJ₀Q.1 hJ₀Q
  let K₀:=J₀.symm ''filledJuliaSet d a₀
  let O:={z:ℂ|greenPotential d a₀ (J₀ z)<ξ}
  obtain ⟨hKO,hOU,J',β',hJ'Q,hJ'0,hJ'Img,hExt,hC,hHyb⟩:=
    actual_corridor_frame_limit_genuine_hybrid l hd ha₀M haConv (hClass a₀ ha₀) hJ₀ hJ₀0 hJq hMap hJhy hJInv hJJoint
      Fd hF (Eventually.of_forall (fun j=>⟨(hf j).1,(hf j).2.1,hZero j⟩)) hG hP hξ
      (Eventually.of_forall hCollar) (Eventually.of_forall hConj)
  have hFill:fill L=K₀:=actual_corridor_frame_core_from_limit hd L ha₀M hJ₀0 hJ'0
    (hKO.trans hOU) hJ'Img (fun z hz=>hC z (hKO hz))
  have hO:IsOpen O:=isOpen_lt ((continuous_greenPotential d hd).comp
    (continuous_const.prodMk J₀.continuous)) continuous_const
  have hCoreUpper:∀Q:Set ℂ,IsOpen Q→fill L⊆Q→∀ᶠ j in l,K j⊆Q:=by
    classical
    intro Q hQ hKQ
    by_contra hNot
    have hBad:∀ᶠ j in l,¬K j⊆Q:=by
      apply Filter.Frequently.eventually
      simpa only[Filter.Frequently,not_not] using hNot
    have hExists(j:ι)(hj:¬K j⊆Q):∃z∈K j,z∉Q:=by
      by_contra! h
      exact hj h
    let x(j:ι):ℂ:=if hj:¬K j⊆Q then (hExists j hj).choose else 0
    have hxBad:∀ᶠ j in l,x j∈K j∧x j∉Q:=hBad.mono fun j hj=>by
      dsimp[x];rw[dif_pos hj];exact (hExists j hj).choose_spec
    obtain ⟨x₀,hX,_⟩:=exists_lim (𝒰:=l) (u:=x)
      (hxBad.mono fun j hj=>mem_closedBall_zero_iff.1 (hBound j hj.1))
    have hJX:Tendsto (fun j=>J j (x j)) l (𝓝 (J₀ x₀)):=
      (hJJoint x₀).comp (tendsto_id.prodMk hX)
    have hGreen:=((continuous_greenPotential d hd).tendsto (a₀,J₀ x₀)).comp
      ((show Tendsto a l (𝓝 a₀) from haConv).prodMk_nhds hJX)
    have hGZero:∀ᶠ j in l,greenPotential d (a j) (J j (x j))=0:=hxBad.mono fun j hj=>
      greenPotential_zero_of_mem_filled hd (hMap j ▸ mem_image_of_mem _ hj.1)
    have hZero:greenPotential d a₀ (J₀ x₀)=0:=tendsto_nhds_unique hGreen
      (tendsto_const_nhds.congr' (hGZero.mono fun _ he=>he.symm))
    have hxModel:J₀ x₀∈filledJuliaSet d a₀:=(mem_filledJuliaSet_iff_green hd).2 hZero
    have hxK:x₀∈fill L:=hFill.symm ▸ ⟨J₀ x₀,hxModel,J₀.symm_apply_apply _⟩
    obtain ⟨j,hj,hmem⟩ := (hxBad.and (hX.eventually (hQ.mem_nhds (hKQ hxK)))).exists
    exact hj.2 hmem
  have hKcomp:IsCompact (fill L):=hFill.symm ▸
    (isCompact_filledJuliaSet hd a₀).image J₀.symm.continuous
  have hK0:(0:ℂ)∈fill L:=hFill.symm ▸
    ⟨0,(mem_multibrotSet_iff_zero_mem_filled d a₀).1 ha₀M,
      J₀.injective (by rw[J₀.apply_symm_apply,hJ₀0])⟩
  have hKU:fill L⊆L.U:=fill_sub_source L
  obtain ⟨w,hw,hMax⟩:=hKcomp.exists_isMaxOn ⟨0,hK0⟩
    (L.source.ψd.continuousOn.norm.mono hKU)
  have hwR:‖L.source.ψ w‖<1:=mem_ball_zero_iff.1 (L.source.ψb.mapsTo (hKU hw))
  let r:ℝ:=(‖L.source.ψ w‖+1)/2
  have hr:r∈Ioo (0:ℝ) 1:=by dsimp[r];constructor <;> linarith[norm_nonneg (L.source.ψ w)]
  have hCap:fill L⊆L.source.φ ''closedBall (0:ℂ) r:=by
    intro z hz
    exact ⟨L.source.ψ z,mem_closedBall_zero_iff.2 ((hMax hz).trans (by dsimp[r];linarith)),
      L.source.left _ (hKU hz)⟩
  refine ⟨G,L,a₀,J',β',O,ha₀,haConv,hJ'Q,hJ'0,?_,hO,?_,hOU,hC,?_,hG,hF,hT,hω,hGJet,hP,
    hCoreUpper,⟨r,hr,hCap⟩,J₀,hJ₀0,hFill,(by rw[hFill];exact hExt),hJJoint,hJInv⟩
  · exact hFill.symm ▸ hJ'Img
  · exact hFill.symm ▸ hKO
  · exact hFill.symm ▸ hHyb

end GeneralMultibrot.ActualPrimitiveCorridorAtlasFrameExteriorLimit
