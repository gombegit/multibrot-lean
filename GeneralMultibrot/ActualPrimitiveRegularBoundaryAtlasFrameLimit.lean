/- Initial compact atlas model along ANY ultrafilter of genuine
regular-boundary normalized primitive frames. All degree-only
physical estimates are explicit input fields of the actual original
provider; the target boundary label guarantees genuine hybrid
identification of the limiting core. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryFrameLimitExactCore
public import GeneralMultibrot.ActualPrimitiveFrameModelAnchorNondegenerate
public import GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveFrameNormalFamily GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualPrimitiveGeneralFilterFrameConvergence GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.ActualPrimitiveBoundaryFrameModelLimit GeneralMultibrot.ActualPrimitiveBoundaryFrameLimitExactCore
open GeneralMultibrot.ActualPrimitiveFrameModelAnchorNondegenerate
namespace GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameLimit
set_option maxHeartbeats 4200000

theorem actual_zero_interior_multibrot {d:ℕ}(hd:2≤d):
    (0:ℂ)∈interior (multibrotSet d):=by
  apply mem_interior_iff_mem_nhds.2
  refine mem_of_superset (ball_mem_nhds (0:ℂ) (by norm_num:0<(1/4:ℝ))) ?_
  intro c hc
  have hcn:‖c‖<1/4:=mem_ball_zero_iff.1 hc
  have hOrbit(n:ℕ):‖criticalOrbit d c n‖≤1/2:=by
    induction n with
    |zero=>simp
    |succ n ih=>
      rw[criticalOrbit_succ]
      calc
        ‖criticalOrbit d c n ^ d+c‖≤‖criticalOrbit d c n‖^d+‖c‖:=by
          simpa only[norm_pow] using norm_add_le (criticalOrbit d c n^d) c
        _≤(1/2:ℝ)^d+1/4:=add_le_add (pow_le_pow_left₀ (norm_nonneg _) ih _) hcn.le
        _≤(1/2:ℝ)^2+1/4:=add_le_add (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hd) le_rfl
        _=1/2:=by norm_num
  exact (mem_multibrotSet_iff hd).2 (fun n=>(hOrbit n).trans (by norm_num))

theorem actual_regular_boundary_atlas_frame_limit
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
    {a:ι→ℂ}(ha:∀j,a j∈frontier (multibrotSet d))
    {K:ι→Set ℂ}{J:ι→ℂ≃ₜℂ}{Δ:ℝ}
    (hJ:∀j,IsQCGeometric (J j) Δ)(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''K j=filledJuliaSet d (a j))
    {bK CK:ℝ}(hbK:0<bK)(hBound:∀j,K j⊆closedBall (0:ℂ) CK)
    (hLarge:∀j,∃x∈K j,bK≤‖x‖)
    {ξ:ℝ}(hξ:0<ξ)
    (hCollar:∀j,{z:ℂ|greenPotential d (a j) (J j z)<ξ}⊆f j ''ball 0 1)
    (hConj:∀j z,greenPotential d (a j) (J j z)<ξ→
      J j (P j z)=criticalIter d (a j) (J j z)):
    ∃G:ℂ→ℂ,∃L:Frame d G,∃a₀:ℂ,∃J':ℂ≃ₜℂ,∃β':BeltramiCoeff,∃O:Set ℂ,
      a₀∈frontier (multibrotSet d)∧Tendsto a l (𝓝 a₀)∧
      IsQCAnalytic J' β'∧J' 0=0∧J' ''fill L=filledJuliaSet d a₀∧
      IsOpen O∧fill L⊆O∧O⊆L.U∧
      (∀z∈O,J' (G z)=criticalIter d a₀ (J' z))∧
      (∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J' z)∧
      DifferentiableOn ℂ G L.U∧
      TendstoLocallyUniformlyOn f L.source.φ l (ball 0 1)∧
      TendstoLocallyUniformlyOn g L.target.φ l (ball 0 1)∧
      Tendsto ω l (𝓝 L.ω)∧
      (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0∧
      TendstoLocallyUniformlyOn P G l L.U:=by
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
    exact congrArg (fun u:ℂ=>T (ω₀*u^d)) (Fi.leftInvOn_invFunOn hz)⟩
  have hDerF:=(hF.deriv (Eventually.of_forall (fun j=>(hf j).1)) isOpen_ball).tendsto_at hD0
  have hDerT:=(hT.deriv (Eventually.of_forall (fun j=>(hg j).1)) isOpen_ball).tendsto_at hD0
  have hGJet:(deriv F 0)^d=ω₀*deriv T 0:=tendsto_nhds_unique (hDerF.pow _)
    ((hω.mul hDerT).congr' (Eventually.of_forall (fun j=>(hJet j).symm)))
  obtain ⟨_,hG,hP,_⟩:=actual_filter_return_limit_on_retained_source (show 0<d by omega)
    (fun j=>(hf j).1) (fun j=>(hf j).2.1) Fd Fi hF Td hT hωN hω hPower
  have hAcomp:IsCompact (frontier (multibrotSet d)):=(isCompact_multibrotSet_of_two_le hd).closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨a₀,ha₀,haConv⟩:=hAcomp.ultrafilter_le_nhds (l.map a)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall ha)))
  have ha₀N:a₀≠0:=by
    intro he
    have haF:(0:ℂ)∈frontier (multibrotSet d):=he ▸ ha₀
    exact haF.2 (actual_zero_interior_multibrot hd)
  have haM(j:ι):a j∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset (ha j)
  have hAB(j:ι):‖a j‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd (haM j))
  obtain ⟨J₀,hJ₀Q,hJ₀0,hJJoint,_⟩:=actual_frame_QC_compact_from_core_anchors l hd
    haM haConv ha₀N hAB hJ hJ0 hMap hbK hBound hLarge
  obtain ⟨β,_,hJ₀⟩:=isQCAnalytic_of_isQCGeometric hJ₀Q.1 hJ₀Q
  let K₀:=J₀.symm ''filledJuliaSet d a₀
  let O:={z:ℂ|greenPotential d a₀ (J₀ z)<ξ}
  obtain ⟨hKO,hOU,J',β',hJ'Q,hJ'0,hJ'Img,hExt,hC,hHyb⟩:=
    actual_boundary_frame_limit_genuine_hybrid l hd ha₀ haConv hJ₀ hJ₀0 hJJoint
      Fd hF (Eventually.of_forall (fun j=>⟨(hf j).1,(hf j).2.1,hZero j⟩)) hG hP hξ
      (Eventually.of_forall hCollar) (Eventually.of_forall hConj)
  have hFill:fill L=K₀:=actual_boundary_frame_core_from_limit hd L ha₀ ha₀N hJ₀0 hJ'0
    (hKO.trans hOU) hJ'Img (fun z hz=>hC z (hKO hz))
  have hO:IsOpen O:=isOpen_lt ((continuous_greenPotential d hd).comp
    (continuous_const.prodMk J₀.continuous)) continuous_const
  refine ⟨G,L,a₀,J',β',O,ha₀,haConv,hJ'Q,hJ'0,?_,hO,?_,hOU,hC,?_,hG,hF,hT,hω,hGJet,hP⟩
  · exact hFill.symm ▸ hJ'Img
  · exact hFill.symm ▸ hKO
  · exact hFill.symm ▸ hHyb

end GeneralMultibrot.ActualPrimitiveRegularBoundaryAtlasFrameLimit
