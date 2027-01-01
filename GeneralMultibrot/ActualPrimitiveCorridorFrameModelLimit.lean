/- Exact model limit in the true limiting normalized source. Its
entire positive Green room survives by conformal kernel compactness.
Local conjugacy survives joint convergence and the boundary rigidity
correction turns it into a genuine hybrid chart. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryGreenKernelRoom
public import GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
public import GeneralMultibrot.ActualPrimitiveMainCorridorHybridLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBoundaryGreenKernelRoom
open GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
open GeneralMultibrot.ActualPrimitiveMainCorridorHybridLimit
namespace GeneralMultibrot.ActualPrimitiveCorridorFrameModelLimit
set_option maxHeartbeats 2600000

theorem actual_corridor_frame_limit_genuine_hybrid
    {ι:Type*}(l:Ultrafilter ι){d:ℕ}(hd:2≤d)
    {a:ι→ℂ}{a₀:ℂ}(ha₀M:a₀∈multibrotSet d)(ha:Tendsto a l (𝓝 a₀))
    (ha₀:a₀∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d a₀ b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {J:ι→ℂ≃ₜℂ}{J₀:ℂ≃ₜℂ}{β:BeltramiCoeff}
    (hJ₀Q:IsQCAnalytic J₀ β)(hJ₀:J₀ 0=0)
    {Kj:ι→Set ℂ}{βj:ι→BeltramiCoeff}
    (hJq:∀j,IsQCAnalytic (J j) (βj j))
    (hJimg:∀j,J j ''Kj j=filledJuliaSet d (a j))
    (hJhy:∀j,∀ᵐ z:ℂ,z∈Kj j→DifferentiableAt ℂ (J j) z)
    (hJinv:∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (J₀.symm z)))
    (hJoint:∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (J₀ z)))
    {f:ι→ℂ→ℂ}{F:ℂ→ℂ}(hF:DifferentiableOn ℂ F (ball (0:ℂ) 1))
    (hFConv:TendstoLocallyUniformlyOn f F l (ball 0 1))
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧f j 0=0)
    {P:ι→ℂ→ℂ}{G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (F ''ball 0 1))
    (hPConv:TendstoLocallyUniformlyOn P G l (F ''ball 0 1))
    {ξ:ℝ}(hξ:0<ξ)
    (hCollar:∀ᶠ j in l,{z:ℂ|greenPotential d (a j) (J j z)<ξ}⊆f j ''ball 0 1)
    (hConj:∀ᶠ j in l,∀z:ℂ,greenPotential d (a j) (J j z)<ξ→
      J j (P j z)=criticalIter d (a j) (J j z)):
    let K:=J₀.symm ''filledJuliaSet d a₀
    let O:={z:ℂ|greenPotential d a₀ (J₀ z)<ξ}
    K⊆O∧O⊆F ''ball 0 1∧
    ∃J':ℂ≃ₜℂ,∃β':BeltramiCoeff,IsQCAnalytic J' β'∧J' 0=0∧
      J' ''K=filledJuliaSet d a₀∧EqOn J' J₀ Kᶜ∧
      (∀z∈O,J' (G z)=criticalIter d a₀ (J' z))∧
      (∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J' z):=by
  dsimp only
  let K:=J₀.symm '' filledJuliaSet d a₀
  let O:={z:ℂ|greenPotential d a₀ (J₀ z)<ξ}
  have hKU:K⊆O:=by
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d a₀ (J₀ (J₀.symm z))<ξ
    rw[J₀.apply_symm_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hξ
  have hRoom:O⊆F ''ball 0 1:=
    actual_joint_green_kernel_room l hd ha₀M ha hJ₀ hJoint hF hFConv hf hξ hCollar
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd a₀).image J₀.symm.continuous
  have hO:IsOpen O:=isOpen_lt ((continuous_greenPotential d hd).comp
    (continuous_const.prodMk J₀.continuous)) continuous_const
  have hImg:J₀ ''K=filledJuliaSet d a₀:=by
    dsimp[K]
    rw[image_image]
    simp
  have hC:∀z∈O,J₀ (G z)=criticalIter d a₀ (J₀ z):=by
    intro z hz
    have hZ:Tendsto (fun j=>J j z) l (𝓝 (J₀ z)):=
      (hJoint z).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hGreen:=((continuous_greenPotential d hd).tendsto (a₀,J₀ z)).comp (ha.prodMk_nhds hZ)
    have hEv:∀ᶠ j in l,greenPotential d (a j) (J j z)<ξ:=hGreen.eventually (Iio_mem_nhds hz)
    have hPz:Tendsto (fun j=>P j z) l (𝓝 (G z)):=hPConv.tendsto_at (hRoom hz)
    have hL:Tendsto (fun j=>J j (P j z)) l (𝓝 (J₀ (G z))):=
      (hJoint (G z)).comp (tendsto_id.prodMk hPz)
    have hR:Tendsto (fun j=>criticalIter d (a j) (J j z)) l (𝓝 (criticalIter d a₀ (J₀ z))):=
      by simpa only[criticalIter] using (hZ.pow d).add ha
    have hSame:∀ᶠ j in l,J j (P j z)=criticalIter d (a j) (J j z):=(hConj.and hEv).mono
      (fun j hj=>hj.1 z hj.2)
    exact tendsto_nhds_unique hL (hR.congr' (hSame.mono fun _ he=>he.symm))
  refine ⟨hKU,hRoom,?_⟩
  rcases ha₀ with hBoundary|⟨b,hb,hLambdaArg⟩
  · exact actual_boundary_weak_QC_to_hybrid hd hBoundary hK.isClosed hO hKU
      (hG.mono hRoom) hJ₀Q hJ₀ hImg hC
  · exact ⟨J₀,β,hJ₀Q,hJ₀,hImg,fun _ _=>rfl,hC,
      actual_main_corridor_hybrid_limit hd ha hb hLambdaArg hJq hJ₀Q hJimg hJhy hJinv⟩

end GeneralMultibrot.ActualPrimitiveCorridorFrameModelLimit
