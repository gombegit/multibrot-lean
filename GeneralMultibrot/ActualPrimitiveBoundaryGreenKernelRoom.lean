/- Model Green collar plus true joint QC convergence gives the
entire genuine connected limiting model room in the normalized
source. No uniform convergence of filled sets or decay of the size
of their interiors is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveFrameKernelCommonRoom
public import GeneralMultibrot.ActualPrimitiveBoundaryWeakHybridCorrection
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.ActualPrimitiveFrameKernelCommonRoom
namespace GeneralMultibrot.ActualPrimitiveBoundaryGreenKernelRoom
set_option maxHeartbeats 2100000

theorem actual_joint_green_kernel_room
    {ι:Type*}(l:Ultrafilter ι){d:ℕ}(hd:2≤d)
    {a:ι→ℂ}{a₀:ℂ}(ha₀:a₀∈multibrotSet d)(ha:Tendsto a l (𝓝 a₀))
    {J:ι→ℂ≃ₜℂ}{J₀:ℂ≃ₜℂ}(hJ₀:J₀ 0=0)
    (hJoint:∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (J₀ z)))
    {f:ι→ℂ→ℂ}{F:ℂ→ℂ}(hF:DifferentiableOn ℂ F (ball (0:ℂ) 1))
    (hConv:TendstoLocallyUniformlyOn f F l (ball 0 1))
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧f j 0=0)
    {ξ:ℝ}(hξ:0<ξ)
    (hCollar:∀ᶠ j in l,{z:ℂ|greenPotential d (a j) (J j z)<ξ}⊆f j ''ball 0 1):
    {z:ℂ|greenPotential d a₀ (J₀ z)<ξ}⊆F ''ball 0 1:=by
  let O:={z:ℂ|greenPotential d a₀ (J₀ z)<ξ}
  let P:={z:ℂ|greenPotential d a₀ z<ξ}
  have hCont:Continuous (fun z:ℂ=>greenPotential d a₀ (J₀ z)):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk J₀.continuous)
  have hO:IsOpen O:=isOpen_lt hCont continuous_const
  letI:SimplyConnectedSpace ↥P:=(actual_green_sublevel_properties hd ha₀ hξ).2.1
  have hP:IsConnected P:=isConnected_iff_connectedSpace.2 inferInstance
  have hOP:O=J₀.symm '' P:=by
    ext z;constructor
    · intro hz;exact ⟨J₀ z,hz,J₀.symm_apply_apply _⟩
    · rintro ⟨w,hw,rfl⟩
      change greenPotential d a₀ (J₀ (J₀.symm w))<ξ
      rwa[J₀.apply_symm_apply]
  have hOc:IsPreconnected O:=hOP.symm ▸ hP.isPreconnected.image _ J₀.symm.continuous.continuousOn
  have h0:(0:ℂ)∈O:=by
    change greenPotential d a₀ (J₀ 0)<ξ
    rw[hJ₀,greenPotential_zero_of_mem hd ha₀]
    exact hξ
  have hLoc(z:ℂ)(hz:z∈O):∃V:Set ℂ,IsOpen V∧z∈V∧
      ∀ᶠ j in l,∀w∈V,greenPotential d (a j) (J j w)<ξ:=by
    have hA:Tendsto (fun u:ι × ℂ=>a u.1) (l×ˢ𝓝 z) (𝓝 a₀):=ha.comp tendsto_fst
    have hG:=((continuous_greenPotential d hd).tendsto (a₀,J₀ z)).comp
      (hA.prodMk_nhds (hJoint z))
    obtain ⟨s,hs,t,ht,hst⟩:=eventually_prod_iff.1 (hG.eventually (Iio_mem_nhds hz))
    obtain ⟨V,hVt,hVo,hzV⟩:=_root_.mem_nhds_iff.1 ht
    refine ⟨V,hVo,hzV,hs.mono ?_⟩
    intro j hj w hw
    exact hst hj (hVt hw)
  have hRoom:∀C:Set ℂ,IsCompact C→C⊆O→∀ᶠ j in l,C⊆f j ''ball 0 1:=by
    classical
    intro C hC hCO
    choose V hVo hVz hV using fun z:C=>hLoc z (hCO z.2)
    have hCover:C⊆⋃z:C,V z:=fun z hz=>mem_iUnion.2 ⟨⟨z,hz⟩,hVz ⟨z,hz⟩⟩
    obtain ⟨S,hS⟩:=hC.elim_finite_subcover V hVo hCover
    filter_upwards[(Finset.eventually_all S).2 (fun z _=>hV z),hCollar] with j hj hjC z hz
    obtain ⟨w,hwS,hw⟩:=mem_iUnion₂.1 (hS hz)
    exact hjC (hj w hwS z hw)
  exact actual_frame_kernel_contains_common_room l hF hConv hf hO hOc h0 hRoom

end GeneralMultibrot.ActualPrimitiveBoundaryGreenKernelRoom
