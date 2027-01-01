/- Converse compact-image room through true conformal kernel
convergence. Every compact piece of a genuine open model Green collar
eventually lies in the moving physical source. It then lies in the
limiting source, without assuming a uniform inner-chart cap or lower
semicontinuity of the filled Julia sets themselves. -/
module
public import GeneralMultibrot.ActualPrimitiveFramedLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualPrimitiveFrameKernelCommonRoom
set_option maxHeartbeats 1800000

theorem actual_frame_kernel_contains_common_room
    {ι:Type*}(l:Ultrafilter ι){f:ι→ℂ→ℂ}{F:ℂ→ℂ}
    (hF:DifferentiableOn ℂ F (ball (0:ℂ) 1))
    (hConv:TendstoLocallyUniformlyOn f F l (ball 0 1))
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) (ball 0 1)∧InjOn (f j) (ball 0 1)∧f j 0=0)
    {O:Set ℂ}(hO:IsOpen O)(hOc:IsPreconnected O)(h0:(0:ℂ)∈O)
    (hRoom:∀C:Set ℂ,IsCompact C→C⊆O→∀ᶠ j in l,C⊆f j ''ball 0 1):
    O⊆F ''ball 0 1:=by
  let B:=ball (0:ℂ) 1
  let g(j:ι):ℂ→ℂ:=invFunOn (f j) B
  have hLocal:∀z∈O,∃r>0,∃M:ℝ,∀ᶠ j in l,
      DifferentiableOn ℂ (g j) (ball z r)∧∀w∈ball z r,‖g j w‖≤M:=by
    intro z hz
    obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.1 hO z hz
    let R:=r/2
    have hR:0<R:=by positivity
    have hRc:closedBall z R⊆O:=(closedBall_subset_ball (by dsimp[R];linarith)).trans hB
    refine ⟨R,hR,1,?_⟩
    filter_upwards[hRoom _ (isCompact_closedBall z R) hRc,hf] with j hj hfj
    have hI:ball z R⊆f j ''B:=ball_subset_closedBall.trans hj
    refine ⟨((hfj.1.invFunOn isOpen_ball hfj.2.1).mono hI),?_⟩
    intro w hw
    exact (mem_ball_zero_iff.1 (invFunOn_mem (hI hw))).le
  obtain ⟨G,hG,hGConv⟩:=montel (𝒰:=l) hO hLocal
  have hBound(z:ℂ)(hz:z∈O):‖G z‖≤1:=by
    apply le_of_tendsto (hGConv.tendsto_at hz).norm
    filter_upwards[hRoom {z} (isCompact_singleton) (singleton_subset_iff.2 hz)] with j hj
    exact (mem_ball_zero_iff.1 (invFunOn_mem (hj (mem_singleton z)))).le
  have hG0:G 0=0:=by
    have hL:=hGConv.tendsto_at h0
    have hZ:∀ᶠ j in l,g j 0=0:=hf.mono fun j h=>by
      have hz := h.2.1.leftInvOn_invFunOn (mem_ball_self one_pos)
      rw [h.2.2] at hz
      exact hz
    exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (hZ.mono fun _ he=>he.symm))
  have hStrict(z:ℂ)(hz:z∈O):‖G z‖<1:=by
    by_contra! he
    have hEq:‖G z‖=1:=le_antisymm (hBound z hz) he
    have hMax:IsMaxOn (norm∘G) O z:=fun w hw=>by
      change ‖G w‖≤‖G z‖
      rw[hEq];exact hBound w hw
    have hConst:=Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hOc hO hG hz hMax h0
    change ‖G 0‖=‖G z‖ at hConst
    rw[hG0,norm_zero,hEq] at hConst
    norm_num at hConst
  intro z hz
  have hGz:G z∈B:=mem_ball_zero_iff.2 (hStrict z hz)
  have hGlim:=hGConv.tendsto_at hz
  have hArg:Tendsto (fun j=>g j z) l (𝓝[B] (G z)):=
    tendsto_nhdsWithin_iff.2 ⟨hGlim,hGlim.eventually (isOpen_ball.mem_nhds hGz)⟩
  have hEval:Tendsto (fun j=>f j (g j z)) l (𝓝 (F (G z))):=
    hConv.tendsto_comp (hF.continuousOn _ hGz) hGz hArg
  have hId:∀ᶠ j in l,f j (g j z)=z:=by
    filter_upwards[hRoom {z} isCompact_singleton (singleton_subset_iff.2 hz)] with j hj
    exact invFunOn_eq (hj (mem_singleton z))
  have he:=tendsto_nhds_unique hEval (tendsto_const_nhds.congr' (hId.mono fun _ he=>he.symm))
  exact ⟨G z,hGz,he⟩

end GeneralMultibrot.ActualPrimitiveFrameKernelCommonRoom
