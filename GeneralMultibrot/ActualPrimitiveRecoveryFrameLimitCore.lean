/- Compact nondegenerate actual conformal frame families. A uniform
center/derivative bound gives normality, a positive lower derivative
forces injective limits, and common strict inner disk inclusion passes
to limits by actual compactness rather than formal germ notation. -/
module
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.RayNormalFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedChartDistortion
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualPrimitiveRecoveryFrameLimitCore
set_option maxHeartbeats 2200000

def NonconstantOn (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ¬ ∃ a : ℂ, EqOn g (fun _ => a) U

theorem nonconstant_restrict {g : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : DifferentiableOn ℂ g U)
    (hnc : NonconstantOn g U) (hV : IsOpen V) (hne : V.Nonempty) (hsub : V ⊆ U) :
    NonconstantOn g V := by
  rintro ⟨a,ha⟩
  obtain ⟨z,hz⟩ := hne
  apply hnc
  exact ⟨a,(hg.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hUc (hsub hz) (Filter.eventually_of_mem (hV.mem_nhds hz) ha)⟩

def D : Set ℂ := ball 0 1

/-- Uniformly bounded conformal centers and derivatives constitute
a genuine normal family. The lower derivative bound gives a
univalent, nondegenerate limit. -/
theorem actual_schlicht_frame_normal {ι:Type*}(l:Ultrafilter ι)
    {f:ι→ℂ→ℂ}{b B C:ℝ}(hb:0<b)
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) D∧InjOn (f j) D∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B):
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g D∧InjOn g D∧
      TendstoLocallyUniformlyOn f g l D∧b≤‖deriv g 0‖:=by
  have hDo:IsOpen D:=isOpen_ball
  have hD0:(0:ℂ)∈D:=mem_ball_self one_pos
  obtain ⟨g,gd,hConv⟩:=montel (𝒰:=l) (F:=f) hDo (by
    intro x hx
    obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.1 hDo x hx
    let ρ:ℝ:=(1+‖x‖)/2
    have hx1:‖x‖<1:=mem_ball_zero_iff.1 hx
    have hρ:0≤ρ:=by dsimp [ρ];positivity
    have hρ1:ρ<1:=by dsimp [ρ];linarith
    have hs:0<(1-‖x‖)/2:=by linarith
    let s:=min r ((1-‖x‖)/2)
    have hS:0<s:=lt_min hr hs
    have hsd:ball x s⊆D:=(ball_subset_ball (min_le_left _ _)).trans hsub
    refine ⟨s,hS,C+B*Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ))),?_⟩
    filter_upwards [hf] with j hj
    refine ⟨hj.1.mono hsd,?_⟩
    intro w hw
    have hN:‖w‖≤ρ:=by
      have hdist:=mem_ball_iff_norm.1 hw
      have hsle:s≤(1-‖x‖)/2:=min_le_right _ _
      have hN':‖w‖≤‖w-x‖+‖x‖:=by calc
        _=‖w-x+x‖:=by rw [sub_add_cancel]
        _≤_:=norm_add_le _ _
      dsimp [ρ];linarith
    have hDist:=schlicht_difference_upper (hj.1.analyticOnNhd hDo) hj.2.1 hρ hρ1 hN
    have hh:‖f j w‖≤‖f j w-f j 0‖+‖f j 0‖:=by
      calc _=‖f j w-f j 0+f j 0‖:=by rw [sub_add_cancel]
           _≤_:=norm_add_le _ _
    have hBound:=hDist.trans (mul_le_mul_of_nonneg_right hj.2.2.2.2 (Real.exp_nonneg _))
    linarith [hj.2.2.1]) 
  have hDer: Tendsto (fun j=>deriv (f j) 0) l (𝓝 (deriv g 0)):=
    (hConv.deriv (hf.mono fun _ hj=>hj.1) hDo).tendsto_at hD0
  have hLower:b≤‖deriv g 0‖:=le_of_tendsto_of_tendsto tendsto_const_nhds hDer.norm (hf.mono fun _ hj=>hj.2.2.2.1)
  have hNC:NonconstantOn g D:=by
    rintro ⟨a,ha⟩
    have hEq:g=ᶠ[𝓝 (0:ℂ)](fun _=>a):=Filter.eventually_of_mem (hDo.mem_nhds hD0) ha
    have hZero:deriv g 0=0:=by rw [hEq.deriv_eq,deriv_const]
    rw [hZero,norm_zero] at hLower
    linarith
  refine ⟨g,gd,?_,hConv,hLower⟩
  intro x hx y hy he
  by_contra hxy
  obtain ⟨r,hr,hsub⟩:=Metric.isOpen_iff.1 (hDo.sdiff isClosed_singleton) y ⟨hy,Ne.symm hxy⟩
  have hsubD:ball y r⊆D:=fun w hw=>(hsub hw).1
  rcases hurwitz_ne isOpen_ball (convex_ball _ _).isPreconnected (hConv.mono hsubD) (gd.mono hsubD)
    (hConv.tendsto_at hx) (by
      intro w hw
      obtain ⟨s,hs,hWs⟩:=Metric.isOpen_iff.1 isOpen_ball w hw
      refine ⟨s,hs,hf.mono fun j hj=>⟨hj.1.mono (hWs.trans hsubD),?_⟩⟩
      intro u hu e
      exact (hsub (hWs hu)).2 (hj.2.1 (hsubD (hWs hu)) hx e)) with hn | hc
  · exact hn y (mem_ball_self hr) he.symm
  · exact nonconstant_restrict hDo (convex_ball _ _).isPreconnected gd hNC isOpen_ball
      ⟨y,mem_ball_self hr⟩ hsubD ⟨g x,hc⟩

/-- The image of a compact disk under a locally uniformly converging
holomorphic family captures limits of actual moving inner points. -/
theorem actual_compact_image_limit {ι:Type*}(l:Ultrafilter ι){f:ι→ℂ→ℂ}{g:ℂ→ℂ}
    (hConv:TendstoLocallyUniformlyOn f g l D)(hG:ContinuousOn g D)
    {ρ:ℝ}(hρ:ρ<1){u:ι→ℂ}{u₀:ℂ}
    (hu:∀ᶠ j in l,u j∈f j '' closedBall (0:ℂ) ρ)(hLim:Tendsto u l (𝓝 u₀)):
    u₀∈g '' closedBall (0:ℂ) ρ:=by
  classical
  let K:=closedBall (0:ℂ) ρ
  have hKD:K⊆D:=closedBall_subset_ball hρ
  let w:ι→ℂ:=fun j=>if h:u j∈f j '' K then Classical.choose h else 0
  have hw:∀ᶠ j in l,w j∈K∧f j (w j)=u j:=hu.mono fun j hj=>by
    dsimp [w];rw [dif_pos hj];exact Classical.choose_spec hj
  obtain ⟨a,hA,hNorm⟩:=exists_lim (𝒰:=l) (u:=w) (B:=ρ) (hw.mono fun _ hj=>mem_closedBall_zero_iff.1 hj.1)
  have ha:a∈K:=mem_closedBall_zero_iff.2 hNorm
  have hUni: TendstoUniformlyOn f g l K:=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hConv K hKD (isCompact_closedBall _ _)
  have hgLim:Tendsto (fun j=>g (w j)) l (𝓝 (g a)):=
    (hG.continuousWithinAt (hKD ha)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hA,hw.mono fun _ hj=>hKD hj.1⟩)
  have hdist:Tendsto (fun j=>dist (u j) (g (w j))) l (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hU:= (Metric.tendstoUniformlyOn_iff.1 hUni) ε hε
    filter_upwards [hU,hw] with j hj hj'
    rw [←hj'.2,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_comm]
    exact hj (w j) hj'.1
  have he:u₀=g a:=dist_eq_zero.1 (tendsto_nhds_unique (hLim.dist hgLim) hdist)
  exact ⟨a,ha,he.symm⟩

/-- Two genuine uniformly nondegenerate chart families with a common
inner containment radius admit univalent limit charts on the disk,
with compactly nested actual open image domains. -/
theorem actual_nested_frame_limit {ι:Type*}(l:Ultrafilter ι)
    {f g:ι→ℂ→ℂ}{b B C ρ:ℝ}(hb:0<b)(hρ:ρ<1)
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) D∧InjOn (f j) D∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B)
    (hg:∀ᶠ j in l,DifferentiableOn ℂ (g j) D∧InjOn (g j) D∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B)
    (hNest:∀ᶠ j in l,f j '' D⊆g j ''closedBall (0:ℂ) ρ):
    ∃F G:ℂ→ℂ,DifferentiableOn ℂ F D∧DifferentiableOn ℂ G D∧InjOn F D∧InjOn G D∧
      TendstoLocallyUniformlyOn f F l D∧TendstoLocallyUniformlyOn g G l D∧
      closure (F '' D)⊆G ''closedBall (0:ℂ) ρ∧IsCompact (closure (F '' D))∧
      closure (F '' D)⊆G '' D:=by
  obtain ⟨F,Fd,Fi,hF,_⟩:=actual_schlicht_frame_normal l hb hf
  obtain ⟨G,Gd,Gi,hG,_⟩:=actual_schlicht_frame_normal l hb hg
  have hSub:F '' D⊆G ''closedBall (0:ℂ) ρ:=by
    rintro _ ⟨x,hx,rfl⟩
    apply actual_compact_image_limit l hG Gd.continuousOn hρ _ (hF.tendsto_at hx)
    exact hNest.mono fun j hj=>hj (mem_image_of_mem _ hx)
  have hKD:closedBall (0:ℂ) ρ⊆D:=closedBall_subset_ball hρ
  have hComp:IsCompact (G ''closedBall (0:ℂ) ρ):=(isCompact_closedBall _ _).image_of_continuousOn
    (Gd.continuousOn.mono hKD)
  have hCl:=closure_minimal hSub hComp.isClosed
  exact ⟨F,G,Fd,Gd,Fi,Gi,hF,hG,hCl,hComp.of_isClosed_subset isClosed_closure hCl,hCl.trans (image_mono hKD)⟩

end GeneralMultibrot.ActualPrimitiveRecoveryFrameLimitCore
