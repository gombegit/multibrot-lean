/- Compact genuine normalized frames from the recovered analytic
returns, with a virtual moving compact core. The approximating
critical orbits need NOT be trapped. No connectedness assumption on
the original approximating polynomial fills occurs. -/
module
public import GeneralMultibrot.ActualPrimitiveFramedLimits
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualPrimitiveFrameNormalFamily GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualPrimitiveRecoveredFrameLimit
set_option maxHeartbeats 4000000

/-- An exact old analytic germ agrees on the open overlap with the
actual compact limiting frame, while the genuine virtual compact
set lies in a fixed inner source cap. The approximating return
maps may have escaping critical orbits. -/
theorem actual_recovered_frame_limit {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){f g:ι→ℂ→ℂ}{ω:ι→ℂ}{b B C ρ r:ℝ}
    (hb:0<b)(hρ:ρ<1)(hr:r<1)
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) D∧InjOn (f j) D∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B)
    (hg:∀ᶠ j in l,DifferentiableOn ℂ (g j) D∧InjOn (g j) D∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B)
    (hNest:∀ᶠ j in l,f j '' D⊆g j '' closedBall (0:ℂ) ρ)
    (hZero:∀ᶠ j in l,f j 0=0)
    (hPhase:∀ᶠ j in l,‖ω j‖=1)
    (hJet:∀ᶠ j in l,(deriv (f j) 0)^d=ω j*deriv (g j) 0)
    {H:ι→ℂ→ℂ}{G:ℂ→ℂ}{O K:Set ℂ}
    (hO:IsOpen O)(hG:ContinuousOn G O)
    (hConv:TendstoLocallyUniformlyOn H G l O)
    (hPower:∀ᶠ j in l,∀z∈D,H j (f j z)=g j (ω j*z^d))
    {M:ι→ℂ→ℂ}(hM:∀x∈K,Tendsto (fun j=>M j x) l (𝓝 x))
    (hCore:∀ᶠ j in l,∀x∈K,M j x∈f j ''closedBall (0:ℂ) r):
    ∃P:ℂ→ℂ,∃L:Frame d P,
      TendstoLocallyUniformlyOn f L.source.φ l D∧
      TendstoLocallyUniformlyOn g L.target.φ l D∧
      Tendsto ω l (𝓝 L.ω)∧
      (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0∧
      K⊆L.source.φ ''closedBall (0:ℂ) r∧K⊆L.U∧EqOn P G (L.U∩O):=by
  obtain ⟨F,T,Fd,Td,Fi,Ti,hF,hT,hCl,hComp,hStrict⟩:=actual_nested_frame_limit l hb hρ hf hg hNest
  have hD0:(0:ℂ)∈D:=mem_ball_self one_pos
  have hF0:F 0=0:=tendsto_nhds_unique (hF.tendsto_at hD0) (tendsto_const_nhds.congr' (hZero.mono fun _ hj=>hj.symm))
  obtain ⟨lam,hlam,hlamle⟩:=exists_lim (𝒰:=l) (u:=ω) (B:=1) (hPhase.mono fun _ hj=>hj.le)
  have hlamN:‖lam‖=1:=tendsto_nhds_unique hlam.norm (tendsto_const_nhds.congr' (hPhase.mono fun _ hj=>hj.symm))
  let U:=F ''D
  let V:=T ''D
  let C₁:DiskCoordinates U 0:=frameDiskCoordinates Fd Fi hF0
  let P:ℂ→ℂ:=fun z=>T (lam*(C₁.ψ z)^d)
  have hC₁:C₁.φ=F:=rfl
  have hP0:P 0=T 0:=by simp[P,C₁.ψ0,zero_pow (by omega:d≠0)]
  let C₂:DiskCoordinates V (P 0):=frameDiskCoordinates Td Ti hP0.symm
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Fd Fi
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Td Ti
  let L:Frame d P:=⟨U,V,hUo,hVo,hComp,hStrict,C₁,C₂,lam,hlamN,fun z hz=>by
    change T (lam*(C₁.ψ (C₁.φ z))^d)=T (lam*z^d);rw[C₁.right _ hz]⟩
  have hDerF:=(hF.deriv (hf.mono fun _ hj=>hj.1) isOpen_ball).tendsto_at hD0
  have hDerT:=(hT.deriv (hg.mono fun _ hj=>hj.1) isOpen_ball).tendsto_at hD0
  have hDj:(deriv F 0)^d=lam*deriv T 0:=tendsto_nhds_unique (hDerF.pow _)
    ((hlam.mul hDerT).congr' (hJet.mono fun _ hj=>hj.symm))
  have hKcap:K⊆F ''closedBall (0:ℂ) r:=by
    intro x hx
    exact actual_compact_image_limit l hF Fd.continuousOn hr (hCore.mono fun j hj=>hj x hx) (hM x hx)
  have hKU:K⊆U:=hKcap.trans (image_mono (closedBall_subset_ball hr))
  have hAgree:EqOn P G (U∩O):=by
    rintro z ⟨⟨w,hw,rfl⟩,hwO⟩
    have hFwk:=hF.tendsto_at hw
    have hFwn:Tendsto (fun j=>f j w) l (𝓝[O] (F w)):=tendsto_nhdsWithin_iff.2 ⟨hFwk,hFwk.eventually (hO.mem_nhds hwO)⟩
    have hLeft:Tendsto (fun j=>H j (f j w)) l (𝓝 (G (F w))):=
      hConv.tendsto_comp (hG _ hwO) hwO hFwn
    have hlamw:lam*w^d∈D:=by
      change lam*w^d∈ball (0:ℂ) 1
      rw[mem_ball_zero_iff,norm_mul,hlamN,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega)
    have hRightArg:Tendsto (fun j=>ω j*w^d) l (𝓝[D] (lam*w^d)):=by
      have ht:=hlam.mul_const (w^d)
      exact tendsto_nhdsWithin_iff.2 ⟨ht,ht.eventually (isOpen_ball.mem_nhds hlamw)⟩
    have hRight:Tendsto (fun j=>g j (ω j*w^d)) l (𝓝 (T (lam*w^d))):=
      hT.tendsto_comp (Td.continuousOn _ hlamw) hlamw hRightArg
    have he:=tendsto_nhds_unique hLeft (hRight.congr' (hPower.mono fun j hj=>(hj w hw).symm))
    change T (lam*(C₁.ψ (F w))^d)=G (F w)
    rw[←hC₁,C₁.right _ hw]
    exact he.symm
  exact ⟨P,L,hF,hT,hlam,hDj,hKcap,hKU,hAgree⟩

end GeneralMultibrot.ActualPrimitiveRecoveredFrameLimit
