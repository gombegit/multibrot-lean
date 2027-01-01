/- Compact genuine normalized frames from the recovered analytic
returns, with a virtual moving compact core. The approximating
critical orbits need NOT be trapped. No connectedness assumption on
the original approximating polynomial fills occurs. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveryFrameLimitCore
public import GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import Mathlib.Topology.UniformSpace.UniformApproximation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.ActualPrimitiveRecoveryFrameLimitCore
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
set_option maxHeartbeats 4000000

structure RecoveryFrame (d:ℕ)(g:ℂ→ℂ) where
  U : Set ℂ
  V : Set ℂ
  Uopen:IsOpen U
  Vopen:IsOpen V
  compact:IsCompact (closure U)
  strict:closure U⊆V
  source:RecoveryDisk U 0
  target:RecoveryDisk V (g 0)
  ω:ℂ
  phase:‖ω‖=1
  power:∀w∈ball (0:ℂ) 1,g (source.φ w)=target.φ (ω*w^d)

def fill {d:ℕ}{g:ℂ→ℂ}(L:RecoveryFrame d g):Set ℂ:={z|∀j:ℕ,g^[j] z∈L.U}

lemma fill_sub_source {d:ℕ}{g:ℂ→ℂ}(L:RecoveryFrame d g):fill L⊆L.U:=fun z hz=>by simpa using hz 0

lemma frame_maps {d:ℕ}(hd:0<d){g:ℂ→ℂ}(L:RecoveryFrame d g):MapsTo g L.U L.V:=by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=L.source.φb.surjOn hz
  rw[L.power w hw]
  apply L.target.φb.mapsTo
  rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) hd.ne'

def recoveryFrameDisk {F:ℂ→ℂ}(Fd:DifferentiableOn ℂ F D)(Fi:InjOn F D)
    {a:ℂ}(ha:F 0=a):RecoveryDisk (F '' D) a:=by
  let h:=Function.invFunOn F D
  have hB:BijOn F D (F '' D):=Fi.bijOn_image
  have hd:DifferentiableOn ℂ h (F '' D):=Fd.invFunOn isOpen_ball Fi
  have hb:BijOn h (F '' D) D:=hB.symm hB.invOn_invFunOn.symm
  exact ⟨h,F,hd,Fd,hb,hB,hB.surjOn.rightInvOn_invFunOn,Fi.leftInvOn_invFunOn,
    by rw [←ha];exact Fi.leftInvOn_invFunOn (mem_ball_self one_pos),ha⟩

/-- An exact old analytic germ agrees on the open overlap with the
actual compact limiting frame, while the genuine virtual compact
set lies in a fixed inner source cap. The approximating return
maps may have escaping critical orbits. -/
theorem actual_recovered_jet_free_frame_limit {ι:Type*}(l:Ultrafilter ι)
    {d:ℕ}(hd:2≤d){f g:ι→ℂ→ℂ}{ω:ι→ℂ}{b B C ρ r:ℝ}
    (hb:0<b)(hρ:ρ<1)(hr:r<1)
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) D∧InjOn (f j) D∧
      ‖f j 0‖≤C∧b≤‖deriv (f j) 0‖∧‖deriv (f j) 0‖≤B)
    (hg:∀ᶠ j in l,DifferentiableOn ℂ (g j) D∧InjOn (g j) D∧
      ‖g j 0‖≤C∧b≤‖deriv (g j) 0‖∧‖deriv (g j) 0‖≤B)
    (hNest:∀ᶠ j in l,f j '' D⊆g j '' closedBall (0:ℂ) ρ)
    (hZero:∀ᶠ j in l,f j 0=0)
    (hPhase:∀ᶠ j in l,‖ω j‖=1)
    {H:ι→ℂ→ℂ}{G:ℂ→ℂ}{O K:Set ℂ}
    (hO:IsOpen O)(hG:ContinuousOn G O)
    (hConv:TendstoLocallyUniformlyOn H G l O)
    (hPower:∀ᶠ j in l,∀z∈D,H j (f j z)=g j (ω j*z^d))
    {M:ι→ℂ→ℂ}(hM:∀x∈K,Tendsto (fun j=>M j x) l (𝓝 x))
    (hCore:∀ᶠ j in l,∀x∈K,M j x∈f j ''closedBall (0:ℂ) r):
    ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
      TendstoLocallyUniformlyOn f L.source.φ l D∧
      TendstoLocallyUniformlyOn g L.target.φ l D∧
      Tendsto ω l (𝓝 L.ω)∧
      K⊆L.source.φ ''closedBall (0:ℂ) r∧K⊆L.U∧EqOn P G (L.U∩O):=by
  obtain ⟨F,T,Fd,Td,Fi,Ti,hF,hT,hCl,hComp,hStrict⟩:=actual_nested_frame_limit l hb hρ hf hg hNest
  have hD0:(0:ℂ)∈D:=mem_ball_self one_pos
  have hF0:F 0=0:=tendsto_nhds_unique (hF.tendsto_at hD0) (tendsto_const_nhds.congr' (hZero.mono fun _ hj=>hj.symm))
  obtain ⟨lam,hlam,hlamle⟩:=exists_lim (𝒰:=l) (u:=ω) (B:=1) (hPhase.mono fun _ hj=>hj.le)
  have hlamN:‖lam‖=1:=tendsto_nhds_unique hlam.norm (tendsto_const_nhds.congr' (hPhase.mono fun _ hj=>hj.symm))
  let U:=F ''D
  let V:=T ''D
  let C₁:RecoveryDisk U 0:=recoveryFrameDisk Fd Fi hF0
  let P:ℂ→ℂ:=fun z=>T (lam*(C₁.ψ z)^d)
  have hC₁:C₁.φ=F:=rfl
  have hP0:P 0=T 0:=by simp[P,C₁.ψ0,zero_pow (by omega:d≠0)]
  let C₂:RecoveryDisk V (P 0):=recoveryFrameDisk Td Ti hP0.symm
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Fd Fi
  have hVo:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball Td Ti
  let L:RecoveryFrame d P:=⟨U,V,hUo,hVo,hComp,hStrict,C₁,C₂,lam,hlamN,fun z hz=>by
    change T (lam*(C₁.ψ (C₁.φ z))^d)=T (lam*z^d);rw[C₁.right _ hz]⟩
  have hKcap:K⊆F ''closedBall (0:ℂ) r:=by
    intro x hx
    exact actual_compact_image_limit l hF Fd.continuousOn hr
      (hCore.mono fun j hj=>hj x hx) (hM x hx)
  have hKU:K⊆U:=hKcap.trans (image_mono (closedBall_subset_ball hr))
  have hAgree:EqOn P G (U∩O):=by
    rintro z ⟨⟨w,hw,rfl⟩,hwO⟩
    have hFwk:=hF.tendsto_at hw
    have hFwn:Tendsto (fun j=>f j w) l (𝓝[O] (F w)):=tendsto_nhdsWithin_iff.2 ⟨hFwk,hFwk.eventually (hO.mem_nhds hwO)⟩
    have hLeft:Tendsto (fun j=>H j (f j w)) l (𝓝 (G (F w))):=
      hConv.tendsto_comp (hG _ hwO) hwO hFwn
    have hLamW:lam*w^d∈D:=by
      change lam*w^d∈ball (0:ℂ) 1
      rw[mem_ball_zero_iff,norm_mul,hlamN,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega)
    have hRightArg:Tendsto (fun j=>ω j*w^d) l (𝓝[D] (lam*w^d)):=by
      have ht:=hlam.mul_const (w^d)
      exact tendsto_nhdsWithin_iff.2 ⟨ht,ht.eventually (isOpen_ball.mem_nhds hLamW)⟩
    have hRight:Tendsto (fun j=>g j (ω j*w^d)) l (𝓝 (T (lam*w^d))):=
      hT.tendsto_comp (Td.continuousOn _ hLamW) hLamW hRightArg
    have he:=tendsto_nhds_unique hLeft (hRight.congr' (hPower.mono fun j hj=>(hj w hw).symm))
    change T (lam*(C₁.ψ (F w))^d)=G (F w)
    rw[←hC₁,C₁.right _ hw]
    exact he.symm
  exact ⟨P,L,hF,hT,hlam,hKcap,hKU,hAgree⟩

end GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
