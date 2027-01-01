/- Uniform genuine global QC extension of the recentered target
chart on a fixed compact subdisk, using the checked local tube
extension. No global extension of the full Riemann map is asserted. -/
module
public import GeneralMultibrot.ActualGRFixedChartMotion
public import GeneralMultibrot.ActualUniformGRDiskExtension
public import GeneralMultibrot.ActualUniformGRPrincipal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.CriticalValueBlaschkeMotion
open GeneralMultibrot.ActualUniformGRDiskExtension GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualUniformGRPrincipal
namespace GeneralMultibrot.ActualGRTargetChartGlobal
set_option maxHeartbeats 1800000

def adjustedPhysicalEmbedding {V:Set ℂ}{b:ℂ}(D:DiskCoordinates V b)(t:ℝ)(a z:ℂ):ℂ:=
  D.φ (m (-a) ((t:ℂ)*z))

/-- Reference-target coordinate recentering is analytic in z, jointly
continuous at a=0, and uniformly C¹ close on every compact subdisk. -/
theorem actual_target_chart_motion_uniform {V:Set ℂ}{b:ℂ}(D:DiskCoordinates V b)
    {t r r₁ ε:ℝ}(ht:0<t)(hr:1<r)(htr:t*r<1)(hr₁:r₁∈Ioo (1:ℝ) r)(hε:0<ε):
    ∀ᶠ a:ℂ in 𝓝 0, ‖a‖<1 ∧
      DifferentiableOn ℂ (adjustedPhysicalEmbedding D t a) (ball 0 r) ∧
      ∀ z∈closedBall (0:ℂ) r₁,
        ‖adjustedPhysicalEmbedding D t a z-D.φ ((t:ℂ)*z)‖≤ε ∧
        ‖deriv (adjustedPhysicalEmbedding D t a) z-deriv (fun w=>D.φ ((t:ℂ)*w)) z‖≤ε:=by
  let f:ℂ→ℂ:=fun z=>D.φ ((t:ℂ)*z)
  let B:ℝ:=(r-r₁)/2
  have hB:0<B:=by dsimp[B];linarith[hr₁.2]
  let η:=min ε (ε*B)
  have hη:0<η:=lt_min hε (mul_pos hε hB)
  have hs:MapsTo (fun z:ℂ=>(t:ℂ)*z) (closedBall 0 r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) ht.le).trans_lt htr
  have hfd:DifferentiableOn ℂ f (ball 0 r):=D.φd.comp
    ((differentiableOn_const (t:ℂ)).mul differentiableOn_id) (fun z hz=>hs (ball_subset_closedBall hz))
  have hU:∀ᶠ a:ℂ in 𝓝 0,∀ z∈closedBall (0:ℂ) r,‖adjustedPhysicalEmbedding D t a z-f z‖<η:=by
    apply (isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually
    intro z hz
    have hZ : ContinuousAt (fun p:ℂ × ℂ => (t:ℂ)*p.2) (0,z):=by fun_prop
    have hA : ContinuousAt (fun p:ℂ × ℂ => -p.1) (0,z):=by fun_prop
    have hM := m_continuousAt hA hZ (by simp) (mem_ball_zero_iff.1 (hs hz))
    have hM0 : m (-(0:ℂ)) ((t:ℂ)*z)=(t:ℂ)*z:=by simp[m]
    have hAt:ContinuousAt D.φ (m (-(0:ℂ)) ((t:ℂ)*z)):=
      D.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds (by rw [hM0]; exact hs hz))
    have hMov : ContinuousAt (fun p:ℂ × ℂ=>adjustedPhysicalEmbedding D t p.1 p.2) (0,z):=
      ContinuousAt.comp (g:=D.φ) (f:=fun p:ℂ × ℂ=>m (-p.1) ((t:ℂ)*p.2)) hAt hM
    have hFix : ContinuousAt (fun p:ℂ × ℂ=>f p.2) (0,z):=
      ContinuousAt.comp (g:=f) (f:=Prod.snd)
        (D.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hs hz)) |>.comp
          ((continuous_const.mul continuous_id).continuousAt)) continuous_snd.continuousAt
    have hNorm : ContinuousAt (fun p:ℂ × ℂ=>‖adjustedPhysicalEmbedding D t p.1 p.2-f p.2‖) (0,z):=(hMov.sub hFix).norm
    have hZero : ‖adjustedPhysicalEmbedding D t 0 z-f z‖=0:=by unfold adjustedPhysicalEmbedding f;rw [hM0,sub_self,norm_zero]
    exact hNorm.eventually (Iio_mem_nhds (show ‖adjustedPhysicalEmbedding D t 0 z-f z‖<η by rwa [hZero]))
  filter_upwards [hU,ball_mem_nhds (0:ℂ) one_pos] with a hUa ha
  have ha' : ‖a‖<1:=mem_ball_zero_iff.1 ha
  have hna : ‖-a‖<1:=by simpa using ha'
  have hd : DifferentiableOn ℂ (adjustedPhysicalEmbedding D t a) (ball 0 r):=
    D.φd.comp ((m_holo hna).comp ((differentiableOn_const (t:ℂ)).mul differentiableOn_id)
      (fun z hz=>hs (ball_subset_closedBall hz))) (fun z hz=>m_maps hna (hs (ball_subset_closedBall hz)))
  refine ⟨ha',hd,?_⟩
  intro z hz
  have hzR:z∈ball (0:ℂ) r:=closedBall_subset_ball hr₁.2 hz
  have hSub:closedBall z B⊆ball (0:ℂ) r:=by
    intro w hw
    have h1:=norm_add_le (w-z) z
    rw [sub_add_cancel] at h1
    have hw':‖w-z‖≤B:=mem_closedBall_iff_norm.1 hw
    have hz':‖z‖≤r₁:=mem_closedBall_zero_iff.1 hz
    rw [mem_ball_zero_iff];dsimp[B] at *;linarith[hr₁.2]
  have hD:DiffContOnCl ℂ (fun w=>adjustedPhysicalEmbedding D t a w-f w) (ball z B):=
    ((hd.sub hfd).mono (by rw [closure_ball _ hB.ne'];exact hSub)).diffContOnCl
  have hh:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (R:=B) (C:=η) hB hD
    (fun w hw=>(hUa w (ball_subset_closedBall (hSub (sphere_subset_closedBall hw)))).le)
  change ‖deriv (adjustedPhysicalEmbedding D t a-f) z‖≤η/B at hh
  rw [((hd.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt.sub
    (hfd.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt).deriv] at hh
  exact ⟨(hUa z (closedBall_subset_closedBall hr₁.2.le hz)).le.trans (min_le_left _ _),
    hh.trans ((div_le_iff₀ hB).2 (min_le_right _ _))⟩

/-- For all sufficiently small chart-center rotations, the true
recentered inverse chart extends to a uniform QC global homeomorphism
on a prescribed smaller normalized disk of radius t. -/
theorem actual_uniform_global_target_inverse {V:Set ℂ}{b:ℂ}(D:DiskCoordinates V b)
    (hVb:Bornology.IsBounded V)
    {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    ∃ Δ≥1,∀ᶠ a:ℂ in 𝓝 0,
      ‖a‖<1 ∧ ∃ H:ℂ≃ₜℂ,∃ bH:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic H bH ∧ bH.K≤Δ ∧
        ∀ z∈closedBall (0:ℂ) t,H z=D.φ (m (-a) z):=by
  let r:ℝ:=(1/t+1)/2
  have hr:1<r:=by
    have h:1<1/t:=(lt_div_iff₀ ht.1).2 (by simpa only [one_mul] using ht.2)
    dsimp[r];linarith
  have htr:t*r<1:=by
    dsimp[r]
    rw [show t*((1/t+1)/2)=(1+t)/2 by field_simp [ht.1.ne'] <;> ring]
    linarith[ht.2]
  let f:ℂ→ℂ:=fun z=>D.φ ((t:ℂ)*z)
  have hs:MapsTo (fun z:ℂ=>(t:ℂ)*z) (ball 0 r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) ht.1).trans htr
  have hfd:DifferentiableOn ℂ f (ball 0 r):=D.φd.comp
    ((differentiableOn_const (t:ℂ)).mul differentiableOn_id) hs
  have hfi:InjOn f (ball 0 r):=by
    intro x hx y hy he
    exact mul_left_cancel₀ (by exact_mod_cast ht.1.ne') (D.φb.injOn (hs hx) (hs hy) he)
  obtain ⟨M,hM⟩:=isBounded_iff_forall_norm_le.1 hVb
  let ρ:ℝ:=max 1 (M+1)
  let c:ℝ:=ρ/2
  have hρ:0<ρ:=zero_lt_one.trans_le (le_max_left _ _)
  have hc:0<c:=by dsimp[c];positivity
  have hcρ:c<ρ:=by dsimp[c];linarith
  have hfm:MapsTo f (ball 0 r) (ball 0 ρ):=by
    intro z hz
    rw [mem_ball_zero_iff]
    exact (hM _ (D.φb.mapsTo (hs hz))).trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
  obtain ⟨r₁,hr₁,ε,hε,Δ,hΔ,hTube⟩:=actual_local_uniform_analytic_disk_tubing hr hc hcρ hfd hfi hfm
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [actual_target_chart_motion_uniform D ht.1 hr htr hr₁ hε] with a ha
  obtain ⟨ha,haD,hC⟩:=ha
  obtain ⟨Ω,bΩ,hΩ,hK,hΩI,hΩO⟩:=hTube (adjustedPhysicalEmbedding D t a) haD hC
  let G:=hΩ.1.1.homeomorph Ω
  have hG:(⇑G:ℂ→ℂ)=Ω:=funext (fun z=>IsHomeomorph.homeomorph_apply _ _ _)
  have hGc:NoWanderingDomains.IsQCAnalytic G bΩ:=by rwa [hG]
  let α:ℂ:=((c/t:ℝ):ℂ)
  have hα:α≠0:=by dsimp [α];exact_mod_cast (div_pos hc ht.1).ne'
  let I:=Homeomorph.mulLeft₀ α hα
  obtain ⟨bI,hI,hIK⟩:=actual_affine_K_one hα 0
  have hIQ:NoWanderingDomains.IsQCAnalytic I bI:=by simpa [I] using hI
  let H:=I.trans G
  obtain ⟨bH,hH,hHK⟩:=actual_qc_comp_bound hGc hIQ
  have hH':NoWanderingDomains.IsQCAnalytic H bH:=hH
  refine ⟨ha,H,bH,hH',?_,?_⟩
  · rw [hIK,mul_one] at hHK
    exact hHK.trans hK
  · intro z hz
    have hzI:‖α*z‖≤c:=by
      rw [norm_mul,show ‖α‖=c/t by dsimp[α];rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg hc.le ht.1.le)]]
      calc _≤(c/t)*t := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (div_nonneg hc.le ht.1.le)
        _=c:=by field_simp [ht.1.ne']
    change G (α*z)=_
    rw [hG,hΩI _ hzI]
    unfold adjustedPhysicalEmbedding
    have he:(t:ℂ)*(α*z/(c:ℂ))=z:=by
      dsimp [α]
      push_cast
      field_simp [show (t:ℂ)≠0 by exact_mod_cast ht.1.ne',show (c:ℂ)≠0 by exact_mod_cast hc.ne']
    rw [he]
end GeneralMultibrot.ActualGRTargetChartGlobal
