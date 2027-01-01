/- Genuine locally uniform tubing of analytic disks by fixed physical
ambient correction. Only the reference disk is initially straightened.
Every sufficiently small C¹ analytic motion is extended with a common
QC bound, without a moving Riemann-annulus uniformization assumption. -/
module
public import GeneralMultibrot.ActualUniformGRTubingQC
public import GeneralMultibrot.ActualReturnAnalyticCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualAnalyticDiskQCExtension
namespace GeneralMultibrot.ActualUniformGRDiskExtension
set_option maxHeartbeats 1700000

/-- One fixed holomorphic disk embedding admits an actual uniform QC
extension for every C¹-close analytic disk, with the exact boundary
normalization and unchanged exterior. The neighborhood is measured on
a strictly larger disk, not just at individual points of its boundary. -/
theorem actual_local_uniform_analytic_disk_tubing {m₀:ℂ→ℂ} {r ρ c:ℝ}
    (hr:1<r)(hc:0<c)(hcρ:c<ρ)
    (hm₀:DifferentiableOn ℂ m₀ (ball (0:ℂ) r)) (hi₀:InjOn m₀ (ball (0:ℂ) r))
    (hmap:MapsTo m₀ (ball (0:ℂ) r) (ball 0 ρ)):
    ∃ r₁∈Ioo (1:ℝ) r,∃ ε>0,∃ Δ≥1,∀ m:ℂ→ℂ,
      DifferentiableOn ℂ m (ball (0:ℂ) r)→
      (∀w∈closedBall (0:ℂ) r₁, ‖m w-m₀ w‖≤ε ∧ ‖deriv m w-deriv m₀ w‖≤ε)→
      ∃ Ω:ℂ→ℂ,∃ b:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Ω b ∧ b.K≤Δ ∧
        (∀z:ℂ,‖z‖≤c→Ω z=m (z/(c:ℂ))) ∧
        (∀z:ℂ,ρ≤‖z‖→Ω z=z):=by
  let r₁:ℝ:=(1+r)/2
  have hr₁:r₁∈Ioo (1:ℝ) r:=by dsimp [r₁];constructor <;> linarith
  have hr₁pos:0<r₁:=by linarith[hr₁.1]
  let U:Set ℂ:=m₀ '' ball 0 r
  let V:Set ℂ:=m₀ '' ball 0 r₁
  let K:Set ℂ:=m₀ '' closedBall 0 1
  have hSub:closedBall (0:ℂ) r₁⊆ball 0 r:=closedBall_subset_ball hr₁.2
  have hU:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hm₀ hi₀
  have hV:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hm₀.mono (ball_subset_ball hr₁.2.le)) (hi₀.mono (ball_subset_ball hr₁.2.le))
  have hVcl:closure V=m₀ '' closedBall 0 r₁:=by
    have he:=TauCeti.image_closure_eq_closure_image (F:=m₀) (U:=ball (0:ℂ) r₁) isBounded_ball
      (by rw [closure_ball _ hr₁pos.ne'];exact hm₀.continuousOn.mono hSub) (fun _ _=>rfl)
    rw [closure_ball _ hr₁pos.ne'] at he
    exact he.symm
  have hVcomp:IsCompact (closure V):=by
    rw [hVcl]
    exact (isCompact_closedBall _ _).image_of_continuousOn (hm₀.continuousOn.mono hSub)
  have hVU:closure V⊆U:=by rw [hVcl];exact image_mono hSub
  have hKV:K⊆V:=image_mono (closedBall_subset_ball hr₁.1)
  have hK:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn
    (hm₀.continuousOn.mono (closedBall_subset_ball hr))
  have hVρ:closure V⊆ball 0 ρ:=hVU.trans (image_subset_iff.2 hmap)
  obtain ⟨δ,hδ,hPatch⟩:=actual_uniform_cutoff_patch hU hV hVcomp hVU hK hKV
  obtain ⟨Ω₀,b₀,hΩ₀,hΩL,hΩO⟩:=actual_qc_analytic_disk_extension hr hc hcρ hm₀ hi₀ hmap
  let ψ:ℂ→ℂ:=invFunOn m₀ (ball 0 r)
  have hψd:DifferentiableOn ℂ ψ U:=DifferentiableOn.invFunOn hm₀ isOpen_ball hi₀
  have hψMap:MapsTo ψ U (ball 0 r):=fun z hz=>invFunOn_mem hz
  have hψleft:∀w∈ball (0:ℂ) r,ψ (m₀ w)=w:=hi₀.leftInvOn_invFunOn
  have hψcl:MapsTo ψ (closure V) (closedBall 0 r₁):=by
    rw [hVcl]
    rintro _ ⟨w,hw,rfl⟩
    rw [hψleft w (hSub hw)];exact hw
  have hψDc:ContinuousOn (fun z=>‖deriv ψ z‖) (closure V):=
    ((hψd.deriv hU).continuousOn.norm).mono hVU
  obtain ⟨C,hC⟩:= (hVcomp.image_of_continuousOn hψDc).bddAbove
  let C₁:=max C 0
  have hC₁:0≤C₁:=le_max_right _ _
  have hD(z:ℂ)(hz:z∈closure V):‖deriv ψ z‖≤C₁:=(hC (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  let ε:ℝ:=δ/(1+C₁)
  have hε:0<ε:=by dsimp [ε];positivity
  have hεle:ε≤δ:=by
    dsimp [ε];apply div_le_self hδ.le;linarith
  have hεC:ε*C₁≤δ:=by
    dsimp [ε]
    have hp:0<1+C₁:=by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith
  refine ⟨r₁,hr₁,ε,hε,2*b₀.K,by nlinarith[b₀.one_le_K],?_⟩
  intro m hm hClose
  let a:ℂ→ℂ:=fun z=>(m-m₀) (ψ z)
  have had:DifferentiableOn ℂ a U:= (hm.sub hm₀).comp hψd hψMap
  have hSmall(z:ℂ)(hz:z∈closure V):‖a z‖≤δ∧‖fderiv ℝ a z‖≤δ:=by
    have hzU:=hVU hz
    have hψz:=hψcl hz
    have h1:=hClose (ψ z) hψz
    refine ⟨h1.1.trans hεle,?_⟩
    have hma:=((hm.differentiableAt (isOpen_ball.mem_nhds (hSub hψz))).hasDerivAt.sub
      (hm₀.differentiableAt (isOpen_ball.mem_nhds (hSub hψz))).hasDerivAt).comp z
      ((hψd.differentiableAt (hU.mem_nhds hzU)).hasDerivAt)
    have hd:HasDerivAt a ((deriv m (ψ z)-deriv m₀ (ψ z))*deriv ψ z) z:=hma
    rw [hd.hasFDerivAt.restrictScalars ℝ |>.fderiv,ContinuousLinearMap.norm_restrictScalars,
      ←hd.hasFDerivAt.fderiv,←norm_deriv_eq_norm_fderiv,hd.deriv,norm_mul]
    exact (mul_le_mul h1.2 (hD z hz) (norm_nonneg _) hε.le).trans hεC
  obtain ⟨g,hg,hgK,hgOut,hgD⟩:=hPatch a had hSmall
  obtain ⟨bg,hgQC,hgK2⟩:=actual_small_ambient_correction hg hgD
  let Ω:ℂ→ℂ:=(fun z=>z+g z)∘Ω₀
  obtain ⟨b,hΩ,hbK⟩:=actual_qc_comp_bound hgQC hΩ₀
  refine ⟨Ω,b,hΩ,hbK.trans (mul_le_mul_of_nonneg_right hgK2 (by linarith[b₀.one_le_K])),?_,?_⟩
  · intro z hz
    have hz1:z/(c:ℂ)∈closedBall (0:ℂ) 1:=by
      rw [mem_closedBall_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hc.le,div_le_one hc]
      exact hz
    have hwK:m₀ (z/(c:ℂ))∈K:=mem_image_of_mem _ hz1
    change Ω₀ z+g (Ω₀ z)=_
    rw [hΩL z hz,hgK _ hwK]
    change m₀ (z/(c:ℂ))+(m-m₀) (ψ (m₀ (z/(c:ℂ))))=_
    rw [hψleft _ (closedBall_subset_ball hr hz1)]
    simp only [Pi.sub_apply];ring
  · intro z hz
    have hNot:z∉closure V:=fun h=>not_lt_of_ge hz (mem_ball_zero_iff.1 (hVρ h))
    change Ω₀ z+g (Ω₀ z)=z
    rw [hΩO z hz,hgOut z hNot,add_zero]
end GeneralMultibrot.ActualUniformGRDiskExtension
