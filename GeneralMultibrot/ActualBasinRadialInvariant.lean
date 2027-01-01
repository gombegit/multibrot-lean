/- Two genuine closed Riemann charts with the same physical base
point yield literally the same physical radial path to any marked
boundary landing point. The change is an exact disk rotation. -/
module
public import GeneralMultibrot.ActualMotionCore106
public import GeneralMultibrot.UnboundedA2DiskAutomorphisms
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval Real
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

theorem actual_closed_chart_rotation {U:Set ℂ}{B D:ℂ→ℂ}
    (hB:JordanChart B)(hD:JordanChart D)
    (hBo:BijOn B (ball 0 1) U)(hDo:BijOn D (ball 0 1) U)
    (h0:B 0=D 0):
    ∃ ω:ℂ,‖ω‖=1∧∀ z∈closedBall (0:ℂ) 1,B z=D (ω*z):=by
  let g:=invFunOn D (ball (0:ℂ) 1)∘B
  let k:=invFunOn B (ball (0:ℂ) 1)∘D
  have hGi:DifferentiableOn ℂ (invFunOn D (ball (0:ℂ) 1)) U:=by
    rw [←hDo.image_eq];exact DifferentiableOn.invFunOn hD.diff isOpen_ball hDo.injOn
  have hKi:DifferentiableOn ℂ (invFunOn B (ball (0:ℂ) 1)) U:=by
    rw [←hBo.image_eq];exact DifferentiableOn.invFunOn hB.diff isOpen_ball hBo.injOn
  have hg:DifferentiableOn ℂ g (ball 0 1):=hGi.comp hB.diff hBo.mapsTo
  have hk:DifferentiableOn ℂ k (ball 0 1):=hKi.comp hD.diff hDo.mapsTo
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=hDo.surjOn.mapsTo_invFunOn.comp hBo.mapsTo
  have hkm:MapsTo k (ball 0 1) (ball 0 1):=hBo.surjOn.mapsTo_invFunOn.comp hDo.mapsTo
  have he (z:ℂ)(hz:z∈ball 0 1):D (g z)=B z:=hDo.surjOn.rightInvOn_invFunOn (hBo.mapsTo hz)
  have he' (z:ℂ)(hz:z∈ball 0 1):B (k z)=D z:=hBo.surjOn.rightInvOn_invFunOn (hDo.mapsTo hz)
  have hkg (z:ℂ)(hz:z∈ball 0 1):k (g z)=z:=hBo.injOn (hkm (hgm hz)) hz
    ((he' _ (hgm hz)).trans (he z hz))
  have hgk (z:ℂ)(hz:z∈ball 0 1):g (k z)=z:=hDo.injOn (hgm (hkm hz)) hz
    ((he _ (hkm hz)).trans (he' z hz))
  have hg0:g 0=0:=hDo.injOn (hgm (mem_ball_self one_pos)) (mem_ball_self one_pos)
    ((he 0 (mem_ball_self one_pos)).trans h0)
  have hAut:GeneralMultibrot.UnboundedA2.Aut g k:=⟨hg,hgm,hk,hkm,hkg,hgk⟩
  obtain ⟨ω,hω,hRot⟩:=hAut.formula
  have hLin (z:ℂ)(hz:z∈ball 0 1):g z=ω*z:=by simpa [hg0] using hRot z hz
  have hEq:EqOn B (fun z=>D (ω*z)) (ball 0 1):=fun z hz=>by change B z=D (ω*z);rw [←hLin z hz,he z hz]
  have hCont:ContinuousOn (fun z:ℂ=>D (ω*z)) (closedBall 0 1):=
    hD.cont.comp (by fun_prop) (fun z hz=>by rw [mem_closedBall_zero_iff,norm_mul,hω,one_mul];exact mem_closedBall_zero_iff.1 hz)
  exact ⟨ω,hω,hEq.of_subset_closure hB.cont hCont ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])⟩

theorem actual_same_center_radial_path {U:Set ℂ}{B D:ℂ→ℂ}
    (hB:JordanChart B)(hD:JordanChart D)
    (hBo:BijOn B (ball 0 1) U)(hDo:BijOn D (ball 0 1) U)
    (h0:B 0=D 0){u v:ℂ}(hu:‖u‖=1)(hv:‖v‖=1)(hLanding:B u=D v):
    ∀ t:unitInterval,
      hB.rad (q:=1/2) (by norm_num) (by norm_num) hu t =
        hD.rad (q:=1/2) (by norm_num) (by norm_num) hv t:=by
  obtain ⟨ω,hω,hEq⟩:=actual_closed_chart_rotation hB hD hBo hDo h0
  have huC:u∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hu.le
  have hvC:v∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hv.le
  have hωu:ω*u∈closedBall (0:ℂ) 1:=by rw [mem_closedBall_zero_iff,norm_mul,hω,hu,mul_one]
  have hUV:ω*u=v:=hD.inj hωu hvC ((hEq u huC).symm.trans hLanding)
  intro t
  change B (rd (1/2) u t)=D (rd (1/2) v t)
  rw [hEq _ (rd_mem (by norm_num) (by norm_num) hu t)]
  congr 1
  rw [←hUV]
  unfold rd
  ring

end GeneralMultibrot.ActualMotionQuasisymmetry
