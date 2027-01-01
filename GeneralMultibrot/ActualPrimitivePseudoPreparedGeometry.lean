/- The literal corrected finite horizon has actual real nondegenerate
QR derivatives on the target regular complement. Its fixed round
ambient has a genuine smooth full boundary and all inverse levels
remain in the same ambient when the one-step inclusion holds. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_iterate_preimage_stays {F:ℂ→ℂ}{U:Set ℂ}(hPre:F⁻¹'U⊆U)(n:ℕ):
    F^[n] ⁻¹' U⊆U:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[iterate_succ,preimage_comp];exact (preimage_mono ih).trans hPre

theorem actual_regular_target_no_critical_visit {F:ℂ→ℂ}{n:ℕ}{z:ℂ}
    (hz:F^[n] z∉actualPseudoValues F n):∀i<n,F^[i] z≠0:=by
  intro i hi he
  apply hz
  refine ⟨n-i,⟨by omega,by omega⟩,?_⟩
  change F^[n-i] 0=F^[n] z
  rw[←he,←iterate_add_apply,show n-i+i=n by omega]

theorem actual_pseudo_target_regular_horizon {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hφ0:φ 0=0)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
    (L n:ℕ)(hn:n≤L*p):
    let F:=criticalIter d c∘φ
    ContDiff ℝ 1 (F^[n])∧
      ∀z:ℂ,F^[n] z∉actualPseudoValues F n→∃E:ℂ≃L[ℝ]ℂ,
        HasFDerivAt (F^[n]) (E:ℂ→L[ℝ]ℂ) z∧QR (((1+e)^2/(1-2*e))^L) (E:ℂ→L[ℝ]ℂ):=by
  dsimp
  obtain ⟨hF,hD⟩:=actual_pseudo_smooth_horizon_derivatives hd hp D hC hCE hq hφ hφ0 hOff he he2 hSmall L n hn
  exact ⟨hF,fun z hz=>hD z (actual_regular_target_no_critical_visit hz)⟩

def roundTrace (R:ℝ)(t:ℝ):ℂ:=circleMap 0 R (2*Real.pi*t)

theorem actual_round_host_trace {R:ℝ}(hR:0<R):
    interior (closure (ball (0:ℂ) R))=ball 0 R∧
    (∀t,DifferentiableAt ℝ (roundTrace R) t)∧
    (∀t,roundTrace R t∈frontier (ball (0:ℂ) R))∧
    roundTrace R '' Icc 0 1=frontier (ball (0:ℂ) R):=by
  have hPos:0<2*Real.pi:=Real.two_pi_pos
  have hM( t:ℝ):roundTrace R t∈sphere (0:ℂ) R:=by
    have hh:roundTrace R t∈range (circleMap 0 R):=⟨2*Real.pi*t,rfl⟩
    rw[range_circleMap,abs_of_pos hR] at hh
    exact hh
  refine ⟨by rw[closure_ball _ hR.ne',interior_closedBall _ hR.ne'],?_,?_,?_⟩
  · intro t
    exact (hasDerivAt_circleMap (0:ℂ) R (2*Real.pi*t)).differentiableAt.comp t (by fun_prop:DifferentiableAt ℝ (fun u:ℝ=>2*Real.pi*u) t)
  · intro t
    rw[frontier_ball _ hR.ne']
    exact hM t
  · have hI:(fun t:ℝ=>2*Real.pi*t) '' Icc 0 1=Icc 0 (2*Real.pi):=by
      ext x;constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨mul_nonneg hPos.le ht.1,by nlinarith[ht.2]⟩
      · intro hx
        refine ⟨x/(2*Real.pi),⟨div_nonneg hx.1 hPos.le,(div_le_one hPos).2 hx.2⟩,?_⟩
        field_simp [hPos.ne']
    change (circleMap 0 R∘(fun t:ℝ=>2*Real.pi*t)) '' Icc 0 1=frontier (ball (0:ℂ) R)
    have hEq:(circleMap 0 R∘(fun t:ℝ=>2*Real.pi*t)) '' Icc 0 1=circleMap 0 R '' ((fun t:ℝ=>2*Real.pi*t) '' Icc 0 1):=by
      ext z;constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨2*Real.pi*t,⟨t,ht,rfl⟩,rfl⟩
      · rintro ⟨u,⟨t,ht,rfl⟩,rfl⟩;exact ⟨t,ht,rfl⟩
    rw[hEq,hI,show Icc (0:ℝ) (2*Real.pi)=Icc 0 (0+2*Real.pi) by simp,
      (periodic_circleMap 0 R).image_Icc Real.two_pi_pos,range_circleMap,abs_of_pos hR,frontier_ball _ hR.ne']
end GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
