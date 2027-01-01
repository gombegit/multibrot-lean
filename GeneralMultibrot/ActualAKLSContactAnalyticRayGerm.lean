/- The analytic contour collars descend to *literal canonical
Böttcher germs* near each positive-height sufficiently low true ray.
This removes a separate quasiconformal interpolation of the open
ray edges from the outer physical comparison. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalDescendedMatches
public import GeneralMultibrot.ActualAKLSContactCoordinateBuild
public import GeneralMultibrot.RigidityExteriorNormalization

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
open GeneralMultibrot.ActualAKLSContactCoordinateBuild GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSReverseMultiplierQuotient
open GeneralMultibrot.ActualAKLSPhysicalDescendedMatches
namespace GeneralMultibrot.ActualAKLSContactAnalyticRayGerm
set_option maxHeartbeats 4500000

theorem actual_continuous_exp_lift_analytic {N G:ℂ→ℂ}{z:ℂ}
    (hN:ContinuousAt N z)(hNE:∀w,exp (N w)=G (exp w))
    (hG:AnalyticAt ℂ G (exp z)):AnalyticAt ℂ N z:=by
  obtain ⟨L,hL,_,_,hLleft,_⟩:=exists_local_inverse
    (show AnalyticAt ℂ exp (N z) by fun_prop) (hNE z) (hasDerivAt_exp (N z)) (exp_ne_zero _)
  have hGE:AnalyticAt ℂ (G∘exp) z:=hG.comp (show AnalyticAt ℂ exp z by fun_prop)
  have hLG:AnalyticAt ℂ (fun w=>L (G (exp w))) z:=hL.comp (f:=G∘exp) hGE
  apply hLG.congr
  filter_upwards [hN.tendsto.eventually hLleft] with w hw
  change L (exp (N w))=N w at hw
  rw [hNE w] at hw
  exact hw

theorem actual_reverse_quotient_analytic_at {F N G:ℂ→ℂ}{u v l w:ℂ}
    (hN:Continuous N)(hNE:∀z,exp (N z)=G (exp z))
    (hFE:∀z,F (exp z)=exp ((v/angularDeck)*N (angularDeck*z/u)))
    (hl:exp l=w)(hG:AnalyticAt ℂ G (quotient u l)):AnalyticAt ℂ F w:=by
  obtain ⟨L,hL,hL0,_,_,hLE⟩:=exists_local_inverse (show AnalyticAt ℂ exp l by fun_prop) hl
    (hasDerivAt_exp l) (exp_ne_zero l)
  have hNa:AnalyticAt ℂ N (angularDeck*l/u):=
    actual_continuous_exp_lift_analytic hN.continuousAt hNE hG
  have hH:AnalyticAt ℂ (fun z=>exp ((v/angularDeck)*N (angularDeck*L z/u))) w:=by
    have hAl:AnalyticAt ℂ (fun z=>angularDeck*L z/u) w:=by fun_prop
    have hn:AnalyticAt ℂ N (angularDeck*L w/u):=by rw [hL0];exact hNa
    have hComp:AnalyticAt ℂ (fun z=>N (angularDeck*L z/u)) w:=hn.comp (f:=fun z=>angularDeck*L z/u) hAl
    have hf:AnalyticAt ℂ (fun z=>(v/angularDeck)*N (angularDeck*L z/u)) w:=analyticAt_const.mul hComp
    exact (show AnalyticAt ℂ exp _ by fun_prop).comp hf
  apply hH.congr
  filter_upwards [hLE] with z hz
  rw [←hFE,hz]

lemma actual_contact_inverse_analytic {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}
    (C:ContactCoordinate d hd a x n){z:ℂ}(hz:z∈ball x C.R):
    AnalyticAt ℂ C.ψ.symm (C.ψ z):=by
  let U:=ball x C.R
  let V:=C.ψ '' U
  have hVo:IsOpen V:=C.ψ.isOpenMap _ isOpen_ball
  have hD:DifferentiableOn ℂ C.ψ.symm V:=by
    have hI:=C.ψd.invFunOn isOpen_ball C.ψ.injective.injOn
    apply hI.congr
    rintro w ⟨p,hp,rfl⟩
    rw [C.ψ.symm_apply_apply]
    exact (C.ψ.injective.injOn.leftInvOn_invFunOn hp).symm
  exact hD.analyticOnNhd hVo _ (mem_image_of_mem _ hz)

theorem actual_canonical_exterior_ray_germ {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b u:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hu:‖u‖=1)
    {H:ℂ→ℂ}{T t:ℝ}(ht:t<T)
    (hH:AnalyticAt ℂ H (realRayTime d hd a u n t))
    (hRay:∀s≤T,H (realRayTime d hd a u n s)=realRayTime d hd b u n s):
    H=ᶠ[𝓝 (realRayTime d hd a u n t)](fun z=>globalChi d hd b (globalPhi d hd a z)):=by
  let B:ℂ→ℂ:=fun z=>globalChi d hd b (globalPhi d hd a z)
  let R:=realRayTime d hd a u n
  have hOff(s:ℝ):R s∉filledJuliaSet d a:=ray_not_mem_filledJulia hd (globalChart d hd) ha hu (Real.exp_pos _)
  have hBo:AnalyticAt ℂ B (R t):=((actual_exterior_conjugacy d hd ha hb).2.1.analyticOnNhd
    (isClosed_filledJuliaSet hd a).isOpen_compl) _ (hOff t)
  have hFreq:∃ᶠ z in 𝓝[≠] (R t),H z=B z:=by
    have hC:=actual_realRayTime_continuous (n:=n) hd ha hu
    have hT:Tendsto R (𝓝[<]t) (𝓝[≠]R t):=tendsto_nhdsWithin_iff.2
      ⟨hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact fun e=>(ne_of_lt (show s<t from hs)) (actual_realRayTime_injective hd hn ha hu e)⟩
    have hEq:∀ᶠ s in 𝓝[<]t,H (R s)=B (R s):=by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have he:=hRay s ((show s<t from hs).trans ht).le
      rw [he]
      unfold B R realRayTime actualRay
      rw [ray_phi hd (globalChart d hd) ha hu (Real.exp_pos _)]
      rfl
    exact hT.frequently hEq.frequently
  exact (hH.frequently_eq_iff_eventually_eq hBo).1 hFreq

end GeneralMultibrot.ActualAKLSContactAnalyticRayGerm
