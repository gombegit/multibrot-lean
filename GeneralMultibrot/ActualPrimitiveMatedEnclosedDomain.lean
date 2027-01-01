/- The mated contour encloses an actual whole compact sublevel,
not merely a tiny disk about the critical point. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedSmoothContour
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Contour.Winding.LocallyConstant
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open TauCeti TauCeti.Contour
open GeneralMultibrot.ActualPrimitiveMatedSmoothContour
namespace GeneralMultibrot.ActualPrimitiveMatedEnclosedDomain
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_smooth_enclosed_domain {U K:Set ℂ}{z₀:ℂ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hProper:U≠univ)
    (hK:IsCompact K)(hKU:K⊆U)(hz₀:z₀∈K):
    ∃γ:ℝ→ℂ,∃B:Set ℂ,ContDiff ℝ 1 γ∧γ 0=γ (2*Real.pi)∧
      IsOpen B∧K⊆B∧B⊆U∧
      (∀s:ℝ,γ s∈U\B∧γ s∉K)∧
      (∀z∈B,windingNumber γ 0 (2*Real.pi) z=1):=by
  obtain ⟨ψ,r,hr,hr1,h0,hψb,hψd,hContain,hDis⟩:=
    actual_smooth_enclosing_chart hU hUs hProper hK hKU hz₀
  let B:=ψ '' ball 0 r
  let γ:=ψ∘circleMap 0 r
  have hSmall:ball (0:ℂ) r⊆ball 0 1:=ball_subset_ball hr1.le
  have hBo:IsOpen B:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    isOpen_ball (hψd.mono hSmall) (hψb.injOn.mono hSmall)
  have hBU:B⊆U:=fun z hz=>by
    obtain ⟨x,hx,rfl⟩:=hz
    exact hψb.mapsTo (hSmall hx)
  have hS(s:ℝ):circleMap (0:ℂ) r s∈sphere 0 r:=by
    simpa[range_circleMap,abs_of_pos hr] using (mem_range_self s :
      circleMap (0:ℂ) r s∈range (circleMap 0 r))
  have hS1(s:ℝ):circleMap (0:ℂ) r s∈ball 0 1:=mem_ball_zero_iff.2
    (by rw[mem_sphere_zero_iff_norm.1 (hS s)];exact hr1)
  have hCD:ContDiff ℝ 1 γ:=by
    rw[←contDiffOn_univ]
    exact ((hψd.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ |>.comp
      (contDiff_circleMap _ _).contDiffOn (fun s _=>hS1 s)
  have hEnd:γ 0=γ (2*Real.pi):=
    congrArg ψ (by simpa[zero_add] using ((periodic_circleMap 0 r) 0).symm)
  have hAvoid(s:ℝ):γ s∉B:=by
    rintro ⟨w,hw,he⟩
    have he':w=circleMap 0 r s:=hψb.injOn (hSmall hw) (hS1 s) he
    rw[he',mem_ball_zero_iff,mem_sphere_zero_iff_norm.1 (hS s)] at hw
    exact (lt_irrefl _) hw
  have hOff:B⊆(γ '' uIcc 0 (2*Real.pi))ᶜ:=by
    intro z hz
    rintro ⟨s,hs,rfl⟩
    exact hAvoid s hz
  have hConn:IsPreconnected B:=
    (convex_ball (0:ℂ) r).isPreconnected.image ψ (hψd.continuousOn.mono hSmall)
  have hComp:B⊆connectedComponentIn ((γ '' uIcc 0 (2*Real.pi))ᶜ) z₀:=
    hConn.subset_connectedComponentIn (hContain hz₀) hOff
  have hWind:windingNumber γ 0 (2*Real.pi) z₀=1:=by
    rw[←h0]
    exact actual_enclosing_chart_winding hr hr1 hψd hψb.injOn
  refine ⟨γ,B,hCD,hEnd,hBo,hContain,hBU,?_,?_⟩
  · intro s
    exact ⟨⟨hψb.mapsTo (hS1 s),hAvoid s⟩,fun hs=>
      disjoint_left.1 hDis hs ⟨_,hS s,rfl⟩⟩
  · intro z hz
    exact ((TauCeti.IsPiecewiseC1On.of_contDiffOn hCD.contDiffOn).windingNumber_eq_of_mem_connectedComponentIn hEnd (hComp hz)).trans hWind
end GeneralMultibrot.ActualPrimitiveMatedEnclosedDomain
