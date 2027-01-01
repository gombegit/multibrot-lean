/- Smooth positive physical contour in a genuine mated Green
band. No regularity of a quasiconformal image of a round
equipotential is silently assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoettcherWinding
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import GeneralMultibrot.TauCeti.Analysis.Contour.Argument.Principle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical Interval
open TauCeti TauCeti.Contour
namespace GeneralMultibrot.ActualPrimitiveMatedSmoothContour
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_smooth_enclosing_chart {U K:Set ℂ}{z₀:ℂ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hProper:U≠univ)
    (hK:IsCompact K)(hKU:K⊆U)(hz₀:z₀∈K):
    ∃ψ:ℂ→ℂ, ∃r:ℝ, 0<r ∧ r<1 ∧ ψ 0=z₀ ∧
      BijOn ψ (ball 0 1) U ∧ DifferentiableOn ℂ ψ (ball 0 1) ∧
      K⊆ψ '' ball 0 r ∧ Disjoint K (ψ '' sphere 0 r) := by
  obtain ⟨f,hf,_⟩:=TauCeti.riemannMapping_normalized hU hUs hProper (hKU hz₀)
  let ψ:=Function.invFunOn f U
  have hL:LeftInvOn ψ f U:=hf.bijOn.injOn.leftInvOn_invFunOn
  have hR:RightInvOn ψ f (ball 0 1):=hf.bijOn.surjOn.rightInvOn_invFunOn
  have hψM:MapsTo ψ (ball 0 1) U:=by
    intro y hy
    obtain ⟨x,hx,he⟩:=hf.bijOn.surjOn hy
    rw[←he,hL hx]
    exact hx
  have hψB:BijOn ψ (ball 0 1) U:=⟨hψM,by
    intro x hx y hy hxy
    rw[←hR hx,←hR hy,hxy],by
    intro x hx
    exact ⟨f x,hf.bijOn.mapsTo hx,hL hx⟩⟩
  have hψd:=hf.differentiableOn.invFunOn hU hf.bijOn.injOn
  rw[hf.bijOn.image_eq] at hψd
  have h0:ψ 0=z₀:=by rw[←hf.map_base,hL (hKU hz₀)]
  obtain ⟨x,hx,hmax⟩:=hK.exists_isMaxOn ⟨z₀,hz₀⟩
    (hf.differentiableOn.continuousOn.norm.mono hKU)
  have hx1:‖f x‖<1:=mem_ball_zero_iff.1 (hf.bijOn.mapsTo (hKU hx))
  let r:ℝ:=(‖f x‖+1)/2
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r<1:=by dsimp[r];linarith
  have hContain:K⊆ψ '' ball 0 r:=by
    intro y hy
    refine ⟨f y,mem_ball_zero_iff.2 ?_,hL (hKU hy)⟩
    have h : ‖f y‖ ≤ ‖f x‖ := hmax hy
    dsimp[r]
    linarith
  refine ⟨ψ,r,hr,hr1,h0,hψB,hψd,hContain,disjoint_left.2 ?_⟩
  intro y hy hy'
  obtain ⟨a,ha,hea⟩:=hContain hy
  obtain ⟨b,hb,heb⟩:=hy'
  have ha1:a∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 ha).trans hr1)
  have hb1:b∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by rw[mem_sphere_zero_iff_norm.1 hb];exact hr1)
  have he:=hψB.injOn ha1 hb1 (hea.trans heb.symm)
  have hn:‖b‖<r:=by simpa only[←he] using mem_ball_zero_iff.1 ha
  exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hb).ge) hn

theorem actual_enclosing_chart_winding {ψ:ℂ→ℂ}{r:ℝ}(hr:0<r)(hr1:r<1)
    (hψ:DifferentiableOn ℂ ψ (ball 0 1))(hInj:InjOn ψ (ball 0 1)):
    windingNumber (ψ∘circleMap 0 r) 0 (2*Real.pi) (ψ 0)=1:=by
  have hSub:closedBall (0:ℂ) r⊆ball 0 1:=by
    intro w hw
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hr1)
  have hψA:=hψ.analyticOnNhd isOpen_ball
  have hz0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  have hAvoid:∀w∈sphere (0:ℂ) r,ψ w≠ψ 0:=by
    intro w hw he
    have hw1:w∈ball (0:ℂ) 1:=hSub (sphere_subset_closedBall hw)
    have e:=hInj hw1 hz0 he
    rw[e,mem_sphere_zero_iff_norm,norm_zero] at hw
    linarith
  have hIdx:=GeneralMultibrot.ActualPrimitiveBoettcherWinding.actual_exterior_circle_index
    hr isOpen_ball hψA (fun w hw=>hSub (sphere_subset_closedBall hw)) hAvoid
  let f:=fun w:ℂ=>ψ w-ψ 0
  have hfA:AnalyticOnNhd ℂ f (ball 0 1):=fun w hw=>(hψA w hw).sub analyticAt_const
  have hD:deriv f 0≠0:=by
    rw[show deriv f 0=deriv ψ 0 by
      exact ((hψA 0 hz0).differentiableAt.hasDerivAt.sub_const _).deriv]
    exact TauCeti.deriv_ne_zero_of_injOn hψ isOpen_ball hInj hz0
  have hOrd:meromorphicOrderAt f 0=(1:WithTop ℤ):=by
    rw[(hfA 0 hz0).meromorphicOrderAt_eq,
      (hfA 0 hz0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp[f]) hD]
    norm_num
  have hOnly:∀w∈closedBall (0:ℂ) r,meromorphicOrderAt f w≠0→w=0:=by
    intro w hw hn
    by_contra hne
    have hfne:f w≠0:=sub_ne_zero.2 (fun e=>hne (hInj (hSub hw) hz0 e))
    apply hn
    rw[(hfA w (hSub hw)).meromorphicOrderAt_eq,
      (hfA w (hSub hw)).analyticOrderAt_eq_zero.2 hfne]
    rfl
  have hArg:=TauCeti.Contour.argumentPrinciple_local (f:=f) (n:=1) hr
    (fun w hw=>(hfA w (hSub hw)).meromorphicAt) hOnly hOrd
  have hIntegrand:EqOn (fun w:ℂ=>deriv ψ w/(ψ w-ψ 0)) (logDeriv f) (sphere 0 r):=by
    intro w hw
    have hfd:deriv f w=deriv ψ w:=
      ((hψA w (hSub (sphere_subset_closedBall hw))).differentiableAt.hasDerivAt.sub_const _).deriv
    change deriv ψ w / (ψ w - ψ 0) = deriv f w / f w
    rw [hfd]
  rw[hIdx,circleIntegral.integral_congr hr.le hIntegrand,hArg]
  have hπ:(Real.pi:ℂ)≠0:=ofReal_ne_zero.2 Real.pi_ne_zero
  simp only[Int.cast_one,mul_one]
  exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero)

/-- Set-theoretic source contour in the open support-free band.
The compact lower sublevel and genuine Jordan upper sublevel
are inputs; neither the contour nor its winding is an input. -/
theorem actual_mated_gap_contour {t:ℂ→ℝ}{z₀:ℂ}{l u:ℝ}
    (ht:Continuous t)(hK:IsCompact {z|t z≤l})(hlu:l<u)
    (hU:IsSimplyConnected {z|t z<u})(hProper:{z|t z<u}≠univ)
    (hz₀:t z₀≤l):
    ∃γ:ℝ→ℂ, ContDiff ℝ 1 γ ∧
      γ 0=γ (2*Real.pi) ∧
      (∀s:ℝ,l<t (γ s)∧t (γ s)<u) ∧
      windingNumber γ 0 (2*Real.pi) z₀=1:=by
  obtain ⟨ψ,r,hr,hr1,h0,hψB,hψd,hContain,hSep⟩:=
    actual_smooth_enclosing_chart (isOpen_lt ht continuous_const) hU hProper hK
      (fun z hz=>lt_of_le_of_lt hz hlu) hz₀
  let γ:=ψ∘circleMap 0 r
  have hS(s:ℝ):circleMap (0:ℂ) r s∈sphere 0 r:=by
    simpa[range_circleMap,abs_of_pos hr] using (mem_range_self s :
      circleMap (0:ℂ) r s∈range (circleMap 0 r))
  have hS1(s:ℝ):circleMap (0:ℂ) r s∈ball 0 1:=mem_ball_zero_iff.2
    (by rw[mem_sphere_zero_iff_norm.1 (hS s)];exact hr1)
  have hγcd:ContDiff ℝ 1 γ:=by
    rw[←contDiffOn_univ]
    exact (((hψd.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).restrict_scalars ℝ).comp
      (contDiff_circleMap _ _).contDiffOn (fun s _=>hS1 s)
  refine ⟨γ,hγcd,?_,?_,?_⟩
  · exact congrArg ψ (by simpa[zero_add] using ((periodic_circleMap 0 r) 0).symm)
  · intro s
    exact ⟨lt_of_not_ge (fun hh=>disjoint_left.1 hSep hh ⟨_,hS s,rfl⟩),
      hψB.mapsTo (hS1 s)⟩
  · rw[←h0]
    exact actual_enclosing_chart_winding hr hr1 hψd hψB.injOn
end GeneralMultibrot.ActualPrimitiveMatedSmoothContour
