/- Same actual fixed mated reference Q and principal family F.
The moving Cauchy boundary values are literally F(p)∘Q∘γ,
and the interior return is literally D(p)∘Q∘D(p)⁻¹.
SOURCE ONLY. -/
module
public import GeneralMultibrot.TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
public import GeneralMultibrot.ActualPrimitiveMatedGapPhysicalContour
public import GeneralMultibrot.ActualPrimitiveMovingWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical Interval
open TauCeti TauCeti.Contour
open GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
open GeneralMultibrot.ActualPrimitiveMovingWinding
namespace GeneralMultibrot.ActualPrimitiveUniformContourRecovery
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_reference_contour_recovery_on_prescribed_ball
    {V L:Set ℂ} (hV:IsOpen V)(hVs:IsSimplyConnected V)
    {Q:ℂ→ℂ}(hQ:DifferentiableOn ℂ Q V)
    {γ:ℝ→ℂ}(hγ:ContDiff ℝ 1 γ)(hEnd:γ 0=γ (2*Real.pi))
    (hTrace:∀s∈Icc 0 (2*Real.pi),γ s∈V∩L∧Q (γ s)∈L)
    {W:Set ℂ}(hW:IsOpen W)(hWK:IsCompact (closure W))
    (hWne:W.Nonempty)(hzOff:∀s∈Icc 0 (2*Real.pi),∀z∈closure W,γ s≠z)
    (hWind:∀z∈W,windingNumber γ 0 (2*Real.pi) z=1)
    {A:Set E}(hA:IsOpen A)
    (F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2) (A×ˢL))
    (hD:∀p∈A,(⇑(D p):ℂ→ℂ)=F p)
    (hLeash:∀p∈A,∀t∈uIcc 0 (2*Real.pi),∀z∈W,
      dist (F p (γ t)) (γ t)<dist (γ t) z)
    (hG:∀p∈A,DifferentiableOn ℂ ((D p)∘Q∘(D p).symm) ((D p) '' V)):
    AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1 (Q ((D q.1).symm q.2))) (A×ˢW):=by
  let T:=2*Real.pi
  have hT:0≤T:=by dsimp[T];positivity
  let O:=V∩L∩Q⁻¹'L
  let AA(q:E × ℂ):ℂ:=F q.1 q.2
  let BB(q:E × ℂ):ℂ:=F q.1 (Q q.2)
  have hOγ(s:ℝ)(hs:s∈Icc 0 T):γ s∈O:=⟨(hTrace s hs).1,(hTrace s hs).2⟩
  have hAA:AnalyticOnNhd ℂ AA (A×ˢO):=fun q hq=>hF q ⟨hq.1,hq.2.1.2⟩
  have hBB:AnalyticOnNhd ℂ BB (A×ˢO):=by
    intro q hq
    have hQq:AnalyticAt ℂ Q q.2:=hQ.analyticOnNhd hV q.2 hq.2.1.1
    exact (hF (q.1,Q q.2) ⟨hq.1,hq.2.2⟩).comp_of_eq
      (analyticAt_fst.prod (hQq.comp analyticAt_snd)) rfl
  have hCD(p:E)(hp:p∈A):ContDiffOn ℝ 1 (fun s=>AA (p,γ s)) (Icc 0 T):=by
    have hAp:ContDiffOn ℝ 1 (fun z:ℂ=>AA (p,z)) O:=by
      intro z hz
      have hAt : AnalyticAt ℂ (fun x:ℂ=>AA (p,x)) z :=
        (hAA (p,z) ⟨hp,hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      exact ((hAt.contDiffAt : ContDiffAt ℂ 1 _ _).restrict_scalars ℝ).contDiffWithinAt
    exact hAp.comp hγ.contDiffOn (fun s hs=>hOγ s hs)
  have hP(p:E)(hp:p∈A):IsPiecewiseC1On (fun s=>AA (p,γ s)) 0 T:=
    .of_contDiffOn (by simpa only [uIcc_of_le hT] using hCD p hp)
  have hAll(p:E)(hp:p∈A)(z:ℂ)(hz:z∈W):
      windingNumber (fun t=>AA (p,γ t)) 0 T z=1∧
        ∀t∈uIcc 0 T,AA (p,γ t)≠z:=by
    have hLocal:∀t∈uIcc 0 T,dist (AA (p,γ t)) (γ t)<dist (γ t) z:=
      fun t ht=>hLeash p hp t ht z hz
    have h₀:TauCeti.IsPiecewiseC1On γ 0 T:=.of_contDiffOn hγ.contDiffOn
    refine ⟨(h₀.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
      (hP p hp).absolutelyContinuousOnInterval hEnd (congrArg (F p) hEnd)
      hLocal).trans (hWind z hz),?_⟩
    intro t ht he
    have h:=hLocal t ht
    rw[he,dist_comm z (γ t)] at h
    exact (lt_irrefl _) h
  have hJ:=actual_moving_cauchy_analytic hA hW hAA hBB
    hT γ hγ.continuous.continuousOn hγ.continuous_deriv_one.continuousOn
    hOγ
    (fun p hp z hz s hs=>(hAll p hp z hz).2 s (by rwa[uIcc_of_le hT]))
  refine AnalyticOnNhd.congr (hA.prod hW) hJ ?_
  intro q hq
  let U:=(D q.1) '' V
  have hU:IsOpen U:=(D q.1).isOpenMap V hV
  have hUs:IsSimplyConnected U:=(D q.1).isSimplyConnected_image.2 hVs
  have hUF:filledHull U⊆U:=hUs.filledHull_subset hU
  have hΓ:∀s∈Icc 0 T,AA (q.1,γ s)∈U:=by
    intro s hs
    exact ⟨γ s,(hTrace s hs).1.1,by rw[hD _ (hq.1)]⟩
  have hB:∀s:ℝ,BB (q.1,γ s)=(D q.1) (Q ((D q.1).symm (AA (q.1,γ s)))):=by
    intro s
    dsimp[AA,BB]
    rw[←hD _ (hq.1),Homeomorph.symm_apply_apply]
  exact (actual_moving_cauchy_value hAA hT γ
    (fun s _=>hγ.differentiable (by norm_num) s) hOγ
    (hq.1) hq.2 hU (hG q.1 (hq.1))
    hΓ (fun s _=>hB s) ((hP q.1 hq.1).continuousOn.mono (by rw[uIcc_of_le hT]))
    (hP q.1 hq.1).intervalIntegrable_deriv
    (congrArg (F q.1) hEnd)
    (actual_moving_null_homology (by simpa only [uIcc_of_le hT] using hCD q.1 hq.1)
      (congrArg (F q.1) hEnd) (by rw[uIcc_of_le hT]; exact fun s hs=>hΓ s hs) hUF) (hAll q.1 hq.1 q.2 hq.2).1
    (fun s hs=>(hAll q.1 hq.1 q.2 hq.2).2 s (by rwa[uIcc_of_le hT])))
end GeneralMultibrot.ActualPrimitiveUniformContourRecovery
