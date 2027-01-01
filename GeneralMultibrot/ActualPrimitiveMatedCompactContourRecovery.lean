/- Same actual fixed mated reference Q and principal family F.
The moving Cauchy boundary values are literally F(p)∘Q∘γ,
and the interior return is literally D(p)∘Q∘D(p)⁻¹.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedGapPhysicalContour
public import GeneralMultibrot.ActualPrimitiveMovingWinding
import GeneralMultibrot.TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Classical Interval
open TauCeti TauCeti.Contour
open GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
open GeneralMultibrot.ActualPrimitiveMovingWinding
namespace GeneralMultibrot.ActualPrimitiveMatedCompactContourRecovery
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_same_reference_compact_contour_recovery
    {V L:Set ℂ} (hV:IsOpen V)(hVs:IsSimplyConnected V)
    {Q:ℂ→ℂ}(hQ:DifferentiableOn ℂ Q V)
    {γ:ℝ→ℂ}(hγ:ContDiff ℝ 1 γ)(hEnd:γ 0=γ (2*Real.pi))
    (hTrace:∀s:ℝ,γ s∈V∩L∧Q (γ s)∈L)
    {W:Set ℂ}(hW:IsOpen W)(hWK:IsCompact (closure W))
    (hWne:W.Nonempty)(hzOff:∀s:ℝ,∀z∈closure W,γ s≠z)
    (hWind:∀z∈W,windingNumber γ 0 (2*Real.pi) z=1)
    {A:Set E}(hA:IsOpen A){p₀:E}(hp₀:p₀∈A)
    (F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2) (A×ˢL))
    (hD:∀p∈A,(⇑(D p):ℂ→ℂ)=F p)(hBase:∀z∈L,F p₀ z=z)
    (hG:∀p∈A,DifferentiableOn ℂ ((D p)∘Q∘(D p).symm) ((D p) '' V)):
    ∃ε>0,
      AnalyticOnNhd ℂ (fun q:E × ℂ=>D q.1 (Q ((D q.1).symm q.2)))
        (ball p₀ ε×ˢW):=by
  let T:=2*Real.pi
  have hT:0≤T:=by dsimp[T];positivity
  let O:=V∩L∩Q⁻¹'L
  let AA(q:E × ℂ):ℂ:=F q.1 q.2
  let BB(q:E × ℂ):ℂ:=F q.1 (Q q.2)
  have hOγ(s:ℝ):γ s∈O:=⟨(hTrace s).1,(hTrace s).2⟩
  have hAA:AnalyticOnNhd ℂ AA (A×ˢO):=fun q hq=>hF q ⟨hq.1,hq.2.1.2⟩
  have hBB:AnalyticOnNhd ℂ BB (A×ˢO):=by
    intro q hq
    have hQq:AnalyticAt ℂ Q q.2:=hQ.analyticOnNhd hV q.2 hq.2.1.1
    exact (hF (q.1,Q q.2) ⟨hq.1,hq.2.2⟩).comp_of_eq
      (analyticAt_fst.prod (hQq.comp analyticAt_snd)) rfl
  obtain ⟨z,hz⟩:=hWne
  have hTK:IsCompact (Icc 0 T×ˢclosure W):=isCompact_Icc.prod hWK
  let distFun(q:ℝ × ℂ):ℝ:=dist (γ q.1) q.2
  obtain ⟨v,hv,hMin⟩:=hTK.exists_isMinOn
    ⟨(0,z),⟨⟨le_rfl,hT⟩,subset_closure hz⟩⟩
    (((hγ.continuous.comp continuous_fst).dist continuous_snd).continuousOn :
      ContinuousOn distFun (Icc 0 T×ˢclosure W))
  let δ:=distFun v/2
  have hδ:0<δ:=div_pos (dist_pos.2 (hzOff v.1 v.2 hv.2)) (by norm_num)
  have hMargin:∀t∈uIcc 0 T,∀z∈W,δ<dist (γ t) z:=by
    intro t ht z hz
    rw[uIcc_of_le hT] at ht
    have hm:=hMin (show (t,z)∈Icc 0 T×ˢclosure W from ⟨ht,subset_closure hz⟩)
    change distFun v≤dist (γ t) z at hm
    dsimp[δ] at hδ ⊢;linarith
  have hNear:∀ᶠ p in 𝓝 p₀,∀x∈Icc 0 T,dist (F p (γ x)) (γ x)<δ:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have hC:ContinuousAt (fun q:E × ℝ=>F q.1 (γ q.2)) (p₀,x):=
      (hF (p₀,γ x) ⟨hp₀,(hTrace x).1.2⟩).continuousAt.comp_of_eq
        (continuous_fst.continuousAt.prodMk (hγ.continuous.continuousAt.comp continuous_snd.continuousAt)) rfl
    have hDist : ContinuousAt (fun q:E × ℝ => dist (F q.1 (γ q.2)) (γ q.2)) (p₀,x) := hC.dist (hγ.continuous.continuousAt.comp continuous_snd.continuousAt)
    exact hDist.tendsto.eventually_mem (Iio_mem_nhds (by simpa[hBase _ (hTrace x).1.2] using hδ))
  obtain ⟨ε,hε,hSmall⟩:=Metric.mem_nhds_iff.1
    (Filter.Eventually.and (hA.eventually_mem hp₀) hNear)
  have hpA(p:E)(hp:p∈ball p₀ ε):p∈A:=(hSmall hp).1
  have hCD(p:E)(hp:p∈ball p₀ ε):ContDiff ℝ 1 (fun s=>AA (p,γ s)):=by
    rw[←contDiffOn_univ]
    have hAp:ContDiffOn ℝ 1 (fun z:ℂ=>AA (p,z)) O:=by
      intro z hz
      have hAt : AnalyticAt ℂ (fun x:ℂ=>AA (p,x)) z :=
        (hAA (p,z) ⟨hpA p hp,hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      exact ((hAt.contDiffAt : ContDiffAt ℂ 1 _ _).restrict_scalars ℝ).contDiffWithinAt
    exact hAp.comp hγ.contDiffOn (fun s _=>hOγ s)
  have hP(p:E)(hp:p∈ball p₀ ε):IsPiecewiseC1On (fun s=>AA (p,γ s)) 0 T:=
    .of_contDiffOn (hCD p hp).contDiffOn
  have hAll(p:E)(hp:p∈ball p₀ ε)(z:ℂ)(hz:z∈W):
      windingNumber (fun t=>AA (p,γ t)) 0 T z=1∧
        ∀t∈uIcc 0 T,AA (p,γ t)≠z:=by
    have hLeash:∀t∈uIcc 0 T,dist (AA (p,γ t)) (γ t)<dist (γ t) z:=by
      intro t ht
      exact ((hSmall hp).2 t (by rwa[uIcc_of_le hT] at ht)).trans (hMargin t ht z hz)
    have h₀:TauCeti.IsPiecewiseC1On γ 0 T:=.of_contDiffOn hγ.contDiffOn
    refine ⟨(h₀.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
      (hP p hp).absolutelyContinuousOnInterval hEnd (congrArg (F p) hEnd)
      hLeash).trans (hWind z hz),?_⟩
    intro t ht he
    have h:=hLeash t ht
    rw[he,dist_comm z (γ t)] at h
    exact (lt_irrefl _) h
  have hJ:=actual_moving_cauchy_analytic isOpen_ball hW
    (hAA.mono (prod_mono (fun p hp=>hpA p hp) subset_rfl))
    (hBB.mono (prod_mono (fun p hp=>hpA p hp) subset_rfl))
    hT γ hγ.continuous.continuousOn hγ.continuous_deriv_one.continuousOn
    (fun s _=>hOγ s)
    (fun p hp z hz s hs=>(hAll p hp z hz).2 s (by rwa[uIcc_of_le hT]))
  refine ⟨ε,hε,AnalyticOnNhd.congr (isOpen_ball.prod hW) hJ ?_⟩
  intro q hq
  let U:=(D q.1) '' V
  have hU:IsOpen U:=(D q.1).isOpenMap V hV
  have hUs:IsSimplyConnected U:=(D q.1).isSimplyConnected_image.2 hVs
  have hUF:filledHull U⊆U:=hUs.filledHull_subset hU
  have hΓ:∀s:ℝ,AA (q.1,γ s)∈U:=by
    intro s
    exact ⟨γ s,(hTrace s).1.1,by rw[hD _ (hpA q.1 hq.1)]⟩
  have hB:∀s:ℝ,BB (q.1,γ s)=(D q.1) (Q ((D q.1).symm (AA (q.1,γ s)))):=by
    intro s
    dsimp[AA,BB]
    rw[←hD _ (hpA q.1 hq.1),Homeomorph.symm_apply_apply]
  exact (actual_moving_cauchy_value hAA hT γ
    (fun s _=>hγ.differentiable (by norm_num) s) (fun s _=>hOγ s)
    (hpA q.1 hq.1) hq.2 hU (hG q.1 (hpA q.1 hq.1))
    (fun s _=>hΓ s) (fun s _=>hB s) ((hP q.1 hq.1).continuousOn.mono (by rw[uIcc_of_le hT]))
    (hP q.1 hq.1).intervalIntegrable_deriv
    (congrArg (F q.1) hEnd)
    (actual_moving_null_homology (hCD q.1 hq.1).contDiffOn (congrArg (F q.1) hEnd)
      (fun t _=>hΓ t) hUF) (hAll q.1 hq.1 q.2 hq.2).1
    (fun s hs=>(hAll q.1 hq.1 q.2 hq.2).2 s (by rwa[uIcc_of_le hT])))
end GeneralMultibrot.ActualPrimitiveMatedCompactContourRecovery
