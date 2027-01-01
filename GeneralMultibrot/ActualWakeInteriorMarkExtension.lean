/-
An unrelated parabolic-return parameter in an open characteristic
wake does not change the genuine marked repelling landing branch.
Extend bounded simple-root branch at the finite hole; positive-height
actual ray profiles are holomorphic, and the genuinely uniform landing
on a surrounding parameter circle propagates by maximum modulus.
No pre-assumed local connectivity or global absence of parabolic
parameters. 
-/
module
public import GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
public import GeneralMultibrot.ActualWakeRepellingGap
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.ActualPeriodicLandingJointEndpoint
open GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
namespace GeneralMultibrot.ActualWakeInteriorMarkExtension
set_option maxHeartbeats 2200000

theorem actual_wake_interior_mark_extends {d n:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {u v:ℂ}(hu:‖u‖=1)(hn:0<n)(hP:u^(d^n)=u)
    {U:Set ℂ}(hUo:IsOpen U)
    (hUT:U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n u v)
    {c₀:ℂ}(hc₀:c₀∈U)(hcM:c₀∈multibrotSet d):
    ∃δ>0,∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y (ball c₀ δ)∧
      (∀c∈ball c₀ δ,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)∧
      (∀c∈ball c₀ δ,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n)
        (𝓝[>] 0) (𝓝 (Y c))) := by
  let S:=parabolicReturnParameters d n
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let D:=LandingDomain d φ u n
  have hSFin:S.Finite:=parabolicReturnParameters_finite hd hn
  have hNear:c₀∈U∩(S\{c₀})ᶜ:=⟨hc₀,by simp⟩
  obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.1
    (hUo.inter (hSFin.sdiff (t:={c₀})).isClosed.isOpen_compl) _ hNear
  have hBD:ball c₀ r\{c₀}⊆D:=by
    intro c hc
    have he:=hB hc.1
    exact (hUT ⟨he.1,fun h=>he.2 ⟨h,hc.2⟩⟩).1
  have hAllowed:∀c∈ball c₀ r,PhaseAllowed d φ c u:=by
    intro c hc
    by_cases h:c=c₀
    · subst c
      intro i hi
      exact hi.1 hcM
    · exact (hBD ⟨hc,h⟩).1
  obtain ⟨Y,hYa,hYs⟩:=analytic_periodic_landing_actual hd E hE hu hn hP
  have hBnd:BddAbove (norm∘Y '' (ball c₀ r\{c₀})):=by
    refine ⟨max 2 (‖c₀‖+r),?_⟩
    rintro _ ⟨c,hc,rfl⟩
    have hN:=norm_periodicPoint_le_max hd (hYs c (hBD hc)).1
    have hcN:‖c‖≤‖c₀‖+r:=by
      have h:=norm_add_le (c-c₀) c₀
      rw [sub_add_cancel] at h
      linarith [mem_ball_iff_norm.1 hc.1]
    exact hN.trans (max_le_max_left _ hcN)
  let P:=Function.update Y c₀ (limUnder (𝓝[≠] c₀) Y)
  have hPd:DifferentiableOn ℂ P (ball c₀ r):=Complex.differentiableOn_update_limUnder_of_bddAbove
    (ball_mem_nhds _ hr) ((hYa.mono hBD).differentiableOn) hBnd
  have hPa:AnalyticOnNhd ℂ P (ball c₀ r):=hPd.analyticOnNhd isOpen_ball
  have hPc:ContinuousAt P c₀:=hPd.continuousOn.continuousAt (ball_mem_nhds _ hr)
  have hPe(c:ℂ)(hc:c≠c₀):P c=Y c:=Function.update_of_ne hc _ _
  have hPper0:PeriodicPointOfPeriod d c₀ (P c₀) n:=by
    refine ⟨hn,?_⟩
    have hCont:= (continuous_orbitPoint_joint d n).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds hPc.tendsto)
    have he:(fun c=>orbitPoint d c (P c) n)=ᶠ[𝓝[≠] c₀] P:=by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c₀ hr),self_mem_nhdsWithin] with c hc hc'
      rw [hPe c hc']
      exact (hYs c (hBD ⟨hc,hc'⟩)).1.2
    exact tendsto_nhds_unique (hCont.mono_left nhdsWithin_le_nhds) ((hPc.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)
  obtain ⟨ρ,hρ,K,hK,hGap⟩:=actual_wake_uniform_repelling_gap hd E hE hu hn hP hUo hUT hc₀
  have hPrep0:1<‖cycleMultiplier d c₀ (P c₀) n‖:=by
    have hcont:=((continuous_cycleMultiplier_joint d n).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds hPc.tendsto)).norm
    have he:∀ᶠ c in 𝓝[≠] c₀,K≤‖cycleMultiplier d c (P c) n‖:=by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c₀ hr),nhdsWithin_le_nhds (ball_mem_nhds c₀ hρ),self_mem_nhdsWithin]
        with c hc hcρ hc'
      rw [hPe c hc']
      exact (hGap c hcρ hc' (Y c) (hYs c (hBD ⟨hc,hc'⟩)).2.2).le
    exact hK.trans_le (ge_of_tendsto (hcont.mono_left nhdsWithin_le_nhds) he)
  let R:(ℂ×ℝ)→ℂ:=fun p=>actualPeriodicRay d χ p.1 u n p.2
  obtain ⟨Yj,Rj,hRj,hYj,hR0,hRpos⟩:=exists_actual_periodic_ray_joint_closed hd (globalChart d hd) hu hn hP
  let X:=sphere c₀ (r/2)
  have hXD:X⊆D:=by
    intro c hc
    apply hBD
    rw [mem_sphere] at hc
    exact ⟨mem_ball.2 (hc.trans_lt (half_lt_self hr)),fun h=>by rw [mem_singleton_iff.1 h,dist_self] at hc;linarith⟩
  let J:X→D:=fun c=>⟨c,hXD c.2⟩
  have hJ:Continuous J:=continuous_subtype_val.subtype_mk _
  let W:(X×ℝ)→ℂ:=fun p=>Rj (J p.1,p.2)
  have hW:Continuous W:=hRj.comp ((hJ.comp continuous_fst).prodMk continuous_snd)
  letI:CompactSpace X:=isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hComp:IsCompact ((univ:Set X) ×ˢ Icc (0:ℝ) 1):=isCompact_univ.prod isCompact_Icc
  have hUC:=hComp.uniformContinuousOn_of_continuous hW.continuousOn
  have hUniform(ε:ℝ)(hε:0<ε):∃τ>0,∀t∈Ioc 0 τ,∀c∈X,‖R (c,t)-P c‖≤ε:=by
    obtain ⟨τ,hτ,hUni⟩:=Metric.uniformContinuousOn_iff.1 hUC ε hε
    refine ⟨min (τ/2) 1,lt_min (half_pos hτ) one_pos,?_⟩
    intro t ht c hc
    let cc:X:=⟨c,hc⟩
    have ht0:0<t:=ht.1
    have ht1:t≤1:=(ht.2.trans (min_le_right _ _))
    have htτ:t<τ:=(ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hτ)
    have h0:(cc,(0:ℝ))∈(univ:Set X)×ˢ Icc (0:ℝ) 1:=⟨mem_univ _,by norm_num⟩
    have ht' :(cc,t)∈(univ:Set X)×ˢ Icc (0:ℝ) 1:=⟨mem_univ _,⟨ht0.le,ht1⟩⟩
    have hdist:dist (cc,t) (cc,(0:ℝ))<τ:=by simpa [Prod.dist_eq,Real.dist_0_eq_abs,abs_of_pos ht0] using And.intro hτ htτ
    have h:=hUni _ ht' _ h0 hdist
    have hne:c≠c₀:=by
      intro he
      rw [he,mem_sphere,dist_self] at hc
      linarith
    have hYeq:Yj (J cc)=Y c:=tendsto_nhds_unique (hYj (J cc)).2.2 (hYs c (hXD hc)).2.2
    change dist (Rj (J cc,t)) (Rj (J cc,0))<ε at h
    rw [hRpos _ _ ht0,hR0,hYeq,←hPe c hne,dist_eq_norm] at h
    exact h.le
  have hAll(ε:ℝ)(hε:0<ε):∃τ>0,∀t∈Ioc 0 τ,∀c∈closedBall c₀ (r/2),‖R (c,t)-P c‖≤ε:=by
    obtain ⟨τ,hτ,hUni⟩:=hUniform ε hε
    refine ⟨τ,hτ,?_⟩
    intro t ht c hc
    have hRa:=analytic_actual_periodic_profile_height hd hn hu hP isOpen_ball hAllowed ht.1
    let F:ℂ→ℂ:=fun c=>R (c,t)-P c
    have hFd:DifferentiableOn ℂ F (ball c₀ r):=hRa.differentiableOn.sub hPd
    have hCl:closure (ball c₀ (r/2))⊆ball c₀ r:=by
      rw [closure_ball c₀ (by positivity : r/2≠0)]
      exact closedBall_subset_ball (half_lt_self hr)
    have hDiff:DiffContOnCl ℂ F (ball c₀ (r/2)):=(hFd.mono hCl).diffContOnCl
    have hFr:∀z∈frontier (ball c₀ (r/2)),‖F z‖≤ε:=by
      intro z hz
      rw [frontier_ball _ (by positivity:r/2≠0)] at hz
      exact hUni t ht z hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDiff hFr
      (by rwa [closure_ball c₀ (by positivity:r/2≠0)])
  refine ⟨r/2,half_pos hr,P,hPa.mono (ball_subset_ball (by linarith)),?_,?_⟩
  · intro c hc
    by_cases h:c=c₀
    · subst c;exact ⟨hPper0,hPrep0⟩
    · rw [hPe c h]
      exact ⟨(hYs c (hBD ⟨ball_subset_ball (by linarith) hc,h⟩)).1,(hYs c (hBD ⟨ball_subset_ball (by linarith) hc,h⟩)).2.1⟩
  · intro c hc
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨τ,hτ,hAll'⟩:=hAll (ε/2) (half_pos hε)
    filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
    rw [dist_eq_norm]
    exact (hAll' t ht c (ball_subset_closedBall hc)).trans_lt (half_lt_self hε)

end GeneralMultibrot.ActualWakeInteriorMarkExtension
