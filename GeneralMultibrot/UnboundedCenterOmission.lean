/-
Private GeneralMultibrot research development.
Actual periodic mark continuation throughout a hyperbolic component,
and the harmonic transfer step from a uniform center multiplier gap.
-/
module

public import GeneralMultibrot.UnboundedChartDistortion

@[expose] public section

noncomputable section

open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedCenterOmission
open UnboundedParameterChart UnboundedMarkedMultiplierCover UnboundedChartDistortion

def periodicParameterMarks (d n : ℕ) (U : Set ℂ) : Set (ℂ × ℂ) :=
  {v | v.1∈U ∧ ExactPeriodicPoint d v.1 v.2 n}

def periodicParameterProjection (d n : ℕ) (U : Set ℂ) : periodicParameterMarks d n U→U :=
  fun v=>⟨v.1.1,v.2.1⟩

theorem continuous_periodicParameterProjection (d n : ℕ) (U : Set ℂ) :
    Continuous (periodicParameterProjection d n U) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

/-- At an actual hyperbolic parameter no finite periodic multiplier can
have modulus one. -/
theorem no_unit_multiplier_on_hyperbolic {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hc : c∈hyperbolicLocus d) (hz : PeriodicPointOfPeriod d c z n) :
    ‖cycleMultiplier d c z n‖≠1 := by
  intro he
  exact attracting_excludes_neutral hd hc ⟨n,z,hz,he⟩

theorem isCompact_periodicParameterMarks {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆hyperbolicLocus d) :
    IsCompact (periodicParameterMarks d n K) := by
  have hClosed : IsClosed (periodicParameterMarks d n K) := by
    apply closure_subset_iff_isClosed.1
    intro v hv
    let l : Filter (ℂ × ℂ) := 𝓝[periodicParameterMarks d n K] v
    have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
    have he : ∀ᶠ w in l,w∈periodicParameterMarks d n K := self_mem_nhdsWithin
    have hc : Tendsto (Prod.fst : ℂ × ℂ→ℂ) l (𝓝 v.1) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hz : Tendsto (Prod.snd : ℂ × ℂ→ℂ) l (𝓝 v.2) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hvK : v.1∈K := hK.isClosed.mem_of_tendsto hc (he.mono (fun _ h=>h.1))
    have hfix : orbitPoint d v.1 v.2 n=v.2 := tendsto_nhds_unique
      (((continuous_orbitPoint_joint d n).continuousAt.tendsto.mono_left (show l≤𝓝 v from nhdsWithin_le_nhds)).congr'
        (he.mono (fun _ h=>h.2.periodic.2))) hz
    have hper : PeriodicPointOfPeriod d v.1 v.2 n := ⟨hn,hfix⟩
    have hm1 : cycleMultiplier d v.1 v.2 n≠1 := by
      intro h
      apply no_unit_multiplier_on_hyperbolic hd (hKH hvK) hper
      rw [h,norm_one]
    exact ⟨hvK,exactPeriod_limit_nonparabolic hc hz (he.mono (fun _ h=>h.2)) hper hm1⟩
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  apply IsCompact.of_isClosed_subset (hK.prod (isCompact_closedBall (0:ℂ) (max 2 R))) hClosed
  intro v hv
  exact ⟨hv.1,mem_closedBall_zero_iff.2 ((norm_periodicPoint_le_max hd hv.2.periodic).trans
    (max_le_max le_rfl (mem_closedBall_zero_iff.1 (hR hv.1))))⟩

theorem proper_periodicParameterProjection {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {U : Set ℂ} (hUH : U⊆hyperbolicLocus d) :
    IsProperMap (periodicParameterProjection d n U) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_periodicParameterProjection d n U,?_⟩
  intro K hK
  let K' := ((↑):U→ℂ) '' K
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  have hK'U : K'⊆U := by rintro _ ⟨w,hw,rfl⟩;exact w.2
  have hcomp := isCompact_periodicParameterMarks hd hn hK' (hK'U.trans hUH)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq : ((↑):periodicParameterMarks d n U→ℂ × ℂ) '' (periodicParameterProjection d n U⁻¹'K)=periodicParameterMarks d n K' := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨periodicParameterProjection d n U w,hw,rfl⟩,w.2.2⟩
    · rintro ⟨⟨w,hw,hwa⟩,hv⟩
      have hvU : v∈periodicParameterMarks d n U := ⟨hwa ▸ w.2,hv⟩
      refine ⟨⟨v,hvU⟩,?_,rfl⟩
      change periodicParameterProjection d n U ⟨v,hvU⟩∈K
      rw [show periodicParameterProjection d n U ⟨v,hvU⟩=w from Subtype.ext hwa.symm]
      exact hw
  rwa [hEq]

/-- Actual local parameter projection homeomorphisms on the periodic
mark relation; no ramification occurs at a hyperbolic parameter. -/
theorem localHomeomorph_periodicParameterProjection {d n : ℕ} (hd : 2≤d)
    {U : Set ℂ} (hUH : U⊆hyperbolicLocus d) :
    IsLocalHomeomorph (periodicParameterProjection d n U) := by
  classical
  let S := periodicParameterMarks d n U
  let F := periodicParameterProjection d n U
  apply IsLocalHomeomorph.mk F
  intro v
  let c := v.1.1
  let z := v.1.2
  have hv : ExactPeriodicPoint d c z n := v.2.2
  have hm1 : cycleMultiplier d c z n≠1 := by
    intro h
    apply no_unit_multiplier_on_hyperbolic hd (hUH v.2.1) hv.periodic
    rw [h,norm_one]
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hv.periodic.2 hm1
  have hex := exactPeriod_persists_branch hv hγ0 hγ.continuousAt hfix
  have hc : Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 v.1) (𝓝 c) := continuous_fst.continuousAt.tendsto
  have hz : Tendsto (Prod.snd : ℂ × ℂ→ℂ) (𝓝 v.1) (𝓝 z) := continuous_snd.continuousAt.tendsto
  have hγlim : Tendsto (fun a : ℂ × ℂ=>γ a.1) (𝓝 v.1) (𝓝 z) := hγ0 ▸ hγ.continuousAt.tendsto.comp hc
  have hnear := (hc.prodMk_nhds (hz.prodMk_nhds hγlim)).eventually (simplePeriodic_unique_near hm1)
  have hUniq : ∀ᶠ a : ℂ × ℂ in 𝓝 v.1,orbitPoint d a.1 a.2 n=a.2 → a.2=γ a.1 := by
    filter_upwards [hnear,hc.eventually hfix] with a ha hf h
    exact ha h hf
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hUniq
  let J0 := fun a : ℂ=>(a,γ a)
  have hJ0lim : Tendsto J0 (𝓝 c) (𝓝 v.1) := by
    change Tendsto J0 (𝓝 c) (𝓝 (c,z))
    exact tendsto_id.prodMk_nhds (hγ0 ▸ hγ.continuousAt.tendsto)
  obtain ⟨ε,hε,Hε⟩ := Metric.eventually_nhds_iff_ball.1
    (hex.and ((hJ0lim.eventually (ball_mem_nhds v.1 hδ)).and hγ.eventually_analyticAt))
  let W : Set U := ((↑):U→ℂ)⁻¹'ball c ε
  let V : Set S := ((↑):S→ℂ × ℂ)⁻¹'ball v.1 δ∩F⁻¹'W
  have hW : IsOpen W := isOpen_ball.preimage continuous_subtype_val
  have hV : IsOpen V := (isOpen_ball.preimage continuous_subtype_val).inter
    (hW.preimage (continuous_periodicParameterProjection d n U))
  have hJ0S : ∀ w∈W,J0 w.1∈S := fun w hw=>⟨w.2,(Hε w.1 hw).1⟩
  let J : U→S := fun w=>if hw : w∈W then ⟨J0 w.1,hJ0S w hw⟩ else v
  have hJval : ∀ w∈W,(J w).1=J0 w.1 := fun w hw=>by unfold J;rw [dite_eq_left hw]
  have hFJ : ∀ w∈W,F (J w)=w := by
    intro w hw
    apply Subtype.ext
    change (J w).1.1=w.1
    rw [hJval w hw]
  have hJV : ∀ w∈W,J w∈V := by
    intro w hw
    exact ⟨by change (J w).1∈ball v.1 δ;rw [hJval w hw];exact (Hε w.1 hw).2.1,
      by change F (J w)∈W;rw [hFJ w hw];exact hw⟩
  have hJF : ∀ a∈V,J (F a)=a := by
    intro a ha
    apply Subtype.ext
    have h := Hδ a.1 ha.1 a.2.2.periodic.2
    rw [hJval (F a) ha.2]
    change (a.1.1,γ a.1.1)=a.1
    rw [← h]
  have hJcont : ContinuousOn J W := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.2
    have hh : ContinuousOn J0 (ball c ε) := by
      intro w hw
      exact (continuousAt_id.prodMk (Hε w hw).2.2.continuousAt).continuousWithinAt
    exact (hh.comp continuous_subtype_val.continuousOn (fun w hw=>hw)).congr hJval
  let e : OpenPartialHomeomorph S U := {
    toFun := F
    invFun := J
    source := V
    target := W
    map_source' := by intro x h;exact h.2
    map_target' := hJV
    left_inv' := hJF
    right_inv' := hFJ
    continuousOn_toFun := (continuous_periodicParameterProjection d n U).continuousOn
    continuousOn_invFun := hJcont
    open_source := hV
    open_target := hW }
  exact ⟨e,⟨mem_ball_self hδ,mem_ball_self hε⟩,fun _ _=>rfl⟩

/-- Proper covering of every genuine hyperbolic component by its
actual marked exact-period periodic points. -/
theorem periodicParameter_covering {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {U : Set ℂ} (hUH : U⊆hyperbolicLocus d) :
    IsCoveringMap (periodicParameterProjection d n U) := by
  let F := periodicParameterProjection d n U
  have hproper := proper_periodicParameterProjection hd hn hUH
  have hlocal := localHomeomorph_periodicParameterProjection hd hUH (n:=n)
  have hfinite : ∀ y∈(univ : Set U),(F⁻¹'{y}).Finite := by
    intro y _
    have hc := hproper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hc.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl (fun x _=>?_))
    obtain ⟨φ,hφ,h⟩ := hlocal x
    exact ⟨φ,hφ,h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfinite
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hlocal).mono (subset_univ _))

/-- Any actual marked exact-period root continues holomorphically
throughout the conformal multiplier disk of an actual hyperbolic
component. This is proved by the verified marked parameter covering,
not assumed from a finite orbit model. -/
theorem actual_periodic_branch_on_component_chart {d n k : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {w0 z0 : ℂ}
    (hw0 : w0∈ball (0:ℂ) 1) (hz0 : ExactPeriodicPoint d (A.ψ w0) z0 k) :
    ∃ Z : ℂ→ℂ,AnalyticOnNhd ℂ Z (ball 0 1) ∧ Z w0=z0 ∧
      ∀ w∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ w) (Z w) k := by
  classical
  let U := connectedComponentIn (hyperbolicLocus d) c
  let W := ball (0:ℂ) 1
  let S := periodicParameterMarks d k U
  let v0 : S := ⟨(A.ψ w0,z0),A.ψ_maps hw0,hz0⟩
  let _ : ContractibleSpace W := (convex_ball (0:ℂ) 1).contractibleSpace ⟨w0,hw0⟩
  let _ : LocallyPathConnectedSpace W := isOpen_ball.locallyPathConnectedSpace
  let f : C(W,U) := ⟨fun w=>⟨A.ψ w.1,A.ψ_maps w.2⟩,
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 A.ψ_analytic.continuousOn) _⟩
  have hf0 : periodicParameterProjection d k U v0=f ⟨w0,hw0⟩ := Subtype.ext rfl
  obtain ⟨G,hG,_⟩ := (periodicParameter_covering hd hz0.1 (connectedComponentIn_subset _ _ : U⊆hyperbolicLocus d)).existsUnique_continuousMap_lifts
    f ⟨w0,hw0⟩ v0 hf0
  let Z := fun w : ℂ=>if hw : w∈W then (G ⟨w,hw⟩).1.2 else 0
  have hZv : ∀ (w : ℂ) (hw:w∈W),Z w=(G ⟨w,hw⟩).1.2 := fun w hw=>by unfold Z;rw [dite_eq_left hw]
  have hZc : ContinuousOn Z W := by
    apply continuousOn_iff_continuous_domRestrict.2
    have h : Continuous (fun w:W=>(G w).1.2) := continuous_snd.comp (continuous_subtype_val.comp G.continuous)
    exact h.congr (fun w=>(hZv w.1 w.2).symm)
  have hZ0 : Z w0=z0 := by rw [hZv w0 hw0,hG.1]
  have hmark : ∀ w∈W,ExactPeriodicPoint d (A.ψ w) (Z w) k := by
    intro w hw
    have hh : (G ⟨w,hw⟩).1.1=A.ψ w := congrArg (fun g : W→U=>(g ⟨w,hw⟩).1) hG.2
    rw [hZv w hw,← hh]
    exact (G ⟨w,hw⟩).2.2
  have hZa : AnalyticOnNhd ℂ Z W := by
    intro w hw
    have hper := hmark w hw
    have hH : A.ψ w∈hyperbolicLocus d := connectedComponentIn_subset _ _ (A.ψ_maps hw)
    have hm1 : cycleMultiplier d (A.ψ w) (Z w) k≠1 := by
      intro he
      exact no_unit_multiplier_on_hyperbolic hd hH hper.periodic (by rw [he,norm_one])
    obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hper.periodic.2 hm1
    have hψ := (A.ψ_analytic _ hw).continuousAt
    have hzc := hZc.continuousAt (isOpen_ball.mem_nhds hw)
    have hγlim : Tendsto (fun a=>γ (A.ψ a)) (𝓝 w) (𝓝 (Z w)) := hγ0 ▸ hγ.continuousAt.tendsto.comp hψ.tendsto
    have hnear := (hψ.tendsto.prodMk_nhds (hzc.tendsto.prodMk_nhds hγlim)).eventually (simplePeriodic_unique_near hm1)
    have hE : (fun a=>γ (A.ψ a))=ᶠ[𝓝 w] Z := by
      filter_upwards [hnear,hψ.tendsto.eventually hfix,isOpen_ball.eventually_mem hw] with a ha hf hwa
      exact (ha (hmark a hwa).periodic.2 hf).symm
    exact (hγ.comp (A.ψ_analytic _ hw)).congr hE
  exact ⟨Z,hZa,hZ0,hmark⟩

/-- Actual strictly repelling multipliers on the component chart obey
Harnack for their positive logarithmic modulus, without a spurious
additive constant. -/
theorem logNorm_harnack_positive {g : ℂ→ℂ} {a z : ℂ} {R : ℝ} (hR : 0<R)
    (hg : AnalyticOnNhd ℂ g (ball a R)) (hrep : ∀ w∈ball a R,1<‖g w‖) (hz : z∈ball a R) :
    (R-‖z-a‖)*Real.log ‖g a‖≤(R+‖z-a‖)*Real.log ‖g z‖ := by
  let U := ball a R
  have ha : a∈U := mem_ball_self hR
  let _ : ContractibleSpace U := (convex_ball a R).contractibleSpace ⟨a,ha⟩
  have hSimply : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hgne : ∀ w∈U,g w≠0 := fun w hw=>norm_ne_zero_iff.1 ((by norm_num : (0:ℝ)<1).trans (hrep w hw)).ne'
  obtain ⟨L,hL,hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hSimply isOpen_ball hg.continuousOn
    (by rintro ⟨w,hw,hzero⟩;exact hgne w hw hzero)
  have hLd : DifferentiableOn ℂ L U := by
    intro w hw
    have hh : (fun t=>Complex.exp (L t))=ᶠ[𝓝 w] g :=
      (isOpen_ball.eventually_mem hw).mono hExp
    exact (HasDerivAt.of_comp_left (hL.continuousAt (isOpen_ball.mem_nhds hw))
      (Complex.hasDerivAt_exp (L w)) ((hg w hw).differentiableAt.hasDerivAt)
      (Complex.exp_ne_zero _) hh).differentiableAt.differentiableWithinAt
  have hRe : ∀ w∈U,(L w).re=Real.log ‖g w‖ := by
    intro w hw
    have hh := congrArg norm (hExp hw)
    change ‖Complex.exp (L w)‖=‖g w‖ at hh
    rw [Complex.norm_exp] at hh
    rw [← hh,Real.log_exp]
  have hp : ∀ w∈U,0<(L w).re := fun w hw=>by rw [hRe _ hw];exact Real.log_pos (hrep w hw)
  have h := (RayHarnack.re_bounds (hp a ha) (hp z hz) (norm_nonneg _) (mem_ball_iff_norm.1 hz)
    (RayHarnack.schwarz_half hLd hp hz)).2
  rwa [hRe a ha,hRe z hz] at h

/-- Any exact-period repelling mark in the inner half of an actual
component has a uniform quantitative gap provided the exact repelling
marks at the actual center have that gap. The continuation and
harmonic transfer are now proved from actual periodic roots. -/
theorem actual_repelling_center_gap_transfer {d n k : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {η : ℝ} (hη : 0<η)
    (hCenter : ∀ z : ℂ, ExactPeriodicPoint d (A.ψ 0) z k →
      1<‖cycleMultiplier d (A.ψ 0) z k‖ → 1+η≤‖cycleMultiplier d (A.ψ 0) z k‖)
    {w0 z0 : ℂ} (hw0 : ‖w0‖≤1/2) (hz0 : ExactPeriodicPoint d (A.ψ w0) z0 k)
    (hm0 : 1<‖cycleMultiplier d (A.ψ w0) z0 k‖) :
    Real.exp (Real.log (1+η)/3)≤‖cycleMultiplier d (A.ψ w0) z0 k‖ := by
  let W := ball (0:ℂ) 1
  have hwB : w0∈W := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨Z,hZ,hZ0,hmarks⟩ := actual_periodic_branch_on_component_chart hd A hwB hz0
  let L := fun w=>cycleMultiplier d (A.ψ w) (Z w) k
  have hL : AnalyticOnNhd ℂ L W := by
    intro w hw
    exact AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>cycleMultiplier d v.1 v.2 k)
      (analyticAt_cycleMultiplier_joint d k (A.ψ w,Z w)) ((A.ψ_analytic _ hw).prod (hZ _ hw)) rfl
  have hL0 : 1<‖L w0‖ := by unfold L;rw [hZ0];exact hm0
  have hLne : ∀ w∈W,‖L w‖≠1 := by
    intro w hw
    exact no_unit_multiplier_on_hyperbolic hd (connectedComponentIn_subset _ _ (A.ψ_maps hw)) (hmarks w hw).periodic
  let S := (fun w=>‖L w‖) '' W
  have hS : IsPreconnected S := (convex_ball (0:ℂ) 1).isPreconnected.image _ hL.continuousOn.norm
  have hSub : S⊆Ioi (1:ℝ)∪Iio 1 := by
    rintro y ⟨w,hw,rfl⟩
    rcases lt_or_gt_of_ne (hLne w hw) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hdis : Disjoint (Ioi (1:ℝ)) (Iio 1) := disjoint_left.2 (fun _ ha hb=>lt_asymm ha hb)
  have hStart : (S∩Ioi (1:ℝ)).Nonempty := ⟨‖L w0‖,mem_image_of_mem _ hwB,hL0⟩
  have hRep : ∀ w∈W,1<‖L w‖ := fun w hw=>
    hS.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hdis hSub hStart (mem_image_of_mem _ hw)
  have h0 : (0:ℂ)∈W := mem_ball_self one_pos
  have hGap : 1+η≤‖L 0‖ := hCenter _ (hmarks 0 h0) (hRep 0 h0)
  have hh := logNorm_harnack_positive one_pos hL hRep hwB
  rw [sub_zero] at hh
  have hlog0 : Real.log (1+η)≤Real.log ‖L 0‖ := Real.log_le_log (by positivity) hGap
  have hlog1 : 0<Real.log ‖L w0‖ := Real.log_pos (hRep w0 hwB)
  have hlog2 : 0<Real.log ‖L 0‖ := Real.log_pos (hRep 0 h0)
  have hH : (1/2:ℝ)*Real.log ‖L 0‖≤(3/2:ℝ)*Real.log ‖L w0‖ := calc
    _ ≤ (1-‖w0‖)*Real.log ‖L 0‖ := by gcongr;linarith
    _ ≤ (1+‖w0‖)*Real.log ‖L w0‖ := hh
    _ ≤ _ := by gcongr;linarith
  have h : Real.log (1+η)/3≤Real.log ‖L w0‖ := by linarith
  have hnorm : 0<‖L w0‖ := (by norm_num : (0:ℝ)<1).trans (hRep w0 hwB)
  have he : Real.exp (Real.log (1+η)/3)≤‖L w0‖ := by rw [← Real.exp_log hnorm];exact Real.exp_le_exp.2 h
  unfold L at he
  rwa [hZ0] at he

/-- Omission of the inner actual center disk follows from a uniform
actual repelling gap at the center. Attracting marks are excluded
using the normalized actual chart, and repelling marks via the exact
Harnack transfer. -/
theorem actual_neutral_chart_omits_inner_center {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {η R : ℝ}
    (hη : 0<η) (hR : 0<R) (hRsmall : R≤1/2)
    (hRgap : 1+R≤Real.exp (Real.log (1+η)/3))
    (hCenter : ∀ z : ℂ,ExactPeriodicPoint d (A.ψ 0) z n →
      1<‖cycleMultiplier d (A.ψ 0) z n‖ → 1+η≤‖cycleMultiplier d (A.ψ 0) z n‖)
    {P : ℂ→ℂ} (hP1 : P 1∉connectedComponentIn (hyperbolicLocus d) c)
    (hMarks : ∀ μ∈ball (1:ℂ) R,μ≠1→∃ z : ℂ,ExactPeriodicPoint d (P μ) z n ∧ cycleMultiplier d (P μ) z n=μ) :
    ∀ μ∈ball (1:ℂ) R,P μ∉A.ψ '' ball (0:ℂ) (1/2) := by
  intro μ hμ h
  obtain ⟨w,hw,he⟩ := h
  have hwN : ‖w‖<1/2 := mem_ball_zero_iff.1 hw
  have hw1 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hH : P μ∈connectedComponentIn (hyperbolicLocus d) c := he ▸ A.ψ_maps hw1
  by_cases hm1 : μ=1
  · exact hP1 (hm1 ▸ hH)
  obtain ⟨z,hz,hzμ⟩ := hMarks μ hμ hm1
  have hcH : P μ∈hyperbolicLocus d := connectedComponentIn_subset _ _ hH
  have hμN : ‖μ‖≠1 := by
    rw [← hzμ]
    exact no_unit_multiplier_on_hyperbolic hd hcH hz.periodic
  have hμnear : ‖μ-1‖<R := mem_ball_iff_norm.1 hμ
  have hμupper : ‖μ‖<1+R := by
    have hh := norm_add_le (μ-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    linarith
  have hμlower : (1/2:ℝ)<‖μ‖ := by
    have hh := norm_sub_le μ (μ-1)
    rw [show μ-(μ-1)=(1:ℂ) by ring,norm_one] at hh
    linarith
  rcases lt_or_gt_of_ne hμN with hμat | hμrep
  · have hat : ‖cycleMultiplier d (P μ) z n‖<1 := by rw [hzμ];exact hμat
    have hnorm := attractingMultiplier_eq_of_exact_attracting hd hz hat
    have hpowmu : w^(d-1)=μ := (A.normalize w hw1).symm.trans (by rw [he];exact hnorm.trans hzμ)
    have hp : ‖w^(d-1)‖≤‖w‖ := by
      rw [norm_pow]
      simpa using pow_le_pow_of_le_one (norm_nonneg w) (by linarith : ‖w‖≤1) (show 1≤d-1 by omega)
    rw [hpowmu] at hp
    linarith
  · have hz' : ExactPeriodicPoint d (A.ψ w) z n := he.symm ▸ hz
    have hrep : 1<‖cycleMultiplier d (A.ψ w) z n‖ := by rw [he,hzμ];exact hμrep
    have hgap := actual_repelling_center_gap_transfer hd A hη hCenter hwN.le hz' hrep
    rw [he,hzμ] at hgap
    exact (not_le_of_gt hμupper) (hRgap.trans hgap)

/-- Combined exact analytic extension and normalized uniform upper
bound for all neutral multiplier-one sheets, with the two genuine
analytic base inputs stated explicitly: absence of critical
multipliers on the chosen punctured disk, and a uniform real
repelling-center multiplier gap. -/
theorem actual_neutral_component_chart_bounded_extension {d n : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d n) (A : HyperbolicMultiplierChart d n c)
    {η R : ℝ} (hη : 0<η) (hR : 0<R) (hRsmall : R≤1/2)
    (hRgap : 1+R≤Real.exp (Real.log (1+η)/3))
    (hCenter : ∀ z : ℂ,ExactPeriodicPoint d (A.ψ 0) z n →
      1<‖cycleMultiplier d (A.ψ 0) z n‖ → 1+η≤‖cycleMultiplier d (A.ψ 0) z n‖)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hRoot : F ζ∉connectedComponentIn (hyperbolicLocus d) c)
    (hcrit : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}), ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
    let δ := min (1/4:ℝ) (R/(8*(((d-1:ℕ):ℝ)*2^(d-1))))
    let K := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
    ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) ∧
      (∀ μ : ℂ,‖μ-1‖≤R/2→
        ‖P μ-A.ψ 0‖≤‖deriv A.ψ 0‖*Real.exp (5*(1+Real.log K-Real.log (1/8:ℝ)))) := by
  dsimp
  obtain ⟨P,hP,hP1,hMatch,hMarks⟩ :=
    actual_neutral_component_chart_continuation_complete hd hR hc A hF hEq hζ hζpow hcrit
  have hOm := actual_neutral_chart_omits_inner_center hd A hη hR hRsmall hRgap hCenter
    (hP1.symm ▸ hRoot) hMarks
  exact ⟨P,hP,hP1,hMatch,actual_neutral_chart_upper_of_center_omission hd hR A hζ hζpow hP hMatch hOm⟩

end GeneralMultibrot.UnboundedCenterOmission
