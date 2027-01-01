/- Actual exact-period parameter covering off multiplier-one
ramification, not merely over hyperbolic components. The checked
UnboundedCenterOmission proof only needs the absence of 1 in the
period-n fixed-point multipliers, not hyperbolicity. -/
module
public import GeneralMultibrot.UnboundedCenterOmission
public import GeneralMultibrot.ActualFiniteCutPeriodicLamination
@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
open GeneralMultibrot GeneralMultibrot.UnboundedCenterOmission
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedChartDistortion GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.ActualNoDecorationPeriodicCover
set_option maxHeartbeats 2800000

theorem isCompact_periodicParameterMarks_no_multiplier_one {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {K : Set ℂ} (hK : IsCompact K) (hKH : ∀c∈K,∀z:ℂ,orbitPoint d c z n=z→cycleMultiplier d c z n≠1) :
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
    have hm1 : cycleMultiplier d v.1 v.2 n≠1 := hKH _ hvK _ hfix
    exact ⟨hvK,exactPeriod_limit_nonparabolic hc hz (he.mono (fun _ h=>h.2)) hper hm1⟩
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  apply IsCompact.of_isClosed_subset (hK.prod (isCompact_closedBall (0:ℂ) (max 2 R))) hClosed
  intro v hv
  exact ⟨hv.1,mem_closedBall_zero_iff.2 ((norm_periodicPoint_le_max hd hv.2.periodic).trans
    (max_le_max le_rfl (mem_closedBall_zero_iff.1 (hR hv.1))))⟩

theorem proper_periodicParameterProjection_no_multiplier_one {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {U : Set ℂ} (hUH : ∀c∈U,∀z:ℂ,orbitPoint d c z n=z→cycleMultiplier d c z n≠1) :
    IsProperMap (periodicParameterProjection d n U) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_periodicParameterProjection d n U,?_⟩
  intro K hK
  let K' := ((↑):U→ℂ) '' K
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  have hK'U : K'⊆U := by rintro _ ⟨w,hw,rfl⟩;exact w.2
  have hcomp := isCompact_periodicParameterMarks_no_multiplier_one hd hn hK' (fun c hc=>hUH c (hK'U hc))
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
theorem localHomeomorph_periodicParameterProjection_no_multiplier_one {d n : ℕ} (hd : 2≤d)
    {U : Set ℂ} (hUH : ∀c∈U,∀z:ℂ,orbitPoint d c z n=z→cycleMultiplier d c z n≠1) :
    IsLocalHomeomorph (periodicParameterProjection d n U) := by
  classical
  let S := periodicParameterMarks d n U
  let F := periodicParameterProjection d n U
  apply IsLocalHomeomorph.mk F
  intro v
  let c := v.1.1
  let z := v.1.2
  have hv : ExactPeriodicPoint d c z n := v.2.2
  have hm1 : cycleMultiplier d c z n≠1 := hUH c v.2.1 z hv.periodic.2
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
theorem periodicParameter_covering_no_multiplier_one {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {U : Set ℂ} (hUH : ∀c∈U,∀z:ℂ,orbitPoint d c z n=z→cycleMultiplier d c z n≠1) :
    IsCoveringMap (periodicParameterProjection d n U) := by
  let F := periodicParameterProjection d n U
  have hproper := proper_periodicParameterProjection_no_multiplier_one hd hn hUH
  have hlocal := localHomeomorph_periodicParameterProjection_no_multiplier_one hd hUH (n:=n)
  have hfinite : ∀ y∈(univ : Set U),(F⁻¹'{y}).Finite := by
    intro y _
    have hc := hproper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hc.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl (fun x _=>?_))
    obtain ⟨φ,hφ,h⟩ := hlocal x
    exact ⟨φ,hφ,h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfinite
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hlocal).mono (subset_univ _))


/-- Exact original periodic branch along any genuine parameter path
avoiding the finite multiplier-one algebraic locus. This permits
escaping parameters and neutral unrelated periods. -/
theorem actual_periodic_exact_branch_along_nonparabolic_path
    {d n:ℕ}(hd:2≤d)(hn:0<n){a b z:ℂ}
    (P:Path a b)(hAvoid:∀t:unitInterval,P t∉parabolicReturnParameters d n)
    (hZ:ExactPeriodicPoint d a z n):
    ∃Z:unitInterval→ℂ,Continuous Z∧Z 0=z∧
      ∀t:unitInterval,ExactPeriodicPoint d (P t) (Z t) n:=by
  let U:=(parabolicReturnParameters d n)ᶜ
  let F:=periodicParameterProjection d n U
  have hSimple:∀c∈U,∀w:ℂ,orbitPoint d c w n=w→cycleMultiplier d c w n≠1:=by
    intro c hc w hw he
    exact hc ⟨w,⟨hn,hw⟩,he⟩
  have hCov:=periodicParameter_covering_no_multiplier_one hd hn hSimple
  have haU:a∈U:=P.source ▸ hAvoid 0
  let v₀:periodicParameterMarks d n U:=⟨(a,z),haU,hZ⟩
  let Q:C(unitInterval,U):=⟨fun t=>⟨P t,hAvoid t⟩,P.continuous.subtype_mk _⟩
  have h0:Q 0=F v₀:=Subtype.ext P.source
  let Z₀:=hCov.liftPath Q v₀ h0
  have hZ₀(t:unitInterval):F (Z₀ t)=Q t:=congrFun (hCov.liftPath_lifts Q v₀ h0) t
  refine ⟨fun t=>(Z₀ t).1.2,continuous_snd.comp (continuous_subtype_val.comp Z₀.continuous),?_,?_⟩
  · exact congrArg (fun v:periodicParameterMarks d n U=>v.1.2) (hCov.liftPath_zero Q v₀ h0)
  · intro t
    have he:(Z₀ t).1.1=P t:=congrArg Subtype.val (hZ₀ t)
    exact he ▸ (Z₀ t).2.2

end GeneralMultibrot.ActualNoDecorationPeriodicCover
