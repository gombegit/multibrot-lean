/-
Private GeneralMultibrot research development.
Proper exact periodic marked multiplier map away from multiplier one.
The source is the actual (parameter, periodic point) relation, not an
abstract algebraic multiplier polynomial with possible spurious roots.
-/
module

public import GeneralMultibrot.UnboundedSatelliteChildChart
public import GeneralMultibrot.MultiplierCovering
public import GeneralMultibrot.LocalPeriodicMultiplier

@[expose] public section

noncomputable section

open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedMarkedMultiplierCover
open UnboundedParameterChart UnboundedSatelliteChildChart

def markedMultiplier (d n : ℕ) (v : ℂ × ℂ) : ℂ := cycleMultiplier d v.1 v.2 n

def exactMarkedLocus (d n : ℕ) (U : Set ℂ) : Set (ℂ × ℂ) :=
  {v | ExactPeriodicPoint d v.1 v.2 n ∧ markedMultiplier d n v∈U}

theorem continuous_markedMultiplier (d n : ℕ) : Continuous (markedMultiplier d n) :=
  continuous_cycleMultiplier_joint d n

/-- Exact period cannot drop on a compact multiplier set avoiding one.
Closedness here genuinely uses the actual simple-periodic-root limit
theorem, not algebraic period equations alone. -/
theorem isClosed_exactMarkedLocus {d n : ℕ} (hn : 0<n) {K : Set ℂ}
    (hK : IsClosed K) (hK1 : (1:ℂ)∉K) :
    IsClosed (exactMarkedLocus d n K) := by
  apply closure_subset_iff_isClosed.1
  intro v hv
  let l : Filter (ℂ × ℂ) := 𝓝[exactMarkedLocus d n K] v
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have he : ∀ᶠ w in l,w∈exactMarkedLocus d n K := self_mem_nhdsWithin
  have hc : Tendsto (Prod.fst : ℂ × ℂ→ℂ) l (𝓝 v.1) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (Prod.snd : ℂ × ℂ→ℂ) l (𝓝 v.2) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hμlim : Tendsto (markedMultiplier d n) l (𝓝 (markedMultiplier d n v)) :=
    (continuous_markedMultiplier d n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hμK : markedMultiplier d n v∈K := hK.mem_of_tendsto hμlim (he.mono (fun _ h=>h.2))
  have hfixevent : (fun w : ℂ × ℂ=>orbitPoint d w.1 w.2 n)=ᶠ[l] Prod.snd :=
    he.mono (fun _ h=>h.1.periodic.2)
  have hfix : orbitPoint d v.1 v.2 n=v.2 := tendsto_nhds_unique
    (((continuous_orbitPoint_joint d n).continuousAt.tendsto.mono_left (show l≤𝓝 v from nhdsWithin_le_nhds)).congr' hfixevent) hz
  have hμne : cycleMultiplier d v.1 v.2 n≠1 := by
    intro h
    exact hK1 (h ▸ hμK)
  exact ⟨exactPeriod_limit_nonparabolic hc hz (he.mono (fun _ hw=>hw.1)) ⟨hn,hfix⟩ hμne,hμK⟩

/-- Multiplier-bounded exact marked periodic loci are compact whenever
the multiplier set is compact and avoids one. The parameter bound is
the actual escape-polynomial bound, uniform over marked roots. -/
theorem isCompact_exactMarkedLocus {d n : ℕ} (hd : 2≤d) (hn : 0<n) {K : Set ℂ}
    (hK : IsCompact K) (hK1 : (1:ℂ)∉K) :
    IsCompact (exactMarkedLocus d n K) := by
  obtain ⟨B,hB⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨R,hR⟩ := periodic_multiplier_large_parameter hd hn B
  let R' := max 2 R
  apply IsCompact.of_isClosed_subset ((isCompact_closedBall (0:ℂ) R').prod (isCompact_closedBall (0:ℂ) R'))
    (isClosed_exactMarkedLocus hn hK.isClosed hK1)
  intro v hv
  have hc : ‖v.1‖≤R := by
    by_contra! hc
    have hμ := hR v.1 v.2 hc hv.1.periodic
    have hcμ : ‖markedMultiplier d n v‖≤B := mem_closedBall_zero_iff.1 (hB hv.2)
    exact (not_le_of_gt hμ) hcμ
  have hz : ‖v.2‖≤max 2 ‖v.1‖ := norm_periodicPoint_le_max hd hv.1.periodic
  exact ⟨mem_closedBall_zero_iff.2 (hc.trans (le_max_right _ _)),
    mem_closedBall_zero_iff.2 (hz.trans (max_le_max le_rfl hc))⟩

def markedMultiplierMap (d n : ℕ) (U : Set ℂ) : exactMarkedLocus d n U→U :=
  fun v=>⟨markedMultiplier d n v.1,v.2.2⟩

theorem continuous_markedMultiplierMap (d n : ℕ) (U : Set ℂ) :
    Continuous (markedMultiplierMap d n U) :=
  Continuous.subtype_mk ((continuous_markedMultiplier d n).comp continuous_subtype_val) _

/-- The full actual exact marked multiplier relation is proper over
every region avoiding one, without boundedness or openness assumptions
on that target region. -/
theorem proper_markedMultiplierMap {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {U : Set ℂ} (hU1 : (1:ℂ)∉U) : IsProperMap (markedMultiplierMap d n U) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_markedMultiplierMap d n U,?_⟩
  intro K hK
  let K' := ((↑):U→ℂ) '' K
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  have hK'U : K'⊆U := by rintro _ ⟨v,hv,rfl⟩;exact v.2
  have hK1 : (1:ℂ)∉K' := fun hx=>hU1 (hK'U hx)
  have hc := isCompact_exactMarkedLocus hd hn hK' hK1
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq : ((↑):exactMarkedLocus d n U→ℂ × ℂ) '' (markedMultiplierMap d n U ⁻¹' K)=exactMarkedLocus d n K' := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.2.1,markedMultiplierMap d n U w,hw,rfl⟩
    · rintro ⟨hv,w,hw,hwm⟩
      have hvU : v∈exactMarkedLocus d n U := ⟨hv,hK'U ⟨w,hw,hwm⟩⟩
      refine ⟨⟨v,hvU⟩,?_,rfl⟩
      change markedMultiplierMap d n U ⟨v,hvU⟩∈K
      rw [show markedMultiplierMap d n U ⟨v,hvU⟩=w from Subtype.ext hwm.symm]
      exact hw
  rwa [hEq]

/-- At every actual simple periodic mark whose multiplier derivative
is nonzero, the marked multiplier projection is a local homeomorphism.
This builds the local equivalence on the actual periodic locus. -/
theorem localHomeomorph_markedMultiplierMap {d n : ℕ} {U : Set ℂ} (hU1 : (1:ℂ)∉U)
    (hcrit : ∀ v∈exactMarkedLocus d n U, ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    IsLocalHomeomorph (markedMultiplierMap d n U) := by
  classical
  let S := exactMarkedLocus d n U
  let F := markedMultiplierMap d n U
  apply IsLocalHomeomorph.mk F
  intro v
  let c := v.1.1
  let z := v.1.2
  let μ := markedMultiplier d n v.1
  have hv : ExactPeriodicPoint d c z n := v.2.1
  have hμU : μ∈U := v.2.2
  have hm1 : cycleMultiplier d c z n≠1 := fun he=>hU1 (he ▸ hμU)
  obtain ⟨γ,hγ0,hγ,hγfix⟩ := exists_analytic_periodic_branch hv.periodic.2 hm1
  let L := fun a=>cycleMultiplier d a (γ a) n
  have hL : AnalyticAt ℂ L c := analyticAt_branch_multiplier hγ
  have hL0 : L c=μ := by unfold L;rw [hγ0];rfl
  have hLd : deriv L c≠0 := hcrit v.1 v.2 γ hγ0 hγ hγfix
  let I := hL.hasStrictDerivAt.localInverse L (deriv L c) c hLd
  have hI : AnalyticAt ℂ I μ := hL0 ▸ hL.analyticAt_localInverse hLd
  have hI0 : I μ=c := hL0 ▸ (hL.hasStrictDerivAt.eventually_left_inverse hLd).self_of_nhds
  have hleft : ∀ᶠ a in 𝓝 c,I (L a)=a := hL.hasStrictDerivAt.eventually_left_inverse hLd
  have hright : ∀ᶠ w in 𝓝 μ,L (I w)=w := hL0 ▸ hL.hasStrictDerivAt.eventually_right_inverse hLd
  have hγexact := exactPeriod_persists_branch hv hγ0 hγ.continuousAt hγfix
  have hC : Tendsto (Prod.fst : ℂ × ℂ→ℂ) (𝓝 v.1) (𝓝 c) := continuous_fst.continuousAt.tendsto
  have hZ : Tendsto (Prod.snd : ℂ × ℂ→ℂ) (𝓝 v.1) (𝓝 z) := continuous_snd.continuousAt.tendsto
  have hγlim : Tendsto (fun a : ℂ × ℂ=>γ a.1) (𝓝 v.1) (𝓝 z) := hγ0 ▸ hγ.continuousAt.tendsto.comp hC
  have hnear := (hC.prodMk_nhds (hZ.prodMk_nhds hγlim)).eventually (simplePeriodic_unique_near hm1)
  have hEq : ∀ᶠ a : ℂ × ℂ in 𝓝 v.1, I (L a.1)=a.1 ∧
      (orbitPoint d a.1 a.2 n=a.2 → a.2=γ a.1) := by
    filter_upwards [hC.eventually hleft,hnear,hC.eventually hγfix] with a ha hn hf
    exact ⟨ha,fun hh=>hn hh hf⟩
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hEq
  have hIlim : Tendsto I (𝓝 μ) (𝓝 c) := hI0 ▸ hI.continuousAt.tendsto
  let J0 := fun w : ℂ=>(I w,γ (I w))
  have hJlim : Tendsto J0 (𝓝 μ) (𝓝 v.1) := by
    have hh : Tendsto (fun w : ℂ=>γ (I w)) (𝓝 μ) (𝓝 z) := hγ0 ▸ hγ.continuousAt.tendsto.comp hIlim
    exact hIlim.prodMk_nhds hh
  have hJnear := hJlim.eventually (ball_mem_nhds v.1 hδ)
  have hJan : AnalyticAt ℂ (fun w=>γ (I w)) μ := hγ.comp_of_eq hI hI0
  obtain ⟨ε,hε,Hε⟩ := Metric.eventually_nhds_iff_ball.1
    (hright.and (hIlim.eventually hγexact |>.and (hJnear.and (hI.eventually_analyticAt.and hJan.eventually_analyticAt))))
  let W : Set U := ((↑):U→ℂ) ⁻¹' ball μ ε
  let V : Set S := ((↑):S→ℂ × ℂ) ⁻¹' ball v.1 δ ∩ F ⁻¹' W
  have hW : IsOpen W := isOpen_ball.preimage continuous_subtype_val
  have hV : IsOpen V := (isOpen_ball.preimage continuous_subtype_val).inter (hW.preimage (continuous_markedMultiplierMap d n U))
  have hJ0S : ∀ w∈W,J0 w.1∈S := by
    intro w hw
    have hh := Hε w.1 hw
    refine ⟨hh.2.1,?_⟩
    change L (I w.1)∈U
    rw [hh.1]
    exact w.2
  let J : U→S := fun w=>if hw : w∈W then ⟨J0 w.1,hJ0S w hw⟩ else v
  have hJval : ∀ w∈W,(J w).1=J0 w.1 := by
    intro w hw
    unfold J
    rw [dite_eq_left hw]
  have hFJ : ∀ w∈W,F (J w)=w := by
    intro w hw
    apply Subtype.ext
    change markedMultiplier d n (J w).1=w.1
    rw [hJval w hw]
    exact (Hε w.1 hw).1
  have hJV : ∀ w∈W,J w∈V := by
    intro w hw
    exact ⟨by change (J w).1∈ball v.1 δ;rw [hJval w hw];exact (Hε w.1 hw).2.2.1,by change F (J w)∈W;rw [hFJ w hw]; exact hw⟩
  have hJF : ∀ a∈V,J (F a)=a := by
    intro a ha
    apply Subtype.ext
    have hh := Hδ a.1 ha.1
    have hz' : a.1.2=γ a.1.1 := hh.2 a.2.1.periodic.2
    have hL' : L a.1.1=(F a).1 := by unfold L;rw [← hz'];rfl
    rw [hJval (F a) ha.2]
    unfold J0
    rw [← hL',hh.1,← hz']
  have hJcont : ContinuousOn J W := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.2
    have hh : ContinuousOn J0 (ball μ ε) := by
      intro w hw
      have hw' := (Hε w hw).2.2.2
      exact (hw'.1.continuousAt.prodMk hw'.2.continuousAt).continuousWithinAt
    exact (hh.comp continuous_subtype_val.continuousOn (fun w hw=>hw)).congr hJval
  let e : OpenPartialHomeomorph S U := {
    toFun := F
    invFun := J
    source := V
    target := W
    map_source' := by intro x h; exact h.2
    map_target' := hJV
    left_inv' := hJF
    right_inv' := hFJ
    continuousOn_toFun := (continuous_markedMultiplierMap d n U).continuousOn
    continuousOn_invFun := hJcont
    open_source := hV
    open_target := hW }
  refine ⟨e,?_,fun _ _=>rfl⟩
  exact ⟨mem_ball_self hδ,mem_ball_self hε⟩

/-- Actual proper exact marked multiplier covering over every region
away from multiplier one with no critical multipliers.  This is the
global covering consequence of a period-uniform noncriticality theorem;
noncriticality itself is stated separately, not silently assumed. -/
theorem markedMultiplier_covering {d n : ℕ} (hd : 2≤d) (hn : 0<n) {U : Set ℂ}
    (hU1 : (1:ℂ)∉U)
    (hcrit : ∀ v∈exactMarkedLocus d n U, ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    IsCoveringMap (markedMultiplierMap d n U) := by
  let F := markedMultiplierMap d n U
  have hproper := proper_markedMultiplierMap hd hn hU1
  have hlocal := localHomeomorph_markedMultiplierMap hU1 hcrit
  have hfinite : ∀ y∈(univ : Set U),(F⁻¹'{y}).Finite := by
    intro y _
    have hc := hproper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hc.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl (fun x _=>?_))
    obtain ⟨φ,hφ,h⟩ := hlocal x
    exact ⟨φ,hφ,h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfinite
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hlocal).mono (subset_univ _))

/-- A continuous branch of actual exact periodic marks over an analytic
multiplier map is analytic wherever that actual local multiplier
derivative is nonzero. -/
theorem analytic_actual_mark_lift {d n : ℕ} {U : Set ℂ} (hU1 : (1:ℂ)∉U)
    (hcrit : ∀ v∈exactMarkedLocus d n U, ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0)
    {W : Set ℂ} (hW : IsOpen W) {C Z L : ℂ→ℂ}
    (hC : ContinuousOn C W) (hZ : ContinuousOn Z W) (hL : AnalyticOnNhd ℂ L W)
    (hmarks : ∀ w∈W, ExactPeriodicPoint d (C w) (Z w) n ∧ cycleMultiplier d (C w) (Z w) n=L w)
    (hLU : MapsTo L W U) :
    AnalyticOnNhd ℂ C W ∧ AnalyticOnNhd ℂ Z W := by
  have H : ∀ w∈W, AnalyticAt ℂ C w ∧ AnalyticAt ℂ Z w := by
    intro w hw
    let c := C w
    let z := Z w
    have hc := hC.continuousAt (hW.mem_nhds hw)
    have hz := hZ.continuousAt (hW.mem_nhds hw)
    have hper := (hmarks w hw).1
    have hm1 : cycleMultiplier d c z n≠1 := by rw [(hmarks w hw).2]; exact fun he=>hU1 (he ▸ hLU hw)
    obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hper.periodic.2 hm1
    let M := fun a=>cycleMultiplier d a (γ a) n
    have hM : AnalyticAt ℂ M c := analyticAt_branch_multiplier hγ
    have hM0 : M c=L w := by unfold M;rw [hγ0];exact (hmarks w hw).2
    have hMd : deriv M c≠0 := hcrit (c,z) ⟨hper,by change cycleMultiplier d (C w) (Z w) n∈U;rw [(hmarks w hw).2];exact hLU hw⟩ γ hγ0 hγ hfix
    let I := hM.hasStrictDerivAt.localInverse M (deriv M c) c hMd
    have hI : AnalyticAt ℂ I (L w) := hM0 ▸ hM.analyticAt_localInverse hMd
    have hIleft : ∀ᶠ a in 𝓝 c,I (M a)=a := hM.hasStrictDerivAt.eventually_left_inverse hMd
    have hγlim : Tendsto (fun a=>γ (C a)) (𝓝 w) (𝓝 z) := by unfold z;rw [← hγ0];exact hγ.continuousAt.tendsto.comp hc.tendsto
    have hnear := (hc.tendsto.prodMk_nhds (hz.tendsto.prodMk_nhds hγlim)).eventually (simplePeriodic_unique_near hm1)
    have hEvent : ∀ᶠ a in 𝓝 w,Z a=γ (C a) ∧ I (L a)=C a := by
      filter_upwards [hnear,hc.tendsto.eventually hfix,hc.tendsto.eventually hIleft,hW.eventually_mem hw] with a ha hf hi hwa
      have he := ha (hmarks a hwa).1.periodic.2 hf
      have hm : M (C a)=L a := by unfold M;rw [← he];exact (hmarks a hwa).2
      exact ⟨he,hm ▸ hi⟩
    have hCa : AnalyticAt ℂ C w := (hI.comp (hL w hw)).congr (hEvent.mono (fun _ h=>h.2))
    have hZa : AnalyticAt ℂ Z w := (hγ.comp hCa).congr (hEvent.mono (fun _ h=>h.1.symm))
    exact ⟨hCa,hZa⟩
  exact ⟨fun w hw=>(H w hw).1,fun w hw=>(H w hw).2⟩

/-- Holomorphic lifting of the actual exact marked periodic relation
over a convex domain, through the genuine proper covering.  No
parameter-plane continuation is hidden in the assumptions. -/
theorem actual_mark_lift_on_convex {d n : ℕ} (hd : 2≤d) (hn : 0<n) {U : Set ℂ} (hU1 : (1:ℂ)∉U)
    (hcrit : ∀ v∈exactMarkedLocus d n U, ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0)
    {W : Set ℂ} (hW : IsOpen W) (hWcv : Convex ℝ W) {L : ℂ→ℂ}
    (hL : AnalyticOnNhd ℂ L W) (hLU : MapsTo L W U) {w0 c0 z0 : ℂ}
    (hw0 : w0∈W) (hz0 : ExactPeriodicPoint d c0 z0 n)
    (hm0 : cycleMultiplier d c0 z0 n=L w0) :
    ∃ C Z : ℂ→ℂ, AnalyticOnNhd ℂ C W ∧ AnalyticOnNhd ℂ Z W ∧ C w0=c0 ∧ Z w0=z0 ∧
      ∀ w∈W, ExactPeriodicPoint d (C w) (Z w) n ∧ cycleMultiplier d (C w) (Z w) n=L w := by
  classical
  let S := exactMarkedLocus d n U
  let v0 : S := ⟨(c0,z0),hz0,by change cycleMultiplier d c0 z0 n∈U;rw [hm0];exact hLU hw0⟩
  let _ : ContractibleSpace W := hWcv.contractibleSpace ⟨w0,hw0⟩
  let _ : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  let f : C(W,U) := ⟨fun w=>⟨L w.1,hLU w.2⟩,
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hL.continuousOn) _⟩
  have hf0 : markedMultiplierMap d n U v0=f ⟨w0,hw0⟩ := Subtype.ext hm0
  obtain ⟨G,hG,_⟩ := (markedMultiplier_covering hd hn hU1 hcrit).existsUnique_continuousMap_lifts
    f ⟨w0,hw0⟩ v0 hf0
  let C := fun w : ℂ=>if hw : w∈W then (G ⟨w,hw⟩).1.1 else 0
  let Z := fun w : ℂ=>if hw : w∈W then (G ⟨w,hw⟩).1.2 else 0
  have hCv : ∀ (w:ℂ) (hw:w∈W), C w=(G ⟨w,hw⟩).1.1 := fun w hw=>by unfold C;rw [dite_eq_left hw]
  have hZv : ∀ (w:ℂ) (hw:w∈W), Z w=(G ⟨w,hw⟩).1.2 := fun w hw=>by unfold Z;rw [dite_eq_left hw]
  have hCc : ContinuousOn C W := by
    apply continuousOn_iff_continuous_domRestrict.2
    have h : Continuous (fun w:W=>(G w).1.1) := continuous_fst.comp (continuous_subtype_val.comp G.continuous)
    exact h.congr (fun w=>(hCv w.1 w.2).symm)
  have hZc : ContinuousOn Z W := by
    apply continuousOn_iff_continuous_domRestrict.2
    have h : Continuous (fun w:W=>(G w).1.2) := continuous_snd.comp (continuous_subtype_val.comp G.continuous)
    exact h.congr (fun w=>(hZv w.1 w.2).symm)
  have hC0 : C w0=c0 := by rw [hCv w0 hw0,hG.1]
  have hZ0 : Z w0=z0 := by rw [hZv w0 hw0,hG.1]
  have hmark : ∀ w∈W,ExactPeriodicPoint d (C w) (Z w) n ∧ cycleMultiplier d (C w) (Z w) n=L w := by
    intro w hw
    rw [hCv w hw,hZv w hw]
    exact ⟨(G ⟨w,hw⟩).2.1,congrArg (fun g : W→U=>(g ⟨w,hw⟩).1) hG.2⟩
  have hA := analytic_actual_mark_lift hU1 hcrit hW hCc hZc hL hmark hLU
  exact ⟨C,Z,hA.1,hA.2,hC0,hZ0,hmark⟩

/-- Even at multiplier one, the finitely many actual periodic marks
over that value are isolated in the joint parameter/dynamical plane. -/
theorem finite_periodic_mark_multiplier_fiber {d n : ℕ} (hd : 2≤d) (hn : 0<n) (μ : ℂ) :
    Set.Finite {v : ℂ × ℂ | PeriodicPointOfPeriod d v.1 v.2 n ∧ markedMultiplier d n v=μ} := by
  let A := {a : ℂ | ∃ z : ℂ, PeriodicPointOfPeriod d a z n ∧ cycleMultiplier d a z n=μ}
  have hA : A.Finite := finite_parameters_of_period_multiplier hd hn μ
  let B := fun a : ℂ=>{z : ℂ | orbitPoint d a z n=z}
  have hB : ∀ a : ℂ,(B a).Finite := by
    intro a
    have hh := Polynomial.finite_setOfPred_isRoot (monic_formalPeriodicEquation hd hn a).ne_zero
    exact hh.subset (fun z hz=>by
      change (formalOrbit d a n-Polynomial.X).eval z=0
      rw [Polynomial.eval_sub,eval_formalOrbit,Polynomial.eval_X,show orbitPoint d a z n=z from hz,sub_self])
  have hfin := hA.biUnion (t:=fun a=>(Prod.mk a) '' B a) (fun a _=>(hB a).image _)
  apply hfin.subset
  intro v hv
  exact mem_iUnion.2 ⟨v.1,mem_iUnion.2 ⟨⟨v.2,hv.1,hv.2⟩,v.2,hv.1.2,rfl⟩⟩

/-- Small jointly marked neighborhoods of an actual multiplier-one
periodic point have a sphere across which no sufficiently near-one
actual periodic multiplier can pass. The radius may depend on this
particular cycle; it is used only to kill local parameter monodromy. -/
theorem actual_neutral_mark_sphere_gap {d n : ℕ} (hd : 2≤d) (hn : 0<n) {v0 : ℂ × ℂ}
    {V : Set (ℂ × ℂ)} (hV : V∈𝓝 v0) :
    ∃ r ε : ℝ, 0<r ∧ 0<ε ∧ closedBall v0 r⊆V ∧
      ∀ v∈sphere v0 r,PeriodicPointOfPeriod d v.1 v.2 n→ε≤‖markedMultiplier d n v-1‖ := by
  let A := {v : ℂ × ℂ | PeriodicPointOfPeriod d v.1 v.2 n ∧ markedMultiplier d n v=1}
  have hA : A.Finite := finite_periodic_mark_multiplier_fiber hd hn 1
  let A' := A\{v0}
  have hA' : A'.Finite := hA.subset sdiff_subset
  have hv0 : v0∈A'ᶜ := by simp [A']
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hA'.isClosed.isOpen_compl.mem_nhds hv0))
  let r := δ/2
  have hr : 0<r := by unfold r;positivity
  have hrδ : r<δ := by unfold r;linarith
  have hRV : closedBall v0 r⊆V := fun v hv=>(Hδ (mem_ball.2 ((mem_closedBall.1 hv).trans_lt hrδ))).1
  let S := sphere v0 r∩{v : ℂ × ℂ | orbitPoint d v.1 v.2 n=v.2}
  have hS : IsCompact S := (isCompact_sphere v0 r).inter_right (isClosed_eq (continuous_orbitPoint_joint d n) continuous_snd)
  have hNo : ∀ v∈S,0<‖markedMultiplier d n v-1‖ := by
    intro v hv
    apply norm_pos_iff.2
    intro hm0
    have he : markedMultiplier d n v=1 := sub_eq_zero.1 hm0
    have hvA : v∈A := ⟨⟨hn,hv.2⟩,he⟩
    have hvB : v∈ball v0 δ := mem_ball.2 ((mem_sphere.1 hv.1).trans_lt hrδ)
    have hvnot := (Hδ hvB).2
    have hvne : v≠v0 := by
      intro heq
      have hh := mem_sphere.1 hv.1
      rw [heq,dist_self] at hh
      exact hr.ne' hh.symm
    exact hvnot ⟨hvA,hvne⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨v,hv,hmin⟩ := hS.exists_isMinOn hSne ((continuous_markedMultiplier d n).sub continuous_const).norm.continuousOn
    refine ⟨r,‖markedMultiplier d n v-1‖,hr,hNo v hv,hRV,?_⟩
    intro w hw hper
    exact hmin ⟨hw,hper.2⟩
  · refine ⟨r,1,hr,by norm_num,hRV,?_⟩
    intro v hv hper
    exact False.elim (hSne ⟨v,hv,hper.2⟩)

/-- A connected actual continuation cannot leave the marked
neighborhood while its multiplier stays on the small-near-one side
of the preceding sphere gap. -/
theorem actual_mark_connected_confined {d n : ℕ} {v0 : ℂ × ℂ} {r ε : ℝ}
    (hgap : ∀ v∈sphere v0 r,PeriodicPointOfPeriod d v.1 v.2 n→ε≤‖markedMultiplier d n v-1‖)
    {S : Set (ℂ × ℂ)} (hS : IsPreconnected S) (hstart : (S∩ball v0 r).Nonempty)
    (hsmall : ∀ v∈S,PeriodicPointOfPeriod d v.1 v.2 n ∧ ‖markedMultiplier d n v-1‖<ε) :
    S⊆ball v0 r := by
  apply hS.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
    (disjoint_left.2 (fun _ ha hb=>hb (ball_subset_closedBall ha))) _ hstart
  intro v hv
  have hdist : dist v v0≠r := fun he=>(not_le_of_gt (hsmall v hv).2) (hgap v (mem_sphere.2 he) (hsmall v hv).1)
  rcases lt_or_gt_of_ne hdist with h | h
  · exact Or.inl (mem_ball.2 h)
  · exact Or.inr (fun hcl=>(not_le_of_gt h) (mem_closedBall.1 hcl))

def logHalfPlane (R : ℝ) : Set ℂ := {w | w.re<Real.log R}

def logTurn : ℂ := 2*(Real.pi:ℂ)*Complex.I

theorem logHalfPlane_open (R : ℝ) : IsOpen (logHalfPlane R) :=
  isOpen_lt Complex.continuous_re continuous_const

theorem logHalfPlane_convex (R : ℝ) : Convex ℝ (logHalfPlane R) :=
  (convex_Iio (Real.log R)).linear_preimage Complex.reCLM.toLinearMap

theorem logHalfPlane_mem_iff {R : ℝ} (hR : 0<R) (w : ℂ) :
    w∈logHalfPlane R ↔ ‖Complex.exp w‖<R := by
  change w.re<Real.log R ↔ _
  rw [Complex.norm_exp,← Real.exp_log hR,Real.exp_lt_exp,Real.log_exp]

theorem logTurn_re : logTurn.re=0 := by unfold logTurn; simp [Complex.mul_re,Complex.mul_im]

theorem logTurn_shift {R : ℝ} {w : ℂ} (hw : w∈logHalfPlane R) : w+logTurn∈logHalfPlane R := by
  change (w+logTurn).re<Real.log R
  rwa [Complex.add_re,logTurn_re,add_zero]

theorem logTurn_sub {R : ℝ} {w : ℂ} (hw : w∈logHalfPlane R) : w-logTurn∈logHalfPlane R := by
  change (w-logTurn).re<Real.log R
  rwa [Complex.sub_re,logTurn_re,sub_zero]

theorem logTurn_real_path {R : ℝ} {w : ℂ} (hw : w∈logHalfPlane R) (t : ℝ) :
    w+(t:ℂ)*logTurn∈logHalfPlane R := by
  change (w+(t:ℂ)*logTurn).re<Real.log R
  rwa [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,logTurn_re,mul_zero,zero_mul,sub_zero,add_zero]

/-- Local parameter uniqueness at a neutral marked point kills the
parameter monodromy of a global actual marked lift. The dynamical
point itself may have nontrivial monodromy; this theorem does not
assert otherwise. -/
theorem actual_log_lift_parameter_period {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {R : ℝ} (_hR : 0<R) {v0 : ℂ × ℂ}
    (hper0 : PeriodicPointOfPeriod d v0.1 v0.2 n) (hm0 : markedMultiplier d n v0=1) :
    ∃ r ε : ℝ, 0<r ∧ 0<ε ∧
      ∀ C Z : ℂ→ℂ, AnalyticOnNhd ℂ C (logHalfPlane R) → AnalyticOnNhd ℂ Z (logHalfPlane R) →
      (∀ w∈logHalfPlane R,ExactPeriodicPoint d (C w) (Z w) n ∧
        cycleMultiplier d (C w) (Z w) n=1+Complex.exp w) →
      (∃ w0∈logHalfPlane R, (C w0,Z w0)∈ball v0 r ∧ ‖Complex.exp w0‖<ε) →
      ∀ w∈logHalfPlane R,C (w+logTurn)=C w := by
  have hmN : ‖cycleMultiplier d v0.1 v0.2 n‖=1 := by change ‖markedMultiplier d n v0‖=1;rw [hm0,norm_one]
  obtain ⟨V,hV,HU⟩ := LocalPeriodicMultiplier.local_neutral_multiplier_parameter_unique hd hper0 hmN
  obtain ⟨r,ε,hr,hε,hRV,hgap⟩ := actual_neutral_mark_sphere_gap hd hn hV
  refine ⟨r,ε,hr,hε,?_⟩
  intro C Z hC hZ hmarks hstart
  obtain ⟨w0,hw0,hball,hsmall⟩ := hstart
  let W := logHalfPlane R
  let B := fun w : ℂ=>(C w,Z w)
  let p := fun t : ℝ=>w0+(t:ℂ)*logTurn
  have hpmap : MapsTo p (Icc (0:ℝ) 1) W := fun t _=>logTurn_real_path hw0 t
  have hpcont : Continuous p := by unfold p;fun_prop
  have hBcont : ContinuousOn B W := hC.continuousOn.prodMk hZ.continuousOn
  let S := (B ∘ p) '' Icc (0:ℝ) 1
  have hS : IsPreconnected S := isPreconnected_Icc.image _ (hBcont.comp hpcont.continuousOn hpmap)
  have hp0 : p 0=w0 := by simp [p]
  have hp1 : p 1=w0+logTurn := by simp [p]
  have hstartS : (S∩ball v0 r).Nonempty :=
    ⟨B w0,⟨0,by norm_num,by rw [Function.comp_apply,hp0]⟩,hball⟩
  have hSsmall : ∀ v∈S,PeriodicPointOfPeriod d v.1 v.2 n ∧ ‖markedMultiplier d n v-1‖<ε := by
    rintro v ⟨t,ht,rfl⟩
    have hmark := hmarks (p t) (hpmap ht)
    refine ⟨hmark.1.periodic,?_⟩
    change ‖cycleMultiplier d (C (p t)) (Z (p t)) n-1‖<ε
    rw [hmark.2,show 1+Complex.exp (p t)-1=Complex.exp (p t) by ring]
    have hreal : (p t).re=w0.re := by simp [p,Complex.add_re,Complex.mul_re,logTurn_re]
    rwa [Complex.norm_exp,hreal,← Complex.norm_exp]
  have hconf := actual_mark_connected_confined hgap hS hstartS hSsmall
  have hball1 : B (w0+logTurn)∈ball v0 r := hconf ⟨1,by norm_num,by rw [Function.comp_apply,hp1]⟩
  have hB0 : ContinuousAt B w0 := (hC w0 hw0).continuousAt.prodMk (hZ w0 hw0).continuousAt
  have hshift : AnalyticAt ℂ (fun w : ℂ=>w+logTurn) w0 := analyticAt_id.fun_add analyticAt_const
  have hB1 : ContinuousAt (fun w=>B (w+logTurn)) w0 :=
    ((hC _ (logTurn_shift hw0)).continuousAt.prodMk (hZ _ (logTurn_shift hw0)).continuousAt).comp_of_eq hshift.continuousAt rfl
  have hnear0 := hB0.eventually (isOpen_ball.eventually_mem hball)
  have hnear1 := hB1.eventually (isOpen_ball.eventually_mem hball1)
  have hevent : (fun w=>C (w+logTurn))=ᶠ[𝓝 w0] C := by
    filter_upwards [hnear0,hnear1,(logHalfPlane_open R).eventually_mem hw0] with w hw hw' hww
    have h0 := hmarks w hww
    have h1 := hmarks (w+logTurn) (logTurn_shift hww)
    have he : cycleMultiplier d (C (w+logTurn)) (Z (w+logTurn)) n=cycleMultiplier d (C w) (Z w) n := by
      rw [h1.2,h0.2,show Complex.exp (w+logTurn)=Complex.exp w from Complex.exp_periodic w]
    exact HU (B (w+logTurn)) (hRV (ball_subset_closedBall hw')) (B w) (hRV (ball_subset_closedBall hw)) h1.1 h0.1 he
  have hCshift : AnalyticOnNhd ℂ (fun w=>C (w+logTurn)) W := by
    intro w hw
    exact (hC _ (logTurn_shift hw)).comp_of_eq (show AnalyticAt ℂ (fun u : ℂ=>u+logTurn) w from analyticAt_id.fun_add analyticAt_const) rfl
  exact fun w hw=>hCshift.eqOn_of_preconnected_of_eventuallyEq hC (logHalfPlane_convex R).isPreconnected hw0 hevent hw

/-- A logarithmically periodic analytic parameter lift descends to an
analytic parameter on the full punctured multiplier disk, including
the negative-real logarithmic cut. Boundedness removes the puncture. -/
theorem bounded_log_parameter_descends {R : ℝ} (hR : 0<R) {C : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (logHalfPlane R))
    (hper : ∀ w∈logHalfPlane R,C (w+logTurn)=C w)
    (hb : ∃ K : ℝ,∀ w∈logHalfPlane R,‖C w‖≤K) :
    ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧
      ∀ w∈logHalfPlane R,P (1+Complex.exp w)=C w := by
  classical
  let W := logHalfPlane R
  let C' := fun w=>if w∈W then C w else 0
  have hperiod : Function.Periodic C' logTurn := by
    intro w
    by_cases hw : w∈W
    · unfold C'
      rw [ite_eq_left (logTurn_shift hw),ite_eq_left hw,hper w hw]
    · have hw' : w+logTurn∉W := by
        intro he
        have hh := logTurn_sub he
        have eq : w+logTurn-logTurn=w := add_sub_cancel_right _ _
        exact hw (eq ▸ hh)
      unfold C'
      rw [ite_eq_right hw',ite_eq_right hw]
  have hExpEq : ∀ x∈W,∀ y∈W,Complex.exp x=Complex.exp y→C x=C y := by
    intro x hx y hy he
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    change x=y+(k:ℂ)*logTurn at hk
    have h := hperiod.int_mul k y
    change C' (y+(k:ℂ)*logTurn)=C' y at h
    rw [← hk] at h
    unfold C' at h
    rwa [ite_eq_left hx,ite_eq_left hy] at h
  let D := fun μ : ℂ=>C (Complex.log (μ-1))
  have hLog : ∀ μ∈ball (1:ℂ) R,μ≠1→Complex.log (μ-1)∈W := by
    intro μ hμ hne
    apply (logHalfPlane_mem_iff hR _).2
    rw [Complex.exp_log (sub_ne_zero.2 hne)]
    simpa only [dist_eq_norm] using mem_ball.1 hμ
  have hD : ∀ μ∈ball (1:ℂ) R,μ≠1→AnalyticAt ℂ D μ := by
    intro μ hμ hne
    let s := Complex.log (μ-1)
    let f := fun a : ℂ=>(a-1)/(μ-1)
    have hf : AnalyticAt ℂ f μ := (analyticAt_id.fun_sub analyticAt_const).fun_div analyticAt_const (sub_ne_zero.2 hne)
    have hf0 : f μ=1 := div_self (sub_ne_zero.2 hne)
    have hfSlit : f μ∈slitPlane := by rw [hf0];exact Or.inl (by norm_num : (0:ℝ)<1)
    let Q := fun a=>s+Complex.log (f a)
    have hQ : AnalyticAt ℂ Q μ := analyticAt_const.fun_add (hf.clog hfSlit)
    have hQ0 : Q μ=s := by unfold Q;rw [hf0,Complex.log_one,add_zero]
    have hCQ : AnalyticAt ℂ (C ∘ Q) μ := (hC s (hLog μ hμ hne)).comp_of_eq hQ hQ0
    apply hCQ.congr
    filter_upwards [isOpen_ball.eventually_mem hμ,(isOpen_ne : IsOpen {a : ℂ | a≠1}).eventually_mem hne] with a ha han
    have hfne : f a≠0 := div_ne_zero (sub_ne_zero.2 han) (sub_ne_zero.2 hne)
    have hExp : Complex.exp (Q a)=a-1 := by
      unfold Q s f
      rw [Complex.exp_add,Complex.exp_log (sub_ne_zero.2 hne),Complex.exp_log hfne]
      change (μ-1)*((a-1)/(μ-1))=a-1
      rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.2 hne)]
    have hQw : Q a∈W := (logHalfPlane_mem_iff hR _).2 (by rw [hExp];simpa only [dist_eq_norm] using mem_ball.1 ha)
    exact hExpEq (Q a) hQw (Complex.log (a-1)) (hLog a ha han) (hExp.trans (Complex.exp_log (sub_ne_zero.2 han)).symm)
  have hDd : DifferentiableOn ℂ D (ball (1:ℂ) R\{1}) := fun μ hμ=>
    (hD μ hμ.1 hμ.2).differentiableAt.differentiableWithinAt
  obtain ⟨K,hK⟩ := hb
  have hBd : BddAbove (norm ∘ D '' (ball (1:ℂ) R\{1})) :=
    ⟨K,by rintro _ ⟨μ,hμ,rfl⟩;exact hK _ (hLog μ hμ.1 hμ.2)⟩
  let P := Function.update D 1 (limUnder (𝓝[≠] (1:ℂ)) D)
  have hPd : DifferentiableOn ℂ P (ball (1:ℂ) R) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hR) hDd hBd
  refine ⟨P,hPd.analyticOnNhd isOpen_ball,?_⟩
  intro w hw
  have he : Complex.exp w≠0 := Complex.exp_ne_zero w
  have hne : 1+Complex.exp w≠1 := by intro hh;apply he;linear_combination hh
  have hμ : 1+Complex.exp w∈ball (1:ℂ) R := by
    rw [mem_ball,dist_eq_norm,show 1+Complex.exp w-1=Complex.exp w by ring]
    exact (logHalfPlane_mem_iff hR _).1 hw
  have hLogw := hLog (1+Complex.exp w) hμ hne
  unfold P D
  rw [Function.update_of_ne hne,show 1+Complex.exp w-1=Complex.exp w by ring]
  have hLw : Complex.log (Complex.exp w)∈W := by simpa only [show 1+Complex.exp w-1=Complex.exp w by ring] using hLogw
  exact hExpEq _ hLw w hw (Complex.exp_log he)

/-- Over any noncritical punctured multiplier disk around one, a
genuine actual marked lift that starts sufficiently close to the
chosen neutral mark admits a holomorphic parameter continuation on
the whole disk. This is the complete covering/monodromy/removable
singularity implication of the uniform derivative theorem, whose
difficult exterior noncriticality remains explicitly separate. -/
theorem actual_neutral_parameter_continuation {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {R : ℝ} (hR : 0<R) {v0 : ℂ × ℂ}
    (hper0 : PeriodicPointOfPeriod d v0.1 v0.2 n) (hm0 : markedMultiplier d n v0=1)
    (hcrit : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}), ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    ∃ r ε : ℝ,0<r ∧ 0<ε ∧
      ∀ w0∈logHalfPlane R,∀ v∈ball v0 r,
      ExactPeriodicPoint d v.1 v.2 n → markedMultiplier d n v=1+Complex.exp w0 →
      ‖Complex.exp w0‖<ε →
      ∃ P C Z : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧
        AnalyticOnNhd ℂ C (logHalfPlane R) ∧ AnalyticOnNhd ℂ Z (logHalfPlane R) ∧
        C w0=v.1 ∧ Z w0=v.2 ∧
        (∀ w∈logHalfPlane R,ExactPeriodicPoint d (C w) (Z w) n ∧ cycleMultiplier d (C w) (Z w) n=1+Complex.exp w ∧
          P (1+Complex.exp w)=C w) := by
  obtain ⟨r,ε,hr,hε,hMon⟩ := actual_log_lift_parameter_period hd hn hR hper0 hm0
  refine ⟨r,ε,hr,hε,?_⟩
  intro w0 hw0 v hv hvper hvμ hsmall
  let W := logHalfPlane R
  let U := ball (1:ℂ) R\{1}
  let L := fun w : ℂ=>1+Complex.exp w
  have hU1 : (1:ℂ)∉U := fun h=>h.2 rfl
  have hLa : AnalyticOnNhd ℂ L W := fun _ _=>analyticAt_const.fun_add analyticAt_cexp
  have hLU : MapsTo L W U := by
    intro w hw
    refine ⟨?_,?_⟩
    · rw [mem_ball,dist_eq_norm,show L w-1=Complex.exp w by unfold L;ring]
      exact (logHalfPlane_mem_iff hR _).1 hw
    · intro h
      apply Complex.exp_ne_zero w
      change 1+Complex.exp w=1 at h
      linear_combination h
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hMarks⟩ :=
    actual_mark_lift_on_convex hd hn hU1 hcrit (logHalfPlane_open R) (logHalfPlane_convex R)
      hLa hLU hw0 hvper hvμ
  have hPer := hMon C Z hC hZ hMarks ⟨w0,hw0,by rw [hC0,hZ0];exact hv,hsmall⟩
  obtain ⟨K,hK⟩ := periodic_multiplier_large_parameter hd hn (1+R)
  have hBound : ∀ w∈W,‖C w‖≤K := by
    intro w hw
    by_contra! hc
    have hh := hK _ _ hc (hMarks w hw).1.periodic
    rw [(hMarks w hw).2] at hh
    have hnorm : ‖(1:ℂ)+Complex.exp w‖≤1+‖Complex.exp w‖ := by simpa using norm_add_le (1:ℂ) (Complex.exp w)
    exact (not_lt_of_ge (hnorm.trans (add_le_add_right ((logHalfPlane_mem_iff hR _).1 hw).le _))) hh
  obtain ⟨P,hP,hDesc⟩ := bounded_log_parameter_descends hR hC hPer ⟨K,hBound⟩
  exact ⟨P,C,Z,hP,hC,hZ,hC0,hZ0,fun w hw=>⟨(hMarks w hw).1,(hMarks w hw).2,hDesc w hw⟩⟩

/-- Degree-only elementary power distortion on a fixed neighborhood
of the unit circle. -/
theorem norm_pow_sub_pow_le_two {x y : ℂ} (hx : ‖x‖≤2) (hy : ‖y‖≤2) (m : ℕ) :
    ‖x^m-y^m‖≤(m:ℝ)*2^m*‖x-y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
      have he : x^(m+1)-y^(m+1)=x*(x^m-y^m)+(x-y)*y^m := by rw [pow_succ,pow_succ];ring
      rw [he]
      calc
        ‖x*(x^m-y^m)+(x-y)*y^m‖ ≤ ‖x*(x^m-y^m)‖+‖(x-y)*y^m‖ := norm_add_le _ _
        _ ≤ 2*((m:ℝ)*2^m*‖x-y‖)+‖x-y‖*2^m := by
          rw [norm_mul,norm_mul,norm_pow]
          gcongr
        _ ≤ ((m+1:ℕ):ℝ)*2^(m+1)*‖x-y‖ := by push_cast;rw [pow_succ];nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) m) (norm_nonneg (x-y))]

/-- The continuation just constructed is the actual hyperbolic
component chart on the entire interior cap, including all possible
marked degree-(d−1)-root values of multiplier 1. Uniformity of the
multiplier radius is exactly the explicit noncriticality hypothesis. -/
theorem actual_neutral_component_chart_continuation_regular {d n : ℕ} (hd : 2≤d) {R : ℝ} (hR : 0<R)
    {c : ℂ} (hc : c∈attractingPeriodLocus d n) (A : HyperbolicMultiplierChart d n c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hcrit : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}), ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
    ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) ∧
      (∀ μ∈ball (1:ℂ) R, μ≠1 → ∃ z : ℂ,ExactPeriodicPoint d (P μ) z n ∧ cycleMultiplier d (P μ) z n=μ) ∧
      (∀ μ∈ball (1:ℂ) R, μ≠1 → deriv P μ≠0) := by
  dsimp
  let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hD : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega)
  have hr : 0<r := lt_min (by norm_num) (div_pos hR (by positivity))
  have hPow : ∀ w∈ball ζ r,w^(d-1)∈ball (1:ℂ) R := by
    intro w hw
    have hx : ‖w‖≤2 := by
      have hh := norm_sub_le w ζ
      have he := norm_add_le (w-ζ) ζ
      rw [sub_add_cancel,hζ] at he
      have hdist : ‖w-ζ‖<r := by simpa [dist_eq_norm] using mem_ball.1 hw
      have hr2 : r≤1/2 := min_le_left _ _
      linarith
    have he := norm_pow_sub_pow_le_two hx (by rw [hζ];norm_num) (d-1)
    rw [hζpow] at he
    rw [mem_ball,dist_eq_norm]
    have hdist : ‖w-ζ‖<r := by simpa [dist_eq_norm] using mem_ball.1 hw
    have hrR : r≤R/(((d-1:ℕ):ℝ)*2^(d-1)) := min_le_right _ _
    have hden : 0<((d-1:ℕ):ℝ)*2^(d-1) := by positivity
    exact he.trans_lt ((mul_lt_mul_of_pos_left (hdist.trans_le hrR) hden).trans_eq (by field_simp))
  have hn : 0<n := by obtain ⟨z,hz,_⟩ := hc;exact hz.1
  obtain ⟨z,hz,hm,hmark⟩ := boundary_tracked_periodic_mark hd hc A hF hEq hζ
  rw [hζpow] at hm
  obtain ⟨r0,ε,hr0,hε,hContinue⟩ := actual_neutral_parameter_continuation hd hn hR (v0:=(F ζ,z)) hz hm hcrit
  let G := interiorMarkGraph A
  let l : Filter (ℂ × ℂ × ℂ) := 𝓝[G] (ζ,F ζ,z)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmark
  have hG : ∀ᶠ v in l,v∈G := self_mem_nhdsWithin
  have hWlim : Tendsto (Prod.fst : ℂ × ℂ × ℂ→ℂ) l (𝓝 ζ) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hVlim : Tendsto (Prod.snd : ℂ × ℂ × ℂ→ℂ × ℂ) l (𝓝 (F ζ,z)) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hWnear := hWlim.eventually (ball_mem_nhds ζ hr)
  have hVnear := hVlim.eventually (ball_mem_nhds (F ζ,z) hr0)
  have hPnear0 : ∀ᶠ w : ℂ in 𝓝 ζ, ‖w^(d-1)-1‖<ε := by
    have hcont : ContinuousAt (fun w : ℂ=>w^(d-1)-1) ζ := by fun_prop
    exact hcont.norm.eventually_lt continuousAt_const (by rw [hζpow,sub_self,norm_zero];exact hε)
  have hPnear := hWlim.eventually hPnear0
  have hζ0 : ζ≠0 := by intro he;rw [he,norm_zero] at hζ;norm_num at hζ
  have hWne := hWlim.eventually (isOpen_ne.mem_nhds hζ0)
  obtain ⟨u,hu,hunear,hvnear,hpm,hun⟩ := (hG.and (hWnear.and (hVnear.and (hPnear.and hWne)))).exists
  let b := u.1
  let a := u.2.1
  let μ := b^(d-1)
  have hb : b∈ball ζ r∩ball (0:ℂ) 1 := ⟨hunear,hu.1⟩
  have hb0 : b≠0 := hun
  have hμball : μ∈ball (1:ℂ) R := hPow _ hb.1
  have hμ1 : μ≠1 := by
    intro he
    have hn1 : ‖μ‖<1 := by unfold μ;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hb.2) (by omega)
    rw [he,norm_one] at hn1
    exact lt_irrefl _ hn1
  let w0 := Complex.log (μ-1)
  have hExp : Complex.exp w0=μ-1 := Complex.exp_log (sub_ne_zero.2 hμ1)
  have hw0 : w0∈logHalfPlane R := (logHalfPlane_mem_iff hR _).2 (by rw [hExp];simpa only [dist_eq_norm] using mem_ball.1 hμball)
  have hm0 : markedMultiplier d n u.2=1+Complex.exp w0 := by rw [hExp,show 1+(μ-1)=μ by ring];exact hu.2.2.2
  have hsmall : ‖Complex.exp w0‖<ε := by rw [hExp];exact hpm
  obtain ⟨P,C,Z,hP,hC,hZ,hC0,hZ0,hMarks⟩ := hContinue w0 hw0 u.2 hvnear hu.2.2.1 hm0 hsmall
  let Q := fun w : ℂ=>P (w^(d-1))
  let V := ball ζ r∩ball (0:ℂ) 1
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  have hVc : IsPreconnected V := ((convex_ball ζ r).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hQan : AnalyticOnNhd ℂ Q V := by
    intro w hw
    have hh : AnalyticAt ℂ (fun t : ℂ=>t^(d-1)) w := analyticAt_id.pow _
    exact (hP _ (hPow w hw.1)).comp_of_eq hh rfl
  have hQ0 : Q b=A.ψ b := by
    have h := (hMarks w0 hw0).2.2
    rw [hExp,show 1+(μ-1)=μ by ring,hC0,hu.2.1] at h
    exact h
  let H := connectedComponentIn (hyperbolicLocus d) c
  have hQH : ∀ᶠ w in 𝓝 b,Q w∈H := (hQan b hb).continuousAt.eventually
    (by rw [hQ0];exact (isOpen_hyperbolicComponent d c).mem_nhds (A.ψ_maps hb.2))
  have hQA : ∀ w∈V, attractingMultiplier d n (Q w)=w^(d-1) := by
    intro w hw
    let t := w^(d-1)
    have ht : t∈ball (1:ℂ) R := hPow w hw.1
    have htN : ‖t‖<1 := by unfold t;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw.2) (by omega)
    have htne : t≠1 := by intro he;rw [he,norm_one] at htN;exact lt_irrefl _ htN
    let u := Complex.log (t-1)
    have hExpU : Complex.exp u=t-1 := Complex.exp_log (sub_ne_zero.2 htne)
    have huW : u∈logHalfPlane R := (logHalfPlane_mem_iff hR _).2 (by rw [hExpU];simpa only [dist_eq_norm] using mem_ball.1 ht)
    have hm := hMarks u huW
    rw [hExpU,show 1+(t-1)=t by ring] at hm
    change attractingMultiplier d n (P t)=t
    rw [hm.2.2,attractingMultiplier_eq_of_exact_attracting hd hm.1 (by rw [hm.2.1];exact htN),hm.2.1]
  let pow := fun w : ℂ=>w^(d-1)
  have hpow : AnalyticAt ℂ pow b := (analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) b).pow (d-1)
  have hpowd : deriv pow b≠0 := by
    rw [show deriv pow b=((d-1:ℕ):ℂ)*b^((d-1)-1) from (hasDerivAt_pow _ b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hb0)
  let J := hpow.hasStrictDerivAt.localInverse pow (deriv pow b) b hpowd
  have hJleft : ∀ᶠ w in 𝓝 b,J (pow w)=w := hpow.hasStrictDerivAt.eventually_left_inverse hpowd
  have hχ0 : A.χ (Q b)=b := by rw [hQ0];exact A.left_inverse hb.2
  have hχconv : Tendsto (A.χ ∘ Q) (𝓝 b) (𝓝 b) := by
    have hχ : ContinuousAt A.χ (Q b) := A.χ_analytic _ (hQ0.symm ▸ A.ψ_maps hb.2) |>.continuousAt
    have ht := hχ.tendsto.comp (hQan b hb).continuousAt.tendsto
    rwa [hχ0] at ht
  have hLocal : Q=ᶠ[𝓝 b] A.ψ := by
    filter_upwards [hQH,hV.eventually_mem hb,hJleft,hχconv.eventually hJleft] with w hwH hw hJw hJχ
    have hχw := A.χ_maps hwH
    have hpowχ : pow (A.χ (Q w))=pow w := by
      have hh := A.normalize (A.χ (Q w)) hχw
      rw [A.right_inverse hwH,hQA w hw] at hh
      exact hh.symm
    change J (pow (A.χ (Q w)))=A.χ (Q w) at hJχ
    rw [hpowχ,hJw] at hJχ
    exact (A.right_inverse hwH).symm.trans (congrArg A.ψ hJχ.symm)
  have hMatch := hQan.eqOn_of_preconnected_of_eventuallyEq (A.ψ_analytic.mono inter_subset_right) hVc hb hLocal
  have hζC : ζ∈closure (ball (0:ℂ) 1) := by rw [closure_ball _ (by norm_num : (1:ℝ)≠0)];exact mem_closedBall_zero_iff.2 hζ.le
  let l' : Filter ℂ := 𝓝[ball (0:ℂ) 1] ζ
  have : l'.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζC
  have hQζ : AnalyticAt ℂ Q ζ := by
    have hh : AnalyticAt ℂ (fun t : ℂ=>t^(d-1)) ζ := analyticAt_id.pow _
    exact (hP _ (hPow ζ (mem_ball_self hr))).comp_of_eq hh rfl
  have hQlim : Tendsto Q l' (𝓝 (Q ζ)) := hQζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFlim : Tendsto F l' (𝓝 (F ζ)) := ((hF ζ (mem_closedBall_zero_iff.2 hζ.le)).mono ball_subset_closedBall).tendsto
  have hE : Q=ᶠ[l'] F := by
    filter_upwards [(show ∀ᶠ w in 𝓝 ζ,w∈ball ζ r from ball_mem_nhds ζ hr).filter_mono (show l'≤𝓝 ζ from nhdsWithin_le_nhds),(show ∀ᶠ w in l',w∈ball (0:ℂ) 1 from self_mem_nhdsWithin)] with w hwr hwb
    exact (hMatch ⟨hwr,hwb⟩).trans (hEq hwb).symm
  have hP1 : P 1=F ζ := by rw [← hζpow];exact tendsto_nhds_unique (hQlim.congr' hE) hFlim
  refine ⟨P,hP,hP1,hMatch,?_,?_⟩
  · intro μ hμ hne
    let t := Complex.log (μ-1)
    have hExp' : Complex.exp t=μ-1 := Complex.exp_log (sub_ne_zero.2 hne)
    have ht : t∈logHalfPlane R := (logHalfPlane_mem_iff hR _).2 (by rw [hExp'];simpa only [dist_eq_norm] using mem_ball.1 hμ)
    have h := hMarks t ht
    rw [hExp',show 1+(μ-1)=μ by ring] at h
    refine ⟨Z t,?_,?_⟩
    · rw [h.2.2];exact h.1
    · rw [h.2.2];exact h.2.1
  · intro μ hμ hne
    let t := Complex.log (μ-1)
    have hexp : Complex.exp t=μ-1 := Complex.exp_log (sub_ne_zero.2 hne)
    have ht : t∈logHalfPlane R := (logHalfPlane_mem_iff hR _).2 (by rw [hexp];simpa only [dist_eq_norm] using mem_ball.1 hμ)
    have htμ : (1:ℂ)+Complex.exp t=μ := by rw [hexp];ring
    have htMark := hMarks t ht
    have hmu : cycleMultiplier d (C t) (Z t) n=μ := htMark.2.1.trans htμ
    have hm1 : cycleMultiplier d (C t) (Z t) n≠1 := hmu.trans_ne hne
    obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch htMark.1.periodic.2 hm1
    let L := fun a : ℂ=>cycleMultiplier d a (γ a) n
    have hL : AnalyticAt ℂ L (C t) := analyticAt_branch_multiplier hγ
    have hc := (hC t ht).continuousAt
    have hz := (hZ t ht).continuousAt
    have hγlim : Tendsto (fun w=>γ (C w)) (𝓝 t) (𝓝 (Z t)) := hγ0 ▸ hγ.continuousAt.tendsto.comp hc.tendsto
    have hnear := (hc.tendsto.prodMk_nhds (hz.tendsto.prodMk_nhds hγlim)).eventually (simplePeriodic_unique_near hm1)
    have hEq' : (fun w=>L (C w))=ᶠ[𝓝 t] (fun w=>1+Complex.exp w) := by
      filter_upwards [hnear,hc.tendsto.eventually hfix,(logHalfPlane_open R).eventually_mem ht] with w hw hf hwt
      have he := hw (hMarks w hwt).1.periodic.2 hf
      unfold L
      rw [← he]
      exact (hMarks w hwt).2.1
    have hCd : deriv C t≠0 := by
      intro h0
      have h1 := hL.differentiableAt.hasDerivAt.comp t (hC t ht).differentiableAt.hasDerivAt
      have h2 := (h1.congr_of_eventuallyEq hEq'.symm).unique ((Complex.hasDerivAt_exp t).const_add 1)
      rw [h0,mul_zero] at h2
      exact Complex.exp_ne_zero _ h2.symm
    have hEq'' : (fun w=>P (1+Complex.exp w))=ᶠ[𝓝 t] C :=
      ((logHalfPlane_open R).eventually_mem ht).mono (fun w hw=>(hMarks w hw).2.2)
    have hPd : HasDerivAt P (deriv P μ) (1+Complex.exp t) := by rw [htμ];exact (hP μ hμ).differentiableAt.hasDerivAt
    have h := hPd.comp t ((Complex.hasDerivAt_exp t).const_add 1)
    have he := (h.congr_of_eventuallyEq hEq''.symm).deriv
    intro h0
    rw [h0,zero_mul] at he
    exact hCd he

theorem actual_neutral_component_chart_continuation_complete {d n : ℕ} (hd : 2≤d) {R : ℝ} (hR : 0<R)
    {c : ℂ} (hc : c∈attractingPeriodLocus d n) (A : HyperbolicMultiplierChart d n c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hcrit : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}), ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
    ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) ∧
      (∀ μ∈ball (1:ℂ) R, μ≠1 → ∃ z : ℂ,ExactPeriodicPoint d (P μ) z n ∧ cycleMultiplier d (P μ) z n=μ) := by
  obtain ⟨P,hP,hP1,hMatch,hMarks,_⟩ := actual_neutral_component_chart_continuation_regular hd hR hc A hF hEq hζ hζpow hcrit
  exact ⟨P,hP,hP1,hMatch,hMarks⟩

theorem actual_neutral_component_chart_continuation {d n : ℕ} (hd : 2≤d) {R : ℝ} (hR : 0<R)
    {c : ℂ} (hc : c∈attractingPeriodLocus d n) (A : HyperbolicMultiplierChart d n c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall (0:ℂ) 1))
    (hEq : EqOn F A.ψ (ball (0:ℂ) 1))
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hζpow : ζ^(d-1)=1)
    (hcrit : ∀ v∈exactMarkedLocus d n (ball (1:ℂ) R\{1}), ∀ γ : ℂ→ℂ, γ v.1=v.2 →
      AnalyticAt ℂ γ v.1 → (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    let r := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
    ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=F ζ ∧
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) := by
  obtain ⟨P,hP,hP1,hMatch,_⟩ := actual_neutral_component_chart_continuation_complete hd hR hc A hF hEq hζ hζpow hcrit
  exact ⟨P,hP,hP1,hMatch⟩

end GeneralMultibrot.UnboundedMarkedMultiplierCover
