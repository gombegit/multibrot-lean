/- Genuine proper marked-cycle covering on a normalized parameter collar
with inactive co-roots filled. The good locus records a local analytic
parameter identity, excluding isolated intersections of distinct branches. -/
module
public import GeneralMultibrot.UnboundedFilledMarkLocal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMarkedMultiplierCover
open GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedInactiveCorootGerm
open GeneralMultibrot.UnboundedFilledMarkLocal
namespace GeneralMultibrot.UnboundedFilledMarkCover
set_option maxHeartbeats 2000000

def goodProjection (d n:ℕ)(Ψ:ℂ→ℂ)(U:Set ℂ):GoodLocus d n Ψ U→U:=fun v=>⟨v.1.1,v.2.1⟩

lemma continuous_goodProjection (d n:ℕ)(Ψ:ℂ→ℂ)(U:Set ℂ):
    Continuous (goodProjection d n Ψ U):=Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

theorem goodProjection_proper {d n:ℕ}(hd:2≤d)(hn:0<n){Ψ:ℂ→ℂ}{U:Set ℂ}
    (hU:IsOpen U)(hΨ:AnalyticOnNhd ℂ Ψ U)
    (hAtOne:∀x∈U,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z n→cycleMultiplier d (Ψ x) z n=1→GoodMark d n Ψ x z):
    IsProperMap (goodProjection d n Ψ U):=by
  classical
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_goodProjection d n Ψ U,?_⟩
  intro K hK
  let K':Set ℂ:=((↑):U→ℂ) '' K
  have hK':IsCompact K':=hK.image continuous_subtype_val
  have hK'U:K'⊆U:=by rintro _ ⟨w,hw,rfl⟩;exact w.2
  let T: Set (ℂ × ℂ):=GoodLocus d n Ψ U ∩ Prod.fst ⁻¹' K'
  have hTC:IsClosed T:=by
    apply closure_subset_iff_isClosed.1
    intro v hv
    have hClose: v∈closure (GoodLocus d n Ψ U):=closure_mono inter_subset_left hv
    have hvK:v.1∈K':=(closure_minimal inter_subset_right (hK'.isClosed.preimage continuous_fst)) hv
    exact ⟨good_locus_relative_closed hd hn hU hΨ hAtOne hClose (hK'U hvK),hvK⟩
  have hImage:IsCompact (Ψ '' K'):=hK'.image_of_continuousOn (hΨ.continuousOn.mono hK'U)
  obtain ⟨B,hB⟩:=hImage.isBounded.subset_closedBall (0:ℂ)
  have hT:IsCompact T:=by
    apply IsCompact.of_isClosed_subset (hK'.prod (isCompact_closedBall (0:ℂ) (max 2 B))) hTC
    intro v hv
    have hbound:‖Ψ v.1‖≤B:=mem_closedBall_zero_iff.1 (hB ⟨v.1,hv.2,rfl⟩)
    have hV:=norm_periodicPoint_le_max hd hv.1.2.mark.1.periodic
    exact ⟨hv.2,mem_closedBall_zero_iff.2 (hV.trans (max_le_max le_rfl hbound))⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he:((↑):GoodLocus d n Ψ U→ℂ × ℂ) '' (goodProjection d n Ψ U ⁻¹' K)=T:=by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.2,goodProjection d n Ψ U w,hw,rfl⟩
    · rintro ⟨hv,w,hw,he⟩
      refine ⟨⟨v,hv⟩,?_,rfl⟩
      change goodProjection d n Ψ U ⟨v,hv⟩∈K
      rw [show goodProjection d n Ψ U ⟨v,hv⟩=w from Subtype.ext he.symm]
      exact hw
  rwa [he]

theorem goodProjection_localHomeomorph {d n:ℕ}(hd:2≤d){Ψ:ℂ→ℂ}{U:Set ℂ}
    (hΨ:AnalyticOnNhd ℂ Ψ U):IsLocalHomeomorph (goodProjection d n Ψ U):=by
  classical
  let S:=GoodLocus d n Ψ U
  let F:=goodProjection d n Ψ U
  apply IsLocalHomeomorph.mk F
  intro v
  let x:=v.1.1
  let z:=v.1.2
  obtain ⟨G,hG0,hG,hNear,hUnique⟩:=good_mark_local_graph hd (hΨ x v.2.1) v.2.2
  obtain ⟨δ,hδ,hD⟩:=Metric.eventually_nhds_iff_ball.1 hUnique
  let J0:ℂ→ℂ × ℂ:=fun w=>(w,G w)
  have hJ0:Tendsto J0 (𝓝 x) (𝓝 v.1):=by
    have he:(x,G x)=v.1:=Prod.ext rfl hG0
    rw [←he];exact continuousAt_id.tendsto.prodMk_nhds hG.continuousAt.tendsto
  obtain ⟨ε,hε,hB⟩:=Metric.eventually_nhds_iff_ball.1
    (hNear.and ((hJ0.eventually (ball_mem_nhds _ hδ)).and hG.eventually_analyticAt))
  let W:Set U:=((↑):U→ℂ) ⁻¹' ball x ε
  let V:Set S:=((↑):S→ℂ × ℂ) ⁻¹' ball v.1 δ∩F ⁻¹' W
  have hW:IsOpen W:=isOpen_ball.preimage continuous_subtype_val
  have hV:IsOpen V:=(isOpen_ball.preimage continuous_subtype_val).inter (hW.preimage (continuous_goodProjection d n Ψ U))
  have hJ0S:∀w∈W,J0 w.1∈S:=fun w hw=>⟨w.2,(hB _ hw).1⟩
  let J:U→S:=fun w=>if hw:w∈W then ⟨J0 w.1,hJ0S w hw⟩ else v
  have hJval:∀w∈W,(J w).1=J0 w.1:=by intro w hw;unfold J;rw [dite_eq_left hw]
  have hFJ:∀w∈W,F (J w)=w:=by
    intro w hw;apply Subtype.ext;change (J w).1.1=w.1;rw [hJval w hw]
  have hJV:∀w∈W,J w∈V:=by
    intro w hw
    exact ⟨by change (J w).1∈ball v.1 δ;rw [hJval w hw];exact (hB _ hw).2.1,
      by change F (J w)∈W;rw [hFJ w hw];exact hw⟩
  have hJF:∀a∈V,J (F a)=a:=by
    intro a ha
    apply Subtype.ext
    rw [hJval _ ha.2]
    have he:=hD _ ha.1 a.2.2
    exact Prod.ext rfl he.symm
  have hJcont:ContinuousOn J W:=by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.2
    have hJ':ContinuousOn J0 (ball x ε):=by
      intro w hw
      exact (continuousAt_id.prodMk (hB w hw).2.2.continuousAt).continuousWithinAt
    exact (hJ'.comp continuous_subtype_val.continuousOn (fun w hw=>hw)).congr hJval
  let e:OpenPartialHomeomorph S U:={
    toFun:=F,invFun:=J,source:=V,target:=W,map_source':=fun a ha=>ha.2,
    map_target':=hJV,left_inv':=hJF,right_inv':=hFJ,
    continuousOn_toFun:=(continuous_goodProjection d n Ψ U).continuousOn,
    continuousOn_invFun:=hJcont,open_source:=hV,open_target:=hW}
  exact ⟨e,⟨mem_ball_self hδ,mem_ball_self hε⟩,fun _ _=>rfl⟩

theorem goodProjection_covering {d n:ℕ}(hd:2≤d)(hn:0<n){Ψ:ℂ→ℂ}{U:Set ℂ}
    (hU:IsOpen U)(hΨ:AnalyticOnNhd ℂ Ψ U)
    (hAtOne:∀x∈U,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z n→cycleMultiplier d (Ψ x) z n=1→GoodMark d n Ψ x z):
    IsCoveringMap (goodProjection d n Ψ U):=by
  let F:=goodProjection d n Ψ U
  have hp:=goodProjection_proper hd hn hU hΨ hAtOne
  have hl:=goodProjection_localHomeomorph (n:=n) hd hΨ
  have hf:∀y∈(univ:Set U),(F⁻¹'{y}).Finite:=by
    intro y _
    have hc:=hp.isCompact_preimage (isCompact_singleton (x:=y))
    refine hc.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl (fun x _=>?_))
    obtain ⟨φ,hφ,he⟩:=hl x
    exact ⟨φ,hφ,he.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hf
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hl).mono (subset_univ _))

/-- Genuine continuation of one actual mark across every convex analytic
step in the filled chart. No global single-valued choice of orbit phase
is imposed around the excluded designated root. -/
theorem actual_filled_good_step {d n:ℕ}(hd:2≤d)(hn:0<n){Ψ:ℂ→ℂ}{U W:Set ℂ}
    (hU:IsOpen U)(hΨ:AnalyticOnNhd ℂ Ψ U)
    (hAtOne:∀x∈U,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z n→cycleMultiplier d (Ψ x) z n=1→GoodMark d n Ψ x z)
    (hW:IsOpen W)(hWcv:Convex ℝ W){φ:ℂ→ℂ}(hφ:AnalyticOnNhd ℂ φ W)(hMap:MapsTo φ W U)
    {t0 z0:ℂ}(ht0:t0∈W)(h0:GoodMark d n Ψ (φ t0) z0):
    ∃ Y:ℂ→ℂ,AnalyticOnNhd ℂ Y W∧Y t0=z0∧∀t∈W,GoodMark d n Ψ (φ t) (Y t):=by
  classical
  let S:=GoodLocus d n Ψ U
  let v0:S:=⟨(φ t0,z0),hMap ht0,h0⟩
  let _:ContractibleSpace W:=hWcv.contractibleSpace ⟨t0,ht0⟩
  let _:LocallyPathConnectedSpace W:=hW.locallyPathConnectedSpace
  let f:C(W,U):=⟨fun t=>⟨φ t.1,hMap t.2⟩,
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hφ.continuousOn) _⟩
  have hf0:goodProjection d n Ψ U v0=f ⟨t0,ht0⟩:=rfl
  obtain ⟨G,hG,_⟩:=(goodProjection_covering hd hn hU hΨ hAtOne).existsUnique_continuousMap_lifts f ⟨t0,ht0⟩ v0 hf0
  let Y:ℂ→ℂ:=fun t=>if ht:t∈W then (G ⟨t,ht⟩).1.2 else 0
  have hYv:∀t:ℂ,∀ht:t∈W,Y t=(G ⟨t,ht⟩).1.2:=by intro t ht;unfold Y;rw [dite_eq_left ht]
  have hYc:ContinuousOn Y W:=continuousOn_iff_continuous_domRestrict.2
    ((continuous_snd.comp (continuous_subtype_val.comp G.continuous)).congr (fun t=>(hYv _ t.2).symm))
  have hY0:Y t0=z0:=by rw [hYv _ ht0,hG.1]
  have hGood:∀t∈W,GoodMark d n Ψ (φ t) (Y t):=by
    intro t ht
    have he:(G ⟨t,ht⟩).1.1=φ t:=congrArg (fun g:W→U=>(g ⟨t,ht⟩).1) hG.2
    rw [hYv _ ht,←he]
    exact (G ⟨t,ht⟩).2.2
  refine ⟨Y,?_,hY0,hGood⟩
  intro t ht
  obtain ⟨Z,hZ0,hZ,_,hLocal⟩:=good_mark_local_graph hd (hΨ _ (hMap ht)) (hGood t ht)
  have hPair:Tendsto (fun w : ℂ=>(φ w,Y w)) (𝓝 t) (𝓝 (φ t,Y t)):=
    (hφ t ht).continuousAt.tendsto.prodMk_nhds ((hYc t ht).continuousAt (hW.mem_nhds ht)).tendsto
  have he:Y=ᶠ[𝓝 t] (Z∘φ):=by
    filter_upwards [hPair.eventually hLocal,hW.eventually_mem ht] with w hw hwW
    exact hw (hGood w hwW)
  exact (hZ.comp (hφ t ht)).congr he.symm

end GeneralMultibrot.UnboundedFilledMarkCover
