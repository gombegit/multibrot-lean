/- Genuine lower and upper sequence brackets at EVERY boundary
label of the literal heterogeneous atlas graph. Distinct boundary
labels use actual moving canonical projections, distinct attracting
labels use their actual multiplier residual comparison, and a
cofinal constant subsequence uses the exact fixed local germ.
Canonical weights are all the SAME actual census assignment. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveBoundaryLabelSequenceSplit
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryOrder
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryLowerSequence
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryUpperSequence
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedLowerSequence
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedUpperSequence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBoundaryLabelSequenceSplit
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryOrder
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryWeight
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryLowerSequence
open GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryUpperSequence
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedLowerSequence
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingMovedUpperSequence
open GeneralMultibrot.ActualPrimitiveGlobalLinkedAttractingFixed
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
open GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGoodWeights
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale coeff_scale_continuous)
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryMovingBrackets
set_option maxHeartbeats 8000000

theorem actual_global_linked_boundary_moving_brackets
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)(hY0:(0:ℂ)∈Y)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (m:Y→ℂ→ℕ):
    let G:=modelFirstGraph (GlobalLinkedGraph d (n+1) a Y) Y
    (∀y z,z∈Fiber G y→∀A:FixedResidual G y z,GlobalGood d n σ y z A→analyticOrderNatAt A.F z=m y z)→
    ∀y z,z∈Fiber G y→y.val∈frontier (multibrotSet d)→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
      (∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
        AnalyticOnNhd ℂ f (closedBall z r)∧
        (∀w∈closedBall z r,f w=0→w=z)∧analyticOrderNatAt f z=m y z∧
        TendstoUniformlyOn F f atTop (closedBall z r)∧
        ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
          ∀w∈closedBall z r,F j w=0→w∈Fiber G (u (φ j))∧analyticOrderNatAt (F j) w=m (u (φ j)) w)∧
      (∀N:ℕ,∀w:ℕ→Fin N→ℂ,(∀i,Tendsto (fun j=>w j i) atTop (𝓝 z))→
        (∀j,Function.Injective (w j))→(∀j i,w j i∈Fiber G (u j))→
        ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
          AnalyticOnNhd ℂ f (closedBall z r)∧
          (∀x∈closedBall z r,f x=0→x=z)∧analyticOrderNatAt f z=m y z∧
          TendstoUniformlyOn F f atTop (closedBall z r)∧
          ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
            ∀i,analyticOrderNatAt (F j) (w (φ j) i)=m (u (φ j)) (w (φ j) i)):=by
  classical
  dsimp only
  intro hOrd y z hz hy u hu
  let Γ:=GlobalLinkedGraph d (n+1) a Y
  let G:=modelFirstGraph Γ Y
  obtain ⟨hLocal,_,_⟩:=actual_global_linked_good_weights hd hp σ hσ a hFrames hY hYM hY0 hClass
  have hZeroInt:(0:ℂ)∈interior (multibrotSet d):=
    attracting_mem_interior_multibrotSet hd ⟨1,0,⟨by omega,by simp[criticalOrbit,orbitPoint,criticalIter,zero_pow (by omega:d≠0)]⟩,
      by simp[cycleMultiplier,orbitPoint,zero_pow (by omega:d-1≠0)]⟩
  have hB0 {v:ℂ}(hv:v∈frontier (multibrotSet d)):v≠0:=by
    intro he
    exact Set.disjoint_left.1 disjoint_interior_frontier (he.symm ▸ hZeroInt) hv
  have hBWeight (v:Y)(c:ℂ)(hc:c∈Fiber G v)(hv:v.val∈frontier (multibrotSet d)):
      ∃W:BoundaryPhysicalWeight d n σ c v.val,W.weight=m v c:=by
    obtain ⟨W,_,_,_⟩:=actual_global_linked_boundary_weight hd hp σ a hσ hFrames
      hY hYM hClass (hB0 hv) hv hc
    exact ⟨W,actual_global_linked_boundary_order hd hp hσ m hLocal hOrd hc hv W⟩
  have hAWeight (v:Y)(c:ℂ)(hc:c∈Fiber G v){w:ℂ}
      (hw:criticalIter d v.val w=w)(hwa:‖(d:ℂ)*w^(d-1)‖<1):
      ∃f:ℂ→ℂ,Nonempty (AttractingResidual d (n+1) v.val c f)∧analyticOrderNatAt f c=m v c:=by
    obtain ⟨A,hA,_⟩:=actual_global_linked_attracting_fixed hd hp σ hσ a hFrames hY hYM hClass hc hw hwa
    exact ⟨A.F,hA,hOrd v c hc A (Or.inr hA)⟩
  obtain ⟨g,K,U,X,Up,L,hUp,hI,hYi,hGerm,W,hWO,hWQ,hWA,hW0,hWEq⟩:=
    actual_global_linked_boundary_weight_with_chart hd hp σ a hσ hFrames hY hYM hClass (hB0 hy) hy hz
  have hWeight:W.weight=m y z:=actual_global_linked_boundary_order hd hp hσ m hLocal hOrd hz hy W
  obtain ⟨A,hA⟩:=hLocal y z hz
  have hAorder:=hOrd y z hz A hA
  have hConstConv:TendstoUniformlyOn (fun _:ℕ=>A.F) A.F atTop (closedBall z A.r):=
    Metric.tendstoUniformlyOn_iff.2 (fun ε hε=>Eventually.of_forall (fun _ _ _=>by simpa using hε))
  have hIso:∀ᶠ c in 𝓝 z,W.scalar.eval (W.q c)=0→c=z:=by
    filter_upwards[hWEq,closedBall_mem_nhds z A.rpos] with c hc hr
    exact fun he=>A.sole c hr ((A.valid c hr).2 (hc.2 he))
  have hWeak:∀ᶠ c in 𝓝 z,c∈closure (X.openClass d (n+1) (coeffScale d n σ) L Up a):=
    (Filter.eventually_mem_set.mpr ((actual_model_openClass_isOpen X d (n+1) (coeffScale d n σ)
      (coeff_scale_continuous d n σ) L Up hUp a).mem_nhds hI)).mono
      (fun _ h=>subset_closure h)
  let μ:ℂ→ℂ→ℕ:=fun v c=>if hv:v∈Y then m ⟨v,hv⟩ c else 0
  have hμ(v:Y)(c:ℂ):μ v.val c=m v c:=by simp[μ,v.property]
  obtain ⟨s,hs,hS⟩:=actual_boundary_label_sequence_split hd hClass (hB0 hy) hu
  let labels:ℕ→ℂ:=fun j=>(u (s j)).val
  have hll:Tendsto labels atTop (𝓝 y.val):=
    continuous_subtype_val.continuousAt.tendsto.comp (hu.comp hs.tendsto_atTop)
  rcases hS with hConst|hB|⟨β,hAtt⟩
  · constructor
    · refine ⟨s,hs,A.r,A.rpos,A.F,fun _=>A.F,A.ana,A.sole,hAorder,hConstConv,?_⟩
      exact Eventually.of_forall (fun j=>⟨A.ana,fun c hc hzero=>by
        have hcG: c∈Fiber G y:=(A.valid c hc).1 hzero
        have hcZ:=A.sole c hc hzero
        subst c
        exact ⟨by rw[hConst j];exact hcG,by rw[hConst j];exact hAorder⟩⟩)
    · intro N w hw hInj hMem
      have hAll:∀ᶠ j in atTop,∀i,w (s j) i∈closedBall z A.r:=
        Filter.eventually_all.2 (fun i=>((hw i).comp hs.tendsto_atTop).eventually (closedBall_mem_nhds z A.rpos))
      refine ⟨s,hs,A.r,A.rpos,A.F,fun _=>A.F,A.ana,A.sole,hAorder,hConstConv,?_⟩
      filter_upwards[hAll] with j hJ
      refine ⟨A.ana,fun i=>?_⟩
      have hF: w (s j) i∈Fiber G y:=hConst j ▸ hMem (s j) i
      have he:=A.sole _ (hJ i) ((A.valid _ (hJ i)).2 hF)
      rw[he,hConst j]
      exact hAorder
  · let V(j:ℕ)(c:ℂ)(hc:(c,labels j)∈Γ):BoundaryPhysicalWeight d n σ c (labels j):=
      Classical.choose (hBWeight (u (s j)) c hc (hB j).1)
    have hV:∀j c h,(V j c h).weight=μ (labels j) c:=by
      intro j c hc
      change (V j c hc).weight=μ (u (s j)).val c
      rw[hμ (u (s j))]
      exact Classical.choose_spec (hBWeight (u (s j)) c hc (hB j).1)
    constructor
    · obtain ⟨t,ht,r,hr,f,F,hF,hSole,hOrd0,hConv,hL⟩:=
        actual_global_linked_boundary_lower_sequence hd hp X σ a L Up hσ hUp hy W hWO hWQ hI hIso
          (fun j=>(hB j).1) (fun j=>(hB j).2) (fun j=>(u (s j)).property) hll μ
          (by rw[hμ];exact hWeight) V hV
      refine ⟨s∘t,hs.comp ht,r,hr,f,F,hF,hSole,?_,hConv,?_⟩
      · simpa only[hμ] using hOrd0
      · simpa only[Function.comp_apply,labels,hμ] using! hL
    · intro N w hw hInj hMem
      obtain ⟨t,ht,r,hr,f,F,hF,hSole,hOrd0,hConv,hUp⟩:=
        actual_global_linked_boundary_upper_sequence hd hp X σ a L Up hσ hFrames hY hYM hClass (hB0 hy) hy hYi hGerm W hWO hWQ hWeak hIso
          (fun j=>(hB j).1) (fun j=>(hB j).2) hll
          (c:=fun k j=>w (s j) k) (fun k=>(hw k).comp hs.tendsto_atTop)
          (fun k j=>hMem (s j) k) μ (by rw[hμ];exact hWeight)
          (fun j k=>V j (w (s j) k) (hMem (s j) k))
          (fun j k=>hV j _ (hMem (s j) k))
      refine ⟨s∘t,hs.comp ht,r,hr,f,F,hF,hSole,?_,hConv,?_⟩
      · simpa only[hμ] using hOrd0
      · simpa only[Function.comp_apply,labels,hμ] using hUp
  · have hV:∀j c,(c,labels j)∈Γ→
        ∃f:ℂ→ℂ,Nonempty (AttractingResidual d (n+1) (labels j) c f)∧analyticOrderNatAt f c=μ (labels j) c:=by
      intro j c hc
      simpa only[labels,hμ] using hAWeight (u (s j)) c hc (hAtt j).2.2.1 (hAtt j).2.2.2.2
    constructor
    · obtain ⟨t,ht,r,hr,f,F,hF,hSole,hOrd0,hConv,hL⟩:=
        actual_global_linked_attracting_moved_lower_sequence hd hp X σ a L Up hσ hUp hy W hWO hWQ hI hIso
          (fun j=>hYM (u (s j)).property) (fun j=>(hAtt j).1) (fun j=>(hAtt j).2.1)
          (fun j=>(hAtt j).2.2.1) (fun j=>(hAtt j).2.2.2.1) (fun j=>(hAtt j).2.2.2.2)
          (fun j=>(u (s j)).property) hll μ (by rw[hμ];exact hWeight) hV
      refine ⟨s∘t,hs.comp ht,r,hr,f,F,hF,hSole,?_,hConv,?_⟩
      · simpa only[hμ] using hOrd0
      · simpa only[Function.comp_apply,labels,hμ] using! hL
    · intro N w hw hInj hMem
      obtain ⟨t,ht,r,hr,f,F,hF,hSole,hOrd0,hConv,hUp⟩:=
        actual_global_linked_attracting_moved_upper_sequence hd hp X σ a L Up hσ hFrames hY hYM hClass
          (hB0 hy) hy hYi hGerm W hWO hWQ hWeak hIso
          (fun j=>hYM (u (s j)).property) (fun j=>(hAtt j).1) (fun j=>(hAtt j).2.1)
          (fun j=>(hAtt j).2.2.1) (fun j=>(hAtt j).2.2.2.1) (fun j=>(hAtt j).2.2.2.2) hll
          (c:=fun k j=>w (s j) k) (fun k=>(hw k).comp hs.tendsto_atTop)
          (fun k j=>hMem (s j) k) μ (by rw[hμ];exact hWeight)
          (fun j k=>hV j (w (s j) k) (hMem (s j) k))
      refine ⟨s∘t,hs.comp ht,r,hr,f,F,hF,hSole,?_,hConv,?_⟩
      · simpa only[hμ] using hOrd0
      · simpa only[Function.comp_apply,labels,hμ] using hUp

end GeneralMultibrot.ActualPrimitiveGlobalLinkedBoundaryMovingBrackets
