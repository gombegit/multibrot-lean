/- The actual uniform multiplier samples and exact preselected
Green-cap alignment produce the literal hAlign interface for the
moving projector rank theorem, on the ORIGINAL large operating Tan.
No frame or cap is chosen after seeing a bad sequence. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveCofinalLeafSampleAlignment
public import GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierSamples
public import GeneralMultibrot.ActualPrimitiveCommonPhysicalCapInMovingModels
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierSamples
open GeneralMultibrot.ActualPrimitiveMovingUniformLeafAlignmentStrict
open GeneralMultibrot.ActualPrimitiveCofinalLeafSampleAlignment
open GeneralMultibrot.ActualPrimitiveCommonPhysicalCapInMovingModels
namespace GeneralMultibrot.ActualPrimitiveMovingLeafRankAlignment
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_moving_leaf_rank_alignment
    {d:ℕ}(hd:2≤d){X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    {pbase:ℕ→Tan d X}(L:∀j,Frame d (fn (pbase j)))(hUX:∀j,closure (L j).U⊆X)
    {y:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
    {labels:ℕ→ℂ}(hLabels:∀j,labels j∈multibrotSet d)
    (hLabels0:∀j,labels j≠0)(hLabLim:Tendsto labels atTop (𝓝 y))
    {x₀:ℂ}(hx₀:x₀≠0)(hx:∀j,fn (pbase j) 0≠0)
    (hxLim:Tendsto (fun j=>fn (pbase j) 0) atTop (𝓝 x₀))
    {R:ℕ→ℂ≃ₜℂ}{βI:ℕ→BeltramiCoeff}{Δ₀ Δ:ℝ}(hΔ:1≤Δ)
    (hI:∀j,IsQCAnalytic (R j).symm (βI j))(hIK:∀j,(βI j).K≤Δ₀)
    (hI0:∀j,(R j).symm 0=0)(hMark:∀j,(R j).symm (fn (pbase j) 0)=labels j)
    (hMap:∀j,(R j).symm ''fill (L j)=filledJuliaSet d (labels j))
    {N:ℕ→Set ℂ}(hN:∀j,IsOpen (N j))(hKN:∀j,fill (L j)⊆N j)
    (hConj:∀j z,z∈N j→(R j).symm (fn (pbase j) z)=criticalIter d (labels j) ((R j).symm z))
    (hAE:∀j,∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (R j).symm z)
    {η:ℝ}(hη:0<η)
    (hRoom:∀j z,z∈closure X→ greenPotential d (labels j) ((R j).symm z)≤η→z∈N j)
    (hXk:IsCompact (closure X))
    {p:ℕ→ℕ}(hp:∀j,0<p j)
    (μ:ℕ→Tan d X→ℂ)(hAtt:∀j,‖μ j (pbase j)‖<1)
    (hSample:∀j,∀ᶠ q in 𝓝 (pbase j),μ j q=μ j (pbase j)→
      ∃T:Frame d (fn q),T.U⊆(L j).U∧
      ∃a:ℂ,a∈multibrotSet d∧
      (∃w:ℂ,PeriodicPointOfPeriod d a w (p j)∧cycleMultiplier d a w (p j)=μ j (pbase j))∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill T=filledJuliaSet d a∧
        (∀ᵐ z:ℂ,z∈fill T→DifferentiableAt ℂ J z)∧
        ∀z,greenPotential d a (J z)<1/(d:ℝ)→z∈T.U∧J (fn q z)=criticalIter d a (J z))
    {H G:ℂ≃ₜℂ}(hRI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hGreen:∀z,matedGreen d y G z=matedGreen d y H z):
    ∃e>0,e≤η∧∀{E:ℝ},0<E→E<e→cap d y H E⊆X→
      ∀{q₀:Tan d X}{r:ℝ},∀ᶠ j in atTop,
      ∀q:ℕ→Tan d X,Tendsto q atTop (𝓝 (pbase j))→
      (∀n,q n∈ball q₀ r∧μ j (q n)=μ j (pbase j))→
      ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
        ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
          (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
            (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J n) z)∧
            ∀z,J n z∈cap d y H E→fn (q (s n)) (J n z)=J n (criticalIter d (labels j) z))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R j z)))∧
          (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 ((R j).symm z))):=by
  have hξ:0<(1:ℝ)/(d:ℝ):=by positivity
  obtain ⟨e,he,heη,hAlign⟩:=actual_moving_uniform_leaf_alignment_strict hd hX hX0 pbase L hUX
    hLabels hLabLim hy0 hLabels0 hx₀ hxLim hx hΔ hI hIK hI0 hMark hMap hN hKN hConj hAE
    hXk hη hξ hRoom
  refine ⟨e,he,heη,?_⟩
  intro E hE hEe hEX q₀ r
  let W:=cap d y H E
  obtain ⟨_,_,_,hWk,hWcl,_⟩:=actual_mated_open_cap hd hy H hE
  have hCap:=actual_common_physical_cap_in_moving_models hd hLabLim hRI hGreen hWk hEe hWcl
  filter_upwards[hAlign,hCap] with j hj hjCap
  let Sample:Tan d X→Prop:=fun q=>fn q 0≠0∧
      ∃T:Frame d (fn q),T.U⊆(L j).U∧
      ∃a:ℂ,a∈multibrotSet d∧
      (∃w:ℂ,PeriodicPointOfPeriod d a w (p j)∧cycleMultiplier d a w (p j)=μ j (pbase j))∧
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill T=filledJuliaSet d a∧
        (∀ᵐ z:ℂ,z∈fill T→DifferentiableAt ℂ J z)∧
        ∀z,greenPotential d a (J z)<1/(d:ℝ)→z∈T.U∧J (fn q z)=criticalIter d a (J z)
  have hSample' :∀ᶠ q in 𝓝 (pbase j),μ j q=μ j (pbase j)→Sample q:=by
    have hc:Continuous (fun q:Tan d X=>fn q 0):=by
      have hz:(0:ℂ)∈closure X:=subset_closure hX0
      simp only[fn_of _ hz,zero_pow (by omega: d≠0),add_zero]
      exact (BoundedContinuousFunction.evalCLM ℂ ⟨0,hz⟩).continuous.comp (Tan d X).subtypeL.continuous
    filter_upwards[hSample j,hc.continuousAt.eventually_ne (hx j)] with q hq hq0 hμ
    exact ⟨hq0,hq hμ⟩
  apply actual_cofinal_leaf_sample_alignment (R j) (μ j) Sample hSample'
  intro q hq hEach
  choose T hTU a ha hMul J β hJ hJK hJ0 hJMap hJAE hJC using fun n=>(hEach n).2.2.2
  have ha0:∀n,a n≠0:=by
    intro n
    have h0:greenPotential d (a n) (J n 0)<1/(d:ℝ):=by
      rw[hJ0 n,greenPotential_zero_of_mem hd (ha n)]
      exact hξ
    have hC: J n (fn (q n) 0)=a n:=by
      rw[(hJC n 0 h0).2,hJ0 n]
      simp[criticalIter,zero_pow (by omega:d≠0)]
    intro heq
    apply (hEach n).2.2.1
    apply (J n).injective
    rw[hC,heq,hJ0 n]
  obtain ⟨s,hs,l,hl,I,γ,hIQ,hI0,hIAE,hIJ,hII,hConjI⟩:=hj (hp j) (hAtt j)
    q hq T hTU ha ha0 hMul hJ hJK hJ0 hJMap hJAE hJC
  refine ⟨s,hs,l,hl,I,γ,?_,?_,?_⟩
  · filter_upwards[hConjI] with n hn
    refine ⟨hIQ n,hI0 n,hIAE n,?_⟩
    intro z hz
    exact hn z (subset_closure (hEX hz)) (le_of_lt (hjCap _ (subset_closure hz)))
  · simpa using hIJ
  · exact hII
end GeneralMultibrot.ActualPrimitiveMovingLeafRankAlignment
