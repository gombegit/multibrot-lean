/- Actual noncenter reference rank setup before the nested bands are
chosen: uniform frame geometry, uniform nearby multiplier samples,
and actual same-label Green cap alignment. The final radius E may
be any positive cap below the preselected alignment height.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingReferenceFrames
public import GeneralMultibrot.ActualPrimitiveUniformMovingFrameDerivative
public import GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierFamily
public import GeneralMultibrot.ActualPrimitiveMovingLeafRankAlignment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMovingReferenceFrames
open GeneralMultibrot.ActualPrimitiveUniformMovingFrameCut GeneralMultibrot.ActualPrimitiveUniformMovingFrameDerivative
open GeneralMultibrot.ActualPrimitiveUniformMatedMultiplierFamily GeneralMultibrot.ActualPrimitiveMovingLeafRankAlignment
namespace GeneralMultibrot.ActualPrimitiveMovingReferenceRankSetup
set_option autoImplicit false
set_option maxHeartbeats 6500000

private theorem actual_near_one_power_cut (d:ℕ){ρ:ℝ}(hρ:ρ<1):
    ∃σ:ℝ,(1:ℝ)/2<σ∧σ<1∧ρ<σ^d:=by
  have hC:Continuous (fun x:ℝ=>x^d):=continuous_id.pow d
  obtain ⟨δ,hδ,hB⟩:=Metric.mem_nhds_iff.1
    (hC.continuousAt.tendsto.eventually_mem (Ioi_mem_nhds (show ρ<(1:ℝ)^d by simpa using hρ)))
  let σ:ℝ:=1-min δ (1/2:ℝ)/2
  have ht:0<min δ (1/2:ℝ):=lt_min hδ (by norm_num)
  have hs₀:(1:ℝ)/2<σ:=by dsimp[σ];linarith[min_le_right δ (1/2:ℝ)]
  have hs₁:σ<1:=by dsimp[σ];linarith
  have hsB:σ∈ball (1:ℝ) δ:=by
    rw[mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hs₁.le)]
    dsimp[σ]
    linarith[min_le_left δ (1/2:ℝ)]
  exact ⟨σ,hs₀,hs₁,hB hsB⟩

theorem actual_moving_reference_rank_setup
    {d:ℕ}(hd:2≤d){y₀:ℂ}(hy₀:y₀∈multibrotSet d)(hyN:y₀≠0)
    {y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)(hy0:∀j,y j≠0)(hyLim:Tendsto y atTop (𝓝 y₀))
    {p:ℕ→ℕ}{w:ℕ→ℂ}(hp:∀j,ExactPeriodicPoint d (y j) (w j) (p j))
    (hAtt:∀j,‖cycleMultiplier d (y j) (w j) (p j)‖<1)
    (hMul0:∀j,cycleMultiplier d (y j) (w j) (p j)≠0)
    {H G:ℂ≃ₜℂ}(hH0:H 0=0){R:ℕ→ℂ≃ₜℂ}{βR:ℕ→BeltramiCoeff}{Δ:ℝ}
    (hΔ:1≤Δ)(hRGeo:∀j,IsQCGeometric (R j) Δ)
    (hR:∀j,IsQCAnalytic (R j) (βR j))(hR0:∀j,R j 0=0)
    (hRAE:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (R j) z)
    (hRJ:∀z,Joint (fun j=>⇑(R j)) G z)
    (hRI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hGreen:∀z,matedGreen d y₀ G z=matedGreen d y₀ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    {ξ:ℝ}(hξ:0<ξ)(hCap:cap d y₀ H ξ⊆X)
    {q₀:Tan d X}(q:ℕ→Tan d X)(hq:Tendsto q atTop (𝓝 q₀))
    (hBase:EqOn (fn q₀) (conjugateIter d y₀ H) X)
    (hConj:∀j,EqOn (fn (q j)) (conjugateIter d (y j) (R j)) X):
    ∃N:ℕ,∃μ:ℕ→Tan d X→ℂ,∃e>0,
      (∀j,AnalyticAt ℂ (μ j) (q (j+N))∧∃v:Tan d X,fderiv ℂ (μ j) (q (j+N)) v≠0)∧
      ∀{E:ℝ},0<E→E<e→cap d y₀ H E⊆X→
        ∀{r:ℝ},∀ᶠ j in atTop,
        ∀q':ℕ→Tan d X,Tendsto q' atTop (𝓝 (q (j+N)))→
        (∀n,q' n∈ball q₀ r∧μ j (q' n)=μ j (q (j+N)))→
        ∃s:ℕ→ℕ,StrictMono s∧∃l:Ultrafilter ℕ,l≤(atTop:Filter ℕ)∧
          ∃J:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
            (∀ᶠ n in l,IsQCAnalytic (J n) (β n)∧J n 0=0∧
              (∀ᵐ z:ℂ,z∈filledJuliaSet d (y (j+N))→DifferentiableAt ℂ (J n) z)∧
              ∀z,J n z∈cap d y₀ H E→fn (q' (s n)) (J n z)=J n (criticalIter d (y (j+N)) z))∧
            (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>J v.1 v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 (R (j+N) z)))∧
            (∀z:ℂ,Tendsto (fun v:ℕ × ℂ=>(J v.1).symm v.2) ((l:Filter ℕ)×ˢ𝓝 z) (𝓝 ((R (j+N)).symm z))):=by
  obtain ⟨t,ht,N₀,L,βI,hLU,hLV,hLUX,hLVX,hLFill,hInvGeo,hIData,hB0,hQ0,hQLim⟩:=
    actual_moving_reference_frames hd hy₀ hyN hy hy0 hyLim hH0 hΔ hRGeo hR hR0 hRAE
      hRJ hRI hGreen hX hX0 hξ hCap q hq hBase hConj
  let η₀(j:ℕ):ℕ:=j+N₀
  have hη₀:StrictMono η₀:=fun j k hjk=>by dsimp[η₀];omega
  let q₁:=q∘η₀
  let y₁:=y∘η₀
  let I(j:ℕ):ℂ≃ₜℂ:=(R (η₀ j)).symm
  have hy₁Lim:Tendsto y₁ atTop (𝓝 y₀):=hyLim.comp hη₀.tendsto_atTop
  have hXk:IsCompact (closure X):=hXb.isCompact_closure
  obtain ⟨ρ,hρ0,hρ1,hCut⟩:=actual_uniform_moving_mated_frame_cut hd L (fun j=>hy (η₀ j))
    hy₁Lim hyN (fun j=>hy0 (η₀ j)) hQ0 hQLim hB0 (fun _=>rfl)
    hInvGeo (fun j=>(hIData j).2.2.1) (fun j=>(hIData j).2.2.2.1) ht hLU hLV
    hXk (fun j=>(hLUX j).trans subset_closure)
  obtain ⟨b₀,M₀,hb₀,hM₀,hDer⟩:=actual_uniform_moving_frame_derivative hd L (fun j=>hy (η₀ j))
    hy₁Lim hyN (fun j=>hy0 (η₀ j)) hQ0 hQLim hB0
    hInvGeo (fun j=>(hIData j).2.2.1) (fun j=>(hIData j).2.2.2.1) ht hLU
    hXk (fun j=>(hLVX j).trans subset_closure)
  obtain ⟨σ,hσ0,hσ1,hσρ⟩:=actual_near_one_power_cut d hρ1
  obtain ⟨N₁,hBounds⟩:=eventually_atTop.1 (hCut.and hDer)
  let ν(j:ℕ):ℕ:=j+N₁
  have hν:StrictMono ν:=fun j k hjk=>by dsimp[ν];omega
  let η:=η₀∘ν
  let N:=N₁+N₀
  have hη:∀j,η j=j+N:=by intro j;dsimp[η,η₀,ν,N];omega
  let q₂:=q∘η
  let y₂:=y∘η
  let R₂:=R∘η
  let L₂(j:ℕ):Frame d (fn (q₂ j)):=L (ν j)
  obtain ⟨D,hD,μ,hμ,hμEq,hSample⟩:=actual_uniform_mated_multiplier_family hd
    hρ0 hσ0 hσ1 hσρ hb₀ hM₀ (fun j=>hy (η j)) (fun j=>hy0 (η j))
    (fun j=>hp (η j)) (fun j=>hAtt (η j)) (fun j=>hMul0 (η j)) hX hX0 hXb
    q₂ L₂ (fun j=>hLUX (ν j)) (fun j=> (hBounds (ν j) (by dsimp[ν];omega)).1)
    (fun j=>(hBounds (ν j) (by dsimp[ν];omega)).2.1)
    (fun j=>(hBounds (ν j) (by dsimp[ν];omega)).2.2)
    (fun j=>hR (η j)) (fun j=>hR0 (η j)) (fun j=>(hLFill (ν j)).symm)
    (fun j=>hRAE (η j)) (fun j=>hConj (η j))
  have hII:∀z,Joint (fun j=>⇑((R₂ j).symm)) G.symm z:=fun z=>
    (hRI z).at ((hη₀.comp hν).tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hKX:∀j,fill (L₂ j)⊆X:=by
    intro j z hz
    exact hLUX (ν j) (subset_closure (hz 0))
  have hCX:∀j z,z∈X→(R₂ j).symm (fn (q₂ j) z)=criticalIter d (y₂ j) ((R₂ j).symm z):=by
    intro j z hz
    change (R (η j)).symm (fn (q (η j)) z) = criticalIter d (y (η j)) ((R (η j)).symm z)
    rw[hConj (η j) hz]
    simp[conjugateIter,R₂,y₂]
  have hRoom:∀j z,z∈closure X→ greenPotential d (y₂ j) ((R₂ j).symm z)≤t→z∈X:=by
    intro j z hz hzt
    apply hLVX (ν j)
    rw[hLV (ν j)]
    exact hzt.trans_lt (by
      have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
      nlinarith)
  obtain ⟨e,he,heη,hAlign⟩:=actual_moving_leaf_rank_alignment hd hX hX0 L₂
    (fun j=>hLUX (ν j)) hy₀ hyN (fun j=>hy (η j)) (fun j=>hy0 (η j))
    (hyLim.comp (hη₀.comp hν).tendsto_atTop) hB0 (fun j=>hQ0 (ν j))
    (hQLim.comp hν.tendsto_atTop) hD
    (fun j=>(hIData (ν j)).1) (fun j=>(hIData (ν j)).2.1)
    (fun j=>(hIData (ν j)).2.2.1) (fun j=>(hIData (ν j)).2.2.2.1)
    (fun j=>(hIData (ν j)).2.2.2.2.1) (N:=fun _=>X) (fun _=>hX)
    hKX hCX (fun j=>(hIData (ν j)).2.2.2.2.2)
    ht hRoom hXk (fun j=>(hp (η j)).1) μ
    (fun j=>by rw[hμEq j];exact hAtt (η j)) hSample hII hGreen
  refine ⟨N,μ,e,he,?_,?_⟩
  · intro j
    have hj:=hμ j
    rw[show q (j+N)=q₂ j from (congrArg q (hη j)).symm]
    refine ⟨hj.1,?_⟩
    by_contra! hn
    apply hj.2
    ext v
    simpa using hn v
  · intro E hE hEe hEX r
    have h:=hAlign hE hEe hEX (q₀:=q₀) (r:=r)
    simpa only[q₂,y₂,R₂,Function.comp_apply,hη,ν,N,Nat.add_assoc] using h
end GeneralMultibrot.ActualPrimitiveMovingReferenceRankSetup
