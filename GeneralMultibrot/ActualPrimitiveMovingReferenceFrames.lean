/- Genuine proper frames built from every cofinal moving mated reference,
all in the original physical operating X. The parameter and the critical
value are nonzero, and forward/inverse hybrid marks are preserved.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingReferenceCapRoom
public import GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualUniformGRTubingQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMovingReferenceCapRoom
open GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualPrimitiveMovingReferenceFrames
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moving_reference_frames
    {d:ℕ}(hd:2≤d){y₀:ℂ}(hy₀:y₀∈multibrotSet d)(hyN:y₀≠0)
    {y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)(hy0:∀j,y j≠0)(hyLim:Tendsto y atTop (𝓝 y₀))
    {H G:ℂ≃ₜℂ}(hH0:H 0=0){R:ℕ→ℂ≃ₜℂ}{βR:ℕ→BeltramiCoeff}{Δ:ℝ}
    (hΔ:1≤Δ)(hRGeo:∀j,IsQCGeometric (R j) Δ)
    (hR:∀j,IsQCAnalytic (R j) (βR j))(hR0:∀j,R j 0=0)
    (hRAE:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (y j)→DifferentiableAt ℂ (R j) z)
    (hRJ:∀z,Joint (fun j=>⇑(R j)) G z)
    (hRI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hGreen:∀z,matedGreen d y₀ G z=matedGreen d y₀ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    {ξ:ℝ}(hξ:0<ξ)(hCap:cap d y₀ H ξ⊆X)
    {q₀:Tan d X}(q:ℕ→Tan d X)(hq:Tendsto q atTop (𝓝 q₀))
    (hBase:EqOn (fn q₀) (conjugateIter d y₀ H) X)
    (hConj:∀j,EqOn (fn (q j)) (conjugateIter d (y j) (R j)) X):
    ∃t>0,∃n₀:ℕ,∃L:∀j,Frame d (fn (q (j+n₀))),
      ∃βI:ℕ→BeltramiCoeff,
      (∀j,(L j).U={z:ℂ|matedGreen d (y (j+n₀)) (R (j+n₀)) z<t})∧
      (∀j,(L j).V={z:ℂ|matedGreen d (y (j+n₀)) (R (j+n₀)) z<(d:ℝ)*t})∧
      (∀j,closure (L j).U⊆X)∧(∀j,(L j).V⊆X)∧
      (∀j,fill (L j)=R (j+n₀) ''filledJuliaSet d (y (j+n₀)))∧
      (∀j,IsQCGeometric (R (j+n₀)).symm Δ)∧
      (∀j,IsQCAnalytic (R (j+n₀)).symm (βI j)∧(βI j).K≤Δ∧(R (j+n₀)).symm 0=0∧
        (R (j+n₀)).symm (fn (q (j+n₀)) 0)=y (j+n₀)∧
        (R (j+n₀)).symm ''fill (L j)=filledJuliaSet d (y (j+n₀))∧
        (∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (R (j+n₀)).symm z))∧
      fn q₀ 0≠0∧(∀j,fn (q (j+n₀)) 0≠0)∧
      Tendsto (fun j=>fn (q (j+n₀)) 0) atTop (𝓝 (fn q₀ 0)):=by
  let t:ℝ:=ξ/(2*(d:ℝ))
  have ht:0<t:=by dsimp[t];positivity
  have hdt:(d:ℝ)*t<ξ:=by
    dsimp[t]
    have hd0:(d:ℝ)≠0:=by positivity
    field_simp [hd0]
    linarith
  obtain ⟨N,hN⟩:=eventually_atTop.1
    (actual_moving_reference_cap_room hd hy hyLim hRJ hRI hGreen hX hdt hCap)
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun j k hjk=>by dsimp[η];omega
  have hEach(j:ℕ):∃L:Frame d (fn (q (η j))),
      L.U={z:ℂ|matedGreen d (y (η j)) (R (η j)) z<t}∧
      L.V={z:ℂ|matedGreen d (y (η j)) (R (η j)) z<(d:ℝ)*t}∧
      closure L.U⊆X∧fill L=R (η j) ''filledJuliaSet d (y (η j))∧(0:ℂ)∈fill L:=
    actual_mated_tan_proper_frame hd (hy (η j)) (R (η j)) (hR0 (η j))
      hX hX0 (q (η j)) ht (hN _ (by dsimp[η];omega)) (hConj (η j))
  choose L hLU hLV hLUX hLFill hL0 using hEach
  have hLVX(j:ℕ):(L j).V⊆X:=by
    rw[hLV j]
    exact fun z hz=>hN (η j) (by dsimp[η];omega) (show matedGreen d (y (η j)) (R (η j)) z ≤ (d:ℝ)*t from le_of_lt hz)
  have hInvGeo(j:ℕ):IsQCGeometric (R (η j)).symm Δ:=by
    have hE:(hRGeo (η j)).2.1.isHomeomorph.homeomorph (⇑(R (η j)))=R (η j):=
      Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    have hi:=isQCGeometric_inv_of_isQCGeometric (hRGeo (η j))
    rwa[hE] at hi
  have hIData(j:ℕ):∃β:BeltramiCoeff,IsQCAnalytic (R (η j)).symm β∧β.K≤Δ∧
      (R (η j)).symm 0=0∧(R (η j)).symm (fn (q (η j)) 0)=y (η j)∧
      (R (η j)).symm ''fill (L j)=filledJuliaSet d (y (η j))∧
      (∀ᵐ z:ℂ,z∈fill (L j)→DifferentiableAt ℂ (R (η j)).symm z):=by
    obtain ⟨β,hb,hQC⟩:=isQCAnalytic_of_isQCGeometric hΔ (hInvGeo j)
    obtain ⟨γ,hγ,hAE⟩:=actual_inverse_hybrid_AE_full_core (hR (η j)) (hLFill j).symm (hRAE (η j))
    have h0:(R (η j)).symm 0=0:=by rw[←hR0 (η j),(R (η j)).symm_apply_apply,hR0]
    have hm:(R (η j)).symm (fn (q (η j)) 0)=y (η j):=by
      rw[hConj (η j) hX0]
      change (R (η j)).symm (R (η j) (criticalIter d (y (η j)) ((R (η j)).symm 0)))=_
      rw[(R (η j)).symm_apply_apply,h0]
      simp[criticalIter,zero_pow (by omega:d≠0)]
    refine ⟨β,hQC,K_le_of_normInf hΔ hb,h0,hm,?_,hAE⟩
    rw[hLFill j,image_image]
    simp only[Function.comp_def,Homeomorph.symm_apply_apply,image_id']
  choose βI hIQ hIK hI0 hIM hIMap hIAE using hIData
  have hB0:fn q₀ 0≠0:=by
    have h0:H.symm 0=0:=by rw[←hH0,H.symm_apply_apply,hH0]
    rw[hBase hX0]
    change H (criticalIter d y₀ (H.symm 0))≠0
    rw[h0,criticalIter_zero (by omega:d>0),←hH0]
    exact fun h=>hyN (H.injective h)
  have hj0(j:ℕ):fn (q (η j)) 0≠0:=by
    intro he
    apply hy0 (η j)
    rw[←hIM j,he,hI0 j]
  have hEv:Continuous (fun q:Tan d X=>fn q 0):=by
    have hz:(0:ℂ)∈closure X:=subset_closure hX0
    simp only[fn_of _ hz,zero_pow (by omega:d≠0),add_zero]
    exact (BoundedContinuousFunction.evalCLM ℂ ⟨0,hz⟩).continuous.comp (Tan d X).subtypeL.continuous
  refine ⟨t,ht,N,L,βI,hLU,hLV,hLUX,hLVX,hLFill,hInvGeo,?_,hB0,hj0,
    hEv.continuousAt.tendsto.comp (hq.comp hη.tendsto_atTop)⟩
  exact fun j=>⟨hIQ j,hIK j,hI0 j,hIM j,hIMap j,hIAE j⟩

end GeneralMultibrot.ActualPrimitiveMovingReferenceFrames
