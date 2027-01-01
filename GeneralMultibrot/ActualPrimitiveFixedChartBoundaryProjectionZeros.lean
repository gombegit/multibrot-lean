/- Genuine same-boundary-label samples near the selected reference
are fixed by its actual canonical small projector. Compact true
cores and uniform QC data are retained before the finite atlas is
elected; no abstract local hybrid projection assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedChartBoundaryAlignment
public import GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros
public import GeneralMultibrot.ActualPrimitiveJointSelection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveFixedChartBoundaryHybridLimit
open GeneralMultibrot.ActualPrimitiveFixedChartBoundaryAlignment
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros
open GeneralMultibrot.ActualPrimitiveJointSelection
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap (actual_green_closed_cap_compact)
namespace GeneralMultibrot.ActualPrimitiveFixedChartBoundaryProjectionZeros
set_option maxHeartbeats 5000000

theorem actual_fixed_chart_boundary_projector_zeros
    {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    (hy:X.a∈frontier (multibrotSet d))
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ):
    ∃E>0,∀{ι:Type*}(l:Ultrafilter ι)
      {F:ι→ℂ→ℂ}{K:ι→Set ℂ}(hK:∀j,IsPreconnected (K j))(hK0:∀j,(0:ℂ)∈K j)
      (hKQ:∀j,K j⊆X.model.Q)(hInv:∀j,MapsTo (F j) (K j) (K j))
      (hClose:∀j z,z∈closure X.model.W→dist (F j z) (X.G z)≤X.model.R)
      (hConv:TendstoUniformlyOn F X.G l (closure X.model.W))
      {J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}
      (hJ:∀j,IsQCAnalytic (J j) (β j))(hJK:∀j,(β j).K≤Δ)(hJ0:∀j,J j 0=0)
      (hMap:∀j,J j ''K j=filledJuliaSet d X.a)
      (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
      (hConj:∀j z,greenPotential d X.a (J j z)<ξ→J j (F j z)=criticalIter d X.a (J j z))
      {V:Set ℂ}{q₀:Tan d V}(hBase:EqOn (fn q₀) (conjugateIter d X.a X.J.symm) V)
      (q:ι→Tan d V)(hq:Tendsto q l (𝓝 q₀))(hQ:∀j,EqOn (fn (q j)) (F j) V)
      {a' a h b c e e₀:ℝ},0<a'→a'<a→a<c/(d:ℝ)→b<c→c/(d:ℝ)<e₀→e₀<e→e₀<b→e≤E→
      ∀{χ:ℂ→ℝ},(∀z,matedGreen d X.a X.J.symm z≤a'→χ z=0)→
      (∀z,matedGreen d X.a X.J.symm z∈Icc a b→χ z=1)→
      (∀z,c≤matedGreen d X.a X.J.symm z→χ z=0)→
      ∀P:Projection d X.a X.J.symm V q₀ a' a h b c e χ,
      ∀ᶠ j in l,P.proj (q j)=tanRestrict P.sub (q j):=by
  obtain ⟨E,hE,hRoom,hUniform⟩:=actual_fixed_chart_boundary_uniform_alignment_cap
    hd X (Δ:=Δ) hξ
  refine ⟨E,hE,?_⟩
  intro ι l F K hK hK0 hKQ hInv hClose hConv J β hJ hJK hJ0 hMap hAE hConj
    V q₀ hBase q hq hQ a' a h b c e e₀ ha' haa hac hbc hce₀ he₀e he₀b heE
    χ hLow hPlateau hHigh P
  obtain ⟨G,γ,hG,hGG,hG0,hGMark,hGMap,hGAE,hGC,hJoint,hInverse⟩:=
    actual_fixed_chart_boundary_hybrid_limit l hd X hy hK hK0 hKQ hInv hClose hConv hΔ
      hJ hJK hJ0 hMap hAE hξ hConj
  let C:={z:ℂ|greenPotential d X.a (X.J z)≤E}
  have hC:IsCompact C:=actual_green_closed_cap_compact hd X.a X.J E
  obtain ⟨I,βI,hI,hI0,hIMap,hIAE,hIJ,hII,hExact⟩:=
    actual_fixed_chart_boundary_align_on_cap hd X hJ hJ0 hMap hAE hξ hConj
      hG hG0 hGMap hGAE hGC hJoint hInverse hC hRoom
      (fun z hz=>hUniform G hGG hG0 hGMark hGMap z hz)
  obtain ⟨βH,hH,hHAE⟩:=actual_inverse_hybrid_AE_full_core X.qc X.map X.hol
  have hH0:X.J.symm 0=0:=by rw[←X.zero,X.J.symm_apply_apply,X.zero]
  have hEach(j:ι):∃β':BeltramiCoeff,IsQCAnalytic (I j).symm β'∧(I j).symm 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d X.a→DifferentiableAt ℂ (I j).symm z):=by
    obtain ⟨β',hQc,hAE'⟩:=actual_inverse_hybrid_AE_full_core (hI j) (hIMap j) (hIAE j)
    exact ⟨β',hQc,(I j).injective (by rw[(I j).apply_symm_apply,hI0 j]),hAE'⟩
  choose β' hIq hIzero hIhy using hEach
  have hInput:∀ᶠ j in l,∀z,(I j).symm z∈cap d X.a X.J.symm e→fn (q j) ((I j).symm z)=
      (I j).symm (criticalIter d X.a z):=by
    filter_upwards[hExact] with j hj z hz
    apply (I j).injective
    have hCz:(I j).symm z∈C:=hz.le.trans heE
    rw[hQ j (P.sub hz),hj _ hCz,(I j).apply_symm_apply,(I j).apply_symm_apply]
  have hIJ':∀z:ℂ,Tendsto (fun u:ι × ℂ=>((I u.1).symm).symm u.2) (l×ˢ𝓝 z)
      (𝓝 ((X.J.symm).symm z)):=by simpa only[Homeomorph.symm_symm] using hIJ
  by_contra hb
  have hb':∀ᶠ j in l,P.proj (q j)≠tanRestrict P.sub (q j):=
    (not_eventually.1 hb).eventually
  have hNear:∀ᶠ j in l,q j∈ball q₀ P.ε:=hq.eventually_mem (ball_mem_nhds _ P.εpos)
  obtain ⟨s,hs,hsLim,hsJ,hsI⟩:=actual_joint_select_with_eventual_condition
    (J:=fun j=>(I j).symm) (H:=X.J.symm) hq hII hIJ' (hInput.and (hNear.and hb'))
  have hFixed:=actual_genuine_same_model_projector_zeros hd X.connectedLabel hH hH0 ha' haa hac hbc
    hce₀ he₀e he₀b hBase hLow hPlateau hHigh P (fun j=>(hs j).2.1) hsLim
    (fun j=>hIq (s j)) (fun j=>hIzero (s j)) (fun j=>hIhy (s j)) hsJ hsI (fun j=>(hs j).1)
  obtain ⟨j,hj⟩:=hFixed.exists
  exact (hs j).2.2 hj
end GeneralMultibrot.ActualPrimitiveFixedChartBoundaryProjectionZeros
