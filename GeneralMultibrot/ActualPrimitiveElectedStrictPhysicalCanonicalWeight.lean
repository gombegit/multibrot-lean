/- The scalar order of an elected strict chart is the order of an
actual physical canonical weight. The auxiliary smaller projector is
built at the recovered physical return (not the atlas model), and its
zero locus proves the old projector fixed by the actual reverse
radius. Both scalar germs use the identical normalized polynomial. -/
module
public import GeneralMultibrot.ActualPrimitiveStrictChartTinyCanonicalWeight
public import GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
public import GeneralMultibrot.ActualPrimitivePhysicalTanRestrictionIdentity
public import GeneralMultibrot.ActualPrimitiveFrameChangeReturn
public import GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
public import GeneralMultibrot.ActualPrimitiveBoundaryWeightAssignedOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology Polynomial
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveElectedPhysicalScalarPackets
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveCommonTinyScalarWithWeight
open GeneralMultibrot.ActualPrimitiveStrictChartTinyCanonicalWeight
open GeneralMultibrot.ActualPrimitiveFrameChangeReturn
open GeneralMultibrot.ActualPrimitiveCompactFrameInnerCore
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitivePhysicalTanRestrictionIdentity
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveBoundaryWeightAssignedOrder
open GeneralMultibrot.ActualPrimitiveHeterogeneousActualGoodWeights
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open TauCeti
namespace GeneralMultibrot.ActualPrimitiveElectedStrictPhysicalCanonicalWeight
set_option autoImplicit false
set_option maxHeartbeats 7500000

theorem actual_elected_strict_physical_canonical_weight
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    (Z:JetChart d hd){Δ ξ:ℝ}(D:RobustReverseBoundaryScalarDatum Z.toCopyCorridorRoomChart Δ ξ)
    (σ a:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(L:ℝ){Y:Set ℂ}
    (P:PhysicalScalarPacket (n:=n) Z D.datum σ a L Y)
    {c:ℂ}(hc:c∈physicalOO (n:=n) Z σ a L)
    {b B C ρ:ℝ}(F:CorridorFrame d Y b B C ρ)
    (hy:F.a=Z.a)(hy0:Z.a≠0)
    (hF:EqOn F.P (actualReturn d n σ c) F.L.U)
    (hKQ:fill F.L⊆Z.model.Q)
    (M:Frame d F.P)(hML:closure M.U⊆F.L.U)(hFill:fill M=fill F.L)
    {r₀ ρ₀ θ b₀ M₀:ℝ}(hr₀:0<r₀)(hr₀1:r₀<1)
    (hρ0:0≤ρ₀)(hρr:ρ₀<r₀^d)(hθ0:(1:ℝ)/2<θ)(hθ1:θ<1)(hθρ:ρ₀<θ^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    (hBound:∀z∈closure M.U,‖M.target.ψ z‖≤ρ₀)
    (hSource:b₀≤‖deriv M.source.φ 0‖)
    (hTarget:∀α∈closedBall (0:ℂ) (1/2),‖deriv M.target.φ α‖≤M₀)
    (hUniform:∀{G:ℂ→ℂ}(N:Frame d G)(hZero:(0:ℂ)∈fill N)
      (hCut:∀z∈closure N.U,‖N.target.ψ z‖≤(1+ρ₀/θ^d)/2)
      (hRat:‖deriv N.target.φ 0‖≤(4*M₀/b₀)*‖deriv N.source.φ 0‖)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill N=filledJuliaSet d Z.a)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill N⊆O)
      (hConj₀:∀z∈O,J₀ (G z)=criticalIter d Z.a (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J₀ z),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill N=filledJuliaSet d Z.a∧
        (∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d Z.a (J z)<ξ→J (G z)=criticalIter d Z.a (J z))):
    ∃W:BoundaryPhysicalWeight d n σ c Z.a,
      W.weight=analyticOrderNatAt P.Ψ c:=by
  have hOld:c∈closure (Z.model.openClass d (n+1) (coeffScale d n σ) Z.cap Z.Up a):=
    closure_mono inter_subset_left (subset_closure hc)
  obtain ⟨Wold⟩:=actual_model_chart_weak_of_closure hd hp Z.model
    (coeffScale d n σ) (coeff_scale_continuous _ _ _) Z.cap Z.Up hOld
  have hcW:=P.room (subset_closure hc)
  obtain ⟨δ,hδ,hδL⟩:=M.compact.exists_cthickening_subset_open F.L.Uopen hML
  let X:=Z.model.W∪thickening δ (closure M.U)
  have hXo:IsOpen X:=Z.model.Wopen.union isOpen_thickening
  have hXb:IsBounded X:= (Z.model.Wcompact.isBounded.subset subset_closure).union M.compact.isBounded.thickening
  have hX0:(0:ℂ)∈X:=Or.inl (Z.model.HW (subset_closure Z.model.zero))
  have hMX:closure M.U⊆X:=fun z hz=>Or.inr (self_subset_thickening hδ _ hz)
  have hW:closure Z.model.W⊆closure X:=closure_mono subset_union_left
  have hV:cap d Z.a Z.J.symm D.datum.e⊆X:=
    subset_closure.trans (D.datum.room.trans subset_union_left)
  obtain ⟨q,hqa,hEq⟩:=actual_original_normalized_Banach_family hd σ hσ
    (U:=P.W) hXb P.scale
  have hLocal:∀ᶠ t in 𝓝 c,EqOn (fn (q t)) (actualReturn d n σ t) (closure X):=
    Filter.eventually_of_mem (P.openW.mem_nhds hcW) fun t ht=>hEq t ht
  have hPhys:∀ᶠ t in 𝓝 c,EqOn (fn (P.q t)) (actualReturn d n σ t)
      (closure (cap d Z.a Z.J.symm D.datum.e)):=
    Filter.eventually_of_mem (P.openW.mem_nhds hcW) fun t ht=>P.eqReturn t ht
  have hRestr:=actual_physical_tan_restriction_identity hV hLocal hPhys
  have hAt:EqOn (fn (q c)) (actualReturn d n σ c) (closure X):=hLocal.self_of_nhds
  have hEqM:EqOn F.P (fn (q c)) M.U:=fun z hz=>
    (hF (hML (subset_closure hz))).trans (hAt (subset_closure (hMX (subset_closure hz)))).symm
  have h0M:(0:ℂ)∈M.U:=fill_sub_source M (hFill.symm ▸ F.zero)
  obtain ⟨N,hNU,hNV,hSf,hSp,hTf,hTp,hω,hFillN⟩:=actual_frame_change_return M hEqM h0M
  have hNMX:closure N.U⊆X:=by rwa[hNU]
  have hBoundN:∀z∈closure N.U,‖N.target.ψ z‖≤ρ₀:=by rw[hNU,hTp];exact hBound
  have hSourceN:b₀≤‖deriv N.source.φ 0‖:=by rwa[hSf]
  have hTargetN:∀α∈closedBall (0:ℂ) (1/2),‖deriv N.target.φ α‖≤M₀:=by rw[hTf];exact hTarget
  have hInner:=actual_frame_core_strict_inner_disk (by omega:0<d) N hr₀ hr₀1 hρr hBoundN
  have hNF:fill N=fill F.L:=hFillN.trans hFill
  let O:=F.O∩M.U
  have hOo:IsOpen O:=F.Oopen.inter M.Uopen
  have hNO:fill N⊆O:=subset_inter (hNF.symm ▸ F.core) (hFillN.symm ▸ fill_sub_source M)
  have hOX:O⊆X:=inter_subset_right.trans (subset_closure.trans hMX)
  have hConj:∀z∈O,F.J (fn (q c) z)=criticalIter d Z.a (F.J z):=by
    intro z hz
    rw[←hEqM hz.2,←hy]
    exact F.conj z hz.1
  have hNQ:fill N⊆Z.model.Q:=hNF.symm ▸ hKQ
  have hMap:F.J ''fill N=filledJuliaSet d Z.a:=by rw[hNF,←hy];exact F.img
  have hAE:∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ F.J z:=hNF.symm ▸ F.ae
  obtain ⟨S,hSH,hSA,hS0,hSD,hTiny⟩:=actual_common_tiny_scalar_with_weight hd hXo hXb hX0
    N hNMX hr₀ hr₀1 hρ0 hθ0 hθ1 hθρ hb₀ hM₀ hBoundN hSourceN hTargetN hInner
    D.datum.boundary hy0 F.J F.β F.qc F.center hMap hAE
    hOo Z.model.Qopen Z.model.Qopen hNO hNQ hNQ hOX hConj hUniform
  have hClose:∀z∈closure Z.model.W,dist (fn (q c) z) (Z.G z)≤Z.model.R:=by
    intro z hz
    rw[hAt (hW hz)]
    exact (actual_chart_norm_pointwise d (n+1) (coeffScale d n σ) Z.G (closure Z.model.W)
      Z.model.Wcompact Z.model.gcont c Z.model.Rpos.le).1 Wold.near z hz
  have hBall:tanRestrict hV (q c)∈ball D.datum.p₀ D.rOp:=by
    rw[mem_ball,dist_eq_norm]
    apply (tan_dist_le Z.model.Rpos.le ?_).trans_lt D.radiusOp
    intro z hz
    rw[fn_tanRestrict_eq hV (q c) hz,D.datum.base hz]
    exact by simpa only[dist_eq_norm] using hClose z (subset_closure (D.datum.room hz))
  have hOrder:=actual_strict_chart_tiny_canonical_weight hd hXo hX0 hXb
    Z.toCopyCorridorRoomChart D hW hV hClose hBall S hSA hS0 hSD
    (hTiny.mono fun p hp hz=>by
      obtain ⟨K,hK,hK0,hKQ,_,hInv,J,β,hJ,hJK,hJ0,hImg,hAE,hConj⟩:=hp hz
      exact ⟨K,hK,hK0,hKQ,hInv,J,β,hJ,hJK,hJ0,hImg,hAE,hConj⟩)
    q (hqa c hcW) rfl
  have hSCore:S.H ''filledJuliaSet d Z.a=fill N:=by
    rw[hSH,←hMap,image_image];simp
  have hSCoreQ:S.H ''filledJuliaSet d Z.a⊆Z.model.Q:=hSCore.symm ▸ hNQ
  obtain ⟨W,hWeight⟩:=actual_boundary_physical_weight_from_scalar hd hp Z.connectedLabel
    Z.model Z.cap Z.Up a hOld hXb (hqa c hcW) hLocal S hSCoreQ
  have hGerm:(D.datum.Ψ∘tanRestrict hV∘q)=ᶠ[𝓝 c]P.Ψ:=by
    filter_upwards[hRestr] with t ht
    change D.datum.Ψ (tanRestrict hV (q t))=P.Ψ t
    rw[ht,P.literal]
  exact ⟨W,hWeight.trans (hOrder.symm.trans (TauCeti.analyticOrderNatAt_congr hGerm))⟩

end GeneralMultibrot.ActualPrimitiveElectedStrictPhysicalCanonicalWeight
