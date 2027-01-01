/- At a true strict root of an elected fixed-y physical scalar,
compare its possibly non-base projector with an actual tiny canonical
boundary weight built from the SAME true hybrid core. Reverse radius
slack and the nonzero derivative on the common Banach domain force
an analytic unit, hence exactly the canonical physical multiplicity. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonTinyScalarWithWeight
public import GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
public import GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
public import GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
public import GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveBoundaryPhysicalWeight
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveBanachAnalyticOneWayDivision
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
namespace GeneralMultibrot.ActualPrimitiveStrictChartTinyCanonicalWeight
set_option maxHeartbeats 4500000

theorem actual_strict_chart_tiny_canonical_weight
    {d:ℕ}(hd:2≤d){X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:IsBounded X)
    (Z:CopyCorridorRoomChart d hd){Δ ξ:ℝ}(D:RobustReverseBoundaryScalarDatum Z Δ ξ)
    (hW:closure Z.model.W⊆closure X)(hV:cap d Z.a Z.J.symm D.datum.e⊆X)
    {q₀:Tan d X}
    (hClose:∀z∈closure Z.model.W,dist (fn q₀ z) (Z.G z)≤Z.model.R)
    (hBall:tanRestrict hV q₀∈ball D.datum.p₀ D.rOp)
    (B:BoundaryScalar d Z.a X q₀)
    (hBA:AnalyticAt ℂ B.eval q₀)(hB0:B.eval q₀=0)(hBD:fderiv ℂ B.eval q₀≠0)
    (hTiny:∀ᶠ q in 𝓝 q₀,B.eval q=0→
      ∃K:Set ℂ,IsPreconnected K∧(0:ℂ)∈K∧K⊆Z.model.Q∧MapsTo (fn q) K K∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''K=filledJuliaSet d Z.a∧(∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d Z.a (J z)<ξ→J (fn q z)=criticalIter d Z.a (J z)))
    {c:ℂ}(q:ℂ→Tan d X)(hq:AnalyticAt ℂ q c)(hqc:q c=q₀):
    analyticOrderNatAt (D.datum.Ψ∘tanRestrict hV∘q) c=
      analyticOrderNatAt (B.eval∘q) c:=by
  letI:=ActualPrimitiveBanachSlice.complete (by omega:0<d) hX hX0
  let ρ:=tanRestrict (d:=d) hV
  let f:=D.datum.Ψ∘ρ
  have hVBall:ρ q₀∈ball D.datum.p₀ D.datum.r:=ball_subset_ball D.rOpLe hBall
  have hf:AnalyticAt ℂ f q₀:=(D.datum.analytic _ hVBall).comp (ρ.analyticAt q₀)
  have hDf:fderiv ℂ f q₀≠0:=by
    rw[fderiv_comp q₀ (D.datum.analytic _ hVBall).differentiableAt ρ.differentiableAt,ρ.fderiv]
    exact D.transverseAll (ρ q₀) hBall hXb hV
  have hRoom:∀ᶠ q in 𝓝 q₀,∀z∈closure Z.model.W,dist (fn q z) (Z.G z)≤D.revRadius:=by
    filter_upwards[ball_mem_nhds q₀ (sub_pos.2 D.reverseMargin)] with q hq z hz
    calc _≤dist (fn q z) (fn q₀ z)+dist (fn q₀ z) (Z.G z):=dist_triangle _ _ _
      _≤‖q-q₀‖+Z.model.R:=add_le_add (by rw[dist_eq_norm];exact fn_sub_le q q₀ (hW hz)) (hClose z hz)
      _≤D.revRadius:=by
        have hh:‖q-q₀‖<D.revRadius-Z.model.R:=by simpa[mem_ball,dist_eq_norm] using hq
        linarith
  have hInc:∀ᶠ q in 𝓝 q₀,B.eval q=0→f q=0:=by
    filter_upwards[hTiny,hRoom] with q hq hR
    intro hz
    obtain ⟨K,hK,hK0,hKQ,hInv,J,β,hJ,hJK,hJ0,hMap,hAE,hConj⟩:=hq hz
    have hFix:=D.reverseLarge hK hK0 hKQ hInv hR hJ hJK hJ0 hMap hAE hConj
      (ρ q) (fn_tanRestrict_eq hV q)
    change D.datum.Ψ (ρ q)=0
    rw[D.datum.literal,hFix,sub_self,map_zero]
  obtain ⟨u,hu,hu0,hUnit⟩:=actual_banach_analytic_one_way_unit hBA hf hB0 hBD hDf hInc
  have hUnitAt:∀ᶠ p in 𝓝 (q c),f p=u p*B.eval p:=hqc.symm ▸ hUnit
  have hUnitPhys:∀ᶠ t in 𝓝 c,f (q t)=u (q t)*B.eval (q t):=
    hq.continuousAt.tendsto.eventually hUnitAt
  have huPhys:AnalyticAt ℂ (u∘q) c:=by rw[←hqc] at hu;exact hu.comp hq
  have hBPhys:AnalyticAt ℂ (B.eval∘q) c:=by
    have h' : AnalyticAt ℂ B.eval (q c) := by rw[hqc]; exact hBA
    exact h'.comp hq
  exact actual_overlap_unit_order hBPhys huPhys (by change u (q c) ≠ 0;rw[hqc];exact hu0) hUnitPhys

end GeneralMultibrot.ActualPrimitiveStrictChartTinyCanonicalWeight
