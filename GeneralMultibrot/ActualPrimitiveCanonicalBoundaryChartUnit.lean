/- Both canonical scalars refer to the same actual normalized fixed-label
return. No graph identification is used in their analytic comparison. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
public import GeneralMultibrot.ActualPrimitiveTwoExistingScalarUnitViaTiny
@[expose] public section
noncomputable section
open Set Filter Topology Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveTwoExistingScalarUnitViaTiny
namespace GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartUnit
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_canonical_boundary_chart_unit
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (hKX:H ''filledJuliaSet d y⊆X)
    {q₀:Tan d X}
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    (S T:CanonicalBoundaryChart d y H X q₀):
    ∃u:Tan d X→ℂ,AnalyticAt ℂ u q₀∧u q₀≠0∧
      ∀ᶠ q in 𝓝 q₀,T.Ψ (tanRestrict T.sub q)=u q*S.Ψ (tanRestrict S.sub q):=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨hSopen,_,_,_,hScl,hS0⟩:=actual_mated_open_cap hd hyM H S.sPos
  have hS0':(0:ℂ)∈cap d y H S.s:=hH0 ▸ hS0
  have hξ0:0<S.ξ:=S.aPos.trans (S.lower.trans (S.aH.trans (S.hB.trans
    (S.bC.trans S.cξ))))
  have hξExt:S.ξ<S.ξext:=S.ξs.trans S.sExt
  have hCap:cap d y H S.ξ⊆cap d y H S.s:=fun z hz=>hz.trans S.ξs
  have hRoom:closure (cap d y H S.s)⊆cap d y H S.ξext:=
    fun z hz=>(hScl hz).trans_lt S.sExt
  have hSe:0<S.e:=lt_trans (div_pos (S.aPos.trans (S.lower.trans
    (S.aH.trans (S.hB.trans S.bC)))) (by exact_mod_cast (show 0<d by omega))) S.cde
  have hTe:0<T.e:=lt_trans (div_pos (T.aPos.trans (T.lower.trans
    (T.aH.trans (T.hB.trans T.bC)))) (by exact_mod_cast (show 0<d by omega))) T.cde
  exact actual_two_existing_scalar_unit_via_tiny hd hy hH hH hH0 hH0 hAE hAE rfl
    S.sub T.sub S.sub hX hX0 hXb hSopen hS0' hX hKX q₀
    (fun _ _=>rfl) S.base hξ0 hξExt hCap hRoom S.HolExt hJet
    hSe hTe S.P T.P S.scalar T.scalar S.scalar0 T.scalar0
    (S.transvCommon hXb S.sub) (T.transvCommon hXb T.sub) S.fixed T.fixed

end GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartUnit
