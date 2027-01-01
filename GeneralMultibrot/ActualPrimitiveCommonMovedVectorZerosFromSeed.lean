/- The actual single reference seed of the common moving projector
gives a uniform neighborhood on which its literal scalar zeros are
exactly vector zeros. This is independent of the number of
physical roots and uses no assumption of moving-projector rank. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
public import GeneralMultibrot.ActualPrimitiveUniformMovingScalarVectorZeros
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveUniformMovingScalarVectorZeros
namespace GeneralMultibrot.ActualPrimitiveCommonMovedVectorZerosFromSeed
set_option autoImplicit false

theorem actual_common_moved_vector_zeros_from_seed
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}(hH0:H 0=0){X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels)
    (hSeed:∀ᶠ j in atTop,∃Fj:Tan d (cap d y H S.s)→ℂ,
      AnalyticAt ℂ Fj (M.pbase j)∧Fj (M.pbase j)=0∧fderiv ℂ Fj (M.pbase j)≠0∧
      ∀ᶠ p in 𝓝 (M.pbase j),Fj p=0→M.g j p=tanRestrict S.P.sub p):
    ∃ρ>0,ρ≤M.r∧∀ᶠ j in atTop,∀p∈ball (tanRestrict S.sub q₀) ρ,
      moved_scalar M j p=0↔M.g j p=tanRestrict S.P.sub p:=by
  obtain ⟨hVo,_,_,_,_,hV0⟩:=actual_mated_open_cap hd hy H S.sPos
  letI:CompleteSpace (Tan d (cap d y H S.s)):=complete (by omega) hVo (hH0 ▸ hV0)
  obtain ⟨B,hB,hBase,hR,hF,hBound,hPt,v,hv⟩:=actual_common_moved_scalar_data hd hy hH0 M
  have hSeed':∀ᶠ j in atTop,∃Fj:Tan d (cap d y H S.s)→ℂ,
      AnalyticAt ℂ Fj (M.pbase j)∧Fj (M.pbase j)=0∧fderiv ℂ Fj (M.pbase j)≠0∧
      ∀ᶠ p in 𝓝 (M.pbase j),Fj p=0→moved_residual M j p=0:=by
    filter_upwards[hSeed] with j hj
    obtain ⟨Fj,hFj,hFj0,hFjD,hClass⟩:=hj
    exact ⟨Fj,hFj,hFj0,hFjD,hClass.mono fun p hp h0=>by simp[moved_residual,hp h0]⟩
  obtain ⟨ρ,hρ,hρr,hZeros⟩:=actual_moving_scalar_vector_zero_uniform M.rPos hB
    hBase S.scalar0 hR hBound hPt hv M.baseLim hSeed'
  refine ⟨ρ,hρ,hρr,?_⟩
  filter_upwards[hZeros] with j hj p hp
  exact (hj p hp).trans (sub_eq_zero.trans eq_comm)
end GeneralMultibrot.ActualPrimitiveCommonMovedVectorZerosFromSeed
