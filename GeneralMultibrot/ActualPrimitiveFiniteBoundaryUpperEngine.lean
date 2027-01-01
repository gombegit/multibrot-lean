/- Full actual finite-branch moving upper engine after selection of
corrected incoming sequences. First choose one true canonical
boundary scalar sufficiently narrow for their exact collars, then
one actual common moved family, then a cofinal sequence on which all
selected physical points and one reference seed have true fixedness
and high exterior identity. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonMovedFamilyFiniteDiagonals
public import GeneralMultibrot.ActualPrimitiveRestrictIncomingBranch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
open GeneralMultibrot.ActualPrimitiveRestrictIncomingBranch
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedFamilyFiniteDiagonals
namespace GeneralMultibrot.ActualPrimitiveFiniteBoundaryUpperEngine
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_finite_boundary_upper_engine
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)
    (hll:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    (hKX:H ''filledJuliaSet d y⊆X)
    {q:I→ℕ→Tan d X}(hq:∀i,Tendsto (q i) atTop (𝓝 q₀))
    (T:∀i,IncomingBranch d hd y labels H X (q i)):
    ∃S:CanonicalBoundaryChart d y H X q₀,∃φ:ℕ→ℕ,StrictMono φ∧∃M:CommonMovedFamily hd S (labels∘φ),
      (∀ᶠ j in atTop,∀i:I,
        let p:=tanRestrict S.sub (q i (φ j))
        p∈ball (tanRestrict S.sub q₀) M.r∧M.g j p=tanRestrict S.P.sub p∧
        ∀z,S.c/(d:ℝ)<greenPotential d (labels (φ j)) z→
          S.P.Φ p (H (cross d hd (labels (φ j)) y z))=
            M.u (j,p)*(M.D (j,p) (M.R j z)-M.D (j,p) (M.R j 0)))∧
      (∀ᶠ j in atTop,M.pbase j∈ball (tanRestrict S.sub q₀) M.r∧
        M.g j (M.pbase j)=tanRestrict S.P.sub (M.pbase j)∧
        ∀z,S.c/(d:ℝ)<greenPotential d (labels (φ j)) z→
          S.P.Φ (M.pbase j) (H (cross d hd (labels (φ j)) y z))=
            M.u (j,M.pbase j)*(M.D (j,M.pbase j) (M.R j z)-M.D (j,M.pbase j) (M.R j 0))):=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨S,hRoom⟩:=actual_canonical_boundary_chart_after_finite_limits
    hd hy hH hH0 hHybrid hX hX0 hXb hBase hJet hKX T
  obtain ⟨τ,hτ,⟨M₁⟩⟩:=actual_common_moved_boundary_family hd hy hH hH0 hHybrid S hJet hl hlNe hll
  let T₁(i:I):=restrict_incoming_branch S.sub (reindex_incoming_branch (T i) τ hτ)
  have hq₁(i:I):Tendsto (fun j=>tanRestrict S.sub (q i (τ j))) atTop (𝓝 (tanRestrict S.sub q₀)):=
    (tanRestrict S.sub).continuous.continuousAt.tendsto.comp ((hq i).comp hτ.tendsto_atTop)
  obtain ⟨ψ,hψ,M,hGood,hSeed⟩:=actual_common_moved_family_finite_diagonals hd hyM
    (fun j=>hl (τ j)) (hll.comp hτ.tendsto_atTop) hH hH0 S M₁ hq₁ T₁ hRoom
  exact ⟨S,τ∘ψ,hτ.comp hψ,M,hGood,hSeed⟩
end GeneralMultibrot.ActualPrimitiveFiniteBoundaryUpperEngine
