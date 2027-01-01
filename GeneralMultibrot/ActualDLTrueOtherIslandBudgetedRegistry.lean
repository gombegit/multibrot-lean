/- Step3 retains the actual terminal compact island identity, not
an arbitrary outer-boundary escape. Both physically certified
families are inserted into the same finite sewn side registry. -/
module
public import GeneralMultibrot.ActualDLTrueOtherIslandRegistry
public import GeneralMultibrot.ActualDLSelectedPrefixBudgetedRegistry
public import GeneralMultibrot.ActualDLSewnFatThinRegistry
@[expose] public section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_selected_sewn_true_fat_thin_prefix_registry_budgeted 
    {B:ℝ}{q f:ℂ→ℂ}{U Kold:Set ℂ}
    (L:MarkedInitialLift B q f U)(hUc:IsCompact (closure U))(hKold:IsCompact Kold)(hKoldU:Kold⊆U)
    (R:RingCoordinates U Kold)
    {M:ℝ}{Dmax m:ℕ}(hM:0≤M){E:ℝ}(hE:0≤E)(hR:R.h⁻¹≤E*M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:width volume (actualOtherIslandFamily U K (thin 0))≤ENNReal.ofReal ((D:ℝ)*M))
    (G₁:width volume (actualOtherIslandFamily U K (thin 1))≤ENNReal.ofReal ((D:ℝ)*M))
    (G:∀j:Fin 2,SewnThinNeighborRegistryData Z F (K (thin j)))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L Kold∪completePrefixFamily L Kold)
    (hFat:∀γ∈selectedCompletePrefixSourceFamily L Kold Γ,∃P:PhysicalPrefix U γ,
      ∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1)))
:
    ∃(A':Fin (Fintype.card (sewnObstacleRegistryIndex Z))→Set (Curve Ipar ℂ))
      (C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((2*(D:ℝ)+E)*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  have hFull:∀γ∈selectedCompletePrefixSourceFamily L Kold Γ,∃P:PhysicalPrefix U γ,SewnFatThinContactsWhenMissed Z F K thin P:=by
    intro γ hγ
    obtain ⟨P,hP⟩:=hFat γ hγ
    exact ⟨P,⟨hP,fun j h=>(G j).actual_thin_petal_from_hits P h⟩⟩
  obtain ⟨A,C,hAS,hCS,hA,hC,hPrior⟩:=actual_sewn_true_fat_thin_prefix_registry_smooth_when_missed hM Z F K hK hDis thin hThin
    G₀ G₁ (selectedCompletePrefixSourceFamily L Kold Γ) hFull
  have hC':width volume C≤ENNReal.ofReal (2*(D:ℝ)*(M+1)):=
    hC.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤(D:ℝ) by positivity]))
  exact actual_selected_original_prefix_registry_budgeted L hUc hKold hKoldU R hM (by positivity) hE hR
    A hCS hAS hA hC' Γ hΓ hPrior


end GeneralMultibrot.ActualDLRealAttachment
