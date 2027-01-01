/-
Source-correct selected H4 prefix registry. Only actual prefixes
of the retained good leaves are classified: arbitrary intermediate
truncations of unrelated leaves need not have any of the DL
fat/thin/spiral endpoint geometry. Each selected full source
prefix retains its own genuine maximal lift, same original
target curve and exact terminal point.
-/
module
public import GeneralMultibrot.ActualDLSelectedPrefixRegistry
public import GeneralMultibrot.ActualDLTruncatedOriginalRegistry

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_selected_original_prefix_registry_budgeted
    {B:ℝ}{q f:ℂ→ℂ}{D K:Set ℂ}
    (L:MarkedInitialLift B q f D)(hDc:IsCompact (closure D))(hK:IsCompact K)(hKD:K⊆D)
    (R:RingCoordinates D K){N Dmax m:ℕ}{M V E:ℝ}(hM:0≤M)(hV:0≤V)(hE:0≤E)(hR:R.h⁻¹≤E*M)
    {C:Set (Curve Ipar ℂ)}(A:Fin N→Set (Curve Ipar ℂ))
    (hCS:SmoothFamilyIn D C)(hAS:∀i,SmoothFamilyIn D (A i))
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1)))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L K∪completePrefixFamily L K)
    (hPrior:∀γ∈selectedCompletePrefixSourceFamily L K Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ):
    ∃(A':Fin N→Set (Curve Ipar ℂ))(C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((V+E)*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  obtain ⟨A',C',hA',hC',hPS⟩:=actual_projected_finite_registry L.Dopen L.fdiff L.fregular A hCS hAS hA hC hPrior
  let Fail:=failedPrefixFamily L K
  have hFail:width volume Fail≤ENNReal.ofReal (E*M):=by
    refine (actual_failed_truncated_prefix_width L hDc hK hKD R).trans ?_
    rw [←ENNReal.ofReal_inv_of_pos R.chart.af.h_pos]
    exact ENNReal.ofReal_le_ofReal hR
  have hSum:width volume (Fail∪C')≤ENNReal.ofReal ((V+E)*(M+1)):=by
    refine (actual_width_union_le _ _).trans ((add_le_add hFail hC').trans ?_)
    rw [←ENNReal.ofReal_add (mul_nonneg hE hM) (mul_nonneg hV (by linarith))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hE])
  refine ⟨A',Fail∪C',hA',hSum,?_⟩
  intro γ hγ
  rcases hΓ hγ with h|h
  · exact ⟨γ,Or.inl (Or.inl h),actual_subcurve_refl γ⟩
  · obtain ⟨δ,hδ,hSub⟩:=hPS γ (actual_selected_complete_prefix_projection L Γ ⟨hγ,h⟩)
    exact ⟨δ,hδ.elim (fun hc=>Or.inl (Or.inr hc)) Or.inr,hSub⟩

end GeneralMultibrot.ActualDLRealAttachment
