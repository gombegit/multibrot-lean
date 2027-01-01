/-
Original-plane DL record prefix registry. The full earlier lift is
the SAME actual selected maximal marked continuation. Its exact
physical side registry is projected through that immersion; failed
earlier lifts are charged the actual previous-level annular width.
-/
module
public import GeneralMultibrot.ActualDLTruncatedPrefixFamilies
public import GeneralMultibrot.ActualDLProjectedRegistry
public import GeneralMultibrot.CanonicalActualRetainedLightWidth

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Only smooth source curves from the exact maximal marked full
earlier lifts, not independent paths or arbitrary choices of sheets. -/
def completePrefixSourceFamily {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
    (A:MarkedInitialLift B q f D)(K:Set ℂ):Set (Curve Ipar ℂ):=
  {γ|∃(x s:ℝ)(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)(p:ℂ),p∈K∧
    ∃L:TruncatedPrefixLift A hx hs p,
      γ=smoothCurve L.g L.gd.continuousOn∧
      L.τ=s∧L.g 1∈D∧f (L.g 1)=targetLeaf q x s∧Tendsto L.g (𝓝[<] (1:ℝ)) (𝓝 (L.g 1))}

/-- True full marked prefix is the projection of the literal
corresponding completed source family member. -/
theorem actual_complete_prefix_projection {B:ℝ}{q f:ℂ→ℂ}{D K:Set ℂ}
    (A:MarkedInitialLift B q f D):
    completePrefixFamily A K⊆smoothProjectedFamily A.fdiff (completePrefixSourceFamily A K):=by
  intro γ hγ
  obtain ⟨x,s,hx,hs,p,hp,L,rfl,hFull⟩:=hγ
  have hEq:EqOn (targetPrefix q x s) (fun t=>f (L.g t)) Ipar:=by
    intro t ht
    change targetLeaf q x (s*t)=f (L.g t)
    have hh:=L.physical t ht
    rw [hFull.1] at hh
    exact hh.symm
  exact ⟨L.g,L.gd,L.gm,⟨x,s,hx,hs,p,hp,L,rfl,hFull⟩,smoothCurve_eqOn hEq⟩

/-- Each member of the exact source family has a genuinely
completed original-point marked smooth prefix. This is the path
to which actual fat/thin/spiral geometry is applied. -/
theorem actual_complete_prefix_source_path {B:ℝ}{q f:ℂ→ℂ}{D K:Set ℂ}
    (A:MarkedInitialLift B q f D)(qi:InjOn q (GeneralMultibrot.FoliatedRectangleFlow.Bx B))
    {γ:Curve Ipar ℂ}(hγ:γ∈completePrefixSourceFamily A K):
    ∃(x s:ℝ)(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)(p:ℂ),p∈K∧
      ∃(L:TruncatedPrefixLift A hx hs p),
        γ=smoothCurve L.g L.gd.continuousOn∧L.τ=s∧L.g 1∈D∧f (L.g 1)=targetLeaf q x s∧
        ∃P:PhysicalPrefix D γ,P.g 0=p∧P.g 1=L.g 1∧∀t∈Ipar,f (P.g t)=targetPrefix q x s t:=by
  obtain ⟨x,s,hx,hs,p,hp,L,rfl,hFull⟩:=hγ
  obtain ⟨P,h0,h1,hRel⟩:=L.complete_physical_prefix qi hFull
  exact ⟨x,s,hx,hs,p,hp,L,rfl,hFull.1,hFull.2.1,hFull.2.2.1,P,h0,h1,hRel⟩

/-- Actual original-plane registry. Complete source prefixes use
the already physically proved side/crossing families. The failed
marked initial continuation requires no geometry assumption and
its width ≤R.h⁻¹ is derived directly. The numerical factor is
the fixed local crossing budget plus one earlier peripheral width. -/
theorem actual_original_prefix_registry_from_full_lifts
    {B:ℝ}{q f:ℂ→ℂ}{D K:Set ℂ}
    (L:MarkedInitialLift B q f D)(hDc:IsCompact (closure D))(hK:IsCompact K)(hKD:K⊆D)
    (R:RingCoordinates D K){N Dmax m:ℕ}{M V:ℝ}(hM:0≤M)(hV:0≤V)(hR:R.h⁻¹≤M)
    {C:Set (Curve Ipar ℂ)}(A:Fin N→Set (Curve Ipar ℂ))
    (hCS:SmoothFamilyIn D C)(hAS:∀i,SmoothFamilyIn D (A i))
    (hA:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1)))
    (hPrior:∀γ∈completePrefixSourceFamily L K,∃δ∈C∪⋃i,A i,Subcurve γ δ)
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L K∪completePrefixFamily L K):
    ∃(A':Fin N→Set (Curve Ipar ℂ))(C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((V+1)*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  obtain ⟨A',C',hA',hC',hPS⟩:=actual_projected_finite_registry L.Dopen L.fdiff L.fregular A hCS hAS hA hC hPrior
  let Fail:=failedPrefixFamily L K
  have hFail:width volume Fail≤ENNReal.ofReal M:=by
    refine (actual_failed_truncated_prefix_width L hDc hK hKD R).trans ?_
    rw [←ENNReal.ofReal_inv_of_pos R.chart.af.h_pos]
    exact ENNReal.ofReal_le_ofReal hR
  have hSum:width volume (Fail∪C')≤ENNReal.ofReal ((V+1)*(M+1)):=by
    refine (actual_width_union_le _ _).trans ((add_le_add hFail hC').trans ?_)
    rw [←ENNReal.ofReal_add hM (mul_nonneg hV (by linarith))]
    exact ENNReal.ofReal_le_ofReal (by ring_nf;linarith)
  refine ⟨A',Fail∪C',hA',hSum,?_⟩
  intro γ hγ
  rcases hΓ hγ with h|h
  · exact ⟨γ,Or.inl (Or.inl h),actual_subcurve_refl γ⟩
  · obtain ⟨δ,hδ,hSub⟩:=hPS γ (actual_complete_prefix_projection L h)
    exact ⟨δ,hδ.elim (fun hc=>Or.inl (Or.inr hc)) Or.inr,hSub⟩

end GeneralMultibrot.ActualDLRealAttachment
