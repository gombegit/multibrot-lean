/- Private general-degree Multibrot AL6.3: genuine lower-lower
trivial/hop internal gap can touch only an isolated inverse
island or the actual critical flower's fan material. Both
cases yield true fixed-end avoiding coarse representative,
including the possibility of a whole turn inside the isolated
island (that remains harmless for this internal contact). -/
module
public import GeneralMultibrot.ActualALFanContactAssembly
public import GeneralMultibrot.CanonicalActualFineGapCompression

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualFanGapPhysicalReplacement
open GeneralMultibrot.ActualALFanContactAssembly GeneralMultibrot.ActualALRelativeFanPresetMark
noncomputable section
namespace GeneralMultibrot.ActualALInternalHopAllCases
set_option maxHeartbeats 1750000

/-- For a genuine isolated inverse island, any actual lower-lower
path is changed into its true small avoiding collar, keeping both
original coarse endpoint contacts. No fine winding restriction
is needed for this special case. -/
theorem actual_isolated_internal_gap_fixed_end {K Y Z D:Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (hZ:IsOpen Z)(hYZ:Y⊆Z)(hD:IsOpen D)(hKD:K⊆D)
    (A:AF Y (𝓝ˢ K) P h)(B:AF Z N Q k)
    {s t:S k}(γ:Path s t)(hs:Q s∈K)(ht:Q t∈K)
    {J L:Set ℝ}(α:ProperIdealPath h 0 0 J L)
    (hPhys:∀v∈Ioo (0:I) 1,P (α.path v)=Q (γ v)):
    ∃δ:Path ((B.maps.restrict:S k→Z) s) ((B.maps.restrict:S k→Z) t),
      (∀v,(δ v:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  obtain ⟨l,u,τ,hτ,hx,hy,hLow⟩:=actual_AL_isolated_side_collar A hD hKD (α.path 0).re (α.path 1).re
  obtain ⟨β,_,h0,h1,_,_,hRect,_⟩:=actual_fine_gap_pinned_low_rectangle (T:=id)
    continuous_id.continuousOn (fun _ hz=>hz) α α (fun _ _=>rfl) hτ hx hy
  exact actual_lower_lower_internal_gap_rectangle hZ hYZ A B α β h0 h1 γ hPhys hD (hKD hs) (hKD ht)
    (fun v hv=>hLow _ (β.interior v hv) (hRect v hv)) hτ hx hy hLow

/-- The actual two nonperiodic contact possibilities for the entire
fine island. The second branch is the true attached-fan geometry
with its actual marked intervals and exact selected vertical trace. -/
def ActualInternalContactCase {d:ℕ}(hd:2≤d)(c:ℂ)(E M W D:Set ℂ)(η:ℝ→ℂ)
    {ψ ξ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd ξ P h)(z w:ℂ):Prop:=
  E⊆D∨∃K:Set ℂ,∃F:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
    Nonempty (RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)∧
    (W\K)\(η '' Icc 0 1)⊆D∧z∈E\K∧w∈E\K

/-- Full physical trivial/hop internal replacement for the genuine
isolated or critical-fan case. Endpoint marks are the original
fine ordinary coordinates and the same-fan label is derived. -/
theorem actual_AL_trivial_hop_internal_all_cases {d:ℕ}(hd:2≤d){c:ℂ}
    {E M W D Y Z:Set ℂ}{η:ℝ→ℂ}{ψ ξ P Q:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (R:ReflectedOrdinaryEnd ξ P h)(hD:IsOpen D)(hE:IsCompact E)(hEF:E⊆filledJuliaSet d c)
    (hYZ:Y⊆Z)(hZ:IsOpen Z)(hYE:Y⊆Eᶜ)(A:AF Y (𝓝ˢ E) P h)(B:AF Z N Q k)
    (E':ExteriorPair E ψ ξ){s t:S k}(γ:Path s t)(hs:Q s∈E)(ht:Q t∈E)
    (hCase:ActualInternalContactCase hd c E M W D η (ψ:=ψ) R (Q s) (Q t))
    {J L:Set ℝ}(β:ProperIdealPath h 0 0 J L)
    (hγ:∀v∈Ioo (0:I) 1,P (β.path v)=Q (γ v))
    {a b a' b':ℝ}(hx:(β.path 0).re∈Ioo a b)(hy:(β.path 1).re∈Ioo a' b')
    (hA:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hB:Disjoint (actualRealRayMarks hd c M R) (Ioo a' b'))
    (hHop:(a=a'∧b=b')∨b=a'∨b'=a):
    ∃δ:Path ((B.maps.restrict:S k→Z) s) ((B.maps.restrict:S k→Z) t),
      (∀v,(δ v:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  rcases hCase with hED|⟨K,F,tip,⟨G⟩,hDW,hs',ht'⟩
  · exact actual_isolated_internal_gap_fixed_end hZ hYZ hD hED A B γ hs ht β hγ
  · exact actual_AL_critical_fan_trivial_hop_gap G hD hDW hE hEF hYZ hZ hYE A B E' γ hs' ht' β hγ hx hy hA hB hHop

end GeneralMultibrot.ActualALInternalHopAllCases
