/- Actual affine original first-contact prefix in the same
universal strip, with literal projected physical path,
preserving the original chosen real lower coordinate. -/
module
public import GeneralMultibrot.CanonicalActualContactSpliceEndpoints
public import GeneralMultibrot.ActualALContactGapTiming
public import GeneralMultibrot.ActualALReverseGapChoice

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALReverseSelectedGap
noncomputable section
namespace GeneralMultibrot.ActualALOriginalPrefix
set_option maxHeartbeats 1900000

theorem actual_original_affine_prefix {P:ℂ→ℂ}{h e:ℝ}{J K:Set ℝ}
    (α:ProperIdealPath h 0 e J K){p q:ℂ}(γ:Path p q)
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=γ t)
    {s:I}(hs:s∈Ioo (0:I) 1)(hsPhys:P (α.path s)=γ s):
    let b:S h:=⟨α.path s,α.interior s hs⟩
    ∃(old:Path p (P b))(coarse:Path ((α.path 0).re:ℂ) (b:ℂ)),
      old.toContinuousMap=literalGap γ.toContinuousMap (0,s)∧
      (∀t:I,0<t→coarse t∈S h)∧
      ∀t∈Ioo (0:I) 1,P (coarse t)=old t:=by
  intro b
  have h0:((α.path 0).re:ℂ)=α.path 0:=by apply Complex.ext <;> simp[α.start.2]
  let old:Path p (P b):=(actualContactSubpath γ.toContinuousMap (0,s)).cast γ.source.symm hsPhys
  let coarse:Path ((α.path 0).re:ℂ) (b:ℂ):=(actualContactSubpath α.path (0,s)).cast h0 rfl
  have hAff(t:I)(ht:0<t):Icc.convexComb (0:I) s t∈Ioo (0:I) 1:=by
    have hs0:(0:ℝ)<(s:ℝ):=hs.1
    have ht0:(0:ℝ)<(t:ℝ):=ht
    have hLt:(0:I)<Icc.convexComb (0:I) s t:=by
      change (0:ℝ)<(Icc.convexComb (0:I) s t:I)
      rw[Icc.coe_convexComb]
      change 0<(1-(t:ℝ))*0+(t:ℝ)*(s:ℝ)
      simpa using mul_pos ht0 hs0
    exact ⟨hLt,(Icc.convexComb_le hs.1.le t).trans_lt hs.2⟩
  exact ⟨old,coarse,rfl,fun t ht=>α.interior _ (hAff t ht),fun t ht=>hPhys _ (hAff t ht.1)⟩

theorem actual_reverse_suffix_affine_map (γ:C(I,ℂ))(t:I):
    reversePhysical (literalGap γ (t,1))=literalGap (reversePhysical γ) (0,unitInterval.symm t):=by
  ext v
  change γ (Icc.convexComb t (1:I) (unitInterval.symm v))=
    γ (unitInterval.symm (Icc.convexComb (0:I) (unitInterval.symm t) v))
  congr 1
  apply Subtype.ext
  change (Icc.convexComb t (1:I) (unitInterval.symm v):I).val=
    1-(Icc.convexComb (0:I) (unitInterval.symm t) v:I).val
  rw[Icc.coe_convexComb,Icc.coe_convexComb]
  change (1-(1-(v:ℝ)))*(t:ℝ)+(1-(v:ℝ))*1=1-((1-(v:ℝ))*0+(v:ℝ)*(1-(t:ℝ)))
  ring

end GeneralMultibrot.ActualALOriginalPrefix
