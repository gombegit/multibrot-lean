/- The same canonical orientation is used for the literal tested
gap AND its true H1 reference. Reverse both physical paths, if
necessary, along exactly 1-t. The unit metric gain on this
oriented literal subpath is a gain on the unchanged original
measured leaf. Source-only recovery pending check. -/
module
public import GeneralMultibrot.ActualALCanonicalProperOrientation
public import GeneralMultibrot.ActualDLSubcurveChain

@[expose] public section
open Set Filter Topology Complex Function unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1300000

def actualALOrientPath (rev:Bool)(γ:C(I,ℂ)):C(I,ℂ):=
  ⟨γ∘actualALOrientTime rev,γ.continuous.comp (by
    cases rev
    · exact continuous_id
    · exact unitInterval.continuous_symm)⟩

theorem actual_AL_canonical_pair_orientation
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){a b:Arc P h}(hRel:a.Rel H.pos b)
    (α ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)(γ ξ:C(I,ℂ))
    (hγ:∀t∈Ioo (0:I) 1,P a.e (α.path t)=γ t)
    (hξ:∀t∈Ioo (0:I) 1,P a.e (ζ.path t)=ξ t):
    ∃rev:Bool,∃α' ζ':ProperIdealPath (h b.e) 0 (h b.e) univ b.J,
      (∀t∈Ioo (0:I) 1,P b.e (α'.path t)=actualALOrientPath rev γ t)∧
      ∀t∈Ioo (0:I) 1,P b.e (ζ'.path t)=actualALOrientPath rev ξ t:=by
  obtain ⟨rev,hA⟩:=actual_AL_reference_to_canonical_orientation H hRel
  obtain ⟨α',hα'⟩:=hA α
  obtain ⟨ζ',hζ'⟩:=hA ζ
  exact ⟨rev,α',ζ',fun t ht=>(hα' t ht).trans (hγ _ (actual_AL_orient_time_interior rev ht)),
    fun t ht=>(hζ' t ht).trans (hξ _ (actual_AL_orient_time_interior rev ht))⟩

def actualALOrientReal (rev:Bool)(t:ℝ):ℝ:=if rev then 1-t else t

theorem actual_AL_oriented_smooth_length_le (rev:Bool){g:ℝ→ℂ}
    (gd:DifferentiableOn ℝ g (Ioo 0 1)) (ρ:ℂ→ℝ≥0∞)(hρ:Measurable ρ):
    ∃rd:DifferentiableOn ℝ (g∘actualALOrientReal rev) (Ioo 0 1),
      length (smoothCurve (g∘actualALOrientReal rev) rd.continuousOn) ρ≤
        length (smoothCurve g gd.continuousOn) ρ:=by
  cases rev
  · exact ⟨gd,le_rfl⟩
  · have hMap:MapsTo (fun t:ℝ=>1-t) (Ioo 0 1) (Ioo 0 1):=fun t ht=>
      ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    have rd:DifferentiableOn ℝ (fun t:ℝ=>g (1-t)) (Ioo 0 1):=gd.comp (by fun_prop) hMap
    exact ⟨rd,subcurve_length_le (actual_reverse_smooth_subcurve gd rd) hρ⟩


/-- Same orientation is chosen once, and the endpoint labels are
literally swapped iff the orientation is reversed. -/
theorem actual_AL_canonical_pair_orientation_ends
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){a b:Arc P h}(hRel:a.Rel H.pos b)
    (α ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)(γ ξ:C(I,ℂ))
    (hγ:∀t∈Ioo (0:I) 1,P a.e (α.path t)=γ t)
    (hξ:∀t∈Ioo (0:I) 1,P a.e (ζ.path t)=ξ t):
    ∃rev:Bool,∃α' ζ':ProperIdealPath (h b.e) 0 (h b.e) univ b.J,
      b.e=(if rev then a.f else a.e)∧b.f=(if rev then a.e else a.f)∧
      (∀t∈Ioo (0:I) 1,P b.e (α'.path t)=actualALOrientPath rev γ t)∧
      ∀t∈Ioo (0:I) 1,P b.e (ζ'.path t)=actualALOrientPath rev ξ t:=by
  rcases hRel with hRel|hRel
  · obtain ⟨he,hf,n,m,hArc⟩:=hRel
    obtain ⟨α',_,hα⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc α
    obtain ⟨ζ',_,hζ⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc ζ
    exact ⟨false,α',ζ',he.symm,hf.symm,fun t ht=>(hα t ht).trans (hγ t ht),
      fun t ht=>(hζ t ht).trans (hξ t ht)⟩
  · obtain ⟨α₁,hα₁⟩:=actual_AL_reverse_proper_reference_exact H a α
    obtain ⟨ζ₁,hζ₁⟩:=actual_AL_reverse_proper_reference_exact H a ζ
    have hE:(a.rev H.pos).Eqv b:=by simpa using hRel.rev H.pos
    obtain ⟨he,hf,n,m,hArc⟩:=hE
    obtain ⟨α',_,hα⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc α₁
    obtain ⟨ζ',_,hζ⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc ζ₁
    exact ⟨true,α',ζ',he.symm,hf.symm,
      fun t ht=>(hα t ht).trans ((hα₁ t ht).trans (hγ _ (actual_AL_orient_time_interior true ht))),
      fun t ht=>(hζ t ht).trans ((hζ₁ t ht).trans (hξ _ (actual_AL_orient_time_interior true ht)))⟩

end GeneralMultibrot.ActualALMeasuredSelection
