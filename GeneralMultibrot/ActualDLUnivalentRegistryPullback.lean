/-
Physical prior curves in an earlier original sewn chart can be
pulled to a genuinely embedded double-sewn source at NO width
cost. Only the actual earlier registered subcurves of the same
completed source prefix are pulled; arbitrary registry curves
outside the image need not lift. Exact arclength/Subcurve under
the holomorphic inverse is retained. Source recovery, unchecked.
-/
module
public import GeneralMultibrot.ActualDLProjectedRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.CanonicalIdeal (smoothCurve_eqOn)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "Ipar"=>Ioo (0:ℝ) 1

def smoothRestriction (H:Set ℂ)(Γ:Set (Curve Ipar ℂ)):Set (Curve Ipar ℂ):=
  {γ∈Γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),MapsTo g Ipar H∧γ=smoothCurve g gd.continuousOn}

theorem actual_smoothRestriction_smooth (H:Set ℂ)(Γ:Set (Curve Ipar ℂ)):
    SmoothFamilyIn H (smoothRestriction H Γ):=fun _ h=>h.2

theorem actual_smooth_projected_smooth {H U:Set ℂ}{F:ℂ→ℂ}
    (Fd:DifferentiableOn ℂ F H)(Fm:MapsTo F H U)(Γ:Set (Curve Ipar ℂ)):
    SmoothFamilyIn U (smoothProjectedFamily Fd Γ):=by
  rintro γ ⟨g,gd,gm,hg,rfl⟩
  exact ⟨F∘g,(Fd.restrictScalars ℝ).comp gd gm,Fm.comp gm,rfl⟩

/-- A registered true smooth subcurve of a smooth curve whose
whole interior is in H itself has every interior point in H.
No extension of its endpoint or full target ribbon is needed. -/
theorem actual_smooth_subcurve_range {H:Set ℂ}{a b:ℝ→ℂ}
    (ac:ContinuousOn a Ipar)(bc:ContinuousOn b Ipar)(am:MapsTo a Ipar H)
    (h:Subcurve (smoothCurve a ac) (smoothCurve b bc)):MapsTo b Ipar H:=by
  obtain ⟨τ,hτ,_⟩:=h
  intro t ht
  have he:=congrArg (fun f:C(Ipar,ℂ)=>f ⟨t,ht⟩) hτ
  change b t=a (τ ⟨t,ht⟩) at he
  rw [he]
  exact am (τ ⟨t,ht⟩).property

/-- Restrict the original physical registry to the actual
holomorphic image, use the true holomorphic inverse, and keep
the exact selected Subcurve relation on every source prefix. -/
theorem actual_univalent_registry_pullback {D U:Set ℂ}{F:ℂ→ℂ}
    (hD:IsOpen D)(hU:IsOpen U)(Fd:DifferentiableOn ℂ F D)(Fm:MapsTo F D U)
    (Fi:InjOn F D){Γ C:Set (Curve Ipar ℂ)}{N Dmax m:ℕ}
    (A:Fin N→Set (Curve Ipar ℂ))(hΓ:SmoothFamilyIn D Γ)
    (hC:SmoothFamilyIn U C)(hA:∀i,SmoothFamilyIn U (A i))
    {M V:ℝ}(hAw:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hCw:width volume C≤ENNReal.ofReal (V*(M+1)))
    (hPrior:∀γ∈smoothProjectedFamily Fd Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ):
    ∃(A':Fin N→Set (Curve Ipar ℂ))(C':Set (Curve Ipar ℂ)),
      (∀i,SmoothFamilyIn D (A' i))∧SmoothFamilyIn D C'∧
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal (V*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  let H:=F ''D
  have hH:IsOpen H:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hD Fd Fi
  let J:=invFunOn F D
  have Jd:DifferentiableOn ℂ J H:=DifferentiableOn.invFunOn Fd hD Fi
  have Jm:MapsTo J H D:=fun _ hz=>invFunOn_mem hz
  have Ji:InjOn J H:=by
    intro x hx y hy he
    exact (invFunOn_eq hx).symm.trans ((congrArg F he).trans (invFunOn_eq hy))
  have Jn:∀z∈H,deriv J z≠0:=fun z hz=>TauCeti.deriv_ne_zero_of_injOn Jd hH Ji hz
  let A':Fin N→Set (Curve Ipar ℂ):=fun i=>smoothProjectedFamily Jd (smoothRestriction H (A i))
  let C':Set (Curve Ipar ℂ):=smoothProjectedFamily Jd (smoothRestriction H C)
  refine ⟨A',C',fun i=>actual_smooth_projected_smooth Jd Jm _,
    actual_smooth_projected_smooth Jd Jm _,?_,?_,?_⟩
  · intro i
    exact (actual_smooth_projected_family_width hH Jd Jn _).trans
      ((actual_width_mono (show smoothRestriction H (A i)⊆A i from fun _ h=>h.1)).trans (hAw i))
  · exact (actual_smooth_projected_family_width hH Jd Jn _).trans
      ((actual_width_mono (show smoothRestriction H C⊆C from fun _ h=>h.1)).trans hCw)
  intro γ hγ
  obtain ⟨g,gd,gm,rfl⟩:=hΓ γ hγ
  let a:=F∘g
  have ad:DifferentiableOn ℝ a Ipar:=(Fd.restrictScalars ℝ).comp gd gm
  have am:MapsTo a Ipar H:=fun t ht=>mem_image_of_mem F (gm ht)
  have ha:smoothCurve a ad.continuousOn∈smoothProjectedFamily Fd Γ:=⟨g,gd,gm,hγ,rfl⟩
  obtain ⟨δ,hδ,hSub⟩:=hPrior _ ha
  have hSC:SmoothFamilyIn U (C∪⋃i,A i):=by
    intro β hβ
    rcases hβ with h|h
    · exact hC _ h
    · obtain ⟨i,hi⟩:=mem_iUnion.mp h
      exact hA i _ hi
  obtain ⟨b,bd,bm,rfl⟩:=hSC δ hδ
  have bm':MapsTo b Ipar H:=actual_smooth_subcurve_range ad.continuousOn bd.continuousOn am hSub
  have hs:=actual_smooth_holomorphic_project_subcurve hH Jd ad bd am bm' hSub
  have he:EqOn (J∘a) g Ipar:=fun t ht=>Fi.leftInvOn_invFunOn (gm ht)
  rw [smoothCurve_eqOn (hf := gd.continuousOn) he] at hs
  refine ⟨smoothCurve (J∘b) (Jd.continuousOn.comp bd.continuousOn bm'),?_,hs⟩
  rcases hδ with h|h
  · exact Or.inl ⟨b,bd,bm',⟨h,b,bd,bm',rfl⟩,rfl⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i,b,bd,bm',⟨hi,b,bd,bm',rfl⟩,rfl⟩)

end GeneralMultibrot.ActualDLRealAttachment
