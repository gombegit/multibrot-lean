/- Both chosen source physical beta halves are exactly the positive
return lift of the selected old canonical target reference, not
an arbitrary matching of their landing labels. On each entire
positive half parameter interval, actual covering uniqueness at
the fixed beta center proves literal physical equality. -/
module
public import GeneralMultibrot.ActualDLH4PinnedReturnProperArc
public import GeneralMultibrot.ActualDLH4ProjectedWholeHalfOldLine
public import GeneralMultibrot.ActualDLH4NativeMeasuredCenter
@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualUntrimmedRectangleLift
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

def H4farHalf(t:I):I:=⟨1-(t:ℝ)/2,by linarith [t.2.2],by linarith [t.2.1]⟩
theorem H4farHalf_cont:Continuous H4farHalf:=
  (continuous_const.sub (continuous_subtype_val.div_const _)).subtype_mk _
theorem H4farHalf_inner(t:I)(ht:0<t):H4farHalf t∈Ioo (0:I) 1:=by
  change 0<1-(t:ℝ)/2∧1-(t:ℝ)/2<1
  constructor <;> linarith [show 0<(t:ℝ) from ht,t.2.2]
theorem H4farHalf_one:H4farHalf 1=H4half 1:=Subtype.ext (by norm_num [H4farHalf,H4half])

theorem actual_H4_lift_selected_beta_reference {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}(Fm:MapsTo F X Y)(FC:IsCoveringMap Fm.restrict)
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    {p₀ p₁ β:ℂ}(Γ₀:Path p₀ β)(Γ₁:Path p₁ β)
    (hΓ₀:∀t:I,0<t→Γ₀ t∈X)(hΓ₁:∀t:I,0<t→Γ₁ t∈X)
    (hRel₀:∀t:I,0<t→F (Γ₀ t)=Q b.e (ζ.path (H4half t)))
    (hRel₁:∀t:I,0<t→F (Γ₁ t)=Q b.e (ζ.path (H4farHalf t)))
    (hPin:P a.e (C₁.R (ζ.path (H4half 1)))=β):
    ∃π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      C₁.T (π.path (H4half 1))=ζ.path (H4half 1)∧
      (∀t:I,0<t→P a.e (π.path (H4half t))=Γ₀ t)∧
      (∀t:I,0<t→P a.e (π.path (H4farHalf t))=Γ₁ t)∧
      (∀t∈Ioo (0:I) 1,C₁.T (π.path t)=ζ.path t):=by
  obtain ⟨π,hπ,hC⟩:=actual_H4_return_pullback_same_arc HS HT a b C₁ C₂ hSq ζ
  have hMid:=H4half_inner (1:I) (by norm_num)
  have hMiddle:P a.e (π.path (H4half 1))=β:=by rw [hπ _ hMid,hPin]
  have hOne (u:I→I)(uc:Continuous u)(um:∀t:I,0<t→u t∈Ioo (0:I) 1)(hu:u 1=H4half 1)
      {p:ℂ}(Γ:Path p β)(hΓ:∀t:I,0<t→Γ t∈X)
      (hRel:∀t:I,0<t→F (Γ t)=Q b.e (ζ.path (u t))):
      ∀t:I,0<t→P a.e (π.path (u t))=Γ t:=by
    let pathLift:I→ℂ:=fun t=>P a.e (π.path (u t))
    have hm:MapsTo (fun t:I=>π.path (u t)) (Ioc (0:I) 1) (S (h a.e)):=
      fun t ht=>π.interior _ (um t ht.1)
    have hc:ContinuousOn pathLift (Ioc (0:I) 1):=
      (HS.af a.e).diff.continuousOn.comp (π.path.continuous.comp uc).continuousOn hm
    have hMaps:MapsTo pathLift (Ioc (0:I) 1) X:=(HS.af a.e).maps.comp hm
    have hPhys:∀t∈Ioc (0:I) 1,F (pathLift t)=Q b.e (ζ.path (u t)):=by
      intro t ht
      change F (P a.e (π.path (u t)))=_
      rw [←C₁.phys _ (hm ht),hC _ (um t ht.1)]
    have hBase:pathLift 1=Γ 1:=by dsimp [pathLift];rw [hu,hMiddle,Γ.target]
    let Dom:Set I:=Ioc (0:I) 1
    letI:PreconnectedSpace Dom:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
    have hΓMaps:MapsTo Γ Dom X:=fun t ht=>hΓ t ht.1
    let L:Dom→X:=hMaps.restrict
    let M:Dom→X:=hΓMaps.restrict
    have hLc:Continuous L:=(continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
    have hMc:Continuous M:=(continuousOn_iff_continuous_domRestrict.mp Γ.continuous.continuousOn).subtype_mk _
    have hComp:Fm.restrict ∘ L = Fm.restrict ∘ M:=funext fun t=>
      Subtype.ext ((hPhys t t.2).trans (hRel t t.2.1).symm)
    let t₀:Dom:=⟨1,show (1:I)∈Ioc (0:I) 1 from ⟨by norm_num,le_rfl⟩⟩
    have he:=FC.eq_of_comp_eq hLc hMc hComp t₀ (Subtype.ext hBase)
    have hEq:∀t∈Ioc (0:I) 1,pathLift t=Γ t:=by
      intro t ht
      exact congrArg (fun z:X=>z.1) (congrFun he ⟨t,ht⟩)
    exact fun t ht=>hEq _ ⟨ht,t.2.2⟩
  exact ⟨π,hC _ hMid,hOne H4half H4half_cont H4half_inner rfl Γ₀ hΓ₀ hRel₀,
    hOne H4farHalf H4farHalf_cont H4farHalf_inner H4farHalf_one Γ₁ hΓ₁ hRel₁,hC⟩

end GeneralMultibrot.ActualDLRealAttachment
