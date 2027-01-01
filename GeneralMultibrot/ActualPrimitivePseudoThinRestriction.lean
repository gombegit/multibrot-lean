/- Literal proper thin restriction for an arbitrary actual physical
map, and the same two maps of its finite regular cover. This theorem
applies to F^[τ*p] of the corrected polynomial without analyticity. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitivePseudoThinRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {X:Set ℂ}(J:ℂ→ℂ)(V:Set ℂ)(hV:V⊆X)
abbrev E:=J⁻¹'X
def physicalPi : E (X:=X) J→X:=fun z=>⟨J z.val,z.property⟩
def Vreg:Set X:=Subtype.val⁻¹' V
def Ereg:Set (E (X:=X) J):=physicalPi J⁻¹' Vreg (X:=X) V

def targetHomeo:Vreg (X:=X) V≃ₜV where
  toFun x:=⟨x.val.val,x.property⟩
  invFun x:=⟨⟨x.val,hV x.property⟩,x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

def sourceHomeo:Ereg (X:=X) J V≃ₜ(J⁻¹'V) where
  toFun x:=⟨x.val.val,x.property⟩
  invFun x:=⟨⟨x.val,hV x.property⟩,x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

variable {S:Type*}[TopologicalSpace S]
variable (G:S→X)
def upperThin:Set S:=G⁻¹' Vreg (X:=X) V

def projectionThin:upperThin V G→V:=
  targetHomeo V hV ∘ (Vreg (X:=X) V).restrictPreimage G

theorem actual_thin_projection_cover (hG:IsCoveringMap G)(hGp:IsProperMap G):
    IsCoveringMap (projectionThin V hV G)∧IsProperMap (projectionThin V hV G):=
  ⟨(((isCoveringMap_iff_isCoveringMapOn_univ.1 hG).mono (subset_univ (Vreg (X:=X) V))).isCoveringMap_restrictPreimage).homeomorph_comp (targetHomeo V hV),
    (targetHomeo V hV).isProperMap.comp (hGp.restrictPreimage (Vreg (X:=X) V))⟩

variable (F:S→E (X:=X) J)(hComp:∀z,physicalPi (X:=X) J (F z)=G z)
include hComp in
theorem actual_upper_factor_domain:upperThin V G=F⁻¹' Ereg (X:=X) J V:=by
  ext z
  change G z∈Vreg (X:=X) V↔physicalPi (X:=X) J (F z)∈Vreg (X:=X) V
  rw[hComp]

def upperFactorHomeo:upperThin V G≃ₜ(F⁻¹' Ereg (X:=X) J V):=
  Homeomorph.setCongr (actual_upper_factor_domain J V G F hComp)

def factorThin:upperThin V G→(J⁻¹'V):=
  sourceHomeo J V hV ∘ (Ereg (X:=X) J V).restrictPreimage F ∘ upperFactorHomeo J V G F hComp

theorem actual_thin_factor_cover (hF:IsCoveringMap F)(hFp:IsProperMap F):
    IsCoveringMap (factorThin J V hV G F hComp)∧IsProperMap (factorThin J V hV G F hComp):=
  ⟨((((isCoveringMap_iff_isCoveringMapOn_univ.1 hF).mono (subset_univ (Ereg (X:=X) J V))).isCoveringMap_restrictPreimage).comp_homeomorph (upperFactorHomeo J V G F hComp)).homeomorph_comp (sourceHomeo J V hV),
    (sourceHomeo J V hV).isProperMap.comp ((hFp.restrictPreimage (Ereg (X:=X) J V)).comp (upperFactorHomeo J V G F hComp).isProperMap)⟩

theorem actual_thin_projection_coordinate (z:upperThin V G):(projectionThin V hV G z).val=(G z.val).val:=rfl

theorem actual_thin_factor_coordinate (z:upperThin V G):(factorThin J V hV G F hComp z).val=(F z.val).val:=rfl

end GeneralMultibrot.ActualPrimitivePseudoThinRestriction
