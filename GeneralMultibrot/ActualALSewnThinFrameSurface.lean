/- Recovery reconstruction: exact physical restriction of the actual
regular frame and zeroth factor over the *same* chosen thin target.
No new sheet enumeration or frame. -/
module
public import GeneralMultibrot.ActualALSewnFrameMeasure
public import GeneralMultibrot.ActualALUpperClassLiftCount
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnFrameMeasure GeneralMultibrot.ActualPrimitivePhysicalFactorCover
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnThinFrameSurface
set_option maxHeartbeats 2400000
variable {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R){w:target R}
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u

def upper (Ythin:Set ℂ):Set (Regular u):=π⁻¹'(Subtype.val ⁻¹'Ythin)
def projectionThin (Ythin:Set ℂ)(hY:Ythin⊆target R):upper u Ythin→Ythin:=
  fun z=>⟨(π z.val).val,z.property⟩
def targetCongr (Ythin:Set ℂ)(hY:Ythin⊆target R):↥(Subtype.val ⁻¹'Ythin:Set (target R))≃ₜYthin where
  toFun z:=⟨z.val.val,z.property⟩
  invFun z:=⟨⟨z.val,hY z.property⟩,z.property⟩
  left_inv z:=Subtype.ext (Subtype.ext rfl)
  right_inv z:=Subtype.ext rfl
  continuous_toFun:=(continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun:=((continuous_subtypeVal.subtype_mk _)).subtype_mk _

include D in
theorem actual_projectionThin_cover (Ythin:Set ℂ)(hY:Ythin⊆target R):
    IsCoveringMap (projectionThin u Ythin hY)∧IsProperMap (projectionThin u Ythin hY):=by
  let W:Set (target R):=Subtype.val⁻¹'Ythin
  have hEq:projectionThin u Ythin hY=targetCongr Ythin hY∘W.restrictPreimage π:=rfl
  rw[hEq]
  exact ⟨(((isCoveringMap_iff_isCoveringMapOn_univ.1 (projection_cover D.cover u)).mono
      (subset_univ W)).isCoveringMap_restrictPreimage).homeomorph_comp (targetCongr Ythin hY),
    (targetCongr Ythin hY).isProperMap.comp ((actual_frame_projection_proper D w u).restrictPreimage W)⟩

variable (Ythin Xthin:Set ℂ)(hY:Ythin⊆target R)(hX:Xthin⊆source R)
variable (hEq:∀x:source R,x.val∈Xthin↔R.G x.val∈Ythin)
def upperFactorHomeo:upper u Ythin≃ₜ(factor u⁻¹'(Subtype.val⁻¹'Xthin:Set (source R))):=
  Homeomorph.setCongr (by
    ext z
    change (π z).val∈Ythin↔(factor u z).val∈Xthin
    rw[hEq,←show R.G (factor u z).val=(π z).val from congrArg Subtype.val (projection_factor u z)])
def sourceCongr:↥(Subtype.val⁻¹'Xthin:Set (source R))≃ₜXthin where
  toFun z:=⟨z.val.val,z.property⟩
  invFun z:=⟨⟨z.val,hX z.property⟩,z.property⟩
  left_inv z:=Subtype.ext (Subtype.ext rfl)
  right_inv z:=Subtype.ext rfl
  continuous_toFun:=(continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun:=((continuous_subtypeVal.subtype_mk _)).subtype_mk _
def factorThin:upper u Ythin→Xthin:=
  sourceCongr Xthin hX∘(Subtype.val⁻¹'Xthin:Set (source R)).restrictPreimage (factor u)∘
    upperFactorHomeo u Ythin Xthin hEq

include D in
theorem actual_factorThin_cover:IsCoveringMap (factorThin u Ythin Xthin hX hEq)∧
    IsProperMap (factorThin u Ythin Xthin hX hEq):=by
  let C:=actual_frame_factor_cover D w u
  exact ⟨((((isCoveringMap_iff_isCoveringMapOn_univ.1 C.2).mono
      (subset_univ (Subtype.val⁻¹'Xthin:Set (source R)))).isCoveringMap_restrictPreimage).comp_homeomorph
      (upperFactorHomeo u Ythin Xthin hEq)).homeomorph_comp (sourceCongr Xthin hX),
    (sourceCongr Xthin hX).isProperMap.comp ((C.1.restrictPreimage _).comp
      (upperFactorHomeo u Ythin Xthin hEq).isProperMap)⟩

@[simp] theorem actual_factorThin_coordinate(z:upper u Ythin):
    (factorThin u Ythin Xthin hX hEq z:ℂ)=(factor u z.val).val:=rfl
@[simp] theorem actual_projectionThin_coordinate(z:upper u Ythin):
    (projectionThin u Ythin hY z:ℂ)=(π z.val).val:=rfl

theorem actual_thin_physical_commute(z:upper u Ythin):
    R.G (factorThin u Ythin Xthin hX hEq z:ℂ)=(projectionThin u Ythin hY z:ℂ):=
  congrArg Subtype.val (projection_factor u z.val)

def restrictDeck (T:Regular u≃ₜRegular u)(hT:∀z,π (T z)=π z):
    upper u Ythin≃ₜupper u Ythin:=by
  have hF:MapsTo T (upper u Ythin) (upper u Ythin):=by
    intro z hz;change (π (T z)).val∈Ythin;rw[hT];exact hz
  have hI:MapsTo T.symm (upper u Ythin) (upper u Ythin):=by
    intro z hz;change (π (T.symm z)).val∈Ythin
    rw[←hT (T.symm z),T.apply_symm_apply];exact hz
  exact {
    toFun:=hF.restrict
    invFun:=hI.restrict
    left_inv:=fun z=>Subtype.ext (T.symm_apply_apply z.val),
    right_inv:=fun z=>Subtype.ext (T.apply_symm_apply z.val),
    continuous_toFun:=(T.continuous.comp continuous_subtypeVal).subtype_mk _,
    continuous_invFun:=(T.symm.continuous.comp continuous_subtypeVal).subtype_mk _}

theorem actual_restricted_deck_projection (T:Regular u≃ₜRegular u)(hT:∀z,π (T z)=π z)
    (z:upper u Ythin):projectionThin u Ythin hY (restrictDeck u Ythin T hT z)=projectionThin u Ythin hY z:=
  Subtype.ext (congrArg (fun v : ↥(target R) => v.val) (hT z.val))

end GeneralMultibrot.ActualALSewnThinFrameSurface
