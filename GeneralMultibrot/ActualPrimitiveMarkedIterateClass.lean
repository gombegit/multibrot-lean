/- Actual all-iterate projection on the exact inverse complement
levels of the same marked pair. No replacement of the measured raw
source class is made; the actual chosen proper class projects by a
proper physical map and the marked square commutes pointwise. -/
module
public import GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
public import Mathlib.Topology.LocalAtTarget
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveMarkedIterateClass
set_option maxHeartbeats 3000000
local notation "J"=>Set.Ioo (0:ℝ) 1
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}

theorem iterate_level_preimage (F:ℂ→ℂ)(K:Set ℂ)(t j:ℕ):
    (F^[j])⁻¹'(lev F K t)=lev F K (t+j):=by
  ext z
  change ¬(F^[t]) ((F^[j]) z)∈K↔¬(F^[t+j]) z∈K
  rw [Function.iterate_add_apply]

def levelProj (F:ℂ→ℂ)(K:Set ℂ)(t j:ℕ):↥(lev F K (t+j))→↥(lev F K t):=
  fun z=>⟨(F^[j]) z,by
    have hz:(z:ℂ)∈(F^[j])⁻¹'(lev F K t):=by rw [iterate_level_preimage];exact z.property
    exact hz⟩

theorem levelProj_proper(F:ℂ→ℂ)(K:Set ℂ)(hF:IsProperMap F)(t j:ℕ):IsProperMap (levelProj F K t j):=by
  have hj:IsProperMap (F^[j]):=by
    induction j with
    | zero=>exact isProperMap_id
    | succ j ih=>rw [Function.iterate_succ];exact ih.comp hF
  let e:=Homeomorph.setCongr (iterate_level_preimage F K t j).symm
  have he:levelProj F K t j=(lev F K t).restrictPreimage (F^[j])∘e:=rfl
  rw [he]
  exact (hj.restrictPreimage _).comp e.isProperMap

variable (M:MarkedParts F G K L P Q)
theorem actual_inverse_step (t:ℕ){z:ℂ}(hz:z∈lev G L (t+1)):
    F (M.k (t+1) z)=M.k t (G z):=by
  have hw:M.k (t+1) z∈lev F K (t+1):=totalHomeo_maps (M.H (t+1)).symm hz
  have hFw:F (M.k (t+1) z)∈lev F K t:=by
    have hh:=hw;rw [←iterate_level_preimage F K t 1] at hh;exact hh
  have h:=M.stepF t _ hw
  change M.h t (F (M.k (t+1) z))=G (M.h (t+1) (M.k (t+1) z)) at h
  have hZ:M.h (t+1) (M.k (t+1) z)=z:=by
    simpa only [MarkedParts.k,MarkedParts.h,Homeomorph.symm_symm] using totalHomeo_left (M.H (t+1)).symm hz
  rw [hZ] at h
  have he:M.k t (M.h t (F (M.k (t+1) z)))=F (M.k (t+1) z):=totalHomeo_left (M.H t) hFw
  rw [h] at he
  exact he.symm

theorem actual_inverse_iterate_projection(t j:ℕ){z:ℂ}(hz:z∈lev G L (t+j)):
    (F^[j]) (M.k (t+j) z)=M.k t ((G^[j]) z):=by
  induction j generalizing z with
  | zero=>simp
  | succ j ih=>
    have hz':z∈lev G L ((t+j)+1):=hz
    have hGz:G z∈lev G L (t+j):=by
      rw [←iterate_level_preimage G L (t+j) 1] at hz';exact hz'
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    change (F^[j]) (F (M.k ((t+j)+1) z))=M.k t ((G^[j]) (G z))
    rw [actual_inverse_step M (t+j) hz',ih hGz]

theorem actual_inverse_level_square (t j:ℕ)(z:↥(lev G L (t+j))):
    levelProj F K t j ((M.H (t+j)).symm z)=(M.H t).symm (levelProj G L t j z):=by
  apply Subtype.ext
  have h1:(M.k (t+j) z:ℂ)=((M.H (t+j)).symm z:ℂ):=totalHomeo_apply _ z.property
  have h2:M.k t ((G^[j]) z)=((M.H t).symm (levelProj G L t j z):ℂ):=totalHomeo_apply _ (levelProj G L t j z).property
  change (F^[j]) ((M.H (t+j)).symm z:ℂ)=((M.H t).symm (levelProj G L t j z):ℂ)
  rw [←h1,actual_inverse_iterate_projection M t j z.property,h2]

theorem actual_project_same_proper_class (hF:IsProperMap F)(t j:ℕ)
    {α:J→lev G L (t+j)}{β:J→lev F K (t+j)}(h:PHom ((M.H (t+j)).symm∘α) β):
    PHom ((M.H t).symm∘levelProj G L t j∘α) (levelProj F K t j∘β):=by
  obtain ⟨H,hH,h0,h1⟩:=h
  refine ⟨levelProj F K t j∘H,(levelProj_proper F K hF t j).comp hH,?_,?_⟩
  · intro u
    change levelProj F K t j (H (0,u))=(M.H t).symm (levelProj G L t j (α u))
    rw [h0];exact actual_inverse_level_square M t j (α u)
  · intro u;exact congrArg (levelProj F K t j) (h1 u)
end GeneralMultibrot.ActualPrimitiveMarkedIterateClass
#print axioms GeneralMultibrot.ActualPrimitiveMarkedIterateClass.actual_inverse_iterate_projection
#print axioms GeneralMultibrot.ActualPrimitiveMarkedIterateClass.actual_project_same_proper_class
