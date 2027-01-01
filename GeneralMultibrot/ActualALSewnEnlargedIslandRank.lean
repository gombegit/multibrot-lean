/- Recovery reconstruction: actual punctured local rank with literal
finite puncture count from the chosen sewn physical Jordan mark. -/
module
public import GeneralMultibrot.ActualALSewnDiscreteBase
public import GeneralMultibrot.PrimitivePhysicalPunctureRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitivePhysicalPunctureRank GeneralMultibrot.RouteOrder
open GeneralMultibrot.RoutePunct
namespace GeneralMultibrot.ActualALSewnEnlargedIslandRank
set_option maxHeartbeats 1600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

def small(i:ZMod p):Set (target R):=localRegion R (M.V i)

theorem actual_sewn_local_rank (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    {V:Set ℂ}{q:ℕ}(hJ:TauCeti.IsJordanDomain V)(hVD:V⊆B.D)
    (hP:(punctures R∩V).encard≤q):Gen q (localRegion R V):=by
  let E:↥(V\punctures R)≃ₜ ↥(localRegion R V):=
    {toFun:=fun x=>⟨⟨x.val,hVD x.property.1,x.property.2⟩,x.property.1⟩
     invFun:=fun x=>⟨x.val.val,x.property,x.val.property.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     continuous_toFun:=by fun_prop
     continuous_invFun:=by fun_prop}
  exact gen_homeo E (actual_full_punctured_rank hJ.isOpen hJ.isConnected hJ.isBounded
    (TauCeti.isPreconnected_compl_of_isPreconnected_frontier hJ.isOpen hJ.isJordanCurve_frontier.isConnected.isPreconnected) hP)
end GeneralMultibrot.ActualALSewnEnlargedIslandRank
