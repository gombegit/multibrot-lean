/- Independent restored actual finite covering homotopy proof, narrow prerequisites only. -/
/- Actual factor relative homotopy and entire canonical selected target-class plane metric. -/
module
public import GeneralMultibrot.PrimitiveActualGaloisFactor
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
section
/- Exact source draft ActualPrimitivePseudoFactorBridge.lean SHA archived. -/
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitivePseudoFactorBridge
set_option maxHeartbeats 2000000
local notation "I₀"=>unitInterval
variable {S E X:Type*}[TopologicalSpace S][TopologicalSpace E][TopologicalSpace X]
variable {P:E→X}{G:S→X}{F:S→E}(hp:IsCoveringMap P)(hG:IsCoveringMap G)
variable (hF:Continuous F)(hComp:∀z,P (F z)=G z)

include hp hG hF hComp in
/-- Exact relative-endpoint downstairs path deformation, lifted through
the genuine Galois projection and reflected in its distinguished factor
coordinate by covering-map uniqueness. -/
theorem actual_factor_relative_homotopy (γ:C(I₀,S))(B:C(I₀×I₀,E))
    (hB0:∀u,B (0,u)=F (γ u))
    (hEnds:∀t,B (t,0)=B (0,0)∧B (t,1)=B (0,1)):
    ∃L:C(I₀×I₀,S),(∀q,F (L q)=B q)∧(∀u,L (0,u)=γ u)∧
      ∀t,L (t,0)=γ 0∧L (t,1)=γ 1:=by
  let B':C(I₀×I₀,X):=⟨fun q=>P (B q),hp.continuous.comp B.continuous⟩
  have hInit(u:I₀):B' (0,u)=G (γ u):=by change P (B (0,u))=G (γ u);rw [hB0,hComp]
  let L:=hG.liftHomotopy B' γ hInit
  have hL(q:I₀×I₀):G (L q)=P (B q):=congrFun (hG.liftHomotopy_lifts B' γ hInit) q
  have hL0(u:I₀):L (0,u)=γ u:=hG.liftHomotopy_zero B' γ hInit u
  have hEq:(fun q:I₀×I₀=>F (L q))=(fun q=>B q):=by
    refine hp.eq_of_comp_eq (hF.comp L.continuous) B.continuous ?_ (0,0) ?_
    · funext q
      change P (F (L q))=P (B q)
      rw [hComp,hL]
    · change F (L (0,0))=B (0,0)
      rw [hL0,hB0]
  refine ⟨L,congrFun hEq,hL0,?_⟩
  intro t
  have hFix(u:I₀)(hU:∀t,B (t,u)=B (0,u)):(fun t:I₀=>L (t,u))=fun _=>γ u:=by
    refine hG.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 (hL0 u)
    funext t
    change G (L (t,u))=G (γ u)
    rw [hL,hU,hB0,hComp]
  exact ⟨congrFun (hFix 0 (fun t=>(hEnds t).1)) t,congrFun (hFix 1 (fun t=>(hEnds t).2)) t⟩

include hp hG hF hComp in
/-- A genuine retained-gap bridge homotopy into one physical larger
island region gives one upstairs connected component, not just an
identity of downstairs labels. -/
theorem actual_factor_bridge_same_component (γ:C(I₀,S))(B:C(I₀×I₀,E))
    (hB0:∀u,B (0,u)=F (γ u))
    (hEnds:∀t,B (t,0)=B (0,0)∧B (t,1)=B (0,1))
    {U:Set E}(hInto:∀t,B (1,t)∈U):γ 1∈connectedComponentIn (F ⁻¹' U) (γ 0):=by
  obtain ⟨L,hL,_,hFix⟩:=actual_factor_relative_homotopy hp hG hF hComp γ B hB0 hEnds
  let α:I₀→S:=fun t=>L (1,t)
  have hC:Continuous α:=L.continuous.comp (continuous_const.prodMk continuous_id)
  have hSub:range α⊆F ⁻¹' U:=by
    rintro _ ⟨t,rfl⟩
    change F (L (1,t))∈U
    rw [hL];exact hInto t
  have h0:γ 0∈range α:=⟨0,(hFix 1).1⟩
  have h1:γ 1∈range α:=⟨1,(hFix 1).2⟩
  exact (isPreconnected_range hC).subset_connectedComponentIn h0 hSub h1
end GeneralMultibrot.ActualPrimitivePseudoFactorBridge
end
