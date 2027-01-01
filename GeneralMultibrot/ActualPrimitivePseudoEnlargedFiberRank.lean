/- Exact local degree and group rank on an enlarged physical mark.
The downstairs rank comes from its actual compression into the
fine mark; the upstairs degree comes from the actual same marked
fiber, not an ambient global sheet bound. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoverIslandRank
public import GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
@[expose] public section
noncomputable section
open Set Filter Function Topology
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open GeneralMultibrot.ActualPrimitivePseudoCoverIslandRank
open GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
open GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
namespace GeneralMultibrot.ActualPrimitivePseudoEnlargedFiberRank
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {X S:Type}[TopologicalSpace X][TopologicalSpace S][T2Space X][T2Space S]
  [LocallyPathConnectedSpace X]
variable {G:S→X}(hG:IsCoveringMap G)
variable {small large:Set X}(hsub:small⊆large)(hLarge:IsOpen large)
variable (H:C(unitInterval×large,X))
variable (h0:∀x:large,H (0,x)=x.val)
variable (hInto:∀s x,H (s,x)∈large)
variable (h1:∀x,H (1,x)∈small)
variable (hSmall:∀s (x:large),x.val∈small→H (s,x)∈small)

include hG hsub hLarge h0 hInto h1 hSmall in
theorem actual_enlarged_component_local_rank (hProper:IsProperMap G)
    (hFin:∀y:X,(G⁻¹'{y}).Finite){x:S}(hx:G x∈small)
    {b:X}(hb:b∈small){q D:ℕ}(hRank:Gen q small)
    (hD:(connectedComponentIn (G⁻¹'small) x∩G⁻¹'{b}).encard≤D):
    let J:=connectedComponentIn (G⁻¹'large) x
    (∀y:X,(J∩G⁻¹'{y}).encard≤D)∧Gen (D*q) J:=by
  let J:=connectedComponentIn (G⁻¹'large) x
  have hF:connectedComponentIn (G⁻¹'small) x=J∩G⁻¹'small:=
    actual_fine_open_inter hsub hx (fun a b ha hb hab=>actual_nested_component_reflect hG hsub hLarge H h0 h1 hSmall ha hb hab)
  have hDb:(J∩G⁻¹'{b}).encard≤D:=by
    apply le_trans (encard_le_encard (t:=connectedComponentIn (G⁻¹'small) x∩G⁻¹'{b}) ?_) hD
    rw[hF]
    intro z hz
    refine ⟨⟨hz.1,?_⟩,hz.2⟩
    change G z∈small
    have he:G z=b:=hz.2
    exact he.symm ▸ hb
  have hR:=enlarged_rank hsub H h0 hInto h1 hRank
  letI:PathConnectedSpace large:=hR.1
  have hA:∀y:X,(J∩G⁻¹'{y}).encard≤D:=component_fiber_bound hG (hsub hb) hDb
  exact ⟨hA,actual_component_rank hG hLarge hProper hFin (hsub hx) hR hA⟩
end GeneralMultibrot.ActualPrimitivePseudoEnlargedFiberRank
