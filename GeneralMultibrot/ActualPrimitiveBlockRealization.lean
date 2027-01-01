/- Exact bridge witness compatibility with the actual pinned route Hom.
Core independently verified from literal ordered raw intervals and
real continuous fixed-endpoint bridge homotopy data. -/
module
public import GeneralMultibrot.ActualPrimitiveBlockRealizationCore
public import GeneralMultibrot.RouteOrderC
@[expose] public section
noncomputable section
open Set Topology Function
namespace GeneralMultibrot.ActualPrimitiveBlockRealization
local notation "I₀"=>unitInterval
variable {X:Type}[TopologicalSpace X][T2Space X]
theorem route_joinHom {F:Set X}{a b:C(I₀,X)}
    (h:GeneralMultibrot.RouteOrder.Hom (X:=X) Fᶜ ({a 0}:Set X) ({a 1}:Set X) (⇑a) (⇑b)):JoinHom F a b:=h.exists_map

theorem joinHom_route {F:Set X}{a b:C(I₀,X)}(h:JoinHom F a b):
    GeneralMultibrot.RouteOrder.Hom (X:=X) Fᶜ ({a 0}:Set X) ({a 1}:Set X) (⇑a) (⇑b):=by
  obtain ⟨H,hC,hGood,h0,h1,hStart,hEnd⟩:=h
  have hh:=GeneralMultibrot.RouteOrder.Hom.of_map hC hGood h0 h1
  have ha:(fun y=>H (0,y))=a:=funext hStart
  have hb:(fun y=>H (1,y))=b:=funext hEnd
  simpa only [ha,hb] using hh

theorem route_joinHom_iff {F:Set X}{a b:C(I₀,X)}:
    GeneralMultibrot.RouteOrder.Hom (X:=X) Fᶜ ({a 0}:Set X) ({a 1}:Set X) (⇑a) (⇑b)↔JoinHom F a b:=
  ⟨route_joinHom,joinHom_route⟩
end GeneralMultibrot.ActualPrimitiveBlockRealization

#print axioms GeneralMultibrot.ActualPrimitiveBlockRealization.route_joinHom_iff
