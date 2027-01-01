/- Exact audited physical compact/open class comparison in the
literal Kahn Proper/Hom and RouteOrder PHom definitions. The actual
source open-gap restriction has the same underlying subtype map. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactClassBothWays
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import GeneralMultibrot.RouteArcCountB
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveClosedCompactDeform
open GeneralMultibrot.ActualPrimitiveCompactClassBothWays
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveCompactKahnClass
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)
def actualGap (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a):J→ext E:=
  fun t=>⟨a (clos t),ha.2.2 _ (fun h=>t.property.1.ne' (congrArg Subtype.val h))
    (fun h=>t.property.2.ne (congrArg Subtype.val h))⟩

theorem actual_compact_kahn_open_equivalence (B:ι→ℝ)
    (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
    (a b:C(I₀,ℂ))(i j:ι)
    (h0:‖(E i).symm (a 0)‖=1)(h1:‖(E j).symm (a 1)‖=1)
    (hA:Proper (⋃i,disk E i) a)(hB':Proper (⋃i,disk E i) b):
    Hom (⋃i,disk E i) a b↔PHom (actualGap E a hA) (actualGap E b hB'):=by
  have hE:=actual_compact_open_equivalence E a b B hB hD i j h0 h1 hA.2.2 hB'.2.2
  constructor
  · intro h
    obtain ⟨H,hH,hA',hB'⟩:=hE.1 h
    exact ⟨H,hH,fun t=>Subtype.ext (hA' t),fun t=>Subtype.ext (hB' t)⟩
  · rintro ⟨H,hH,hA',hB'⟩
    exact hE.2 ⟨H,hH,fun t=>congrArg Subtype.val (hA' t),fun t=>congrArg Subtype.val (hB' t)⟩
end GeneralMultibrot.ActualPrimitiveCompactKahnClass
#print axioms GeneralMultibrot.ActualPrimitiveCompactKahnClass.actual_compact_kahn_open_equivalence
