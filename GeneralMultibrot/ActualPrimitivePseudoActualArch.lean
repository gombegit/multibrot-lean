/- True finite physical archipelago of the actual marked covering.
Islands are indexed by the very fine punctured components, not by
a new synthetic set. Enlarged components allow genuine closed fine
islands to be disjoint, even over a wild marked core. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
public import GeneralMultibrot.RouteOrderA
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.ActualPrimitivePseudoEnlargedComponentFineClosure
namespace GeneralMultibrot.ActualPrimitivePseudoActualArch
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {ι X S:Type}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(hG:IsCoveringMap G)
variable (D B:ι→Set X)

abbrev Island:=Σ i:ι,{V:Set S|∃z∈G⁻¹'D i,V=connectedComponentIn (G⁻¹'D i) z}
variable (J:Island (G:=G) D)

def point:S:=J.2.property.choose
theorem point_mem:G (point D J)∈D J.1:=J.2.property.choose_spec.1
theorem point_component:J.2.val=connectedComponentIn (G⁻¹'D J.1) (point D J):=
  J.2.property.choose_spec.2

def bigIsland:Set S:=connectedComponentIn (G⁻¹' B J.1) (point D J)
variable (hSmall:∀i,IsOpen (D i))(hLarge:∀i,IsOpen (B i))
variable (hCl:∀i,closure (D i)⊆B i)
variable (hReflect:∀i u v,G u∈D i→G v∈D i→v∈connectedComponentIn (G⁻¹'B i) u→
  v∈connectedComponentIn (G⁻¹'D i) u)
variable (hDisj:Pairwise (Disjoint on B))
local notation "bigI"=>bigIsland D B J

include hCl hReflect in
theorem actual_isle_open_relation:
    J.2.val=bigI∩G⁻¹'D J.1:=by
  rw[point_component]
  exact actual_fine_open_inter (subset_closure.trans (hCl J.1)) (point_mem D J)
    (hReflect J.1)
include hG hLarge hCl hReflect in
theorem actual_isle_closed_relation:
    closure J.2.val=bigI∩G⁻¹'closure (D J.1):=by
  rw[point_component]
  exact actual_fine_closed_inter hG (subset_closure.trans (hCl J.1)) (point_mem D J)
    (hReflect J.1) (hLarge J.1) (hCl J.1)

include hG hSmall in
theorem actual_isle_open:IsOpen J.2.val:=by
  letI:LocallyPathConnectedSpace S:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  rw[point_component]
  exact ((hSmall J.1).preimage hG.continuous).connectedComponentIn

include hG hLarge hCl hReflect hDisj in
theorem actual_isle_closed_disj (J':Island (G:=G) D){z:S}
    (hz:z∈closure J.2.val)(hz':z∈closure J'.2.val):J=J':=by
  have h1:z∈bigIsland D B J∩G⁻¹'closure (D J.1):=by
    rw[←actual_isle_closed_relation hG D B J hLarge hCl hReflect];exact hz
  have h2:z∈bigIsland D B J'∩G⁻¹'closure (D J'.1):=by
    rw[←actual_isle_closed_relation hG D B J' hLarge hCl hReflect];exact hz' 
  have hEq:J.1=J'.1:=by
    by_contra hn
    exact disjoint_left.1 (hDisj hn) (hCl _ h1.2) (hCl _ h2.2)
  rcases J with ⟨i,V⟩
  rcases J' with ⟨j,V'⟩
  change i=j at hEq
  subst j
  let J₀:Island (G:=G) D:=⟨i,V⟩
  let J₁:Island (G:=G) D:=⟨i,V'⟩
  have hZ₀:z∈connectedComponentIn (G⁻¹'B i) (point D J₀):=h1.1
  have hZ₁:z∈connectedComponentIn (G⁻¹'B i) (point D J₁):=h2.1
  have hBig:connectedComponentIn (G⁻¹'B i) (point D J₀)=
      connectedComponentIn (G⁻¹'B i) (point D J₁):=
    (connectedComponentIn_eq hZ₀).trans (connectedComponentIn_eq hZ₁).symm
  have hP:point D J₁∈connectedComponentIn (G⁻¹'B i) (point D J₀):=by
    rw[hBig]
    exact mem_connectedComponentIn (hCl _ (subset_closure (point_mem D J₁)))
  have hFine:=hReflect i _ _ (point_mem D J₀) (point_mem D J₁) hP
  have hVal:V.val=V'.val:=(point_component D J₀).trans
    ((connectedComponentIn_eq hFine).trans (point_component D J₁).symm)
  exact congrArg (fun v=> (⟨i,v⟩:Island (G:=G) D)) (Subtype.ext hVal)

/-- Exact genuine archipelago, retaining tested fine components. -/
def arch (hFin:Finite (Island (G:=G) D)):GeneralMultibrot.RouteOrder.Arch S (Island (G:=G) D) where
  isle I:=closure I.2.val
  intr I:=I.2.val
  W:=univ
  fin:=hFin
  closed _:=isClosed_closure
  io I:=actual_isle_open hG D I hSmall
  disj I I' _ h h':=actual_isle_closed_disj hG D B I hLarge hCl hReflect hDisj I' h h'
  sub _:=subset_closure
  dense _:=subset_rfl
end GeneralMultibrot.ActualPrimitivePseudoActualArch

namespace GeneralMultibrot.ActualPrimitivePseudoActualArch
variable {ι X S:Type}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(D B:ι→Set X)
variable (hCl:∀i,closure (D i)⊆B i)
variable (hReflect:∀i u v,G u∈D i→G v∈D i→v∈connectedComponentIn (G⁻¹'B i) u→
  v∈connectedComponentIn (G⁻¹'D i) u)
variable (hDisj:Pairwise (Disjoint on B))
include hCl hReflect hDisj in
theorem actual_big_isl_disj (J J':Island (G:=G) D){z:S}
    (hz:z∈bigIsland D B J)(hz':z∈bigIsland D B J'):J=J':=by
  have hI:J.1=J'.1:=by
    by_contra hn
    exact disjoint_left.1 (hDisj hn) (connectedComponentIn_subset (G⁻¹'B J.1) (point D J) hz)
      (connectedComponentIn_subset (G⁻¹'B J'.1) (point D J') hz')
  rcases J with ⟨i,V⟩
  rcases J' with ⟨j,V'⟩
  change i=j at hI
  subst j
  let J₀:Island (G:=G) D:=⟨i,V⟩
  let J₁:Island (G:=G) D:=⟨i,V'⟩
  have hZ₀:z∈connectedComponentIn (G⁻¹'B i) (point D J₀):=hz
  have hZ₁:z∈connectedComponentIn (G⁻¹'B i) (point D J₁):=hz'
  have hBig:connectedComponentIn (G⁻¹'B i) (point D J₀)=
      connectedComponentIn (G⁻¹'B i) (point D J₁):=
    (connectedComponentIn_eq hZ₀).trans (connectedComponentIn_eq hZ₁).symm
  have hP:point D J₁∈connectedComponentIn (G⁻¹'B i) (point D J₀):=by
    rw[hBig]
    exact mem_connectedComponentIn (hCl _ (subset_closure (point_mem D J₁)))
  have hFine:=hReflect i _ _ (point_mem D J₀) (point_mem D J₁) hP
  have hVal:V.val=V'.val:=(point_component D J₀).trans
    ((connectedComponentIn_eq hFine).trans (point_component D J₁).symm)
  exact congrArg (fun v=> (⟨i,v⟩:Island (G:=G) D)) (Subtype.ext hVal)
end GeneralMultibrot.ActualPrimitivePseudoActualArch

namespace GeneralMultibrot.ActualPrimitivePseudoActualArch
variable {ι X S:Type}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(D B:ι→Set X)
variable (hCl:∀i,closure (D i)⊆B i)
variable (hMeet:∀i (z:S),G z∈B i→∃a:S,G a∈D i∧a∈connectedComponentIn (G⁻¹'B i) z)
include hCl hMeet in
/-- Even a point only in the large region (not in the fine region)
has its genuine fine-component label. -/
theorem actual_big_isl_exists {i:ι}{z:S}(hz:G z∈B i):
    ∃I:Island (G:=G) D,I.1=i∧z∈bigIsland D B I:=by
  obtain ⟨y,hy,hyz⟩:=hMeet i z hz
  let I:Island (G:=G) D:=⟨i,⟨connectedComponentIn (G⁻¹'D i) y,⟨y,hy,rfl⟩⟩⟩
  have hp:point D I∈connectedComponentIn (G⁻¹'D i) y:=by
    have hp':point D I∈I.2.val:=by
      rw[point_component]
      exact mem_connectedComponentIn (point_mem D I)
    exact hp'
  have hPB:point D I∈connectedComponentIn (G⁻¹'B i) y:=
    connectedComponentIn_mono y (preimage_mono (subset_closure.trans (hCl i))) hp
  have hI:bigIsland D B I=connectedComponentIn (G⁻¹'B i) z:=by
    change connectedComponentIn (G⁻¹'B i) (point D I)=connectedComponentIn (G⁻¹'B i) z
    rw[←connectedComponentIn_eq hPB,connectedComponentIn_eq hyz]
  exact ⟨I,rfl,hI.symm ▸ mem_connectedComponentIn hz⟩
end GeneralMultibrot.ActualPrimitivePseudoActualArch
