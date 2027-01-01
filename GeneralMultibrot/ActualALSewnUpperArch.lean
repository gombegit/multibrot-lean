/- Recovery reconstruction: literal fine open/closed islands in
any actual finite regular covering of the chosen enlarged sewn
collars. Generic physical topology, not symbolic labels. -/
module
public import GeneralMultibrot.ActualALSewnUpperCollarChosen
public import GeneralMultibrot.ActualPrimitiveUpperArch
public import GeneralMultibrot.PrimitiveCoverIslandRank
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnEnlargedIslandRank
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualALSewnUpperArch
set_option maxHeartbeats 2600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S₀:Type}[TopologicalSpace S₀]
variable (G:S₀→target R)(hG:IsCoveringMap G)
variable (hFin:∀x:target R,(G⁻¹'{x}).Finite)

def physicalG (z:S₀):ℂ:=(G z).val
include hG in
theorem physical_g_continuous:Continuous (physicalG G):=continuous_subtype_val.comp hG.continuous
include hG D in
theorem physical_g_open:IsOpenMap (physicalG G):=
  D.targetOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp hG.isOpenMap

def islandRegion (i:ZMod p):Set S₀:=G ⁻¹'Q.large i
def Isl:=Σi:ZMod p,{V:Set S₀|∃x∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) x}
def islAt (i:ZMod p)(z:S₀)(hz:z∈islandRegion Q G i):Isl Q G:=
  ⟨i,⟨connectedComponentIn (islandRegion Q G i) z,⟨z,hz,rfl⟩⟩⟩

theorem actual_island_region_disjoint (i j:ZMod p)(hij:i≠j):
    Disjoint (islandRegion Q G i) (islandRegion Q G j):=(Q.disj hij).preimage G
include hG in
theorem actual_island_component_open (J:Isl Q G):IsOpen J.2.val:=by
  obtain ⟨z,hz,hJ⟩:=J.2.property
  letI:LocallyPathConnectedSpace (target R):=D.targetOpen.locallyPathConnectedSpace
  letI:LocallyPathConnectedSpace S₀:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  rw[hJ]
  exact ((Q.largeOpen J.1).preimage hG.continuous).connectedComponentIn

theorem actual_island_component_sub (J:Isl Q G):J.2.val⊆islandRegion Q G J.1:=by
  obtain ⟨z,hz,hJ⟩:=J.2.property
  rw[hJ]
  exact connectedComponentIn_subset _ _

theorem actual_island_component_at (i:ZMod p)(z:S₀)(hz:z∈islandRegion Q G i):
    ∃J:Isl Q G,J.1=i∧z∈J.2.val:=⟨islAt Q G i z hz,rfl,mem_connectedComponentIn hz⟩

theorem actual_component_mark_unique (J J':Isl Q G){z:S₀}(hz:z∈J.2.val)(hz':z∈J'.2.val):J=J':=by
  have hPhase:J.1=J'.1:=by
    by_contra hn
    exact disjoint_left.1 (actual_island_region_disjoint Q G _ _ hn)
      (actual_island_component_sub Q G J hz) (actual_island_component_sub Q G J' hz')
  rcases J with ⟨i,⟨V,hV⟩⟩
  rcases J' with ⟨i',⟨V',hV'⟩⟩
  change i=i' at hPhase
  subst i'
  change z∈V at hz
  change z∈V' at hz'
  obtain ⟨x,hx,hxV⟩:=hV
  obtain ⟨y,hy,hyV⟩:=hV'
  rw[hxV] at hz
  rw[hyV] at hz'
  have hEq:V=V':=hxV.trans ((connectedComponentIn_eq hz).trans ((connectedComponentIn_eq hz').symm.trans hyV.symm))
  exact congrArg (fun V : {W:Set S₀|∃x∈islandRegion Q G i,W=connectedComponentIn (islandRegion Q G i) x}=> (⟨i,V⟩:Isl Q G)) (Subtype.ext hEq)

theorem islAt_eq(i:ZMod p){x y:S₀}(hx:x∈islandRegion Q G i)(hy:y∈islandRegion Q G i):
    islAt Q G i x hx=islAt Q G i y hy↔y∈connectedComponentIn (islandRegion Q G i) x:=by
  constructor
  · intro h
    have he:=congrArg (fun J:Isl Q G=>J.2.val) h
    change connectedComponentIn (islandRegion Q G i) x=connectedComponentIn (islandRegion Q G i) y at he
    rw [he]
    exact mem_connectedComponentIn hy
  · intro h
    exact actual_component_mark_unique Q G _ _ (z:=y) h (mem_connectedComponentIn hy)

def fineClosed (J:Isl Q G):Set S₀:=J.2.val∩physicalG G ⁻¹'closure (M.V J.1)
def fineOpen (J:Isl Q G):Set S₀:=J.2.val∩G⁻¹'small D w M J.1

include hG in
theorem fine_open_isOpen (J:Isl Q G):IsOpen (fineOpen Q G J):=
  (actual_island_component_open Q G hG J).inter ((M.openV J.1).preimage (physical_g_continuous G hG))

theorem fine_open_sub (J:Isl Q G):fineOpen Q G J⊆fineClosed Q G J:=fun _ hz=>⟨hz.1,subset_closure hz.2⟩

include hG in
theorem fine_closed_isClosed (J:Isl Q G):IsClosed (fineClosed Q G J):=by
  rw[←isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases hX:physicalG G x∈closure (M.V J.1)
  · have hLarge:x∈islandRegion Q G J.1:=Q.closedSub J.1 (G x) hX
    obtain ⟨J',hJ',hxJ⟩:=actual_island_component_at Q G J.1 x hLarge
    filter_upwards [(actual_island_component_open Q G hG J').mem_nhds hxJ] with y hy
    intro hy'
    have he:J'=J:=actual_component_mark_unique Q G J' J hy hy'.1
    exact hx ⟨he ▸ hxJ,hX⟩
  · exact mem_of_superset ((isClosed_closure.isOpen_compl.preimage (physical_g_continuous G hG)).mem_nhds hX)
      (fun y hy hy'=>hy hy'.2)

include hG in
theorem fine_closed_dense (J:Isl Q G):fineClosed Q G J⊆closure (fineOpen Q G J):=by
  intro x hx
  have hOp:IsOpen J.2.val:=actual_island_component_open Q G hG J
  apply _root_.mem_closure_iff.2
  intro O hO hxO
  have hU:IsOpen (O∩J.2.val):=hO.inter hOp
  have hIm:IsOpen (physicalG G '' (O∩J.2.val)):=physical_g_open (D:=D) G hG _ hU
  obtain ⟨u,hu,hB⟩:=_root_.mem_closure_iff.1 hx.2 _ hIm (mem_image_of_mem _ ⟨hxO,hx.1⟩)
  obtain ⟨z,hz,rfl⟩:=hu
  exact ⟨z,hz.1,hz.2,hB⟩

include hG in
theorem actual_island_marked_fiber (J:Isl Q G):∃z∈J.2.val,G z=(M.x J.1:target R):=by
  obtain ⟨x,hx,hJ⟩:=J.2.property
  let V:=Q.large J.1
  have hy:(M.x J.1:target R)∈V:=Q.smallSub _ (M.x _).property
  letI:PathConnectedSpace V:=(Q.largeRank J.1).1
  let γ:Path (G x) (M.x J.1:target R):=
    ((PathConnectedSpace.joined (⟨G x,hx⟩:V) ⟨_,hy⟩).somePath).map continuous_subtype_val
  let L:=hG.liftPath γ.toContinuousMap x γ.source
  have hL(t:unitInterval):G (L t)=γ t:=congrFun (hG.liftPath_lifts γ.toContinuousMap x γ.source) t
  have hRange:range L⊆islandRegion Q G J.1:=by
    rintro _ ⟨t,rfl⟩
    change G (L t)∈V
    rw[hL]
    exact ((PathConnectedSpace.joined (⟨G x,hx⟩:V) ⟨_,hy⟩).somePath t).property
  have hxL:x∈range L:=⟨0,hG.liftPath_zero γ.toContinuousMap x γ.source⟩
  have hEnd:L 1∈J.2.val:=hJ.symm ▸
    (isPreconnected_range L.continuous).subset_connectedComponentIn hxL hRange (mem_range_self 1)
  exact ⟨L 1,hEnd,(hL 1).trans γ.target⟩

include hG hFin in
theorem actual_island_finite:Finite (Isl Q G):=by
  let I:=Σi:ZMod p,↥(G⁻¹'{(M.x i:target R)})
  letI:∀i:ZMod p,Finite ↥(G⁻¹'{(M.x i:target R)}):=fun i=>(hFin _).to_subtype
  let f:I→Isl Q G:=fun u=>islAt Q G u.1 u.2.val (by
    change G u.2.val∈Q.large u.1
    rw[u.2.property]
    exact Q.smallSub _ (M.x _).property)
  refine Finite.of_surjective f ?_
  intro J
  obtain ⟨z,hz,hEq⟩:=actual_island_marked_fiber Q G hG J
  let v:I:=⟨J.1,⟨z,hEq⟩⟩
  exact ⟨v,actual_component_mark_unique Q G (f v) J (mem_connectedComponentIn (actual_island_component_sub Q G J hz)) hz⟩

def arch [Finite (Isl Q G)]:GeneralMultibrot.RouteOrder.Arch S₀ (Isl Q G) where
  isle:=fineClosed Q G
  intr:=fineOpen Q G
  W:=univ
  fin:=inferInstance
  closed:=fine_closed_isClosed Q G hG
  io:=fine_open_isOpen Q G hG
  disj:=fun J J' z hz hz'=>actual_component_mark_unique Q G J J' hz.1 hz'.1
  sub:=fine_open_sub Q G
  dense:=fine_closed_dense Q G hG

theorem in_fine_of_target (i:ZMod p)(z:S₀)(hz:physicalG G z∈M.V i):
    ∃J:Isl Q G,J.1=i∧z∈fineOpen Q G J:=by
  have hL:z∈islandRegion Q G i:=Q.smallSub _ hz
  exact ⟨islAt Q G i z hL,rfl,mem_connectedComponentIn hL,hz⟩

theorem arch_S_empty_iff [Finite (Isl Q G)] (z:S₀):
    z∈(arch Q G hG).S ∅↔∀i:ZMod p,physicalG G z∉M.V i:=by
  constructor
  · intro hz i hi
    obtain ⟨J,hJ,hF⟩:=in_fine_of_target Q G i z hi
    exact hz.2 (mem_iUnion.2 ⟨J,mem_iUnion.2 ⟨by simp,hF⟩⟩)
  · intro hz
    refine ⟨trivial,?_⟩
    intro h
    obtain ⟨J,hJ⟩:=mem_iUnion.1 h
    obtain ⟨_,hF⟩:=mem_iUnion.1 hJ
    exact hz J.1 hF.2

end GeneralMultibrot.ActualALSewnUpperArch
