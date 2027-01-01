/- Actual nested component equivalence from genuine covering homotopy.
No assumption that the physical enlarged punctured island has the
same degree or topology as the fine island. -/
module
public import GeneralMultibrot.PrimitiveActualGaloisIslands
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped unitInterval
namespace GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
set_option maxHeartbeats 2600000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable {X S:Type*}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(hG:IsCoveringMap G)
variable {small large:Set X}(hsub:small⊆large)(hLarge:IsOpen large)
variable (H:C(I₀×large,X))
variable (h0:∀x:large,H (0,x)=x.val)
variable (hInto:∀(s:I₀)(x:large),H (s,x)∈large)
variable (h1:∀x:large,H (1,x)∈small)
variable (hSmall:∀(s:I₀)(x:large),x.val∈small→H (s,x)∈small)

include hG hsub hLarge h0 h1 hSmall in
/-- Equality of actual upstairs punctured-island components is
reflected by passage from the small physical mark to the slightly
larger open mark. -/
theorem actual_nested_component_reflect {x y:S}(hx:G x∈small)(hy:G y∈small)
    (hxy:y∈connectedComponentIn (G ⁻¹' large) x):
    y∈connectedComponentIn (G ⁻¹' small) x:=by
  letI:LocallyPathConnectedSpace S:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  have hxL:x∈G ⁻¹' large:=hsub hx
  have hc:IsConnected (connectedComponentIn (G ⁻¹' large) x):=isConnected_connectedComponentIn_iff.2 hxL
  have hO:IsOpen (connectedComponentIn (G ⁻¹' large) x):=(hLarge.preimage hG.continuous).connectedComponentIn
  have hP:=hO.isConnected_iff_isPathConnected.mp hc
  obtain ⟨γ,hγ⟩:JoinedIn (G ⁻¹' large) x y:=
    (hP.joinedIn x (mem_connectedComponentIn hxL) y hxy).mono (connectedComponentIn_subset _ _)
  let γc:C(I₀,S):=γ.toContinuousMap
  let T:C(I₀×I₀,X):=⟨fun q=>H (q.1,⟨G (γ q.2),hγ q.2⟩),
    H.continuous.comp (continuous_fst.prodMk (((hG.continuous.comp γ.continuous).comp continuous_snd).subtype_mk _))⟩
  have hInit(t:I₀):T (0,t)=G (γc t):=h0 ⟨G (γ t),hγ t⟩
  let L:=hG.liftHomotopy T γc hInit
  have hL(q:I₀×I₀):G (L q)=T q:=congrFun (hG.liftHomotopy_lifts T γc hInit) q
  have hL0(t:I₀):L (0,t)=γ t:=hG.liftHomotopy_zero T γc hInit t
  let α:I₀→S:=fun s=>L (s,0)
  let β:I₀→S:=fun t=>L (1,t)
  let δ:I₀→S:=fun s=>L (s,1)
  have hαc:Continuous α:=L.continuous.comp (continuous_id.prodMk continuous_const)
  have hβc:Continuous β:=L.continuous.comp (continuous_const.prodMk continuous_id)
  have hδc:Continuous δ:=L.continuous.comp (continuous_id.prodMk continuous_const)
  have ha(s:I₀):α s∈G ⁻¹' small:=by
    change G (L (s,0))∈small
    rw [hL]
    apply hSmall
    change G (γ 0)∈small
    simpa using hx
  have hb(t:I₀):β t∈G ⁻¹' small:=by change G (L (1,t))∈small;rw [hL];exact h1 _
  have hd(s:I₀):δ s∈G ⁻¹' small:=by
    change G (L (s,1))∈small
    rw [hL]
    apply hSmall
    change G (γ 1)∈small
    simpa using hy
  have ha0:α 0=x:=(hL0 0).trans γ.source
  have hd0:δ 0=y:=(hL0 1).trans γ.target
  let S₀:Set S:=range α∪range β∪range δ
  have hAB:(range α∩range β).Nonempty:=⟨L (1,0),⟨1,rfl⟩,⟨0,rfl⟩⟩
  have hBD:((range α∪range β)∩range δ).Nonempty:=⟨L (1,1),Or.inr ⟨1,rfl⟩,⟨1,rfl⟩⟩
  have hSB:IsPreconnected S₀:=IsPreconnected.union' hBD (IsPreconnected.union' hAB (isPreconnected_range hαc) (isPreconnected_range hβc)) (isPreconnected_range hδc)
  have hSub:S₀⊆G ⁻¹' small:=by rintro z ((⟨s,rfl⟩|⟨t,rfl⟩)|⟨s,rfl⟩);exact ha s;exact hb t;exact hd s
  exact hSB.subset_connectedComponentIn (Or.inl (Or.inl ⟨0,ha0⟩)) hSub (Or.inr ⟨0,hd0⟩)

include hG h0 hInto h1 in
/-- Every physical large-island point has a genuine small-island
point in its same component, by actual path lifting. This includes
points on the fine contour itself. -/
theorem actual_large_island_meets_small {z:S}(hz:G z∈large):
    ∃a:S,G a∈small∧a∈connectedComponentIn (G ⁻¹' large) z:=by
  let T:C(I₀, X):=⟨fun s=>H (s,⟨G z,hz⟩),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let γ:Path (T 0) (T 1):=⟨T,rfl,rfl⟩
  have hInit:γ 0=G z:=h0 _
  let L:=hG.liftPath γ.toContinuousMap z hInit
  have hL(t:I₀):G (L t)=T t:=congrFun (hG.liftPath_lifts γ.toContinuousMap z hInit) t
  have hL0:L 0=z:=hG.liftPath_zero γ.toContinuousMap z hInit
  have ha:G (L 1)∈small:=by rw [hL];exact h1 _
  have hR:range L⊆G ⁻¹' large:=by rintro _ ⟨t,rfl⟩;change G (L t)∈large;rw [hL];exact hInto _ _
  exact ⟨L 1,ha,(isPreconnected_range L.continuous).subset_connectedComponentIn ⟨0,hL0⟩ hR ⟨1,rfl⟩⟩
end GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
