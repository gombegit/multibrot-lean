/- Genuine finite regular factor covering, properness, and simultaneous entire factor lifts. -/
module
public import GeneralMultibrot.PrimitiveActualGaloisFactor
public import Mathlib.Topology.Maps.Proper.Basic
public import GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
public import GeneralMultibrot.ActualPrimitivePreparedChain
public import GeneralMultibrot.GaloisMeasure
@[expose] public section
section
/- Exact source draft ActualPrimitiveFiniteCoverFactorProper.lean SHA archived. -/
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitiveFiniteCoverFactorProper
set_option maxHeartbeats 2000000
variable {S E X:Type*}[TopologicalSpace S][TopologicalSpace E][TopologicalSpace X]

/-- A finite unbranched covering sends closed sets to closed sets.
On a genuine evenly covered neighborhood this is projection past a
compact finite fiber, not any global properness hypothesis. -/
theorem actual_finite_cover_closed {G:S→X}(hG:IsCoveringMap G)
    (hFin:∀x:X,(G ⁻¹' {x}).Finite):IsClosedMap G:=by
  intro B hB
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨hDisc,U,hxU,hU,hGU,H,hH⟩:=hG x
  letI:Finite ↥(G ⁻¹' {x}):=(hFin x).to_subtype
  letI:CompactSpace ↥(G ⁻¹' {x}):=Finite.compactSpace
  let D:Set (G ⁻¹' U):=Subtype.val ⁻¹' B
  have hD:IsClosed D:=hB.preimage continuous_subtype_val
  let A:Set (U×↥(G ⁻¹' {x})):=H '' D
  have hA:IsClosed A:=H.isClosedMap _ hD
  let C:Set U:=Prod.fst '' A
  have hC:IsClosed C:=isClosedMap_fst_of_compactSpace _ hA
  have hxC:(⟨x,hxU⟩:U)∉C:=by
    rintro ⟨v,⟨z,hz,rfl⟩,he⟩
    have hxz:G (z:S)=x:=(hH z).symm.trans (congrArg Subtype.val he)
    exact hx ⟨z,hz,hxz⟩
  let W:Set X:=Subtype.val '' Cᶜ
  have hW:IsOpen W:=hU.isOpenMap_subtype_val _ hC.isOpen_compl
  have hxW:x∈W:=⟨⟨x,hxU⟩,hxC,rfl⟩
  have hWsub:W⊆(G '' B)ᶜ:=by
    rintro _ ⟨v,hv,rfl⟩ ⟨z,hz,hGz⟩
    let z':G ⁻¹' U:=⟨z,by change G z∈U;rw [hGz];exact v.property⟩
    have hV:(H z').1=v:=Subtype.ext ((hH z').trans hGz)
    exact hv ⟨H z',mem_image_of_mem H hz,hV⟩
  exact mem_of_superset (hW.mem_nhds hxW) hWsub

/-- Actual finite covering properness follows, with compact actual
fibers. -/
theorem actual_finite_cover_proper {G:S→X}(hG:IsCoveringMap G)
    (hFin:∀x:X,(G ⁻¹' {x}).Finite):IsProperMap G:=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hG.continuous,actual_finite_cover_closed hG hFin,fun x=>(hFin x).isCompact⟩

variable [T2Space S][T2Space E][CompactlyCoherentSpace E]
variable {P:E→X}{G:S→X}{F:S→E}(hp:IsCoveringMap P)(hG:IsCoveringMap G)
variable (hF:Continuous F)(hComp:∀z,P (F z)=G z)(hFin:∀x:X,(G ⁻¹' {x}).Finite)

include hp hG hF hComp hFin in
/-- The physical factor of the actual finite regular Galois projection
is itself proper and covering. Properness comes from compact inverse
images under the full projection, local homeomorphism from actual
composition, and finite fibers from literal subset of a full fiber. -/
theorem actual_finite_factor_covering : IsProperMap F∧IsCoveringMap F:=by
  have hGpr:=actual_finite_cover_proper hG hFin
  have hPr:IsProperMap F:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hF,fun B hB=>?_⟩
    have hCmp:IsCompact (G ⁻¹' (P '' B)):=hGpr.isCompact_preimage (hB.image hp.continuous)
    refine hCmp.of_isClosed_subset (hB.isClosed.preimage hF) ?_
    intro z hz
    exact ⟨F z,hz,hComp z⟩
  have hLH:IsLocalHomeomorph F:=by
    apply IsLocalHomeomorph.of_comp (g:=P) (f:=F) _ hp.isLocalHomeomorph hF
    have he:P∘F=G:=funext hComp
    rw [he]
    exact hG.isLocalHomeomorph
  have hFF(x:E):(F ⁻¹' {x}).Finite:=(hFin (P x)).subset (fun z hz=>by change F z=x at hz;change G z=P x;rw [←hComp,hz])
  refine ⟨hPr,isCoveringMap_iff_isCoveringMapOn_univ.2 ?_⟩
  exact hPr.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _=>hFF x) hLH.isLocalHomeomorphOn
end GeneralMultibrot.ActualPrimitiveFiniteCoverFactorProper

open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
namespace GeneralMultibrot.ActualPrimitivePhysicalFactorCover
set_option maxHeartbeats 1800000
variable {E X:Type}[TopologicalSpace E][T2Space E][CompactlyCoherentSpace E][TopologicalSpace X][LocallyPathConnectedSpace X]
variable {P:E→X}(hp:IsCoveringMap P){x₀:X}{m:ℕ}
variable (u:Fin (m+1)≃↥(P ⁻¹' {x₀}))(hFin:∀x:X,(P ⁻¹' {x}).Finite)

include hFin in
/-- Every actual connected regular-frame fiber is finite: it injects
into the actual finite space of ordered distinct original sheets. -/
theorem actual_regular_frame_finite (x:X):(projection u ⁻¹' {x}).Finite:=by
  letI:Finite ↥(P ⁻¹' {x}):=(hFin x).to_subtype
  letI:Finite (LabelFrame (P ⁻¹' {x}) m):=inferInstance
  let v:(projection u ⁻¹' {x})→(frameProjection P m ⁻¹' {x}):=fun z=>⟨z.val.val,z.property⟩
  have hv:Injective v:=by
    intro z w he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t:(frameProjection P m ⁻¹' {x})=>t.val) he
  letI:Finite ↥(projection u ⁻¹' {x}):=Finite.of_injective ((frameFiberEquiv x) ∘ v) ((frameFiberEquiv x).injective.comp hv)
  exact Set.toFinite _

include hp hFin in
theorem actual_regular_factor_covering : IsProperMap (factor u)∧IsCoveringMap (factor u):=
  GeneralMultibrot.ActualPrimitiveFiniteCoverFactorProper.actual_finite_factor_covering hp (projection_cover hp u)
    (factor_cont u) (projection_factor u) (actual_regular_frame_finite u hFin)
end GeneralMultibrot.ActualPrimitivePhysicalFactorCover
end

section
/- Exact source draft ActualPrimitiveRegularFactorLift.lean SHA archived. -/
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
namespace GeneralMultibrot.ActualPrimitiveRegularFactorLift
set_option maxHeartbeats 2600000
variable {E X:Type}[TopologicalSpace E][TopologicalSpace X][LocallyPathConnectedSpace X]
variable {P:E→X}(hp:IsCoveringMap P){x₀:X}{m:ℕ}
variable (u:Fin (m+1)≃↥(P ⁻¹' {x₀}))
variable {Z:Type*}[TopologicalSpace Z][LocallyPathConnectedSpace Z][ContractibleSpace Z][PreconnectedSpace Z]
variable (f:C(Z,E))(z₀:Z)

include hp in
/-- Lift the actual projection of a true factor map and reflect its
zeroth physical coordinate by unbranched covering uniqueness. -/
theorem actual_factor_map_lift (q:Regular u)(hq:factor u q=f z₀):
    ∃ L:C(Z,↥(Regular u)),L z₀=q∧∀z,factor u (L z)=f z:=by
  let F:C(Z,X):=⟨fun z=>P (f z),hp.continuous.comp f.continuous⟩
  have hqP:projection u q=F z₀:=by rw [←projection_factor,hq];rfl
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=(projection_cover hp u).existsUnique_continuousMap_lifts F z₀ q hqP
  have hEq:factor u ∘ L=(f:Z→E):=hp.eq_of_comp_eq ((factor_cont u).comp L.continuous) f.continuous
    (funext fun z=>congrFun hL z) z₀ (by change factor u (L z₀)=f z₀;rw [hL0,hq])
  exact ⟨L,hL0,congrFun hEq⟩

include hp in
/-- Index every simultaneous genuine entire lift by the actual physical
factor fiber at one parameter point. Evaluation at any other point is
bijective onto its actual factor fiber. No labels are chosen anew along
the varying path. -/
theorem actual_entire_factor_lift_family:
    ∃ L:(factor u ⁻¹' {f z₀})→C(Z,↥(Regular u)),
      (∀q,L q z₀=q.val)∧∃hL:∀q z,factor u (L q z)=f z,
      ∀z,Function.Bijective (fun q:factor u ⁻¹' {f z₀}=>
        (⟨L q z,hL q z⟩:↥(factor u ⁻¹' {f z}))) :=by
  classical
  choose L hL0 hL using fun q:factor u ⁻¹' {f z₀}=>actual_factor_map_lift hp u f z₀ q.val q.property
  refine ⟨L,hL0,hL,?_⟩
  intro z
  constructor
  · intro q q' he
    have hF:=factor_lift_unique hp u (L q).continuous (L q').continuous
      (fun t=>(hL q t).trans (hL q' t).symm) z (congrArg Subtype.val he)
    exact Subtype.ext ((hL0 q).symm.trans ((congrFun hF z₀).trans (hL0 q')))
  · intro q
    obtain ⟨L',hL'0,hL'⟩:=actual_factor_map_lift hp u f z q.val q.property
    let q₀:factor u ⁻¹' {f z₀}:=⟨L' z₀,hL' z₀⟩
    refine ⟨q₀,Subtype.ext ?_⟩
    have hF:=factor_lift_unique hp u (L q₀).continuous L'.continuous
      (fun t=>(hL q₀ t).trans (hL' t).symm) z₀ (hL0 q₀)
    exact (congrFun hF z).trans hL'0
end GeneralMultibrot.ActualPrimitiveRegularFactorLift
end

section
/- Exact source draft ActualPrimitivePreparedPrefixLift.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveRegularFactorLift GeneralMultibrot.ActualPrimitivePhysicalFactorCover
open GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider
open GeneralMultibrot.ActualPrimitiveNormalizedLeaf GeneralMultibrot.ActualPrimitiveMeasuredInclusion
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitivePreparedPrefixLift
set_option maxHeartbeats 4000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c)^[N₀]
variable {hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local notation "Leaf"=>Q.W.data.Leaf
local notation "O"=>Q.O.outer
local notation "X₀"=>regularTarget (d:=d) c (τ*p) U
local notation "E₀"=>regularSource (d:=d) c (τ*p) U
local notation "π₀"=>regularProjection (d:=d) c (τ*p) U
local notation "hp₀"=>actual_regular_projection_covering hd c (τ*p) U

/-- Terminal retained right height of the actual certified leaf. -/
def stop (ℓ:Leaf):ℝ:=(Q.W.cert ℓ).W.right (lastIdx (Q.W.cert ℓ))

theorem stop_bounds (ℓ:Leaf):0<stop Q ℓ∧stop Q ℓ<1:=by
  have hB:=(Q.W.cert ℓ).W.bounds (lastIdx (Q.W.cert ℓ))
  exact ⟨hB.1.trans hB.2.1,hB.2.2⟩

def mid (ℓ:Leaf):Ioo (0:ℝ) (stop Q ℓ):=⟨stop Q ℓ/2,half_pos (stop_bounds Q ℓ).1,half_lt_self (stop_bounds Q ℓ).1⟩

/-- Actual source prefix lies in the literal regular source, by the
complete raw bridge certificate and finite forbidden-value exclusion. -/
theorem actual_prefix_mem (ℓ:Leaf)(t:ℝ)(ht:t∈Ioo (0:ℝ) (stop Q ℓ)):Q.W.data.g ℓ t∈E₀:=by
  let v:J:=⟨t,ht.1,ht.2.trans (stop_bounds Q ℓ).2⟩
  have ht':(v:ℝ)<(Q.W.cert ℓ).W.right (lastIdx (Q.W.cert ℓ)):=ht.2
  have hG:=actual_entire_retained_prefix_inside Q.W.hA Q.Cs.sub (Q.W.cert ℓ) v ht'
  exact ⟨hG,Q.W.avoid ℓ t v.property⟩

def prefixMap (ℓ:Leaf):C(Ioo (0:ℝ) (stop Q ℓ),E₀):=
  ⟨fun t=>⟨Q.W.data.g ℓ t,actual_prefix_mem Q ℓ t t.property⟩,
    (Q.W.data.smooth ℓ).continuousOn.comp_continuous continuous_subtype_val
      (fun t=>⟨t.property.1,t.property.2.trans (stop_bounds Q ℓ).2⟩) |>.subtype_mk _⟩

/-- Distinct actual leaves or vertical heights cannot coincide in the
physical downstairs original plane. Their exact canonical atlas and
the actual disjoint embedded rectangles prove this directly. -/
theorem actual_prepared_leaf_embedding (ℓ ℓ':Leaf){t t':ℝ}
    (ht:t∈Ioo (0:ℝ) 1)(ht':t'∈Ioo (0:ℝ) 1)(he:Q.W.data.g ℓ t=Q.W.data.g ℓ' t'):
    ℓ=ℓ'∧t=t':=by
  let x:=Q.W.coord ℓ
  let y:=Q.W.coord ℓ'
  have hXx:x.val.2∈Ioo (0:ℝ) (D.X x.val.1):=by
    obtain ⟨i,hi,hx⟩:=mem_iUnion₂.1 x.property
    change x.val.2∈Ioo (0:ℝ) (D.X x.val.1)
    rw [hx.1];exact hx.2.1
  have hXy:y.val.2∈Ioo (0:ℝ) (D.X y.val.1):=by
    obtain ⟨i,hi,hy⟩:=mem_iUnion₂.1 y.property
    change y.val.2∈Ioo (0:ℝ) (D.X y.val.1)
    rw [hy.1];exact hy.2.1
  let z:ℂ:=(x.val.2:ℂ)+(t:ℂ)*I
  let v:ℂ:=(y.val.2:ℂ)+(t':ℂ)*I
  have hz:z∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X x.val.1):=GeneralMultibrot.CanonicalQuadCore.bx_pt hXx ht
  have hv:v∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X y.val.1):=GeneralMultibrot.CanonicalQuadCore.bx_pt hXy ht'
  have hEq:D.q x.val.1 z=D.q y.val.1 v:=by rw [Q.W.leaf_eq ℓ,Q.W.leaf_eq ℓ'] at he;exact he
  have hj:x.val.1=y.val.1:=by
    by_contra hne
    exact disjoint_left.1 (D.rect.disj _ _ hne) (mem_image_of_mem _ hz) (hEq ▸ mem_image_of_mem _ hv)
  have hCoord:D.q x.val.1 z=D.q x.val.1 v:=by rwa [←hj] at hEq
  have hv':v∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X x.val.1):=by rwa [hj]
  have heq:=D.rect.inj x.val.1 hz hv' hCoord
  have hr:x.val.2=y.val.2:=by simpa [z,v] using congrArg Complex.re heq
  have htEq:t=t':=by simpa [z,v] using congrArg Complex.im heq
  exact ⟨Q.W.coord.injective (Subtype.ext (Prod.ext hj hr)),htEq⟩

variable {s:ℕ}(u:Fin (s+1)≃↥(Sheet (τ:=τ) Q.O.outer))

/-- Every actual certified leaf's entire open retained prefix has all
its simultaneous continuous genuine Galois-factor lifts. Evaluation
at every height bijects its initial factor fiber to the current one.
This theorem ties the lifts to the exact same physical `Prepared` atlas. -/
theorem actual_prepared_prefix_lifts (ℓ:Leaf):
    ∃ L:(factor u ⁻¹' {prefixMap Q ℓ (mid Q ℓ)})→C(Ioo (0:ℝ) (stop Q ℓ),↥(Regular u)),
      (∀e,L e (mid Q ℓ)=e.val)∧∃hL:∀e t,factor u (L e t)=prefixMap Q ℓ t,
        ∀t,Function.Bijective (fun e:factor u ⁻¹' {prefixMap Q ℓ (mid Q ℓ)}=>
          (⟨L e t,hL e t⟩:↥(factor u ⁻¹' {prefixMap Q ℓ t}))) :=by
  have hXo:IsOpen X₀:=Q.O.openU.sdiff ((Set.finite_Icc 1 N₀).image (criticalOrbit d c)).isClosed
  letI:LocallyPathConnectedSpace X₀:=hXo.locallyPathConnectedSpace
  letI:LocallyPathConnectedSpace (Ioo (0:ℝ) (stop Q ℓ)):=(convex_Ioo _ _).locallyPathConnectedSpace
  letI:ContractibleSpace (Ioo (0:ℝ) (stop Q ℓ)):=(convex_Ioo _ _).contractibleSpace ⟨(mid Q ℓ).val,(mid Q ℓ).property⟩
  letI:PreconnectedSpace (Ioo (0:ℝ) (stop Q ℓ)):=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  exact actual_entire_factor_lift_family hp₀ u (prefixMap Q ℓ) (mid Q ℓ)
end GeneralMultibrot.ActualPrimitivePreparedPrefixLift
end
