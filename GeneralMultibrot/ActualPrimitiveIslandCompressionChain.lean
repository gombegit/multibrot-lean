/- Actual marked nested island component identification through genuine covering homotopy. -/
module
public import GeneralMultibrot.ActualPrimitiveGaloisTargetChain
public import GeneralMultibrot.PrimitiveActualGaloisIslands
public import GeneralMultibrot.ActualPrimitiveMarkedCollarClampChain
@[expose] public section
section
/- Verbatim originally uncompiled ActualPrimitiveNestedIslandCover SHA256 a590e9133f7b2daf2fc638d9b513113683254511186c744224c1e5c5488f19db. -/
noncomputable section
open Set Filter Topology Function
open scoped unitInterval
namespace GeneralMultibrot.ActualPrimitiveNestedIslandCover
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
end GeneralMultibrot.ActualPrimitiveNestedIslandCover
end

section
/- Verbatim originally uncompiled ActualPrimitivePreparedIslandClamp SHA256 a4e476b4b17df786afd2683959509d4158efb121ef4b691345603d6362f0edfd. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
namespace GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (i:Fin p){R:ℝ}(hR:0<R)(hh:R≤h (some i))

include C H hh in
theorem fill_subset_outer:fill (K:=K) (P:=P) i R⊆U:=
  union_subset (C.sub i) (fun _ hz=>by obtain ⟨z,hz,rfl⟩:=hz;exact ((H.af (some i)).maps (S_mono hh hz)).1)

include Ex C H hR hh in
/-- The genuine low fill is open, including near an arbitrary
possibly non-locally-connected core. -/
theorem actual_fill_open:IsOpen (fill (K:=K) (P:=P) i R):=by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with hxK|hxP
  · obtain ⟨O,hOo,hKO,hLow⟩:=Ex.inner i R hR
    let V:=O∩(U\⋃j:{j:Fin p//j≠i},K j.val)
    have hVo:IsOpen V:=hOo.inter (C.openU.sdiff (isClosed_iUnion_of_finite fun j=>(C.compact j.val).isClosed))
    have hxV:x∈V:=by
      refine ⟨hKO hxK,C.sub i hxK,?_⟩
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      exact disjoint_left.1 (C.disj j.val i j.property) hj hxK
    have hVsub:V⊆fill (K:=K) (P:=P) i R:=by
      intro z hz
      by_cases hki:z∈K i
      · exact Or.inl hki
      · refine Or.inr (hLow ⟨hz.1,hz.2.1,?_⟩)
        intro hK
        obtain ⟨j,hj⟩:=mem_iUnion.1 hK
        by_cases he:j=i
        · exact hki (he ▸ hj)
        · exact hz.2.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
    exact mem_of_superset (hVo.mem_nhds hxV) hVsub
  · exact mem_of_superset ((image_open (H.af (some i)) (isOpen_S _) (S_mono hh)).mem_nhds hxP) subset_union_right
end GeneralMultibrot.ActualPrimitivePhysicalCollarClamp

open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitivePreparedFineFill
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveNestedIslandCover
namespace GeneralMultibrot.ActualPrimitivePreparedIslandClamp
set_option maxHeartbeats 3400000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local notation "X₀"=>regularTarget (d:=d) c (τ*p) U
local notation "I₀"=>unitInterval

include Q in
/-- All actual critical values of the genuine iterate are in the
invariant compact physical phase cores. -/
theorem actual_values_in_cores:criticalValueSet d c (τ*p)⊆⋃j,K j:=by
  rintro z ⟨n,hn,rfl⟩
  have hc:criticalOrbit d c n∈Q.M.K (n:ZMod p):=by simpa [criticalOrbit] using Q.M.core_iter n 0 Q.M.zero
  exact mem_iUnion.2 ⟨phase (n:ZMod p),Q.fineCore _ ▸ hc⟩

variable (i:ZMod p)(R:ℝ)
def small:Set X₀:=Subtype.val ⁻¹' Q.M.B i
def large (Q : Prepared (τ:=τ) (c:=c) hd C H D A b hneq) (i:ZMod p) (R:ℝ) : Set X₀:=Subtype.val ⁻¹' (fill (K:=K) (P:=P) (phase i) R)

variable (hlo:Q.r (some (phase i))<R)(hhi:R<Q.L.k (some (phase i)))
local notation "r₀"=>Q.r (some (phase i))
local notation "j₀"=>phase i

include hlo in
theorem actual_small_large:small Q i⊆large Q i R:=by
  intro x hx
  change (x:ℂ)∈Q.M.B i at hx
  rw [actual_prepared_fine_fill Q i] at hx
  exact (union_subset_union subset_rfl (image_mono (S_mono hlo.le))) hx

include hlo hhi in
/-- Fine physical marked boundary, including all its regular points,
belongs to the slightly larger actual low filled mark. -/
theorem actual_closed_fine_in_large (x:X₀)(hx:(x:ℂ)∈closure (Q.M.B i)):x∈large Q i R:=by
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx|hf
  · exact actual_small_large Q i R hlo hx
  · rw [Q.hFr i] at hf
    obtain ⟨t,ht,he⟩:=hf
    exact Or.inr ⟨(t:ℂ)+(r₀:ℂ)*Complex.I,by change ((t:ℂ)+(r₀:ℂ)*Complex.I).im∈Ioo 0 R;simpa using And.intro (Q.hrPos _) hlo,he⟩

include hlo hhi in
theorem actual_large_open (Ex:EndExhaustion (U:=U) (K:=K) P h):IsOpen (large Q i R):=by
  have hR:0<R:=(Q.hrPos _).trans hlo
  have hh:R≤h (some j₀):=(hhi.le.trans (Q.L.half _)).trans (half_le_self (H.pos _).le)
  exact (actual_fill_open C H Ex j₀ hR hh).preimage continuous_subtype_val

include hlo hhi in
/-- Genuine physical homotopy of the punctured regular target,
preserving every small-mark point within the same fine open region. -/
theorem actual_prepared_island_clamp (Ex:EndExhaustion (U:=U) (K:=K) P h):
    ∃T:C(I₀×large Q i R,X₀),
      (∀x:large Q i R,T (0,x)=x.val) ∧
      (∀s x,T (s,x)∈large Q i R) ∧
      (∀x,T (1,x)∈small Q i) ∧
      ∀s (x:large Q i R),x.val∈small Q i→T (s,x)∈small Q i:=by
  have hr:0<r₀:=Q.hrPos _
  have hRh:R≤h (some j₀):=(hhi.le.trans (Q.L.half _)).trans (half_le_self (H.pos _).le)
  let B:=fill (K:=K) (P:=P) j₀ R
  let E:large Q i R→B:=fun x=>⟨x.val.val,x.property⟩
  have hEc:Continuous E:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let f:I₀×large Q i R→ℂ:=fun q=>clamp (K:=K) (P:=P) j₀ r₀ R q.1 (E q.2)
  have hfc:Continuous f:=(actual_clamp_continuous H Q.L j₀ r₀ R hr hlo hhi Ex).comp (continuous_fst.prodMk (hEc.comp continuous_snd))
  have hm(q:I₀×large Q i R):f q∈B:=clamp_maps H Q.L j₀ r₀ R hr hhi q.1 (E q.2)
  have hv(q:I₀×large Q i R):f q∉criticalValueSet d c (τ*p):=
    actual_clamp_avoids H Q.L j₀ r₀ R hr hhi (actual_values_in_cores Q) q.1 (E q.2) q.2.val.property.2
  let T:C(I₀×large Q i R,X₀):=⟨fun q=>⟨f q,fill_subset_outer C H j₀ hRh (hm q),hv q⟩,hfc.subtype_mk _⟩
  refine ⟨T,fun x=>Subtype.ext (clamp_zero H Q.L j₀ r₀ R hr hhi (E x)),fun s x=>hm (s,x),?_,?_⟩
  · intro x;change f (1,x)∈Q.M.B i
    rw [actual_prepared_fine_fill Q i]
    exact clamp_final H Q.L j₀ r₀ R hr hlo hhi (E x)
  · intro s x hx
    change f (s,x)∈Q.M.B i
    rw [actual_prepared_fine_fill Q i]
    change (x.val:ℂ)∈Q.M.B i at hx
    rw [actual_prepared_fine_fill Q i] at hx
    exact clamp_small H Q.L j₀ r₀ R hr hlo hhi s (E x) hx

include hlo hhi in
theorem actual_prepared_island_components (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {S:Type*}[TopologicalSpace S]{G:S→X₀}(hG:IsCoveringMap G):
    (∀x y:S,G x∈small Q i→G y∈small Q i→
      y∈connectedComponentIn (G ⁻¹' large Q i R) x→y∈connectedComponentIn (G ⁻¹' small Q i) x) ∧
    ∀z:S,G z∈large Q i R→∃a:S,G a∈small Q i∧a∈connectedComponentIn (G ⁻¹' large Q i R) z:=by
  letI:LocallyPathConnectedSpace X₀:=(C.openU.sdiff ((Set.finite_Icc 1 (τ*p)).image (criticalOrbit d c)).isClosed).locallyPathConnectedSpace
  obtain ⟨T,h0,hInto,h1,hSmall⟩:=actual_prepared_island_clamp Q i R hlo hhi Ex
  refine ⟨fun x y hx hy hxy=>actual_nested_component_reflect hG (actual_small_large Q i R hlo)
    (actual_large_open Q i R hlo hhi Ex) T h0 h1 hSmall hx hy hxy,fun z hz=>actual_large_island_meets_small hG T h0 hInto h1 hz⟩
end GeneralMultibrot.ActualPrimitivePreparedIslandClamp
end

#check GeneralMultibrot.ActualPrimitivePreparedIslandClamp.actual_prepared_island_components
