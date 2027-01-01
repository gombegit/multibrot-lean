/- True enlarged marked phase region contracts to its literal fine
corrected phase while avoiding every actual finite critical value,
so no new monodromy is introduced. Source-only integration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
public import GeneralMultibrot.ActualPrimitiveIslandCompressionChain
public import GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveNestedIslandCover
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
set_option maxHeartbeats 3400000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "I₀"=>unitInterval

include Q in
/-- All actual critical values of the genuine iterate are in the
invariant compact physical phase cores. -/
theorem actual_values_in_cores:actualPseudoValues (criticalIter d c∘φ) (τ*p)⊆⋃j,K j:=by
  rintro z ⟨n,hn,rfl⟩
  have hc:((criticalIter d c∘φ)^[n]) 0∈Q.M.K (n:ZMod p):=by simpa using Q.M.core_iter n 0 Q.M.zero
  exact mem_iUnion.2 ⟨phase (n:ZMod p),Q.fineCore _ ▸ hc⟩

variable (i:ZMod p)(R:ℝ)
def small:Set X₀:=Subtype.val ⁻¹' Q.M.B i
def large : Set X₀:=Subtype.val ⁻¹' (fill (K:=K) (P:=P) (phase i) R)

variable (hlo:Q.r (some (phase i))<R)(hhi:R<Q.L.k (some (phase i)))
local notation "r₀"=>Q.r (some (PrimitivePhysicalCyclicScale.phase i))
local notation "j₀"=>PrimitivePhysicalCyclicScale.phase i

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
  have hv(q:I₀×large Q i R):f q∉actualPseudoValues (criticalIter d c∘φ) (τ*p):=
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
  letI:LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) Q.O.outer).locallyPathConnectedSpace
  obtain ⟨T,h0,hInto,h1,hSmall⟩:=actual_prepared_island_clamp Q i R hlo hhi Ex
  refine ⟨fun x y hx hy hxy=>actual_nested_component_reflect hG (actual_small_large Q i R hlo)
    (actual_large_open Q i R hlo hhi Ex) T h0 h1 hSmall hx hy hxy,fun z hz=>actual_large_island_meets_small hG T h0 hInto h1 hz⟩
end GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
