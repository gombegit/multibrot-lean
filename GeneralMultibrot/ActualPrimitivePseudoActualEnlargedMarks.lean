/- A genuine chosen low phase mark from the corrected canonical
tower has an actual enlarged punctured collar, homotopically
compressed into the exact fine phase. All actual critical values
remain in the original compact cores. No prepared atlas or
tuning/homeomorphism hypothesis is used. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp
public import GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
public import GeneralMultibrot.ActualPrimitivePseudoCanonicalLowTower
public import GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPhysicalCollarClamp GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
namespace GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
variable (O:Outer M){K:Fin p→Set ℂ}
variable (A:PhysicalHoles O.U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=O.U) (K:=K) P h)
variable (r:Fin p→ℝ)(hr:∀i,0<r i∧r i<L.k (some i))
variable (hK:∀i:ZMod p,M.K i=K (phase i))
variable (hB:∀i:ZMod p,M.B i=fill (K:=K) (P:=P) (phase i) (r (phase i)))
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "F₀"=>(criticalIter d c∘φ)
local notation "I₀"=>unitInterval

include hK in
theorem actual_all_finite_punctures_in_cores:
    actualPseudoValues F₀ (τ*p)⊆⋃j,K j:=by
  rintro z ⟨n,hn,rfl⟩
  have hz:F₀^[n] 0∈M.K (n:ZMod p):=by simpa using M.core_iter n 0 M.zero
  exact mem_iUnion.2 ⟨phase (n:ZMod p),hK _ ▸ hz⟩

def large (i:ZMod p)(R:ℝ):Set X₀:=Subtype.val⁻¹' fill (K:=K) (P:=P) (phase i) R

variable (i:ZMod p)(R:ℝ)(hlo:r (phase i)<R)(hhi:R<L.k (some (phase i)))
local notation "j₀"=>phase i
local notation "r₀"=>r j₀

include hB hlo in
theorem actual_small_large:C (τ:=τ) O i⊆large (τ:=τ) O (K:=K) (P:=P) i R:=by
  intro z hz
  change (z:ℂ)∈M.B i at hz
  rw[hB i] at hz
  exact (union_subset_union subset_rfl (image_mono (S_mono hlo.le))) hz

include A hr hlo hhi Ex in
theorem actual_large_open:IsOpen (large (τ:=τ) O (K:=K) (P:=P) i R):=
  (actual_fill_open A H Ex j₀ ((hr _).1.trans hlo)
    ((hhi.le.trans (L.half _)).trans (half_le_self (H.pos _).le))).preimage continuous_subtype_val

include A hr hlo hhi Ex hK hB in
theorem actual_enlarged_mark_clamp:
    let B:=large (τ:=τ) O (K:=K) (P:=P) i R
    let D:=C (τ:=τ) O i
    ∃T:C(I₀×B,X₀),
      (∀x:B,T (0,x)=x.val)∧(∀s x,T (s,x)∈B)∧(∀x,T (1,x)∈D)∧
      ∀s (x:B),x.val∈D→T (s,x)∈D:=by
  let B:=fill (K:=K) (P:=P) j₀ R
  let D:=large (τ:=τ) O (K:=K) (P:=P) i R
  have hr0:0<r₀:=(hr _).1
  have hRh:R≤h (some j₀):=(hhi.le.trans (L.half _)).trans (half_le_self (H.pos _).le)
  let E:D→B:=fun x=>⟨x.val.val,x.property⟩
  have hEc:Continuous E:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let f:I₀×D→ℂ:=fun q=>clamp (K:=K) (P:=P) j₀ r₀ R q.1 (E q.2)
  have hfc:Continuous f:=(actual_clamp_continuous H L j₀ r₀ R hr0 hlo hhi Ex).comp (continuous_fst.prodMk (hEc.comp continuous_snd))
  have hm(q:I₀×D):f q∈B:=clamp_maps H L j₀ r₀ R hr0 hhi q.1 (E q.2)
  have hv(q:I₀×D):f q∉actualPseudoValues F₀ (τ*p):=
    actual_clamp_avoids H L j₀ r₀ R hr0 hhi (actual_all_finite_punctures_in_cores (M:=M) (K:=K) (τ:=τ) hK) q.1 (E q.2) q.2.val.property.2
  let T:C(I₀×D,X₀):=⟨fun q=>⟨f q,fill_subset_outer A H j₀ hRh (hm q),hv q⟩,hfc.subtype_mk _⟩
  refine ⟨T,fun x=>Subtype.ext (clamp_zero H L j₀ r₀ R hr0 hhi (E x)),fun s x=>hm (s,x),?_,?_⟩
  · intro x;change f (1,x)∈M.B i;rw[hB i];exact clamp_final H L j₀ r₀ R hr0 hlo hhi (E x)
  · intro s x hx
    change f (s,x)∈M.B i
    change (x.val:ℂ)∈M.B i at hx
    rw[hB i] at hx ⊢
    exact clamp_small H L j₀ r₀ R hr0 hlo hhi s (E x) hx

include A hr hlo hhi Ex hK hB in
theorem actual_enlarged_mark_components {S:Type*}[TopologicalSpace S]{G:S→X₀}(hG:IsCoveringMap G):
    let D:=C (τ:=τ) O i
    let B:=large (τ:=τ) O (K:=K) (P:=P) i R
    (∀x y:S,G x∈D→G y∈D→y∈connectedComponentIn (G⁻¹'B) x→y∈connectedComponentIn (G⁻¹'D) x)∧
    (∀z:S,G z∈B→∃a:S,G a∈D∧a∈connectedComponentIn (G⁻¹'B) z):=by
  letI:LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O).locallyPathConnectedSpace
  obtain ⟨T,h0,hInto,h1,hSmall⟩:=actual_enlarged_mark_clamp (τ:=τ) O A H L Ex r hr hK hB i R hlo hhi
  exact ⟨fun x y hx hy hxy=>actual_nested_component_reflect hG
    (actual_small_large (τ:=τ) O r hB i R hlo) (actual_large_open (τ:=τ) O A H L Ex r hr i R hlo hhi) T h0 h1 hSmall hx hy hxy,
    fun z hz=>actual_large_island_meets_small hG T h0 hInto h1 hz⟩
end GeneralMultibrot.ActualPrimitivePseudoActualEnlargedMarks
