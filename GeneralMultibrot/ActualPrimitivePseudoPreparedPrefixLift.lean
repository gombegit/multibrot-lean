/- Literal complete retained open prefix of the corrected physical atlas.
Source-only integration against the genuine certified raw walk. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedSource
public import GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
public import GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
set_option maxHeartbeats 4000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
variable {hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "Leaf"=>Q.W.data.Leaf
local notation "O"=>Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "hp₀"=>covered (τ:=τ) Q.O.outer hd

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

end GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
