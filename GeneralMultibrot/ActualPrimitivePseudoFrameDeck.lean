/- The actual corrected finite frame carries its exact deck action,
global transitivity, and stabilizer degree. No degree bound on the
entire corrected map at infinite time is used. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFrameSelection
public import GeneralMultibrot.PrimitiveActualGaloisIslands
public import Mathlib.GroupTheory.GroupAction.Quotient
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisIslands
namespace GeneralMultibrot.ActualPrimitivePseudoFrameDeck
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u

def frameAct:MulAction G₀ S₀:=actualDeckAction hp₀ u

theorem actual_frame_deck_fiber (σ:G₀)(z:S₀):g₀ (deck hp₀ u σ z)=g₀ z:=
  deck_projection hp₀ u σ z

theorem actual_frame_deck_transitive (z w:S₀)(he:g₀ z=g₀ w):∃σ:G₀,deck hp₀ u σ z=w:=by
  letI:PathConnectedSpace X₀:=XpathConnected (τ:=τ) O
  letI (x:X₀):Finite (π₀⁻¹'{x}):=(actual_regular_fiber_finite O hd x).to_subtype
  have hcard(x:X₀):Nat.card (π₀⁻¹'{x})=m+1:=by
    let e:=fiberTransport hp₀ (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath baseX x))
    calc
      _=Nat.card ↥(Sheet (τ:=τ) O):=(Nat.card_congr e).symm
      _=m+1:=by rw[←Nat.card_congr u,Nat.card_fin]
  exact actual_deck_transitive hp₀ u hcard z w he

def factDegree:ℕ:=Nat.card (MulAction.stabilizer G₀ (u 0))

theorem actual_frame_degree_product:
    factDegree O hd u * Nat.card ↥(Sheet (τ:=τ) O)=Nat.card G₀:=by
  letI:Finite ↥(Sheet (τ:=τ) O):=Finite.of_equiv (Fin (m+1)) u
  letI:Finite G₀:=inferInstance
  letI:Fintype G₀:=Fintype.ofFinite _
  letI:Fintype (MulAction.stabilizer G₀ (u 0)):=Fintype.ofFinite _
  letI:Fintype (MulAction.orbit G₀ (u 0)):=Fintype.ofFinite _
  have horbit:MulAction.orbit G₀ (u 0)=univ:=Set.eq_univ_of_forall (fun b=>by obtain ⟨g,hg,he⟩:=global_trans (τ:=τ) O hd (u 0) b;exact ⟨⟨g,hg⟩,he⟩)
  have hc:Nat.card (MulAction.orbit G₀ (u 0))=Nat.card ↥(Sheet (τ:=τ) O):=by
    rw[horbit];exact Nat.card_congr (Equiv.Set.univ _)
  have h:=MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G:=G₀) (u 0)
  rw[←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hc,mul_comm] at h
  exact h

end GeneralMultibrot.ActualPrimitivePseudoFrameDeck
