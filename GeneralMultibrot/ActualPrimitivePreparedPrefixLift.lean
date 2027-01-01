/- Genuine full open-prefix lifts from the prepared actual primitive
source, in the actual regular-frame Galois factor. Every leaf is lifted
throughout its whole retained prefix using one actual fiber label. -/
module
public import GeneralMultibrot.ActualPrimitivePreparedChain
public import GeneralMultibrot.ActualPrimitiveFactorCoverChain
public import GeneralMultibrot.GaloisMeasure
@[expose] public section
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
namespace GeneralMultibrot.ActualPrimitiveRegularFactorLift
variable {E X:Type}[TopologicalSpace E][TopologicalSpace X][LocallyPathConnectedSpace X]
variable {P:E→X}(hp:IsCoveringMap P){x₀:X}{m:ℕ}
variable (u:Fin (m+1)≃↥(P ⁻¹' {x₀}))
variable {Z:Type*}[TopologicalSpace Z]
variable (f:C(Z,E))(z₀:Z)

structure FiberLiftFamily where
  maps : (factor u ⁻¹' {f z₀})→C(Z,↥(Regular u))
  at_mid : ∀ e,maps e z₀=e.val
  factor_eq : ∀ e t,factor u (maps e t)=f t
  eval_bij : ∀ t,Function.Bijective (fun e:factor u ⁻¹' {f z₀} =>
      (⟨maps e t,factor_eq e t⟩:↥(factor u ⁻¹' {f t})))

variable [LocallyPathConnectedSpace Z][ContractibleSpace Z][PreconnectedSpace Z]
include hp in
theorem exists_fiber_lift_family : Nonempty (FiberLiftFamily u f z₀) := by
  obtain ⟨L,hL0,hL,hBij⟩ := actual_entire_factor_lift_family hp u f z₀
  exact ⟨⟨L,hL0,hL,hBij⟩⟩
end GeneralMultibrot.ActualPrimitiveRegularFactorLift

namespace GeneralMultibrot.ActualPrimitivePreparedPrefixLift
set_option maxHeartbeats 4000000
set_option Elab.async false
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

include Q in
theorem actual_target_lpc : LocallyPathConnectedSpace X₀ :=
  (Q.O.openU.sdiff ((Set.finite_Icc 1 N₀).image (criticalOrbit d c)).isClosed).locallyPathConnectedSpace

#check FiberLiftFamily
#check prefixMap
#check exists_fiber_lift_family
/-- All actual simultaneous genuine Galois prefix lifts, in the
same exact measured Prepared source atlas. -/
theorem actual_prepared_prefix_lifts_family {s:ℕ} (u:Fin (s+1)≃↥((regularProjection (d:=d) c (τ*p) U) ⁻¹' {commonPoint (τ:=τ) O})) (ℓ:Leaf) :
    Nonempty (FiberLiftFamily (P:=π₀) u (prefixMap Q ℓ) (mid Q ℓ)) :=by
  have hXo:IsOpen X₀:=Q.O.openU.sdiff ((Set.finite_Icc 1 N₀).image (criticalOrbit d c)).isClosed
  letI:LocallyPathConnectedSpace X₀:=actual_target_lpc Q
  letI:LocallyPathConnectedSpace (Ioo (0:ℝ) (stop Q ℓ)):=(convex_Ioo _ _).locallyPathConnectedSpace
  letI:ContractibleSpace (Ioo (0:ℝ) (stop Q ℓ)):=(convex_Ioo _ _).contractibleSpace ⟨(mid Q ℓ).val,(mid Q ℓ).property⟩
  letI:PreconnectedSpace (Ioo (0:ℝ) (stop Q ℓ)):=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  exact exists_fiber_lift_family (P:=π₀) hp₀ u (prefixMap Q ℓ) (mid Q ℓ)

#check actual_prepared_prefix_lifts_family
end GeneralMultibrot.ActualPrimitivePreparedPrefixLift
