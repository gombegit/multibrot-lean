/- Source-only definitional identification with the exact actual frame.
   Same fine island label, same enlarged midpoint and actual
   Arch/Rim, hence no independent topological geometry. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2800000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
local notation "O₀"=>Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O₀
local notation "π₀"=>π (τ:=τ) O₀
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "baseX"=>commonPoint (τ:=τ) O₀
variable {n:ℕ}(u:Fin (n+1)≃↥(Sheet (τ:=τ) Q.O.outer))
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=n) u
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=n) u)
local notation "J₀"=>Island (G:=g₀) D₀
variable [LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]
variable (W:FrameData Q.O.outer hd u)
local notation "r₀"=>fun j:Fin p=>Q.r (some j)
local notation "R₀"=>fun j:Fin p=>(Q.r (some j)+Q.L.k (some j))/2

theorem hr_midpoint (j:Fin p):0<r₀ j∧r₀ j<R₀ j:=by
  have h:Q.r (some j)<Q.L.k (some j):=
    (Q.hr (some j)).2.trans (half_lt_self (Q.L.pos (some j)))
  exact ⟨Q.hrPos j,by linarith⟩
theorem hR_midpoint (j:Fin p):R₀ j<Q.L.k (some j):=by
  have h:Q.r (some j)<Q.L.k (some j):=
    (Q.hr (some j)).2.trans (half_lt_self (Q.L.pos (some j)))
  linarith

/-- Exact same actual frame fine arch, by definitional equality
of all domains, with proof irrelevance for the construction fields. -/
theorem fineArch_eq_actualFrameArch:
    fineArch Q Ex W.projCover (islands_fin O₀ hd u)=
      actualArch O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
        Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W:=rfl

/-- Translation of the actual proper-end enlarged label to the fine
label used by the actual frame. It maps back to precisely that
same connected region and does not require its global injection. -/
def frameIslandEquiv:J₀≃Island (G:=g₀) B₀:=
  exactIslandEquiv D₀ B₀ (same_mark_closure Q) (same_mark_reflect Q Ex W.projCover)
    (same_mark_disjoint Q) (same_mark_meets Q Ex W.projCover)

theorem actual_frame_enlarged_region (I:J₀):
    (frameIslandEquiv Q Ex u W I).2.val=bigIsland D₀ B₀ I:=rfl

end GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
