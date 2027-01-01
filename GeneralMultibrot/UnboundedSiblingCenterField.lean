/- Exact dynamical center field from the genuine parameter-side chart. -/
module
public import GeneralMultibrot.UnboundedSiblingPhysicalTail
public import GeneralMultibrot.UnboundedSibling21Items
@[expose] public section
noncomputable section
open Set Complex Function
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Disks)
open ParamRays (Full)
open ActualSibling19 (Sb)
open SibP (Tq)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1200000

theorem center_field_from_chart {X:Full C Λ}{D:Disks X.sat}(W:Sb X D)
    {c:ℂ}(A:HyperbolicMultiplierChart Deg.d (X.n*W.q) c){B:ℝ}
    (hLoc:∃ v τ:ℂ,Tq W.q v τ∧‖τ‖≤B∧A.ψ 0=X.Y.ψ (exp v)):
    ∃ v τ:ℂ,Tq W.toRec.q v τ∧‖τ‖≤B∧W.toRec.comp.u W.toRec.q v=0 := by
  obtain ⟨v,τ,hq,hτ,hc⟩:=hLoc
  refine ⟨v,τ,hq,hτ,?_⟩
  rw [SibP.Rec.comp_u]
  change orbitPoint Deg.d (X.Y.ψ (exp v)) 0 (X.n*W.q)=0
  rw [←hc,A.ψ_zero]
  exact A.center_exact.periodic.2
end GeneralMultibrot.ActualSibling21
