/- Closure continuation for literal actual admissible returns,
then exact corrected virtual core in every neighborhood. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
public import GeneralMultibrot.ActualPrimitiveLinkedClosureContinuation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
open GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
open GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
open GeneralMultibrot.ActualPrimitiveLinkedClosureContinuation
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveLinkedAdmissibleClosure
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_admissible_family_linked_from_closure {d p:ℕ}(hd:2≤d)
    {T:Set ℂ}(D:∀x:↥T,AdmissibleSource d p x)
    (hVGraph:IsOpen {q:↥T × ℂ|q.2∈(D q.1).V})
    (hE:∀x,(D x).E=connectedComponentIn (((criticalIter d x)^[p])⁻¹'(D x).V) 0)
    (hVb:∀x,IsBounded (D x).V)(hVf:∀x,IsPreconnected (D x).Vᶜ)
    (hEnd:∀x,criticalOrbit d x p∈(D x).E)
    (a:ℂ)(OO:Set (↥T))(hOO:∀x∈OO,Linked d p x (D x).E a)
    (x:↥T)(hx:x∈closure OO):Linked d p x (D x).E a:=by
  let O:Set (↥T × ℂ):={q|((criticalIter d q.1)^[p]) q.2∈(D q.1).V}
  have hF:Continuous (fun q:↥T × ℂ=>((criticalIter d q.1)^[p]) q.2):=
    (continuous_orbitPoint_joint d p).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hO:IsOpen O:=hVGraph.preimage (continuous_fst.prodMk hF)
  have hGraph:IsOpen {q:↥T × ℂ|q.2∈(D q.1).E}:=
    actual_component_incidence_open O hO (fun x=>(D x).E) hE
  have hPath(x:↥T):IsPathConnected (D x).E:=
    ((actual_admissible_source_disk hd (D x) (hE x) (hVb x) (hVf x)).2.2.1).isPathConnected
  have hChart(x:↥T):Nonempty (ℂ≃ₜ↥(D x).E):=
    (actual_admissible_source_disk hd (D x) (hE x) (hVb x) (hVf x)).2.2.2
  have hCfg(x:↥T):Config d p x:=actual_admissible_config_of_end (D x) (hEnd x)
  exact actual_linked_of_closure_open_disk_family (fun y=>(D y).E) hGraph
    (fun y=>(D y).openE) hPath hChart (fun y=>(D y).zero) hEnd
    (fun y i hi=>admissible_intermediate_avoid (D y) i.val hi i.isLt) hCfg a OO hOO x hx

/-- Same defining label for all neighborhoods of the corrected core
at a closure sample of actual admissible returns. -/
theorem actual_admissible_family_closure_corrected_all_neighborhood_link
    {d p:ℕ}(hd:2≤d)(hp:0<p)
    {T:Set ℂ}(D:∀x:↥T,AdmissibleSource d p x)
    (hVGraph:IsOpen {q:↥T × ℂ|q.2∈(D q.1).V})
    (hE:∀x,(D x).E=connectedComponentIn (((criticalIter d x)^[p])⁻¹'(D x).V) 0)
    (hVb:∀x,IsBounded (D x).V)(hVf:∀x,IsPreconnected (D x).Vᶜ)
    (hEnd:∀x,criticalOrbit d x p∈(D x).E)
    (a:ℂ)(OO:Set (↥T))(hOO:∀x∈OO,Linked d p x (D x).E a)
    (x:↥T)(hx:x∈closure OO){Z:ℂ}{K:Set ℂ}{b e:ℝ}
    (C:ActualCycle d p x (D x) Z K b e)(h0:0∈K)
    (hAE:(fun z:ℂ=>Z*z) ''K⊆(D x).E):
    ∀V:Set ℂ,IsOpen V→(fun z:ℂ=>Z*z) ''K⊆V→Linked d p x V a:=by
  have hLink:=actual_admissible_family_linked_from_closure hd D hVGraph hE hVb hVf hEnd a OO hOO x hx
  exact actual_virtual_cycle_linked_every_neighborhood hd hp (D x) (hE x) (hVb x) (hVf x)
    C h0 hAE hLink
end GeneralMultibrot.ActualPrimitiveLinkedAdmissibleClosure
