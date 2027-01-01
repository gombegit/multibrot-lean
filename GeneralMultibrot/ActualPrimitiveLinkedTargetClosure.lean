/- Actual near-class closure uses the broader marked disk V
as in the quadratic chart route. The same marked path class then
transfers to the literal admissible critical return disk E. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedAdmissibleClosure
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
open GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
open GeneralMultibrot.ActualPrimitiveLinkedClosureContinuation
namespace GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_admissible_target_avoids_marks {d p:ℕ}{c:ℂ}(D:AdmissibleSource d p c):
    ∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉D.V:=by
  intro i hi H
  exact disjoint_left.1 (D.phase i.val hi i.isLt) ⟨0,D.zero,rfl⟩ H

/-- Transfer any literal V-path to the actual inner critical
preimage disk using its genuine endpoints. -/
theorem actual_admissible_target_link_to_source {d p:ℕ}(hd:2≤d){a c:ℂ}
    (D:AdmissibleSource d p c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    (hVc:ℂ≃ₜ↥D.V)(hEnd:criticalOrbit d c p∈D.E)
    (hLink:Linked d p c D.V a):Linked d p c D.E a:=by
  have hpE:=((actual_admissible_source_disk hd D hE hVb hVf).2.2.1).isPathConnected
  obtain ⟨δ,hδ⟩:=hpE.joinedIn 0 D.zero (criticalOrbit d c p) hEnd
  let η:C(unitInterval,ℂ):=⟨δ,δ.continuous⟩
  have hηE:range η⊆D.E:=by
    rintro _ ⟨u,rfl⟩
    exact hδ u
  have hηV:range η⊆D.V:=hηE.trans D.inner
  have hAvoid:=actual_admissible_target_avoids_marks D
  have hCfg:=actual_admissible_config_of_end D hEnd
  have hη:(c,η)∈MarkedPaths d p:=by
    refine ⟨hCfg,δ.source,δ.target,?_⟩
    intro u i hi he
    exact hAvoid i hi (he ▸ hηV (mem_range_self u))
  obtain ⟨γ,hγV,hγ⟩:=hLink
  exact ⟨η,hηE,hγ.trans (actual_disk_paths_joined hVc hAvoid hγ.target_mem hη hγV hηV)⟩

/-- A fixed normalized target gives open moving incidence without
needing continuity of the varying inverse-component boundary. -/
theorem actual_scaled_target_incidence_open {T:Set ℂ}(A:↥T→ℂ)(hA:Continuous A)
    (Q:Set ℂ)(hQ:IsOpen Q):
    IsOpen {q:↥T × ℂ|A q.1*q.2∈Q}:=
  hQ.preimage ((hA.comp continuous_fst).mul continuous_snd)

/-- At the boundary of the SAME-center linked open parameter class
in an actual admissible chart family, the corrected virtual cycle
still carries that center label in EVERY open neighborhood. -/
theorem actual_target_closure_corrected_all_neighborhood_link
    {d p:ℕ}(hd:2≤d)(hp:0<p)
    {T:Set ℂ}(D:∀x:↥T,AdmissibleSource d p x)
    (hVGraph:IsOpen {q:↥T × ℂ|q.2∈(D q.1).V})
    (hE:∀x,(D x).E=connectedComponentIn (((criticalIter d x)^[p])⁻¹'(D x).V) 0)
    (hVb:∀x,IsBounded (D x).V)(hVf:∀x,IsPreconnected (D x).Vᶜ)
    (hVc:∀x,ℂ≃ₜ↥(D x).V)(hVp:∀x,IsPathConnected (D x).V)
    (hEnd:∀x,criticalOrbit d x p∈(D x).E)
    (a:ℂ)(OO:Set (↥T))(hOO:∀x∈OO,Linked d p x (D x).V a)
    (x:↥T)(hx:x∈closure OO){Z:ℂ}{K:Set ℂ}{b e:ℝ}
    (C:ActualCycle d p x (D x) Z K b e)(h0:0∈K)
    (hAE:(fun z:ℂ=>Z*z) ''K⊆(D x).E):
    ∀V:Set ℂ,IsOpen V→(fun z:ℂ=>Z*z) ''K⊆V→Linked d p x V a:=by
  have hLinkV:=actual_linked_of_closure_open_disk_family (fun y=>(D y).V) hVGraph
    (fun y=>(D y).openV) hVp (fun y=>⟨hVc y⟩)
    (fun y=>(D y).inner (D y).zero) (fun y=>(D y).inner (hEnd y))
    (fun y=>actual_admissible_target_avoids_marks (D y))
    (fun y=>actual_admissible_config_of_end (D y) (hEnd y)) a OO hOO x hx
  have hLinkE:=actual_admissible_target_link_to_source hd (D x) (hE x) (hVb x)
    (hVf x) (hVc x) (hEnd x) hLinkV
  exact actual_virtual_cycle_linked_every_neighborhood hd hp (D x) (hE x) (hVb x) (hVf x)
    C h0 hAE hLinkE

end GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
