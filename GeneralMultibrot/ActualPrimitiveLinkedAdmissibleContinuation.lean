/- The open-disk continuation lemma applied to literal admissible
unicritical returns, including exterior parameters. No corrected
dynamical extension or global MRMT. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
public import GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
public import GeneralMultibrot.LittleCycleDynamics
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
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- A compact path in a component of an open fiber persists in a
product neighborhood. Consequently retaining the component containing
the actual fixed marked point 0 has an OPEN incidence graph, even
if the component function itself has no closed-graph property. -/
theorem actual_component_incidence_open {X:Type*}[TopologicalSpace X]
    (O:Set (X × ℂ))(hO:IsOpen O)
    (E:X→Set ℂ)(hE:∀x,E x=connectedComponentIn {z:ℂ|(x,z)∈O} 0):
    IsOpen {q:X × ℂ|q.2∈E q.1}:=by
  rw[isOpen_iff_mem_nhds]
  rintro ⟨x,z⟩ hz
  let F:Set ℂ:={w|(x,w)∈O}
  have hF:IsOpen F:=hO.preimage (continuous_const.prodMk continuous_id)
  have hzE:z∈connectedComponentIn F 0:=hE x ▸ hz
  have h0F:(0:ℂ)∈F:=connectedComponentIn_nonempty_iff.1 ⟨z,hzE⟩
  have h0E:(0:ℂ)∈connectedComponentIn F 0:=mem_connectedComponentIn h0F
  have hCon:IsConnected (connectedComponentIn F 0):=⟨⟨0,h0E⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨γ,hγ⟩:=(hF.connectedComponentIn.isConnected_iff_isPathConnected.1 hCon).joinedIn 0 h0E z hzE
  let K:=range γ
  have hKc:IsCompact K:=isCompact_range γ.continuous
  have hKp:IsPreconnected K:=isPreconnected_range γ.continuous
  have hSub:({x}:Set X)×ˢK⊆O:=by
    rintro ⟨s,w⟩ ⟨hs,hw⟩
    have he:s=x:=mem_singleton_iff.1 hs
    subst s
    obtain ⟨u,rfl⟩:=hw
    exact connectedComponentIn_subset F 0 (hγ u)
  obtain ⟨A,B,hA,hB,hxA,hKB,hAB⟩:=generalized_tube_lemma
    (isCompact_singleton (x:=x)) hKc hO hSub
  have h0K:(0:ℂ)∈K:=⟨0,γ.source⟩
  have hzK:z∈K:=⟨1,γ.target⟩
  let R:=connectedComponentIn B 0
  have hRo:IsOpen R:=hB.connectedComponentIn
  have hKR:K⊆R:=hKp.subset_connectedComponentIn h0K hKB
  have hzR:z∈R:=hKR hzK
  have h0R:(0:ℂ)∈R:=hKR h0K
  refine mem_of_superset ((hA.prod hRo).mem_nhds (show (x,z)∈A ×ˢ R from ⟨hxA (mem_singleton x),hzR⟩)) ?_
  rintro ⟨s,w⟩ ⟨hs,hw⟩
  change w∈E s
  rw[hE]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn h0R
    (fun v hv=>hAB (show (s,v)∈A ×ˢ B from ⟨hs,connectedComponentIn_subset _ _ hv⟩)) hw

theorem admissible_intermediate_avoid {d p:ℕ}{c:ℂ}(D:AdmissibleSource d p c):
    ∀i:ℕ,0 < i → i < p → criticalOrbit d c i∉D.E:=by
  intro i hi hip hz
  exact disjoint_left.1 (D.phase i hi hip) ⟨0,D.zero,rfl⟩ (D.inner hz)

/-- Endpoint containment in a phase-separated admissible source
forces the whole finite critical configuration to be distinct. -/
theorem actual_admissible_config_of_end {d p:ℕ}{c:ℂ}
    (D:AdmissibleSource d p c)(hEnd:criticalOrbit d c p∈D.E):Config d p c:=by
  have hSep:∀i j:ℕ,i<j→j<p→criticalOrbit d c i≠criticalOrbit d c j:=by
    intro i j hij hj he
    have hShift:=congrArg ((criticalIter d c)^[p-j]) he
    change (criticalIter d c)^[p-j] ((criticalIter d c)^[i] 0)=
      (criticalIter d c)^[p-j] ((criticalIter d c)^[j] 0) at hShift
    rw[←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel hj.le] at hShift
    have h0:0<p-j+i:=by omega
    have hp':p-j+i<p:=by omega
    change criticalOrbit d c (p-j+i) = criticalOrbit d c p at hShift
    exact admissible_intermediate_avoid D (p-j+i) h0 hp' (hShift.symm ▸ hEnd)
  refine ⟨?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h|h
    · exact hSep i.val j.val h j.isLt
    · exact (hSep j.val i.val h i.isLt).symm
  · intro i hi he
    exact admissible_intermediate_avoid D i.val hi i.isLt (he ▸ hEnd)

/-- A connected family of actual admissible returns is linked to its
actual defining-period center whenever the RETURN TARGET has an open
incidence graph and the real critical-return endpoint remains inside
the literal chosen critical inverse component. No arbitrary Link
premise is needed for such a family. The target family may include
exterior points. -/
theorem actual_admissible_family_linked_from_center {d p:ℕ}(hd:2≤d)
    {T:Set ℂ}(hT:IsPreconnected T)(D:∀x:↥T,AdmissibleSource d p x)
    (hVGraph:IsOpen {q:↥T × ℂ|q.2∈(D q.1).V})
    (hE:∀x,(D x).E=connectedComponentIn (((criticalIter d x)^[p])⁻¹'(D x).V) 0)
    (hVb:∀x,IsBounded (D x).V)(hVf:∀x,IsPreconnected (D x).Vᶜ)
    (hEnd:∀x,criticalOrbit d x p∈(D x).E)
    (x₀:↥T)(hcenter:criticalOrbit d x₀ p=0):
    ∀x:↥T,Linked d p x (D x).E x₀:=by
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
  have hSeedMem:((x₀:ℂ),ContinuousMap.const unitInterval (0:ℂ))∈MarkedPaths d p:=by
    refine ⟨hCfg x₀,rfl,hcenter.symm,?_⟩
    intro t i hi he
    exact admissible_intermediate_avoid (D x₀) i.val hi i.isLt (he ▸ (D x₀).zero)
  have hSeed:Linked d p x₀ (D x₀).E x₀:=by
    refine ⟨ContinuousMap.const unitInterval 0,?_,JoinedIn.refl hSeedMem⟩
    rintro _ ⟨u,rfl⟩
    exact (D x₀).zero
  exact actual_linked_open_disk_family hT (fun x=>(D x).E) hGraph
    (fun x=>(D x).openE) hPath hChart (fun x=>(D x).zero) hEnd
    (fun x i hi=>admissible_intermediate_avoid (D x) i.val hi i.isLt) hCfg x₀ hSeed

/-- Subsequent correction of the selected actual exterior sample
preserves the SAME defining-center link in every neighborhood of
its actual virtual compact central core. -/
theorem actual_admissible_family_corrected_all_neighborhood_link {d p:ℕ}(hd:2≤d)(hp:0<p)
    {T:Set ℂ}(hT:IsPreconnected T)(D:∀x:↥T,AdmissibleSource d p x)
    (hVGraph:IsOpen {q:↥T × ℂ|q.2∈(D q.1).V})
    (hE:∀x,(D x).E=connectedComponentIn (((criticalIter d x)^[p])⁻¹'(D x).V) 0)
    (hVb:∀x,IsBounded (D x).V)(hVf:∀x,IsPreconnected (D x).Vᶜ)
    (hEnd:∀x,criticalOrbit d x p∈(D x).E)
    (x₀:↥T)(hcenter:criticalOrbit d x₀ p=0)(x:↥T){Z:ℂ}{K:Set ℂ}{b e:ℝ}
    (C:ActualCycle d p x (D x) Z K b e)(h0:0∈K)
    (hAE:(fun z:ℂ=>Z*z) ''K⊆(D x).E):
    ∀V:Set ℂ,IsOpen V→(fun z:ℂ=>Z*z) ''K⊆V→Linked d p x V x₀:=by
  have hLink:=actual_admissible_family_linked_from_center hd hT D hVGraph hE hVb hVf hEnd x₀ hcenter x
  exact actual_virtual_cycle_linked_every_neighborhood hd hp (D x) (hE x) (hVb x) (hVf x)
    C h0 hAE hLink

end GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
