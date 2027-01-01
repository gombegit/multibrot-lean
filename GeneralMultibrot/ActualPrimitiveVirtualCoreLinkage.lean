/- Any open neighborhood of the actual virtual compact core carries
the literal same already linked center path. This uses a genuine
path through the open component containing the virtual continuum;
no local connectivity of that continuum and no original filled-set
connectedness is required. -/
module
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
public import GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveLinkedPaths
namespace GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
set_option maxHeartbeats 2700000

theorem actual_virtual_cycle_linked_every_neighborhood {d p:ℕ}(hd:2≤d)(hp:0<p){c Z a:ℂ}
    (D:AdmissibleSource d p c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:Bornology.IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    {K:Set ℂ}{b e:ℝ}(T:ActualCycle d p c D Z K b e)(h0:0∈K)
    (hAE:(fun z:ℂ=>Z*z) ''K⊆D.E)
    (hLink:Linked d p c D.E a):
    ∀V:Set ℂ,IsOpen V→(fun z:ℂ=>Z*z) ''K⊆V→Linked d p c V a:=by
  let A:=(fun z:ℂ=>Z*z) ''K
  have hA0:(0:ℂ)∈A:=⟨0,h0,by simp⟩
  obtain ⟨_,_,hEnd,hConfig⟩:=actual_virtual_cycle_original_marks hp D T h0
  have hEndA:criticalOrbit d c p∈A:=hEnd
  have hAcp:IsPreconnected A:=by simpa only[iterate_zero,image_id] using T.phaseConnected 0
  obtain ⟨_,_,_,⟨E⟩⟩:=actual_admissible_source_disk hd D hE hVb hVf
  have hAvoid:∀ i:Fin p, 0 < i.val → criticalOrbit d c i.val∉D.E:=by
    intro i hi hz
    exact disjoint_left.1 (D.phase i.val hi i.isLt) ⟨0,D.zero,rfl⟩ (D.inner hz)
  obtain ⟨γ,hγE,hJ⟩:=hLink
  intro V hVo hAV
  let W:=connectedComponentIn (V∩D.E) 0
  have hWo:IsOpen W:=(hVo.inter D.openE).connectedComponentIn
  have hAW:A⊆W:=hAcp.subset_connectedComponentIn hA0 (subset_inter hAV hAE)
  have hWc:IsConnected W:=⟨⟨0,hAW hA0⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨τ,hτ⟩:=(hWo.isConnected_iff_isPathConnected.1 hWc).joinedIn 0 (hAW hA0)
    (criticalOrbit d c p) (hAW hEndA)
  let η:C(unitInterval,ℂ):=⟨τ,τ.continuous⟩
  have hηsub:range η⊆W:=by rintro _ ⟨t,rfl⟩;exact hτ t
  have hWV:W⊆V:=(connectedComponentIn_subset _ _).trans inter_subset_left
  have hWE:W⊆D.E:=(connectedComponentIn_subset _ _).trans inter_subset_right
  have hηE:range η⊆D.E:=hηsub.trans hWE
  have hηMem:(c,η)∈MarkedPaths d p:=by
    refine ⟨hConfig,τ.source,τ.target,?_⟩
    intro t i hi he
    exact hAvoid i hi (he▸hηE (mem_range_self t))
  exact ⟨η,hηsub.trans hWV,hJ.trans (actual_disk_paths_joined E hAvoid hJ.target_mem hηMem hγE hηE)⟩

end GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
