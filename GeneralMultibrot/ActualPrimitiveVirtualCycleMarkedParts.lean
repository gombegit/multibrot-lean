/- Exact original linked-source marking for a genuine near-class virtual
cycle: derives all target-core, actual correction, phase-index, compact
partition and all-neighborhood Linked hypotheses from the actual cycle.
The supplied source is the true defining center's physical phase core
partition (not a symbolic center). -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedMarkedTower
public import GeneralMultibrot.ActualPrimitivePseudoPartTower
public import GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
open Set Filter Topology Complex
open Function hiding extend
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveVirtualCoreLinkage
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveLinkedMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoPartTower
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower GeneralMultibrot.ActualPrimitiveCoherentRootStep
namespace GeneralMultibrot.ActualPrimitiveVirtualCycleMarkedParts
set_option autoImplicit false
set_option maxHeartbeats 4300000

theorem actual_virtual_cycle_marked_parts {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p){a c Z:ℂ}
    (ha:criticalOrbit d a p=0)
    (D:AdmissibleSource d p c)
    (hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:Bornology.IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    {K:Set ℂ}{b e:ℝ}(T:ActualCycle d p c D Z K b e)(h0:0∈K)
    (hAE:(fun z:ℂ=>Z*z) ''K⊆D.E)(hLink:Linked d p c D.E a)
    (he0:0≤e)(he1:e<1)
    (C:Fin p→Set ℂ)
    (hCc:∀i,IsCompact (C i))(hCcon:∀i,IsPreconnected (C i))
    (hCf:∀i,IsPreconnected (C i)ᶜ)(hCn:∀i,(C i).Nontrivial)
    (hCd:Pairwise (Disjoint on C))(hCa:∀i:Fin p,criticalOrbit d a i.val∈C i)
    (hForward:MapsTo (criticalIter d a) (⋃i,C i) (⋃i,C i))
    (P:PartTower (criticalIter d a) (⋃i,C i)):
    let F:=criticalIter d c∘T.φ
    let A:=(fun z:ℂ=>Z*z) ''K
    let L:=fun i:Fin p=>F^[i.val] '' A
    ∃Q:PartTower F (⋃i,L i),
    ∃M:MarkedParts (criticalIter d a) F (⋃i,C i) (⋃i,L i) P Q,
      (∀i,EndTo (C i) (L i) (M.h 0))∧
      ∃S:Tower d (criticalIter d a) F (⋃i,C i)ᶜ (⋃i,L i)ᶜ,
      (∀t z,z∈lev (criticalIter d a) (⋃i,C i) t→M.h t z=extend (S.H t) z)∧
      (∀t z,z∈lev F (⋃i,L i) t→M.k t z=extend (S.H t).symm z):=by
  let F:=criticalIter d c∘T.φ
  let A:=(fun z:ℂ=>Z*z) ''K
  let L:=fun i:Fin p=>F^[i.val] '' A
  have hp0:0<p:=by omega
  have hA0:(0:ℂ)∈A:=⟨0,h0,by simp⟩
  obtain ⟨N⟩:=actual_pseudo_cycle_mark_data hd hp T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val) (fun i=>T.phaseFull i.val i.isLt)
    (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j h=>T.phaseDisjoint i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne h))
    T.returnEq T.complete
  obtain ⟨Q,hQ⟩:=actual_pseudo_cycle_part_tower hd N T.fix
  obtain ⟨hEq,hMarks,hRet,hCfg⟩:=actual_virtual_cycle_original_marks hp0 D T h0
  have hL:=actual_virtual_cycle_linked_every_neighborhood hd hp0 D hE hVb hVf T h0 hAE hLink
  have hLink':∀V:Set ℂ,IsOpen V→L ⟨0,hp0⟩⊆V→Linked d p c V a:=by
    intro V hV hSub
    have hEqL:L ⟨0,hp0⟩=A:=by simp[L]
    rw[hEqL] at hSub
    exact hL V hV hSub
  have hRet':criticalOrbit d c p∈L ⟨0,hp0⟩:=by
    have hEqL:L ⟨0,hp0⟩=A:=by simp[L]
    rw[hEqL]
    exact hRet
  have hFix:∀i:Fin p,T.Q (criticalOrbit d c i.val)=0:=by
    intro i
    by_cases hi:i.val=0
    · have heq:=T.eq 0
      rw[T.fix,zero_add] at heq
      simpa[criticalOrbit,hi] using heq.symm
    · have hOff:criticalOrbit d c i.val∉T.C:=by
        intro h
        have hIm:criticalOrbit d c i.val∈((criticalIter d c)^[i.val]) ''D.E:=
          ⟨0,D.zero,rfl⟩
        exact disjoint_left.1 (D.phase i.val (Nat.pos_of_ne_zero hi) i.isLt) hIm (D.inner (T.source h))
      have heq:=T.eq (criticalOrbit d c i.val)
      rw[T.off _ hOff] at heq
      exact (add_left_cancel (show criticalOrbit d c i.val+0=criticalOrbit d c i.val+T.Q (criticalOrbit d c i.val) by simpa using heq)).symm
  have hLip:∀z w:ℂ,‖T.Q z-T.Q w‖≤e*‖z-w‖:=by
    intro z w
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s:=(univ:Set ℂ)) (𝕜:=ℝ)
      (fun x _=>T.smooth.differentiable (by norm_num) x) (fun x _=>T.derivative x)
      convex_univ (mem_univ w) (mem_univ z)
  have hFproper:IsProperMap (criticalIter d a):=by
    change IsProperMap (criticalIter d a∘(Homeomorph.refl ℂ))
    exact actual_pseudo_proper_for_parts hd a (Homeomorph.refl ℂ)
  have hGproper:IsProperMap F:=actual_pseudo_proper_for_parts hd c T.φ
  have hFwd:MapsTo F (⋃i,L i) (⋃i,L i):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    have he:F ''L i=L (next i):=N.map i
    exact mem_iUnion.2 ⟨next i,he▸mem_image_of_mem F hi⟩
  obtain ⟨M,hM,S,hS,hS'⟩:=actual_linked_marked_tower (by omega:0<d) hp0 ha C L
    hCc N.compact hCcon N.connected hCf N.full hCn N.nontriv hCd (fun _ _ h=>N.disjoint h)
    hCa (fun i=>hMarks i.val i.isLt) hRet' hLink' T.φ (fun z ζ h=>T.equiv ζ z h)
    T.smooth.continuous T.eq he0 he1 hLip hFix hFproper hGproper hForward hFwd P Q
  exact ⟨Q,M,hM,S,hS,hS'⟩
end GeneralMultibrot.ActualPrimitiveVirtualCycleMarkedParts
