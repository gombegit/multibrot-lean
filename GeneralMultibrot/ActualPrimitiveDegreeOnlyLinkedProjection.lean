/- Source-only actual corrected near-class marked transfer. The
primitive linked center is the genuine center with its real phase
closures; all its finite compact partitions are constructed by the
checked Fatou-component census, never assumed. The actual linked
marked tower is built on the literal corrected map. -/
module
public import GeneralMultibrot.ActualPrimitiveVirtualCycleMarkedParts
public import GeneralMultibrot.CenterPrimitiveKahnSource
public import GeneralMultibrot.CenterPrimitiveLevelExterior
public import GeneralMultibrot.CenterPrimitiveEdgeDynamics
public import GeneralMultibrot.FiniteLeafRemainder
public import GeneralMultibrot.LittleReturnGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric
open Function hiding extend
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveLinkedMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoPartTower
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower GeneralMultibrot.ActualPrimitiveCoherentRootStep
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelDynamics
open GeneralMultibrot.CenterPrimitivePreimageDisjoint GeneralMultibrot.CenterPrimitiveLevelExterior
open GeneralMultibrot.CenterPrimitiveEdgeDynamics GeneralMultibrot.FiniteLeafRemainder
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection
set_option autoImplicit false
set_option maxHeartbeats 6500000

/-- A linked parameter starts at the genuine exact-period center,
by the source marked-path configuration itself. -/
theorem actual_linked_exact_center {d p:ℕ}{a c:ℂ}{V:Set ℂ}(hp:0<p)(hL:Linked d p c V a):
    IsCenter d a p:=by
  obtain ⟨γ,hγ,hJoin⟩:=hL
  have hSource:(a,ContinuousMap.const unitInterval (0:ℂ))∈MarkedPaths d p:=hJoin.source_mem
  have hConfig:Config d p a:=hSource.1
  have hRet:criticalOrbit d a p=0:=by simpa using hSource.2.2.1.symm
  have hPer:Function.IsPeriodicPt (criticalIter d a) p (0:ℂ):=hRet
  have hmPos:=hPer.minimalPeriod_pos hp
  have hmLe:=hPer.minimalPeriod_le hp
  refine ⟨hp,le_antisymm hmLe ?_⟩
  by_contra! hmLt
  let m:=Function.minimalPeriod (criticalIter d a) (0:ℂ)
  have hNe:(⟨m,hmLt⟩:Fin p)≠⟨0,hp⟩:=fun h=>ne_of_gt hmPos (congrArg Fin.val h)
  apply hConfig.1 _ _ hNe
  change criticalOrbit d a m=criticalOrbit d a 0
  simpa only [criticalOrbit,iterate_zero,id_eq] using
    (Function.iterate_minimalPeriod (f:=criticalIter d a) (x:=(0:ℂ)))

/-- Every actual center level is enumerated via the true finite
pre-Fatou component census. Compact/full/nontrivial geometry and
pairwise disjointness are derived; old labels retain their literal
closed component. This avoids postulating any compact phase
partition to build the linked transfer. -/
theorem actual_center_closed_part_tower {d p:ℕ}{a:ℂ}(hd:2≤d)(hc:IsCenter d a p)
    (M:MarkedCoordinates d p a)
    (hDisj:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d a i)) (closure (U d a j))):
    ∃P:PartTower (criticalIter d a) (phaseDisks d p a),
      ∀t i,∃V∈prePhases d p a t,(P.P t).E i=closure V∧
        ∃e:ℂ≃ₜℂ,e '' closedBall 0 1=(P.P t).E i:=by
  have hEnum(t:ℕ):∃n:ℕ,Nonempty (Fin n≃↥(prePhases d p a t)):=by
    letI:Finite ↥(prePhases d p a t):=(prePhases_finite hd hc M t).to_subtype
    letI:Fintype ↥(prePhases d p a t):=Fintype.ofFinite _
    exact ⟨Fintype.card _,⟨(Fintype.equivFin _).symm⟩⟩
  choose n he using hEnum
  let e(t:ℕ):Fin (n t)≃↥(prePhases d p a t):=Classical.choice (he t)
  have hChart(t:ℕ)(i:Fin (n t)):∃E:ℂ≃ₜℂ,E '' closedBall 0 1=closure (e t i).val:=by
    obtain ⟨E,_,hE,_⟩:=actual_all_fatou_ambient hd hc M (e t i).property.1
    exact ⟨E,hE⟩
  choose C hC using hChart
  let P₀(t:ℕ):Parts (core (criticalIter d a) (phaseDisks d p a) t):=by
    refine {
      n:=n t
      E:=fun i=>closure (e t i).val
      compact:=fun i=>by rw[←hC t i];exact (physical_closedDisk_full_piece (C t i)).1
      connected:=fun i=>by rw[←hC t i];exact (physical_closedDisk_full_piece (C t i)).2.1
      full:=fun i=>by rw[←hC t i];exact (physical_closedDisk_full_piece (C t i)).2.2
      nontriv:=?_
      disj:=?_
      whole:=?_ }
    · intro i
      rw[←hC t i]
      refine ⟨C t i 0,mem_image_of_mem _ (by simp),C t i 1,mem_image_of_mem _ (by simp),?_⟩
      exact fun h=>zero_ne_one ((C t i).injective h)
    · intro i j hij
      exact prephase_closures_pairwise hd hc M hDisj t (e t i).property (e t j).property
        (fun h=>hij ((e t).injective (Subtype.ext h)))
    · rw[core,←preDiskUnion_eq hd hc M]
      ext z
      constructor
      · intro hz
        obtain ⟨V,hV,hz⟩:=mem_iUnion₂.1 hz
        let i:Fin (n t):=(e t).symm ⟨V,hV⟩
        refine ⟨i.val,i.isLt,?_⟩
        change z∈closure (e t i).val
        rw[show e t i=⟨V,hV⟩ from (e t).apply_symm_apply _]
        exact hz
      · rintro ⟨i,hi,hz⟩
        exact mem_iUnion₂.2 ⟨(e t ⟨i,hi⟩).val,(e t ⟨i,hi⟩).property,hz⟩
  let old(t:ℕ)(i:Fin (n t)):Fin (n (t+1)):=
    (e (t+1)).symm ⟨(e t i).val,prephases_mono hd hc M t 1 (e t i).property⟩
  let P:PartTower (criticalIter d a) (phaseDisks d p a):=by
    refine ⟨P₀,old,?_⟩
    intro t i
    change closure (e (t+1) (old t i)).val=closure (e t i).val
    unfold old
    rw[(e (t+1)).apply_symm_apply]
  refine ⟨P,fun t i=>?_⟩
  exact ⟨(e t i).val,(e t i).property,rfl,C t i,hC t i⟩

/-- On the genuine primitive little return of a linked center,
full little-phase disjointness gives exactly the primitive Fatou
closure hypothesis needed by the Kahn model. No separate
combinatorial definition of primitive is substituted. -/
theorem actual_primitive_center_phase_disjoint_from_return {d p:ℕ}{a:ℂ}
    (hd:2≤d)(hc:IsCenter d a p)(R:LittleReturn d a p)
    (h0:(0:ℂ)∈littleFill R)
    (hPrim:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint
      ((criticalIter d a)^[i] ''littleFill R) ((criticalIter d a)^[j] ''littleFill R)):
    ∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d a i)) (closure (U d a j)):=by
  obtain ⟨M⟩:=actual_marked_coordinates hd hc
  have hBase:closure (U d a 0)⊆littleFill R:=by
    apply closure_minimal _ (littleFill_isCompact R).isClosed
    exact fatouComponent_subset_littleFill hd R h0 (zInt hd hc 0)
  have hImg(i:ℕ):(criticalIter d a)^[i] ''closure (U d a 0)=closure (U d a i):=by
    induction i with
    |zero=>simp
    |succ i ih=>
      rw[iterate_succ',image_comp,ih,VclImage hd hc M]
  intro i hi j hj hij
  exact (hPrim i hi j hj hij).mono
    (hImg i ▸ image_mono hBase) (hImg j ▸ image_mono hBase)

/-- Link the exact source partitions of the primitive center to the
actual corrected cycle, using its already supplied all-neighborhood
Linked property. The center's true Kahn model is returned as well,
and no compact phase partition is an input. Only the primitive
disjointness of the linked center is still an input: Linked alone
asserts a center, not primitiveness. -/
theorem actual_corrected_linked_kahn_tower {d p:ℕ}[NeZero p](hd:2≤d)(hp:2≤p){a c Z:ℂ}
    (D:AdmissibleSource d p c){K:Set ℂ}{b ε:ℝ}(T:ActualCycle d p c D Z K b ε)
    (hA0:(0:ℂ)∈(fun z:ℂ=>Z*z) ''K)
    (hLink:∀W:Set ℂ,IsOpen W→(fun z:ℂ=>Z*z) ''K⊆W→Linked d p c W a)
    (he0:0≤ε)(he1:ε<1)
    (hDisj:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d a i)) (closure (U d a j))):
    let F:=criticalIter d c∘T.φ
    let A:=(fun z:ℂ=>Z*z) ''K
    let L:=fun i:Fin p=>F^[i.val] '' A
    ∃hc:IsCenter d a p,∃MC:MarkedCoordinates d p a,
    ∃P:PartTower (criticalIter d a) (phaseDisks d p a),
      (∀t i,∃V∈prePhases d p a t,(P.P t).E i=closure V∧
        ∃e:ℂ≃ₜℂ,e '' closedBall 0 1=(P.P t).E i)∧
      Nonempty (Kahn (centerSys hd hc MC hDisj hp))∧
      ∃Q:PartTower F (⋃i,L i),
      (∀i:Fin p,∃! j:Fin (Q.P 0).n,(Q.P 0).E j=L i)∧
      ∃MH:MarkedParts (criticalIter d a) F (phaseDisks d p a) (⋃i,L i) P Q,
        (∀i:Fin p,EndTo (closure (U d a i.val)) (L i) (MH.h 0))∧
        ∃S:Tower d (criticalIter d a) F (phaseDisks d p a)ᶜ (⋃i,L i)ᶜ,
        (∀t z,z∈lev (criticalIter d a) (phaseDisks d p a) t→MH.h t z=extend (S.H t) z)∧
        (∀t z,z∈lev F (⋃i,L i) t→MH.k t z=extend (S.H t).symm z):=by
  let F:=criticalIter d c∘T.φ
  let A:=(fun z:ℂ=>Z*z) ''K
  let L:=fun i:Fin p=>F^[i.val] '' A
  have hp0:0<p:=by omega
  have hc:=actual_linked_exact_center hp0 (hLink univ isOpen_univ (subset_univ _))
  have ha:criticalOrbit d a p=0:=hc.periodic.2
  have hZ:Z≠0:=by
    intro hz
    obtain ⟨x,hx,y,hy,hne⟩:=T.phaseNontrivial 0 hp0
    rw[iterate_zero,image_id] at hx hy
    obtain ⟨u,hu,hux⟩:=hx
    obtain ⟨v,hv,hvy⟩:=hy
    have hx0:x=0:=by simpa [hz] using hux.symm
    have hy0:y=0:=by simpa [hz] using hvy.symm
    exact hne (hx0.trans hy0.symm)
  have h0:(0:ℂ)∈K:=by
    obtain ⟨z,hz,h⟩:=hA0
    have he:z=0:=(mul_eq_zero.mp h).resolve_left hZ
    exact he ▸ hz
  obtain ⟨MC⟩:=actual_marked_coordinates hd hc
  obtain ⟨P,hPC⟩:=actual_center_closed_part_tower hd hc MC hDisj
  let C₀ (i:Fin p):Set ℂ:=closure (U d a i.val)
  have hCc:∀i,IsCompact (C₀ i):=fun i=>Vcompact hd hc MC i.val
  have hCcon:∀i,IsPreconnected (C₀ i):=fun i=>(compU hd hc i.val).conn.closure
  have hCf:∀i,IsPreconnected (C₀ i)ᶜ:=by
    intro i
    obtain ⟨E,_,hE,_⟩:=actual_all_fatou_ambient hd hc MC (compU hd hc i.val)
    rw[show C₀ i=E '' closedBall 0 1 from hE.symm]
    exact (physical_closedDisk_full_piece E).2.2
  have hCn:∀i,(C₀ i).Nontrivial:=by
    intro i
    obtain ⟨E,_,hE,_⟩:=actual_all_fatou_ambient hd hc MC (compU hd hc i.val)
    rw[show C₀ i=E '' closedBall 0 1 from hE.symm]
    exact ⟨E 0,mem_image_of_mem _ (by simp),E 1,mem_image_of_mem _ (by simp),fun h=>zero_ne_one (E.injective h)⟩
  have hCd:Pairwise (Disjoint on C₀):=fun i j h=>hDisj i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne h)
  have hCa:∀i:Fin p,criticalOrbit d a i.val∈C₀ i:=fun i=>zV hd hc i.val
  have hForward:MapsTo (criticalIter d a) (⋃i,C₀ i) (⋃i,C₀ i):=by
    change MapsTo (criticalIter d a) (phaseDisks d p a) (phaseDisks d p a)
    simpa only [iterate_one] using phaseDisks_forward_iterate hd hc MC 1
  obtain ⟨N⟩:=actual_pseudo_cycle_mark_data hd hp T.fix hA0
    (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val) (fun i=>T.phaseFull i.val i.isLt)
    (fun i=>T.phaseNontrivial i.val i.isLt)
    (fun i j h=>T.phaseDisjoint i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne h))
    T.returnEq T.complete
  obtain ⟨Q,hQ⟩:=actual_pseudo_cycle_part_tower hd N T.fix
  obtain ⟨hEq,hMarks,hRet,hCfg⟩:=actual_virtual_cycle_original_marks hp0 D T h0
  have hLink':∀V:Set ℂ,IsOpen V→L ⟨0,hp0⟩⊆V→Linked d p c V a:=by
    intro V hV hSub
    have hEqL:L ⟨0,hp0⟩=A:=by simp[L]
    rw[hEqL] at hSub
    exact hLink V hV hSub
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
  have hLip:∀z w:ℂ,‖T.Q z-T.Q w‖≤ε*‖z-w‖:=by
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
  obtain ⟨M,hM,S,hS,hS'⟩:=actual_linked_marked_tower (by omega:0<d) hp0 ha C₀ L
    hCc N.compact hCcon N.connected hCf N.full hCn N.nontriv hCd (fun _ _ h=>N.disjoint h)
    hCa (fun i=>hMarks i.val i.isLt) hRet' hLink' T.φ (fun z ζ h=>T.equiv ζ z h)
    T.smooth.continuous T.eq he0 he1 hLip hFix hFproper hGproper hForward hFwd P Q
  exact ⟨hc,MC,P,hPC,⟨actual_source_kahn hd hc MC hDisj hp⟩,Q,hQ,M,hM,S,hS,hS'⟩

end GeneralMultibrot.ActualPrimitiveDegreeOnlyLinkedProjection
