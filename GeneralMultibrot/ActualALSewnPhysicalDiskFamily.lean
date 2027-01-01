/- Recovery reconstruction of the entire physical thin inverse disk
family, from literal actual regular coverage, properness and local
analytic inverse at every regular target contour. -/
module
public import GeneralMultibrot.ActualALSewnPhysicalDiskLabels
public import GeneralMultibrot.ActualALSewnProperRegionFullness
public import GeneralMultibrot.PrimitivePhysicalPunctureRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnProperRegionFullness GeneralMultibrot.PrimitivePhysicalPunctureRank
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualPrimitiveClosedSourceArch
open GeneralMultibrot.PrimitiveActualLocalMonodromy GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualMonodromyQA (fiberTransport)
namespace GeneralMultibrot.ActualALSewnPhysicalDiskFamily
set_option maxHeartbeats 3500000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

theorem actual_disk_finite:Finite (Disk D w M):=by
  letI:Finite (Sheet w):=(D.fiberFinite w).to_subtype
  exact Finite.of_surjective (fun x:ZMod p × Sheet w=>dk D w M x.1 x.2)
    (fun I=>by obtain ⟨a,ha⟩:=dk_surj D w M I;exact ⟨(ov D w M I,a),ha⟩)

include D in
theorem actual_region_component_regular_point {V:Set ℂ}(hV:IsOpen V)(hVD:V⊆B.D)
    {z:ℂ}(hz:z∈region A.D V R.G):
    ∃v:source R,v.val∈connectedComponentIn (region A.D V R.G) z:=by
  let U:=connectedComponentIn (region A.D V R.G) z
  have hU:IsOpen U:=(actual_region_open A.Dopen hV R.diff.continuousOn).connectedComponentIn
  have hzU:z∈U:=mem_connectedComponentIn hz
  have hNon:U.Nontrivial:=(Set.nontrivial_iff_ne_singleton hzU).2 (fun h=>not_isOpen_singleton z (h ▸ hU))
  obtain ⟨v,hv,hReg⟩:=(isPreconnected_connectedComponentIn.infinite_of_nontrivial hNon).exists_notMem_finite D.sourcePunctureFinite
  have hv':v∈region A.D V R.G:=connectedComponentIn_subset _ _ hv
  exact ⟨⟨v,hv'.1,hVD hv'.2,fun h=>hReg ⟨hv'.1,h⟩⟩,hv⟩

theorem actual_whole_open_inverse (hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)(i:ZMod p):
    region A.D (M.V i) R.G=⋃I:{I:Disk D w M//ov D w M I=i},openDisk D w M I.val:=by
  let V:=M.V i
  have hVD:V⊆B.D:=subset_closure.trans (hJV i)
  let L:=localRegion R V
  have hL:IsPathConnected L:=by
    let E:↥(V\punctures R)≃ₜ ↥L:=
      {toFun:=fun x=>⟨⟨x.val,hVD x.property.1,x.property.2⟩,x.property.1⟩
       invFun:=fun x=>⟨x.val.val,x.property,x.val.property.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl
       continuous_toFun:=by fun_prop
       continuous_invFun:=by fun_prop}
    have hPath:=actual_full_remove_finite_pathconnected (hJ i).isOpen (hJ i).isConnected (hJ i).isBounded
      (TauCeti.isPreconnected_compl_of_isPreconnected_frontier (hJ i).isOpen (hJ i).isJordanCurve_frontier.isConnected.isPreconnected) D.punctureFinite
    letI:PathConnectedSpace ↥(V\punctures R):=isPathConnected_iff_pathConnectedSpace.1 hPath
    letI:PathConnectedSpace L:=E.pathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  ext z;constructor
  · intro hz
    obtain ⟨v,hv⟩:=actual_region_component_regular_point D (hJ i).isOpen hVD hz
    have hvV:v.val∈region A.D V R.G:=connectedComponentIn_subset _ _ hv
    obtain ⟨γ,hγ⟩:=hL.joinedIn (proj R v) hvV.2 (M.x i:target R) (M.x i).property
    obtain ⟨Γ,hΓ,hΓ0⟩:=D.cover.exists_path_lifts γ.toContinuousMap v γ.source
    have hTop:proj R (Γ 1)=(M.x i:target R):=(congrFun hΓ 1).trans γ.target
    let b:((proj R)⁻¹'{(M.x i:target R)}):=⟨Γ 1,hTop⟩
    let a:Sheet w:=fiberTransport D.cover (M.γ i).symm b
    have hEq:sheetAt D w M i a=Γ 1:=by
      change ((fiberTransport D.cover (M.γ i).symm).symm (fiberTransport D.cover (M.γ i).symm b):source R)=_
      rw[Equiv.symm_apply_apply]
    have hRange:IsPreconnected (range (fun t:unitInterval=>(Γ t).val)):=isPreconnected_range (continuous_subtypeVal.comp Γ.continuous)
    have hVR:range (fun t:unitInterval=>(Γ t).val)⊆region A.D V R.G:=by
      rintro _ ⟨t,rfl⟩
      exact ⟨(Γ t).property.1,by change ((proj R ∘ Γ) t).val∈V;rw[congrFun hΓ t];exact hγ t⟩
    have hSt:v.val∈range (fun t:unitInterval=>(Γ t).val):=⟨0,congrArg Subtype.val hΓ0⟩
    have hFin:(Γ 1).val∈connectedComponentIn (region A.D V R.G) v.val:=
      hRange.subset_connectedComponentIn hSt hVR (mem_range_self 1)
    have hComp:(Γ 1).val∈connectedComponentIn (region A.D V R.G) z:=by
      rwa[←connectedComponentIn_eq hv] at hFin
    have hzDisk:z∈openDisk D w M (dk D w M i a):=by
      rw[actual_openDisk_dk D w M,hEq,←connectedComponentIn_eq hComp]
      exact mem_connectedComponentIn hz
    exact mem_iUnion.2 ⟨⟨dk D w M i a,rfl⟩,hzDisk⟩
  · intro hz
    obtain ⟨I,hI⟩:=mem_iUnion.1 hz
    exact I.property ▸ (connectedComponentIn_subset _ _ hI)

include D in
theorem actual_region_closure_eq {V:Set ℂ}(hVc:IsCompact (closure V))(hVB:closure V⊆B.D):
    closure (region A.D V R.G)=region A.D (closure V) R.G:=by
  have hK:=actual_region_compact R.maps R.proper hVc hVB
  refine (closure_minimal (inter_subset_inter_right _ (preimage_mono subset_closure)) hK.isClosed).antisymm ?_
  intro z hz
  rw[mem_closure_iff_nhds]
  intro N hN
  obtain ⟨O,hON,hOo,hzO⟩:=_root_.mem_nhds_iff.1 (inter_mem hN (A.Dopen.mem_nhds hz.1))
  have hOD:O⊆A.D:=hON.trans inter_subset_right
  have hGN: R.G '' O∈𝓝 (R.G z):=(actual_sewn_return_open D O hOD hOo).mem_nhds (mem_image_of_mem _ hzO)
  obtain ⟨v,hvO,hvV⟩:=mem_closure_iff_nhds.1 hz.2 _ hGN
  obtain ⟨u,hu,rfl⟩:=hvO
  exact ⟨u,(hON hu).1,hOD hu,hvV⟩

theorem actual_whole_closed_inverse (_hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (_hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)(i:ZMod p):
    region A.D (closure (M.V i)) R.G=⋃I:{I:Disk D w M//ov D w M I=i},closedDisk D w M I.val:=by
  letI:=actual_disk_finite D w M
  rw[←actual_region_closure_eq D (hJ i).isBounded.isCompact_closure (hJV i),
    actual_whole_open_inverse D w M hJ hJV i,closure_iUnion_of_finite]
  rfl

/-- Regular analytic target frontier gives a connected source
approach neighborhood at any contact, in the relative sewn domain. -/
theorem actual_relative_jordan_preimage_approach {V:Set ℂ}(hJ:TauCeti.IsJordanDomain V)
    (hReg:∀z∈A.D,R.G z∈frontier V→deriv R.G z≠0){z:ℂ}
    (hz:z∈A.D)(hIm:R.G z∈closure V):
    ∃N∈𝓝 z,IsPreconnected (region A.D V R.G∩N):=by
  by_cases h:z∈region A.D V R.G
  · obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1
      ((actual_region_open A.Dopen hJ.isOpen R.diff.continuousOn).mem_nhds h)
    exact ⟨ball z r,ball_mem_nhds _ hr,by rw[inter_eq_right.mpr hR];exact (convex_ball z r).isPreconnected⟩
  have hFr:R.G z∈frontier V:=hJ.isOpen.frontier_eq.symm ▸ ⟨hIm,fun h' =>h ⟨hz,h'⟩⟩
  have hDer:=hReg z hz hFr
  have hs:=((R.diff.analyticOnNhd A.Dopen) z hz).hasStrictDerivAt.hasStrictFDerivAt_equiv hDer
  let E:=hs.toOpenPartialHomeomorph R.G
  have hzE:z∈E.source:=hs.mem_toOpenPartialHomeomorph_source
  let W:=E.symm ⁻¹' A.D∩E.target
  have hWo:IsOpen W:=by
    change IsOpen (E.symm ⁻¹' A.D∩E.target)
    rw[inter_comm]
    exact E.continuousOn_symm.isOpen_inter_preimage E.open_target A.Dopen
  have hzT:R.G z∈W:=by
    refine ⟨?_,E.map_source hzE⟩
    change E.symm (E z)∈A.D
    rw [E.left_inv hzE]
    exact hz
  obtain ⟨N,hN,hSub,hC⟩:=TauCeti.isPreconnectedApproachAt_def.1
    (hJ.isPreconnectedApproachAt (a:=R.G z)) W (hWo.mem_nhds hzT)
  let O:=E.source∩R.G⁻¹'N
  have hO:O∈𝓝 z:=inter_mem (E.open_source.mem_nhds hzE)
    ((R.diff.continuousOn.continuousAt (A.Dopen.mem_nhds hz)).preimage_mem_nhds hN)
  have he:region A.D V R.G∩O=E.symm '' (V∩N):=by
    ext x;constructor
    · rintro ⟨⟨hx,hV⟩,hS,hN'⟩
      exact ⟨R.G x,⟨hV,hN'⟩,E.left_inv hS⟩
    · rintro ⟨v,hv,rfl⟩
      have hT:=hSub hv.2
      have heq:R.G (E.symm v)=v:=E.right_inv hT.2
      refine ⟨⟨hT.1,?_⟩,E.map_target hT.2,?_⟩
      · change R.G (E.symm v)∈V
        rw [heq]
        exact hv.1
      · change R.G (E.symm v)∈N
        rw [heq]
        exact hv.2
  refine ⟨O,hO,?_⟩
  rw[he]
  exact hC.image _ (E.continuousOn_symm.mono (fun z hz=>(hSub hz.2).2))

/-- Actual distinct physical source disks have disjoint closed
boundaries, including the same-target pair. -/
theorem actual_disjoint_closed_disks (_hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (hDis:Pairwise (Disjoint on fun i=>closure (M.V i))) {I J:Disk D w M}(hne:I≠J):
    Disjoint (closedDisk D w M I) (closedDisk D w M J):=by
  refine disjoint_left.2 ?_
  intro z hz hz'
  let i:=ov D w M I
  let j:=ov D w M J
  have hCl(I:Disk D w M):closedDisk D w M I⊆region A.D (closure (M.V (ov D w M I))) R.G:=by
    exact closure_minimal ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right _ (preimage_mono subset_closure)))
      (actual_region_compact R.maps R.proper (hJ _).isBounded.isCompact_closure (hJV _)).isClosed
  have hzI:=hCl I hz
  have hzJ:=hCl J hz'
  have hij:i=j:=by
    by_contra hn
    exact disjoint_left.1 (hDis hn) hzI.2 hzJ.2
  let a:=diskRep D w M I
  let b:=diskRep D w M J
  have hI:dk D w M i a=I:=diskRep_spec D w M I
  have hJ':dk D w M i b=J:=by
    rw [hij]
    exact diskRep_spec D w M J
  obtain ⟨N,hN,hConn⟩:=actual_relative_jordan_preimage_approach (R:=R) (hJ i) (hReg i) hzI.1 hzI.2
  have hC:=same_component_of_approach (actual_mark_in_region D w M i a) (actual_mark_in_region D w M i b) hN hConn
    (by rw[←actual_openDisk_dk D w M,hI];exact hz) (by rw[←actual_openDisk_dk D w M,hJ'];exact hz')
  have hb:(sheetAt D w M i b:ℂ)∈connectedComponentIn (region A.D (M.V i) R.G) (sheetAt D w M i a:ℂ):=
    hC.symm ▸ mem_connectedComponentIn (actual_mark_in_region D w M i b)
  have hB:= (actual_regular_disk_component_iff D w M i a b).2 hb
  letI : LocallyPathConnectedSpace (source R) := D.sourceOpen.locallyPathConnectedSpace
  have he:= (dk_eq D w M i a b).2
    ((commonLocal_orbit_iff_component D.cover (actual_localRegion_open D w M i) (M.x i) (M.γ i) a b).2 hB)
  exact hne (hI.symm.trans (he.trans hJ'))


/-- Distinct source components over the SAME target have disjoint
closures. No cross-phase disjointness is needed for this local fact. -/
theorem actual_same_phase_closed_disjoint
    (hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    {I J:Disk D w M}(hi:ov D w M I=ov D w M J)(hne:I≠J):
    Disjoint (closedDisk D w M I) (closedDisk D w M J):=by
  refine disjoint_left.2 ?_
  intro z hz hz'
  let i:=ov D w M I
  have hCl:closedDisk D w M I⊆region A.D (closure (M.V i)) R.G:=closure_minimal
    ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right _ (preimage_mono subset_closure)))
    (actual_region_compact R.maps R.proper (hJ i).isBounded.isCompact_closure (hJV i)).isClosed
  let a:=diskRep D w M I
  let b:=diskRep D w M J
  have hI:dk D w M i a=I:=diskRep_spec D w M I
  have hJ':dk D w M i b=J:=by
    change dk D w M (ov D w M I) b=J
    rw [hi]
    exact diskRep_spec D w M J
  obtain ⟨N,hN,hConn⟩:=actual_relative_jordan_preimage_approach (R:=R) (hJ i) (hReg i) (hCl hz).1 (hCl hz).2
  have hC:=same_component_of_approach (actual_mark_in_region D w M i a) (actual_mark_in_region D w M i b) hN hConn
    (by rw[←actual_openDisk_dk D w M,hI];exact hz) (by rw[←actual_openDisk_dk D w M,hJ'];exact hz')
  have hb:(sheetAt D w M i b:ℂ)∈connectedComponentIn (region A.D (M.V i) R.G) (sheetAt D w M i a:ℂ):=
    hC.symm ▸ mem_connectedComponentIn (actual_mark_in_region D w M i b)
  have hB:= (actual_regular_disk_component_iff D w M i a b).2 hb
  letI : LocallyPathConnectedSpace (source R) := D.sourceOpen.locallyPathConnectedSpace
  have he:= (dk_eq D w M i a b).2
    ((commonLocal_orbit_iff_component D.cover (actual_localRegion_open D w M i) (M.x i) (M.γ i) a b).2 hB)
  exact hne (hI.symm.trans (he.trans hJ'))

/-- The complete closed thin source disk is a genuine compact inverse
component of the closed target Jordan disk, not a selected subset. -/
theorem actual_closedDisk_component (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (I:Disk D w M){a:ℂ}(ha:a∈openDisk D w M I):
    closedDisk D w M I=connectedComponentIn (region A.D (closure (M.V (ov D w M I))) R.G) a:=by
  letI:=actual_disk_finite D w M
  let i:=ov D w M I
  let Z:=region A.D (closure (M.V i)) R.G
  let W:=⋃J:{J:Disk D w M//ov D w M J=i∧J≠I},closedDisk D w M J.val
  have hW:IsClosed W:=isClosed_iUnion_of_finite fun _=>isClosed_closure
  have hU:Z=⋃J:{J:Disk D w M//ov D w M J=i},closedDisk D w M J.val:=
    actual_whole_closed_inverse D w M hd hJ hJV hReg i
  have hIZ:closedDisk D w M I⊆Z:=hU.symm ▸ (fun z hz=>mem_iUnion.2 ⟨⟨I,rfl⟩,hz⟩)
  have hSub:Z⊆closedDisk D w M I∪W:=by
    intro z hz
    obtain ⟨J,hJz⟩:=mem_iUnion.1 (hU ▸ hz)
    by_cases he:J.val=I
    · exact Or.inl (he ▸ hJz)
    · exact Or.inr (mem_iUnion.2 ⟨⟨J.val,J.property,he⟩,hJz⟩)
  have hDis:Disjoint (closedDisk D w M I) W:=by
    refine disjoint_left.2 ?_
    intro z hz hw
    obtain ⟨J,hJz⟩:=mem_iUnion.1 hw
    exact disjoint_left.1 (actual_same_phase_closed_disjoint D w M hJ hJV hReg J.property.1.symm J.property.2.symm) hz hJz
  have hIncl:closedDisk D w M I⊆connectedComponentIn Z a:=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure ha) hIZ
  refine hIncl.antisymm ?_
  intro z hz
  by_contra hn
  have hzW:z∈W:=(hSub (connectedComponentIn_subset _ _ hz)).resolve_left hn
  have hCa:=mem_connectedComponentIn (hIZ (subset_closure ha))
  obtain ⟨u,hu,huI,huW⟩:=isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn:IsPreconnected (connectedComponentIn Z a))
    _ _ isClosed_closure hW ((connectedComponentIn_subset _ _).trans hSub)
    ⟨a,hCa,subset_closure ha⟩ ⟨z,hz,hzW⟩
  exact disjoint_left.1 hDis huI huW

/-- True compact connected full nontrivial closed source disks. -/
theorem actual_disk_physical_geometry (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)(I:Disk D w M):
    IsCompact (closedDisk D w M I)∧IsPreconnected (closedDisk D w M I)∧
    IsPreconnected (closedDisk D w M I)ᶜ∧(closedDisk D w M I).Nontrivial∧closedDisk D w M I⊆A.D:=by
  obtain ⟨a,ha⟩:=actual_openDisk_nonempty D w M I
  let i:=ov D w M I
  let Z:=region A.D (closure (M.V i)) R.G
  have hEq:closedDisk D w M I=connectedComponentIn Z a:=
    actual_closedDisk_component D w M hd hJ hJV hReg I ha
  have hZ:=actual_region_compact R.maps R.proper (hJ i).isBounded.isCompact_closure (hJV i)
  have hD:closedDisk D w M I⊆A.D:=hEq.symm ▸ ((connectedComponentIn_subset Z a).trans inter_subset_left)
  have hC:IsCompact (closedDisk D w M I):=hEq.symm ▸ hZ.of_isClosed_subset hZ.isClosed.connectedComponentIn (connectedComponentIn_subset _ _)
  have hP:IsPreconnected (closedDisk D w M I):=isPreconnected_connectedComponentIn.closure
  have hVfull:IsPreconnected (closure (M.V i))ᶜ:=by
    have hJc:=(hJ i).isJordanCurve_frontier
    have hInside:=hJc.eq_filledHull_sdiff_of_isOpen_of_isBounded (hJ i).isOpen (hJ i).isBounded
    rw[hInside,hJc.closure_filledHull_sdiff]
    exact (TauCeti.isConnected_compl_filledHull (by simp[Complex.rank_real_complex]) hJc.isCompact.isBounded).isPreconnected
  have hFull:IsPreconnected (closedDisk D w M I)ᶜ:=by
    rw[hEq]
    have haZ : a∈Z := by
      apply connectedComponentIn_subset Z a
      rw [←hEq]
      exact subset_closure ha
    exact actual_relative_compact_component_full A.Dopen A.Dbounded
      (bounded_simplyConnected_full A.Dopen A.Dsimply A.Dbounded)
      R.diff.continuousOn (actual_sewn_return_open D) R.maps R.proper
      (hJ i).isBounded.isCompact_closure hVfull (hJV i)
      haZ
  have hNon:(openDisk D w M I).Nontrivial:=(Set.nontrivial_iff_ne_singleton ha).2
    (fun h=>not_isOpen_singleton a (h ▸ actual_openDisk_open D w M I))
  exact ⟨hC,hP,hFull,hNon.mono subset_closure,hD⟩

end GeneralMultibrot.ActualALSewnPhysicalDiskFamily
