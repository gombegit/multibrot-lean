/- The actual source thin surface has literal compact full connected
holes, its closed preimage disks. Their fullness is not inferred just
from disjoint opens: open/proper iterate and finite disjoint closure
partition identify each closed disk as a genuine compact preimage
component of its full target Jordan closure. The source regular
cover over the target thin surface is then literal. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedSourceArch
public import GeneralMultibrot.ActualPreimageFullness
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers
open GeneralMultibrot.ActualPrimitiveClosedSourceArch GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveThinSourceHoles
set_option maxHeartbeats 4200000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}
local notation "N₀" => τ*p
local notation "F₀" => (criticalIter d c)^[N₀]

/-- The exact actual closed target pullback exhausts precisely the
closures of the inverse components above that physical target. -/
theorem actual_closed_fiber_union (O:Outer M)(hd:2≤d)(i:ZMod p):
    F₀ ⁻¹' closure (M.B i)=⋃Y:{Y:M.level N₀//ov Y=i},closure Y.val.val:=by
  letI:=actual_level_finite (τ:=τ) O hd
  have hF:Continuous F₀:=(iterate_holo d c N₀).continuous
  have hFo:IsOpenMap F₀:=Marked.iterate_open hd N₀
  have hUn:F₀ ⁻¹' M.B i=⋃Y:{Y:M.level N₀//ov Y=i},Y.val.val:=by
    ext z
    constructor
    · intro hz
      let A:M.level N₀:=⟨connectedComponentIn (M.pre N₀ i) z,⟨i,z,hz,rfl⟩⟩
      have hA:ov A=i:=(over_iff hd A i).2 (actual_marked_iterate_component_onto M hd N₀ i z hz)
      exact mem_iUnion.2 ⟨⟨A,hA⟩,mem_connectedComponentIn hz⟩
    · intro hz
      obtain ⟨Y,hY⟩:=mem_iUnion.1 hz
      have hImage: F₀ '' Y.val.val=M.B i:=(over_iff hd Y.val i).1 Y.2
      exact hImage ▸ mem_image_of_mem F₀ hY
  rw [hFo.preimage_closure_eq_closure_preimage hF,hUn,closure_iUnion_of_finite]

/-- Each actual source closed disk is a component of the actual
compact preimage of the target Jordan closure. -/
theorem actual_source_closure_component (O:Outer M)(hd:2≤d)
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))(Y:M.level N₀){x:ℂ}(hx:x∈Y.val):
    closure Y.val=connectedComponentIn (F₀ ⁻¹' closure (M.B (ov Y))) x:=by
  letI:=actual_level_finite (τ:=τ) O hd
  let i:=ov Y
  let V:=F₀ ⁻¹' closure (M.B i)
  let W:=⋃Z:{Z:M.level N₀//ov Z=i∧Z≠Y},closure Z.val.val
  have hW:IsClosed W:=isClosed_iUnion_of_finite fun Z=>isClosed_closure
  have hDsub:closure Y.val⊆V:=by
    rw [show V=F₀ ⁻¹' closure (M.B i) from rfl,actual_closed_fiber_union O hd i]
    exact fun z hz=>mem_iUnion.2 ⟨⟨Y,rfl⟩,hz⟩
  have hVsub:V⊆closure Y.val∪W:=by
    intro z hz
    rw [show V=F₀ ⁻¹' closure (M.B i) from rfl,actual_closed_fiber_union O hd i] at hz
    obtain ⟨Z,hZ⟩:=mem_iUnion.1 hz
    by_cases hEq:Z.val=Y
    · exact Or.inl (hEq ▸ hZ)
    · exact Or.inr (mem_iUnion.2 ⟨⟨Z.val,Z.2,hEq⟩,hZ⟩)
  have hDdis:Disjoint (closure Y.val) W:=disjoint_left.2 (by
    intro z hz hzW
    obtain ⟨Z,hZ⟩:=mem_iUnion.1 hzW
    exact disjoint_left.1 (actual_level_closed_disjoint (τ:=τ) hd hJ hClosed Z.2.2.symm) hz hZ)
  have hYpre:IsPreconnected Y.val:=by obtain ⟨j,z,hz,hY⟩:=Y.property;rw [hY];exact isPreconnected_connectedComponentIn
  have hIncl:closure Y.val⊆connectedComponentIn V x:=hYpre.closure.subset_connectedComponentIn (subset_closure hx) hDsub
  refine hIncl.antisymm ?_
  intro z hz
  by_contra hNot
  have hzW: z∈W:=(hVsub (connectedComponentIn_subset _ _ hz)).resolve_left hNot
  have hCx:x∈connectedComponentIn V x:=mem_connectedComponentIn (hDsub (subset_closure hx))
  obtain ⟨w,hw,hwD,hwW⟩:=isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn:IsPreconnected (connectedComponentIn V x)) _ _ isClosed_closure hW
    ((connectedComponentIn_subset _ _).trans hVsub)
    ⟨x,hCx,subset_closure hx⟩ ⟨z,hz,hzW⟩
  exact disjoint_left.1 hDdis hwD hwW

/-- Genuine full compact source hole; nontriviality follows from
its literal nonempty open component. -/
theorem actual_source_closed_hole_full (O:Outer M)(hd:2≤d)
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (Y:M.level N₀):
    IsCompact (closure Y.val)∧IsPreconnected (closure Y.val)∧IsPreconnected (closure Y.val)ᶜ∧(closure Y.val).Nontrivial:=by
  obtain ⟨j,x,hx,hY⟩:=Y.property
  have hxY:x∈Y.val:=hY.symm ▸ mem_connectedComponentIn hx
  have ⟨hYo,hYb,hYf,hYc⟩:=M.level_geometry hd N₀ Y
  have hVb:(closure (M.B (ov Y))).Nonempty:=⟨M.point _,subset_closure (M.Ksub _ (M.point_mem _))⟩
  have hC:= (hJ (ov Y)).isJordanCurve_frontier
  have hInside:=hC.eq_filledHull_sdiff_of_isOpen_of_isBounded (M.Bopen _) (M.Bbounded _)
  have hFull:closure (M.B (ov Y))=TauCeti.filledHull (frontier (M.B (ov Y))) := by
    conv_lhs=>rw [hInside,hC.closure_filledHull_sdiff]
  have hRank:(1:Cardinal)<Module.rank ℝ ℂ:=by rw [Complex.rank_real_complex];exact Cardinal.one_lt_two
  have hFullC:IsPreconnected (closure (M.B (ov Y)))ᶜ:=by
    rw [hFull]
    exact (TauCeti.isConnected_compl_filledHull hRank hC.isCompact.isBounded).isPreconnected
  have hEq:=actual_source_closure_component O hd hClosed hJ Y hxY
  have hYcl:=hYb.isCompact_closure
  refine ⟨hYcl,hYc.closure,?_,?_⟩
  · rw [hEq]
    exact compact_preimage_component_full (iterate_holo d c N₀).continuous (Marked.iterate_open hd N₀)
      (M.Bbounded _).isCompact_closure hFullC (hEq ▸ hYcl.isBounded)
  · obtain ⟨r,hr,hrSub⟩:=Metric.mem_nhds_iff.1 (hYo.mem_nhds hxY)
    let z:ℂ:=x+(r/2:ℝ)
    have hz: z∈ball x r:=by
      rw [mem_ball,dist_eq_norm]
      dsimp [z];rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    refine ⟨x,subset_closure hxY,z,subset_closure (hrSub hz),?_⟩
    intro he
    exact (half_pos hr).ne' (by have h:=congrArg Complex.re he;dsimp [z] at h;simp at h;linarith)

/-- Literal finite physical source thin holes and the actual outer
Green cap. All hypotheses of the existing true canonical annular
end system are now verified for this source surface. -/
theorem actual_thin_source_physical_holes (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)(hp:2≤p)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U):
    ∃q:ℕ,∃e:Fin q≃M.level N₀,
      let U:=F₀ ⁻¹' O.U
      let K:=fun i:Fin q=>closure (e i).val
      Nonempty (PhysicalHoles U K)∧IsBounded U∧IsSimplyConnected U∧
      (∀i,IsPreconnected (K i))∧(∀i,IsPreconnected (K i)ᶜ)∧(∀i,(K i).Nontrivial):=by
  letI:=actual_level_finite (τ:=τ) O hd
  letI:Fintype (M.level N₀):=Fintype.ofFinite _
  let q:=Fintype.card (M.level N₀)
  let e:Fin q≃M.level N₀:=(Fintype.equivFin _).symm
  have hP:Injective (fun j:ZMod p=>(⟨M.primary N₀ j,M.primary_mem N₀ j⟩:M.level N₀)):=by
    intro j k he;exact M.primary_inj N₀ (congrArg Subtype.val he)
  have hq:2≤q:=hp.trans (by simpa only [ZMod.card] using Fintype.card_le_of_injective _ hP)
  let U:=F₀ ⁻¹' O.U
  have hEq:U={z:ℂ|greenPotential d c z<1/(d:ℝ)^N₀}:=by
    ext z
    change F₀ z∈O.U↔greenPotential d c z<1/(d:ℝ)^N₀
    rw [hO,mem_setOf_eq,greenPotential_iterate d hd]
    simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0<(d:ℝ)^N₀)).symm
  have hUJ:TauCeti.IsJordanDomain U:=hEq.symm ▸ actual_green_cap_jordan hd hc (show 0<1/(d:ℝ)^N₀ by positivity)
  have hProp(i:Fin q):IsCompact (closure (e i).val)∧IsPreconnected (closure (e i).val)∧
      IsPreconnected (closure (e i).val)ᶜ∧(closure (e i).val).Nontrivial:=actual_source_closed_hole_full O hd hJ hClosed (e i)
  have hUsub(i:Fin q):closure (e i).val⊆U:=by
    have hIm:MapsTo F₀ (e i).val (M.B (ov (e i))):=by
      intro z hz
      have he: F₀ '' (e i).val=M.B (ov (e i)):=(over_iff hd (e i) _).1 rfl
      exact he ▸ mem_image_of_mem _ hz
    exact fun z hz=>hSub _ ((hIm.closure (iterate_holo d c N₀).continuous) hz)
  let L:PhysicalHoles U (fun i:Fin q=>closure (e i).val):=
    ⟨hq,hUJ.isOpen,fun i=>(hProp i).1,hUsub,
      fun i j hij=>actual_level_closed_disjoint (τ:=τ) hd hJ hClosed (e.injective.ne hij)⟩
  exact ⟨q,e,⟨L⟩,hUJ.isBounded,hUJ.isSimplyConnected,fun i=>(hProp i).2.1,
    fun i=>(hProp i).2.2.1,fun i=>(hProp i).2.2.2⟩

/-- There are no actual critical values in the physical thin target.
Every positive critical orbit point lies in the corresponding inner
marked open disk, so the thin source projection is a genuine covering. -/
theorem actual_thin_target_regular (O:Outer M):
    (O.U\⋃i:ZMod p,closure (M.B i))⊆(criticalValueSet d c N₀)ᶜ:=by
  intro z hz hCrit
  obtain ⟨j,hj,rfl⟩:=hCrit
  have hIn:(criticalIter d c)^[j] 0∈M.B (j:ZMod p):=by
    simpa only [Marked.pre,mem_preimage,zero_add] using M.core_pre j 0 M.zero
  exact hz.2 (mem_iUnion.2 ⟨(j:ZMod p),subset_closure hIn⟩)

/-- True physical thin source is the literal full regular preimage of
the thin target, not only an inclusion of sampled contour strips. -/
theorem actual_thin_source_preimage (O:Outer M)(hd:2≤d){q:ℕ}(e:Fin q≃M.level N₀):
    physicalDomain (F₀ ⁻¹' O.U) (fun i=>closure (e i).val)=
      F₀ ⁻¹' (O.U\⋃i:ZMod p,closure (M.B i)):=by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,?_⟩
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    have hi':z∈F₀ ⁻¹' closure (M.B i):=hi
    rw [actual_closed_fiber_union O hd i] at hi'
    obtain ⟨Y,hY⟩:=mem_iUnion.1 hi'
    exact hz.2 (mem_iUnion.2 ⟨e.symm Y.val,by simpa using hY⟩)
  · intro hz
    refine ⟨hz.1,?_⟩
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    have h':z∈F₀ ⁻¹' closure (M.B (ov (e i))):=by
      rw [actual_closed_fiber_union O hd (ov (e i))]
      exact mem_iUnion.2 ⟨⟨e i,rfl⟩,hi⟩
    exact hz.2 (mem_iUnion.2 ⟨ov (e i),h'⟩)

/-- Actual thin surfaces, both regular and literally the preimage
pair, together with all true source marked annular end charts. -/
theorem actual_thin_source_end_system (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)(hp:2≤p)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U):
    ∃q:ℕ,∃e:Fin q≃M.level N₀,
      let U:=F₀ ⁻¹' O.U
      let K:=fun i:Fin q=>closure (e i).val
      ∃ (P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
        GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain U K) (physicalF U K) P h∧
        IsPreconnected (physicalDomain U K)∧EndExhaustion (U:=U) (K:=K) P h∧
        GeneralMultibrot.CanonicalCoreArea.Turn (P none) (h none) 1∧
        (∀i,GeneralMultibrot.CanonicalCoreArea.Turn (P (some i)) (h (some i)) (-1))∧
        physicalDomain U K=F₀ ⁻¹' (O.U\⋃i:ZMod p,closure (M.B i))∧
        IsCoveringMap (fun z:↥(F₀ ⁻¹' (O.U\⋃i:ZMod p,closure (M.B i)))=>
          (⟨F₀ z,z.property⟩:↥(O.U\⋃i:ZMod p,closure (M.B i)))):=by
  obtain ⟨q,e,L,hUb,hUs,hC,hF,hN⟩:=actual_thin_source_physical_holes (τ:=τ) O hd hc hp hO hJ hClosed hSub
  obtain ⟨P,h,H,hY,E,hTurn,hI⟩:=GeneralMultibrot.CanonicalFullContinuum.actual_physical_end_system
    (Classical.choice L) hUb hUs hC hF hN
  exact ⟨q,e,P,h,H,hY,E,hTurn,hI,actual_thin_source_preimage O hd e,
    ((iterate_isCoveringMapOn hd c N₀).mono (actual_thin_target_regular (τ:=τ) O)).isCoveringMap_restrictPreimage⟩

end GeneralMultibrot.ActualPrimitiveThinSourceHoles
