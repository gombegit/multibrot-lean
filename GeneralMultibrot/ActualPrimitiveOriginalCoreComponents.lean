/- Actual unsmoothed inverse compact cores, not merely the closed
positive contour disks. A decreasing sequence of genuinely marked
low neighborhoods yields exactly one full connected compact inverse
core in each original inverse disk, with exactly its local physical
polynomial degree and with image onto the entire original target core.
This provides the original punctured source geometry needed for the
true global peripheral cover metric, without assuming LC of cores. -/
module
public import GeneralMultibrot.ActualPrimitiveThinLiftCount
public import GeneralMultibrot.ActualPrimitiveThinSourceHoles
public import GeneralMultibrot.TauCeti.Topology.Continuum
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitiveActualDiskFibers GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.ActualPrimitiveThinLiftCount
open GeneralMultibrot.ActualPrimitiveMarkedRefinement GeneralMultibrot.ActualPrimitiveThinSourceHoles
open GeneralMultibrot.ActualPrimitiveClosedSourceArch GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
set_option maxHeartbeats 4500000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}
local notation "N₀"=>τ*p
local notation "F"=>(criticalIter d c)^[N₀]

/-- Genuine nested smooth mark choices approaching the same exact
compact original small Julia phases. -/
structure RefiningMarks (M:ℕ→Marked d p c):Prop where
  cores : ∀m i,(M m).K i=(M 0).K i
  refine_closed : ∀m i,closure ((M (m+1)).B i)⊆(M m).B i
  exact_core : ∀i,(⋂m,closure ((M m).B i))=(M 0).K i
  core_compact : ∀i,IsCompact ((M 0).K i)
  core_full : ∀i,IsPreconnected ((M 0).K i)ᶜ
  core_nontriv : ∀i,((M 0).K i).Nontrivial

variable {M:ℕ→Marked d p c}(R:RefiningMarks M)

include R in
lemma B_antitone(i:ZMod p):Antitone (fun m=>(M m).B i):=antitone_nat_of_succ_le
  (fun m=>subset_closure.trans (R.refine_closed m i))
include R in
lemma core_mem (m:ℕ)(i:ZMod p){z:ℂ}(hz:z∈(M 0).K i):z∈(M m).B i:=
  (M m).Ksub i ((R.cores m i).symm ▸ hz)

def originalCore (Y:(M 0).level N₀):Set ℂ:=Y.val∩F ⁻¹' (M 0).K (ov Y)

include R in
/-- In each actual smoothed inverse disk the true inverse compact
core is one compact connected full nontrivial component, and its
exact polynomial image is the original marked target core. -/
theorem actual_original_inverse_core (hd:2≤d)(Y:(M 0).level N₀):
    IsCompact (originalCore Y)∧IsPreconnected (originalCore Y)∧
    IsPreconnected (originalCore Y)ᶜ∧(originalCore Y).Nontrivial∧
    F '' originalCore Y=(M 0).K (ov Y):=by
  obtain ⟨i,x₀,hx₀,hY⟩:=Y.property
  have hOv:ov Y=i:=(over_iff hd Y i).2 (by rw [hY];exact actual_marked_iterate_component_onto (M 0) hd N₀ i x₀ hx₀)
  let j:=ov Y
  obtain ⟨y,hy⟩:=((M 0).Kconn j).nonempty
  have hImage:F '' Y.val=(M 0).B j:=(over_iff hd Y j).1 rfl
  obtain ⟨x,hx,hxy⟩:y∈F '' Y.val:=hImage.symm ▸ (M 0).Ksub j hy
  have hxM(m:ℕ):x∈(M m).pre N₀ j:=by change F x∈(M m).B j;rw [hxy];exact core_mem R m j hy
  let C:ℕ→Set ℂ:=fun m=>connectedComponentIn ((M m).pre N₀ j) x
  let A:ℕ→Set ℂ:=fun m=>closure (C m)
  have hC0:C 0=Y.val:=by
    dsimp [C,j];rw [hOv,hY]
    exact (connectedComponentIn_eq (hY ▸ hx)).symm
  have hN(m:ℕ):A (m+1)⊆C m:=actual_refinement_closed_component hd (R.refine_closed m) j (hxM (m+1))
  have hNest:Antitone A:=antitone_nat_of_succ_le (fun m=>(hN m).trans subset_closure)
  have hAc(m:ℕ):IsCompact (A m):=by
    let W:(M m).level N₀:=⟨C m,⟨j,x,hxM m,rfl⟩⟩
    exact ((M m).level_geometry hd N₀ W).2.1.isCompact_closure
  have hApre(m:ℕ):IsPreconnected (A m):=isPreconnected_connectedComponentIn.closure
  let Q:=⋂m,A m
  have hQ:Q=originalCore Y:=by
    ext z
    constructor
    · intro hz
      have hIn:z∈Y.val:=hC0 ▸ hN 0 (mem_iInter.1 hz 1)
      have hFK:F z∈(M 0).K j:=by
        rw [←R.exact_core j]
        exact mem_iInter.2 fun m=>(show MapsTo F (C m) ((M m).B j) from connectedComponentIn_subset _ _).closure
          (Marked.iterate_proper (c:=c) hd N₀).continuous (mem_iInter.1 hz m)
      exact ⟨hIn,hFK⟩
    · intro hz
      apply mem_iInter.2
      intro m
      have hSub:∀i,(M m).B i⊆(M 0).B i:=fun i=>B_antitone R i (Nat.zero_le m)
      have hEq:C 0∩(M m).pre N₀ j=C m:=actual_refinement_component_intersection hd hSub N₀ j (hxM m)
      have hZ:z∈(M m).pre N₀ j:=core_mem R m j hz.2
      exact subset_closure (hEq ▸ ⟨hC0.symm ▸ hz.1,hZ⟩)
  have hQc:IsCompact Q:=(hAc 0).of_isClosed_subset (isClosed_iInter fun m=>(hAc m).isClosed) (iInter_subset _ _)
  have hQpre:IsPreconnected Q:=TauCeti.isPreconnected_iInter_of_directed hNest.directed_ge hAc hApre
  have hxQ:x∈Q:=mem_iInter.2 fun m=>subset_closure (mem_connectedComponentIn (hxM m))
  have hComp:Q=connectedComponentIn (F ⁻¹' (M 0).K j) x:=by
    have hQsub:Q⊆F ⁻¹' (M 0).K j:=fun z hz=>(show z∈originalCore Y from hQ ▸ hz).2
    refine (hQpre.subset_connectedComponentIn hxQ hQsub).antisymm ?_
    intro z hz
    rw [hQ]
    have hKpre:z∈F ⁻¹' (M 0).K j:=connectedComponentIn_subset _ _ hz
    have hSub:F ⁻¹' (M 0).K j⊆(M 0).pre N₀ j:=fun z hz=>(M 0).Ksub j hz
    exact ⟨hC0 ▸ connectedComponentIn_mono x hSub hz,hKpre⟩
  have hQfull:IsPreconnected Qᶜ:=by
    rw [hComp]
    exact compact_preimage_component_full (Marked.iterate_proper (c:=c) hd N₀).continuous (Marked.iterate_open (c:=c) hd N₀)
      (R.core_compact j) (R.core_full j) (hComp ▸ hQc.isBounded)
  have hOnto:F '' Q=(M 0).K j:=by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩;exact (hQ ▸ hz).2
    · intro y hy
      let K:ℕ→Set ℂ:=fun m=>A m∩{z:ℂ|F z=y}
      have hKn(m:ℕ):(K m).Nonempty:=by
        have hIm:F '' C m=(M m).B j:=actual_marked_iterate_component_onto (M m) hd N₀ j x (hxM m)
        obtain ⟨z,hz,hzy⟩:y∈F '' C m:=hIm.symm ▸ core_mem R m j hy
        exact ⟨z,subset_closure hz,hzy⟩
      have hKc(m:ℕ):IsCompact (K m):=(hAc m).inter_right (isClosed_singleton.preimage (Marked.iterate_proper (c:=c) hd N₀).continuous)
      have hKnest(m:ℕ):K (m+1)⊆K m:=fun z hz=>⟨hNest (Nat.le_succ m) hz.1,hz.2⟩
      obtain ⟨z,hz⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKnest hKn (hKc 0) (fun m=>(hKc m).isClosed)
      exact ⟨z,mem_iInter.2 fun m=>(mem_iInter.1 hz m).1,(mem_iInter.1 hz 0).2⟩
  have hNon:Q.Nontrivial:=by
    obtain ⟨u,hu,v,hv,huv⟩:=R.core_nontriv j
    obtain ⟨a,ha,haU⟩:u∈F '' Q:=hOnto.symm ▸ hu
    obtain ⟨b,hb,hbV⟩:v∈F '' Q:=hOnto.symm ▸ hv
    exact ⟨a,ha,b,hb,fun he=>huv (haU.symm.trans ((congrArg F he).trans hbV))⟩
  exact hQ ▸ ⟨hQc,hQpre,hQfull,hNon,hOnto⟩

/-- Literal partition of the true unsmoothed total inverse compact
phase union indexed by the actual finite original smoothed disks. -/
theorem actual_original_core_union (hd:2≤d):
    F ⁻¹' (⋃i:ZMod p,(M 0).K i)=⋃Y:(M 0).level N₀,originalCore Y:=by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 (show F z∈⋃i:ZMod p,(M 0).K i from hz)
    have hzi:z∈(M 0).pre N₀ i:=(M 0).Ksub i hi
    let Y:(M 0).level N₀:=⟨connectedComponentIn ((M 0).pre N₀ i) z,⟨i,z,hzi,rfl⟩⟩
    have he:ov Y=i:=(over_iff hd Y i).2 (actual_marked_iterate_component_onto (M 0) hd N₀ i z hzi)
    exact mem_iUnion.2 ⟨Y,⟨mem_connectedComponentIn hzi,he.symm ▸ hi⟩⟩
  · intro hz
    obtain ⟨Y,hY⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨ov Y,hY.2⟩

include R in
/-- All actual physical source thin-domain labels also index the
original unsmoothed finite compact source phases. True canonical
universal end system is obtained on the LITERAL original punctured
polynomial preimage (not a substitute compact contour domain). -/
theorem actual_original_source_end_system (O:Outer (M 0))(hd:2≤d)(hc:c∈multibrotSet d)(hp:2≤p)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain ((M 0).B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure ((M 0).B i)))
    (hSub:∀i,closure ((M 0).B i)⊆O.U):
    ∃q:ℕ,∃e:Fin q≃(M 0).level N₀,
      let U:=F ⁻¹' O.U
      let K:=fun i:Fin q=>originalCore (e i)
      ∃(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
        PhysicalHoles U K∧GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain U K) (physicalF U K) P h∧
        EndExhaustion (U:=U) (K:=K) P h∧
        (∀i,IsPreconnected (K i)∧IsPreconnected (K i)ᶜ∧(K i).Nontrivial)∧
        physicalDomain U K=F ⁻¹' (O.U\⋃i:ZMod p,(M 0).K i):=by
  obtain ⟨q,e,L,hUb,hUs,hC,hFull,hN⟩:=actual_thin_source_physical_holes (τ:=τ) O hd hc hp hO hJ hClosed hSub
  let V:=F ⁻¹' O.U
  let K:=fun i:Fin q=>originalCore (e i)
  have hOld:PhysicalHoles V (fun i=>closure (e i).val):=Classical.choice L
  have hProp(i:Fin q):IsCompact (K i)∧IsPreconnected (K i)∧IsPreconnected (K i)ᶜ∧(K i).Nontrivial:=
    let h:=actual_original_inverse_core R hd (e i)
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hSubK(i:Fin q):K i⊆closure (e i).val:=inter_subset_left.trans subset_closure
  let A:PhysicalHoles V K:=⟨hOld.two,hOld.openU,fun i=>(hProp i).1,
    fun i=>(hSubK i).trans (hOld.sub i),fun i j hne=>(hOld.disj i j hne).mono (hSubK i) (hSubK j)⟩
  obtain ⟨P,h,H,hY,E,hT,hTi⟩:=actual_physical_end_system A hUb hUs (fun i=>(hProp i).2.1)
    (fun i=>(hProp i).2.2.1) (fun i=>(hProp i).2.2.2)
  have hUn:(⋃i:Fin q,K i)=F ⁻¹' (⋃i:ZMod p,(M 0).K i):=by
    rw [actual_original_core_union (τ:=τ) (M:=M) hd]
    ext z;constructor
    · rintro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨e i,hi⟩
    · rintro hz;obtain ⟨Y,hY⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨e.symm Y,by simpa [K] using hY⟩
  refine ⟨q,e,P,h,A,H,E,fun i=>(hProp i).2,?_⟩
  rw [physicalDomain,hUn,preimage_diff]

end GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
