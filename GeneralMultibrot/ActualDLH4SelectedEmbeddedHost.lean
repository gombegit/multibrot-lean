/- The original analytic sewn HOST used by the H4 reference is the literal
embedded image of the TRUE normalized H1 model star, not an
independent star-shaped or QC-metric assumption. Its openness,
simple connectivity, compact-hole avoidance and actual
center-normalized Riemann chart follow from the exact chosen
physical dictionary. The entire proper H1 reference is expressed
in that SAME chart by its literal inverse.
Source recovery pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALLagH1PhysicalStarChart
public import GeneralMultibrot.ActualDLH4SelectedHostRingTransport
public import GeneralMultibrot.ActualDLH4EmbeddedFineLowCollarLocal
public import GeneralMultibrot.ActualDLReferencePhysicalStarHosts
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALInnerFixedStarHost GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (Z:LagH1EndAtlas A M R U C₀ C₁ L₀ L₁)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "J₀"=>A.support.J
local notation "B₀"=>A.time.A 0

theorem actual_H4_selected_embedded_host
    (i₀:Fin p):
    let Ω:=cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample i₀)
    let Uphys:=(J₀).symm '' Ω
    let O:=Z.D₀.emb '' Uphys
    let Kphys:=relativeCoarsePhysical A M i₀
    let K:=(B₀).H ''Kphys
    IsOpen O∧IsSimplyConnected O∧Bornology.IsBounded O∧K⊆O∧
      O\K⊆(B₀).D\(B₀).H ''relativeCoarseUnion A M∧
      ∃C:RingCoordinates O K,∃RC:ReflectedOrdinaryEnd C.theta C.P C.h,
        Nonempty (EndTransport C.P (M.marked.B.S.P (some i₀)) id C.h (M.marked.B.S.h (some i₀))):=by
  intro Ω Uphys O Kphys K
  have hΩ:TauCeti.IsJordanDomain Ω:=(M.Z i).cell.jordan i₀
  have hSub:Ω⊆lagModelDisk A 0:=by
    intro z hz
    have he:=connectedComponentIn_subset _ _ hz
    have h:greenPotential d A.support.a z<lagModelHeight A:=lt_of_not_ge (fun h=>he (Or.inr h))
    simpa [lagModelDisk] using h
  have hPhys:Uphys⊆lagPhysicalDisk A 0:=by
    rintro _ ⟨z,hz,rfl⟩
    change J₀ ((J₀).symm z)∈lagModelDisk A 0
    rw [(J₀).apply_symm_apply]
    exact hSub hz
  have hUo:IsOpen Uphys:=(J₀).symm.isOpenMap _ hΩ.isOpen
  have hUs:IsSimplyConnected Uphys:=(J₀).symm.isSimplyConnected_image.mpr hΩ.isSimplyConnected
  have hEmb:InjOn Z.D₀.emb Uphys:=by
    apply Z.D₀.emb.injOn.mono
    rw [Z.D₀.source]
    exact hPhys
  have hEmbD:DifferentiableOn ℂ Z.D₀.emb Uphys:=Z.D₀.diff.mono hPhys
  have hOo:IsOpen O:=by
    apply Z.D₀.emb.isOpen_image_of_subset_source hUo
    rw [Z.D₀.source]
    exact hPhys
  have hOs:IsSimplyConnected O:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    hUo hUs hEmbD hEmb
  have hOL:O⊆L₀.O A:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [←Z.D₀.target]
    exact Z.D₀.emb.map_source (Z.D₀.source.symm ▸ hPhys hz)
  have hOb:IsBounded O:=(B₀).Dbounded.subset (hOL.trans (L₀.subO A))
  have hQ:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per
    (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  have hKO:K⊆O:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzM:J₀ z∈actualFlower (M.S (i+1)).P.L i₀:=M.packet.Cimg i₀ ▸ mem_image_of_mem _ hz
    have hzΩ:J₀ z∈Ω:=(hQ i₀).2.2.2.2.2.2 hzM
    have hzU:z∈Uphys:=⟨J₀ z,hzΩ,(J₀).symm_apply_apply _⟩
    have hzMark:Z.D₀.emb z∈K:=(Z.D₀.compactMarks _ (M.marked.coarseSub i₀) _ (hPhys hzU)).mpr hz
    obtain ⟨w,hw,he⟩:=hzMark
    have hEq:w=z:=by
      change id w = z
      rw [←(B₀).QH ((B₀).KV (M.marked.coarseSub i₀ hw)),Function.comp_apply,he]
      exact Z.D₀.rel _ (hPhys hzU)
    rw [←hEq,he]
    exact mem_image_of_mem _ hzU
  have hUY:O\K⊆(B₀).D\(B₀).H ''relativeCoarseUnion A M:=by
    rintro w ⟨⟨z,hz,rfl⟩,hoff⟩
    refine ⟨L₀.subO A (hOL (mem_image_of_mem _ hz)),?_⟩
    intro hBad
    have hzBad:z∈relativeCoarseUnion A M:=
      (Z.D₀.compactMarks _ (relativeCoarseUnion_sub A M) _ (hPhys hz)).mp hBad
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzBad
    have hjM:J₀ z∈actualFlower (M.S (i+1)).P.L j:=M.packet.Cimg j ▸ mem_image_of_mem _ hj
    have hjCell:J₀ z∈cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample j):=(hQ j).2.2.2.2.2.2 hjM
    have hiCell:J₀ z∈Ω:=by
      obtain ⟨v,hv,rfl⟩:=hz
      rwa [(J₀).apply_symm_apply]
    have hjEq:j=i₀:=by
      by_contra hNe
      exact disjoint_left.1 ((M.Z i).cell.disjoint hNe) hjCell hiCell
    exact hoff ((Z.D₀.compactMarks _ (M.marked.coarseSub i₀) _ (hPhys hz)).mpr (hjEq ▸ hj))
  have hKc:IsCompact K:=(M.marked.coarse.compact i₀).image (B₀).H.continuous
  have hKp:IsPreconnected K:=(B₀).H.isPreconnected_image.mpr (M.marked.coarse.conn i₀)
  have hKf:IsPreconnected Kᶜ:=by
    rw [←Set.image_compl_eq (B₀).H.bijective]
    exact (B₀).H.isPreconnected_image.mpr (M.marked.coarse.full i₀)
  have hKn:K.Nontrivial:=(M.marked.coarse.nontrivial i₀).image (B₀).H.injective
  let Aend:=M.marked.B.S.Uend i₀
  have hYeq:physicalDomain (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k)=(B₀).D\(B₀).H ''relativeCoarseUnion A M:=by
    simp [physicalDomain,relativeCoarseUnion,image_iUnion]
  have hUY':O\K⊆physicalDomain (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k):=hYeq.symm ▸ hUY
  have hYK:physicalDomain (B₀).D (fun k=>(B₀).H ''relativeCoarsePhysical A M k)⊆Kᶜ:=
    fun _ hz he=>hz.2 (mem_iUnion.2 ⟨i₀,he⟩)
  obtain ⟨C,RC,he,_,_⟩:=actual_H4_selected_host_ring_transport hOo hOs hOb hKc hKp hKf hKn hKO hUY' hYK Aend
  exact ⟨hOo,hOs,hOb,hKO,hUY,C,RC,he⟩

/-- Same actual selected H1 star intersection with the embedded
old host is connected; prove by the literal CutCell sector and
injective common embedded-disk chart. -/
theorem actual_H4_selected_embedded_host_star_connected
    (C:∀j:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample j))
      (actualFlower (M.S (i+1)).P.L j) (lagModelHeight A))
    (x:↥(M.Z i).X)(i₀:Fin p)(j:Fin (C i₀).m)(hj:((C i₀).b j:ℂ)=x.val)
    (hΔ:actualStarDisk (M.Z i).cell C x⊆lagModelDisk A 0)
    (hAvoid:Disjoint (Z.D₀.emb '' ((J₀).symm '' actualStarDisk (M.Z i).cell C x))
      ((B₀).H ''relativeCoarsePhysical A M i₀)):
    let Ω:=cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample i₀)
    let D:=Z.D₀.emb '' ((J₀).symm '' actualStarDisk (M.Z i).cell C x)
    let O:=Z.D₀.emb '' ((J₀).symm '' Ω)
    IsPreconnected (D∩(O\(B₀).H ''relativeCoarsePhysical A M i₀)):=by
  intro Ω D O
  let Δ:=actualStarDisk (M.Z i).cell C x
  let F:=Z.D₀.emb∘(J₀).symm
  have hΩ:Ω⊆lagModelDisk A 0:=by
    intro z hz
    have he:=connectedComponentIn_subset _ _ hz
    have h:greenPotential d A.support.a z<lagModelHeight A:=lt_of_not_ge (fun h=>he (Or.inr h))
    simpa [lagModelDisk] using h
  have hPhys:MapsTo (J₀).symm (lagModelDisk A 0) (lagPhysicalDisk A 0):=by
    intro z hz
    change J₀ ((J₀).symm z)∈lagModelDisk A 0
    rwa [(J₀).apply_symm_apply]
  have hχ:ContinuousOn F (lagModelDisk A 0):=
    Z.D₀.diff.continuousOn.comp (J₀).symm.continuous.continuousOn hPhys
  have hInj:InjOn F (lagModelDisk A 0):=by
    intro u hu v hv he
    apply (J₀).symm.injective
    apply Z.D₀.emb.injOn
    · rw [Z.D₀.source];exact hPhys hu
    · rw [Z.D₀.source];exact hPhys hv
    · exact he
  have hZ:D=F ''Δ:=by unfold D; rw [←image_comp]
  have hO:O=F ''Ω:=by unfold O; rw [←image_comp]
  have hEq:D∩(O\(B₀).H ''relativeCoarsePhysical A M i₀)=F ''(Δ∩Ω):=by
    rw [hZ,hO]
    apply subset_antisymm
    · rintro z ⟨⟨u,hu,rfl⟩,⟨⟨v,hv,he⟩,_⟩⟩
      have huv:v=u:=hInj (hΩ hv) (hΔ hu) he
      exact ⟨u,⟨hu,huv ▸ hv⟩,rfl⟩
    · rintro z ⟨u,hu,rfl⟩
      refine ⟨mem_image_of_mem _ hu.1,mem_image_of_mem _ hu.2,?_⟩
      exact fun h=>disjoint_left.1 hAvoid (hZ.symm.subset (mem_image_of_mem F hu.1)) h
  have hSector:Δ∩Ω=(C i₀).sector j:=actual_AL_star_host_unique_sector (M.Z i).cell C i₀ x j hj
  have hConn:IsPreconnected (Δ∩Ω):=by
    rw [hSector]
    exact ((C i₀).sectorSC j).isPathConnected.isConnected.isPreconnected
  rw [hEq]
  exact hConn.image _ (hχ.mono (inter_subset_left.trans hΔ))

/-- WHOLE fine low strip lies in the actual embedded target host
for the fixed inclusion at the very same time and original phase. -/
theorem actual_H4_lagged_fine_low_in_selected_host (t:ℕ)(i₀:Fin p)
    {Ephys X Y':Set ℂ}{P₁:ℂ→ℂ}{h:ℝ}
    (Bend:AF X (𝓝ˢ ((A.time.A t).H ''Ephys)) P₁ h)
    (hE:Ephys⊆G.K t)(hE₀:Ephys⊆G.K 0)
    (hHost:Ephys⊆(J₀).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample i₀))
    (hInc:MapsTo (A.time.incAt 0 t (Nat.zero_le _)).G X Y')
    (hY':Y'⊆(B₀).D∩(B₀).Q⁻¹'(relativeCoarsePhysical A M i₀)ᶜ):
    ∃r∈Ioo 0 h,∀z∈S r,(A.time.incAt 0 t (Nat.zero_le _)).G (P₁ z)∈
      (Z.D₀.emb ''((J₀).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample i₀)))\
        ((B₀).H ''relativeCoarsePhysical A M i₀):=by
  let Ω:=(J₀).symm ''cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample i₀)
  let O:=Z.D₀.emb ''Ω
  let Kphys:=relativeCoarsePhysical A M i₀
  let Inc:=A.time.incAt 0 t (Nat.zero_le _)
  let Wloc:=lagPhysicalDisk A 0∩(B₀).H⁻¹'(L₀.O A)
  have hΩ:IsOpen Ω:=(J₀).symm.isOpenMap _ ((M.Z i).cell.jordan i₀).isOpen
  have hLoc:IsOpen Wloc:=(actual_lag_physical_disk_geometry A 0).1.inter
    ((L₀.openO).preimage (B₀).H.continuous)
  have hEloc:Ephys⊆Wloc:=by
    intro z hz
    refine ⟨(actual_lag_physical_disk_geometry A 0).2.2.2.1 (hE₀ hz),?_⟩
    exact L₀.cap ((B₀).HC ▸ mem_image_of_mem _ (hE₀ hz))
  have hW:(B₀).H '' ((Ω∩Inc.O∩(A.time.A t).V∩(B₀).V∩Wloc)\Kphys)⊆O\(B₀).H ''Kphys:=by
    rintro z ⟨u,hu,rfl⟩
    have hUΩ:u∈Ω:=hu.1.1.1.1.1
    have hUV:u∈(B₀).V:=hu.1.1.2
    have hUl:u∈Wloc:=hu.1.2
    have hEq:Z.D₀.emb u=(B₀).H u:=
      (congrArg Z.D₀.emb ((B₀).QH hUV).symm).trans (Z.D₀.inv _ hUl.2)
    refine ⟨hEq ▸ mem_image_of_mem _ hUΩ,?_⟩
    rintro ⟨v,hv,he⟩
    exact hu.2 (((B₀).H.injective he) ▸ hv)
  exact actual_H4_embedded_fine_low_collar_with_local (A.time.A t) B₀ Inc Bend
    hE hE₀ hHost hΩ hLoc hEloc hInc hY' hW

end GeneralMultibrot.ActualALMeasuredSelection
