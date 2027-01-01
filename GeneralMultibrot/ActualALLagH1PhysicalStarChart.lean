/- The original analytic sewn star used by S3 is the literal
embedded image of the TRUE normalized H1 model star, not an
independent star-shaped or QC-metric assumption. Its openness,
simple connectivity, compact-hole avoidance and actual
center-normalized Riemann chart follow from the exact chosen
physical dictionary. The entire proper H1 reference is expressed
in that SAME chart by its literal inverse.
Source recovery pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALJointSourceModelH1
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

theorem actual_AL_lag_H1_physical_star_chart
    (C:∀j:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample j))
      (actualFlower (M.S (i+1)).P.L j) (lagModelHeight A))
    (x:↥(M.Z i).X)
    (ξm ξs:C(I,ℂ))
    (hStar:∀t∈Ioo (0:I) 1,ξm t∈actualStarDisk (M.Z i).cell C x)
    (hξs:∀t∈Ioo (0:I) 1,ξs t=Z.D₀.emb ((A.support.J).symm (ξm t))):
    let Δ:=actualStarDisk (M.Z i).cell C x
    let Ω:=Z.D₀.emb '' ((A.support.J).symm '' Δ)
    let z:=Z.D₀.emb ((A.support.J).symm x)
    IsOpen Ω∧IsSimplyConnected Ω∧IsBounded Ω∧z∈Ω∧
    Ω⊆L₀.O A∧Ω⊆((A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M)∧
    ∃D:DiskCoordinates Ω z,∃v:↥(Ioo (0:ℝ) 1)→ball (0:ℂ) 1,
      Continuous v∧∀t:↥(Ioo (0:ℝ) 1),D.φ (v t)=ξs ⟨t.1,t.2.1.le,t.2.2.le⟩:=by
  intro Δ Ω z
  have hH:=lagModelHeight_pos A
  have hq:2≤T'.relative (i+1):=(T'.bound (i+1)).1
  obtain ⟨hE,_,hD,_,_⟩:=actual_state_star_disks hd hq A.support.ha (M.Z (i+1)).per hH
    (M.S i).P.L (M.S (i+1)).P.L (M.S i).geom (M.S (i+1)).geom
    (M.Z i).cell M.New M.sub C
  have hΔeq:Δ=connectedComponentIn (obstacle (Lnew:=(M.S (i+1)).P.L) (M.Z i).cell C)ᶜ x.1:=(hD x).1
  have hΔo:IsOpen Δ:=hΔeq.symm ▸ hE.isOpen_compl.connectedComponentIn
  have hΔs:IsSimplyConnected Δ:=(hD x).2
  have hx:x.1∈Δ:=by
    rw [hΔeq]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp (hΔeq ▸ hΔs.isPathConnected.nonempty))
  have hΔsub:Δ⊆flowerComplement (M.S (i+1)).P.L (lagModelHeight A):=
    hΔeq.symm ▸ star_disk_in_flowerComplement (M.Z i).cell C x
  let Ωp:=(A.support.J).symm '' Δ
  have hΩpo:IsOpen Ωp:=(A.support.J).symm.isOpenMap _ hΔo
  have hΩps:IsSimplyConnected Ωp:=(A.support.J).symm.isSimplyConnected_image.mpr hΔs
  have hΩpV:Ωp⊆lagPhysicalDisk A 0:=by
    rintro _ ⟨w,hw,rfl⟩
    change J₀ ((A.support.J).symm w)∈lagModelDisk A 0
    rw [(A.support.J).apply_symm_apply]
    simpa [lagModelDisk,outer] using (hΔsub hw).1
  have hEmb:InjOn Z.D₀.emb Ωp:=by
    apply Z.D₀.emb.injOn.mono
    rw [Z.D₀.source]
    exact hΩpV
  have hEmbD:DifferentiableOn ℂ Z.D₀.emb Ωp:=Z.D₀.diff.mono hΩpV
  have hΩo:IsOpen Ω:=by
    apply Z.D₀.emb.isOpen_image_of_subset_source hΩpo
    rw [Z.D₀.source]
    exact hΩpV
  have hΩs:IsSimplyConnected Ω:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hΩpo hΩps hEmbD hEmb
  have hΩL:Ω⊆L₀.O A:=by
    rintro _ ⟨w,hw,rfl⟩
    rw [←Z.D₀.target]
    exact Z.D₀.emb.map_source (Z.D₀.source.symm ▸ hΩpV hw)
  have hΩb:IsBounded Ω:=(A.time.A 0).Dbounded.subset (hΩL.trans (L₀.subO A))
  have hz:z∈Ω:=mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hC:relativeCoarseUnion A M⊆G.K 0:=relativeCoarseUnion_sub A M
  have hCJ:J₀ ''relativeCoarseUnion A M=⋃k,actualFlower (M.S (i+1)).P.L k:=by
    change J₀ '' (⋃j,relativeCoarsePhysical A M j)=_
    rw [image_iUnion]
    exact iUnion_congr M.packet.Cimg
  have hΩY:Ω⊆(A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M:=by
    intro w hw
    refine ⟨L₀.subO A (hΩL hw),?_⟩
    obtain ⟨v,⟨y,hy,rfl⟩,rfl⟩:=hw
    intro he
    have hv: (A.support.J).symm y∈relativeCoarseUnion A M:=(Z.D₀.compactMarks _ hC _ (hΩpV (mem_image_of_mem _ hy))).mp he
    have hy':y∈⋃k,actualFlower (M.S (i+1)).P.L k:=by
      rw [←hCJ]
      exact ⟨(A.support.J).symm y,hv,(A.support.J).apply_symm_apply _⟩
    exact (hΔsub hy).2 hy'
  obtain ⟨D⟩:=actual_disk_coordinates hΩo hΩs hΩb hz
  have hξ(t:↥(Ioo (0:ℝ) 1)):ξs ⟨t.1,t.2.1.le,t.2.2.le⟩∈Ω:=by
    let t':I:=⟨t.1,t.2.1.le,t.2.2.le⟩
    rw [hξs t' t.2]
    exact mem_image_of_mem _ (mem_image_of_mem _ (hStar t' t.2))
  let v:↥(Ioo (0:ℝ) 1)→ball (0:ℂ) 1:=
    fun t=>⟨D.ψ (ξs ⟨t.1,t.2.1.le,t.2.2.le⟩),D.ψb.mapsTo (hξ t)⟩
  have hv:Continuous v:=((D.ψd.continuousOn.comp_continuous
    (ξs.continuous.comp (continuous_subtype_val.subtype_mk _)) hξ)).subtype_mk _
  exact ⟨hΩo,hΩs,hΩb,hz,hΩL,hΩY,D,v,hv,fun t=>D.left _ (hξ t)⟩

end GeneralMultibrot.ActualALMeasuredSelection
