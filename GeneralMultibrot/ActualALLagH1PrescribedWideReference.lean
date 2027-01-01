/- Concrete S3 assembly on the already chosen S4 wide-sheet atlas.
One H1 star, one actual analytic disk, one prescribed Q/L/ρ sheet
family, all its physical inverse stars and proper references. Every
literal surviving noncorner gap receives its SAME metric sheet and a
completed reference at the exact model inverse point. No new metric
density, no independent selection per leaf. Source pending check. -/
module
public import GeneralMultibrot.ActualALLagH1SelectedRegistryModelReference
public import GeneralMultibrot.ActualALPrescribedMetricStarRegistry
public import GeneralMultibrot.ActualALWideSheetAtlas

@[expose] public section
open Set Filter Topology Complex Function Bornology Metric unitInterval MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALPrescribedMetricStarRegistry GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4400000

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
local notation "g"=>criticalIter d A.support.a
local notation "Ipar"=>Ioo (0:ℝ) 1
local notation "K₀"=>fun k:Fin p=>GeneralMultibrot.ActualFilledEndData.FilledEnd.H B₀ ''relativeCoarsePhysical A M k
local notation "Y₀"=>physicalDomain (GeneralMultibrot.ActualFilledEndData.FilledEnd.D B₀) K₀

theorem actual_AL_lag_H1_target_domain_eq:
    Y₀=(A.time.A 0).D\((A.time.A 0).H ''relativeCoarseUnion A M):=by
  change (A.time.A 0).D \ (⋃k,(A.time.A 0).H ''relativeCoarsePhysical A M k)=_
  rw [relativeCoarseUnion,image_iUnion]

theorem actual_AL_lag_H1_target_compact_avoid (C:Set ℂ)(hC:IsCompact C)(hCY:C⊆Y₀)
    (f:Option (Fin p)):Cᶜ∈physicalF (A.time.A 0).D K₀ f:=by
  cases f with
  | none=>exact ⟨C, hCY.trans sdiff_subset,hC,subset_rfl⟩
  | some k=>
    apply hC.isClosed.isOpen_compl.mem_nhdsSet.mpr
    intro w hw hIn
    exact (hCY hIn).2 (mem_iUnion.2 ⟨k,hw⟩)

theorem actual_AL_lag_H1_model_star_in_disk
    (C:∀k:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))
      (actualFlower (M.S (i+1)).P.L k) (lagModelHeight A))
    (x:↥(M.Z i).X):
    x.1∈actualStarDisk (M.Z i).cell C x∧
      actualStarDisk (M.Z i).cell C x⊆lagModelDisk A 0:=by
  obtain ⟨_,_,hD,_,_⟩:=actual_state_star_disks hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub C
  have hEq:actualStarDisk (M.Z i).cell C x=
      connectedComponentIn (obstacle (Lnew:=(M.S (i+1)).P.L) (M.Z i).cell C)ᶜ x.1:=(hD x).1
  constructor
  · rw [hEq]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp (hEq ▸ (hD x).2.isPathConnected.nonempty))
  · rw [hEq]
    intro y hy
    change greenPotential d A.support.a y < lagModelHeight A / (d:ℝ)^0
    rw [pow_zero,div_one]
    exact lt_of_not_ge (star_disk_in_flowerComplement (M.Z i).cell C x hy).1

variable {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))(Wset:Finset (Fin m))

theorem actual_AL_lag_H1_prescribed_wide_reference
    (t:ℕ)(D:RelativeFineTimeData A M t)(Lt:LagEmbeddedDisk A t)
    (B:WideSheetFamily (X:=actualSewnFineDomain A M t D) (F:=D.R.G) (e:=d^t) a Mrect Wset)
    (k:Wset)(hw:5<(Mrect k.val).M.R.W)
    (C:∀l:Fin p,CutCell hd A.support.a (M.Z i).X
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample l))
      (actualFlower (M.S (i+1)).P.L l) (lagModelHeight A))
    (x:↥(M.Z i).X)
    (ζ:ProperIdealPath (M.marked.B.S.h (a k.val).e) 0
      (M.marked.B.S.h (a k.val).e) univ (a k.val).J)
    (ξm ξs:C(I,ℂ))(hξ:∀r,ξs r∈(A.time.A 0).D)
    (hStar:∀r∈Ioo (0:I) 1,ξm r∈actualStarDisk (M.Z i).cell C x)
    (hξs:∀r∈Ioo (0:I) 1,ξs r=Z.D₀.emb ((A.support.J).symm (ξm r)))
    (hTrace:∀r∈Ioo (0:I) 1,M.marked.B.S.P (a k.val).e (ζ.path r)=ξs r):
    let Δ:=actualStarDisk (M.Z i).cell C x
    let Ω:=Z.D₀.emb '' ((A.support.J).symm '' Δ)
    let P:=J₀∘(A.time.A t).Q
    ∃W:Fin (d^t)→Set ℂ,∃z:Fin (d^t)→ℂ,∃βstar:Fin (d^t)→J→actualSewnFineDomain A M t D,
      (∀l,z l∈W l∧D.R.G (z l)=Z.D₀.emb ((A.support.J).symm x.1)∧
        W l=connectedComponentIn (actualSewnFineDomain A M t D∩D.R.G⁻¹'Ω) (z l)∧
        (∀w∈W l,D.R.G w=Z.D₀.emb ((A.support.J).symm x.1)→w=z l)∧
        P '' W l=connectedComponentIn ((g^[t])⁻¹'Δ) (P (z l))∧g^[t] (P (z l))=x.1)∧
      (∀w∈actualSewnFineDomain A M t D∩D.R.G⁻¹'Ω,∃!l:Fin (d^t),w∈W l)∧
      (∀l,∃H:I×J→actualSewnFineDomain A M t D,IsProperMap H∧
        (∀r:J,(H (0,r):ℂ)=B.Q k l ((((Mrect k.val).M.R.W/2:ℝ):ℂ)+(r.1:ℂ)*Complex.I))∧
        ∀r:J,H (1,r)=βstar l r)∧
      ∀(γ:C(I,ℂ))(i₀ i₁:Fin D.P.m),
        γ 0∈actualSewnFineHole A M t D i₀→γ 1∈actualSewnFineHole A M t D i₁→
      ∀{u v:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(vd:DifferentiableOn ℝ v Ipar),
        (∀r:J,γ ⟨r.1,r.2.1.le,r.2.2.le⟩=v r)→
        MapsTo u Ipar (Bx (Mrect k.val).M.R.W)→MapsTo v Ipar (actualSewnFineDomain A M t D)→
        (∀r∈Ipar,D.R.G (v r)=ActualALWideSheetAtlas.k a Mrect Wset k (u r))→
        ∀{x₀ y₀:ℝ},x₀∈Icc 2 ((Mrect k.val).M.R.W-2)→y₀∈Ioo 0 (Mrect k.val).M.R.W→
          Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x₀:ℂ))→Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y₀:ℂ)+Complex.I))→
          ∃l:Fin (d^t),(∀r∈Ipar,v r=B.L k l (u r))∧
            1≤length (smoothCurve v vd.continuousOn) (B.ρ k l)∧
            ∃β ψ:C(I,ℂ),(∀r,β r∈(A.time.A t).D)∧(∀r,D.R.G (β r)=ξs r)∧
              (∀r:J,β ⟨r.1,r.2.1.le,r.2.2.le⟩=(βstar l r:ℂ))∧
              β 0∈actualSewnFineHole A M t D i₀∧β 1∈actualSewnFineHole A M t D i₁∧
              (∀r,ψ r=P (β r))∧ψ 0∈D.P.L i₀∧ψ 1∈D.P.L i₁∧
              (∀r∈Ioo (0:I) 1,β r∈W l)∧
              (∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn ((g^[t])⁻¹'Δ) (P (z l))):=by
  classical
  intro Δ Ω P
  obtain ⟨hx,hΔ⟩:=actual_AL_lag_H1_model_star_in_disk A M C x
  obtain ⟨hΩo,hΩs,hΩb,hz,hΩL,hΩY,Dchart,w,wc,hwref⟩:=
    actual_AL_lag_H1_physical_star_chart A M R U C₀ C₁ L₀ L₁ Z C x ξm ξs hStar hξs
  have hΩY':Ω⊆Y₀:= (actual_AL_lag_H1_target_domain_eq A M).symm ▸ hΩY
  have hMaps:MapsTo Dchart.φ (ball (0:ℂ) 1) Y₀:=Dchart.φb.mapsTo.mono_right hΩY'
  have hφ:Dchart.φ '' (ball (0:ℂ) 1)=Ω:=Dchart.φb.image_eq
  have hRef(r:J):Dchart.φ (w r)=M.marked.B.S.P (a k.val).e (ζ.path ⟨r.1,r.2.1.le,r.2.2.le⟩):=
    (hwref r).trans (hTrace _ r.2).symm
  let X:=actualSewnFineDomain A M t D
  have hX:IsOpen X:=(actual_AL_selected_fine_physical_holes A M t D).openDomain
  have hXd:X⊆(A.time.A t).D:=sdiff_subset
  obtain ⟨W,z,βstar,hW,hCover,hβ,hGain⟩:=actual_prescribed_metric_star_registry
    (Mrect k.val)
    (fun S hS hSY=>⟨actual_AL_lag_H1_target_compact_avoid A M S hS hSY (a k.val).e,
      actual_AL_lag_H1_target_compact_avoid A M S hS hSY (a k.val).f⟩) hw
    hX (D.R.diff.mono hXd) D.reg D.f D.cover D.fibers
    isOpen_ball (convex_ball _ _) Dchart.φd hMaps Dchart.φb.injOn (mem_ball_self one_pos)
    ζ w wc hRef (B.Q k) (B.L k) (B.ρ k)
    (B.trimLift k) (fun r s h=>B.disj k h) (B.full k) (B.fullLift k) (B.gain k)
  have hW'(l:Fin (d^t)):z l∈W l∧D.R.G (z l)=Z.D₀.emb ((A.support.J).symm x.1)∧
      W l=connectedComponentIn (X∩D.R.G⁻¹'Ω) (z l)∧
      ∀w∈W l,D.R.G w=Z.D₀.emb ((A.support.J).symm x.1)→w=z l:=by
    simpa only [hφ,Dchart.φ0] using hW l
  have hCen(l:Fin (d^t)):g^[t] (P (z l))=x.1∧
      P '' W l=connectedComponentIn ((g^[t])⁻¹'Δ) (P (z l)):=by
    have hXeq:X=(A.time.A t).D\((A.time.A t).H ''relativeTimeObstacle A M t):=actual_AL_selected_fine_domain_eq A M t D
    have hIn:z l∈X:= (connectedComponentIn_subset (X∩D.R.G⁻¹'Ω) (z l) ((hW' l).2.2.1.le (hW' l).1)).1
    have hIn':z l∈(A.time.A t).D\((A.time.A t).H ''relativeTimeObstacle A M t):=hXeq.le hIn
    obtain ⟨_,_,_,hImg,hCen⟩:=
      actual_AL_lag_H1_inverse_star_component A M R U C₀ C₁ L₀ L₁ Z t Lt D.R hΔ hΩY hIn' hx (hW' l).2.1
    refine ⟨hCen,?_⟩
    rw [(hW' l).2.2.1,hXeq]
    exact hImg
  refine ⟨W,z,βstar,fun l=>⟨(hW' l).1,(hW' l).2.1,(hW' l).2.2.1,
    (hW' l).2.2.2,(hCen l).2,(hCen l).1⟩,?_,?_,?_⟩
  · simpa only [hφ] using hCover
  · intro l
    obtain ⟨_,_,_,H,hHp,hH0,hH1⟩:=hβ l
    exact ⟨H,hHp,hH0,hH1⟩
  intro γ i₀ i₁ hi₀ hi₁ u v ud vd hγ um vm hRel x₀ y₀ hx₀ hy₀ h0 h1
  obtain ⟨l,hPath,hLen,D₁,D₁p,D₁0,D₁1⟩:=hGain ud vd um vm hRel hx₀ hy₀ h0 h1
  obtain ⟨βc,βW,βProj,D₂,D₂p,D₂0,D₂1⟩:=hβ l
  have hProj(r:J):D.R.G (βstar l r)=ξs ⟨r.1,r.2.1.le,r.2.2.le⟩:=
    (βProj r).trans (hTrace _ r.2)
  let Good:Fin (d^t)→Prop:=fun h=>1≤length (smoothCurve v vd.continuousOn) (B.ρ k h)
  obtain ⟨β,ψ,_,hβD,hβEq,hβstar,hi,hj,hψ,hψi,hψj,hβW,hψW,_,_,_⟩:=
    actual_AL_lag_H1_selected_registry_model_reference A M R U C₀ C₁ L₀ L₁ Z t D Lt hΔ hΩY hx
      (hW' l).2.2.1 (hW' l).1 (hW' l).2.1 γ ξs hξ hi₀ hi₁
      (B.Q k) Good l hLen ((Mrect k.val).M.R.W/2) βstar βc hProj βW D₁ D₂ D₁p D₂p
      (fun r=>(D₁0 r).trans (hγ r).symm) D₁1 D₂0 D₂1
  exact ⟨l,hPath,hLen,β,ψ,hβD,hβEq,hβstar,hi,hj,hψ,hψi,hψj,hβW,hψW⟩

end GeneralMultibrot.ActualALMeasuredSelection
