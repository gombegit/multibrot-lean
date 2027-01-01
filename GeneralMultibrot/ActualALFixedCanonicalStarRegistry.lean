/-
Fix the actual H1 star and its analytic inverse-sheet registry
ONCE for each selected whole canonical class. Different
literal occurrences need not have been classified using the
same intrinsic side mark. The canonical whole class fixes the
two named true coarse hosts, hence its old model star is
unique. A single actual registry can therefore be used in
all subsequent per-leaf tests of that class.

Source-only pending revalidation.
-/
module
public import GeneralMultibrot.ActualALSameGapMetricRoute
public import GeneralMultibrot.ActualPhaseAStarClassUniqueness
public import GeneralMultibrot.ActualALCanonicalGapFineLabels
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualPhaseAStarClassUniqueness GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualFinePeripheralSheetCensus
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J₀:LagH1EndAtlas A M P U Z C₁ L₀ L₁)(W₀:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J₀)(C:LagChosenModelCutCells A M)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h

structure CanonicalStarReference (k:Fin m) where
  near:Fin p₀
  far:Fin p₀
  nearEq:(a k).e=some near
  farEq:(a k).f=some far
  distinct:near≠far
  x:↥(M.Z i).X
  host0:∃l:Fin (C near).m,((C near).b l:ℂ)=x.1
  host1:∃l:Fin (C far).m,((C far).b l:ℂ)=x.1
  ζ:ProperIdealPath (h₀ (a k).e) 0 (h₀ (a k).e) univ (a k).J
  ξm:C(I,ℂ)
  ξs:C(I,ℂ)
  model0:ξm 0∈actualFlower (M.S (i+1)).P.L near
  model1:ξm 1∈actualFlower (M.S (i+1)).P.L far
  mem:∀r,ξs r∈(A.time.A 0).D
  star:∀r∈Ioo (0:I) 1,ξm r∈actualStarDisk (M.Z i).cell C x
  embed:∀r∈Ioo (0:I) 1,ξs r=J₀.D₀.emb (A.support.J.symm (ξm r))
  trace:∀r∈Ioo (0:I) 1,P₀ (a k).e (ζ.path r)=ξs r

include W₀ in
/-- Canonical reference for any actual occurrence. This can be
chosen once for a class which actually occurs at any time or
any original canonical label, before the depth tests. -/
theorem actual_AL_canonical_reference_of_occurrence
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid P₀ h₀ b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (Q:LagCanonicalGap A M P U Z C₁ L₀ L₁ J₀ C a Mrect t D q γ i₀ i₁)
    (hγ:∀r,γ r∈(A.time.A t).D):
    ∃R:CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a Q.k,R.x=Q.Ref.x:=by
  have hNe:Q.near≠Q.far:=(actual_AL_canonical_gap_fine_labels A M P U Z C₁ L₀ L₁ J₀ W₀ C a Mrect Q hγ).1
  let ξm:=actualALOrientPath Q.rev Q.Ref.ξm
  let ξs:=actualALOrientPath Q.rev Q.Ref.ξs
  obtain ⟨hMem,hEmbed,hStar,hSource0,hSource1⟩:=Q.oriented_reference_geometry
  have hHost0:∃l:Fin (C Q.near).m,((C Q.near).b l:ℂ)=Q.Ref.x.1:=by
    rw [Q.near_eq]
    cases Q.rev
    · exact Q.Ref.host0
    · exact Q.Ref.host1
  have hHost1:∃l:Fin (C Q.far).m,((C Q.far).b l:ℂ)=Q.Ref.x.1:=by
    rw [Q.far_eq]
    cases Q.rev
    · exact Q.Ref.host1
    · exact Q.Ref.host0
  have hModel0:ξm 0∈actualFlower (M.S (i+1)).P.L Q.near:=by
    rw [Q.near_eq]
    cases hrev:Q.rev
    · simpa [ξm,hrev,actualALOrientPath,actualALOrientTime] using Q.Ref.model0
    · simpa [ξm,hrev,actualALOrientPath,actualALOrientTime] using Q.Ref.model1
  have hModel1:ξm 1∈actualFlower (M.S (i+1)).P.L Q.far:=by
    rw [Q.far_eq]
    cases hrev:Q.rev
    · simpa [ξm,hrev,actualALOrientPath,actualALOrientTime] using Q.Ref.model1
    · simpa [ξm,hrev,actualALOrientPath,actualALOrientTime] using Q.Ref.model0
  exact ⟨⟨Q.near,Q.far,Q.e_eq,Q.f_eq,hNe,Q.Ref.x,hHost0,hHost1,Q.ζ,ξm,ξs,
    hModel0,hModel1,hMem,hStar,fun r hr=>hEmbed r,Q.refTrace⟩,rfl⟩

/-- The same whole canonical class fixes its actual old model
star, independently of intrinsic side choice or orientation. -/
theorem actual_AL_canonical_star_unique {k:Fin m}
    (R S:CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a k):R.x=S.x:=by
  have he:R.near=S.near:=Option.some.inj (R.nearEq.symm.trans S.nearEq)
  have hf:R.far=S.far:=Option.some.inj (R.farEq.symm.trans S.farEq)
  exact (actual_state_two_flower_star_unique hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub C R.distinct R.host0 R.host1
    S.ξm (he.symm ▸ S.model0) (hf.symm ▸ S.model1) S.star).symm

variable (Wset:Finset (Fin m))(t:ℕ)(D:RelativeFineTimeData A M t)
local notation "Xf" => actualSewnFineDomain A M t D
local notation "Kf" => fun l:Fin D.P.m=>actualSewnFineHole A M t D l
local notation "Gf" => D.R.G
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q (A.time.A t))
variable (B:WideSheetFamily (X:=(actualSewnFineDomain A M t D)) (F:=(D.R.G)) (e:=d^t) a Mrect Wset)
    (k:Wset)(Ref:CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a k.val)
local notation "Δ" => actualStarDisk (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i)) C Ref.x
local notation "Ω" => J₀.D₀.emb ''(A.support.J.symm ''Δ)

structure FixedClassSheetRegistry where
  W:Fin (d^t)→Set ℂ
  z:Fin (d^t)→ℂ
  βstar:Fin (d^t)→PrimitiveProperHomotopyTails.J→Xf
  geometry:∀l,z l∈W l∧Gf (z l)=J₀.D₀.emb (A.support.J.symm Ref.x.1)∧
    W l=connectedComponentIn (Xf∩Gf⁻¹'Ω) (z l)∧
    (∀w∈W l,Gf w=J₀.D₀.emb (A.support.J.symm Ref.x.1)→w=z l)∧
    Mod ''W l=connectedComponentIn (((criticalIter d A.support.a)^[t])⁻¹'Δ) (Mod (z l))∧
    (criticalIter d A.support.a)^[t] (Mod (z l))=Ref.x.1
  complete:∀w∈Xf∩Gf⁻¹'Ω,∃!l:Fin (d^t),w∈W l
  anchor:∀l,∃H:I×PrimitiveProperHomotopyTails.J→Xf,IsProperMap H∧
    (∀r:PrimitiveProperHomotopyTails.J,(H (0,r):ℂ)=B.Q k l ((((Mrect k.val).M.R.W/2:ℝ):ℂ)+(r.1:ℂ)*Complex.I))∧
    ∀r:PrimitiveProperHomotopyTails.J,H (1,r)=βstar l r
  test:∀(γ:C(I,ℂ))(i₀ i₁:Fin D.P.m),γ 0∈Kf i₀→γ 1∈Kf i₁→
    ∀{u v:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(vd:DifferentiableOn ℝ v Ipar),
    (∀r:PrimitiveProperHomotopyTails.J,γ ⟨r.1,r.2.1.le,r.2.2.le⟩=v r)→
    MapsTo u Ipar (Bx (Mrect k.val).M.R.W)→MapsTo v Ipar Xf→
    (∀r∈Ipar,Gf (v r)=ActualALWideSheetAtlas.k a Mrect Wset k (u r))→
    ∀{x₀ y₀:ℝ},x₀∈Icc 2 ((Mrect k.val).M.R.W-2)→y₀∈Ioo 0 (Mrect k.val).M.R.W→
    Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x₀:ℂ))→Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y₀:ℂ)+Complex.I))→
    ∃l:Fin (d^t),(∀r∈Ipar,v r=B.L k l (u r))∧
      1≤length (smoothCurve v vd.continuousOn) (B.ρ k l)∧
      ∃β ψ:C(I,ℂ),(∀r,β r∈(A.time.A t).D)∧(∀r,Gf (β r)=Ref.ξs r)∧
        (∀r:PrimitiveProperHomotopyTails.J,β ⟨r.1,r.2.1.le,r.2.2.le⟩=(βstar l r:ℂ))∧
        β 0∈Kf i₀∧β 1∈Kf i₁∧(∀r,ψ r=Mod (β r))∧
        ψ 0∈D.P.L i₀∧ψ 1∈D.P.L i₁∧
        (∀r∈Ioo (0:I) 1,β r∈W l)∧
        ∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn (((criticalIter d A.support.a)^[t])⁻¹'Δ) (Mod (z l))

theorem actual_AL_fixed_canonical_sheet_registry
    (Lt:LagEmbeddedDisk A t)(hw:5<(Mrect k.val).M.R.W):
    Nonempty (FixedClassSheetRegistry A M P U Z C₁ L₀ L₁ J₀ C a Mrect Wset t D B k Ref):=by
  obtain ⟨W,z,β,hW,hCover,hAnchor,hTest⟩:=actual_AL_lag_H1_prescribed_wide_reference
    A M P U Z C₁ L₀ L₁ J₀ a Mrect Wset t D Lt B k hw C Ref.x Ref.ζ Ref.ξm Ref.ξs
    Ref.mem Ref.star Ref.embed Ref.trace
  exact ⟨⟨W,z,β,hW,hCover,hAnchor,hTest⟩⟩

/-- Fix the registry on all classes which ACTUALLY have a
reference. The family shares its canonical shapes and the
same analytic sheet atlas at one actual tested depth. -/
theorem actual_AL_all_fixed_sheet_registries
    (Lt:LagEmbeddedDisk A t)(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (J:Finset Wset)(hR:∀k∈J,Nonempty (CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a k.val)):
    ∃R:∀k:J,CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a k.val.val,
      ∀k:J,Nonempty (FixedClassSheetRegistry A M P U Z C₁ L₀ L₁ J₀ C a Mrect Wset t D B k.val (R k)):=by
  let R:∀k:J,CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a k.val.val:=fun k=>Classical.choice (hR k.val k.property)
  exact ⟨R,fun k=>actual_AL_fixed_canonical_sheet_registry A M P U Z C₁ L₀ L₁ J₀ C a Mrect Wset t D B k.val (R k) Lt (hw k.val)⟩

end GeneralMultibrot.ActualALMeasuredSelection
