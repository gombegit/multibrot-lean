/- Recovery reconstruction: same selected finite local disk fiber
count for the actual lower proper class quotient. True physical
source low collars chosen simultaneously; target radial mark
calibrated on its own real enlarged collar. -/
module
public import GeneralMultibrot.ActualALRelativeLowerMarks
public import GeneralMultibrot.ActualALSewnLowerClassCount
public import GeneralMultibrot.ActualALSewnLargeTailMarks
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnRelativeThin
open GeneralMultibrot.ActualALRelativeAllTestTrim GeneralMultibrot.ActualALSewnRelativeTrim
open GeneralMultibrot.ActualALRelativeCoreMetrics GeneralMultibrot.ActualALFullTargetTrimRadial
open GeneralMultibrot.ActualALRelativeLowerEnvironment GeneralMultibrot.ActualALRelativeGapEndpoints
open GeneralMultibrot.ActualALSewnThinFiberBound
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALPositiveTrimGapTails
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualALRelativeLowerCount
open GeneralMultibrot.ActualALRelativeLowerMarks GeneralMultibrot.ActualALSewnLowerClassCount
open GeneralMultibrot.ActualALSewnLargeTailMarks GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALEnlargedCollarClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualALSewnUpperFrameAtlas GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveEndCompactness GeneralMultibrot.PrimitiveCanonicalProperClass
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
variable (B:PaletteGeometry A M s U)(w₀:target U.R)
variable (L:LowSystem (M.marked.B.S).S)
variable {w Wout:ℝ}(Ar:Arcs (towerPeriod 1 T'.relative (level+1)) 1 w Wout 53)
variable (arc:Ar.Arc→Arc (M.marked.B.S).P (M.marked.B.S).h)
variable (Z:AllTestTrim A M s U B w₀ L Ar arc)
local notation "p₀"=>towerPeriod 1 T'.relative (level+1)
local notation "Aₙ"=>A.time.A (s*p₀)
local notation "M₀"=>Z.thin.thin.M
local notation "H"=>M.marked.B.S.S
local notation "a"=>cuts A M s U B w₀ L Ar arc Z
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z
local notation "Vₜ"=>sourceOuter A M s U B w₀ L Ar arc Z
local notation "Kₜ"=>sourceHoles A M s U B w₀ L Ar arc Z
local notation "q₀"=>lowerQ A M s U B w₀ L Ar arc Z
local notation "v₀"=>targetPush A M s U B w₀ L Ar arc Z
local notation "J₀"=>sourceInclude A M s U B w₀ L Ar arc Z

def largeFill(i:ZMod p₀):Set ℂ:=fill (K:=targetPalette A M) (P:=(M.marked.B.S).P)
  (phase i) ((Z.trim.collars).big i)

theorem actual_large_height(i:ZMod p₀):0<(Z.trim.collars).big i∧(Z.trim.collars).big i<L.k (some (phase i)):=by
  rw[Z.trim.collarBig]
  have he:=Z.fullHalf (some (phase i))
  have he':Z.thin.thin.r i<L.k (some (phase i))/2:=by
    simpa [fullCut,phase,(ZMod.finEquiv p₀).apply_symm_apply] using he
  constructor
  · have hpos:0<Z.thin.thin.r i:=by
      simpa [fullCut,phase] using Z.fullPositive (some (phase i))
    linarith [L.pos (some (phase i))]
  · linarith [L.pos (some (phase i))]

theorem actual_large_fill_open(i:ZMod p₀):IsOpen (largeFill A M s U B w₀ L Ar arc Z i):=
  actual_fill_open B.targetHoles H (M.marked.B.S).exhaust (phase i) (actual_large_height A M s U B w₀ L Ar arc Z i).1
  ((actual_large_height A M s U B w₀ L Ar arc Z i).2.le.trans ((L.half _).trans (half_le_self ((M.marked.B.S.S).pos _).le)))

theorem actual_large_fill_exact(i:ZMod p₀):
    (Z.trim.collars).large i=Subtype.val ⁻¹'largeFill A M s U B w₀ L Ar arc Z i:=by
  rw[Z.trim.collarExact]
  unfold sewnLarge largeFill
  rw[Z.trim.collarBig]
  congr 3
  simp[cutHeight,Rbig,phase]

theorem actual_large_fill_closed(i:ZMod p₀):
    closure ((Z.thin.thin.M).V i)⊆largeFill A M s U B w₀ L Ar arc Z i:=by
  apply actual_closed_contour_subset_fill (Z.thin.thin.hR i).1 _ (Z.thin.thin.hV i) (Z.thin.thin.hFr i)
  rw[Z.trim.collarBig]
  have h:=Z.fullHalf (some (phase i))
  have h':Z.thin.thin.r i<L.k (some (phase i))/2:=by
    simpa [fullCut,phase,(ZMod.finEquiv p₀).apply_symm_apply] using h
  linarith[L.pos (some (phase i))]

/-- Choose one genuine low system on the exact source surface with
all source collars in their own enlarged inverse components. -/
theorem actual_relative_lower_low_system:
    ∃Ls:LowSystem Z.trim.bundle.S,∀k:Fin U.P.m,
      MapsTo J₀ (O Z.trim.bundle.S Ls (some k))
        (connectedComponentIn ((proj U.R)⁻¹'(Z.trim.collars).large (ov B.D w₀ M₀ (Z.thin.F k)))
          (sheetAt B.D w₀ M₀ (ov B.D w₀ M₀ (Z.thin.F k)) (diskRep B.D w₀ M₀ (Z.thin.F k)))):=by
  have hNear(k:Fin U.P.m):∃ε>0,∀z∈S (Z.trim.bundle.h (some k)),z.im<ε→
      ∀x:Xₜ,x.val=Z.trim.bundle.P (some k) z→
        J₀ x∈connectedComponentIn ((proj U.R)⁻¹'(Z.trim.collars).large (ov B.D w₀ M₀ (Z.thin.F k)))
          (sheetAt B.D w₀ M₀ (ov B.D w₀ M₀ (Z.thin.F k)) (diskRep B.D w₀ M₀ (Z.thin.F k))) :=by
    let i:=ov B.D w₀ M₀ (Z.thin.F k)
    let a':=diskRep B.D w₀ M₀ (Z.thin.F k)
    obtain ⟨U₀,hU,hK,hMem⟩:=actual_large_closed_disk_near B.D w₀ M₀ (Z.trim.collars)
      (largeFill A M s U B w₀ L Ar arc Z) (actual_large_fill_open A M s U B w₀ L Ar arc Z)
      (actual_large_fill_exact A M s U B w₀ L Ar arc Z) (actual_large_fill_closed A M s U B w₀ L Ar arc Z)
      hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg i a'
    have he:dk B.D w₀ M₀ i a'=Z.thin.F k:=diskRep_spec B.D w₀ M₀ _
    rw[he] at hK
    obtain ⟨ε,hε,hLow⟩:=(Z.trim.bundle.S.af (some k)).low U₀ (hU.mem_nhdsSet.2 hK)
    exact ⟨ε,hε,fun z hz hzi x hx=>hMem (J₀ x) (hx.symm ▸ hLow z hz hzi)⟩
  choose ε hε hNear' using hNear
  let ε':Option (Fin U.P.m)→ℝ:=fun j=>j.elim 1 ε
  obtain ⟨Ls,hLs⟩:=actual_low_system_below Z.trim.bundle.holes Z.trim.bundle.S Z.trim.bundle.Ex ε'
    (by rintro (_|k);exact one_pos;exact hε k)
  refine ⟨Ls,fun k x hx=>?_⟩
  obtain ⟨z,hz,he⟩:=hx
  exact hNear' k z (S_mono ((Ls.half _).trans (half_le_self (Z.trim.bundle.S.pos _).le)) hz)
    (hz.2.trans (hLs _)) x he.symm

theorem actual_target_push_low(i:ZMod p₀)(y:(physicalDomain (A.time.A 0).D (targetPalette A M)))(hy:y∈O H Z.small (some (phase i))):
    v₀ y∈(Z.trim.collars).large i:=by
  obtain ⟨z,hz,hEq⟩:=hy
  let j:=some (phase i)
  let r:=L.k j/2
  let z':=radialLift (radialPush (a j) r) z
  have hr:0<r:=half_pos (L.pos j)
  have hzR:z.im<r:=hz.2.trans_le (Z.smallHalf j)
  have hzL:z∈S (L.k j):=S_mono ((Z.smallHalf j).trans (half_le_self (L.pos j).le)) hz
  have haPos:0<a j:=Z.fullPositive j
  have hp:0<(r-a j)/r:=div_pos (sub_pos.2 (Z.fullHalf j)) hr
  have hzIm:z'.im=a j+(r-a j)/r*z.im:=by
    rw[show z'.im=radialPush (a j) r z.im from radialLift_im _ _,radialPush_low hr hzR.le]
  have hm:=mul_lt_mul_of_pos_left hzR hp
  rw[div_mul_cancel₀ _ hr.ne'] at hm
  have hBig:(Z.trim.collars).big i=(a j+L.k j)/2:=by
    rw[Z.trim.collarBig]
    simp[cuts,fullCut,j,phase]
  have hz':z'∈S ((Z.trim.collars).big i):=by
    refine ⟨?_,?_⟩
    · rw[hzIm];linarith only [mul_pos hp hz.1,haPos]
    · rw[hzIm,hBig];dsimp only[r] at hm ⊢;linarith only [hm,haPos]
  let y':trimmed H L (fun _=>0):=(Homeomorph.setCongr Z.trim.originalTrimEq).symm y
  have he:(Z.trim.radial y':ℂ)=(M.marked.B.S).P j z':=by
    rw[Z.trim.radialForward]
    exact radialMap_eq H L (fun _=>le_rfl) (fun i=>(Z.fullPositive i).le)
      (actual_radial_push_maps H L a (fun i=>⟨(Z.fullPositive i).le,Z.fullHalf i⟩)) hzL hEq
  have hEq':(Z.trim.collars).pr i ⟨z',hz'⟩=v₀ y:=Subtype.ext (by
    rw[Z.trim.contourExact,←he];rfl)
  exact hEq' ▸ (Z.trim.collars).prMaps i ⟨z',hz'⟩

theorem actual_relative_target_class_low(α:Ar.Arc)
    (hSrc:∀α,(arc α).e=some (phase (Ar.asrc α)))
    (γ:MarkedPath (Y:=(physicalDomain (A.time.A 0).D (targetPalette A M))) (arc α)):
    ∃r>0,∀t:J,(t:ℝ)<r→v₀ (γ.path t)∈(Z.trim.collars).large (Ar.asrc α):=by
  obtain ⟨r,hr,hR⟩:=start_collar H Z.small γ
  rw[hSrc α] at hR
  exact ⟨r,hr,fun t ht=>actual_target_push_low A M s U B w₀ L Ar arc Z (Ar.asrc α) _ (hR t ht)⟩

theorem actual_relative_lower_class_count
    (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
    (hSrc:∀α,(arc α).e=some (phase (Ar.asrc α))):
    ∃Ls:LowSystem Z.trim.bundle.S,∀k:Fin U.P.m,∀α:Ar.Arc,
      Ar.asrc α=ov B.D w₀ M₀ (Z.thin.F k)→
      {v:Seg Z.trim.bundle.S Ls | src Z.trim.bundle.S Ls v=k∧
      proj Z.trim.bundle.S Ls H L q₀ (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2
        arc hneq B.targetHoles.openDomain v=some α}.encard≤deg B.D w₀ M₀ (Z.thin.F k):=by
  obtain ⟨Ls,hNear⟩:=actual_relative_lower_low_system A M s U B w₀ L Ar arc Z
  have hCompact(C:Set (physicalDomain (A.time.A 0).D (targetPalette A M)))(hC:IsCompact C)(i:Option (Fin p₀)):
      (Subtype.val '' C)ᶜ∈physicalF (A.time.A 0).D (targetPalette A M) i:=
    actual_compact_avoids_ends (hC.image continuous_subtype_val) (fun z hz=>by obtain ⟨x,_,rfl⟩:=hz;exact x.property) i
  refine ⟨Ls,fun k α he=>?_⟩
  have hCount:=actual_lower_class_lift_count (Z.trim.collars) Z.trim.bundle.S Ls H L q₀
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 (actual_lower_q_cover A M s U B w₀ L Ar arc Z).1
    J₀ (actual_source_include_cont A M s U B w₀ L Ar arc Z)
    (actual_source_include_inj A M s U B w₀ L Ar arc Z) v₀
    (actual_lower_projection_commute A M s U B w₀ L Ar arc Z) arc hneq B.targetHoles.openDomain hCompact
    k (ov B.D w₀ M₀ (Z.thin.F k)) (diskRep B.D w₀ M₀ (Z.thin.F k)) α (hNear k)
    (he ▸ actual_relative_target_class_low A M s U B w₀ L Ar arc Z α hSrc)
  rw[diskRep_spec] at hCount
  exact hCount
end GeneralMultibrot.ActualALRelativeLowerCount
