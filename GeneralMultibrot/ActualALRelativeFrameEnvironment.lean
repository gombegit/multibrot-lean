/- Recovery reconstruction: choose the actual thin frame marked
end system on the same physical target trim, small enough for the
true positive ring geometry. Source and target maps commute exactly.
Arbitrary proper upper segment ends project to literal source marks. -/
module
public import GeneralMultibrot.ActualALRelativeEscapeContactProvider
public import GeneralMultibrot.ActualALSewnUpperLiteralEnds
public import GeneralMultibrot.ActualALSewnFrameAtlas
public import GeneralMultibrot.ActualALSewnUpperOuterSafety
public import GeneralMultibrot.ActualALSewnActualTinyPoint
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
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
open GeneralMultibrot.ActualALRelativeLowerCount GeneralMultibrot.ActualALSewnFrameMeasure
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperFullTails
open GeneralMultibrot.ActualALSewnUpperOuterSafety GeneralMultibrot.ActualALSewnUpperMarkedEnds
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperRim
open GeneralMultibrot.ActualALSewnUpperFrameLabels GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualALSewnUpperSegmentFields GeneralMultibrot.ActualALSewnActualTinyPoint
namespace GeneralMultibrot.ActualALRelativeFrameEnvironment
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
local notation "Q"=>Z.trim.collars
local notation "v₀"=>targetPush A M s U B w₀ L Ar arc Z
local notation "J₀"=>sourceInclude A M s U B w₀ L Ar arc Z

local instance targetLPC {d' t' e':ℕ}{c':ℂ}{Y Y' K K':Set ℂ}
    {A':FilledEnd Y K}{B':FilledEnd Y' K'}
    {R':ActualPeriodicPhysicalFullTower.MarkedReturn A' B' ((criticalIter d' c')^[t']) e'}:
    LocallyPathConnectedSpace (target R'):=by
  have hV:(PolynomialCovering.criticalValueSet d' c' t').Finite:=
    (Set.finite_Icc 1 t').image (criticalOrbit d' c')
  have hP:(punctures R').Finite:=(hV.subset inter_subset_right).image B'.H
  exact (B'.Dopen.sdiff hP.isClosed).locallyPathConnectedSpace
variable {n:ℕ}(u:Fin (n+1)≃Sheet w₀)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
local notation "Yₜ"=>trimmed H L a
local notation "S₁"=>upper u Yₜ
local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
variable (Ls:LowSystem Z.trim.bundle.S)
def upperQ:S₁→(physicalDomain (A.time.A 0).D (targetPalette A M)):=qFrame u H L a Z.trim.radial Z.trim.originalTrimEq
  (actual_target_thin_regular A M s U B w₀ L Ar arc Z)
def upperF:S₁→Xₜ:=factorThin u Yₜ Xₜ
  (actual_source_thin_regular A M s U B w₀ L Ar arc Z) (actual_source_thin_iff A M s U B w₀ L Ar arc Z)
local notation "q₁"=>upperQ A M s U B w₀ L Ar arc Z u
local notation "f₁"=>upperF A M s U B w₀ L Ar arc Z u

theorem actual_upper_f_cover:IsCoveringMap f₁∧IsProperMap f₁:=by
  have h:=actual_factorThin_cover B.D u Yₜ Xₜ (actual_source_thin_regular A M s U B w₀ L Ar arc Z)
    (actual_source_thin_iff A M s U B w₀ L Ar arc Z)
  exact h
theorem actual_upper_q_cover:IsCoveringMap q₁∧IsProperMap q₁:=
  actual_qFrame_cover B.D u H L a Z.trim.radial Z.trim.originalTrimEq (actual_target_thin_regular A M s U B w₀ L Ar arc Z)
theorem actual_upper_q_commute(x:S₁):q₁ x=q₀ (f₁ x):=
  (GeneralMultibrot.ActualALSewnUpperSourceProjection.actual_q_source_factor u H L a Z.trim.radial Z.trim.originalTrimEq
    (actual_target_thin_regular A M s U B w₀ L Ar arc Z)
    (actual_source_thin_regular A M s U B w₀ L Ar arc Z)
    (actual_source_thin_iff A M s U B w₀ L Ar arc Z)
    (physicalTrimMap A M s U B w₀ L Ar arc Z) (actual_physical_trim_map A M s U B w₀ L Ar arc Z) x).symm

def upperCut(e:Option (Fin p₀)):ℝ:=e.elim ((Z.trim.outerSupport-Z.trim.r₀)/2)
  (fun k=>delta Q (ZMod.finEquiv p₀ k)/4)
theorem actual_upper_cut_positive(e:Option (Fin p₀)):0<upperCut A M s U B w₀ L Ar arc Z e:=by
  cases e with
  | none=>change 0<(Z.trim.outerSupport-Z.trim.r₀)/2;linarith[Z.trim.outerSupportLt,Z.trim.r₀pos]
  | some j=>exact div_pos (delta_bounds Q (ZMod.finEquiv p₀ j)).1 (by norm_num)

structure TinySystem where
  Ltiny:LowSystem H
  small:∀e,Ltiny.k e≤L.k e/2
  tin:∀i:ZMod p₀,Ltiny.k (some (phase i))≤delta Q i/4
  outer:Ltiny.k none+a none≤Z.trim.outerSupport
  below:∀e,Ltiny.k e≤Z.small.k e

theorem actual_tiny_system:Nonempty (TinySystem A M s U B w₀ L Ar arc Z):=by
  let η:Option (Fin p₀)→ℝ:=fun e=>min (Z.small.k e) (min (L.k e/2) (upperCut A M s U B w₀ L Ar arc Z e))
  have hη:∀e,0<η e:=fun e=>lt_min (Z.small.pos e) (lt_min (half_pos (L.pos e))
    (actual_upper_cut_positive A M s U B w₀ L Ar arc Z e))
  obtain ⟨Lt,hLt⟩:=actual_low_system_below B.targetHoles H (M.marked.B.S).exhaust η hη
  have hCut(e:Option (Fin p₀)):Lt.k e≤upperCut A M s U B w₀ L Ar arc Z e:=
    (hLt e).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨Lt,fun e=>(hLt e).le.trans ((min_le_right _ _).trans (min_le_left _ _)),?_,?_,
    fun e=>(hLt e).le.trans (min_le_left _ _)⟩⟩
  · intro i
    simpa [upperCut,phase] using hCut (some (phase i))
  · have he:=hCut none
    change Lt.k none≤(Z.trim.outerSupport-Z.trim.r₀)/2 at he
    change Lt.k none+Z.trim.r₀≤Z.trim.outerSupport
    linarith[Z.trim.outerSupportLt,Z.trim.r₀pos]

variable (Lt:TinySystem A M s U B w₀ L Ar arc Z)
theorem actual_collar_cut_r(i:ZMod p₀):(Z.trim.collars).r i=a (some (phase i)):=by
  rw[Z.trim.collarR]
  simp[cuts,fullCut,phase]
theorem actual_collar_cut_big(i:ZMod p₀):(Z.trim.collars).big i=(a (some (phase i))+L.k (some (phase i)))/2:=by
  rw[Z.trim.collarBig]
  simp[cuts,fullCut,phase]

theorem actual_upper_mark_low:∀i x,q₁ x∈O H Lt.Ltiny (some (phase i))→x.val∈islandRegion Q π i:=
  actual_qFrame_near B.D Q u H L Lt.Ltiny a Z.trim.radial Z.trim.originalTrimEq
    (actual_target_thin_regular A M s U B w₀ L Ar arc Z)
    (fun e=>⟨(Z.fullPositive e).le,Z.fullHalf e⟩) Lt.small
    (actual_collar_cut_big A M s U B w₀ L Ar arc Z) Z.trim.contourExact Z.trim.radialForward

def upperEnds:MarkedEnds S₁ (Isl Q π):=
  markedEnds Q π (projection_cover B.D.cover u) Subtype.val continuous_subtype_val H Lt.Ltiny q₁
    (actual_upper_q_cover A M s U B w₀ L Ar arc Z u).2
    (actual_upper_mark_low A M s U B w₀ L Ar arc Z u Lt)
local notation "E₁"=>upperEnds A M s U B w₀ L Ar arc Z u Lt

theorem actual_upper_mark_outer:∀x:S₁,x∈(E₁).near none→∀i:ZMod p₀,π x.val∉(Z.trim.collars).large i:=by
  intro x hx
  exact actual_qFrame_outer_avoids_large Q H L u Lt.Ltiny a Z.trim.radial Z.trim.originalTrimEq
    (actual_target_thin_regular A M s U B w₀ L Ar arc Z)
    (fun e=>⟨(Z.fullPositive e).le,Z.fullHalf e⟩) (Lt.small none) Lt.outer Z.trim.outerDis
    Z.trim.radialForward x hx

theorem actual_large_caps_compact(i:ZMod p₀):
    IsCompact (closure (largeFill A M s U B w₀ L Ar arc Z i))∧
      closure (largeFill A M s U B w₀ L Ar arc Z i)⊆Z.trim.V:=by
  have h:=actual_large_compact_inside_outer Q B.targetHoles H (M.marked.B.S).exhaust Z.trim.jordan.isOpen Z.trim.outerSub
    (show 0<Z.trim.r₀∧Z.trim.r₀<Z.trim.outerSupport∧Z.trim.outerSupport<(M.marked.B.S).h none from
      ⟨Z.trim.r₀pos,by linarith[Z.trim.outerSupportLt,Z.trim.r₀pos],
        Z.trim.outerSupportLow.trans_le ((L.half none).trans (half_le_self ((M.marked.B.S.S).pos none).le))⟩)
    Z.trim.outside Z.trim.boundary
    (fun i=>(actual_large_height A M s U B w₀ L Ar arc Z i).2.trans_le ((L.half _).trans (half_le_self ((M.marked.B.S.S).pos _).le)))
    (actual_large_fill_exact A M s U B w₀ L Ar arc Z) Z.trim.outerDis B.punctureSub i
  exact ⟨h.2.1,h.2.2⟩

include Ls in
theorem actual_upper_full_low(β:ActualALUpperProperSegments.J→S₁)(hp:IsProperMap β)
    (e:Option (Isl Q π))(he:∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→β t∈(E₁).near e):
    ∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,(t:ℝ)<r→
      (f₁ (β t):ℂ)∈Z.trim.bundle.P (e.map (downIndex Q u Z.thin.F)) '' S ε:=by
  exact actual_projected_source_full_low Q u Z.thin.F Z.trim.V Z.trim.bundle.holes Hs Ls Exs E₁
    Subtype.val f₁ (actual_upper_f_cover A M s U B w₀ L Ar arc Z u).2
    (fun _=>rfl) (fun I x hx=>hx.2) (actual_upper_mark_outer A M s U B w₀ L Ar arc Z u Lt)
    (largeFill A M s U B w₀ L Ar arc Z) (actual_large_fill_open A M s U B w₀ L Ar arc Z)
    (actual_large_fill_exact A M s U B w₀ L Ar arc Z) (actual_large_fill_closed A M s U B w₀ L Ar arc Z)
    (fun i=>⟨closure (largeFill A M s U B w₀ L Ar arc Z i),
      (actual_large_caps_compact A M s U B w₀ L Ar arc Z i).1,
      (actual_large_caps_compact A M s U B w₀ L Ar arc Z i).2,subset_closure⟩)
    (subset_closure.trans Z.trim.outerSub) hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg β hp e he

include Ls in
theorem actual_upper_full_high(β:ActualALUpperProperSegments.J→S₁)(hp:IsProperMap β)
    (e:Option (Isl Q π))(he:∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→β t∈(E₁).near e):
    ∀ε>0,∃r>0,∀t:ActualALUpperProperSegments.J,1-r<(t:ℝ)→
      (f₁ (β t):ℂ)∈Z.trim.bundle.P (e.map (downIndex Q u Z.thin.F)) '' S ε:=by
  intro ε hε
  obtain ⟨r,hr,hR⟩:=actual_upper_full_low A M s U B w₀ L Ar arc Z u Ls Lt (β∘revH)
    (hp.comp revH.isProperMap) e (by
      obtain ⟨r,hr,hR⟩:=he
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩) ε hε
  exact ⟨r,hr,fun t ht=>by
    have he:=hR (rev t) (by change 1-(t:ℝ)<r;linarith)
    simpa only[comp_apply,show revH (rev t)=t from rev_rev t] using he⟩

end GeneralMultibrot.ActualALRelativeFrameEnvironment
