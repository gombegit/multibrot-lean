/- Recovery reconstruction: actual successive retained upper
proper segments keep their exact common island, and the original
intervening physical path admits a true relative-endpoint
homotopy inside that island. The positive outer trim is preserved. -/
module
public import GeneralMultibrot.ActualALRelativeSkippedPassages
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
open GeneralMultibrot.ActualALRelativeFrameEnvironment GeneralMultibrot.ActualALRelativeMeasuredFrame
open GeneralMultibrot.ActualALRelativeEscapeContactProvider GeneralMultibrot.ActualALRelativeLowerMeasured
open GeneralMultibrot.ActualALUpperDownProjection GeneralMultibrot.ActualALSewnLiteralUpperRep
open GeneralMultibrot.ActualALSewnUpperLiteralEnds GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualALRetainedReadouts GeneralMultibrot.ActualALSewnFrameAtlas
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualALPartialLeafSmooth
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily MeasureTheory
open GeneralMultibrot.ActualALRelativeUpperGap GeneralMultibrot.ActualALSewnLocalPas
open GeneralMultibrot.ActualALSewnRetainedPassages GeneralMultibrot.ActualALSewnUpperOuterRetraction
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALSewnLiteralBorel
open GeneralMultibrot.ActualALRetainedBorelRegistry GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualALSewnOuterArch GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualALRelativeUpperWalkLeaves
open GeneralMultibrot.ActualALRelativeSkippedPassages
namespace GeneralMultibrot.ActualALRelativeRetainedPassages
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

attribute [local instance] GeneralMultibrot.ActualALRelativeFrameEnvironment.targetLPC
variable {n:ℕ}(u:Fin (n+1)≃Sheet w₀)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
local notation "Yₜ"=>trimmed H L a
local notation "S₁"=>upper u Yₜ
local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
local notation "F₀"=>Z.thin.F
variable (Ls:LowSystem Z.trim.bundle.S)
variable (Lt:TinySystem A M s U B w₀ L Ar arc Z)
local notation "E₁"=>upperEnds A M s U B w₀ L Ar arc Z u Lt
local notation "f₁"=>upperF A M s U B w₀ L Ar arc Z u
local notation "q₁"=>upperQ A M s U B w₀ L Ar arc Z u
local notation "hF"=>actual_upper_f_cover A M s U B w₀ L Ar arc Z u
local notation "Down"=>downIndex Q u F₀
local notation "hStart"=>fun (β:Rep E₁)=>actual_upper_full_low A M s U B w₀ L Ar arc Z u Ls Lt β.path β.proper (some β.src) β.start
local notation "hFinish"=>fun (β:Rep E₁)=>actual_upper_full_high A M s U B w₀ L Ar arc Z u Ls Lt β.path β.proper β.tgt β.finish

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable {Bad:Set (Fin m×ℝ)}
variable (C₁:EscapeContactData A M s U B w₀ L Ar arc Z Ls Lift (Bad:=Bad))
local notation "S₀"=>C₁.S₀
local notation "fd"=>facDegree B.D w₀ u
local notation "Uleaf"=>S₀×Fin fd
local instance frameMeas:MeasurableSpace (Regular u):=borel _
local instance frameBorel:BorelSpace (Regular u):=⟨rfl⟩
variable (F:MeasuredFrame A M s U B w₀ L Ar arc Z Ls Lift C₁ u)
local notation "W₀"=>C₁.W.W
local notation "C"=>C₁.C
local notation "g"=>fun ℓ:Uleaf=>fun t:ℝ=>F.flow.pos (ℓ,t)

local instance islandFinite:Finite (Isl Q π):=actual_island_finite Q π (projection_cover B.D.cover u)
  (actual_frame_projection_finite B.D w₀ u)
local notation "AA"=>arch Q π (projection_cover B.D.cover u)
local notation "As"=>Z.trim.bundle.arch
local notation "endR"=>endAt As C
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

def upperW:Set (Regular u):=π⁻¹'(Subtype.val ⁻¹'Z.trim.V)
local notation "W"=>upperW A M s U B w₀ L Ar arc Z u
def trimmedArch:Arch (Regular u) (Isl Q π):=archOn Q π (projection_cover B.D.cover u) W
local notation "AT"=>trimmedArch A M s U B w₀ L Ar arc Z u

theorem actual_upperW_open:IsOpen W:=
  (Z.trim.jordan.isOpen.preimage continuous_subtype_val).preimage (projection_cover B.D.cover u).continuous
theorem actual_upperW_island(I:Isl Q π):I.2.val⊆W:=by
  intro z hz
  exact Z.trim.largeSub I.1 ⟨π z,actual_island_component_sub Q π I hz,rfl⟩

section
variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

theorem actual_before_outer_in_W(ℓ:Uleaf){t:ℝ}
    (ht:t∈Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1))(hLt:t<(C₁.C).t ((C₁.C).N ℓ.1) ℓ.1):g ℓ t∈W:=by
  by_contra hn
  have he:U.R.G ((C₁.C).g ℓ.1 t)=(π (g ℓ t):ℂ):=by
    rw[←actual_upper_window_point F ℓ ht]
    exact congrArg Subtype.val (projection_factor u (g ℓ t))
  have hm:(C₁.C).g ℓ.1 t∈(Z.trim.bundle.arch).isle none:=by
    rw[Z.trim.bundle.archIsle]
    change (C₁.C).g ℓ.1 t∉Vₜ
    intro hh
    apply hn
    change (π (g ℓ t):ℂ)∈Z.trim.V
    rw [←he]
    exact hh.2
  exact hLt.ne (C₁.noOut ℓ.1 _ ht hm)

end

theorem actual_relative_outer_retraction:
    ∃L₀:C(unitInterval×Regular u,Regular u),(∀x,L₀ (0,x)=x)∧(∀x,L₀ (1,x)∈W)∧
      (∀s x,x∈W→L₀ (s,x)∈W)∧
      (∀I:Isl Q π,∀s x,x∈I.2.val→L₀ (s,x)=x)∧
      (∀J:Set (Isl Q π),∀s x,x∈(AA).S J→L₀ (s,x)∈(AA).S J)∧
      ∀J:Set (Isl Q π),∀s x,x∈(AT).S J→L₀ (s,x)∈(AT).S J:=by
  exact actual_upper_outer_retraction Q π (projection_cover B.D.cover u)
    (V:=Subtype.val ⁻¹'Z.trim.V) Z.trim.outerRetraction Z.trim.outerStart Z.trim.outerEnd Z.trim.outerPres Z.trim.outerFixLarge
    (fun s x hx i=>by
      by_cases h:x.val∈(M.marked.B.S).P none '' S Z.trim.outerSupport
      · intro hi
        exact disjoint_left.1 (Z.trim.outerDis i) ⟨Z.trim.outerRetraction (s,x),hi,rfl⟩ (Z.trim.outerStay s x h)
      · rw[Z.trim.outerFix s x h];exact hx i)

variable {A M s U B w₀ L Ar arc Z u Ls Lift}

theorem actual_between_raw_skipped(ℓ:Uleaf)(j j':Fin (W₀ ℓ.1).n)(hj:j.val+1=j'.val)
    (k:ℕ)(hk0:(C₁.W.ix ℓ.1 j:ℕ)+1≤k)(hk1:k<C₁.W.ix ℓ.1 j'):
    ¬freeNT Hs Ls (ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift)
      (ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift) C₁.R ℓ.1 k:=by
  intro h
  obtain ⟨l,hl⟩:=(C₁.W.rangeEq ℓ.1 k).1 h
  have hL:j<l:=by
    by_contra! hn
    have he:((C₁.W.ix ℓ.1 l):ℕ)≤C₁.W.ix ℓ.1 j:=(C₁.W.mono ℓ.1).monotone hn
    omega
  have hR:l<j':=by
    by_contra! hn
    have he:((C₁.W.ix ℓ.1 j'):ℕ)≤C₁.W.ix ℓ.1 l:=(C₁.W.mono ℓ.1).monotone hn
    omega
  omega

variable {C₁}

/-- The same actual original subpath between consecutive retained
proper gaps stays in the common genuine marked island whenever
it contacts an obstacle and is homotopic into that larger island
relative to both literal endpoints, on the chosen outer surface. -/
theorem actual_between_retained_pas(ℓ:Uleaf)(j:ℕ)(hj:j+1<(W₀ ℓ.1).n):
    ∃I:Isl Q π,uTgt E₁ (useg Lt F ℓ j)=some I∧uSrc E₁ (useg Lt F ℓ (j+1))=I∧
      (∀y∈Icc ((W₀ ℓ.1).right ⟨j,by omega⟩) ((W₀ ℓ.1).left ⟨j+1,hj⟩),
        ∀J:Isl Q π,g ℓ y∈fineClosed Q π J→J=I)∧
      ∃b:unitInterval→Regular u,Continuous b∧(∀v,b v∈I.2.val)∧
        Hom ((AT).S {I}) {g ℓ ((W₀ ℓ.1).right ⟨j,by omega⟩)}
          {g ℓ ((W₀ ℓ.1).left ⟨j+1,hj⟩)} b
          (cut (g ℓ) ((W₀ ℓ.1).right ⟨j,by omega⟩) ((W₀ ℓ.1).left ⟨j+1,hj⟩)):=by
  let j₀:Fin (W₀ ℓ.1).n:=⟨j,by omega⟩
  let j₁:Fin (W₀ ℓ.1).n:=⟨j+1,hj⟩
  let k₀:ℕ:=(C₁.W.ix ℓ.1 j₀:ℕ)+1
  let k₁:ℕ:=C₁.W.ix ℓ.1 j₁
  have hk:k₀≤k₁:=by
    have h:((C₁.W.ix ℓ.1 j₀):ℕ)<C₁.W.ix ℓ.1 j₁:=(C₁.W.mono ℓ.1) (show j₀<j₁ from Nat.lt_succ_self j)
    omega
  let N:=k₁-k₀
  have hEnd:k₀+N=k₁:=Nat.add_sub_of_le hk
  let t:ℕ→ℝ:=fun l=>(C₁.C).t (k₀+l) ℓ.1
  have ht:MonotoneOn t (Iic N):=by
    intro p ha r hb hab
    rw [mem_Iic] at ha hb
    have ha':k₀+p≤(C₁.C).N ℓ.1:=by have h: k₁<(C₁.C).N ℓ.1:=(C₁.W.ix ℓ.1 j₁).isLt;omega
    have hb':k₀+r≤(C₁.C).N ℓ.1:=by have h: k₁<(C₁.C).N ℓ.1:=(C₁.W.ix ℓ.1 j₁).isLt;omega
    exact ((C₁.C).order ℓ.1).monotoneOn ha' hb' (Nat.add_le_add_left hab _)
  have hT₀:t 0=(W₀ ℓ.1).right j₀:=by rw[C₁.W.right]
  have hT₁:t N=(W₀ ℓ.1).left j₁:=by rw[C₁.W.left];simp[t,hEnd,k₁]
  have hSub:Icc (t 0) (t N)⊆Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1):=by
    dsimp[t]
    rw[hEnd]
    exact Icc_subset_Icc (((C₁.C).order ℓ.1).monotoneOn (Nat.zero_le _) ((C₁.W.ix ℓ.1 j₀).isLt) (Nat.zero_le _))
      (((C₁.C).order ℓ.1).monotoneOn (C₁.W.ix ℓ.1 j₁).isLt.le (mem_Iic.mpr le_rfl) (C₁.W.ix ℓ.1 j₁).isLt.le)
  let R₀:=liftedGap Lt F ℓ j₀
  have hE:R₀.upperRep.tgt.map Down=some ((W₀ ℓ.1).src j₁):=
    R₀.endEq.trans ((W₀ ℓ.1).chain j₀ j₁ rfl)
  obtain ⟨I,hI,hDI⟩:=Option.map_eq_some_iff.1 hE
  have hTgt:uTgt E₁ (useg Lt F ℓ j)=some I:=by rw[useg,gapIndex_eq C₁.W ℓ.1 j j₀.isLt];exact hI
  have hI₀:g ℓ (t 0)∈fineClosed Q π I:=by rw[hT₀];exact actual_useg_last_contact Lt F ℓ j j₀.isLt I hTgt
  have hContact:∀l≤N,∃J:Isl Q π,g ℓ (t l)∈J.2.val:=by
    intro l hl
    have hL:k₀+l<(C₁.C).N ℓ.1:=by have h:k₁<(C₁.C).N ℓ.1:=(C₁.W.ix ℓ.1 j₁).isLt;omega
    obtain ⟨k,hk⟩:=actual_raw_start_inner C₁ ℓ (k₀+l) hL
    obtain ⟨J,hJ,hJC,_⟩:=actual_upper_contact_label A M s U B w₀ L Ar arc Z u k (g ℓ (t l))
      (actual_raw_mark C₁ F ℓ (k₀+l) hL.le k hk)
    exact ⟨J,hJC.1⟩
  have hLoc:∀l<N,∃J:Isl Q π,
      g ℓ (t l)∈J.2.val∧g ℓ (t (l+1))∈J.2.val∧
      (∀y∈Icc (t l) (t (l+1)),∀K:Isl Q π,g ℓ y∈fineClosed Q π K→K=J)∧
      ∃b:unitInterval→Regular u,Continuous b∧(∀v,b v∈J.2.val)∧
        Hom ((AA).S {J}) {g ℓ (t l)} {g ℓ (t (l+1))} b (cut (g ℓ) (t l) (t (l+1))):=by
    intro l hl
    have hl':k₀+l<(C₁.C).N ℓ.1:=by have h:k₁<(C₁.C).N ℓ.1:=(C₁.W.ix ℓ.1 j₁).isLt;omega
    have hs:=actual_between_raw_skipped C₁ ℓ j₀ j₁ rfl (k₀+l) (by omega) (by omega)
    obtain ⟨J,hJ0,hJ1,hOnly,b,hbc,hb,hHom⟩:=actual_raw_skipped_pas F ℓ (k₀+l) hl' hs
    refine ⟨J,hJ0.1,hJ1.1,?_,b,hbc,hb,?_⟩
    · simpa only[t,Nat.add_assoc] using hOnly
    · simpa only[t,Nat.add_assoc,rawUpperCut,closedCut,RouteOrder.cut,ContinuousMap.coe_mk,Function.comp_def] using! hHom
  obtain ⟨hComp,hOnly,b,hbc,hb,hHom⟩:=actual_retained_passage AA (fun I:Isl Q π=>I.2.val)
    (fun I J z hi hj=>actual_component_mark_unique Q π I J hi hj)
    (actual_enlarged_admissible Q π (projection_cover B.D.cover u))
    (fun I J z hi hj=>actual_component_mark_unique Q π J I hj.1 hi)
    (g ℓ) t N ht ((F.cont ℓ).mono (hSub.trans (F.window ℓ))) (mapsTo_univ _ _)
    hContact hLoc hI₀.1
  have hI₁:g ℓ (t N)∈fineClosed Q π (uSrc E₁ (useg Lt F ℓ (j+1))):=by rw[hT₁];exact actual_useg_first_contact Lt F ℓ (j+1) hj
  have he:uSrc E₁ (useg Lt F ℓ (j+1))=I:=
    actual_component_mark_unique Q π _ _ hI₁.1 (hComp N le_rfl)
  have hW:∀v:unitInterval,cut (g ℓ) (t 0) (t N) v∈W:=by
    intro v
    let y:=t 0+(v:ℝ)*(t N-t 0)
    have hy:y∈Icc (t 0) (t N):=by
      have hle:t 0≤t N:=ht (Nat.zero_le _) (mem_Iic.mpr le_rfl) (Nat.zero_le _)
      constructor <;> dsimp[y] <;> nlinarith[mul_nonneg v.property.1 (sub_nonneg.2 hle),
        mul_nonneg (sub_nonneg.2 v.property.2) (sub_nonneg.2 hle)]
    have hlt:t N<(C₁.C).t ((C₁.C).N ℓ.1) ℓ.1:=by
      rw[show t N=(C₁.C).t k₁ ℓ.1 from by simp[t,hEnd]]
      exact (C₁.C).order ℓ.1
        (C₁.W.ix ℓ.1 j₁).isLt.le (mem_Iic.mpr le_rfl) (C₁.W.ix ℓ.1 j₁).isLt
    exact actual_before_outer_in_W F ℓ (hSub hy) (hy.2.trans_lt hlt)
  obtain ⟨R,hR0,hR1,hRW,hRF,hRS,hRWS⟩:=actual_relative_outer_retraction A M s U B w₀ L Ar arc Z u
  have hHom':Hom ((AT).S {I}) {g ℓ (t 0)} {g ℓ (t N)} b (cut (g ℓ) (t 0) (t N)):=
    by
      have h0:RouteOrder.cut (g ℓ) (t 0) (t N) 0=g ℓ (t 0):=by simp [RouteOrder.cut]
      have h1:RouteOrder.cut (g ℓ) (t 0) (t N) 1=g ℓ (t N):=by simp [RouteOrder.cut]
      have h:=actual_restrict_pas_outer Q π (projection_cover B.D.cover u) R hR0 hR1 hRW hRF hRS hRWS hb hW
        (by rw[h0,h1]; exact hHom)
      rw [h0,h1] at h
      exact h
  exact ⟨I,hTgt,he,by simpa only[hT₀,hT₁] using! hOnly,b,hbc,hb,by simpa only[hT₀,hT₁] using! hHom'⟩

theorem actual_upper_chain(ℓ:Uleaf)(j:ℕ)(hj:j+1<(W₀ ℓ.1).n):
    uTgt E₁ (useg Lt F ℓ j)=some (uSrc E₁ (useg Lt F ℓ (j+1))):=by
  obtain ⟨I,hI,hI',_,_⟩:=actual_between_retained_pas Lt F ℓ j hj
  rw[hI']
  exact hI

end GeneralMultibrot.ActualALRelativeRetainedPassages
