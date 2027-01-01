/- Recovery reconstruction: exact Borel start coordinate, finite
physical visit labels, first-hit and route homotopy classes of the
same measured Galois paths. Count the actual local frame group,
not the size of the global fibre. -/
module
public import GeneralMultibrot.ActualALRelativeRoutePas
public import GeneralMultibrot.PrimitiveActualRimCoordinate
public import GeneralMultibrot.PrimitiveRouteQuotient
public import GeneralMultibrot.RouteTraceCount
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical Finset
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
open GeneralMultibrot.ActualALRelativeRetainedPassages
open GeneralMultibrot.ActualALRelativeRouteSystem GeneralMultibrot.ActualALSewnClosedFromProper
open GeneralMultibrot.PrimitiveProperFromClosedHomotopy GeneralMultibrot.ActualALSewnTinyRingTails
open GeneralMultibrot.ActualALSewnActualTinyPoint
open GeneralMultibrot.ActualALRelativeRoutePas GeneralMultibrot.PrimitiveActualRimCoordinate
open GeneralMultibrot.PrimitiveRouteQuotient GeneralMultibrot.ActualALRelativeLowerBorel
open GeneralMultibrot.RoutePunct GeneralMultibrot.PrimitiveCoverIslandRank
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitiveActualLocalMonodromy (commonLocal)
namespace GeneralMultibrot.ActualALRelativeRouteBorel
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
local instance optionIslandMeasurable : MeasurableSpace (Option (Isl Q π)) := ⊤
local instance optionIslandSingleton : MeasurableSingletonClass (Option (Isl Q π)) :=
  ⟨fun _ => trivial⟩
local notation "AA"=>arch Q π (projection_cover B.D.cover u)
local notation "As"=>Z.trim.bundle.arch
local notation "endR"=>endAt As C
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

local notation "W"=>upperW A M s U B w₀ L Ar arc Z u
local notation "AT"=>trimmedArch A M s U B w₀ L Ar arc Z u
local notation "Z₁"=>routeSystem Lt F
local notation "hCov"=>projection_cover B.D.cover u
local notation "hFin"=>actual_frame_projection_finite B.D w₀ u
local notation "hWo"=>actual_upperW_open A M s U B w₀ L Ar arc Z u
local notation "hLarge"=>actual_upperW_island A M s U B w₀ L Ar arc Z u

def actualRim:Rim AT:=rimOn Q π hCov hFin W hWo hLarge
local notation "Rim₁"=>actualRim A M s U B w₀ L Ar arc Z u
local notation "Ωs"=>ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift
local notation "φs"=>ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift
local notation "hΩ"=>actual_omega_open Lift Z.trim.bundle.holes.openDomain

section
variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

theorem actual_left_read_meas(k:ℕ):Measurable (left F · k):=by
  have hm:MeasurableSet {ℓ:S₀|k<(W₀ ℓ).n}:=
    actual_valid_meas As Hs Ls C Ωs φs C₁.R Z.trim.bundle.holes.openDomain hΩ Prim _ C₁.W k
  have hMeas(n:ℕ):Measurable (leftRead Hs Ls C Ωs φs C₁.R n):=
    (actual_height_marks_meas Hs Ls C Ωs φs C₁.R Z.trim.bundle.holes.openDomain hΩ n).1
  have he:(fun ℓ:Uleaf=>left F ℓ k)=fun ℓ=>if k<(W₀ ℓ.1).n then leftRead Hs Ls C Ωs φs C₁.R k ℓ.1
      else leftRead Hs Ls C Ωs φs C₁.R 0 ℓ.1:=by
    funext ℓ
    by_cases hk:k<(W₀ ℓ.1).n
    · rw[if_pos hk,actual_left_eq F ℓ k hk]
      exact (actual_height_marks_eq As Hs Ls C Ωs φs C₁.R Prim _ C₁.W ℓ.1 ⟨k,hk⟩).1.symm
    · rw[if_neg hk]
      simp only[left,gapIndex,dif_neg hk]
      exact (actual_height_marks_eq As Hs Ls C Ωs φs C₁.R Prim _ C₁.W ℓ.1 ⟨0,(W₀ ℓ.1).pos⟩).1.symm
  rw[he]
  exact (hMeas k).comp measurable_fst |>.ite (hm.preimage measurable_fst) ((hMeas 0).comp measurable_fst)

theorem actual_right_read_meas(k:ℕ):Measurable (right F · k):=by
  have hm:MeasurableSet {ℓ:S₀|k<(W₀ ℓ).n}:=
    actual_valid_meas As Hs Ls C Ωs φs C₁.R Z.trim.bundle.holes.openDomain hΩ Prim _ C₁.W k
  have hMeas(n:ℕ):Measurable (rightRead Hs Ls C Ωs φs C₁.R n):=
    (actual_height_marks_meas Hs Ls C Ωs φs C₁.R Z.trim.bundle.holes.openDomain hΩ n).2.1
  have he:(fun ℓ:Uleaf=>right F ℓ k)=fun ℓ=>if k<(W₀ ℓ.1).n then rightRead Hs Ls C Ωs φs C₁.R k ℓ.1
      else rightRead Hs Ls C Ωs φs C₁.R 0 ℓ.1:=by
    funext ℓ
    by_cases hk:k<(W₀ ℓ.1).n
    · rw[if_pos hk,actual_right_eq F ℓ k hk]
      exact (actual_height_marks_eq As Hs Ls C Ωs φs C₁.R Prim _ C₁.W ℓ.1 ⟨k,hk⟩).2.1.symm
    · rw[if_neg hk]
      simp only[right,gapIndex,dif_neg hk]
      exact (actual_height_marks_eq As Hs Ls C Ωs φs C₁.R Prim _ C₁.W ℓ.1 ⟨0,(W₀ ℓ.1).pos⟩).2.1.symm
  rw[he]
  exact (hMeas k).comp measurable_fst |>.ite (hm.preimage measurable_fst) ((hMeas 0).comp measurable_fst)

theorem actual_start_meas:Measurable (routeSystem Lt F).st:=
  F.flow.pos_meas.comp (measurable_id.prodMk (actual_left_read_meas F 0))
end

theorem actual_pointIsland_meas:Measurable (pointIsland AT):=by
  apply measurable_to_countable'
  intro I
  cases I with
  | none=>
    have he:(pointIsland AT)⁻¹'{none}=(⋃J:Isl Q π,(AT).isle J)ᶜ:=by
      ext z
      constructor
      · intro hz h
        obtain ⟨J,hJ⟩:=mem_iUnion.1 h
        have hEq:=pointIsland_eq AT hJ
        change pointIsland AT z=none at hz
        rw[hz] at hEq
        cases hEq
      · intro hz
        exact pointIsland_none AT (fun ⟨J₁,hJ⟩=>hz (mem_iUnion.2 ⟨J₁,hJ⟩))
    rw[he]
    exact (MeasurableSet.iUnion fun J=>((AT).closed J).measurableSet).compl
  | some I=>
    have he:(pointIsland AT)⁻¹'{some I}=(AT).isle I:=by
      ext z
      constructor
      · intro hz
        by_cases h:∃J,z∈(AT).isle J
        · obtain ⟨J,hJ⟩:=h
          have he:pointIsland AT z=some I:=hz
          rw[pointIsland_eq AT hJ] at he
          exact Option.some.inj he ▸ hJ
        · have he:pointIsland AT z=some I:=hz
          rw[pointIsland_none AT h] at he
          cases he
      · exact fun hz=>pointIsland_eq AT hz
    rw[he]
    exact ((AT).closed I).measurableSet

section
variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

theorem actual_upper_finish_label(ℓ:Uleaf)(j:ℕ):
    pointIsland AT (g ℓ (right F ℓ j))=uTgt E₁ (useg Lt F ℓ j):=by
  let k:=gapIndex C₁.W ℓ.1 j
  let R:=liftedGap Lt F ℓ k
  have hr : g ℓ (right F ℓ j) = retainedCut F ℓ k 1 := by
    simp [retainedCut, closedCut, right, k]
  rw [hr]
  change pointIsland AT (retainedCut F ℓ k 1)=R.upperRep.tgt
  cases he:R.upperRep.tgt with
  | some I=>exact pointIsland_eq AT (R.finish I he)
  | none=>
    apply pointIsland_none AT
    rintro ⟨I,hI⟩
    have hDown:(factor u (retainedCut F ℓ k 1)).val∈closedDisk B.D w₀ M₀ (down Q u I):=
      actual_down_fineClosed Q u I hI
    have hEnd:(W₀ ℓ.1).tgt k=none:=R.endEq.symm.trans (by rw[he];rfl)
    have hOuter:((W₀ ℓ.1).seg k).γ 1∈(Z.trim.bundle.arch).isle none:=by
      have hh:=((W₀ ℓ.1).seg k).finish
      rw[←hEnd,Z.trim.bundle.archIsle]
      exact hh
    have he':(factor u (retainedCut F ℓ k 1)).val=((W₀ ℓ.1).seg k).γ 1:=by
      rw[((W₀ ℓ.1).seg k).eq]
      exact actual_closed_cut_point F ℓ _ _ _ _ 1
    let l:=Down I
    have hi:((W₀ ℓ.1).seg k).γ 1∈(Z.trim.bundle.arch).isle (some l):=by
      rw[Z.trim.bundle.archIsle,←he']
      change _∈closedDisk B.D w₀ M₀ (F₀ l)
      dsimp only [l, downIndex]
      rw[(Z.thin.F).apply_symm_apply]
      exact hDown
    exact Option.some_ne_none l ((Z.trim.bundle.arch).disj _ _ _ hi hOuter)

theorem actual_upper_visit_meas(n:ℕ):Measurable (fun ℓ=>visit Lt F ℓ n):=by
  cases n with
  | zero=>
    have he:(fun ℓ:Uleaf=>visit Lt F ℓ 0)=pointIsland AT∘(routeSystem Lt F).st:=by
      funext ℓ
      have hL:=actual_useg_first_contact Lt F ℓ 0 (W₀ ℓ.1).pos
      change some (uSrc E₁ (useg Lt F ℓ 0))=pointIsland AT (g ℓ (left F ℓ 0))
      rw[actual_left_eq F ℓ 0 (W₀ ℓ.1).pos]
      exact (pointIsland_eq AT hL).symm
    rw[he]
    exact (actual_pointIsland_meas A M s U B w₀ L Ar arc Z u).comp (actual_start_meas Lt F)
  | succ n=>
    have he:(fun ℓ:Uleaf=>visit Lt F ℓ (n+1))=fun ℓ=>pointIsland AT (g ℓ (right F ℓ n)):=by
      funext ℓ
      exact (actual_upper_finish_label Lt F ℓ n).symm
    rw[he]
    exact (actual_pointIsland_meas A M s U B w₀ L Ar arc Z u).comp
      (F.flow.pos_meas.comp (measurable_id.prodMk (actual_right_read_meas F n)))

def countRead(n:ℕ)(ℓ:Uleaf):ℕ:=#(met (visit Lt F ℓ) n)
theorem actual_upper_count_meas(n:ℕ):Measurable (countRead Lt F n):=by
  letI:Fintype (Isl Q π):=Fintype.ofFinite _
  have he:countRead Lt F n=fun ℓ=>∑I:Isl Q π,if ∃k≤n,visit Lt F ℓ k=some I then (1:ℕ) else 0:=by
    funext ℓ
    have hSet:met (visit Lt F ℓ) n=Finset.univ.filter (fun I=>∃k≤n,visit Lt F ℓ k=some I):=by
      ext I;simp only [mem_met, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold countRead
    rw[hSet,Finset.card_filter]
  rw[he]
  refine Finset.measurable_sum _ fun I _=>measurable_const.ite ?_ measurable_const
  have he':{ℓ:Uleaf|∃k≤n,visit Lt F ℓ k=some I}=⋃k:Fin (n+1), (fun ℓ=>visit Lt F ℓ k.val)⁻¹'{some I}:=by
    ext ℓ;constructor
    · rintro ⟨k,hk,h⟩;exact mem_iUnion.2 ⟨⟨k,by omega⟩,h⟩
    · intro h
      obtain ⟨k,hk⟩:=mem_iUnion.1 h
      exact ⟨k.val,by have:=k.isLt;omega,hk⟩
  rw[he']
  exact MeasurableSet.iUnion fun k=>(actual_upper_visit_meas Lt F k.val) (measurableSet_singleton (some I))

def hasHit(j:ℕ)(ℓ:Uleaf):Prop:=∃n≤(W₀ ℓ.1).n,j+1≤countRead Lt F n ℓ
theorem actual_upper_has_hit_meas(j:ℕ):MeasurableSet {ℓ|hasHit Lt F j ℓ}:=by
  have he:{ℓ:Uleaf|hasHit Lt F j ℓ}=⋃k:ℕ,{ℓ|k≤(W₀ ℓ.1).n}∩{ℓ|j+1≤countRead Lt F k ℓ}:=by ext ℓ;simp[hasHit]
  have hN(k:ℕ):MeasurableSet {ℓ:Uleaf|k≤(W₀ ℓ.1).n}:=by
    cases k with
    | zero=>convert MeasurableSet.univ using 1;ext ℓ;simp
    | succ k=>exact (actual_valid_meas As Hs Ls C Ωs φs C₁.R Z.trim.bundle.holes.openDomain hΩ Prim _ C₁.W k).preimage measurable_fst
  rw[he]
  exact MeasurableSet.iUnion fun k=>(hN k).inter (measurableSet_le measurable_const (actual_upper_count_meas Lt F k))

def hitRead(j:ℕ)(ℓ:Uleaf):ℕ:=if hasHit Lt F j ℓ then hit (visit Lt F ℓ) j else 0
theorem actual_hit_read_meas(j:ℕ):Measurable (hitRead Lt F j):=by
  apply measurable_to_countable'
  intro k
  let K:Set Uleaf:={ℓ|hasHit Lt F j ℓ}
  let M:Set Uleaf:={ℓ|j+1≤countRead Lt F k ℓ}∩⋂r<k,{ℓ|countRead Lt F r ℓ≤j}
  have hK:MeasurableSet K:=actual_upper_has_hit_meas Lt F j
  have hM:MeasurableSet M:=(measurableSet_le measurable_const (actual_upper_count_meas Lt F k)).inter
    (MeasurableSet.iInter fun r=>MeasurableSet.iInter fun _=>measurableSet_le (actual_upper_count_meas Lt F r) measurable_const)
  have hEq:hitRead Lt F j⁻¹'{k}=(K∩M)∪(if k=0 then Kᶜ else ∅):=by
    ext ℓ
    by_cases hH:hasHit Lt F j ℓ
    · have hHit:hit (visit Lt F ℓ) j=k↔j+1≤countRead Lt F k ℓ∧∀r<k,countRead Lt F r ℓ≤j:=by
        constructor
        · intro he
          exact ⟨he ▸ le_card_hit (hH.imp fun _ h=>h.2),fun r hr=>lt_of_lt_hit (he.symm ▸ hr)⟩
        · rintro ⟨h1,h2⟩
          have hle:hit (visit Lt F ℓ) j≤k:=hit_le h1
          by_contra hn
          have hlt:hit (visit Lt F ℓ) j<k:=lt_of_le_of_ne hle hn
          have hC:=h2 _ hlt
          have he:=le_card_hit (hH.imp fun _ h=>h.2)
          exact (Nat.not_succ_le_self j) (he.trans hC)
      by_cases hk:k=0 <;> simpa [hitRead,hH,K,M,hk] using hHit
    · simp[hitRead,hH,K,M,eq_comm]
  rw[hEq]
  exact (hK.inter hM).union (by split;exact hK.compl;exact MeasurableSet.empty)

theorem actual_hit_label_meas(j:ℕ):Measurable (fun ℓ:Uleaf=>visit Lt F ℓ (hitRead Lt F j ℓ)):=by
  apply measurable_to_countable'
  intro I
  have he:{ℓ:Uleaf|visit Lt F ℓ (hitRead Lt F j ℓ)=I}=⋃k:ℕ,{ℓ|hitRead Lt F j ℓ=k}∩{ℓ|visit Lt F ℓ k=I}:=by
    ext ℓ;constructor
    · intro h;exact mem_iUnion.2 ⟨hitRead Lt F j ℓ,rfl,h⟩
    · intro h
      obtain ⟨k,hk,hI⟩:=mem_iUnion.1 h
      change hitRead Lt F j ℓ = k at hk
      change visit Lt F ℓ (hitRead Lt F j ℓ) = I
      rw [hk]
      exact hI
  change MeasurableSet {ℓ:Uleaf|visit Lt F ℓ (hitRead Lt F j ℓ)=I}
  rw[he]
  exact MeasurableSet.iUnion fun k=>((actual_hit_read_meas Lt F j) (measurableSet_singleton k)).inter
    ((actual_upper_visit_meas Lt F k) (measurableSet_singleton I))

end

def physicalPlaneCov:GeneralMultibrot.PlaneUniversalCover.PlaneCov (Regular u):=
  ⟨target U.R,π,B.D.targetOpen,hCov⟩
local instance rimFinite(I:Isl Q π):Finite ((Rim₁).Cir I):=circle_finite Q π hCov hFin I

section
variable {A M s U B w₀ L Ar arc Z u Ls Lift C₁}

theorem actual_coord_meas:Measurable ((routeSystem Lt F).coord Rim₁):=
  by
    letI : PolishSpace (Regular u) := actual_frame_polish B.D w₀ u
    exact actual_rim_coordinate_measurable Rim₁ Z₁ (actual_start_meas Lt F)

theorem actual_start_not_open(ℓ:Uleaf)(I:Isl Q π):(routeSystem Lt F).st ℓ∉(AT).intr I:=by
  change g ℓ (left F ℓ 0)∉fineOpen Q π I
  rw[actual_first_retained_left F ℓ]
  exact fun h=>actual_raw_contact_no_fine_open C₁ F ℓ 0 (Nat.zero_le _) I.1 h.2

theorem actual_upper_route_meas_labels(S:Set Uleaf)(hS:MeasurableSet S)(m:ℕ)
    (hm:1≤m)(hHits:∀ℓ∈S,(routeSystem Lt F).Hits ℓ m)
    (I₀:Option (Isl Q π))(h:Fin m→Option (Isl Q π))(c c':Fin m→Set Uleaf):
    MeasurableSet {ℓ|ℓ∈S∧(routeSystem Lt F).v ℓ 0=I₀∧∀j:Fin m,(routeSystem Lt F).v ℓ ((routeSystem Lt F).M ℓ (j+1))=h j∧
      (routeSystem Lt F).pcls Rim₁ (j+1) ℓ=c j∧(routeSystem Lt F).lcls Rim₁ (j+1) ℓ=c' j}:=by
  let S':Set Uleaf:={ℓ|ℓ∈S∧visit Lt F ℓ 0=I₀∧∀j:Fin m,visit Lt F ℓ (hitRead Lt F (j+1) ℓ)=h j}
  have hS':MeasurableSet S':=by
    have he:S'=S ∩ ({ℓ|visit Lt F ℓ 0=I₀} ∩ ⋂j:Fin m,{ℓ|visit Lt F ℓ (hitRead Lt F (j+1) ℓ)=h j}):=by
      ext ℓ
      simp only [S', mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact hS.inter (((actual_upper_visit_meas Lt F 0) (measurableSet_singleton I₀)).inter
      (MeasurableSet.iInter fun j:Fin m=>(actual_hit_label_meas Lt F (j+1)) (measurableSet_singleton (h j))))
  have hHit(ℓ:Uleaf)(hℓ:ℓ∈S)(j:Fin m):hasHit Lt F (j+1) ℓ:=
    (hHits ℓ hℓ).mono (by omega)
  have hv:∀ℓ∈S',∀ℓ'∈S',∀j,1≤j→j≤m→(routeSystem Lt F).v ℓ ((routeSystem Lt F).M ℓ j)=(routeSystem Lt F).v ℓ' ((routeSystem Lt F).M ℓ' j):=by
    intro ℓ hℓ ℓ' hℓ' j hj hjm
    let k:Fin m:=⟨j-1,by omega⟩
    have h₁:=hℓ.2.2 k
    have h₂:=hℓ'.2.2 k
    rw[hitRead,if_pos (hHit ℓ hℓ.1 k)] at h₁
    rw[hitRead,if_pos (hHit ℓ' hℓ'.1 k)] at h₂
    simpa only[k,Nat.sub_add_cancel hj] using! h₁.trans h₂.symm
  letI : PolishSpace (Regular u) := actual_frame_polish B.D w₀ u
  have hR:∀I κ,MeasurableSet {ℓ|(routeSystem Lt F).st ℓ∈range ((Rim₁).ring I κ).c}:=
    actual_rim_start_circle_measurable Rim₁ Z₁ (actual_start_meas Lt F)
  have hC:=RouteOrder.Sys.meas_cls (Z:=Z₁) (B:=Rim₁) rectFact_checked
    (physicalPlaneCov A M s U B w₀ u) (actual_coord_meas Lt F) hR
    (fun ℓ I _=>actual_start_not_open Lt F ℓ I) hm hS' (fun ℓ hℓ=>hHits ℓ hℓ.1) hv c c'
  convert hC using 1
  ext ℓ
  constructor
  · rintro ⟨hℓ,h0,hL⟩
    refine ⟨⟨hℓ,h0,fun j=>?_⟩,fun j=>(hL j).2⟩
    rw[hitRead,if_pos (hHit ℓ hℓ j)]
    exact (hL j).1
  · rintro ⟨hℓ,hK⟩
    refine ⟨hℓ.1,hℓ.2.1,fun j=>⟨?_,hK j⟩⟩
    have hJ:=hℓ.2.2 j
    rw[hitRead,if_pos (hHit ℓ hℓ.1 j)] at hJ
    exact hJ

theorem actual_upper_terminal_bundle_meas(S:Set S₀)(hS:MeasurableSet S)(k:ℕ):
    MeasurableSet {z:Uleaf×ℝ|z.1.1∈S∧hasHit Lt F k z.1∧
      z.2∈piece C₁.W z.1.1 (hit (visit Lt F z.1) k-1)}:=by
  have he:{z:Uleaf×ℝ|z.1.1∈S∧hasHit Lt F k z.1∧
      z.2∈piece C₁.W z.1.1 (hit (visit Lt F z.1) k-1)}=
    (Prod.fst∘Prod.fst)⁻¹'S ∩ Prod.fst⁻¹'{ℓ|hasHit Lt F k ℓ}∩
      ⋃j:ℕ,(Prod.fst⁻¹'{ℓ|hitRead Lt F k ℓ-1=j})∩
        {z|z.2∈piece C₁.W z.1.1 j}:=by
    ext z;constructor
    · rintro ⟨hz,hH,hP⟩
      exact ⟨⟨hz,hH⟩,mem_iUnion.2 ⟨hitRead Lt F k z.1-1,rfl,by rwa[hitRead,if_pos hH]⟩⟩
    · rintro ⟨⟨hz,hH⟩,hR⟩
      obtain ⟨j,hj,hP⟩:=mem_iUnion.1 hR
      change hitRead Lt F k z.1 - 1 = j at hj
      change hasHit Lt F k z.1 at hH
      rw[hitRead,if_pos hH] at hj
      exact ⟨hz,hH,hj.symm ▸ hP⟩
  rw[he]
  exact ((hS.preimage (measurable_fst.comp measurable_fst)).inter
    ((actual_upper_has_hit_meas Lt F k).preimage measurable_fst)).inter
    (MeasurableSet.iUnion fun j=>(((actual_hit_read_meas Lt F k).sub_const 1) (measurableSet_singleton j)
      |>.preimage measurable_fst).inter
      ((actual_relative_piece_bundle_meas C₁.W hΩ j).preimage
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

end

theorem actual_upper_ring_rank(I:Isl Q π):
    Nat.card ((Rim₁).Cir I)≤Nat.card (commonLocal B.D.cover ((Z.thin.thin.M).x I.1) ((Z.thin.thin.M).γ I.1))∧
    Gen (Nat.card (commonLocal B.D.cover ((Z.thin.thin.M).x I.1) ((Z.thin.thin.M).γ I.1))*s) I.2.val:=by
  obtain ⟨i,sheet,rfl⟩:=isl_surj Q u I
  constructor
  · apply ENat.natCast_le_natCast.mp
    rw [← ENat.card_eq_coe_natCard]
    exact (actual_ring_count Q π hCov hFin (isl Q u i sheet)).trans
      (actual_isl_fiber_bound Q u i sheet _)
  · rcases (isl Q u i sheet).2.property with ⟨x,hx,hEq⟩
    rw[hEq]
    apply actual_component_rank hCov ((Z.trim.collars).largeOpen _) (actual_frame_projection_proper B.D w₀ u) hFin hx ((Z.trim.collars).largeRank _)
    intro y
    unfold islandRegion at hEq
    rw[←hEq]
    exact actual_isl_fiber_bound Q u i sheet y

end GeneralMultibrot.ActualALRelativeRouteBorel
