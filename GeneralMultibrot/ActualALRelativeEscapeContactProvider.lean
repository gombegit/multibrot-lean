/- Recovery reconstruction: the actual relative escaping labelled
family, after exact null cleaning, gives concrete compact windows,
contact list, proper retained segments and Borel registry. Both the
lower Base and the repeated upper flow use this same family. -/
module
public import GeneralMultibrot.ActualALRelativeLowerBorel
public import GeneralMultibrot.ActualALIndexedEscapeWindows
public import GeneralMultibrot.ActualALIndexedPartialLift
public import GeneralMultibrot.ActualALIndexedRawClassBorel
public import GeneralMultibrot.ActualALExactArchDomain
public import GeneralMultibrot.ActualALMeasuredTrimOffsets
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical ENNReal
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
open MeasureTheory ENNReal
open GeneralMultibrot.ActualALRelativeLowerCount GeneralMultibrot.ActualALRelativeOmittedMetric
open GeneralMultibrot.ActualALRetainedReadouts GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALRetainedBorelRegistry GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualALSewnLiteralBase GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualALPartialLeafSmooth GeneralMultibrot.ActualALEscapingPartialFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualALRelativeLowerMeasured GeneralMultibrot.ActualALRelativeLowerBorel
open GeneralMultibrot.ActualALIndexedEscapeWindows GeneralMultibrot.ActualALIndexedPartialLift
open GeneralMultibrot.ActualALEscapeCleanLabels GeneralMultibrot.ActualALMeasuredContactFamily
open GeneralMultibrot.ActualALEscapeWindowRegistry GeneralMultibrot.ActualALContactStrata
open GeneralMultibrot.ActualALWindowCutChoice GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualALIndexedRawClassBorel GeneralMultibrot.ActualALEscapeExtraCleanLabels
open GeneralMultibrot.ActualALExactArchDomain GeneralMultibrot.ActualALMeasuredTrimOffsets
open GeneralMultibrot.ActualALSewnLiteralBorel (RawRegistry)
namespace GeneralMultibrot.ActualALRelativeEscapeContactProvider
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
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z
local notation "Vₜ"=>sourceOuter A M s U B w₀ L Ar arc Z
local notation "Kₜ"=>sourceHoles A M s U B w₀ L Ar arc Z

local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
local notation "Aₜ"=>Z.trim.bundle.arch
variable (Ls:LowSystem Z.trim.bundle.S)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))

local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

local notation "Pprim"=>Finset.univ.image (primaryIndex A M s U B w₀ L Ar arc Z)
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable (hInj:∀i,InjOn (q i) (Bx (X i)))
variable (hDis:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j)))
variable {Bad:Set (Fin m×ℝ)}(hBad:MeasurableSet Bad)
variable (hMax:∀ℓ∈Bad,∃τ:ℝ,0<τ∧τ≤1∧fiber (Lift ℓ.1) ℓ.2=Ioo 0 τ∧
  ∀C:Set ℂ,IsCompact C→C⊆(A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D→∀ᶠ t:ℝ in 𝓝[<] τ,vertical (Lift ℓ.1) ℓ.2 t∉C)
variable (hStart:∀ℓ∈Bad,∃ε>0,∀t∈Ioo (0:ℝ) ε,∃i:ZMod (towerPeriod 1 T'.relative (level+1)),
  vertical (Lift ℓ.1) ℓ.2 t∈openDisk B.D w₀ (Z.thin.thin.M) (dk B.D w₀ (Z.thin.thin.M) i ((Z.thin.thin.M).primary i)))
local notation "Ωₜ"=>ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift
local notation "φₜ"=>ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift

structure EscapeContactData where
  S₀:Set (Fin m×ℝ)
  measurable:MeasurableSet S₀
  sub:S₀⊆Bad
  mass:lm X S₀=lm X Bad
  regular:∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good→vertical (Lift ℓ.val.1) ℓ.val.2 t∈source U.R
  start:S₀→ZMod p₀
  C:ContactData Aₜ (Λ:=S₀)
  gEq:∀ℓ,C.g ℓ=vertical (Lift ℓ.val.1) ℓ.val.2
  good:∀ℓ,∀t∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ),linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good
  firstPrim:∀ℓ,C.g ℓ (C.t 0 ℓ)∈(Z.trim.bundle.arch).isle (some (primaryIndex A M s U B w₀ L Ar arc Z (start ℓ)))
  lastOut:∀ℓ,C.g ℓ (C.t (C.N ℓ) ℓ)∈(Z.trim.bundle.arch).isle none
  noPrim:∀ℓ y,y∈Ioo (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→∀i∈Prim,C.g ℓ y∉(Z.trim.bundle.arch).isle (some i)
  noOut:∀ℓ y,y∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→C.g ℓ y∈(Z.trim.bundle.arch).isle none→y=C.t (C.N ℓ) ℓ
  R:RawRegistry Hs Ls Ωₜ φₜ (Λ:=S₀)
  idxEq:R.idx=fun ℓ=>ℓ.val.1
  xEq:R.x=fun ℓ=>ℓ.val.2
  tEq:R.t=C.t
  eEq:R.e=endAt Aₜ C
  freeEq:R.free=free Aₜ C
  physical:∀k ℓ (hk:ℓ∈R.free k) (u:J),(R.gap k ℓ hk u:ℂ)=C.g ℓ (C.t k ℓ+(u:ℝ)*(C.t (k+1) ℓ-C.t k ℓ))
  W:RetainedRegistry Aₜ Hs Ls C Ωₜ φₜ R Prim ((primaryIndex A M s U B w₀ L Ar arc Z)∘start)

include hBad hInj hMax hStart in
theorem actual_relative_escape_contacts:Nonempty (EscapeContactData A M s U B w₀ L Ar arc Z Ls Lift (Bad:=Bad)):=by
  have hBoundary:∀z∈(Z.trim.bundle.arch).W,(∃i,z∈Z.trim.bundle.Γ i '' Icc 0 1)↔
      ∃i,z∈(Z.trim.bundle.arch).isle i\(Z.trim.bundle.arch).intr i:=by
    apply actual_arch_bidirectional_boundary Z.trim.bundle.Γ
    · intro z hz he
      exact Z.trim.bundle.contour z (Z.trim.bundle.archW ▸ hz) he
    · intro j x
      obtain ⟨hz,I,hi,hn⟩:=Z.contourRev j x
      exact ⟨Z.trim.bundle.archW.symm ▸ hz,I,hi,hn⟩
  obtain ⟨E₀,hE₀m,hE₀n,hIndexed⟩:=actual_indexed_raw_class_borel Lift hInj Aₜ Pprim
    Z.trim.bundle.archW Z.trim.bundle.Γ Z.contourC1 Z.contourSep hBoundary
  obtain ⟨S₁,hS₁,hS₁B,hM₁,hRegular₁,hContact₁⟩:=actual_escape_clean_labels Lift hInj B.D.sourcePunctureFinite
    Z.trim.bundle.Γ Z.trim.bundle.diff hBad
  obtain ⟨S₀,hS,hSub,hM₀,hClean⟩:=actual_extra_clean_labels (X:=X) S₁ hS₁ E₀ hE₀m hE₀n
  have hSB:=hSub.trans hS₁B
  have hMass:=hM₀.trans hM₁
  have hReg:∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good→vertical (Lift ℓ.val.1) ℓ.val.2 t∈source U.R:=by
    intro ℓ t ht
    have hz:vertical (Lift ℓ.val.1) ℓ.val.2 t∈(A.time.A (s*p₀)).D:=((Lift ℓ.val.1).endpoint_maps_eq ht).1
    exact ⟨hz,U.R.maps hz,fun h=>hRegular₁ ℓ.val (hSub ℓ.property) t ht ⟨hz,h⟩⟩
  have hFinite:∀ℓ:S₀,∀a b:ℝ,(∀t∈Icc a b,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good)→
      {t∈Icc a b|leaf (Lift ℓ.val.1) ℓ.val.2 t∈boundarySet Aₜ}.Finite:=by
    intro ℓ a b hGood
    apply (hContact₁ ℓ.val (hSub ℓ.property) a b hGood).subset
    intro t ht
    refine ⟨ht.1,Z.trim.bundle.contour _ (((Lift ℓ.val.1).endpoint_maps_eq (hGood t ht.1)).1) ?_⟩
    exact mem_iUnion.1 ht.2
  have hP:∀k:Fin U.P.m,k∈Pprim↔k∈Prim:=by
    intro k
    simp only [Finset.mem_image,Finset.mem_univ,true_and,mem_range]
  have hU:closure Vₜ⊆(A.time.A (s*p₀)).D:=by
    change closure (region (A.time.A (s*p₀)).D Z.trim.V U.R.G)⊆(A.time.A (s*p₀)).D
    rw[Z.trim.sourceClosureEq]
    exact inter_subset_left
  have hS':∀ℓ:S₀,∃ε>0,∀t∈Ioo (0:ℝ) ε,∃i∈Pprim,leaf (Lift ℓ.val.1) ℓ.val.2 t∈(Z.trim.bundle.arch).intr (some i):=by
    intro ℓ
    obtain ⟨ε,hε,hS⟩:=hStart ℓ.val (hSB ℓ.property)
    refine ⟨ε,hε,fun t ht=>?_⟩
    obtain ⟨i,hi⟩:=hS t ht
    let k:=primaryIndex A M s U B w₀ L Ar arc Z i
    refine ⟨k,Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    dsimp only [k, primaryIndex]
    rw[Z.trim.bundle.archInner,(Z.thin.F).apply_symm_apply]
    exact hi
  have hOut:(closure Vₜ)ᶜ⊆(Z.trim.bundle.arch).intr none:=by rw[Z.trim.bundle.archOuter];exact subset_rfl
  obtain ⟨u,k,hk,hWin⟩:=actual_indexed_escape_windows Lift Aₜ Pprim hS Z.trim.bundle.archW
    (fun ℓ=>hMax ℓ.val (hSB ℓ.property)) Z.trim.sourceCompact hU hOut hS'
  let id₀:S₀→Fin m:=fun ℓ=>ℓ.val.1
  let x:S₀→ℝ:=fun ℓ=>ℓ.val.2
  have hIdx:Measurable id₀:=measurable_fst.comp measurable_subtype_coe
  have hx:Measurable x:=measurable_snd.comp measurable_subtype_coe
  have hAll(ℓ:S₀):∀t∈Icc (lo u k ℓ) (hi u k ℓ),linePt (x ℓ) t∈(Lift (id₀ ℓ)).Good:=(hWin ℓ).2.2.2.1
  let D₀:=fullContacts Lift Aₜ Pprim id₀ x hIdx hx u k hk
    (fun ℓ=>(hWin ℓ).1) (fun ℓ=>(hWin ℓ).2.1) (fun ℓ=>(hWin ℓ).2.2.1) hAll
    (fun ℓ=>hFinite ℓ _ _ (hAll ℓ)) (fun ℓ=>by obtain ⟨i,hi,he⟩:=(hWin ℓ).2.2.2.2.1;exact ⟨i,hi,(Z.trim.bundle.arch).sub _ he⟩)
    (fun ℓ=>(Z.trim.bundle.arch).sub none ((hWin ℓ).2.2.2.2.2))
  obtain ⟨C,aIdx,bIdx,haMeas,hbMeas,hFirstIdx,hLastIdx,hCNum,hCTime,hg,hRange,hFirst,hLast,hNoPrim,hNoOut⟩:=
    actual_measured_trim_offsets Aₜ Pprim D₀
  have hGeomBorel:=hIndexed hS hClean u k hk D₀ C aIdx bIdx hFirstIdx hLastIdx hCNum hCTime hg
    (fun ℓ=>⟨rfl,rfl⟩) hAll (fun ℓ t=>rfl)
    (fun ℓ=>(hWin ℓ).2.2.2.2)
  have hXeq:((Z.trim.bundle.arch).Wᶜ∪⋃i,(Z.trim.bundle.arch).isle i)ᶜ=Xₜ:=
    actual_arch_forbidden_compl_eq Aₜ Z.trim.bundle.archW inter_subset_left Z.trim.bundle.archIsle
  rw [hXeq] at hGeomBorel
  have hg':∀ℓ,C.g ℓ=vertical (Lift ℓ.val.1) ℓ.val.2:=fun ℓ=>congrFun hg ℓ
  have hGood:∀ℓ,∀t∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ),linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good:=
    fun ℓ t ht=>hAll ℓ t (hRange ℓ ht)
  have hStart' (ℓ:S₀):∃i:ZMod p₀,C.g ℓ (C.t 0 ℓ)∈(Z.trim.bundle.arch).isle (some (primaryIndex A M s U B w₀ L Ar arc Z i)):=by
    obtain ⟨z,hz,hM⟩:=hFirst ℓ
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.1 hz
    exact ⟨i,hM⟩
  choose start hSt using hStart'
  have hStart''(ℓ:S₀):
      primaryIndex A M s U B w₀ L Ar arc Z (start ℓ)∈Prim∧endAt Aₜ C 0 ℓ=some (primaryIndex A M s U B w₀ L Ar arc Z (start ℓ)):=by
    refine ⟨mem_range_self _,(Z.trim.bundle.arch).disj _ _ _ (actual_endAt Aₜ C 0 ℓ (Nat.zero_le _)) (hSt ℓ)⟩
  have hEnd(ℓ:S₀):endAt Aₜ C (C.N ℓ) ℓ=none:=
    (Z.trim.bundle.arch).disj _ _ _ (actual_endAt Aₜ C (C.N ℓ) ℓ le_rfl) (hLast ℓ)
  have hCoord:∀ℓ t,t∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→
      ∀z:C.g ℓ t∈Xₜ,∃p:(x ℓ,t)∈Ωₜ (id₀ ℓ),φₜ (id₀ ℓ) ⟨_,p⟩=⟨C.g ℓ t,z⟩:=by
    intro ℓ t ht hz
    have h1:=hGood ℓ t ht
    have h2:vertical (Lift ℓ.val.1) ℓ.val.2 t∈Xₜ:=hg' ℓ ▸ hz
    exact ⟨⟨h1,h2⟩,Subtype.ext (congrFun (hg' ℓ).symm t)⟩
  obtain ⟨R,hRi,hRx,hRt,hRe,hRf,hPhys⟩:=actual_raw_registry_literal Aₜ Z.trim.bundle.archIsle Hs Ls Exs C
    id₀ x hIdx hx Ωₜ φₜ hCoord
    (fun β hβ=>⟨(hGeomBorel β hβ Hs Ls Z.trim.bundle.holes Exs id isProperMap_id).1,
      fun C₀ H₀ L₀ Ex₀ q₀ hq₀=>(hGeomBorel β hβ H₀ L₀ C₀ Ex₀ q₀ hq₀).2⟩)
  have hCompact(C₁:Set Xₜ)(hc:IsCompact C₁)(i:Option (Fin U.P.m)):(Subtype.val '' C₁)ᶜ∈physicalF Vₜ Kₜ i:=
    actual_compact_avoids_ends (hc.image continuous_subtype_val) (fun z hz=>by obtain ⟨v,_,rfl⟩:=hz;exact v.property) i
  obtain ⟨W⟩:=actual_retained_registry Aₜ Z.trim.bundle.archIsle Hs Ls Exs C Ωₜ φₜ R
    Z.trim.bundle.holes.openDomain hCompact hRe hRf hPhys Prim
    ((primaryIndex A M s U B w₀ L Ar arc Z)∘start) hStart'' hEnd
    (fun ℓ t ht i hi=>hNoPrim ℓ t ht i ((hP i).2 hi)) hNoOut
  exact ⟨⟨S₀,hS,hSB,hMass,hReg,start,C,hg',hGood,hSt,hLast,(fun ℓ t ht i hi=>hNoPrim ℓ t ht i ((hP i).2 hi)),hNoOut,R,hRi,hRx,hRt,hRe,hRf,hPhys,W⟩⟩
end GeneralMultibrot.ActualALRelativeEscapeContactProvider
