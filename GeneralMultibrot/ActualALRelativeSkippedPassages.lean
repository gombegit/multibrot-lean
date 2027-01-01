/- Recovery reconstruction: a raw contact interval omitted from
the exact retained nontrivial class list has one true enlarged
upper island and fixed-endpoint homotopy to a path inside it.
This works for both inside and proper-trivial actual excursions. -/
module
public import GeneralMultibrot.ActualALRelativeUpperWalkLeaves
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
open GeneralMultibrot.ActualALProperTrimCover (thinTarget)
namespace GeneralMultibrot.ActualALRelativeSkippedPassages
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

variable {A M s U B w₀ L Ar arc Z u Ls Lift}

theorem actual_raw_cut_window(ℓ:Uleaf)(k:ℕ)(hk:k<(C₁.C).N ℓ.1):
    Icc ((C₁.C).t k ℓ.1) ((C₁.C).t (k+1) ℓ.1)⊆Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1):=
  Icc_subset_Icc (((C₁.C).order ℓ.1).monotoneOn (Nat.zero_le _) hk.le (Nat.zero_le _))
    (((C₁.C).order ℓ.1).monotoneOn hk (mem_Iic.mpr le_rfl) hk)

section
variable {C₁}
def rawUpperCut(ℓ:Uleaf)(k:ℕ)(hk:k<(C₁.C).N ℓ.1):C(unitInterval,Regular u):=
  closedCut F ℓ ((C₁.C).t k ℓ.1) ((C₁.C).t (k+1) ℓ.1) (actual_raw_cut_window C₁ ℓ k hk)
    (((C₁.C).order ℓ.1) hk.le hk (by omega)).le

end

theorem actual_contact_not_intr(ℓ:Uleaf)(k:ℕ)(hk:k≤(C₁.C).N ℓ.1):
    ∀e:Option (Fin U.P.m),(C₁.C).g ℓ.1 ((C₁.C).t k ℓ.1)∉(Z.trim.bundle.arch).intr e:=by
  obtain ⟨j,hj,hNo⟩:=mem_iUnion.1 ((C₁.C).boundary ℓ.1 k hk)
  intro i hI
  have he:=(Z.trim.bundle.arch).disj _ _ _ hj ((Z.trim.bundle.arch).sub i hI)
  exact hNo (he.symm ▸ hI)

section
variable {C₁}
theorem actual_raw_point(ℓ:Uleaf)(k:ℕ)(hk:k≤(C₁.C).N ℓ.1):
    (factor u (g ℓ ((C₁.C).t k ℓ.1))).val=(C₁.C).g ℓ.1 ((C₁.C).t k ℓ.1):=
  actual_upper_window_point F ℓ ⟨((C₁.C).order ℓ.1).monotoneOn (Nat.zero_le _) hk (Nat.zero_le _),
    ((C₁.C).order ℓ.1).monotoneOn hk (mem_Iic.mpr le_rfl) hk⟩

end

theorem actual_raw_contact_no_fine_open(ℓ:Uleaf)(k:ℕ)(hk:k≤(C₁.C).N ℓ.1):
    ∀i:ZMod p₀,(π (g ℓ ((C₁.C).t k ℓ.1)):ℂ)∉(Z.thin.thin.M).V i:=by
  intro i hi
  have hz:(factor u (g ℓ ((C₁.C).t k ℓ.1))).val∈region (A.time.A (s*p₀)).D ((Z.thin.thin.M).V i) U.R.G:=by
    refine ⟨(factor u _).property.1,?_⟩
    exact hi
  rw[actual_whole_open_inverse B.D w₀ M₀ Z.thin.thin.hJ Z.thin.thin.hJV i] at hz
  obtain ⟨I,hI⟩:=mem_iUnion.1 hz
  let k':=(Z.thin.F).symm I.val
  have hPhys:(C₁.C).g ℓ.1 ((C₁.C).t k ℓ.1)∈(Z.trim.bundle.arch).intr (some k'):=by
    rw[Z.trim.bundle.archInner,(Z.thin.F).apply_symm_apply,←actual_raw_point F ℓ k hk]
    exact hI
  exact actual_contact_not_intr C₁ ℓ k hk _ hPhys

theorem actual_raw_start_inner(ℓ:Uleaf)(k:ℕ)(hk:k<(C₁.C).N ℓ.1):
    ∃j:Fin U.P.m,endR k ℓ.1=some j:=by
  cases he:endR k ℓ.1 with
  | some j=>exact ⟨j,rfl⟩
  | none=>
    have hY:(C₁.C).g ℓ.1 ((C₁.C).t k ℓ.1)∈(Z.trim.bundle.arch).isle none:=he ▸ actual_endAt As C k ℓ.1 hk.le
    have ht:(C₁.C).t k ℓ.1∈Icc ((C₁.C).t 0 ℓ.1) ((C₁.C).t ((C₁.C).N ℓ.1) ℓ.1):=
      ⟨((C₁.C).order ℓ.1).monotoneOn (Nat.zero_le _) hk.le (Nat.zero_le _),((C₁.C).order ℓ.1).monotoneOn hk.le (mem_Iic.mpr le_rfl) hk.le⟩
    exact False.elim (((C₁.C).order ℓ.1 hk.le (mem_Iic.mpr le_rfl) hk).ne (C₁.noOut ℓ.1 _ ht hY))

theorem actual_raw_mark(ℓ:Uleaf)(k:ℕ)(hk:k≤(C₁.C).N ℓ.1)(j:Fin U.P.m)
    (hj:endR k ℓ.1=some j):
    (factor u (g ℓ ((C₁.C).t k ℓ.1))).val∈Kₜ j:=by
  rw[actual_raw_point F ℓ k hk,←show (Z.trim.bundle.arch).isle (some j)=Kₜ j from Z.trim.bundle.archIsle _]
  exact hj ▸ actual_endAt As C k ℓ.1 hk

variable {C₁}

/-- A single excluded raw interval can be transported inside its
own enlarged upper component with the precise closed target mark. -/
theorem actual_raw_skipped_pas(ℓ:Uleaf)(k:ℕ)(hk:k<(C₁.C).N ℓ.1)
    (hSkip:¬freeNT Hs Ls (ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift)
      (ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift) C₁.R ℓ.1 k):
    ∃I:Isl Q π,g ℓ ((C₁.C).t k ℓ.1)∈fineClosed Q π I∧g ℓ ((C₁.C).t (k+1) ℓ.1)∈fineClosed Q π I∧
      (∀y∈Icc ((C₁.C).t k ℓ.1) ((C₁.C).t (k+1) ℓ.1),∀J:Isl Q π,g ℓ y∈fineClosed Q π J→J=I)∧
      ∃b:unitInterval→Regular u,Continuous b∧(∀t,b t∈I.2.val)∧
        Hom ((AA).S {I}) {g ℓ ((C₁.C).t k ℓ.1)} {g ℓ ((C₁.C).t (k+1) ℓ.1)} b (rawUpperCut F ℓ k hk):=by
  let a':ℝ:=(C₁.C).t k ℓ.1
  let b':ℝ:=(C₁.C).t (k+1) ℓ.1
  have hab:a'<b':=(C₁.C).order ℓ.1 hk.le hk (by omega)
  have hW:=actual_raw_cut_window C₁ ℓ k hk
  let Γ:=rawUpperCut F ℓ k hk
  let γ:C(unitInterval,ℂ):=⟨fun t=>(C₁.C).g ℓ.1 (a'+(t:ℝ)*(b'-a')),
    ((C₁.C).cont ℓ.1).comp_continuous (by fun_prop) (fun t=>hW (by
      constructor <;> nlinarith[mul_nonneg t.property.1 (sub_nonneg.2 hab.le),
        mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 hab.le)]))⟩
  have hΓ(t:unitInterval):(factor u (Γ t)).val=γ t:=actual_closed_cut_point F ℓ _ _ _ _ t
  obtain ⟨j,hj⟩:=actual_raw_start_inner C₁ ℓ k hk
  have hJ0:(C₁.C).g ℓ.1 a'∈Kₜ j:=by
    rw[←actual_raw_point F ℓ k hk.le]
    exact actual_raw_mark C₁ F ℓ k hk.le j hj
  have hAlt:FreeGap As ((C₁.C).g ℓ.1) (fun k=>(C₁.C).t k ℓ.1) k∨
      MapsTo ((C₁.C).g ℓ.1) (Icc a' b') ((Z.trim.bundle.arch).isle (endR k ℓ.1)):=by
    apply contact_free_gap hab (hW (left_mem_Icc.mpr hab.le)).1 (hW (right_mem_Icc.mpr hab.le)).2
      ((C₁.C).cont ℓ.1) ?_ (actual_endAt As C k ℓ.1 hk.le)
    intro y hy hBad
    obtain ⟨i,hi,hn⟩:=hBad.2
    exact hn ((C₁.C).clear ℓ.1 k hk y hy i hi)
  have h0:γ 0∈Kₜ j:=by simpa [γ] using hJ0
  have hCase:γ 1∈Kₜ j∧((∀v,γ v∈Kₜ j)∨
      ∃hγ:∀t:unitInterval,t≠0→t≠1→γ t∈Xₜ,PTriv (gapPath γ hγ)):=by
    rcases hAlt with hFree|hStay
    · obtain ⟨γ',hEq,hγ',hL,hR,_,_,hp,hLow,hHigh⟩:=actual_free_completed_gap As Z.trim.bundle.archIsle Exs hab
        (((C₁.C).cont ℓ.1).mono hW) _ _ (actual_endAt As C k ℓ.1 hk.le) (actual_endAt As C (k+1) ℓ.1 hk) hFree
      have he:γ'=γ:=ContinuousMap.ext (fun t=>hEq t)
      subst γ'
      have hFree':ℓ.1∈C₁.R.free k:=C₁.freeEq ▸ (actual_raw_free_iff As C ℓ.1 k hk).2 hFree
      have hTriv:rawTriv Hs Ls (ActualALIndexedPartialLift.Ω (E:=Xₜ) Lift)
          (ActualALIndexedPartialLift.srcMap (E:=Xₜ) Lift) C₁.R k ℓ.1:=by
        by_contra hn
        exact hSkip ⟨hFree',hn⟩
      have hCmp(C':Set Xₜ)(hc:IsCompact C')(i:Option (Fin U.P.m)):
          (Subtype.val '' C')ᶜ∈physicalF Vₜ Kₜ i:=
        actual_compact_avoids_ends (hc.image continuous_subtype_val) (by rintro _ ⟨v,_,rfl⟩;exact v.property) i
      have hT:PTriv (gapPath γ hγ'):=by
        have hEq:C₁.R.gap k ℓ.1 hFree'=gapPath γ hγ':=funext fun t=>Subtype.ext (C₁.physical k ℓ.1 hFree' t)
        rw[←hEq]
        exact (actual_raw_triv_iff Hs Ls _ _ C₁.R Z.trim.bundle.holes.openDomain hCmp k ℓ.1 hFree').1 hTriv
      have hSame:endR k ℓ.1=endR (k+1) ℓ.1:=(actual_trivial_contraction Hs Ls (gapPath γ hγ') _ _
        (hLow (Ls.k _) (Ls.pos _)) (hHigh (Ls.k _) (Ls.pos _)) hT).1
      exact ⟨by rw[←hSame,hj] at hR;exact hR,Or.inr ⟨hγ',hT⟩⟩
    · have hStay':∀v:unitInterval,γ v∈Kₜ j:=by
        intro v
        have he:γ v∈(Z.trim.bundle.arch).isle (endR k ℓ.1):=hStay (by
          constructor <;> nlinarith[mul_nonneg v.property.1 (sub_nonneg.2 hab.le),
            mul_nonneg (sub_nonneg.2 v.property.2) (sub_nonneg.2 hab.le)])
        rw[hj,Z.trim.bundle.archIsle] at he
        exact he
      exact ⟨hStay' 1,Or.inl hStay'⟩
  let i:=ov B.D w₀ M₀ (F₀ j)
  let V₁:=region (A.time.A (s*p₀)).D (largeFill A M s U B w₀ L Ar arc Z i) U.R.G
  have hVo:IsOpen V₁:=actual_region_open (A.time.A (s*p₀)).Dopen (actual_large_fill_open A M s U B w₀ L Ar arc Z i) U.R.diff.continuousOn
  have hK:Kₜ j⊆V₁:=by
    have hSub:Kₜ j⊆region (A.time.A (s*p₀)).D (closure ((Z.thin.thin.M).V i)) U.R.G:=by
      intro v hv
      have h:v∈⋃I:{I:Disk B.D w₀ M₀//ov B.D w₀ M₀ I=i},closedDisk B.D w₀ M₀ I.val:=mem_iUnion.2 ⟨⟨F₀ j,rfl⟩,hv⟩
      exact (actual_whole_closed_inverse B.D w₀ M₀ hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg i).symm ▸ h
    exact hSub.trans (inter_subset_inter_right _ (preimage_mono (actual_large_fill_closed A M s U B w₀ L Ar arc Z i)))
  have hMap:∀x:source U.R,x.val∈V₁→proj U.R x∈(Z.trim.collars).large i:=by
    intro x hx
    rw[actual_large_fill_exact A M s U B w₀ L Ar arc Z]
    exact hx.2
  have hFree:∀x:source U.R,x.val∈Xₜ→∀v:ZMod p₀,(proj U.R x:ℂ)∉closure ((Z.thin.thin.M).V v):=by
    intro x hx v
    have hY:U.R.G x.val∈trimmed H L a:=(actual_source_thin_iff A M s U B w₀ L Ar arc Z x).1 hx
    have hT:U.R.G x.val∈thinTarget B.D w₀ M₀ Z.trim.V:=Z.trim.thinTrimEq ▸ hY
    exact fun h=>hT.2 (mem_iUnion.2 ⟨v,h⟩)
  have e₀:Γ 0=g ℓ ((C₁.C).t k ℓ.1):=by simp [Γ,rawUpperCut,closedCut]
  have e₁:Γ 1=g ℓ ((C₁.C).t (k+1) ℓ.1):=by simp [Γ,rawUpperCut,closedCut]
  have hEnds(v:ZMod p₀):(π (Γ 0):ℂ)∉(Z.thin.thin.M).V v∧(π (Γ 1):ℂ)∉(Z.thin.thin.M).V v:=by
    rw [e₀,e₁]
    exact ⟨actual_raw_contact_no_fine_open C₁ F ℓ k hk.le v,actual_raw_contact_no_fine_open C₁ F ℓ (k+1) hk v⟩
  obtain ⟨I,hI,hI0,hI1,hOnly,b,hbc,hb,hHom⟩:=actual_local_skipped_pas Q π (projection_cover B.D.cover u)
    B.D.cover (actual_frame_factor_cover B.D w₀ u).2.continuous (fun z=>(projection_factor u z).symm)
    Z.trim.bundle.holes Hs Exs (actual_source_thin_regular A M s U B w₀ L Ar arc Z) j i hVo hK hMap hFree Γ γ hΓ h0 hCase.1 hCase.2 hEnds
  have hClosed0:Γ 0∈fineClosed Q π I:=by
    obtain ⟨J,hJ,hJ0,_⟩:=actual_upper_contact_label A M s U B w₀ L Ar arc Z u j (Γ 0) (hΓ 0 ▸ h0)
    exact actual_component_mark_unique Q π J I hJ0.1 hI0 ▸ hJ0
  have hClosed1:Γ 1∈fineClosed Q π I:=by
    obtain ⟨J,hJ,hJ1,_⟩:=actual_upper_contact_label A M s U B w₀ L Ar arc Z u j (Γ 1) (hΓ 1 ▸ hCase.1)
    exact actual_component_mark_unique Q π J I hJ1.1 hI1 ▸ hJ1
  rw [e₀] at hClosed0
  rw [e₁] at hClosed1
  rw [e₀,e₁] at hHom
  refine ⟨I,hClosed0,hClosed1,?_,b,hbc,hb,hHom⟩
  intro y hy J hJ
  let v:unitInterval:=⟨(y-a')/(b'-a'),div_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hab.le),
    (div_le_one₀ (sub_pos.2 hab)).2 (by linarith[hy.2])⟩
  have he:a'+(v:ℝ)*(b'-a')=y:=by dsimp[v];rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')];ring
  apply hOnly v J
  change g ℓ (a'+(v:ℝ)*(b'-a'))∈fineClosed Q π J
  rwa[he]

end GeneralMultibrot.ActualALRelativeSkippedPassages
