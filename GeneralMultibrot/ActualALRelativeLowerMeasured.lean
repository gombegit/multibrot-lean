/- Recovery reconstruction: literal actual lower measured walk Base.
The class counts and omitted metrics are those proved on the same
relative positive trimmed source. Contact registry and every metric
are on the identical original measured labelled partial leaf. Upper
Galois/Cover and large-p average are not asserted here. -/
module
public import GeneralMultibrot.ActualALRelativeLowerCount
public import GeneralMultibrot.ActualALRelativeOmittedMetric
public import GeneralMultibrot.ActualALRetainedReadouts
public import GeneralMultibrot.ActualALSewnLiteralBase
public import GeneralMultibrot.ActualALPartialLeafSmooth
public import GeneralMultibrot.ActualALEscapingPartialFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval ENNReal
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
open GeneralMultibrot.ActualALSewnLiteralBorel (RawRegistry)
namespace GeneralMultibrot.ActualALRelativeLowerMeasured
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

local notation "Hs"=>Z.trim.bundle.S
local notation "Exs"=>Z.trim.bundle.Ex
local notation "F₀"=>Z.thin.F
local notation "Aₜ"=>Z.trim.bundle.arch
variable (Ls:LowSystem Z.trim.bundle.S)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))
local notation "Pr"=>proj Hs Ls H L q₀
  (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z)) arc hneq B.targetHoles.openDomain

def primaryIndex(i:ZMod p₀):Fin U.P.m:=(Z.thin.F).symm (dk B.D w₀ M₀ i ((Z.thin.thin.M).primary i))
local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

include hB0 hB1 in
/-- The actual whole lower quotient uses the true selected local
physical source component cardinal bound. -/
theorem actual_disk_class_count
    (hCount:∀k:Fin U.P.m,∀α:Ar.Arc,
      Ar.asrc α=ov B.D w₀ M₀ (F₀ k)→
      {v:Seg Hs Ls | src Hs Ls v=k∧Pr v=some α}.encard≤deg B.D w₀ M₀ (F₀ k))
    (Y:Disk B.D w₀ M₀)(α:Ar.Arc):
    {v:Seg Hs Ls | F₀ (src Hs Ls v)=Y∧Pr v=some α}.encard≤deg B.D w₀ M₀ Y:=by
  let k:=(Z.thin.F).symm Y
  have hk:F₀ k=Y:=(Z.thin.F).apply_symm_apply Y
  rw[←hk]
  have he:{v:Seg Hs Ls | F₀ (src Hs Ls v)=F₀ k∧Pr v=some α}
      ={v:Seg Hs Ls | src Hs Ls v=k∧Pr v=some α}:=by
    ext v
    simp only[mem_setOf_eq,(Z.thin.F).injective.eq_iff]
  rw[he]
  rcases eq_or_ne (Ar.asrc α) (ov B.D w₀ M₀ (F₀ k)) with heq|hne
  · exact hCount k α heq
  · have hEmpty:{v:Seg Hs Ls | src Hs Ls v=k∧Pr v=some α}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.2
      intro v hv
      apply hne
      rw [←hv.1]
      exact (actual_projected_seg_marks A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 v α hv.2).1
    rw[hEmpty,encard_empty]
    exact bot_le

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable {S₀:Set (Fin m×ℝ)}(hm:MeasurableSet S₀)
variable (start:S₀→ZMod (towerPeriod 1 T'.relative (level+1)))
variable (C:ContactData (Z.trim.bundle.arch) (Λ:=S₀))
variable (Ω:Fin m→Set (ℝ×ℝ))(φ:∀i,C(Ω i,(sourceThin A M s U B w₀ L Ar arc Z)))
variable (R:RawRegistry (Z.trim.bundle.S) Ls Ω φ (Λ:=S₀))
variable (W:RetainedRegistry (Z.trim.bundle.arch) (Z.trim.bundle.S) Ls C Ω φ R (range (primaryIndex A M s U B w₀ L Ar arc Z)) ((primaryIndex A M s U B w₀ L Ar arc Z)∘start))
local notation "W₀"=>W.W
section
variable {A M s U B w₀ L Ar arc Z Ls start C Ω φ R}
def gapIndex(ℓ:S₀)(n:ℕ):Fin (W₀ ℓ).n:=
  if h:n<(W₀ ℓ).n then ⟨n,h⟩ else ⟨0,(W₀ ℓ).pos⟩

theorem gapIndex_eq(ℓ:S₀)(n:ℕ)(hn:n<(W₀ ℓ).n):
    gapIndex W ℓ n=⟨n,hn⟩:=by simp[gapIndex,hn]

def seg(ℓ:S₀)(n:ℕ):Seg Hs Ls:=mk Hs Ls (ActualALRetainedReadouts.segment Aₜ Hs Ls Exs C Ω φ R Prim _ W ℓ (gapIndex W ℓ n))
theorem actual_seg_src(ℓ:S₀)(n:ℕ)(hn:n<(W₀ ℓ).n):
    src Hs Ls (seg W ℓ n)=(W₀ ℓ).src ⟨n,hn⟩:=by
  rw[seg,mk_src,gapIndex_eq W ℓ n hn]
  rfl
theorem actual_seg_tgt(ℓ:S₀)(n:ℕ)(hn:n<(W₀ ℓ).n):
    tgt Hs Ls (seg W ℓ n)=(W₀ ℓ).tgt ⟨n,hn⟩:=by
  rw[seg,mk_tgt,gapIndex_eq W ℓ n hn]
  rfl
def piece(ℓ:S₀)(n:ℕ):Set ℝ:=if h:n<(W₀ ℓ).n then
  Ioo ((W₀ ℓ).left ⟨n,h⟩) ((W₀ ℓ).right ⟨n,h⟩) else ∅

end

variable (Flow₀:PrimitiveQuantitative.Flow (((lm X).comap (Subtype.val:S₀→Fin m×ℝ))) (volume.restrict (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D) (ENNReal.ofReal (1:ℝ)))
variable (hg:∀ℓ,C.g ℓ=vertical (Lift ℓ.val.1) ℓ.val.2)
variable (hGood:∀ℓ,∀t∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ),linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good)
variable (hPos:∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good→
  Flow₀.pos (ℓ,t)=(Lift ℓ.val.1).endpoint (linePt ℓ.val.2 t))
variable (hSpeed:∀ℓ:S₀,∀t:ℝ,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good→
  Flow₀.speed (ℓ,t)=‖deriv (Lift ℓ.val.1).endpoint (linePt ℓ.val.2 t)‖ₑ)

include hg hGood hPos hSpeed hB0 in
theorem actual_relative_flow_end_metric(Y:Disk B.D w₀ M₀)(J₀:Finset Ar.Arc)
    (hJ:∀α∈J₀,Ar.asrc α=ov B.D w₀ M₀ Y):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂volume.restrict (A.time.A (s*p₀)).D)≤ENNReal.ofReal
      (deg B.D w₀ M₀ Y*(Ar.lw (ov B.D w₀ M₀ Y)-(∑α∈J₀,Ar.X α)+2*J₀.card+2))∧
      ∀ℓ n,n<(W₀ ℓ).n→F₀ (src Hs Ls (seg W ℓ n))=Y→
        (∀α∈J₀,Pr (seg W ℓ n)≠some α)→1≤Flow₀.len ρ ℓ (piece W ℓ n):=by
  let k:=(Z.thin.F).symm Y
  have he:F₀ k=Y:=(Z.thin.F).apply_symm_apply Y
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_relative_omitted_metric A M s U B w₀ L Ar arc Z hB0 k J₀
    (fun α ha=>he.symm ▸ hJ α ha)
  refine ⟨ρ,hρ,(lintegral_mono' Measure.restrict_le_self le_rfl).trans (he ▸ hArea),?_⟩
  intro ℓ n hn hY hO
  let j':Fin (W₀ ℓ).n:=⟨n,hn⟩
  have hK:(W₀ ℓ).src j'=k:=(Z.thin.F).injective (by
    rw[he,←hY,actual_seg_src W ℓ n hn])
  let u:ℝ:=(W₀ ℓ).left j'
  let v:ℝ:=(W₀ ℓ).right j'
  let gap:=(W₀ ℓ).seg j'
  let S':RawGap (U:=Vₜ) (K:=Kₜ) (C.g ℓ) u v (some k) ((W₀ ℓ).tgt j'):=
    ⟨gap.γ,gap.eq,gap.inner,by rw [←hK];exact gap.start,gap.finish,gap.proper,gap.nontriv⟩
  have hNo:∀α∈J₀,¬∃γ:MarkedPath (Y:=(physicalDomain (A.time.A 0).D (targetPalette A M))) (arc α),γ.path=q₀∘gapPath S'.γ S'.inner:=by
    intro α ha hM
    obtain ⟨γ,hγ⟩:=hM
    have hS:Pr (seg W ℓ n)=some α:=by
      rw[seg,gapIndex_eq W ℓ n hn]
      apply actual_marked_projected_path_selects _ _ _ _ _ _ _ _ _ _ _ γ
      change γ.path=q₀∘gapPath ((W₀ ℓ).seg j').γ ((W₀ ℓ).seg j').inner
      exact hγ
    exact hO α ha hS
  have huv:u<v:=((W₀ ℓ).bounds j').2.1
  have hSub:Icc u v⊆Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ):=by
    apply Icc_subset_Icc
    · rw[show u=C.t (W.ix ℓ j') ℓ from W.left ℓ j']
      exact (C.order ℓ).monotoneOn (Nat.zero_le _) (W.ix ℓ j').isLt.le (Nat.zero_le _)
    · rw[show v=C.t ((W.ix ℓ j':ℕ)+1) ℓ from W.right ℓ j']
      exact (C.order ℓ).monotoneOn (W.ix ℓ j').isLt (mem_Iic.mpr le_rfl) (W.ix ℓ j').isLt
  have hG:∀t∈Ioo u v,linePt ℓ.val.2 t∈(Lift ℓ.val.1).Good:=
    fun t ht=>hGood ℓ t (hSub (Ioo_subset_Icc_self ht))
  let g:=affineGap (Lift ℓ.val.1) ℓ.val.2 (u:=u) (v:=v)
  have hEq:∀t:J,g t=S'.γ (toClosed t):=by
    intro t
    rw[S'.eq,hg ℓ]
    rfl
  have hDiff:=actual_partial_affine_gap_deriv (Lift ℓ.val.1) ℓ.val.2 huv hG
  have hLen:=hTest S' hNo hEq hDiff.1 hDiff.2
  have hL:=actual_partial_gap_metric_transfer (Lift ℓ.val.1) ℓ.val.2 huv hG Flow₀ ℓ
    (fun t ht=>hPos ℓ t (hG t ht)) (fun t ht=>hSpeed ℓ t (hG t ht)) hρ hLen
  simpa only[piece,dif_pos hn,u,v,j'] using hL

variable [IsFiniteMeasure (((lm X).comap (Subtype.val:S₀→Fin m×ℝ)))](hna:∀ℓ:S₀,(((lm X).comap (Subtype.val:S₀→Fin m×ℝ))) {ℓ}=0)
variable (hCount:∀k:Fin U.P.m,∀α:Ar.Arc,
  Ar.asrc α=ov B.D w₀ (Z.thin.thin.M) ((Z.thin.F) k)→
  {v:Seg (Z.trim.bundle.S) Ls | src (Z.trim.bundle.S) Ls v=k∧(proj (Z.trim.bundle.S) Ls (M.marked.B.S.S) L (lowerQ A M s U B w₀ L Ar arc Z)
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 arc hneq B.targetHoles.openDomain) v=some α}.encard≤deg B.D w₀ (Z.thin.thin.M) ((Z.thin.F) k))

include hB0 hB1 hg hGood hPos hSpeed hna hCount in
def actual_relative_leaf_geometry:ActualLeafGeometry B.D w₀ M₀ Ar where
  Seg:=Seg Hs Ls
  sSrc:=F₀∘src Hs Ls
  sTgt:=fun v=>(tgt Hs Ls v).map F₀
  proj:=Pr
  proj_src:=fun v α h=>(actual_projected_seg_marks A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 v α h).1
  proj_tgt:=by
    intro v α h
    obtain ⟨k,hk,he⟩:=(actual_projected_seg_marks A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 v α h).2
    exact ⟨F₀ k,by simp[hk],he⟩
  lift_card:=actual_disk_class_count A M s U B w₀ L Ar arc Z Ls hneq hB0 hB1 hCount
  Leaf:=S₀
  mLeaf:=inferInstance
  μ:=(lm X).comap (Subtype.val:S₀→Fin m×ℝ)
  finμ:=inferInstance
  noatom:=hna
  start:=start
  slen:=fun ℓ=>(W₀ ℓ).n
  slen_pos:=fun ℓ=>(W₀ ℓ).pos
  seg:=seg W
  seg_start:=fun ℓ=>by
    rw[comp_apply,actual_seg_src W ℓ 0 (W₀ ℓ).pos,(W₀ ℓ).first]
    exact (Z.thin.F).apply_symm_apply _
  chain:=fun ℓ n hn=>by
    change (tgt Hs Ls (seg W ℓ n)).map F₀ = some (F₀ (src Hs Ls (seg W ℓ (n+1))))
    rw[actual_seg_tgt W ℓ n (by omega),actual_seg_src W ℓ (n+1) hn,(W₀ ℓ).chain ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl]
    rfl
  trim:=fun ℓ n h0 hn i he=>by
    apply (W₀ ℓ).trim ⟨n,hn⟩ h0
    exact ⟨i,(Z.thin.F).injective (((Z.thin.F).apply_symm_apply _).trans (by rw[comp_apply,actual_seg_src W ℓ n hn] at he;exact he.symm))⟩
  piece:=piece W
  piece_meas:=fun ℓ n=>by
    by_cases hn:n<(W₀ ℓ).n
    · simp only[piece,dif_pos hn];exact measurableSet_Ioo
    · simp[piece,hn]
  piece_sub:=fun ℓ n=>by
    by_cases hn:n<(W₀ ℓ).n
    · rw[piece,dif_pos hn]
      exact Ioo_subset_Ioo ((W₀ ℓ).bounds ⟨n,hn⟩).1.le ((W₀ ℓ).bounds ⟨n,hn⟩).2.2.le
    · rw[piece,dif_neg hn];exact empty_subset _
  piece_disj:=fun ℓ n n' hn hn' he=>by
    rw[piece,dif_pos hn,piece,dif_pos hn']
    rcases lt_or_gt_of_ne he with h|h
    · exact disjoint_left.2 (fun x hx hx'=>not_lt_of_ge ((W₀ ℓ).order ⟨n,hn⟩ ⟨n',hn'⟩ h) (hx'.1.trans hx.2))
    · exact disjoint_left.2 (fun x hx hx'=>not_lt_of_ge ((W₀ ℓ).order ⟨n',hn'⟩ ⟨n,hn⟩ h) (hx.1.trans hx'.2))
  UN:=ℂ
  mUN:=inferInstance
  AN:=volume.restrict (A.time.A (s*p₀)).D
  flow:=Flow₀
  end_metric:=actual_relative_flow_end_metric A M s U B w₀ L Ar arc Z Ls hneq hB0 Lift start C Ω φ R W Flow₀ hg hGood hPos hSpeed
end GeneralMultibrot.ActualALRelativeLowerMeasured
