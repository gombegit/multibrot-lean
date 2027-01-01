/- Recovery reconstruction: true compact source collars map to the
exact marked target end under the same physical radial inverse.
For an inner end use an open neighborhood of the entire closed
target contour disk; for the outer end use the compact complement
of the true outer positive contour neighborhoods. No symbolic
phase projection is substituted for an actual proper path. -/
module
public import GeneralMultibrot.ActualALRelativeGapEndpoints
public import GeneralMultibrot.ActualALPositiveTrimGapTails
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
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
open GeneralMultibrot.ActualALProperTrimCover (thinTarget)
namespace GeneralMultibrot.ActualALRelativeLowerMarks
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
def targetMark(j:Option (Fin U.P.m)):Option (Fin p₀):=j.map (mark A M s U)
def targetContour(e:Option (Fin p₀)):Set ℂ:=e.elim Z.trim.V (fun k=>(Z.thin.thin.M).V (ZMod.finEquiv p₀ k))
theorem actual_target_contour_point(e:Option (Fin p₀)){z:ℂ}(hz:z∈frontier (targetContour A M s U B w₀ L Ar arc Z e)):
    AtPositiveEnd (P:=(M.marked.B.S).P) a z e:=by
  cases e with
  | none=>
    change z∈frontier Z.trim.V at hz
    rw[Z.trim.boundary] at hz
    obtain ⟨u,hu,he⟩:=hz
    exact ⟨(u:ℂ)+(Z.trim.r₀:ℂ)*Complex.I,by simp[cuts,fullCut],he⟩
  | some k=>
    let i:=ZMod.finEquiv p₀ k
    change z∈frontier ((Z.thin.thin.M).V i) at hz
    rw[Z.thin.thin.hFr i] at hz
    obtain ⟨u,hu,he⟩:=hz
    have hi:phase i=k:=(ZMod.finEquiv p₀).symm_apply_apply k
    exact ⟨(u:ℂ)+(Z.thin.thin.r i:ℂ)*Complex.I,by simp[cuts,fullCut,i],by simpa only[hi] using he⟩

theorem actual_contour_pulled_neighborhood(e:Option (Fin p₀)){ε:ℝ}(hε:0<ε):
    ∃O:Set ℂ,IsOpen O∧frontier (targetContour A M s U B w₀ L Ar arc Z e)⊆O∧
      ∀z:trimmed H L a,(z:ℂ)∈O→(Z.trim.radial.symm z:ℂ)∈(M.marked.B.S).P e '' S ε:=by
  let C:=frontier (targetContour A M s U B w₀ L Ar arc Z e)
  have hPick(x:C):∃O:Set ℂ,IsOpen O∧x.val∈O∧
      ∀z:trimmed H L a,(z:ℂ)∈O→(Z.trim.radial.symm z:ℂ)∈(M.marked.B.S).P e '' S ε:=
    (actual_positive_trimmed_endpoint_neighborhood H L Z.small a
      (fun i=>⟨(Z.fullPositive i).le,Z.fullHalf i⟩) Z.fullSmall Z.fullPositive Z.trim.radialInverse e
      (actual_target_contour_point A M s U B w₀ L Ar arc Z e x.property)).2.2 ε hε
  choose O hO hM hTest using hPick
  exact ⟨⋃x:C,O x,isOpen_iUnion hO,fun z hz=>mem_iUnion.2 ⟨⟨z,hz⟩,hM _⟩,
    fun z hz=>by obtain ⟨x,hx⟩:=mem_iUnion.1 hz;exact hTest x z hx⟩

theorem actual_lower_mark_filter(j:Option (Fin U.P.m)){ε:ℝ}(hε:0<ε):
    ∃O∈physicalF Vₜ Kₜ j,∀z:Xₜ,z.val∈O→(q₀ z:ℂ)∈(M.marked.B.S).P (targetMark A M s U j) '' S ε:=by
  obtain ⟨Q,hQo,hFr,hQ⟩:=actual_contour_pulled_neighborhood A M s U B w₀ L Ar arc Z (targetMark A M s U j) hε
  cases j with
  | some k=>
    let i:=ov B.D w₀ M₀ (Z.thin.F k)
    have hi:phase i=U.P.index k:=by dsimp[i];rw[Z.thin.phaseLabel];exact (ZMod.finEquiv p₀).symm_apply_apply _
    have hEq:targetContour A M s U B w₀ L Ar arc Z (targetMark A M s U (some k))=(Z.thin.thin.M).V i:=by
      change (Z.thin.thin.M).V (ZMod.finEquiv p₀ (U.P.index k))=(Z.thin.thin.M).V i
      congr 1
      rw[←hi,phase,(ZMod.finEquiv p₀).apply_symm_apply]
    rw[hEq] at hFr
    let O₀:=(Z.thin.thin.M).V i∪Q
    have hOo:IsOpen O₀:=(Z.thin.thin.hJ i).isOpen.union hQo
    have hC:closure ((Z.thin.thin.M).V i)⊆O₀:=by rw[closure_eq_self_union_frontier];exact union_subset_union subset_rfl hFr
    let O:=(A.time.A (s*p₀)).D∩U.R.G⁻¹'O₀
    have hOo':IsOpen O:=(U.R.diff.continuousOn.isOpen_inter_preimage (A.time.A (s*p₀)).Dopen hOo)
    have hD:Kₜ k⊆region (A.time.A (s*p₀)).D (closure ((Z.thin.thin.M).V i)) U.R.G:=by
      intro z hz
      have hm:z∈⋃I:{I:Disk B.D w₀ M₀//ov B.D w₀ M₀ I=i},closedDisk B.D w₀ M₀ I.val:=
        mem_iUnion.2 ⟨⟨Z.thin.F k,rfl⟩,hz⟩
      exact (actual_whole_closed_inverse B.D w₀ M₀ hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg i).symm ▸ hm
    have hK:Kₜ k⊆O:=hD.trans (inter_subset_inter_right _ (preimage_mono hC))
    refine ⟨O,hOo'.mem_nhdsSet.2 hK,?_⟩
    intro z hz
    have hM:(physicalTrimMap A M s U B w₀ L Ar arc Z z:ℂ)∈O₀:=hz.2
    have hT:(physicalTrimMap A M s U B w₀ L Ar arc Z z:ℂ)∈thinTarget B.D w₀ M₀ Z.trim.V:=
      Z.trim.thinTrimEq ▸ (physicalTrimMap A M s U B w₀ L Ar arc Z z).property
    rcases hM with hBad|hOK
    · exact False.elim (hT.2 (mem_iUnion.2 ⟨i,subset_closure hBad⟩))
    · exact hQ _ hOK
  | none=>
    change frontier Z.trim.V⊆Q at hFr
    let C:=closure Z.trim.V\Q
    have hCc:IsCompact C:=Z.trim.jordan.isBounded.isCompact_closure.of_isClosed_subset
      (isClosed_closure.sdiff hQo) diff_subset
    have hCV:C⊆Z.trim.V:=by
      intro z hz
      by_contra hNot
      exact hz.2 (hFr (by rw[frontier,Z.trim.jordan.isOpen.interior_eq];exact ⟨hz.1,hNot⟩))
    let U₀:=region (A.time.A (s*p₀)).D C U.R.G
    have hUc:IsCompact U₀:=actual_region_compact U.R.maps U.R.proper hCc (hCV.trans (subset_closure.trans Z.trim.outerSub))
    have hUS:U₀⊆Vₜ:=inter_subset_inter_right _ (preimage_mono hCV)
    refine ⟨U₀ᶜ,⟨U₀,hUS,hUc,subset_rfl⟩,?_⟩
    intro z hz
    have hT:(physicalTrimMap A M s U B w₀ L Ar arc Z z:ℂ)∈thinTarget B.D w₀ M₀ Z.trim.V:=
      Z.trim.thinTrimEq ▸ (physicalTrimMap A M s U B w₀ L Ar arc Z z).property
    have hy:(physicalTrimMap A M s U B w₀ L Ar arc Z z:ℂ)∈Q:=by
      by_contra hBad
      exact hz ⟨z.property.1.1,subset_closure hT.1,hBad⟩
    exact hQ _ hy

theorem actual_lower_mark_tail(j:Option (Fin U.P.m))(β:J→Xₜ)
    (hβ:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈Z.trim.bundle.P j '' S ε):
    ∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(q₀ (β t):ℂ)∈(M.marked.B.S).P (targetMark A M s U j) '' S ε:=by
  intro ε hε
  obtain ⟨O,hOf,hO⟩:=actual_lower_mark_filter A M s U B w₀ L Ar arc Z j hε
  obtain ⟨δ,hδ,hLow⟩:=(Z.trim.bundle.S.af j).low O hOf
  obtain ⟨r,hr,hR⟩:=hβ (min δ (Z.trim.bundle.h j)) (lt_min hδ (Z.trim.bundle.S.pos j))
  refine ⟨r,hr,fun t ht=>hO _ ?_⟩
  obtain ⟨v,hv,he⟩:=hR t ht
  exact he ▸ hLow v (S_mono (min_le_right _ _) hv) (hv.2.trans_le (min_le_left _ _))
theorem actual_lower_mark_high_tail(j:Option (Fin U.P.m))(β:J→Xₜ)
    (hβ:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈Z.trim.bundle.P j '' S ε):
    ∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(q₀ (β t):ℂ)∈(M.marked.B.S).P (targetMark A M s U j) '' S ε:=by
  intro ε hε
  obtain ⟨r,hr,hR⟩:=actual_lower_mark_tail A M s U B w₀ L Ar arc Z j (β∘rev)
    (fun η hη=>by
      obtain ⟨r,hr,hR⟩:=hβ η hη
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩) ε hε
  exact ⟨r,hr,fun t ht=>by
    have he:=hR (rev t) (by change 1-(t:ℝ)<r;linarith)
    simpa only[comp_apply,rev_rev] using he⟩
variable (Ls:LowSystem Z.trim.bundle.S)
variable (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
variable (hB0:∀α,(arc α).e=some (phase (Ar.asrc α)))
variable (hB1:∀α,(arc α).f=some (phase (Ar.atgt α)))

theorem actual_relative_phase_label(k:Fin U.P.m):
    phase (ov B.D w₀ M₀ (Z.thin.F k))=mark A M s U k:=by
  rw[Z.thin.phaseLabel,phase]
  exact (ZMod.finEquiv p₀).symm_apply_apply _

include hB0 hB1 in
/-- Projection to a selected marked target horizontal determines both
actual finite physical source disk labels. In particular the last
outer escape segment cannot project onto an inner-to-inner class. -/
theorem actual_projected_seg_marks
    (v:Seg Z.trim.bundle.S Ls)(α:Ar.Arc)
    (hv:proj Z.trim.bundle.S Ls H L q₀ (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2
      arc hneq B.targetHoles.openDomain v=some α):
    Ar.asrc α=ov B.D w₀ M₀ (Z.thin.F (src Z.trim.bundle.S Ls v))∧
      ∃k,tgt Z.trim.bundle.S Ls v=some k∧ov B.D w₀ M₀ (Z.thin.F k)=Ar.atgt α:=by
  let β:GenuineSegment Z.trim.bundle.S Ls:=Quotient.out v
  have he:mk Z.trim.bundle.S Ls β=v:=Quotient.out_eq _
  have hS:=actual_lower_mark_tail A M s U B w₀ L Ar arc Z (some β.src) β.path β.start
    (L.k (targetMark A M s U (some β.src))) (L.pos _)
  have hF:=actual_lower_mark_high_tail A M s U B w₀ L Ar arc Z β.tgt β.path β.finish
    (L.k (targetMark A M s U β.tgt)) (L.pos _)
  have hSel:=actual_segment_projection_marks Z.trim.bundle.S Ls H L q₀
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 arc hneq B.targetHoles.openDomain β α
    (he.symm ▸ hv) _ _ hS hF
  rw[←he,mk_src,mk_tgt]
  have hL:phase (Ar.asrc α)=mark A M s U β.src:=by
    exact Option.some.inj ((hB0 α).symm.trans hSel.1)
  refine ⟨(ZMod.finEquiv p₀).symm.injective (hL.trans
    (actual_relative_phase_label A M s U B w₀ L Ar arc Z β.src).symm),?_⟩
  cases hβ:β.tgt with
  | none=>
    rw[hβ] at hSel
    have hn:some (phase (Ar.atgt α))=none:=(hB1 α).symm.trans hSel.2
    cases hn
  | some k=>
    have hL:phase (Ar.atgt α)=mark A M s U k:=by
      rw[hβ] at hSel
      exact Option.some.inj ((hB1 α).symm.trans hSel.2)
    exact ⟨k,rfl,(ZMod.finEquiv p₀).symm.injective
      ((actual_relative_phase_label A M s U B w₀ L Ar arc Z k).trans hL.symm)⟩

end GeneralMultibrot.ActualALRelativeLowerMarks
