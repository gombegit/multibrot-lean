/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRawClassBorel
public import GeneralMultibrot.ActualPrimitiveRawBridgeChain
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
open GeneralMultibrot.ActualPrimitivePseudoFullContactStrata GeneralMultibrot.PrimitiveBorelOpenContactTimes
open GeneralMultibrot.ActualPrimitivePseudoGoodLeaves GeneralMultibrot.ActualPrimitivePseudoContactExterior
open GeneralMultibrot.ActualPrimitivePseudoRawClassBorel GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoRetainedRawAlignment
set_option maxHeartbeats 3000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "Leaf"=>Q.W.data.Leaf
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "Yₙ"=>sourceExterior Q
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Kₙ" => (fun j : Fin Q.q₀ => closure (Subtype.val (Q.e j)))
local notation "W"=>Q.W.data.W

/-- Both endpoints of genuine completed free gaps are actual
frontier points of the true exterior, independently of any Arch. -/
theorem actual_complete_gap_endpoint_frontier (γ:C(unitInterval,ℂ))
    (hg:∀t:unitInterval,t≠0→t≠1→γ t∈Yₙ)(h0:γ 0∉Yₙ)(h1:γ 1∉Yₙ):
    γ 0∈frontier Yₙ∧γ 1∈frontier Yₙ:=by
  have hm:MapsTo γ (Ioo (0:unitInterval) 1) Yₙ:=by
    intro t ht
    exact hg t ht.1.ne' ht.2.ne
  have hCl:=hm.closure γ.continuous
  rw [closure_Ioo zero_ne_one] at hCl
  have hOpen:IsOpen Yₙ:=Q.Cs.openDomain
  rw [frontier,hOpen.interior_eq]
  exact ⟨⟨hCl ⟨le_rfl,zero_le_one⟩,h0⟩,⟨hCl ⟨zero_le_one,le_rfl⟩,h1⟩⟩

theorem actual_retained_contact (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ ((W ℓ).left j))∧
    pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ ((W ℓ).right j)):=by
  let R:=(W ℓ).seg j
  have h0:=endBoundary_outside (U:=Uₙ) (K:=Kₙ) (some ((W ℓ).src j)) R.start
  have h1:=endBoundary_outside (U:=Uₙ) (K:=Kₙ) ((W ℓ).tgt j) R.finish
  obtain ⟨hL,hR⟩:=actual_complete_gap_endpoint_frontier Q R.γ R.inner h0 h1
  have he0:R.γ 0=Q.W.data.g ℓ ((W ℓ).left j):=by simpa using R.eq 0
  have he1:R.γ 1=Q.W.data.g ℓ ((W ℓ).right j):=by
    rw [R.eq];simp
  rw [←he0,←he1]
  exact ⟨true_exterior_frontier_contact Q _ hL,true_exterior_frontier_contact Q _ hR⟩

theorem actual_retained_free_physical (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    ∀v∈Ioo ((W ℓ).left j) ((W ℓ).right j),Q.W.data.g ℓ v∈Yₙ:=by
  intro v hv
  let L:=(W ℓ).left j
  let R:=(W ℓ).right j
  let t:unitInterval:=⟨(v-L)/(R-L), (div_pos (sub_pos.2 hv.1) (sub_pos.2 ((W ℓ).bounds j).2.1)).le,
    (div_le_one (sub_pos.2 ((W ℓ).bounds j).2.1)).2 (by change v-L≤R-L;linarith [hv.2])⟩
  have ht0:t≠0:=by
    intro he
    have h:=congrArg Subtype.val he
    change (v-L)/(R-L)=0 at h
    exact (div_pos (sub_pos.2 hv.1) (sub_pos.2 ((W ℓ).bounds j).2.1)).ne' h
  have ht1:t≠1:=by
    intro he
    have h:=congrArg Subtype.val he
    change (v-L)/(R-L)=1 at h
    have hv':(v-L)/(R-L)<1:=(div_lt_one (sub_pos.2 ((W ℓ).bounds j).2.1)).2 (by change v-L<R-L;linarith [hv.2])
    exact hv'.ne h
  have h:=((W ℓ).seg j).inner t ht0 ht1
  rw [((W ℓ).seg j).eq] at h
  have he:L+(t:ℝ)*(R-L)=v:=by
    change L+(v-L)/(R-L)*(R-L)=v
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 ((W ℓ).bounds j).2.1.ne')];ring
  exact he ▸ h

theorem actual_contact_rank_exists (ℓ:Leaf)(t:ℝ)(ht:t∈Ioo (0:ℝ) 1)
    (hC:pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ t)):
    ∃k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card,sortedTime Q k ℓ=t:=by
  let R:=fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)
  have hMem:t∈R:=by
    change t∈(R:Set ℝ)
    unfold R
    rw [actual_contact_heights_eq Q ℓ]
    exact ⟨ht,hC⟩
  have hR:range (R.orderEmbOfFin rfl)=(R:Set ℝ):=R.range_orderEmbOfFin rfl
  obtain ⟨i,hi⟩:=hR.symm ▸ (show t∈(R:Set ℝ) from hMem)
  exact ⟨i.val,i.isLt,(actual_raw_contact_rank Q i.val ℓ i.isLt).trans hi⟩

/-- Every retained segment has its exact consecutive full rank.
The raw normalized proper path equals the original chosen segment,
including its actual source/target physical labels. -/
theorem actual_retained_raw_rank (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    ∃k:ℕ,∃hk:rawFree Q k ℓ,
      sortedTime Q k ℓ=(W ℓ).left j∧sortedTime Q (k+1) ℓ=(W ℓ).right j∧
      endAt Q k ℓ=some ((W ℓ).src j)∧endAt Q (k+1) ℓ=(W ℓ).tgt j∧
      rawPath Q k ℓ hk=((W ℓ).seg j).γ∧¬rawTriv Q k ℓ:=by
  obtain ⟨hCL,hCR⟩:=actual_retained_contact Q ℓ j
  obtain ⟨k,hk,heL⟩:=actual_contact_rank_exists Q ℓ _ ⟨((W ℓ).bounds j).1,((W ℓ).bounds j).2.1.trans ((W ℓ).bounds j).2.2⟩ hCL
  obtain ⟨l,hl,heR⟩:=actual_contact_rank_exists Q ℓ _ ⟨((W ℓ).bounds j).1.trans ((W ℓ).bounds j).2.1,((W ℓ).bounds j).2.2⟩ hCR
  let R:=fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)
  let E:=R.orderEmbOfFin rfl
  have hm:StrictMono E:=E.strictMono
  have hKL:k<l:=by
    change (⟨k,hk⟩:Fin R.card) < ⟨l,hl⟩
    apply (E.lt_iff_lt).1
    change E ⟨k,hk⟩<E ⟨l,hl⟩
    rw [←actual_raw_contact_rank Q k ℓ hk,←actual_raw_contact_rank Q l ℓ hl,heL,heR]
    exact ((W ℓ).bounds j).2.1
  have he:l=k+1:=by
    by_contra hn
    have hmid:k+1<l:=by omega
    have hM:k+1<R.card:=hmid.trans hl
    have hLt:sortedTime Q k ℓ<sortedTime Q (k+1) ℓ:=by
      rw [actual_raw_contact_rank Q k ℓ hk,actual_raw_contact_rank Q (k+1) ℓ hM]
      exact hm (by change k<k+1;omega)
    have hGt:sortedTime Q (k+1) ℓ<sortedTime Q l ℓ:=by
      rw [actual_raw_contact_rank Q (k+1) ℓ hM,actual_raw_contact_rank Q l ℓ hl]
      exact hm hmid
    have hv:Q.W.data.g ℓ (sortedTime Q (k+1) ℓ)∈Yₙ:=
      actual_retained_free_physical Q ℓ j _ ⟨heL ▸ hLt,heR ▸ hGt⟩
    exact actual_contact_outside Q _ (actual_raw_contact Q (k+1) ℓ hM).2 hv
  subst l
  have hmid:(sortedTime Q k ℓ+sortedTime Q (k+1) ℓ)/2∈Ioo (0:ℝ) 1:=by
    rw [heL,heR]
    have hB:=(W ℓ).bounds j
    constructor <;> linarith [hB.1,hB.2.1,hB.2.2]
  have hFree:rawFree Q k ℓ:=by
    unfold rawFree
    rw [safe_eval_eq Q _ ℓ hmid,heL,heR]
    refine ⟨((W ℓ).bounds j).1,((W ℓ).bounds j).2.1,((W ℓ).bounds j).2.2,?_⟩
    exact actual_retained_free_physical Q ℓ j _ ⟨by linarith [((W ℓ).bounds j).2.1],by linarith [((W ℓ).bounds j).2.1]⟩
  have hγ:rawPath Q k ℓ hFree=((W ℓ).seg j).γ:=by
    apply ContinuousMap.ext
    intro u
    rw [((W ℓ).seg j).eq]
    change Q.W.data.g ℓ (sortedTime Q k ℓ+(u:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ))=_
    rw [heL,heR]
  have hEnd0:endAt Q k ℓ=some ((W ℓ).src j):=by
    have hE:=actual_end_at Q k ℓ hk
    rw [heL,←show ((W ℓ).seg j).γ 0=Q.W.data.g ℓ ((W ℓ).left j) from by simpa using ((W ℓ).seg j).eq 0] at hE
    by_contra hne;exact disjoint_left.1 (actual_source_end_disjoint Q hne) hE ((W ℓ).seg j).start
  have hEnd1:endAt Q (k+1) ℓ=(W ℓ).tgt j:=by
    have hE:=actual_end_at Q (k+1) ℓ hl
    have hEq:((W ℓ).seg j).γ 1=Q.W.data.g ℓ ((W ℓ).right j):=by rw [((W ℓ).seg j).eq];simp
    rw [heR,←hEq] at hE
    by_contra hne;exact disjoint_left.1 (actual_source_end_disjoint Q hne) hE ((W ℓ).seg j).finish
  refine ⟨k,hFree,heL,heR,hEnd0,hEnd1,hγ,?_⟩
  intro hTriv
  have hT:=(actual_raw_triv_iff Q k ℓ hFree).1 hTriv
  have hEq:properGap Q k ℓ hFree=gapPath ((W ℓ).seg j).γ ((W ℓ).seg j).inner:=by
    funext t;apply Subtype.ext
    change rawPath Q k ℓ hFree (toClosed t)=((W ℓ).seg j).γ (toClosed t)
    rw [hγ]
  rw [hEq] at hT
  exact ((W ℓ).seg j).nontriv hT

end GeneralMultibrot.ActualPrimitivePseudoRetainedRawAlignment
