/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoBorelRetainedAlignment
public import GeneralMultibrot.ActualPrimitiveWalkBaseData
public import GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
public import GeneralMultibrot.ActualPrimitivePHomJoinRecovery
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
open GeneralMultibrot.ActualPrimitivePseudoRetainedRawAlignment GeneralMultibrot.ActualPrimitivePseudoEarlyRawExhaustion
open GeneralMultibrot.PrimitiveBorelRetainedOrdinals GeneralMultibrot.ActualPrimitivePseudoBorelRetainedAlignment
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoBorelWalkFields
set_option maxHeartbeats 3300000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "Leaf"=>Q.W.data.Leaf
local notation "W"=>Q.W.data.W
local notation "Yₙ"=>sourceExterior Q
local notation "FNT"=>freeNT Q
local notation "RT"=>rawTerminal Q
local notation "idx₀"=>pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start

theorem actual_ordinal_iff_exists (ℓ:Leaf)(j k:ℕ):
    ordinal FNT RT ℓ j k↔∃v:Fin ((W ℓ).n),v.val=j∧retainedRank Q ℓ v=k:=by
  constructor
  · intro hO
    obtain ⟨v,hv⟩:=(actual_retained_raw_set Q ℓ k).1 hO.1
    have he:ordinal FNT RT ℓ v.val k:=hv ▸ actual_retained_ordinal Q ℓ v
    exact ⟨v,he.2.symm.trans hO.2,hv⟩
  · rintro ⟨v,rfl,rfl⟩
    exact actual_retained_ordinal Q ℓ v

theorem actual_valid_meas (j:ℕ):MeasurableSet {ℓ:Leaf|j<(W ℓ).n}:=by
  have he:{ℓ:Leaf|j<(W ℓ).n}=⋃k:ℕ,{ℓ:Leaf|ordinal FNT RT ℓ j k}:=by
    ext ℓ
    constructor
    · intro h
      have hj:j<(W ℓ).n:=h
      exact mem_iUnion.2 ⟨retainedRank Q ℓ ⟨j,hj⟩,actual_retained_ordinal Q ℓ ⟨j,hj⟩⟩
    · intro h
      obtain ⟨k,hk⟩:=mem_iUnion.1 h
      obtain ⟨v,hv,_⟩:=(actual_ordinal_iff_exists Q ℓ j k).1 hk
      exact hv ▸ v.isLt
  rw [he]
  exact MeasurableSet.iUnion fun k=>ordinal_meas FNT RT (free_nt_meas Q) (raw_terminal_meas Q) j k

section Read
variable {V:Type}[MeasurableSpace V]
def readAt (f:ℕ→Leaf→V) (fallback:V) (j:ℕ):Leaf→V:=ordinalValue FNT RT f j fallback
variable (f:ℕ→Q.W.data.Leaf→V)(hf:∀k,Measurable (f k))(fallback:V)
include hf fallback in
theorem read_at_meas (j:ℕ):Measurable (readAt Q f fallback j):=
  ordinal_value_meas FNT RT (free_nt_meas Q) (raw_terminal_meas Q) f hf j fallback

theorem read_at_eq (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    readAt Q f fallback j.val ℓ=f (retainedRank Q ℓ j) ℓ:=by
  let k:=retainedRank Q ℓ j
  have h:∃k',ordinal FNT RT ℓ j.val k':=⟨k,actual_retained_ordinal Q ℓ j⟩
  unfold readAt ordinalValue
  rw [dif_pos h,ordinal_unique FNT RT ℓ j.val h.choose_spec (actual_retained_ordinal Q ℓ j)]
end Read

def leftRead (j:ℕ):Leaf→ℝ:=readAt Q (sortedTime Q) 0 j
def rightRead (j:ℕ):Leaf→ℝ:=readAt Q (fun k=>sortedTime Q (k+1)) 0 j
def startRead (j:ℕ):Leaf→Option (Fin Q.q₀):=readAt Q (endAt Q) none j
def finishRead (j:ℕ):Leaf→Option (Fin Q.q₀):=readAt Q (fun k=>endAt Q (k+1)) none j

theorem left_read_meas (j:ℕ):Measurable (leftRead Q j):=read_at_meas Q _ (sorted_time_meas Q) _ j
theorem right_read_meas (j:ℕ):Measurable (rightRead Q j):=read_at_meas Q _ (fun k=>sorted_time_meas Q (k+1)) _ j
theorem start_read_meas (j:ℕ):Measurable (startRead Q j):=read_at_meas Q _ (actual_end_at_meas Q) _ j
theorem finish_read_meas (j:ℕ):Measurable (finishRead Q j):=read_at_meas Q _ (fun k=>actual_end_at_meas Q (k+1)) _ j

theorem actual_field_eq (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    leftRead Q j.val ℓ=(W ℓ).left j∧rightRead Q j.val ℓ=(W ℓ).right j∧
    startRead Q j.val ℓ=some ((W ℓ).src j)∧finishRead Q j.val ℓ=(W ℓ).tgt j:=by
  obtain ⟨_,hL,hR,hS,hF,_,_⟩:=retained_rank_spec Q ℓ j
  exact ⟨(read_at_eq Q _ _ ℓ j).trans hL,(read_at_eq Q _ _ ℓ j).trans hR,
    (read_at_eq Q _ _ ℓ j).trans hS,(read_at_eq Q _ _ ℓ j).trans hF⟩

def selectedRead (j:ℕ)(ℓ:Leaf)(α:A.Arc):Prop:=
  ∃k,ordinal FNT RT ℓ j k∧rawSelected Q k ℓ α

theorem selected_read_meas (j:ℕ)(α:A.Arc):MeasurableSet {ℓ|selectedRead Q j ℓ α}:=by
  have he:{ℓ|selectedRead Q j ℓ α}=⋃k:ℕ,({ℓ|ordinal FNT RT ℓ j k}∩{ℓ|rawSelected Q k ℓ α}):=by ext ℓ;simp [selectedRead]
  rw [he]
  exact MeasurableSet.iUnion fun k=>(ordinal_meas FNT RT (free_nt_meas Q) (raw_terminal_meas Q) j k).inter (raw_selected_meas Q k α)

theorem actual_selected_read_iff (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (ℓ:Leaf)(j:Fin ((W ℓ).n))(α:A.Arc):
    selectedRead Q j.val ℓ α↔
      PseudoPrepared.projection hd C H D A b hneq Q (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ j.val)=some α:=by
  let k:=retainedRank Q ℓ j
  obtain ⟨hk,_,_,_,_,hγ,_⟩:=retained_rank_spec Q ℓ j
  have hR:selectedRead Q j.val ℓ α↔rawSelected Q k ℓ α:=by
    constructor
    · rintro ⟨k',hO,hSel⟩
      have he:=ordinal_unique FNT RT ℓ j.val hO (actual_retained_ordinal Q ℓ j)
      change k'=k at he; simpa only [he] using hSel
    · intro h
      exact ⟨k,actual_retained_ordinal Q ℓ j,h⟩
  rw [hR,actual_raw_selected_iff Q Ex k ℓ hk α]
  let S₀:=walkSegment Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ j
  have hPath:properGap Q k ℓ hk=S₀.path:=by
    funext t
    apply Subtype.ext
    change rawPath Q k ℓ hk (toClosed t)=((W ℓ).seg j).γ (toClosed t)
    rw [hγ]
  rw [hPath]
  have hSeg:actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ j.val=mk Q.Hs Q.Ls S₀:=by
    simp only [actualSeg,GeneralMultibrot.ActualPrimitiveWalkBaseData.index,dif_pos j.isLt]
    rfl
  rw [hSeg]
  change (∃B:MarkedPath (Y:=physicalDomain U K) (b α),B.path=qMap Q∘S₀.path)↔
    rawProj Q.Hs Q.Ls (qMap Q) b S₀=some α
  rw [rawProj_some_iff Q.Hs Q.Ls H Q.L (qMap Q) b hneq C.openDomain]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,hB.symm ▸ phom_refl ((qmap_proper Q).comp S₀.proper)⟩
  · rintro ⟨B,hB⟩
    exact actual_marked_path_in_class H Q.L C Ex C.openDomain (b α) B _
      (phom_symm hB)
end GeneralMultibrot.ActualPrimitivePseudoBorelWalkFields
