/- Recovery reconstruction: Borel readouts of the same actual
retained physical proper segments, including the selected canonical
target support classes. No measurability of arbitrary proper
homotopies or arbitrary class selection is assumed. -/
module
public import GeneralMultibrot.PrimitiveActualLiftBorelChain
public import GeneralMultibrot.ActualALRetainedBorelRegistry
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALSewnLiteralBorel
open GeneralMultibrot.ActualALRetainedBorelRegistry GeneralMultibrot.PrimitiveBorelRetainedOrdinals
namespace GeneralMultibrot.ActualALRetainedReadouts
attribute [local instance] literalOptionFinMeasurableSpace literalOptionFinMeasurableSingleton
set_option maxHeartbeats 3800000
variable {Λ:Type}[MeasurableSpace Λ]{m n:ℕ}{U:Set ℂ}{K:Fin n→Set ℂ}
variable (A:Arch ℂ (Option (Fin n)))
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (D:ContactData A (Λ:=Λ))
variable (Ω:Fin m→Set (ℝ×ℝ))(φ:∀i,C(Ω i,physicalDomain U K))
variable (R:RawRegistry H L Ω φ (Λ:=Λ))
variable (hX:IsOpen (physicalDomain U K))(hΩ:∀j,IsOpen (Ω j))
variable (Prim:Set (Fin n))(start:Λ→Fin n)
variable (V:RetainedRegistry A H L D Ω φ R Prim start)

section Read
variable {T:Type}[MeasurableSpace T](f:ℕ→Λ→T)(hf:∀k,Measurable (f k))(fallback:T)
def readAt(j:ℕ):Λ→T:=ordinalValue (freeNT H L Ω φ R) terminal f j fallback
include hX hΩ hf in
theorem actual_read_at_meas(j:ℕ):Measurable (readAt H L Ω φ R f fallback j):=
  GeneralMultibrot.PrimitiveBorelRetainedOrdinals.ordinal_value_meas (freeNT H L Ω φ R) terminal (actual_free_nt_meas H L Ω φ R hX hΩ) actual_terminal_meas f hf j fallback
theorem actual_read_at_eq(ℓ:Λ)(j:Fin (V.W ℓ).n):
    readAt H L Ω φ R f fallback j.val ℓ=f (V.ix ℓ j) ℓ:=by
  let k:ℕ:=V.ix ℓ j
  have he:ordinal (freeNT H L Ω φ R) terminal ℓ j.val k:=actual_retained_ordinal A H L D Ω φ R Prim start V ℓ j
  have h:∃i,ordinal (freeNT H L Ω φ R) terminal ℓ j.val i:=⟨k,he⟩
  unfold readAt ordinalValue
  rw[dif_pos h,ordinal_unique (freeNT H L Ω φ R) terminal ℓ j.val h.choose_spec he]
end Read

section ReadMarks
variable {A}
def leftRead(j:ℕ):Λ→ℝ:=readAt H L Ω φ R D.t 0 j
def rightRead(j:ℕ):Λ→ℝ:=readAt H L Ω φ R (fun k=>D.t (k+1)) 0 j
def startRead(j:ℕ):Λ→Option (Fin n):=readAt H L Ω φ R R.e none j
def finishRead(j:ℕ):Λ→Option (Fin n):=readAt H L Ω φ R (fun k=>R.e (k+1)) none j
include hX hΩ in
theorem actual_height_marks_meas(j:ℕ):
    Measurable (leftRead H L D Ω φ R j)∧Measurable (rightRead H L D Ω φ R j)∧
      Measurable (startRead H L Ω φ R j)∧Measurable (finishRead H L Ω φ R j):=
  ⟨actual_read_at_meas H L Ω φ R hX hΩ D.t D.timeMeas 0 j,
   actual_read_at_meas H L Ω φ R hX hΩ _ (fun k=>D.timeMeas (k+1)) 0 j,
   actual_read_at_meas H L Ω φ R hX hΩ R.e R.eMeas none j,
   actual_read_at_meas H L Ω φ R hX hΩ _ (fun k=>R.eMeas (k+1)) none j⟩
end ReadMarks
theorem actual_height_marks_eq(ℓ:Λ)(j:Fin (V.W ℓ).n):
    leftRead H L D Ω φ R j.val ℓ=(V.W ℓ).left j∧
      rightRead H L D Ω φ R j.val ℓ=(V.W ℓ).right j∧
      startRead H L Ω φ R j.val ℓ=some ((V.W ℓ).src j)∧
      finishRead H L Ω φ R j.val ℓ=(V.W ℓ).tgt j:=
  ⟨(actual_read_at_eq A H L D Ω φ R Prim start V D.t 0 ℓ j).trans (V.left ℓ j).symm,
   (actual_read_at_eq A H L D Ω φ R Prim start V (fun k=>D.t (k+1)) 0 ℓ j).trans (V.right ℓ j).symm,
   (actual_read_at_eq A H L D Ω φ R Prim start V R.e none ℓ j).trans (V.src ℓ j),
   (actual_read_at_eq A H L D Ω φ R Prim start V (fun k=>R.e (k+1)) none ℓ j).trans (V.tgt ℓ j)⟩

/-- The literal genuine proper quotient representative of this
exact physical retained segment. -/
def segment(ℓ:Λ)(j:Fin (V.W ℓ).n):GenuineSegment H L:=by
  let S:RawGap (U:=U) (K:=K) (D.g ℓ) ((V.W ℓ).left j) ((V.W ℓ).right j)
    (some ((V.W ℓ).src j)) ((V.W ℓ).tgt j):=(V.W ℓ).seg j
  obtain ⟨hS,hT⟩:=actual_gap_low_tails Ex S.γ S.inner _ _ S.start S.finish
  exact ⟨gapPath S.γ S.inner,S.proper,S.nontriv,_,_,hS,hT⟩

variable {p:ℕ}{U₀:Set ℂ}{K₀:Fin p→Set ℂ}{P₀:Option (Fin p)→ℂ→ℂ}{h₀:Option (Fin p)→ℝ}
variable (C₀:PhysicalHoles U₀ K₀)
variable (H₀:Sys (physicalDomain U₀ K₀) (physicalF U₀ K₀) P₀ h₀)(L₀:LowSystem H₀)
variable (Ex₀:EndExhaustion (U:=U₀) (K:=K₀) P₀ h₀)
variable {Ar:Type}(b:Ar→Arc P₀ h₀)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
variable (q:physicalDomain U K→physicalDomain U₀ K₀)(hq:IsProperMap q)
def selectedRead(j:ℕ)(ℓ:Λ)(α:Ar):Prop:=
  ∃k,ordinal (freeNT H L Ω φ R) terminal ℓ j k∧rawSelected H L Ω φ R H₀ L₀ b q hq k ℓ α
include hX hΩ C₀ Ex₀ in
theorem actual_selected_read_meas(j:ℕ)(α:Ar):MeasurableSet {ℓ|selectedRead H L Ω φ R H₀ L₀ b q hq j ℓ α}:=by
  have he:{ℓ|selectedRead H L Ω φ R H₀ L₀ b q hq j ℓ α}=
      ⋃k:ℕ,({ℓ|ordinal (freeNT H L Ω φ R) terminal ℓ j k}∩{ℓ|rawSelected H L Ω φ R H₀ L₀ b q hq k ℓ α}):=by ext ℓ;simp[selectedRead]
  rw[he]
  exact MeasurableSet.iUnion fun k=>(ordinal_meas (freeNT H L Ω φ R) terminal
    (actual_free_nt_meas H L Ω φ R hX hΩ) actual_terminal_meas j k).inter
      (raw_selected_meas H L Ω φ R hΩ C₀ H₀ L₀ Ex₀ b q hq k α)

include Ex₀ hneq in
theorem actual_selected_read_iff(ℓ:Λ)(j:Fin (V.W ℓ).n)(α:Ar):
    selectedRead H L Ω φ R H₀ L₀ b q hq j.val ℓ α↔
      proj H L H₀ L₀ q hq b hneq C₀.openDomain
        (mk H L (segment A H L Ex D Ω φ R Prim start V ℓ j))=some α:=by
  let k:ℕ:=V.ix ℓ j
  have ho:ordinal (freeNT H L Ω φ R) terminal ℓ j.val k:=actual_retained_ordinal A H L D Ω φ R Prim start V ℓ j
  have hk:ℓ∈R.free k:=ho.1.1.1
  have he:selectedRead H L Ω φ R H₀ L₀ b q hq j.val ℓ α↔rawSelected H L Ω φ R H₀ L₀ b q hq k ℓ α:=by
    constructor
    · rintro ⟨k',ho',hR⟩
      exact ordinal_unique (freeNT H L Ω φ R) terminal ℓ j.val ho' ho ▸ hR
    · intro hR
      exact ⟨k,ho,hR⟩
  rw[he,actual_raw_selected_iff H L Ω φ R C₀ H₀ L₀ Ex₀ b q hq k ℓ hk α]
  let S:=segment A H L Ex D Ω φ R Prim start V ℓ j
  have hEq:R.gap k ℓ hk=S.path:=V.gapEq ℓ j hk
  rw[hEq]
  change (∃M:MarkedPath (Y:=physicalDomain U₀ K₀) (b α),M.path=q∘S.path)↔
    rawProj H L q b S=some α
  rw[rawProj_some_iff H L H₀ L₀ q b hneq C₀.openDomain]
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,hM.symm ▸ phom_refl (hq.comp S.proper)⟩
  · rintro ⟨M,hM⟩
    exact GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift.actual_marked_path_in_class H₀ L₀ C₀ Ex₀ C₀.openDomain (b α) M _ (phom_symm hM)
end GeneralMultibrot.ActualALRetainedReadouts
