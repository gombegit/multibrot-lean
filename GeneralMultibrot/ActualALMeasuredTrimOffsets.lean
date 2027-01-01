/- Existing exact physical trim producer retaining the first/last
ordinal offsets it already constructs. No new selection or proof
hypothesis; raw t remains the very same original sorted times. -/
module
public import GeneralMultibrot.ActualALWindowCutChoice
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALCompactContactRegistry GeneralMultibrot.ActualALEscapeTrimBounds
open GeneralMultibrot.ActualALContactStrata (actual_measurable_from_strata)
open GeneralMultibrot.ActualALWindowCutChoice
namespace GeneralMultibrot.ActualALMeasuredTrimOffsets
set_option maxHeartbeats 4000000
variable {Λ:Type}[MeasurableSpace Λ]{n:ℕ}
variable (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
variable (D:FullContacts A Prim (Λ:=Λ))
theorem actual_measured_trim_offsets:
    ∃C:ContactData A (Λ:=Λ),∃a b:Λ→ℕ,Measurable a∧Measurable b∧
      (∀ℓ,firstPred A Prim D (b ℓ) ℓ)∧(∀ℓ,lastPred A Prim D b (a ℓ) ℓ)∧
      C.N=(fun ℓ=>b ℓ-a ℓ)∧C.t=(fun i ℓ=>D.t (a ℓ+i) ℓ)∧C.g=D.g∧
      (∀ℓ,Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)⊆Icc (D.l ℓ) (D.r ℓ))∧
      (∀ℓ,∃i∈Prim,C.g ℓ (C.t 0 ℓ)∈A.isle (some i))∧
      (∀ℓ,C.g ℓ (C.t (C.N ℓ) ℓ)∈A.isle none)∧
      (∀ℓ y,y∈Ioo (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→∀i∈Prim,C.g ℓ y∉A.isle (some i))∧
      (∀ℓ y,y∈Icc (C.t 0 ℓ) (C.t (C.N ℓ) ℓ)→C.g ℓ y∈A.isle none→y=C.t (C.N ℓ) ℓ):=by
  choose a b hab hb hFirst hPr hLast hNo hOut using actual_cut_indices A Prim D
  have hbMeas:Measurable b:=actual_unique_nat_read (fun ℓ k=>firstPred A Prim D k ℓ)
    (actual_first_pred_meas A Prim D) b hFirst (fun ℓ i j=>actual_first_unique A Prim D ℓ)
  have hLastP(ℓ:Λ):lastPred A Prim D b (a ℓ) ℓ:=⟨hab ℓ,hPr ℓ,hLast ℓ⟩
  have haMeas:Measurable a:=actual_unique_nat_read (fun ℓ k=>lastPred A Prim D b k ℓ)
    (actual_last_pred_meas A Prim D b hbMeas) a hLastP (fun ℓ i j=>actual_last_unique A Prim D b ℓ)
  let N:Λ→ℕ:=fun ℓ=>b ℓ-a ℓ
  let t:ℕ→Λ→ℝ:=fun i ℓ=>D.t (a ℓ+i) ℓ
  have htEnd(ℓ:Λ):a ℓ+N ℓ=b ℓ:=Nat.add_sub_of_le (hab ℓ).le
  have hBound(ℓ:Λ)(i:ℕ)(hi:i≤N ℓ):a ℓ+i<D.N ℓ:=by
    exact (show a ℓ+i≤b ℓ from by rw[←htEnd];omega).trans_lt (hb ℓ)
  have hTime(i:ℕ):Measurable (t i):=by
    apply actual_measurable_from_strata a haMeas
    intro k
    have hM:Measurable (fun z:↥(a⁻¹'{k})=>D.t (k+i) z.val):=(D.time (k+i)).comp measurable_subtypeVal
    have he : (fun z:↥(a⁻¹'{k})=>t i z.val) = (fun z:↥(a⁻¹'{k})=>D.t (k+i) z.val) := by
      funext z
      have hz:a z.val=k:=z.property
      simp [t,hz]
    rw [he]
    exact hM
  have hT(ℓ:Λ)(i:ℕ)(hi:i≤N ℓ):t i ℓ∈Icc (D.l ℓ) (D.r ℓ)∧D.g ℓ (t i ℓ)∈boundarySet A:=D.exact ℓ _ (hBound ℓ i hi)
  have hSub(ℓ:Λ):Icc (t 0 ℓ) (t (N ℓ) ℓ)⊆Icc (D.l ℓ) (D.r ℓ):=
    Icc_subset_Icc (hT ℓ 0 (Nat.zero_le _)).1.1 (hT ℓ (N ℓ) le_rfl).1.2
  let C:ContactData A (Λ:=Λ):={
    g:=D.g
    evalMeas:=D.eval
    N:=N
    countMeas:=hbMeas.sub haMeas
    t:=t
    timeMeas:=hTime
    positive:=fun ℓ=>Nat.sub_pos_of_lt (hab ℓ)
    cont:=fun ℓ=>(D.cont ℓ).mono (hSub ℓ)
    order:=fun ℓ i hi j hj hij=>D.sorted ℓ _ _ (Nat.add_lt_add_left hij _) (hBound ℓ j hj)
    timeWin:=fun ℓ i hi=>⟨(D.low ℓ).1.trans_le (hT ℓ i hi).1.1,(hT ℓ i hi).1.2.trans_lt (D.high ℓ).2⟩
    contact:=fun ℓ i hi=>by obtain ⟨k,hk⟩:=mem_iUnion.1 (hT ℓ i hi).2;exact ⟨k,hk.1⟩
    boundary:=fun ℓ i hi=>(hT ℓ i hi).2
    clear:=by
      intro ℓ i hi y hy j hJ
      by_contra hBad
      have hyAll:y∈Icc (D.l ℓ) (D.r ℓ):=⟨(hT ℓ i hi.le).1.1.trans hy.1.le,hy.2.le.trans (hT ℓ (i+1) hi).1.2⟩
      obtain ⟨k,hk,hK⟩:=D.all ℓ y hyAll (mem_iUnion.2 ⟨j,hJ,hBad⟩)
      have h1:a ℓ+i<k:=by
        by_contra! hle
        exact hy.1.not_ge (hK ▸ actual_sorted_le A Prim D ℓ hle (hBound ℓ i hi.le))
      have h2:k<a ℓ+(i+1):=by
        by_contra! hle
        exact hy.2.not_ge (hK ▸ actual_sorted_le A Prim D ℓ hle hk)
      omega }
  refine ⟨C,a,b,haMeas,hbMeas,hFirst,hLastP,rfl,rfl,rfl,hSub,?_,?_,?_,?_⟩
  · intro ℓ
    simpa[C,t,primTest] using hPr ℓ
  · intro ℓ
    simpa[C,t,htEnd,outTest] using (hFirst ℓ).2.1
  · intro ℓ y hy
    exact hNo ℓ y (by simpa[C,t,htEnd] using hy)
  · intro ℓ y hy hY
    simpa[C,t,htEnd] using hOut ℓ y (by simpa[C,t,htEnd] using hy) hY
end GeneralMultibrot.ActualALMeasuredTrimOffsets
