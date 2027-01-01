/- Recovery reconstruction: true sorted physical contact readouts
choose the first outer and last primary boundary, measurably.
All intervening raw contacts and literal heights are retained. -/
module
public import GeneralMultibrot.ActualALContactStrata
public import GeneralMultibrot.ActualALEscapeTrimBounds
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALCompactContactRegistry GeneralMultibrot.ActualALEscapeTrimBounds
open GeneralMultibrot.ActualALContactStrata (actual_measurable_from_strata)
namespace GeneralMultibrot.ActualALWindowCutChoice
set_option maxHeartbeats 4000000
variable {Λ:Type}[MeasurableSpace Λ]{n:ℕ}
variable (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))

structure FullContacts where
  g:Λ→ℝ→ℂ
  eval:Measurable (fun z:Λ×ℝ=>g z.1 z.2)
  l:Λ→ℝ
  r:Λ→ℝ
  low:∀ℓ,l ℓ∈Ioo (0:ℝ) 1
  high:∀ℓ,r ℓ∈Ioo (0:ℝ) 1
  lt:∀ℓ,l ℓ<r ℓ
  cont:∀ℓ,ContinuousOn (g ℓ) (Icc (l ℓ) (r ℓ))
  N:Λ→ℕ
  count:Measurable N
  t:ℕ→Λ→ℝ
  time:∀j,Measurable (t j)
  sorted:∀ℓ i j,i<j→j<N ℓ→t i ℓ<t j ℓ
  exact:∀ℓ j,j<N ℓ→t j ℓ∈Icc (l ℓ) (r ℓ)∧g ℓ (t j ℓ)∈boundarySet A
  all:∀ℓ y,y∈Icc (l ℓ) (r ℓ) → g ℓ y∈boundarySet A→∃j<N ℓ,t j ℓ=y
  start:∀ℓ,∃i∈Prim,g ℓ (l ℓ)∈A.isle (some i)
  finish:∀ℓ,g ℓ (r ℓ)∈A.isle none

variable (D:FullContacts A Prim (Λ:=Λ))
def primTest(k:ℕ)(ℓ:Λ):Prop:=∃i∈Prim,D.g ℓ (D.t k ℓ)∈A.isle (some i)
def outTest(k:ℕ)(ℓ:Λ):Prop:=D.g ℓ (D.t k ℓ)∈A.isle none
theorem actual_prim_test_meas(k:ℕ):MeasurableSet {ℓ|primTest A Prim D k ℓ}:=by
  have he:{ℓ|primTest A Prim D k ℓ}=⋃i∈Prim,{ℓ|D.g ℓ (D.t k ℓ)∈A.isle (some i)}:=by ext ℓ;simp[primTest]
  rw[he]
  exact Finset.measurableSet_biUnion _ (fun i hi=>(A.closed (some i)).measurableSet.preimage
    (D.eval.comp (measurable_id.prodMk (D.time k))))
theorem actual_out_test_meas(k:ℕ):MeasurableSet {ℓ|outTest A Prim D k ℓ}:=
  (A.closed none).measurableSet.preimage (D.eval.comp (measurable_id.prodMk (D.time k)))

def firstPred(k:ℕ)(ℓ:Λ):Prop:=k<D.N ℓ∧outTest A Prim D k ℓ∧∀j<k,¬outTest A Prim D j ℓ
def lastPred(b:Λ→ℕ)(k:ℕ)(ℓ:Λ):Prop:=k<b ℓ∧primTest A Prim D k ℓ∧
  ∀j,k<j→j<b ℓ→¬primTest A Prim D j ℓ
theorem actual_first_pred_meas(k:ℕ):MeasurableSet {ℓ|firstPred A Prim D k ℓ}:=by
  have he:{ℓ|firstPred A Prim D k ℓ}={ℓ|k<D.N ℓ}∩({ℓ|outTest A Prim D k ℓ}∩
      ⋂j:ℕ,{ℓ|j<k→¬outTest A Prim D j ℓ}):=by ext ℓ;simp[firstPred]
  rw[he]
  refine (measurableSet_lt measurable_const D.count).inter ((actual_out_test_meas A Prim D k).inter (MeasurableSet.iInter fun j=>?_))
  by_cases hj:j<k
  · have he' : {ℓ|j<k→¬outTest A Prim D j ℓ} = {ℓ|outTest A Prim D j ℓ}ᶜ := by ext ℓ; simp [hj]
    rw [he']
    exact (actual_out_test_meas A Prim D j).compl
  · simp[hj]
theorem actual_last_pred_meas(b:Λ→ℕ)(hb:Measurable b)(k:ℕ):
    MeasurableSet {ℓ|lastPred A Prim D b k ℓ}:=by
  have he:{ℓ|lastPred A Prim D b k ℓ}={ℓ|k<b ℓ}∩({ℓ|primTest A Prim D k ℓ}∩
      ⋂j:ℕ,{ℓ|k<j→j<b ℓ→¬primTest A Prim D j ℓ}):=by ext ℓ;simp[lastPred]
  rw[he]
  refine (measurableSet_lt measurable_const hb).inter ((actual_prim_test_meas A Prim D k).inter (MeasurableSet.iInter fun j=>?_))
  by_cases hj:k<j
  · have he':{ℓ|k<j→j<b ℓ→¬primTest A Prim D j ℓ}=
      ({ℓ|j<b ℓ}∩{ℓ|primTest A Prim D j ℓ})ᶜ:=by ext ℓ;simp [hj,not_and,imp_iff_not_or]
    rw[he']
    exact ((measurableSet_lt measurable_const hb).inter (actual_prim_test_meas A Prim D j)).compl
  · simp[hj]

theorem actual_unique_nat_read (F:Λ→ℕ→Prop)(hF:∀k,MeasurableSet {ℓ|F ℓ k})
    (f:Λ→ℕ)(hf:∀ℓ,F ℓ (f ℓ))(hU:∀ℓ i j,F ℓ i→F ℓ j→i=j):Measurable f:=by
  apply measurable_to_countable'
  intro k
  have he:f⁻¹'{k}={ℓ|F ℓ k}:=by
    ext ℓ
    exact ⟨fun h=>show F ℓ k from (show f ℓ=k from h) ▸ hf ℓ,
      fun h=>hU ℓ _ _ (hf ℓ) h⟩
  rw[he]
  exact hF k

theorem actual_first_unique(ℓ:Λ){i j:ℕ}(hi:firstPred A Prim D i ℓ)(hj:firstPred A Prim D j ℓ):i=j:=by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.2.2 _ h hi.2.1)
  · exact h
  · exact False.elim (hi.2.2 _ h hj.2.1)
theorem actual_last_unique(b:Λ→ℕ)(ℓ:Λ){i j:ℕ}(hi:lastPred A Prim D b i ℓ)(hj:lastPred A Prim D b j ℓ):i=j:=by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hi.2.2 _ h hj.1 hj.2.1)
  · exact h
  · exact False.elim (hj.2.2 _ h hi.1 hi.2.1)

theorem actual_sorted_le(ℓ:Λ){i j:ℕ}(hij:i≤j)(hj:j<D.N ℓ):D.t i ℓ≤D.t j ℓ:=by
  rcases hij.lt_or_eq with h|rfl
  · exact (D.sorted ℓ i j h hj).le
  · rfl

/-- Actual geometric trim endpoints coincide with the first and
last tests in the exact sorted physical boundary contact list. -/
theorem actual_cut_indices(ℓ:Λ):
    ∃a b:ℕ,a<b∧b<D.N ℓ∧firstPred A Prim D b ℓ∧primTest A Prim D a ℓ∧
      (∀j,a<j→j<b→¬primTest A Prim D j ℓ)∧
      (∀y∈Ioo (D.t a ℓ) (D.t b ℓ),∀i∈Prim,D.g ℓ y∉A.isle (some i))∧
      (∀y∈Icc (D.t a ℓ) (D.t b ℓ),D.g ℓ y∈A.isle none→y=D.t b ℓ):=by
  let P:Finset (Option (Fin n)):=Prim.image some
  have hP:(none:Option (Fin n))∉P:=by simp[P]
  have hStart:∃i∈P,D.g ℓ (D.l ℓ)∈A.isle i:=by
    obtain ⟨i,hi,hI⟩:=D.start ℓ
    exact ⟨some i,Finset.mem_image.2 ⟨i,hi,rfl⟩,hI⟩
  obtain ⟨x,y,I,hI,hL,hxy,hR,hX,hNX,hY,hNY,hNo,hFirst⟩:=actual_escape_trim_bounds_local A (D.cont ℓ)
    P none hP (D.low ℓ) (D.high ℓ) (D.lt ℓ) hStart (D.finish ℓ)
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.1 hI
  have hxC:D.g ℓ x∈boundarySet A:=mem_iUnion.2 ⟨some i,hX,hNX⟩
  have hyC:D.g ℓ y∈boundarySet A:=mem_iUnion.2 ⟨none,hY,hNY⟩
  obtain ⟨a,ha,hA⟩:=D.all ℓ x ⟨hL,hxy.le.trans hR⟩ hxC
  obtain ⟨b,hb,hB⟩:=D.all ℓ y ⟨hL.trans hxy.le,hR⟩ hyC
  have hab:a<b:=by
    by_contra! hn
    have he:=actual_sorted_le A Prim D ℓ hn ha
    rw[hB,hA] at he
    exact hxy.not_ge he
  have hB0:firstPred A Prim D b ℓ:=by
    refine ⟨hb,by unfold outTest; rw [hB]; exact hY,?_⟩
    intro j hj hO
    have ht:=D.sorted ℓ j b hj hb
    have hIn:D.t j ℓ∈Icc (D.l ℓ) y:=⟨(D.exact ℓ j (hj.trans hb)).1.1,by rw[←hB];exact ht.le⟩
    exact ht.ne ((hFirst _ hIn hO).trans hB.symm)
  refine ⟨a,b,hab,hb,hB0,⟨i,hi,hA.symm ▸ hX⟩,?_,?_,?_⟩
  · intro j hj hj' hPr
    obtain ⟨v,hv,hV⟩:=hPr
    have hT:D.t j ℓ∈Ioo x y:=by rw[←hA,←hB];exact ⟨D.sorted ℓ a j hj (hj'.trans hb),D.sorted ℓ j b hj' hb⟩
    exact hNo _ hT _ (Finset.mem_image.2 ⟨v,hv,rfl⟩) hV
  · intro z hz v hv
    exact hNo z (by rwa[hA,hB] at hz) _ (Finset.mem_image.2 ⟨v,hv,rfl⟩)
  · intro z hz hZ
    have hz':z∈Icc (D.l ℓ) y:=⟨hL.trans (hA ▸ hz.1),hB ▸ hz.2⟩
    exact (hFirst _ hz' hZ).trans hB.symm

/-- Completely measured original cut indices and true retained
full raw list, before any proper homotopy class filtering. -/
theorem actual_measured_trim:
    ∃C:ContactData A (Λ:=Λ),C.g=D.g∧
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
  refine ⟨C,rfl,hSub,?_,?_,?_,?_⟩
  · intro ℓ
    simpa[C,t,primTest] using hPr ℓ
  · intro ℓ
    simpa[C,t,htEnd,outTest] using (hFirst ℓ).2.1
  · intro ℓ y hy
    exact hNo ℓ y (by simpa[C,t,htEnd] using hy)
  · intro ℓ y hy hY
    simpa[C,t,htEnd] using hOut ℓ y (by simpa[C,t,htEnd] using hy) hY
end GeneralMultibrot.ActualALWindowCutChoice
