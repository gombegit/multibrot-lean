/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoBorelWalkFields
public import GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
open GeneralMultibrot.ActualPrimitivePseudoBorelRetainedAlignment GeneralMultibrot.ActualPrimitivePseudoBorelWalkFields
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoBorelLong
set_option maxHeartbeats 3800000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "Leaf"=>Q.W.data.Leaf
local notation "W"=>Q.W.data.W
local notation "idx₀"=>pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start
variable {D₀:ℕ}(hD:d^τ≤D₀)
local notation "B"=>PseudoPrepared.base hd C H D A b hneq Q hD

def visitRead (ℓ:Leaf):ℕ→Option (Fin Q.q₀)
  | 0=>startRead Q 0 ℓ
  | n+1=>finishRead Q n ℓ

theorem visit_read_meas (n:ℕ):Measurable (fun ℓ=>visitRead Q ℓ n):=by
  cases n with
  | zero=>exact start_read_meas Q _
  | succ n=>exact finish_read_meas Q _

theorem actual_visit_read (ℓ:Leaf)(n:ℕ)(hn:n≤(W ℓ).n):
    (B).dvis ℓ n=(visitRead Q ℓ n).map Q.e:=by
  change vis (sourceOf Q.Hs Q.Ls Q.e) (targetOf Q.Hs Q.Ls Q.e)
      (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ) n=_
  cases n with
  | zero=>
    have h:=((actual_field_eq Q ℓ ⟨0,(W ℓ).pos⟩).2.2.1)
    change some (sourceOf Q.Hs Q.Ls Q.e (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ 0))=
      (startRead Q 0 ℓ).map Q.e
    rw [h,actualSeg_source Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ 0 (W ℓ).pos]
    rfl
  | succ n=>
    have hn':n<(W ℓ).n:=by omega
    have h:finishRead Q n ℓ=(W ℓ).tgt ⟨n,hn'⟩:=(actual_field_eq Q ℓ ⟨n,hn'⟩).2.2.2
    change targetOf Q.Hs Q.Ls Q.e (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ n)=
      (finishRead Q n ℓ).map Q.e
    rw [h,actualSeg_target Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ n hn']

def countRead (n:ℕ)(ℓ:Leaf):ℕ:=#(met (visitRead Q ℓ) n)

theorem count_read_meas (n:ℕ):Measurable (countRead Q n):=by
  have he:(countRead Q n)=fun ℓ=>∑i:Fin Q.q₀,if ∃k≤n,visitRead Q ℓ k=some i then (1:ℕ) else 0:=by
    funext ℓ
    have hSet:met (visitRead Q ℓ) n=Finset.univ.filter (fun i=>∃k≤n,visitRead Q ℓ k=some i):=by
      ext i; simp only [mem_met,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold countRead
    rw [hSet,Finset.card_filter]
  rw [he]
  refine Finset.measurable_sum _ fun i _=>measurable_const.ite ?_ measurable_const
  have hEq:{ℓ:Leaf|∃k≤n,visitRead Q ℓ k=some i}=⋃k:Fin (n+1),(fun ℓ=>visitRead Q ℓ k.val) ⁻¹' {some i}:=by
    ext ℓ
    constructor
    · rintro ⟨k,hk,h⟩
      exact mem_iUnion.2 ⟨⟨k,by omega⟩,h⟩
    · intro h
      obtain ⟨k,hk⟩:=mem_iUnion.1 h
      exact ⟨k.val,by have:=k.isLt;omega,hk⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun k=>(visit_read_meas Q k.val) (measurableSet_singleton (some i))

theorem actual_count_read (n:ℕ)(ℓ:Leaf)(hn:n≤(W ℓ).n):
    #(met ((B).dvis ℓ) n)=countRead Q n ℓ:=by
  have hEq:met ((B).dvis ℓ) n=(met (visitRead Q ℓ) n).map Q.e.toEmbedding:=by
    ext v
    rw [mem_met]
    constructor
    · rintro ⟨k,hk,hV⟩
      apply Finset.mem_map.2
      rw [actual_visit_read Q hD ℓ k (hk.trans hn)] at hV
      cases he:visitRead Q ℓ k with
      | none=>rw [he] at hV;cases hV
      | some i=>
        refine ⟨i,mem_met.2 ⟨k,hk,he⟩,?_⟩
        rw [he] at hV
        exact Option.some.inj hV
    · intro hV'
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.1 hV'
      obtain ⟨k,hk,hV⟩:=mem_met.1 hi
      refine ⟨k,hk,?_⟩
      rw [actual_visit_read Q hD ℓ k (hk.trans hn),hV];rfl
  rw [hEq]
  exact Finset.card_map Q.e.toEmbedding

variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
def allowedRead (f:ℕ→ℝ)(n:ℕ)(ℓ:Leaf):Prop:=
  ∃α:A.Arc,selectedRead Q n ℓ α∧f (countRead Q n ℓ)*w≤A.X α

include Ex in
theorem actual_allowed_read (f:ℕ→ℝ)(n:ℕ)(ℓ:Leaf)(hn:n<(W ℓ).n):
    (B).Allowed (f #(met ((B).dvis ℓ) n)) ((B).seg ℓ n)↔allowedRead Q f n ℓ:=by
  unfold Base.Allowed allowedRead
  rw [actual_count_read Q hD n ℓ hn.le]
  change (∃α:A.Arc,PseudoPrepared.projection hd C H D A b hneq Q (actualSeg Q.Hs Q.Ls Q.Es Q.e idx₀ Q.W.data.g W ℓ n)=some α∧_ )↔_
  exact exists_congr fun α=>and_congr_left' (actual_selected_read_iff Q Ex ℓ ⟨n,hn⟩ α).symm

theorem allowed_read_meas (f:ℕ→ℝ)(n:ℕ):MeasurableSet {ℓ|allowedRead Q f n ℓ}:=by
  have hF:Measurable f:=measurable_of_countable f
  have he:{ℓ|allowedRead Q f n ℓ}=⋃α:A.Arc,({ℓ|selectedRead Q n ℓ α}∩{ℓ|f (countRead Q n ℓ)*w≤A.X α}):=by
    ext ℓ;simp [allowedRead]
  rw [he]
  exact MeasurableSet.iUnion fun α=>(selected_read_meas Q n α).inter
    (measurableSet_le ((hF.comp (count_read_meas Q n)).mul_const w) measurable_const)

include Ex in
theorem actual_rejected_meas (m:ℕ)(f:ℕ→ℝ):MeasurableSet ((B).Rejected m f):=by
  have he:(B).Rejected m f=⋃n:ℕ,
      {ℓ:Leaf|n<(W ℓ).n}∩({ℓ|countRead Q n ℓ≤m}∩{ℓ|allowedRead Q f n ℓ}ᶜ):=by
    ext ℓ
    constructor
    · rintro ⟨n,hn,hCount,hA⟩
      change n<(W ℓ).n at hn
      refine mem_iUnion.2 ⟨n,hn,?_,?_⟩
      rw [actual_count_read Q hD n ℓ hn.le] at hCount;exact hCount
      exact fun h=>hA ((actual_allowed_read Q hD Ex f n ℓ hn).2 h)
    · intro h
      obtain ⟨n,hn,hCount,hA⟩:=mem_iUnion.1 h
      exact ⟨n,hn,(actual_count_read Q hD n ℓ hn.le).trans_le hCount,
        fun h=>hA ((actual_allowed_read Q hD Ex f n ℓ hn).1 h)⟩
  rw [he]
  exact MeasurableSet.iUnion fun n=>(actual_valid_meas Q n).inter
    ((measurableSet_le (count_read_meas Q n) measurable_const).inter (allowed_read_meas Q f n).compl)

theorem actual_le_length_meas (n:ℕ):MeasurableSet {ℓ:Leaf|n≤(W ℓ).n}:=by
  cases n with
  | zero=>convert MeasurableSet.univ using 1;ext ℓ;simp
  | succ n=>convert actual_valid_meas Q n using 1;ext ℓ;simp [Nat.succ_le_iff]

theorem actual_reaches_meas (m:ℕ):MeasurableSet ((B).Reaches m):=by
  have he:(B).Reaches m=⋃n:ℕ,{ℓ:Leaf|n≤(W ℓ).n}∩{ℓ|m+1≤countRead Q n ℓ}:=by
    ext ℓ
    constructor
    · rintro ⟨n,hn,hcount⟩
      change n≤(W ℓ).n at hn
      rw [actual_count_read Q hD n ℓ hn] at hcount
      exact mem_iUnion.2 ⟨n,hn,hcount⟩
    · intro h
      obtain ⟨n,hn,hC⟩:=mem_iUnion.1 h
      exact ⟨n,hn,hC.trans_eq (actual_count_read Q hD n ℓ hn).symm⟩
  rw [he]
  exact MeasurableSet.iUnion fun n=>(actual_le_length_meas Q n).inter
    (measurableSet_le measurable_const (count_read_meas Q n))

include Ex in
theorem actual_long_meas (m:ℕ)(f:ℕ→ℝ):MeasurableSet ((B).Long m f):=
  (actual_rejected_meas Q hD Ex m f).compl.inter (actual_reaches_meas Q hD m)

theorem actual_piece_bundle_meas (n:ℕ):MeasurableSet {z:Leaf×ℝ|z.2∈(B).piece z.1 n}:=by
  have he:{z:Leaf×ℝ|z.2∈(B).piece z.1 n}=
    Prod.fst ⁻¹' {ℓ:Leaf|n<(W ℓ).n}∩
      ({z|leftRead Q n z.1<z.2}∩{z|z.2<rightRead Q n z.1}):=by
    ext z
    change z.2∈piece Q.e idx₀ Q.W.data.g W z.1 n↔_
    unfold piece
    by_cases hn:n<(W z.1).n
    · rw [dif_pos hn]
      have hEq:=actual_field_eq Q z.1 ⟨n,hn⟩
      simp [hn,mem_Ioo,hEq.1,hEq.2.1]
    · rw [dif_neg hn];simp [hn]
  rw [he]
  exact ((actual_valid_meas Q n).preimage measurable_fst).inter
    ((measurableSet_lt ((left_read_meas Q n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((right_read_meas Q n).comp measurable_fst)))
end GeneralMultibrot.ActualPrimitivePseudoBorelLong
