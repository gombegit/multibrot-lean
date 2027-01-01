/- Recovery reconstruction: exact retained raw ordinals of the
actual escaping path, with Borel original times, physical marks
and canonical selected-class tests. The contact list was already
trimmed at the actual first outer and last primary boundary. -/
module
public import GeneralMultibrot.PrimitiveActualLiftBorelChain
public import GeneralMultibrot.ActualALMeasuredContactFamily
public import GeneralMultibrot.ActualALSewnLiteralBorel
public import GeneralMultibrot.ActualALEscapeRetainedWalk
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveFreeCompletedGap GeneralMultibrot.ActualPrimitiveRawContactPartition
open GeneralMultibrot.ActualFiniteContactWalk GeneralMultibrot.ActualFiniteIslandWalk
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALSewnLiteralBorel
open GeneralMultibrot.ActualALEscapeRetainedWalk GeneralMultibrot.PrimitiveBorelRetainedOrdinals
namespace GeneralMultibrot.ActualALRetainedBorelRegistry
set_option maxHeartbeats 4300000
variable {Λ:Type}[MeasurableSpace Λ]{m n:ℕ}{U:Set ℂ}{K:Fin n→Set ℂ}
variable (A:Arch ℂ (Option (Fin n)))(hA:∀i,A.isle i=endBoundary U K i)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (D:ContactData A (Λ:=Λ))
variable (Ω:Fin m→Set (ℝ×ℝ))(φ:∀i,C(Ω i,physicalDomain U K))
variable (R:RawRegistry H L Ω φ (Λ:=Λ))
variable (hX:IsOpen (physicalDomain U K))(hΩ:∀j,IsOpen (Ω j))
variable (hCompact:∀C:Set (physicalDomain U K),IsCompact C→∀i,(Subtype.val '' C)ᶜ∈physicalF U K i)
variable (hRt:R.t=D.t)(hRe:R.e=endAt A D)(hRf:R.free=free A D)
variable (hPhys:∀k ℓ (hk:ℓ∈R.free k) (u:J),(R.gap k ℓ hk u:ℂ)=
    D.g ℓ (D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)))

def freeNT(ℓ:Λ)(k:ℕ):Prop:=ℓ∈R.free k∧¬rawTriv H L Ω φ R k ℓ
def terminal(_ℓ:Λ)(_k:ℕ):Prop:=False
include hX hΩ in
theorem actual_free_nt_meas(k:ℕ):MeasurableSet {ℓ|freeNT H L Ω φ R ℓ k}:=
  (R.freeMeas k).inter (raw_triv_meas H L Ω φ R hX hΩ k).compl
theorem actual_terminal_meas(k:ℕ):MeasurableSet {ℓ:Λ|terminal ℓ k}:=by simp[terminal]

include Ex hA hRf hPhys hCompact hX in
theorem actual_free_nt_iff(ℓ:Λ)(k:ℕ):
    freeNT H L Ω φ R ℓ k↔
      retainedGap (U:=U) (K:=K) A (D.g ℓ) (N:=D.N ℓ) (fun i=>D.t i ℓ) (fun i=>endAt A D i ℓ) k:=by
  constructor
  · rintro ⟨hk,hNT⟩
    have hk':ℓ∈free A D k:=hRf ▸ hk
    have hlt:D.t k ℓ<D.t (k+1) ℓ:=D.order ℓ hk'.1.le hk'.1 (by omega)
    have hSub:Icc (D.t k ℓ) (D.t (k+1) ℓ)⊆Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ):=
      Icc_subset_Icc ((D.order ℓ).monotoneOn (Nat.zero_le _) hk'.1.le (Nat.zero_le _))
        ((D.order ℓ).monotoneOn hk'.1 (mem_Iic.2 (le_refl _)) hk'.1)
    have hF:FreeGap A (D.g ℓ) (fun i=>D.t i ℓ) k:=(actual_raw_free_iff A D ℓ k hk'.1).1 hk'
    obtain ⟨γ,hEq,hγ,hStart,hFinish,_,_,hp,_,_⟩:=
      actual_free_completed_gap A hA Ex hlt ((D.cont ℓ).mono hSub)
        _ _ (actual_endAt A D k ℓ hk'.1.le) (actual_endAt A D (k+1) ℓ hk'.1) hF
    have he:R.gap k ℓ hk=gapPath γ hγ:=by
      funext u
      apply Subtype.ext
      exact (hPhys k ℓ hk u).trans (hEq (toClosed u)).symm
    refine ⟨hk'.1,hF,⟨⟨γ,hEq,hγ,hStart,hFinish,hp,?_⟩⟩⟩
    intro ht
    exact hNT ((actual_raw_triv_iff H L Ω φ R hX hCompact k ℓ hk).2 (he.symm ▸ ht))
  · rintro ⟨hk,hF,⟨S⟩⟩
    have hk':ℓ∈R.free k:=hRf.symm ▸ (actual_raw_free_iff A D ℓ k hk).2 hF
    have he:R.gap k ℓ hk'=gapPath S.γ S.inner:=by
      funext u
      apply Subtype.ext
      exact (hPhys k ℓ hk' u).trans (S.eq (toClosed u)).symm
    exact ⟨hk',fun ht=>S.nontriv (he ▸ (actual_raw_triv_iff H L Ω φ R hX hCompact k ℓ hk').1 ht)⟩

variable (Prim:Set (Fin n))(start:Λ→Fin n)
variable (hSt:∀ℓ,start ℓ∈Prim∧endAt A D 0 ℓ=some (start ℓ))
variable (hEnd:∀ℓ,endAt A D (D.N ℓ) ℓ=none)
variable (hNoPrim:∀ℓ y,y∈Ioo (D.t 0 ℓ) (D.t (D.N ℓ) ℓ)→∀i∈Prim,D.g ℓ y∉A.isle (some i))
variable (hNoOut:∀ℓ y,y∈Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ)→D.g ℓ y∈A.isle none→y=D.t (D.N ℓ) ℓ)

structure RetainedRegistry where
  W:∀ℓ,PhysicalWalk (U:=U) (K:=K) Prim (D.g ℓ) (start ℓ)
  ix:∀ℓ,Fin (W ℓ).n→Fin (D.N ℓ)
  mono:∀ℓ,StrictMono (ix ℓ)
  rangeEq:∀(ℓ:Λ)(k:ℕ),freeNT H L Ω φ R ℓ k↔∃j:Fin (W ℓ).n,(ix ℓ j:ℕ)=k
  left:∀ℓ j,(W ℓ).left j=D.t (ix ℓ j) ℓ
  right:∀ℓ j,(W ℓ).right j=D.t ((ix ℓ j:ℕ)+1) ℓ
  src:∀ℓ j,R.e (ix ℓ j) ℓ=some ((W ℓ).src j)
  tgt:∀ℓ j,R.e ((ix ℓ j:ℕ)+1) ℓ=(W ℓ).tgt j
  gapEq:∀ℓ j (hk:ℓ∈R.free (ix ℓ j)),
    R.gap (ix ℓ j) ℓ hk=gapPath ((W ℓ).seg j).γ ((W ℓ).seg j).inner
  out:∀ℓ,(W ℓ).tgt ⟨(W ℓ).n-1,by have:=(W ℓ).pos;omega⟩=none

include Ex hA hSt hEnd hNoPrim hNoOut hRe hRf hPhys hCompact hX in
theorem actual_retained_registry:Nonempty (RetainedRegistry A H L D Ω φ R Prim start):=by
  have hAlt(ℓ:Λ)(i:ℕ)(hi:i<D.N ℓ):
      FreeGap A (D.g ℓ) (fun j=>D.t j ℓ) i∨
        MapsTo (D.g ℓ) (Icc (D.t i ℓ) (D.t (i+1) ℓ)) (A.isle (endAt A D i ℓ)):=by
    have hlt:=D.order ℓ hi.le hi (show i < i+1 by omega)
    have hSub:Icc (D.t i ℓ) (D.t (i+1) ℓ)⊆Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ):=
      Icc_subset_Icc ((D.order ℓ).monotoneOn (Nat.zero_le _) hi.le (Nat.zero_le _))
        ((D.order ℓ).monotoneOn hi (mem_Iic.2 (le_refl _)) hi)
    refine contact_free_gap hlt (hSub ⟨le_rfl,hlt.le⟩).1 (hSub ⟨hlt.le,le_rfl⟩).2 (D.cont ℓ) ?_
      (actual_endAt A D i ℓ hi.le)
    intro y hy h
    obtain ⟨j,hj,hn⟩:=h.2
    exact hn (D.clear ℓ i hi y hy j hj)
  choose W hOut ix hMono hAct hAll hTime using fun ℓ=>actual_escape_retained_walk A hA H L Ex Prim (D.g ℓ)
    (fun i=>D.t i ℓ) (fun i=>endAt A D i ℓ) (D.positive ℓ) (D.order ℓ) (D.timeWin ℓ)
    (D.cont ℓ) (fun i hi=>actual_endAt A D i ℓ hi) (hAlt ℓ) (hSt ℓ).1 (hSt ℓ).2 (hEnd ℓ)
    (hNoPrim ℓ) (hNoOut ℓ)
  have hSrc(ℓ:Λ)(j:Fin (W ℓ).n):R.e (ix ℓ j) ℓ=some ((W ℓ).src j):=by
    rw[hRe]
    apply A.disj _ _ (D.g ℓ (D.t (ix ℓ j) ℓ))
    · exact actual_endAt A D _ ℓ (ix ℓ j).isLt.le
    · rw[hA,←(hTime ℓ j).1]
      have he:=((W ℓ).seg j).eq 0
      rw[show ((0:I):ℝ)=0 from rfl,zero_mul,add_zero] at he
      exact he ▸ ((W ℓ).seg j).start
  have hTgt(ℓ:Λ)(j:Fin (W ℓ).n):R.e ((ix ℓ j:ℕ)+1) ℓ=(W ℓ).tgt j:=by
    rw[hRe]
    apply A.disj _ _ (D.g ℓ (D.t ((ix ℓ j:ℕ)+1) ℓ))
    · exact actual_endAt A D _ ℓ (ix ℓ j).isLt
    · have hG:=((W ℓ).seg j).finish
      rw[hA,←(hTime ℓ j).2]
      simpa only[((W ℓ).seg j).eq 1,show ((1:I):ℝ)=1 from rfl,one_mul,
        show (W ℓ).left j + ((W ℓ).right j - (W ℓ).left j) = (W ℓ).right j by ring] using hG
  refine ⟨⟨W,ix,hMono,?_,fun ℓ j=>(hTime ℓ j).1,fun ℓ j=>(hTime ℓ j).2,hSrc,hTgt,?_,hOut⟩⟩
  · intro ℓ k
    rw[actual_free_nt_iff A hA H L Ex D Ω φ R hX hCompact hRf hPhys]
    exact ⟨fun h=>hAll ℓ k h.1 h,by rintro ⟨j,rfl⟩;exact hAct ℓ j⟩
  · intro ℓ j hk
    funext u
    apply Subtype.ext
    rw[hPhys,show (gapPath ((W ℓ).seg j).γ ((W ℓ).seg j).inner u:ℂ)=((W ℓ).seg j).γ (toClosed u) from rfl,
      ((W ℓ).seg j).eq,(hTime ℓ j).1,(hTime ℓ j).2]
    rfl

variable (V:RetainedRegistry A H L D Ω φ R Prim start)
theorem actual_retained_ordinal(ℓ:Λ)(j:Fin (V.W ℓ).n):
    ordinal (freeNT H L Ω φ R) terminal ℓ j.val (V.ix ℓ j):=by
  refine ⟨⟨(V.rangeEq ℓ _).2 ⟨j,rfl⟩,by simp[terminal]⟩,?_⟩
  let f:Fin (V.W ℓ).n→ℕ:=fun j=>V.ix ℓ j
  have hf:StrictMono f:=V.mono ℓ
  let A₀:Finset ℕ:=(Finset.range (f j)).filter (retained (freeNT H L Ω φ R) terminal ℓ)
  have he:A₀=(Finset.Iio j).image f:=by
    ext k
    change (k∈(Finset.range (f j)).filter (retained (freeNT H L Ω φ R) terminal ℓ))↔_
    rw[Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    simp only[retained,terminal,not_false_eq_true]
    rw[V.rangeEq]
    constructor
    · rintro ⟨hlt,⟨i,rfl⟩,_⟩
      exact ⟨i,Finset.mem_Iio.2 (hf.lt_iff_lt.1 hlt),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hf (Finset.mem_Iio.1 hi),⟨i,rfl⟩,fun _ _=>trivial⟩
  change A₀.card=j.val
  rw[he,Finset.card_image_of_injective _ hf.injective,Fin.card_Iio]

theorem actual_ordinal_iff(ℓ:Λ)(j k:ℕ):
    ordinal (freeNT H L Ω φ R) terminal ℓ j k↔∃v:Fin (V.W ℓ).n,v.val=j∧(V.ix ℓ v:ℕ)=k:=by
  constructor
  · intro h
    obtain ⟨v,hv⟩:=(V.rangeEq ℓ k).1 h.1.1
    have hh:=actual_retained_ordinal A H L D Ω φ R Prim start V ℓ v
    rw[hv] at hh
    exact ⟨v,hh.2.symm.trans h.2,hv⟩
  · rintro ⟨v,rfl,rfl⟩
    exact actual_retained_ordinal A H L D Ω φ R Prim start V ℓ v
include hX hΩ in
theorem actual_valid_meas(j:ℕ):MeasurableSet {ℓ:Λ|j<(V.W ℓ).n}:=by
  have he:{ℓ:Λ|j<(V.W ℓ).n}=⋃k:ℕ,{ℓ|ordinal (freeNT H L Ω φ R) terminal ℓ j k}:=by
    ext ℓ;constructor
    · intro h
      exact mem_iUnion.2 ⟨V.ix ℓ ⟨j,h⟩,actual_retained_ordinal A H L D Ω φ R Prim start V ℓ ⟨j,h⟩⟩
    · intro h
      obtain ⟨k,hk⟩:=mem_iUnion.1 h
      obtain ⟨v,hv,_⟩:=(actual_ordinal_iff A H L D Ω φ R Prim start V ℓ j k).1 hk
      exact hv ▸ v.isLt
  rw[he]
  exact MeasurableSet.iUnion fun k=>ordinal_meas (freeNT H L Ω φ R) terminal
    (actual_free_nt_meas H L Ω φ R hX hΩ) actual_terminal_meas j k

end GeneralMultibrot.ActualALRetainedBorelRegistry
