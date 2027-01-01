/- Recovery reconstruction: exact Borel Long and actual piece
bundles of the literal relative trimmed escaping lower walks. No
measurability of the infinite proper-class quotient is imposed. -/
module
public import GeneralMultibrot.ActualALRelativeLowerMeasured
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval ENNReal Finset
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
open GeneralMultibrot.ActualALRelativeLowerMeasured
open GeneralMultibrot.ActualALSewnLiteralBorel (RawRegistry literalOptionFinMeasurableSpace literalOptionFinMeasurableSingleton)
attribute [local instance] literalOptionFinMeasurableSpace literalOptionFinMeasurableSingleton
namespace GeneralMultibrot.ActualALRelativeLowerBorel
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

local notation "Prim"=>range (primaryIndex A M s U B w₀ L Ar arc Z)

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}
variable {ι:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (q i) ι (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D)
variable {S₀:Set (Fin m×ℝ)}(hm:MeasurableSet S₀)
local notation "μ"=>Measure.comap (Subtype.val:S₀→Fin m×ℝ) (lm X)
variable (start:S₀→ZMod (towerPeriod 1 T'.relative (level+1)))
variable (C:ContactData (Z.trim.bundle.arch) (Λ:=S₀))
variable (Ω:Fin m→Set (ℝ×ℝ))(φ:∀i,C(Ω i,(sourceThin A M s U B w₀ L Ar arc Z)))
variable (R:RawRegistry (Z.trim.bundle.S) Ls Ω φ (Λ:=S₀))
variable (W:RetainedRegistry (Z.trim.bundle.arch) (Z.trim.bundle.S) Ls C Ω φ R (range (primaryIndex A M s U B w₀ L Ar arc Z)) ((primaryIndex A M s U B w₀ L Ar arc Z)∘start))
local notation "W₀"=>W.W
variable (hΩ:∀i,IsOpen (Ω i))
local notation "hOpen"=>Z.trim.bundle.holes.openDomain
local notation "RStart"=>startRead Hs Ls Ω φ R
local notation "RFinish"=>finishRead Hs Ls Ω φ R
local notation "RSelect"=>selectedRead Hs Ls Ω φ R H L arc q₀ (And.right (actual_lower_q_cover A M s U B w₀ L Ar arc Z))
local notation "RLeft"=>leftRead Hs Ls C Ω φ R
local notation "RRight"=>rightRead Hs Ls C Ω φ R

def visitRead (ℓ:S₀):ℕ→Option (Fin U.P.m)
  | 0=>RStart 0 ℓ
  | n+1=>RFinish n ℓ

include hΩ in
theorem actual_visit_read_meas(n:ℕ):Measurable (fun ℓ=>visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ n):=by
  cases n with
  | zero=>exact actual_read_at_meas Hs Ls Ω φ R hOpen hΩ R.e R.eMeas none 0
  | succ n=>exact actual_read_at_meas Hs Ls Ω φ R hOpen hΩ (fun k=>R.e (k+1)) (fun k=>R.eMeas (k+1)) none n

def countRead (n:ℕ)(ℓ:S₀):ℕ:=#(met (visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ) n)

include hΩ in
theorem actual_count_read_meas(n:ℕ):Measurable (countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n):=by
  have he:(countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n)=fun ℓ=>∑i:Fin U.P.m,if ∃k≤n,visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ k=some i then (1:ℕ) else 0:=by
    funext ℓ
    have hSet:met (visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ) n=Finset.univ.filter (fun i=>∃k≤n,visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ k=some i):=by
      ext i;simp only[mem_met,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold countRead
    rw[hSet,Finset.card_filter]
  rw[he]
  refine Finset.measurable_sum _ fun i _=>measurable_const.ite ?_ measurable_const
  have hEq:{ℓ:S₀|∃k≤n,visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ k=some i}=⋃k:Fin (n+1),(fun ℓ=>visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ k.val)⁻¹'{some i}:=by
    ext ℓ
    constructor
    · rintro ⟨k,hk,h⟩;exact mem_iUnion.2 ⟨⟨k,by omega⟩,h⟩
    · intro h
      obtain ⟨k,hk⟩:=mem_iUnion.1 h
      exact ⟨k.val,by have:=k.isLt;omega,hk⟩
  rw[hEq]
  exact MeasurableSet.iUnion fun k=>(actual_visit_read_meas A M s U B w₀ L Ar arc Z Ls Ω φ R hΩ k.val) (measurableSet_singleton (some i))

section
variable {A M s U B w₀ L Ar arc Z Ls start C Ω φ R}
/-- Direct visit equality for the actual label-preserving lower
quotient and the same literal physical walk. -/
theorem actual_relative_visit_read(ℓ:S₀)(n:ℕ)(hn:n≤(W₀ ℓ).n):
    vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ) n=
      (visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ n).map F₀:=by
  cases n with
  | zero=>
    have he: RStart 0 ℓ=some ((W₀ ℓ).src ⟨0,(W₀ ℓ).pos⟩):=
      (actual_height_marks_eq Aₜ Hs Ls C Ω φ R Prim _ W ℓ ⟨0,(W₀ ℓ).pos⟩).2.2.1
    change some (F₀ (src Hs Ls (seg W ℓ 0)))=_
    rw[actual_seg_src W ℓ 0 (W₀ ℓ).pos,visitRead,he]
    rfl
  | succ n=>
    have hn':n<(W₀ ℓ).n:=by omega
    have he:RFinish n ℓ=(W₀ ℓ).tgt ⟨n,hn'⟩:=
      (actual_height_marks_eq Aₜ Hs Ls C Ω φ R Prim _ W ℓ ⟨n,hn'⟩).2.2.2
    change (tgt Hs Ls (seg W ℓ n)).map F₀=_
    rw[actual_seg_tgt W ℓ n hn',visitRead,he]

theorem actual_relative_count_read(ℓ:S₀)(n:ℕ)(hn:n≤(W₀ ℓ).n):
    #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)=
      countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n ℓ:=by
  have he:met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n=
      (met (visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ) n).image F₀:=by
    ext v
    rw[Finset.mem_image,mem_met]
    constructor
    · rintro ⟨k,hk,hV⟩
      rw[actual_relative_visit_read W ℓ k (hk.trans hn)] at hV
      cases hV':visitRead A M s U B w₀ L Ar arc Z Ls Ω φ R ℓ k with
      | none=>rw[hV'] at hV;cases hV
      | some i=>rw[hV'] at hV;exact ⟨i,mem_met.2 ⟨k,hk,hV'⟩,Option.some.inj hV⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨k,hk,hV⟩:=mem_met.1 hi
      exact ⟨k,hk,by rw[actual_relative_visit_read W ℓ k (hk.trans hn),hV];rfl⟩
  rw[he,Finset.card_image_of_injective _ (Z.thin.F).injective]
  rfl

end

def allowedRead(f:ℕ→ℝ)(n:ℕ)(ℓ:S₀):Prop:=
  ∃α:Ar.Arc,RSelect n ℓ α∧f (countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n ℓ)*w≤Ar.X α
include hΩ in
theorem actual_allowed_read_meas(f:ℕ→ℝ)(n:ℕ):MeasurableSet {ℓ|allowedRead A M s U B w₀ L Ar arc Z Ls Ω φ R f n ℓ}:=by
  have hF:Measurable f:=measurable_of_countable f
  have he:{ℓ:S₀|allowedRead A M s U B w₀ L Ar arc Z Ls Ω φ R f n ℓ}=
      ⋃α:Ar.Arc,({ℓ|RSelect n ℓ α}∩{ℓ|f (countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n ℓ)*w≤Ar.X α}):=by
    ext ℓ;simp[allowedRead]
  rw[he]
  exact MeasurableSet.iUnion fun α=>(actual_selected_read_meas Hs Ls Ω φ R hOpen hΩ B.targetHoles H L (M.marked.B.S).exhaust arc q₀
    (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 n α).inter
    (measurableSet_le ((hF.comp (actual_count_read_meas A M s U B w₀ L Ar arc Z Ls Ω φ R hΩ n)).mul_const w) measurable_const)

section
variable {A M s U B w₀ L Ar arc Z Ls start C Ω φ R}
theorem actual_allowed_read_iff(f:ℕ→ℝ)(n:ℕ)(ℓ:S₀)(hn:n<(W₀ ℓ).n):
    (∃α:Ar.Arc,Pr (seg W ℓ n)=some α∧
      f #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)*w≤Ar.X α)↔
      allowedRead A M s U B w₀ L Ar arc Z Ls Ω φ R f n ℓ:=by
  rw[actual_relative_count_read W ℓ n hn.le]
  unfold allowedRead
  apply exists_congr
  intro α
  refine and_congr_left' ?_
  rw[seg,gapIndex_eq W ℓ n hn]
  exact (actual_selected_read_iff Aₜ Hs Ls Exs C Ω φ R Prim _ W B.targetHoles H L
    (M.marked.B.S).exhaust arc hneq q₀ (actual_lower_q_cover A M s U B w₀ L Ar arc Z).2 ℓ ⟨n,hn⟩ α).symm

end

include hΩ in
theorem actual_relative_long_meas(m:ℕ)(f:ℕ→ℝ):
    MeasurableSet {ℓ:S₀|¬(∃n<(W₀ ℓ).n,
      #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)≤m∧
      ¬∃α:Ar.Arc,Pr (seg W ℓ n)=some α∧
      f #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)*w≤Ar.X α)∧
      ∃n≤(W₀ ℓ).n,m+1≤#(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)}:=by
  let Reject:Set S₀:=⋃n:ℕ,{ℓ|n<(W₀ ℓ).n}∩({ℓ|countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n ℓ≤m}∩
    {ℓ|allowedRead A M s U B w₀ L Ar arc Z Ls Ω φ R f n ℓ}ᶜ)
  let Reaches:Set S₀:=⋃n:ℕ,{ℓ|n≤(W₀ ℓ).n}∩{ℓ|m+1≤countRead A M s U B w₀ L Ar arc Z Ls Ω φ R n ℓ}
  have hValid(n:ℕ):MeasurableSet {ℓ:S₀|n<(W₀ ℓ).n}:=
    actual_valid_meas Aₜ Hs Ls C Ω φ R hOpen hΩ Prim _ W n
  have hRej:MeasurableSet Reject:=MeasurableSet.iUnion fun n=>(hValid n).inter
    ((measurableSet_le (actual_count_read_meas A M s U B w₀ L Ar arc Z Ls Ω φ R hΩ n) measurable_const).inter
      (actual_allowed_read_meas A M s U B w₀ L Ar arc Z Ls Ω φ R hΩ f n).compl)
  have hN(n:ℕ):MeasurableSet {ℓ:S₀|n≤(W₀ ℓ).n}:=by
    cases n with
    | zero=>convert MeasurableSet.univ using 1;ext ℓ;simp
    | succ n=>convert hValid n using 1;ext ℓ;simp[Nat.succ_le_iff]
  have hReach:MeasurableSet Reaches:=MeasurableSet.iUnion fun n=>(hN n).inter
    (measurableSet_le measurable_const (actual_count_read_meas A M s U B w₀ L Ar arc Z Ls Ω φ R hΩ n))
  have hEq:{ℓ:S₀|¬(∃n<(W₀ ℓ).n,
      #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)≤m∧
      ¬∃α:Ar.Arc,Pr (seg W ℓ n)=some α∧
      f #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)*w≤Ar.X α)∧
      ∃n≤(W₀ ℓ).n,m+1≤#(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)}
      =Rejectᶜ∩Reaches:=by
    ext ℓ
    have hR:(∃n<(W₀ ℓ).n,
      #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)≤m∧
      ¬∃α:Ar.Arc,Pr (seg W ℓ n)=some α∧
      f #(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n)*w≤Ar.X α)↔ℓ∈Reject:=by
      constructor
      · rintro ⟨n,hn,hC,hA⟩
        rw[actual_relative_count_read W ℓ n hn.le] at hC
        exact mem_iUnion.2 ⟨n,hn,hC,fun h=>hA ((actual_allowed_read_iff hneq W f n ℓ hn).2 h)⟩
      · intro h
        obtain ⟨n,hn,hC,hA⟩:=mem_iUnion.1 h
        exact ⟨n,hn,(actual_relative_count_read W ℓ n hn.le).trans_le hC,
          fun h=>hA ((actual_allowed_read_iff hneq W f n ℓ hn).1 h)⟩
    have hS:(∃n≤(W₀ ℓ).n,m+1≤#(met (vis (F₀∘src Hs Ls) (fun v=>(tgt Hs Ls v).map F₀) (seg W ℓ)) n))↔ℓ∈Reaches:=by
      constructor
      · rintro ⟨n,hn,hC⟩
        exact mem_iUnion.2 ⟨n,hn,hC.trans_eq (actual_relative_count_read W ℓ n hn)⟩
      · intro h
        obtain ⟨n,hn,hC⟩:=mem_iUnion.1 h
        exact ⟨n,hn,hC.trans_eq (actual_relative_count_read W ℓ n hn).symm⟩
    exact and_congr (not_congr hR) hS
  rw[hEq]
  exact hRej.compl.inter hReach

section
variable {A M s U B w₀ L Ar arc Z Ls start C Ω φ R}
include hΩ in
theorem actual_relative_piece_bundle_meas(n:ℕ):MeasurableSet {z:S₀×ℝ|z.2∈piece W z.1 n}:=by
  have he:{z:S₀×ℝ|z.2∈piece W z.1 n}=
      Prod.fst ⁻¹'{ℓ:S₀|n<(W₀ ℓ).n}∩({z|RLeft n z.1<z.2}∩{z|z.2<RRight n z.1}):=by
    ext z
    by_cases hn:n<(W₀ z.1).n
    · have he:=actual_height_marks_eq Aₜ Hs Ls C Ω φ R Prim _ W z.1 ⟨n,hn⟩
      simp[piece,hn,he.1,he.2.1]
    · simp[piece,hn]
  rw[he]
  exact ((actual_valid_meas Aₜ Hs Ls C Ω φ R hOpen hΩ Prim _ W n).preimage measurable_fst).inter
    ((measurableSet_lt (((actual_height_marks_meas Hs Ls C Ω φ R hOpen hΩ n).1).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (((actual_height_marks_meas Hs Ls C Ω φ R hOpen hΩ n).2.1).comp measurable_fst)))
end

end GeneralMultibrot.ActualALRelativeLowerBorel
