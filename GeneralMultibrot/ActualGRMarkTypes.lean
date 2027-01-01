/- The finite reference family retains actual angular marks as well as
copy sets. Equality of normalized keys gives literal equality of the
physical narrow survivor functions for every parameter, so one does
not choose an arbitrary same-period center or an unmarked copy. -/
module
public import GeneralMultibrot.ActualGRFiniteStages
public import GeneralMultibrot.ActualGRStageSemicontinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCenterNarrowMembership
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualGRFiniteStages GeneralMultibrot.ActualGRStageSemicontinuity
namespace GeneralMultibrot.ActualGRMarkTypes
set_option maxHeartbeats 1400000

abbrev Key:=ℕ × ((ℝ × ℝ) × ℂ)

def stageKey {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}(S:Stage hd E a p q):Key:=
  let j:ℤ:= -⌊S.A⌋
  (p*q,((S.A+j,S.B+j),S.r))

def keyCopy {d:ℕ}(hd:2≤d)(E:ExteriorData d)(k:Key):Set ℂ:=
  actualNarrowCopy hd E k.1 k.2.1.1 k.2.1.2 k.2.2

def keyZeroSurvivor {d:ℕ}(hd:2≤d)(k:Key)(c:ℂ):Set ℂ:=
  (criticalIter d c)⁻¹' {z|∀j:ℕ,((criticalIter d c)^[k.1])^[j] z∈
    closure (narrowPuzzle hd c k.1 k.2.1.1 k.2.1.2)}

theorem actual_stage_key_copy_eq {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}(S:Stage hd E a p q):
    keyCopy hd E (stageKey S)=S.copy:=by
  dsimp [keyCopy,stageKey,Stage.copy]
  exact actualNarrowCopy_int_shift hd E S.A S.B S.r (-⌊S.A⌋)

theorem actual_stage_key_survivor_eq {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}(S:Stage hd E a p q)(c:ℂ):
    keyZeroSurvivor hd (stageKey S) c=stageZeroSurvivor S c:=by
  dsimp [keyZeroSurvivor,stageKey,stageZeroSurvivor,stageValueSurvivor]
  rw [narrowPuzzle_int_shift]

def allowedKey (d n:ℕ):Set ((ℝ × ℝ) × ℂ):=
  ({θ:ℝ|θ∈Ico 0 2∧phaseAngle θ∈eventualPhaseSet d 0 n} ×ˢ
   {θ:ℝ|θ∈Ico 0 2∧phaseAngle θ∈eventualPhaseSet d 0 n}) ×ˢ
  {c:ℂ|∃z:ℂ,PeriodicPointOfPeriod d c z n∧cycleMultiplier d c z n=1}

lemma allowedKey_finite {d n:ℕ}(hd:2≤d)(hn:0<n):(allowedKey d n).Finite:=by
  unfold allowedKey
  have hR:=finite_phase_two_turns (eventualPhaseSet_finite (m:=0) hd hn)
  exact (hR.prod hR).prod (finite_parameters_of_period_multiplier hd hn 1)

lemma actual_stage_key_allowed {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}(S:Stage hd E a p q):
    (stageKey S).2∈allowedKey d (p*q):=by
  let j:ℤ:= -⌊S.A⌋
  let A:ℝ:=S.A+j
  let B:ℝ:=S.B+j
  have hA:A∈Ico (0:ℝ) 1:=by
    change 0≤A∧A<1
    dsimp [A,j]
    push_cast
    constructor
    · linarith[Int.floor_le S.A]
    · linarith[Int.lt_floor_add_one S.A]
  have hB:B∈Ico (0:ℝ) 2:=by
    have hBA:A<B:=by dsimp[A,B];linarith[S.AB]
    have hBA':B-A<1/2:=by dsimp[A,B];linarith[S.short]
    exact ⟨hA.1.trans hBA.le,by linarith[hA.2]⟩
  have hAp:phaseAngle A∈eventualPhaseSet d 0 (p*q):=by
    dsimp [A,eventualPhaseSet]
    rw [phaseAngle_add_int]
    exact ⟨norm_phaseAngle S.A,by simpa using S.AP⟩
  have hBp:phaseAngle B∈eventualPhaseSet d 0 (p*q):=by
    dsimp [B,eventualPhaseSet]
    rw [phaseAngle_add_int]
    exact ⟨norm_phaseAngle S.B,by simpa using S.BP⟩
  have hRoot:∃z:ℂ,PeriodicPointOfPeriod d S.r z (p*q)∧cycleMultiplier d S.r z (p*q)=1:=by
    refine ⟨S.rootPoint,⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple S.rootExact.periodic q]
    exact S.rootPrimitive.pow_eq_one
  exact ⟨⟨⟨⟨hA.1,hA.2.trans (by norm_num)⟩,hAp⟩,⟨hB,hBp⟩⟩,hRoot⟩

def finiteKeys (d N:ℕ):Set Key:=
  ⋃ n∈{n:ℕ|0<n∧n≤N},(fun w=> (n,w)) '' allowedKey d n

theorem actual_finite_stage_keys {d:ℕ}(hd:2≤d)(N:ℕ):(finiteKeys d N).Finite:=by
  have hFin:({n:ℕ|0<n∧n≤N}:Set ℕ).Finite:=(finite_Icc 1 N).subset (by intro n hn;exact ⟨hn.1,hn.2⟩)
  apply hFin.biUnion
  intro n hn
  exact (allowedKey_finite hd hn.1).image (fun w=>(n,w))

lemma actual_stage_key_in_bound {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}
    (S:Stage hd E a p q){N:ℕ}(h:p*q≤N):stageKey S∈finiteKeys d N:=by
  exact mem_iUnion₂.2 ⟨p*q,⟨S.pos,h⟩,(stageKey S).2,actual_stage_key_allowed S,rfl⟩

def actualThreeMarkTypes {d:ℕ}(hd:2≤d)(E:ExteriorData d)(b:ℕ):Set (Key × Key × Key):=
  {x|∃ a:ℂ,∃q₁ q₂ q₃:ℕ,q₁≤b∧q₂≤b∧q₃≤b∧∃ S₁:Stage hd E a 1 q₁,
    ∃ S₂:Stage hd E a (1*q₁) q₂,∃ S₃:Stage hd E a ((1*q₁)*q₂) q₃,
      x=(stageKey S₁,stageKey S₂,stageKey S₃)}

theorem actual_three_mark_types_finite {d:ℕ}(hd:2≤d)(E:ExteriorData d)(b:ℕ):
    (actualThreeMarkTypes hd E b).Finite:=by
  let N:=b^3
  have hFin:=actual_finite_stage_keys hd N
  refine (hFin.prod (hFin.prod hFin)).subset ?_
  rintro x ⟨a,q₁,q₂,q₃,h₁,h₂,h₃,S₁,S₂,S₃,rfl⟩
  have hb:1≤b:=(by have:=S₁.q_ge;omega:1≤q₁).trans h₁
  have hq1:1*q₁≤N:=by dsimp[N];rw [one_mul,pow_succ,pow_two];nlinarith
  have hq2:(1*q₁)*q₂≤N:=by dsimp[N];rw [one_mul,pow_succ,pow_two];nlinarith
  have hq3:((1*q₁)*q₂)*q₃≤N:=by dsimp[N];rw [one_mul,pow_succ,pow_two];exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  exact ⟨actual_stage_key_in_bound S₁ hq1,actual_stage_key_in_bound S₂ hq2,actual_stage_key_in_bound S₃ hq3⟩

theorem actual_three_mark_type_carrier_compact {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {b:ℕ}{x:Key × Key × Key}(hx:x∈actualThreeMarkTypes hd E b):
    IsCompact (keyCopy hd E x.2.2):=by
  obtain ⟨a,q₁,q₂,q₃,_,_,_,S₁,S₂,S₃,rfl⟩:=hx
  rw [actual_stage_key_copy_eq]
  exact (S₃.compact_root hE).1
end GeneralMultibrot.ActualGRMarkTypes
