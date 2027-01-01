/- Genuine infinite bounded pure-satellite Stage towers. The fully
controlled first-return straightening shifts the entire actual
marked satellite tower to its genuine model. All critical-zero
little fills and their return-multiple phase images are exactly
preserved. No symbolic tuning or assumed period transfer. -/
module
public import GeneralMultibrot.ActualGRAllFiniteTypesUniform
public import GeneralMultibrot.ActualGRStageZeroAnchors
public import GeneralMultibrot.ActualGRModelStageRealization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalControlledReturn GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRThreeStageUniformTubing GeneralMultibrot.ActualGRAllFiniteTypesUniform
open GeneralMultibrot.ActualGRStageZeroAnchors GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualGRModelPhaseTransport
namespace GeneralMultibrot.ActualGRBoundedTowerShift
set_option maxHeartbeats 2100000

lemma stage_cast_parent_survivor_eq {d r s q:ℕ}{hd:2≤d}{E:ExteriorData d}{a c:ℂ}
    (h:r=s)(S:Stage hd E a r q):
    stageZeroSurvivor (show Stage hd E a s q from h ▸ S) c=stageZeroSurvivor S c:=by
  subst s
  rfl

structure BoundedTower {d:ℕ}(hd:2≤d)(E:ExteriorData d)(c:ℂ)(b:ℕ) where
  period:ℕ→ℕ
  relative:ℕ→ℕ
  first:period 0=1
  next:∀i,period (i+1)=period i*relative i
  bound:∀i,2≤relative i∧relative i≤b
  S:∀i:ℕ,Stage hd E c (period i) (relative i)

namespace BoundedTower
variable {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}

def zero (T:BoundedTower hd E c b)(i:ℕ):Set ℂ:=stageZeroSurvivor (T.S i) c

lemma period_pos (T:BoundedTower hd E c b)(i:ℕ):0<T.period i:=(T.S i).xExact.1

lemma zero_nested (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c):
    Antitone T.zero:=by
  apply antitone_nat_of_succ_le
  intro i
  let C:Stage hd E c (T.period i*T.relative i) (T.relative (i+1)):=T.next i ▸ T.S (i+1)
  have hC:stageZeroSurvivor C c=T.zero (i+1):=stage_cast_parent_survivor_eq (T.next i) (T.S (i+1))
  rw [←hC]
  exact actual_consecutive_stage_zero_survivors_nested hd E hE (T.S i) C

/-- True bush of level k at physical phase i, using the critical-zero
rather than critical-value indexing of the constituent little sets. -/
def flower (T:BoundedTower hd E c b)(k i:ℕ):Set ℂ:=
  ⋃j∈Finset.range (T.relative k),(criticalIter d c)^[T.period k*j+i] '' T.zero k

lemma zero_subset_flower (T:BoundedTower hd E c b)(k:ℕ):T.zero k⊆T.flower k 0:=by
  intro z hz
  have hq:0<T.relative k:=by have:=(T.bound k).1;omega
  exact mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hq,by simpa using hz⟩

lemma flower_subset_fill (T:BoundedTower hd E c b)(hE:∀c,E.chart c=parameterPhi d hd c)
    (k:ℕ):T.flower k 0⊆filledJuliaSet d c:=by
  rintro z hz
  obtain ⟨j,hj,w,hw,rfl⟩:=mem_iUnion₂.1 hz
  obtain ⟨R,hR,_⟩:=actual_stage_zero_return_divider hd E hE (T.S k)
  have hK:littleFill R.L⊆filledJuliaSet d c:=fun w hw=>littleCycle_subset_filled (T.S k).pos R.L
    (mem_littleCycle.2 ⟨0,(T.S k).pos,w,hw,by simp⟩)
  have hF:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro w hw
    change w∈(criticalIter d c)⁻¹' filledJuliaSet d c
    rwa [preimage_filledJuliaSet hd c]
  exact (hF.iterate (T.period k*j+0)) (hK (hR.symm ▸ hw))

end BoundedTower

def shiftedRelativePeriod (q:ℕ→ℕ):ℕ→ℕ
  | 0=>1
  | i+1=>shiftedRelativePeriod q i*q (i+1)

lemma shiftedRelativePeriod_eq {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}
    (T:BoundedTower hd E c b)(i:ℕ):
    T.period 1*shiftedRelativePeriod T.relative i=T.period (i+1):=by
  induction i with
  | zero=>simp [shiftedRelativePeriod]
  | succ i ih=>
    rw [shiftedRelativePeriod,←mul_assoc,ih,T.next (i+1)]

lemma shiftedRelativePeriod_pos {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}{b:ℕ}
    (T:BoundedTower hd E c b)(i:ℕ):0<shiftedRelativePeriod T.relative i:=by
  have h:=T.period_pos (i+1)
  rw [←shiftedRelativePeriod_eq T i] at h
  exact Nat.pos_of_ne_zero (fun he=>by rw [he,mul_zero] at h;omega)

/-- Apply the genuine common finite-type bound at the first stage of
an actual tower. -/
theorem actual_first_bounded_tower_tubing {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {b:ℕ}{Δ:ℝ}
    (hAll:∀ (a:ℂ)(q s t:ℕ),q≤b→s≤b→t≤b→
      ∀ (P:Stage hd E a 1 q)(C:Stage hd E a (1*q) s)(D:Stage hd E a ((1*q)*s) t),
      ∀c∈D.copy,Nonempty (GRStep d (1*q) ((1*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) Δ))
    {c:ℂ}(T:BoundedTower hd E c b):
    Nonempty (GRStep d (T.period 1) (T.period 2) c (T.zero 0) (T.zero 1) Δ):=by
  have h01:T.period 1=1*T.relative 0:=by rw [T.next 0,T.first]
  have h02:T.period 2=(1*T.relative 0)*T.relative 1:=by rw [T.next 1,h01]
  let P:Stage hd E c 1 (T.relative 0):=T.first ▸ T.S 0
  let C:Stage hd E c (1*T.relative 0) (T.relative 1):=h01 ▸ T.S 1
  let D:Stage hd E c ((1*T.relative 0)*T.relative 1) (T.relative 2):=h02 ▸ T.S 2
  have hP:stageZeroSurvivor P c=T.zero 0:=stage_cast_parent_survivor_eq T.first (T.S 0)
  have hC:stageZeroSurvivor C c=T.zero 1:=stage_cast_parent_survivor_eq h01 (T.S 1)
  have h:=hAll c (T.relative 0) (T.relative 1) (T.relative 2) (T.bound 0).2 (T.bound 1).2 (T.bound 2).2
    P C D c D.aInCopy
  rw [hP,hC,←h01,←T.next 1] at h
  exact h

/-- Genuine forward realization of the entire shifted Stage tower by
one already chosen controlled QC map, including equality of every
deeper marked survivor. -/
theorem actual_bounded_tower_shift {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈RepellingInfinite d){b:ℕ}(T:BoundedTower hd E c b)
    {Δ:ℝ}(G:GRStep d (T.period 1) (T.period 2) c (T.zero 0) (T.zero 1) Δ):
    G.G.a∈RepellingInfinite d ∧
      ∃ T':BoundedTower hd E G.G.a b,
        T'.relative=(fun i=>T.relative (i+1)) ∧
        T'.period=shiftedRelativePeriod T.relative ∧
        (∀i,T'.zero i=G.G.J '' T.zero (i+1)) :=by
  let a:=G.G.a
  let J:=G.G.J
  let P:=G.G.R
  have haR:=actual_straightened_parameter_repellingInfinite hd (T.period_pos 1) hc G.G.aM P.L P.zero
    G.G.zero J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _)
    G.G.conjugacy (by rw [G.G.fillEq];exact G.G.fillImage) (fun W hWo _=>J.isOpenMap W hWo)
  have hNested:=T.zero_nested hE
  have hEach(i:ℕ):∃ S:Stage hd E a (shiftedRelativePeriod T.relative i) (T.relative (i+1)),
    stageZeroSurvivor S a=J '' T.zero (i+1):=by
    let n:=T.period 1
    let m:=shiftedRelativePeriod T.relative i
    let q:=T.relative (i+1)
    have hnm:n*m=T.period (i+1):=shiftedRelativePeriod_eq T i
    have hOldP:T.period i*T.relative i=n*m:=(T.next i).symm.trans hnm.symm
    let OldS:Stage hd E c (T.period i) (T.relative i):=T.S i
    let ChildS:Stage hd E c (n*m) q:=hnm.symm ▸ T.S (i+1)
    obtain ⟨Old,hOld,_⟩:=actual_stage_zero_return_divider hd E hE OldS
    obtain ⟨Child,hChild,x,hx,hp,A,B,hA,hB,hNe,hPer,hMin⟩:=actual_stage_zero_return_divider hd E hE ChildS
    let Old':MarkedReturnData d (n*m) c:=hOldP ▸ Old
    have hOldEq:littleFill Old'.L=T.zero i:=(markedReturn_cast_fill_eq hOldP Old).trans hOld
    have hChildEq:littleFill Child.L=T.zero (i+1):=hChild.trans (stage_cast_parent_survivor_eq hnm.symm (T.S (i+1)))
    have hOldInc:littleFill Old'.L⊆littleFill P.L:=by rw [hOldEq,G.G.fillEq];exact hNested (Nat.zero_le i)
    have hChildInc:littleFill Child.L⊆littleFill Old'.L:=by rw [hChildEq,hOldEq];exact hNested (Nat.le_succ i)
    obtain ⟨_,S,hS⟩:=actual_transport_deeper_stage hd (T.period_pos 1) (shiftedRelativePeriod_pos T i)
      (T.bound (i+1)).1 E hE hc P Old' Child hOldInc hChildInc hx hp hA hB hNe hPer hMin G.G.aM J
      G.G.zero G.G.conjugacy (by rw [G.G.fillEq];exact G.G.fillImage)
    exact ⟨S,by rwa [hChildEq] at hS⟩
  choose S' hS' using hEach
  let T':BoundedTower hd E a b:=⟨shiftedRelativePeriod T.relative,(fun i=>T.relative (i+1)),rfl,fun i=>rfl,
    fun i=>T.bound (i+1),S'⟩
  exact ⟨haR,T',rfl,rfl,hS'⟩

/-- Every actual return-multiple phase of every deeper little fill
is carried to exactly the corresponding model phase, using the
same single global J and the genuine nested survivor containment. -/
theorem actual_shifted_tower_phase_image {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}{b:ℕ}(T:BoundedTower hd E c b){Δ:ℝ}
    (G:GRStep d (T.period 1) (T.period 2) c (T.zero 0) (T.zero 1) Δ)
    (T':BoundedTower hd E G.G.a b)(hK:∀i,T'.zero i=G.G.J '' T.zero (i+1))
    (i j:ℕ):
    G.G.J '' ((criticalIter d c)^[T.period 1*j] '' T.zero (i+1))=
      (criticalIter d G.G.a)^[j] '' T'.zero i:=by
  let P:=G.G.R
  let F:=((criticalIter d c)^[T.period 1])
  let g:=criticalIter d G.G.a
  let J:=G.G.J
  have hInv:MapsTo F (littleFill P.L) (littleFill P.L):=fun _ hz=>littleFill_return_invariant P.L hz
  have hSub:T.zero (i+1)⊆littleFill P.L:=by rw [G.G.fillEq];exact T.zero_nested hE (Nat.zero_le _)
  have hConj(z:ℂ)(hz:z∈T.zero (i+1))(k:ℕ):J (F^[k] z)=g^[k] (J z):=by
    induction k with
    | zero =>rfl
    | succ k ih=>rw [iterate_succ_apply',iterate_succ_apply',
        G.G.conjugacy _ (littleFill_subset_U P.L ((hInv.iterate k) (hSub hz))),ih]
  rw [Function.iterate_mul,hK i]
  ext z
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨J w,⟨w,hw,rfl⟩,(hConj w hw j).symm⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨F^[j] w,⟨w,hw,rfl⟩,hConj w hw j⟩
end GeneralMultibrot.ActualGRBoundedTowerShift
