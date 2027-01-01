/-
Global paired pure-satellite census from the actual tracked recursion.
Either a common initial or later noncentral departure occurs, or two
genuine nested satellite towers of all finite depths exist with the
same true characteristic ray marking at every step and exponentially
growing actual return periods. This does not assert that the towers
shrink, or that a noncentral departure produces rigidity.
-/
module
public import GeneralMultibrot.ActualStrongPairedSatellite

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualPairedSatelliteStep
open GeneralMultibrot.ActualStrongPairedSatellite
namespace GeneralMultibrot.ActualStrongPairedSatelliteCensus
set_option maxHeartbeats 4000000

abbrev PairState (d:ℕ) (hd:2≤d) (a b:ℂ) := Σ n:ℕ, StrongPairedReturn d hd a b n

/-- Each successful step has true period multiplication, nested genuine
little fills, actual common physical characteristic pair, and actual
divider contained in both the old fill and the new child. -/
def ActualSatelliteStep {d:ℕ} (hd:2≤d) {a b:ℂ} (S T:PairState d hd a b):Prop:=
  ∃q:ℕ,2≤q∧T.1=S.1*q∧
    littleFill T.2.base.left.L⊆littleFill S.2.base.left.L∧littleFill T.2.base.right.L⊆littleFill S.2.base.right.L∧
    ∃x∈littleFill T.2.base.left.L,∃y∈littleFill T.2.base.right.L,
      ExactPeriodicPoint d a x S.1∧ExactPeriodicPoint d b y S.1∧
      ∃A B:ℝ,NextGap (landingAngles d hd a x) A B∧NextGap (landingAngles d hd b y) A B∧B<A+1∧
        (phaseAngle A)^(d^(S.1*q))=phaseAngle A∧
        (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→S.1*q≤j)∧
        (criticalIter d a)^[S.1] 0∈gapSector hd a x A B∧
        (criticalIter d b)^[S.1] 0∈gapSector hd b y A B∧
        ((criticalIter d a)^[S.1])^[q] 0∈gapSector hd a x B (A+1)∧
        ((criticalIter d b)^[S.1])^[q] 0∈gapSector hd b y B (A+1)

def ActualSatelliteDeparture {d:ℕ} (hd:2≤d) (a b:ℂ) (n:ℕ) (K K':Set ℂ):Prop:=
  ∃x∈K,∃y∈K',∃q:ℕ,2≤q∧ExactPeriodicPoint d a x n∧ExactPeriodicPoint d b y n∧
    ∃A B:ℝ,NextGap (landingAngles d hd a x) A B∧NextGap (landingAngles d hd b y) A B∧B<A+1∧
      (phaseAngle A)^(d^(n*q))=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→n*q≤j)∧
      ∃l:ℕ,0<l∧
        (∀j<l,((criticalIter d a)^[n])^[q*j+1] 0∈gapSector hd a x A B∧
          ((criticalIter d b)^[n])^[q*j+1] 0∈gapSector hd b y A B)∧
          ((criticalIter d a)^[n])^[q*l+1] 0∉gapSector hd a x A B∧
          ((criticalIter d b)^[n])^[q*l+1] 0∉gapSector hd b y A B

def ActualTrackedDeparture {d:ℕ} (hd:2≤d) {a b:ℂ} (S:PairState d hd a b):Prop:=
  ActualSatelliteDeparture hd a b S.1 (littleFill S.2.base.left.L) (littleFill S.2.base.right.L)

/-- Actual recursive alternative from each genuine tracked pair. -/
theorem actual_successor_or_departure {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (S:PairState d hd a b):
    (∃T:PairState d hd a b,ActualSatelliteStep hd S T)∨ActualTrackedDeparture hd S:=by
  obtain ⟨x,hxK,y,hyK,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hCrit,hCrit',hOpp,hOpp',hEnd⟩:=
    actual_strong_paired_relative_satellite_or_escape hd ha hb hCut S.2
  rcases hEnd with ⟨T,hNest,hNest',hxT,hyT⟩|hOut
  · exact Or.inl ⟨⟨S.1*q,T⟩,q,hq,rfl,hNest,hNest',x,hxT,y,hyT,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hCrit,hCrit',hOpp,hOpp'⟩
  · exact Or.inr ⟨x,hxK,y,hyK,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hOut⟩

/-- Both actual positive periods at least double at every genuine
satellite step. -/
theorem actual_satellite_step_period_doubles {d:ℕ} {hd:2≤d} {a b:ℂ} {S T:PairState d hd a b}
    (h:ActualSatelliteStep hd S T):2*S.1≤T.1:=by
  obtain ⟨q,hq,hP,_⟩:=h
  rw [hP,Nat.mul_comm 2 S.1]
  exact Nat.mul_le_mul_left _ hq

/-- Starting at any actual tracked pair, either there is a finite
genuine nested paired satellite chain ending in an actual common
departure, or a genuine infinite chain. All periods diverge in the
infinite branch. This is a discrete consequence of the checked
analytic-geometric successor, not a compactness/rigidity assertion. -/
theorem actual_strong_paired_satellite_finite_or_infinite {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (S0:PairState d hd a b):
    (∃s:ℕ→PairState d hd a b, s 0=S0∧∃N:ℕ,
      (∀i<N,ActualSatelliteStep hd (s i) (s (i+1))) ∧ ActualTrackedDeparture hd (s N))∨
    (∃s:ℕ→PairState d hd a b,s 0=S0∧
      (∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))) ∧
      (∀i:ℕ,2^i*S0.1≤(s i).1)) :=by
  classical
  let F(S:PairState d hd a b):PairState d hd a b:=
    if h:∃T:PairState d hd a b,ActualSatelliteStep hd S T then Classical.choose h else S
  let s (i:ℕ):PairState d hd a b:=F^[i] S0
  have h0:s 0=S0:=rfl
  have hs(i:ℕ):s (i+1)=F (s i):=by simp only [s,iterate_succ_apply']
  have hNext(i:ℕ)(h:∃T:PairState d hd a b,ActualSatelliteStep hd (s i) T):
    ActualSatelliteStep hd (s i) (s (i+1)):=by
    rw [hs]
    simp only [F,dif_pos h]
    exact Classical.choose_spec h
  by_cases hChain:∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1))
  · refine Or.inr ⟨s,h0,hChain,?_⟩
    intro i
    induction i with
    | zero=>simp [h0]
    | succ i hi=>
      have h:=actual_satellite_step_period_doubles (hChain i)
      calc
        2^(i+1)*S0.1 = 2*(2^i*S0.1):=by rw [pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
        _ ≤ 2*(s i).1:=Nat.mul_le_mul_left _ hi
        _ ≤ (s (i+1)).1:=h
  · let N:=Nat.find (not_forall.mp hChain)
    have hN:¬ActualSatelliteStep hd (s N) (s (N+1)):=Nat.find_spec (not_forall.mp hChain)
    have hExit:ActualTrackedDeparture hd (s N):=(actual_successor_or_departure hd ha hb hCut (s N)).resolve_left
      (fun h=>hN (hNext N h))
    refine Or.inl ⟨s,h0,N,?_,hExit⟩
    intro i hi
    by_contra h
    exact (not_le_of_gt hi) (Nat.find_min' (not_forall.mp hChain) h)

/-- Global all-degree common pure-satellite census. Initial stop is
an actual depth-one departure. Otherwise a real paired tower either
ends at a common relative first departure or continues forever.
No parameter diameter estimate is used. -/
theorem actual_global_strong_paired_satellite_census {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b):
    ActualSatelliteDeparture hd a b 1 (filledJuliaSet d a) (filledJuliaSet d b)∨
    ∃S0:PairState d hd a b,2≤S0.1∧
      ((∃s:ℕ→PairState d hd a b,s 0=S0∧∃N:ℕ,
        (∀i<N,ActualSatelliteStep hd (s i) (s (i+1)))∧ActualTrackedDeparture hd (s N))∨
       (∃s:ℕ→PairState d hd a b,s 0=S0∧
        (∀i:ℕ,ActualSatelliteStep hd (s i) (s (i+1)))∧(∀i:ℕ,2^i*S0.1≤(s i).1))) :=by
  obtain ⟨x,y,q,hq,hx,hy,A,B,hG,hG',hB1,hAP,hAM,hEnd⟩:=actual_initial_strong_paired_satellite_or_escape hd ha hb hCut
  rcases hEnd with ⟨T,hxT,hyT⟩|⟨l,hl,hBefore,hExit,hExit'⟩
  · exact Or.inr ⟨⟨q,T⟩,hq,actual_strong_paired_satellite_finite_or_infinite hd ha hb hCut ⟨q,T⟩⟩
  · have hA:phaseAngle A∈eventualPhaseSet d 0 q:=⟨norm_phaseAngle A,by simpa using hAP⟩
    have hxK:=ActualCommonMarkedSectorTransfer.actual_eventual_landingPoint_in_filled hd (by omega:0<q) ha.1 hA
    have hyK:=ActualCommonMarkedSectorTransfer.actual_eventual_landingPoint_in_filled hd (by omega:0<q) hb.1 hA
    rw [landingPoint_eq hG.1] at hxK
    rw [landingPoint_eq hG'.1] at hyK
    have hIter(c:ℂ)(j:ℕ):((criticalIter d c)^[1])^[q*j+1] 0=((criticalIter d c)^[q])^[j] c:=by
      have hc1:(criticalIter d c)^[1] 0=c:=criticalOrbit_one_of_pos (by omega) c
      rw [iterate_one,iterate_add_apply,←iterate_mul,hc1]
    refine Or.inl ⟨x,hxK,y,hyK,q,hq,hx,hy,A,B,hG,hG',hB1,by simpa using hAP,
      (by simpa using hAM),l,hl,?_,?_,?_⟩
    · intro j hj
      rw [hIter,hIter]
      exact hBefore j hj
    · rw [hIter]
      exact hExit
    · rw [hIter]
      exact hExit'

end GeneralMultibrot.ActualStrongPairedSatelliteCensus
