/- A genuine finite prefix of satellite and primitive physical returns,
ending in a nonreturning normalized principal nest, yields a single
literal finite periodic-star puzzle excluding every positive
absolute critical-orbit time. No tuning parameter map is used. -/
module
public import GeneralMultibrot.ActualMarkedMixedResidueCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualMarkedMixedResidueCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualRelativePhysicalPuzzleTransfer GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
namespace GeneralMultibrot.ActualFinitePrefixAbsoluteNonreturn
set_option maxHeartbeats 2600000

theorem phase_period_multiple_exact {d Q:ℕ}{u:ℂ}(h:u^(d^Q)=u)(k:ℕ):u^(d^(Q*k))=u:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,h]

theorem eventual_phase_mono {d D D' Q Q':ℕ}(hD:D≤D')(hQ:Q∣Q'):
    eventualPhaseSet d D Q⊆eventualPhaseSet d D' Q':=by
  intro u hu
  obtain ⟨k,rfl⟩:=hQ
  exact eventualPhaseSet_of_early_periodicity hD hu.1 (phase_period_multiple_exact hu.2 k)

theorem puzzle_phase_subset {d:ℕ}(hd:2≤d){a:ℂ}{A B:Set ℂ}(hAB:A⊆B){R S:ℝ}(hR:S≤R):
    puzzleRegion hd a B S⊆puzzleRegion hd a A R:=by
  intro z hz
  refine ⟨hz.1.trans_le hR,?_⟩
  rintro ⟨u,hu,hL⟩
  exact hz.2 ⟨u,hAB hu,hL⟩

theorem prefix_excludes_nondisible {d:ℕ}(hd:2≤d){a b:ℂ}
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)(m:ℕ)
    (hSteps:∀i<m,ResidueMixedNext (V i) (V (i+1))):
    ∃D Q:ℕ,0<Q∧∀j:ℕ,¬(V m).1∣j →
      criticalOrbit d a j∉connectedComponentIn (puzzleRegion hd a (eventualPhaseSet d D Q) 1) 0:=by
  induction m with
  | zero=>
    exact ⟨0,1,one_pos,fun j h=>False.elim (h (hV.symm ▸ one_dvd j))⟩
  | succ m ih=>
    obtain ⟨D,Q,hQ,hOld⟩:=ih (fun i hi=>hSteps i (by omega))
    obtain ⟨r,hr,hP,D',Q',hQ',X,hX,hCut⟩:=(hSteps m (by omega)).2
    let L:=max D D'
    let T:=Q*Q'
    have hD: D≤L:=le_max_left _ _
    have hD':D'≤L:=le_max_right _ _
    have hOldSub:=eventual_phase_mono (d:=d) hD (show Q∣T from ⟨Q',rfl⟩)
    have hNewSub:X⊆eventualPhaseSet d L T:=hX.trans
      (eventual_phase_mono hD' (show Q'∣T from ⟨Q,by simp [T,Nat.mul_comm]⟩))
    refine ⟨L,T,Nat.mul_pos hQ hQ',?_⟩
    intro j hj h
    by_cases hDiv:(V m).1∣j
    · obtain ⟨s,hs⟩:=hDiv
      have hR:¬r∣s:=by
        rintro ⟨t,ht⟩
        apply hj
        exact ⟨t,by rw [hP,hs,ht,Nat.mul_assoc]⟩
      have hNew:criticalOrbit d a ((V m).1*s)∈connectedComponentIn (puzzleRegion hd a X 1) 0:=by
        rw [←hs]
        exact connectedComponentIn_mono 0 (puzzle_phase_subset hd hNewSub le_rfl) h
      exact hCut s hR hNew
    · exact hOld j hDiv (connectedComponentIn_mono 0 (puzzle_phase_subset hd hOldSub le_rfl) h)

/-- Actual absolute-time dynamical nonreturn in one finite graph whose
base is ALL periodic phases of one positive period Q. This graph
covers arbitrary finite satellite/primitive prefixes, not just a
single physical fixed portrait. -/
theorem actual_finite_prefix_absolute_nonreturn {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)(m:ℕ)
    (hSteps:∀i<m,ResidueMixedNext (V i) (V (i+1)))
    {C:SharedRelativeCharts (V m).2}{R R':ℝ}(T:PrincipalState C R R')(hR:0<R)
    (hNo:NoReturnAt T):
    ∃D Q:ℕ,0<Q∧∀j:ℕ,0<j→
      criticalOrbit d a j∉connectedComponentIn (puzzleRegion hd a (eventualPhaseSet d D Q) 1) 0:=by
  obtain ⟨D,Q,hQ,hOld⟩:=prefix_excludes_nondisible hd V hV m hSteps
  obtain ⟨X,hX,hSub,hEx⟩:=actual_terminal_relative_nonreturn_excludes_multiples hd ha hb hCut C (T.1+1) hR hNo.1
  have hPeriod:X⊆eventualPhaseSet d ((V m).1*(T.1+1)) ((V m).1*C.q):=phase_subset_eventual_of_portrait C hSub
  let D':=max D ((V m).1*(T.1+1))
  let Q':=Q*((V m).1*C.q)
  have hQ':0<(V m).1*C.q:=Nat.mul_pos (V m).2.base.hn (by have:=C.hq;omega)
  have hOldSub:=eventual_phase_mono (d:=d) (show D≤D' from le_max_left _ _)
    (show Q∣Q' from ⟨(V m).1*C.q,rfl⟩)
  have hNewSub:X⊆eventualPhaseSet d D' Q':=hPeriod.trans
    (eventual_phase_mono (le_max_right _ _) (show (V m).1*C.q∣Q' from ⟨Q,by simp [Q',Nat.mul_comm]⟩))
  refine ⟨D',Q',Nat.mul_pos hQ hQ',?_⟩
  intro j hj h
  by_cases hDiv:(V m).1∣j
  · obtain ⟨k,hk⟩:=hDiv
    have hk0:0<k:=by by_contra! hz;rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at hk;omega
    have hh:criticalOrbit d a ((V m).1*k)∈connectedComponentIn (puzzleRegion hd a X 1) 0:=by
      rw [←hk]
      exact connectedComponentIn_mono 0 (puzzle_phase_subset hd hNewSub le_rfl) h
    exact hEx k hk0 hh
  · exact hOld j hDiv (connectedComponentIn_mono 0 (puzzle_phase_subset hd hOldSub le_rfl) h)

theorem eventual_phase_as_pulled_periodic (d D Q:ℕ):
    eventualPhaseSet d D Q=pulledPhases d D (eventualPhaseSet d 0 Q):=by
  ext u
  simp only [eventualPhaseSet,pulledPhases,mem_setOf_eq,pow_zero,pow_one,norm_pow]
  constructor
  · intro h;exact ⟨h.1,by simp [h.1],h.2⟩
  · intro h;exact ⟨h.1,h.2.2⟩

end GeneralMultibrot.ActualFinitePrefixAbsoluteNonreturn
