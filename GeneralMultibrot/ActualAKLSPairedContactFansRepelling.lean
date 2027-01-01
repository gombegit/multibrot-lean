/- The complete true paired physical contact fans require no separately
given derivative, minimal-period or portrait hypotheses when invoked for
the actual finite-cut indistinguishable repelling infinite-orbit pair:
the common periodic anchor identifies the entire physical portrait. -/
module
public import GeneralMultibrot.ActualAKLSPairedContactFans
public import GeneralMultibrot.ActualFiniteCutRationalLamination

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSPairedContactFans
namespace GeneralMultibrot.ActualAKLSPairedContactFansRepelling
set_option maxHeartbeats 3000000

lemma actual_repelling_ray_anchor_periodic {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a x:ℂ}(ha:a∈RepellingInfinite d){θ:ℝ}
    (hθ:θ∈landingAngles d hd a x)(hper:(phaseAngle θ)^(d^n)=phaseAngle θ):
    PeriodicPointOfPeriod d a x n:=by
  have h:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle θ) n hθ
  rw [hper] at h
  exact ⟨hn,tendsto_nhds_unique h hθ⟩

lemma rational_of_periodic_unit_phase {d n:ℕ}(hd:2≤d)(hn:0<n){u:ℂ}
    (hu:‖u‖=1)(hp:u^(d^n)=u): RationalPhase u:=by
  have hD:1<d^n:=one_lt_pow₀ (by omega : 1<d) hn.ne'
  refine ⟨d^n-1,by omega,?_⟩
  have hne:u≠0:=norm_ne_zero_iff.1 (by rw [hu];norm_num)
  apply mul_right_cancel₀ hne
  calc
    u^(d^n-1)*u=u^(d^n-1+1):=(pow_succ _ _).symm
    _=u^(d^n):=by congr 1;omega
    _=1*u:=by rw [hp,one_mul]

/-- All true angles at the common anchor landing point are rational,
so equality of the genuine rational relation identifies the entire
real landing-angle set, not just a chosen finite subset. -/
theorem actual_common_anchor_full_portrait_of_lamination {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hEq:RationalLamination d hd a=RationalLamination d hd b)
    {θ₀:ℝ}(hθA:θ₀∈landingAngles d hd a x)(hθB:θ₀∈landingAngles d hd b y)
    (hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀):
    landingAngles d hd a x=landingAngles d hd b y:=by
  have hR₀:=rational_of_periodic_unit_phase hd hn (norm_phaseAngle θ₀) hPer
  have hSub {c c' z z':ℂ}(hc:c∈RepellingInfinite d)
      (he:RationalLamination d hd c=RationalLamination d hd c')
      (hθ:θ₀∈landingAngles d hd c z)(hθ':θ₀∈landingAngles d hd c' z'):
      landingAngles d hd c z⊆landingAngles d hd c' z':=by
    have hp:=periodicPoint_minimalPeriod (actual_repelling_ray_anchor_periodic hd hn hc hθ hPer)
    have hμ:cycleMultiplier d c z (minimalPeriod (criticalIter d c) z)≠0:=
      norm_pos_iff.1 (zero_lt_one.trans (hc.2.1 _ _ hp.periodic))
    intro t ht
    have htPer:=periodic_anchor_forces_every_landing_phase hd hc.1 hp hμ hn
      (norm_phaseAngle θ₀) (norm_phaseAngle t) hθ ht hPer
    have htRat:=rational_of_periodic_unit_phase hd hn (norm_phaseAngle t) htPer
    have hL:(phaseAngle θ₀,phaseAngle t)∈RationalLamination d hd c:=
      ⟨hR₀,htRat,⟨z,hθ,ht⟩⟩
    rw [he] at hL
    obtain ⟨w,hw₀,hwt⟩:=hL.2.2
    have hw:w=z':=tendsto_nhds_unique hw₀ hθ'
    rw [hw] at hwt
    exact hwt
  exact Subset.antisymm (hSub ha hEq hθA hθB) (hSub hb hEq.symm hθB hθA)

theorem actual_paired_full_contact_fans_repellingInfinite
    {d n:ℕ}(hd:2≤d)(hn:0<n){a b x y:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hClass:landingAngles d hd a x=landingAngles d hd b y)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)
    (hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hTwo:∃θ∈landingAngles d hd a x,phaseAngle θ≠phaseAngle θ₀):
    Nonempty (MatchedContactFans d hd a b x y n
      (cycleMultiplier d a x n) (cycleMultiplier d b y n) θ₀):=by
  have hθB:θ₀∈landingAngles d hd b y:=hClass ▸ hθ
  have hPA:=actual_repelling_ray_anchor_periodic hd hn ha hθ hPer
  have hPB:=actual_repelling_ray_anchor_periodic hd hn hb hθB hPer
  have hpA:=periodicPoint_minimalPeriod hPA
  have hpB:=periodicPoint_minimalPeriod hPB
  exact actual_paired_full_contact_fans_global_filled hd hn ha.1 hb.1
    hpA (ha.2.1 _ _ hpA.periodic) hpB (hb.2.1 _ _ hpB.periodic)
    hPA.2 hPB.2 (hasDerivAt_orbitPoint d a x n) (ha.2.1 _ _ hPA)
    (hasDerivAt_orbitPoint d b y n) (hb.2.1 _ _ hPB) hClass hθ hPer hTwo

theorem actual_paired_full_contact_fans_of_indistinguishable
    {d n:ℕ}(hd:2≤d)(hn:0<n){a b x y:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)
    {θ₀:ℝ}(hθA:θ₀∈landingAngles d hd a x)(hθB:θ₀∈landingAngles d hd b y)
    (hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hTwo:∃θ∈landingAngles d hd a x,phaseAngle θ≠phaseAngle θ₀):
    Nonempty (MatchedContactFans d hd a b x y n
      (cycleMultiplier d a x n) (cycleMultiplier d b y n) θ₀):=
  actual_paired_full_contact_fans_repellingInfinite hd hn ha hb
    (actual_common_anchor_full_portrait_of_lamination hd hn ha hb
      (actual_rational_lamination_eq_of_indistinguishable hd ha hb hCut) hθA hθB hPer)
    hθA hPer hTwo

end GeneralMultibrot.ActualAKLSPairedContactFansRepelling
