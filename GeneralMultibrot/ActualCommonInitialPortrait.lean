/-
A genuine common dividing fixed portrait for every actual pair of
finite-cut indistinguishable all-repelling infinite-orbit parameters.
All landed unit phases match, including the absence of any additional
irrational phases, without a symbolic tuning or puzzle assumption.
-/
module
public import GeneralMultibrot.ActualDividingFixedPoint
public import GeneralMultibrot.ActualFiniteCutRationalLamination
public import GeneralMultibrot.ActualFiniteLandingPortrait
public import GeneralMultibrot.ActualSatellitePortraitCard

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualDividingFixedPoint GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualSatellitePortraitCard
namespace GeneralMultibrot.ActualCommonInitialPortrait
set_option maxHeartbeats 2500000

/-- A true fixed point is an actual exact-period-one point. -/
theorem exact_fixed {d:ℕ} {c x:ℂ} (hx:orbitPoint d c x 1=x):ExactPeriodicPoint d c x 1:=by
  have hp:IsPeriodicPt (criticalIter d c) 1 x:=hx
  exact ⟨one_pos,le_antisymm (hp.minimalPeriod_le one_pos) (hp.minimalPeriod_pos one_pos)⟩

/-- The genuine complete landed unit-phase fibers at two common
fixed dividing marks agree, and they lie in the same finite periodic
phase set. The anchor ray is not fixed and its actual image is the
second distinct co-landing ray at both polynomials. -/
theorem actual_common_dividing_fixed_portrait {d:ℕ} (hd:2≤d) {a b:ℂ}
    (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b):
    ∃ x y:ℂ,∃ q:ℕ, 2≤q∧ExactPeriodicPoint d a x 1∧ExactPeriodicPoint d b y 1∧
      1<‖cycleMultiplier d a x 1‖∧1<‖cycleMultiplier d b y 1‖∧
      ∃u:ℂ,u∈actualLandedPhases d hd a x∧u^d≠u∧u^(d^q)=u∧
      (∀j:ℕ,0<j→u^(d^j)=u→q≤j)∧
      actualLandedPhases d hd a x=actualLandedPhases d hd b y∧
      actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q:=by
  classical
  obtain ⟨x,hx,hRx,u,hu,hPer,hN,hLu⟩:=actual_dividing_fixed_point_exists hd ha.1
    (fun z hz=>ha.2.1 z 1 ⟨one_pos,hz⟩)
  let q:=Nat.find hPer
  have hq0:0<q:=(Nat.find_spec hPer).1
  have hqP:u^(d^q)=u:=(Nat.find_spec hPer).2
  have hqM:(∀j:ℕ,0<j→u^(d^j)=u→q≤j):=fun j hj hp=>Nat.find_min' hPer ⟨hj,hp⟩
  have hq:2≤q:=by
    by_contra! h
    have he:q=1:=by omega
    rw [he,pow_one] at hqP
    exact hN hqP
  have huE:u∈eventualPhaseSet d 0 q:=⟨hu,by simpa using hqP⟩
  have hUd:u^d∈eventualPhaseSet d 0 q:=by simpa using eventualPhaseSet_pow_forward huE 1
  have hLdu:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (u^d)) (𝓝[>] 0) (𝓝 x):=by
    have he:=image_ray_lands hd (globalChart d hd) ha.1 hu 1 hLu
    rwa [pow_one,hx] at he
  have hCo:ActualColand d hd b u (u^d):=(actual_eventual_lamination_of_indistinguishable hd hq0 huE hUd ha hb hCut).1 ⟨x,hLu,hLdu⟩
  obtain ⟨y,hLbu,hLbdu⟩:=hCo
  have hy:orbitPoint d b y 1=y:=by
    have he:=image_ray_lands hd (globalChart d hd) hb.1 hu 1 hLbu
    rw [pow_one] at he
    exact tendsto_nhds_unique he hLbdu
  have hRy:=hb.2.1 y 1 ⟨one_pos,hy⟩
  have hPx:=exact_fixed hx
  have hPy:=exact_fixed hy
  have hMuX:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRx).ne')
  have hMuY:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRy).ne')
  have hA(v:ℂ)(hv:v∈actualLandedPhases d hd a x):v∈eventualPhaseSet d 0 q:=
    ⟨hv.1,by simpa using periodic_anchor_forces_every_landing_phase hd ha.1 hPx hMuX hq0 hu hv.1 hLu hv.2 hqP⟩
  have hB(v:ℂ)(hv:v∈actualLandedPhases d hd b y):v∈eventualPhaseSet d 0 q:=
    ⟨hv.1,by simpa using periodic_anchor_forces_every_landing_phase hd hb.1 hPy hMuY hq0 hu hv.1 hLbu hv.2 hqP⟩
  refine ⟨x,y,q,hq,hPx,hPy,hRx,hRy,u,⟨hu,hLu⟩,hN,hqP,hqM,?_,hA⟩
  ext v
  constructor
  · intro hv
    obtain ⟨z,hzu,hzv⟩:ActualColand d hd b u v:=
      (actual_eventual_lamination_of_indistinguishable hd hq0 huE (hA v hv) ha hb hCut).1 ⟨x,hLu,hv.2⟩
    have he:=tendsto_nhds_unique hzu hLbu
    exact ⟨hv.1,he ▸ hzv⟩
  · intro hv
    obtain ⟨z,hzu,hzv⟩:ActualColand d hd a u v:=
      (actual_eventual_lamination_of_indistinguishable hd hq0 huE (hB v hv) ha hb hCut).2 ⟨y,hLbu,hv.2⟩
    have he:=tendsto_nhds_unique hzu hLu
    exact ⟨hv.1,he ▸ hzv⟩

end GeneralMultibrot.ActualCommonInitialPortrait
