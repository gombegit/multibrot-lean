/- Persistent actual satellite ray orbits on a connected repelling
branch, with no exclusion of other parabolic branches. -/
module
public import GeneralMultibrot.ActualOrderedReturnRayOrbit
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
public import GeneralMultibrot.ActualRepellingPairPersistence
public import GeneralMultibrot.RepellingAccessFinish

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairPersistence GeneralMultibrot.RepellingAccessibility
namespace GeneralMultibrot.ActualPeriodicRayBranchLocus
set_option maxHeartbeats 2500000

/-- The true dynamical period divides the absolute external-ray period. -/
theorem point_period_dvd_phase_period {d n m:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈multibrotSet d) (hb:ExactPeriodicPoint d c b n) {A:ℝ}
    (hA:A∈landingAngles d hd c b) (hAP:(phaseAngle A)^(d^m)=phaseAngle A):
    n∣m := by
  have h:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) m hA
  rw [hAP] at h
  have he:orbitPoint d c b m=b:=tendsto_nhds_unique h hA
  exact hb.2 ▸ (show IsPeriodicPt (criticalIter d c) m b from he).minimalPeriod_dvd

theorem relative_phase_period_pos {d n m:ℕ} (hm:0<m) {u:ℂ}
    (h:u^(d^m)=u) :
    0<Function.minimalPeriod (fun z:ℂ=>z^(d^n)) u:=by
  have hP:IsPeriodicPt (fun z:ℂ=>z^d) m u:=by change (fun z:ℂ=>z^d)^[m] u=u;rw [iterate_phase_power,h]
  have hQ:IsPeriodicPt (fun z:ℂ=>z^(d^n)) m u:=by
    change (fun z:ℂ=>z^(d^n))^[m] u=u
    rw [iterate_phase_power,←pow_mul,Nat.mul_comm]
    have hh:=hP.mul_const n
    change (fun z:ℂ=>z^d)^[m*n] u=u at hh
    rwa [iterate_phase_power] at hh
  exact hQ.minimalPeriod_pos hm

/-- A relative rotation orbit of least period q has absolute phase
period exactly n*q at any true exact-period-n landing point. -/
theorem absolute_phase_of_relative {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hb:ExactPeriodicPoint d c b n) {A:ℝ}
    (hA:A∈landingAngles d hd c b)
    (hQ:Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)=q):
    (phaseAngle A)^(d^(n*q))=phaseAngle A ∧
      ∀m:ℕ,0<m→(phaseAngle A)^(d^m)=phaseAngle A→n*q≤m:=by
  let g:ℂ→ℂ:=fun z=>z^(d^n)
  change Function.minimalPeriod g (phaseAngle A)=q at hQ
  have he:=Function.iterate_minimalPeriod (f:=g) (x:=phaseAngle A)
  rw [hQ] at he
  refine ⟨by simpa only [g,iterate_phase_power,←pow_mul] using he,?_⟩
  intro m hm hmP
  obtain ⟨k,hk⟩:=point_period_dvd_phase_period hd hc hb hA hmP
  have hK:0<k:=by
    by_contra! h
    have hk0:k=0:=by omega
    rw [hk0,mul_zero] at hk
    omega
  have hKP:IsPeriodicPt g k (phaseAngle A):=by
    change (fun z:ℂ=>z^(d^n))^[k] (phaseAngle A)=phaseAngle A
    rw [iterate_phase_power,←pow_mul,←hk]
    exact hmP
  rw [hk]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hK (hQ ▸ hKP.minimalPeriod_dvd))

theorem relative_phase_min_of_absolute {d n q:ℕ} (hn:0<n) (hq:0<q)
    {u:ℂ} (hP:u^(d^(n*q))=u)
    (hMin:∀m:ℕ,0<m→u^(d^m)=u→n*q≤m):
    Function.minimalPeriod (fun z:ℂ=>z^(d^n)) u=q:=by
  let g:ℂ→ℂ:=fun z=>z^(d^n)
  have he:IsPeriodicPt g q u:=by change (fun z:ℂ=>z^(d^n))^[q] u=u;rw [iterate_phase_power,←pow_mul,hP]
  have hpos:=he.minimalPeriod_pos hq
  have hM:=Function.iterate_minimalPeriod (f:=g) (x:=u)
  have hLow:=hMin (n*Function.minimalPeriod g u) (Nat.mul_pos hn hpos)
    (by simpa only [g,iterate_phase_power,←pow_mul] using hM)
  exact le_antisymm (Nat.le_of_dvd hq he.minimalPeriod_dvd) ((Nat.mul_le_mul_left_iff hn).1 hLow)

/-- A complete satellite portrait is one transitive relative orbit.
This is extracted from the checked true all-orbit sector count, not
from a prescribed portrait equivalence. -/
theorem actual_satellite_all_rays_one_orbit {d n q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hb:ExactPeriodicPoint d c b n)
    (hRep:1<‖cycleMultiplier d c b n‖) {A B:ℝ}
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hQ:Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)=q):
    ∃i:ℕ,(phaseAngle B)^(d^(n*i))=phaseAngle A:=by
  have hq0:0<q:=by omega
  obtain ⟨hAP,hAM⟩:=absolute_phase_of_relative hd hq0 hc hb hA hQ
  let g:ℂ→ℂ:=fun z=>z^(d^n)
  let u:=phaseAngle A
  have hD:g u≠u:=by
    intro h
    have he:IsPeriodicPt g 1 u:=h
    have he':Function.minimalPeriod g u≤1:=he.minimalPeriod_le (by omega)
    change Function.minimalPeriod g u=q at hQ
    omega
  let C:ℝ:=(d:ℝ)^n*A
  have hCL:C∈landingAngles d hd c b:=landingAngles_mul hd hc hb.periodic.2 hA
  have hCP:phaseAngle C=g u:=by dsimp only [C];rw [show (d:ℝ)^n=((d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  have hAC:phaseAngle A≠phaseAngle C:=by rw [hCP];exact hD.symm
  have hcard:=actual_satellite_orbit_phase_count hd hq hc hb hRep hA hCL hAC hAP hAM 0
  rw [orbitPoint_zero] at hcard
  have hμ:cycleMultiplier d c b n≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  obtain ⟨hBP,hBM⟩:=actual_orbit_angle_exact_period hd hc hb hμ (Nat.mul_pos hb.1 hq0) hA hAP hAM 0 (by simpa only [orbitPoint_zero] using hB)
  have hBMin:=relative_phase_min_of_absolute hb.1 hq0 hBP hBM
  let Θ:=actualLandedPhases d hd c b
  let v:=phaseAngle B
  have hAll(j:ℕ):g^[j] v∈Θ:=by
    have he:=phase_lands_iterate hd hc hB (n*j)
    have hIt:orbitPoint d c b (n*j)=b:=(show IsPeriodicPt (criticalIter d c) n b from hb.periodic.2).mul_const j
    rw [hIt] at he
    have hE:phaseAngle ((d:ℝ)^(n*j)*B)=g^[j] v:=by
      rw [show (d:ℝ)^(n*j)=((d^(n*j):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      simp only [g,v,iterate_phase_power,←pow_mul]
    refine ⟨by rw [←hE];exact norm_phaseAngle _,?_⟩
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (g^[j] v)) (𝓝[>] 0) (𝓝 b)
    rw [←hE]
    exact he
  let e:Fin q→Θ:=fun i=>⟨g^[i.val] v,hAll i.val⟩
  have hInj:Injective e:=by
    intro i j hij
    have he:g^[i.val] v=g^[j.val] v:=congrArg Subtype.val hij
    have hI:Set.InjOn (fun k:ℕ=>g^[k] v) (Iio (Function.minimalPeriod g v)):=Function.iterate_injOn_Iio_minimalPeriod
    change Function.minimalPeriod g v=q at hBMin
    rw [hBMin] at hI
    exact Fin.ext (hI i.isLt j.isLt he)
  letI:Finite Θ:=Nat.finite_of_card_ne_zero (by change Nat.card (actualLandedPhases d hd c b)≠0;rw [hcard];omega)
  have hS:Surjective e:=((Nat.bijective_iff_injective_and_card e).2 ⟨hInj,by
    change Nat.card (Fin q)=Nat.card (actualLandedPhases d hd c b)
    rw [hcard]
    simp⟩).2
  obtain ⟨i,hi⟩:=hS ⟨phaseAngle A,norm_phaseAngle A,hA⟩
  refine ⟨i.val,?_⟩
  have hh:g^[i.val] v=phaseAngle A:=congrArg Subtype.val hi
  simpa only [g,v,iterate_phase_power,←pow_mul] using hh

/-- A genuine periodic landed ray persists along a nearby continuous
periodic branch of any positive repelling return. -/
theorem actual_ray_lands_near_branch {d n m:ℕ} (hd:2≤d) (hm:0<m)
    {a:ℂ} (ha:a∈multibrotSet d) {x:ℂ→ℂ} (hX:ContinuousAt x a)
    (hE:ExactPeriodicPoint d a (x a) n) (hRep:1<‖cycleMultiplier d a (x a) n‖)
    (hFix:∀ᶠ c in 𝓝 a,orbitPoint d c (x c) n=x c)
    {A:ℝ} (hA:A∈landingAngles d hd a (x a)) (hAP:(phaseAngle A)^(d^m)=phaseAngle A):
    ∀ᶠ c in 𝓝 a,c∈multibrotSet d→A∈landingAngles d hd c (x c):=by
  obtain ⟨k,rfl⟩:=point_period_dvd_phase_period hd ha hE hA hAP
  have hk:0<k:=by
    by_contra! h
    have hk0:k=0:=by omega
    rw [hk0,mul_zero] at hm
    omega
  have hFm:∀ᶠ c in 𝓝 a,orbitPoint d c (x c) (n*k)=x c:=hFix.mono fun c hc=>
    (show IsPeriodicPt (criticalIter d c) n (x c) from hc).mul_const k
  have hF:orbitPoint d a (x a) (n*k)=x a:=
    (show IsPeriodicPt (criticalIter d a) n (x a) from hE.periodic.2).mul_const k
  have hR:1<‖cycleMultiplier d a (x a) (n*k)‖:=by
    rw [cycleMultiplier_period_mul hE.periodic,norm_pow]
    exact one_lt_pow₀ hRep hk.ne'
  have h:=eventually_unbroken_ray_lands_on_repelling_branch hd ha (norm_phaseAngle A) hm hAP hF hR hA hX rfl hFm
  filter_upwards [h] with c hc hcM
  have he:=hc.2
  classical
  have hEq:actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) (n*k)=
      rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A):=by
    funext t
    rw [actualPeriodicRay,dite_eq_left hcM]
  rw [hEq] at he
  exact he

/-- A genuine satellite-period ray remains landed at the same
repelling periodic branch through any preconnected set of actual
connectedness parameters. Other orbits can be parabolic. -/
theorem actual_lands_const_on_branch {d n q:ℕ} (hd:2≤d) (hq:2≤q)
    {K:Set ℂ} (hK:IsPreconnected K) (hKM:K⊆multibrotSet d) {x:ℂ→ℂ}
    (hX:∀c∈K,ContinuousAt x c)
    (hE:∀c∈K,ExactPeriodicPoint d c (x c) n)
    (hRep:∀c∈K,1<‖cycleMultiplier d c (x c) n‖)
    (hFix:∀c∈K,∀ᶠ t in 𝓝 c,orbitPoint d t (x t) n=x t)
    {a:ℂ} (ha:a∈K) {A:ℝ} (hA:A∈landingAngles d hd a (x a))
    (hQ:Function.minimalPeriod (fun z:ℂ=>z^(d^n)) (phaseAngle A)=q):
    ∀c∈K,A∈landingAngles d hd c (x c):=by
  obtain ⟨hAP,hAM⟩:=absolute_phase_of_relative hd (by omega:0<q) (hKM ha) (hE a ha) hA hQ
  have hn:0<n:=(hE a ha).1
  intro c hc
  refine (hK.induction₂ (fun a b=>A∈landingAngles d hd a (x a)↔A∈landingAngles d hd b (x b))
    (fun a ha=>?_) (fun _ _ _ _ _ _ h h'=>h.trans h') (fun _ _ _ _ h=>h.symm) ha hc).1 hA
  by_cases haL:A∈landingAngles d hd a (x a)
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (actual_ray_lands_near_branch hd (Nat.mul_pos hn (by omega)) (hKM ha) (hX a ha) (hE a ha) (hRep a ha) (hFix a ha) haL hAP)]
      with b hb hb'
    exact ⟨fun _=>hb' (hKM hb),fun _=>haL⟩
  · obtain ⟨u,hu,⟨m,hm,hP⟩,huL⟩:=repelling_periodic_ray_accessible hd hn (globalChart d hd) (hKM ha) (hE a ha).periodic.2 (hRep a ha)
    obtain ⟨B,hB⟩:=exists_real_angle hu
    have hBL:B∈landingAngles d hd a (x a):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle B)) (𝓝[>] 0) (𝓝 (x a))
      rwa [hB]
    have hBP:(phaseAngle B)^(d^m)=phaseAngle B:=by rwa [hB]
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
      (actual_ray_lands_near_branch hd hm (hKM ha) (hX a ha) (hE a ha) (hRep a ha) (hFix a ha) hBL hBP)]
      with b hb hb'
    refine ⟨fun h=>False.elim (haL h),fun h=>?_⟩
    obtain ⟨i,hi⟩:=actual_satellite_all_rays_one_orbit hd hq (hKM hb) (hE b hb) (hRep b hb) h (hb' (hKM hb)) hQ
    have hL:=phase_lands_iterate hd (hKM ha) hBL (n*i)
    have hIt:orbitPoint d a (x a) (n*i)=x a:=(show IsPeriodicPt (criticalIter d a) n (x a) from (hE a ha).periodic.2).mul_const i
    rw [hIt] at hL
    have hPhase:phaseAngle ((d:ℝ)^(n*i)*B)=phaseAngle A:=by
      rw [show (d:ℝ)^(n*i)=((d^(n*i):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hi]
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((d:ℝ)^(n*i)*B))) (𝓝[>] 0) (𝓝 (x a)) at hL
    rw [hPhase] at hL
    exact False.elim (haL hL)

end GeneralMultibrot.ActualPeriodicRayBranchLocus
