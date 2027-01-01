/-
Exact physical phase injection for a genuine satellite orbit, assuming
only a contiguous-fiber property of the actual intrinsic phase limit
map and nonconstancy. Full physical cardinal q and common exact return
period ensure transitivity from every physical phase.
-/
module
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
public import GeneralMultibrot.CyclicContiguousFiberInjectivity

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.CyclicContiguousFiberInjectivity GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ExpandingLiftFiniteFibers
noncomputable section
namespace GeneralMultibrot.ActualSatellitePhaseMapInjective
set_option maxHeartbeats 2100000

/-- A complete real phase orbit generated from any actual ray of exact
absolute period p*q exhausts an actual satellite portrait of verified
cardinal q. Thus every pair of actual landing phases is connected by
a return-phase power. -/
theorem return_phase_reaches_all_from_card {d p q:ℕ} (hd:2≤d) (hq:0<q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:PeriodicPointOfPeriod d c x p)
    (hCard:Nat.card (actualLandedPhases d hd c x)=q)
    (hPer:∀s∈landingAngles d hd c x,
      (phaseAngle s)^(d^(p*q))=phaseAngle s ∧
      ∀k,0<k→(phaseAngle s)^(d^k)=phaseAngle s→p*q≤k) :
    ∀s∈landingAngles d hd c x,∀t∈landingAngles d hd c x,
      ∃r:ℕ,phaseAngle t=(phaseAngle s)^(d^(p*r)) := by
  classical
  let Θ:=actualLandedPhases d hd c x
  let D:=d^p
  let g:ℂ→ℂ:=fun z=>z^D
  intro s hs t ht
  let u:=phaseAngle s
  have hPre:IsPeriodicPt g q u := by
    change (fun z:ℂ=>z^D)^[q] u=u
    rw [iterate_phase_power,show D^q=d^(p*q) from (pow_mul d p q).symm]
    exact (hPer s hs).1
  have hMin:Function.minimalPeriod g u=q := by
    have hpos:=hPre.minimalPeriod_pos hq
    refine le_antisymm (Nat.le_of_dvd hq hPre.minimalPeriod_dvd) ?_
    have he:=Function.iterate_minimalPeriod (f:=g) (x:=u)
    simp only [g,iterate_phase_power] at he
    have hh:=(hPer s hs).2 (p*Function.minimalPeriod g u) (Nat.mul_pos hp.1 hpos) (by rw [pow_mul]; exact he)
    exact (Nat.mul_le_mul_left_iff hp.1).1 hh
  have hAll:∀j:ℕ,g^[j] u∈Θ := by
    intro j
    have he:=phase_lands_iterate hd hc hs (p*j)
    have hIt:orbitPoint d c x (p*j)=x := (show IsPeriodicPt (criticalIter d c) p x from hp.2).mul_const j
    rw [hIt] at he
    have hE:phaseAngle ((d:ℝ)^(p*j)*s)=g^[j] u := by
      rw [show (d:ℝ)^(p*j)=((d^(p*j):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      simp only [g,iterate_phase_power]
      rw [←pow_mul]
    refine ⟨?_,?_⟩
    · rw [←hE];exact norm_phaseAngle _
    · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (g^[j] u)) (𝓝[>] 0) (𝓝 x)
      rw [←hE];exact he
  let P:Fin q→Θ:=fun j=>⟨g^[j.val] u,hAll j.val⟩
  have hInj:Injective P := by
    intro i j hij
    have he:g^[i.val] u=g^[j.val] u := congrArg Subtype.val hij
    have hh:Set.InjOn (fun k:ℕ=>g^[k] u) (Iio (Function.minimalPeriod g u)) := Function.iterate_injOn_Iio_minimalPeriod
    rw [hMin] at hh
    exact Fin.ext (hh i.isLt j.isLt he)
  letI : Finite Θ := Nat.finite_of_card_ne_zero (by change Nat.card (actualLandedPhases d hd c x)≠0;rw [hCard];omega)
  letI : Fintype Θ := Fintype.ofFinite Θ
  let E:Fin q ≃ Θ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card]
    exact hCard.symm)
  have hS:=Finite.surjective_of_injective (E.symm.injective.comp hInj)
  let v:Θ:=⟨phaseAngle t,norm_phaseAngle t,ht⟩
  obtain ⟨j,hj⟩:=hS (E.symm v)
  have he:P j=v := E.symm.injective hj
  refine ⟨j.val,?_⟩
  have he':g^[j.val] u=phaseAngle t := congrArg Subtype.val he
  rw [show g^[j.val] u=u^(D^j.val) from iterate_phase_power D j.val u,show D^j.val=d^(p*j.val) from (pow_mul d p j.val).symm] at he'
  exact he'.symm

/-- Injectivity of a phase map arising from a genuine satellite orbit,
when the actual contiguous-fiber criterion and nonconstancy hold.
Both full cardinality and nontrivial return-orbit transitivity are
derived from actual ray geometry, not assumed as combinatorial inputs. -/
theorem actual_satellite_contiguous_phase_map_injective {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c x p)
    (hμ:1<‖cycleMultiplier d c x p‖) {A B:ℝ}
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x) (hAB:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {H:ℂ→ℂ}
    (hEq:∀u∈actualLandedPhases d hd c x,H (u^(d^p))=(H u)^d)
    (hContig:∀s∈landingAngles d hd c x,∀t∈landingAngles d hd c x,s<t→t<s+1→H (phaseAngle s)=H (phaseAngle t)→
      (∀z∈landingAngles d hd c x,z∈Ioo s t→H (phaseAngle z)=H (phaseAngle s)) ∨
      (∀z∈landingAngles d hd c x,z∈Ioo t (s+1)→H (phaseAngle z)=H (phaseAngle s)))
    (hNonconst:∃u∈actualLandedPhases d hd c x,∃v∈actualLandedPhases d hd c x,H u≠H v) :
    InjOn H (actualLandedPhases d hd c x) := by
  let Θ:=landingAngles d hd c x
  let D:=d^p
  let n:=p*q
  have hn:0<n := Nat.mul_pos hp.1 (by omega)
  have hq0:0<q := by omega
  have hμ0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')
  have hD:1<D := one_lt_pow₀ (by omega:1<d) hp.1.ne'
  have hFix:orbitPoint d c x p=x := hp.periodic.2
  have hCard:Nat.card (actualLandedPhases d hd c x)=q :=
    actual_satellite_orbit_phase_count hd hq hc hp hμ hA hB hAB hAP hAM 0
  have hPer:∀t∈Θ,(phaseAngle t)^(d^n)=phaseAngle t ∧ ∀k,0<k→(phaseAngle t)^(d^k)=phaseAngle t→n≤k := by
    intro t ht
    exact actual_orbit_angle_exact_period hd hc hp hμ0 hn hA hAP hAM 0 ht
  have hReach:=return_phase_reaches_all_from_card hd hq0 hc hp.periodic hCard hPer
  obtain ⟨G,hG,hMono,hAdd⟩ := exists_actual_order_lift hd hc hFix hμ0
  have hMap:MapsTo G Θ Θ := fun t ht=>(hG t ht).1
  have hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ := fun _ hx k=>landingAngles_add_int hx k
  have hCong:∀t∈Θ,∃k:ℤ,G t=(D:ℝ)*t+k := by intro t ht;simpa only [D,Nat.cast_pow] using (hG t ht).2
  have hP:phaseAngle (((D^q:ℕ):ℝ)*A)=phaseAngle A := by
    rw [phaseAngle_pow,show D^q=d^(p*q) from (pow_mul d p q).symm,hAP]
  obtain ⟨k,hk⟩:=iterate_phase_congruence hMap hCong q hA
  obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hP
  let K:ℤ:=k+l
  have hAnchor:G^[q] A=A+(K:ℝ) := by
    rw [hk,show (D:ℝ)^q*A=A+l from by exact_mod_cast hl]
    dsimp [K];push_cast;ring
  have hFixLift:∀t∈Θ,G^[q] t=t+(K:ℝ) := fun t ht=>phase_period_transfer_no_presumed_period hD hMap hMono hShift hAdd hCong hA ht hq0 hAnchor
  have hSurj:∀z∈Θ,∃w∈Θ,G w=z := by
    intro z hz
    have hz':z+(-K:ℤ)∈Θ := hShift z hz (-K)
    refine ⟨G^[q-1] (z+(-K:ℤ)),hMap.iterate _ hz',?_⟩
    rw [←Function.iterate_succ_apply' G (q-1) (z+(-K:ℤ)),show (q-1).succ=q by omega,hFixLift _ hz']
    push_cast;ring
  let den:ℝ:=(D:ℝ)^q-1
  have hden:0<den := by dsimp [den];exact sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hD) hq0.ne')
  have hLattice:∀x∈Θ,∃j:ℤ,x=(j:ℝ)/den := by
    intro t ht
    obtain ⟨j,hj⟩:=iterate_phase_congruence hMap hCong q ht
    have he:=hFixLift t ht
    rw [hj] at he
    refine ⟨K-j,(eq_div_iff hden.ne').2 ?_⟩
    dsimp [den];push_cast;linear_combination he
  have hMinGap:∀s t,NextGap Θ s t→1/den≤t-s := by
    intro s t hG
    obtain ⟨i,hi⟩:=hLattice s hG.1
    obtain ⟨j,hj⟩:=hLattice t hG.2.1
    have he:(i:ℝ)<j := by
      have hh:=hG.2.2.1
      rw [hi,hj] at hh
      exact (div_lt_div_iff_of_pos_right hden).1 hh
    have hij:i<j := by exact_mod_cast he
    have hij':(1:ℝ)≤(j:ℝ)-(i:ℝ) := by exact_mod_cast (show (1:ℤ)≤j-i by omega)
    rw [hi,hj,←sub_div]
    exact div_le_div_of_nonneg_right hij' hden.le
  have hOrbit:∀s∈Θ,∀t∈Θ,∃r:ℕ,∃k:ℤ,G^[r] s=t+k := by
    intro s hs t ht
    obtain ⟨r,hr⟩:=hReach s hs t ht
    obtain ⟨k,hk⟩:=iterate_phase_congruence hMap hCong r hs
    refine ⟨r,phaseAngle_eq_iff.1 ?_⟩
    rw [hk,phaseAngle_add_int,←Nat.cast_pow,phaseAngle_pow,show D^r=d^(p*r) from (pow_mul d p r).symm,←hr]
  let φ:ℝ→ℂ:=fun t=>H (phaseAngle t)
  have hPeriodic:∀t∈Θ,∀k:ℤ,φ (t+k)=φ t := by intro t ht k;dsimp [φ];rw [phaseAngle_add_int]
  have hEquiv:∀t∈Θ,φ (G t)=(φ t)^d := by
    intro t ht
    obtain ⟨k,hk⟩:=hCong t ht
    dsimp [φ]
    rw [hk,phaseAngle_add_int,phaseAngle_pow]
    exact hEq _ ⟨norm_phaseAngle t,ht⟩
  have hN:∃s∈Θ,∃t∈Θ,φ s≠φ t := by
    obtain ⟨u,hu,v,hv,hne⟩:=hNonconst
    obtain ⟨s,hs⟩:=exists_real_angle hu.1
    obtain ⟨t,ht⟩:=exists_real_angle hv.1
    have hsL:s∈Θ := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle s)) (𝓝[>] 0) (𝓝 x);rw [hs];exact hu.2
    have htL:t∈Θ := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle t)) (𝓝[>] 0) (𝓝 x);rw [ht];exact hv.2
    exact ⟨s,hsL,t,htL,by dsimp [φ];rwa [hs,ht]⟩
  have hI:=contiguous_semiconjugacy_injective_mod_turn hden (one_div_pos.mpr hden) hShift hLattice hMinGap
    hMap hMono hAdd hSurj hOrbit hPeriodic (g:=fun w:ℂ=>w^d) hEquiv hContig hN
  intro u hu v hv he
  obtain ⟨s,hs⟩:=exists_real_angle hu.1
  obtain ⟨t,ht⟩:=exists_real_angle hv.1
  have hsL:s∈Θ := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle s)) (𝓝[>] 0) (𝓝 x);rw [hs];exact hu.2
  have htL:t∈Θ := by change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle t)) (𝓝[>] 0) (𝓝 x);rw [ht];exact hv.2
  obtain ⟨k,hk⟩:=hI s hsL t htL (by dsimp [φ];rwa [hs,ht])
  rw [←hs,←ht,hk,phaseAngle_add_int]

end GeneralMultibrot.ActualSatellitePhaseMapInjective
