/-
Actual all-degree satellite-type periodic portrait transitivity. The
actual characteristic-neighbor transfer plus exact cyclic adjacency
covers every landed phase. The two-phase case uses the given strict
ray/point period difference; no abstract orbit portrait theorem is
assumed.
-/
module
public import GeneralMultibrot.ActualCharacteristicAdjacentTransfer
public import GeneralMultibrot.CyclicAdjacentTransitivity

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.CyclicAdjacentTransitivity
open GeneralMultibrot.ActualCharacteristicAdjacentTransfer GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ExpandingLiftFiniteFibers
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
namespace GeneralMultibrot.ActualSatellitePortraitTransitive
set_option maxHeartbeats 2200000

/-- An actual angular lattice also has the preceding consecutive gap,
by reflecting the real angular lift order. -/
theorem previousGap_exists_lattice {Θ:Set ℝ} {den:ℝ} (hden:0<den)
    (hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ) (hLattice:∀x∈Θ,∃k:ℤ,x=(k:ℝ)/den)
    {a:ℝ} (ha:a∈Θ) : ∃ b:ℝ,NextGap Θ b a := by
  let Θ':Set ℝ:={z| -z∈Θ}
  have hS:∀x∈Θ',∀k:ℤ,x+k∈Θ' := by
    intro x hx k
    change -(x+(k:ℝ))∈Θ
    have he:-(x+(k:ℝ))=(-x)+(-k:ℤ) := by push_cast;ring
    rw [he];exact hShift (-x) hx (-k)
  have hLat:∀x∈Θ',∃k:ℤ,x=(k:ℝ)/den := by
    intro x hx
    obtain ⟨k,hk⟩:=hLattice (-x) hx
    refine ⟨-k,?_⟩
    push_cast;rw [neg_div];linarith
  have ha':-a∈Θ' := by change -(-a)∈Θ;simpa using ha
  obtain ⟨b,hb⟩:=nextGap_exists_lattice hden hS hLat ha'
  refine ⟨-b,⟨hb.2.1,ha,by linarith [hb.2.2.1],by linarith [hb.2.2.2.1],?_⟩⟩
  intro z hz hzI
  exact hb.2.2.2.2 (-z) (by change -(-z)∈Θ;simpa using hz) ⟨by linarith [hzI.2],by linarith [hzI.1]⟩

/-- Complete satellite portrait phase orbit at a true characteristic
point, from physical sector and exact absolute/relative phase period.
The characteristic ray is an anchor for all actual rays, not merely a
selected finite subportrait. -/
theorem actual_satellite_characteristic_transitive {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:ExactPeriodicPoint d c x p)
    (hμ:cycleMultiplier d c x p≠0) {A B:ℝ}
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x) (hAB:A<B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k)
    (hcU:c∈gapSector hd c x A B)
    (hMin:∀i:ℕ,∀s t:ℝ,s∈landingAngles d hd c (orbitPoint d c x i)→
      t∈landingAngles d hd c (orbitPoint d c x i)→s<t→t<s+1→B-A≤t-s)
    (hEx:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),s∉Ioo A B)
    (hAvoid:∀i:ℕ,∀s∈landingAngles d hd c (orbitPoint d c x i),
      Disjoint (actualClosedRay hd c s (orbitPoint d c x i)) (gapSector hd c x A B)) :
    ∀v∈landingAngles d hd c x,∃r:ℕ,phaseAngle v=(phaseAngle A)^(d^(p*r)) := by
  let Θ:=landingAngles d hd c x
  let D:=d^p
  have hD:1<D := one_lt_pow₀ (by omega:1<d) hp.1.ne'
  have hDp:0<D := by omega
  have hq0:0<q := by omega
  have hFix:orbitPoint d c x p=x := hp.periodic.2
  have hI:NextGap Θ A B := ⟨hA,hB,hAB,hB1.le,fun z hz=>hEx 0 z hz⟩
  have hdδ:0<B-A := sub_pos.mpr hAB
  have hMinGap:∀s t,NextGap Θ s t→B-A≤t-s := by
    intro s t hG
    by_cases hh:t<s+1
    · exact hMin 0 s t hG.1 hG.2.1 hG.2.2.1 hh
    · have he:=le_antisymm hG.2.2.2.1 (le_of_not_gt hh)
      linarith
  obtain ⟨H,hH,hMono,hAdd⟩:=exists_actual_order_lift hd hc hFix hμ
  have hMap:MapsTo H Θ Θ := fun t ht=>(hH t ht).1
  have hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ := fun _ hx k=>landingAngles_add_int hx k
  have hCong:∀t∈Θ,∃k:ℤ,H t=(D:ℝ)*t+k := by
    intro t ht
    simpa only [D,Nat.cast_pow] using (hH t ht).2
  have hP:phaseAngle (((D^q:ℕ):ℝ)*A)=phaseAngle A := by
    rw [phaseAngle_pow,show D^q=d^(p*q) from (pow_mul d p q).symm,hAP]
  obtain ⟨k,hk⟩:=iterate_phase_congruence hMap hCong q hA
  obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hP
  let K:ℤ:=k+l
  have hAnchor:H^[q] A=A+(K:ℝ) := by
    rw [hk,show (D:ℝ)^q*A=A+l from by exact_mod_cast hl]
    dsimp [K];push_cast;ring
  have hFixLift:∀t∈Θ,H^[q] t=t+(K:ℝ) := fun t ht=>phase_period_transfer_no_presumed_period hD hMap hMono hShift hAdd hCong hA ht hq0 hAnchor
  have hSurj:∀z∈Θ,∃w∈Θ,H w=z := by
    intro z hz
    have hz':z+(-K:ℤ)∈Θ := hShift z hz (-K)
    refine ⟨H^[q-1] (z+(-K:ℤ)),hMap.iterate _ hz',?_⟩
    rw [←Function.iterate_succ_apply' H (q-1) (z+(-K:ℤ)),show (q-1).succ=q by omega,hFixLift _ hz']
    push_cast;ring
  let den:ℝ:=(D:ℝ)^q-1
  have hden:0<den := by dsimp [den];exact sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hD) hq0.ne')
  have hLattice:∀x∈Θ,∃j:ℤ,x=(j:ℝ)/den := by
    intro t ht
    obtain ⟨j,hj⟩ := iterate_phase_congruence hMap hCong q ht
    have he:=hFixLift t ht
    rw [hj] at he
    refine ⟨K-j,(eq_div_iff hden.ne').2 ?_⟩
    dsimp [den];push_cast;linear_combination he
  by_cases hTwo:∀t∈Θ,phaseAngle t=phaseAngle A ∨ phaseAngle t=phaseAngle B
  · have hPA:(phaseAngle A)^(d^p)≠phaseAngle A := by
      intro he
      have hh:=hAM p hp.1 he
      have hlt:p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left (by omega:1<q) hp.1
      exact not_lt_of_ge hh hlt
    have hTA:(D:ℝ)*A∈Θ := by
      have he:=phase_lands_iterate hd hc hA p
      rw [hFix] at he
      simpa only [D,Nat.cast_pow] using he
    have hPB:(phaseAngle A)^(d^p)=phaseAngle B := by
      have hh:=hTwo _ hTA
      rw [phaseAngle_pow] at hh
      exact hh.resolve_left hPA
    intro v hv
    rcases hTwo v hv with he|he
    · exact ⟨0,by simpa using he⟩
    · exact ⟨1,by simpa using he.trans hPB.symm⟩
  · push_neg at hTwo
    obtain ⟨t,ht,htA,htB⟩:=hTwo
    obtain ⟨k',hkA,hk1⟩ := normalize_angle_interval A t
    let T:=t+(k':ℝ)
    have hT:T∈Θ := hShift t ht k'
    have hTA:A<T := by
      apply lt_of_le_of_ne hkA
      intro he
      have hh:phaseAngle t=phaseAngle A := by rw [he];exact (phaseAngle_add_int t k').symm
      exact htA hh
    have hTB:B<T := by
      by_contra! he
      rcases he.eq_or_lt with he|he
      · exact htB ((phaseAngle_add_int t k').symm.trans (congrArg phaseAngle he))
      · exact hI.2.2.2.2 T hT ⟨hTA,he⟩
    obtain ⟨a,hL⟩:=previousGap_exists_lattice hden hShift hLattice hA
    obtain ⟨b,hR⟩:=nextGap_exists_lattice hden hShift hLattice hB
    have hbT:b≤T := by
      by_contra! he
      exact hR.2.2.2.2 T hT ⟨hTB,he⟩
    have hT1:T-1∈Θ := by simpa [sub_eq_add_neg] using hShift T hT (-1:ℤ)
    have haT:T-1≤a := by
      by_contra! he
      exact hL.2.2.2.2 (T-1) hT1 ⟨he,by change T<A+1 at hk1;linarith⟩
    have hOrder:b≤a+1 := by linarith
    obtain ⟨r,hr,hMove⟩:=actual_characteristic_maps_to_neighbor hd hc hp hμ hI hB1 hL hR hOrder hcU hMin hEx hAvoid
    have hPhaseIter (r:ℕ) (s:ℝ) (hs:s∈Θ):phaseAngle (H^[r] s)=(phaseAngle s)^(D^r) := by
      obtain ⟨l,hl⟩ := iterate_phase_congruence hMap hCong r hs
      rw [hl,phaseAngle_add_int,←Nat.cast_pow,phaseAngle_pow]
    have hDpow:D^r=d^(p*r) := (pow_mul d p r).symm
    have hMove':phaseAngle (H^[r] A)=phaseAngle B ∨ phaseAngle (H^[r] B)=phaseAngle A := by
      rcases hMove with h|h
      · exact Or.inr ((hPhaseIter _ _ hB).trans (hDpow.symm ▸ h.2))
      · exact Or.inl ((hPhaseIter _ _ hA).trans (hDpow.symm ▸ h.1))
    intro v hv
    obtain ⟨j,hj⟩:=phase_transitive_of_adjacent_move hMap hMono hShift hAdd hSurj hCong hdδ hMinGap hI hMove' v hv
    refine ⟨j,?_⟩
    rwa [show D^j=d^(p*j) from (pow_mul d p j).symm] at hj

end GeneralMultibrot.ActualSatellitePortraitTransitive
