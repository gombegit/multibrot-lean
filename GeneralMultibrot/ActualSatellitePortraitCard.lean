/-
Exact satellite ray count q from actual complete portrait
transitivity and the exact absolute ray period p*q. The full set of
landed phases is equivalent to Fin q, not just a selected q-cycle.
-/
module
public import GeneralMultibrot.ActualSatellitePortraitTransitive

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatellitePortraitTransitive GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCFreeGapPullback
noncomputable section
namespace GeneralMultibrot.ActualSatellitePortraitCard
set_option maxHeartbeats 1800000

def actualLandedPhases (d:ℕ) (hd:2≤d) (c x:ℂ) : Set ℂ :=
  {u:ℂ|‖u‖=1 ∧ Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 x)}

/-- Exact orbit-card consequence of actual satellite transitivity. -/
theorem actual_satellite_phase_count_of_complete_orbit {d p q:ℕ} (hd:2≤d) (hq:0<q)
    {c x:ℂ} (hc:c∈multibrotSet d) (hp:PeriodicPointOfPeriod d c x p) {A:ℝ}
    (hA:A∈landingAngles d hd c x) (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k)
    (hTr:∀v∈landingAngles d hd c x,∃r:ℕ,phaseAngle v=(phaseAngle A)^(d^(p*r))) :
    Nat.card (actualLandedPhases d hd c x)=q := by
  let Θ:=actualLandedPhases d hd c x
  let D:=d^p
  let g:ℂ→ℂ:=fun z=>z^D
  let u:=phaseAngle A
  have hPre:IsPeriodicPt g q u := by
    change (fun z:ℂ=>z^D)^[q] u=u
    rw [iterate_phase_power,show D^q=d^(p*q) from (pow_mul d p q).symm]
    exact hAP
  have hMin:Function.minimalPeriod g u=q := by
    have hpos:=hPre.minimalPeriod_pos hq
    refine le_antisymm (Nat.le_of_dvd hq hPre.minimalPeriod_dvd) ?_
    have he:=Function.iterate_minimalPeriod (f:=g) (x:=u)
    simp only [g,iterate_phase_power] at he
    have hh:=hAM (p*Function.minimalPeriod g u) (Nat.mul_pos hp.1 hpos) (by
      rw [pow_mul]
      exact he)
    exact (Nat.mul_le_mul_left_iff hp.1).1 hh
  have hAll:∀j:ℕ,g^[j] u∈Θ := by
    intro j
    have he:=phase_lands_iterate hd hc hA (p*j)
    have hIt:orbitPoint d c x (p*j)=x := (show IsPeriodicPt (criticalIter d c) p x from hp.2).mul_const j
    rw [hIt] at he
    have hE:phaseAngle ((d:ℝ)^(p*j)*A)=g^[j] u := by
      rw [show (d:ℝ)^(p*j)=((d^(p*j):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
      simp only [g,iterate_phase_power]
      rw [←pow_mul]
    refine ⟨?_,?_⟩
    · rw [←hE];exact norm_phaseAngle _
    · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (g^[j] u)) (𝓝[>] 0) (𝓝 x)
      rw [←hE]
      exact he
  let P:Fin q→Θ:=fun j=>⟨g^[j.val] u,hAll j.val⟩
  have hInj:Injective P := by
    intro i j hij
    have he:g^[i.val] u=g^[j.val] u := congrArg Subtype.val hij
    have hh : Set.InjOn (fun k:ℕ=>g^[k] u) (Iio (Function.minimalPeriod g u)) := Function.iterate_injOn_Iio_minimalPeriod
    rw [hMin] at hh
    exact Fin.ext (hh i.isLt j.isLt he)
  have hSurj:Surjective P := by
    intro v
    obtain ⟨B,hB⟩:=exists_real_angle v.2.1
    have hBL:B∈landingAngles d hd c x := by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle B)) (𝓝[>] 0) (𝓝 x)
      rw [hB];exact v.2.2
    obtain ⟨r,hr⟩:=hTr B hBL
    refine ⟨⟨r%q,Nat.mod_lt _ hq⟩,Subtype.ext ?_⟩
    change g^[r%q] u=(v:ℂ)
    rw [hPre.iterate_mod_apply]
    simp only [g,iterate_phase_power]
    rw [show D^r=d^(p*r) from (pow_mul d p r).symm,←hr,hB]
  have hCard:=Nat.card_congr (Equiv.ofBijective P ⟨hInj,hSurj⟩)
  simpa using hCard.symm

/-- Exact q actual landed rays at every genuine marked satellite
characteristic point, from the actual verified physical-sector inputs. -/
theorem actual_satellite_characteristic_phase_count {d p q:ℕ} (hd:2≤d) (hq:2≤q)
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
    Nat.card (actualLandedPhases d hd c x)=q :=
  actual_satellite_phase_count_of_complete_orbit hd (by omega:0<q) hc hp.periodic hA hAP hAM
    (actual_satellite_characteristic_transitive hd hq hc hp hμ hA hB hAB hB1 hAP hAM hcU hMin hEx hAvoid)

end GeneralMultibrot.ActualSatellitePortraitCard
