/-
Private general-degree Multibrot AL5.2/S4. Exact ray-pair count
on a genuine marked inverse component equals the LOCAL regular
physical mark fiber count times the true target portrait size.
There is no absolute-period/global-degree factor. Every target
actual phase has a unique inverse at each chosen physical mark,
because its local iterate is regular. This exact product counts
all genuine landed rays, including strictly preperiodic marks.
-/
module
public import GeneralMultibrot.ActualFineIslandMarkCensus
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualLandingPhasePeriod
public import GeneralMultibrot.ActualExactPreimageRayPhase
public import GeneralMultibrot.ActualSatelliteAllPhaseCard

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualFineLocalRayCount
set_option maxHeartbeats 2200000

/-- Exact complete physical ray-pair equivalence, not a
global preimage count. The first factor is the selected
physical mark itself, the second its image ray phase. -/
theorem actual_regular_inverse_ray_pairs_equiv {d t p:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {M:Set ℂ}(hM:∀z∈M,((criticalIter d c)^[t]) z=y):
    ∃E:actualRayLandingPairs hd c M≃M×phases d hd c y,
      ∀v:actualRayLandingPairs hd c M,((E v).1:ℂ)=v.1.2∧((E v).2:ℂ)=v.1.1^(d^t):=by
  let L:=actualRayLandingPairs hd c M
  let V:=phases d hd c y
  have hReg(z:ℂ)(hz:z∈M):cycleMultiplier d c z t≠0:=by
    have hF:orbitPoint d c z t=y:=hM z hz
    have hper:orbitPoint d c (orbitPoint d c z t) p=orbitPoint d c z t:=by rw [hF];exact hy.periodic.2
    have hm:=preperiodic_orbit_misses_critical hc hy.1 hper
    intro h
    obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd _ _ _).1 h
    exact hm i he
  let f:L→M×V:=fun v=>
    ⟨⟨v.1.2,v.2.2.1⟩,⟨v.1.1^(d^t),by
      refine ⟨by simp [norm_pow,v.2.1],?_⟩
      have h:=image_ray_lands hd (globalChart d hd) hc.1 v.2.1 t v.2.2.2
      rwa [show orbitPoint d c v.1.2 t=y from hM _ v.2.2.1] at h⟩⟩
  have hI:Injective f:=by
    intro v w he
    have hp:v.1.2=w.1.2:=congrArg (fun z:M×V=>(z.1:ℂ)) he
    have hu:v.1.1^(d^t)=w.1.1^(d^t):=congrArg (fun z:M×V=>(z.2:ℂ)) he
    have hwL:Tendsto (rayPt (fun (v:ℂ × ℂ)=>globalChi d hd v.1 v.2) c w.1.1) (𝓝[>] 0) (𝓝 v.1.2):=by rw [hp];exact w.2.2.2
    exact Subtype.ext (Prod.ext (landing_power_injective hd (globalChart d hd) hc.1 (hReg _ v.2.2.1)
      v.2.1 w.2.1 v.2.2.2 hwL hu) hp)
  have hS:Surjective f:=by
    intro v
    obtain ⟨a,ha⟩:=exists_real_angle v.2.2.1
    have hl:a∈landingAngles d hd c y:=by
      change Tendsto (rayPt (fun(w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c (phaseAngle a)) (𝓝[>] 0) (𝓝 y)
      rw [ha];exact v.2.2.2
    obtain ⟨b,hb,hba⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hl (show orbitPoint d c v.1.1 t=y from hM _ v.1.2)
    refine ⟨⟨(phaseAngle b,v.1.1),norm_phaseAngle b,v.1.2,hb⟩,Prod.ext rfl (Subtype.ext ?_)⟩
    exact hba.trans ha
  exact ⟨Equiv.ofBijective f ⟨hI,hS⟩,fun v=>⟨rfl,rfl⟩⟩

/-- Multiplication by the physical selected mark count only. -/
theorem actual_regular_inverse_ray_pairs_card {d t p:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {M:Set ℂ}(hM:∀z∈M,((criticalIter d c)^[t]) z=y):
    (actualRayLandingPairs hd c M).ncard=M.ncard*(phases d hd c y).ncard:=by
  obtain ⟨E,_⟩:=actual_regular_inverse_ray_pairs_equiv hd hc hy hM
  simp only [←Nat.card_coe_set_eq]
  rw [Nat.card_congr E,Nat.card_prod]

/-- For the genuine p-calendar periodic fine component, the
complete ray pair count is exactly d^s q. Both the local
d^s mark fiber and the complete actual q-portrait are derived
from the physical Phase A state, no absolute period factor.
-/
theorem actual_state_periodic_fine_ray_pair_card {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)(N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(s:ℕ)(i:Fin p){x:ℂ}(hx:x∈actualFlower Lnew i):
    let K:=actualFlower Lnew i
    let a:=(criticalIter d c)^[i.val] N.y
    let C:=connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'K) x
    let M:={z∈C|((criticalIter d c)^[s*p]) z=a}
    (actualRayLandingPairs hd c M).ncard=d^s*q:=by
  classical
  let K:=actualFlower Lnew i
  let a:=(criticalIter d c)^[i.val] N.y
  let C:=connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'K) x
  let M:={z∈C|((criticalIter d c)^[s*p]) z=a}
  obtain ⟨hPer,_⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  have hCount:=actual_satellite_orbit_phase_count hd hq hc.1 hPer (hc.2.1 _ _ hPer.periodic)
    N.gap.1 N.gap.2.1 (phaseAngle_ne_of_strict_turn N.gap.2.2.1 N.gapWidth) N.phaseFixed N.phaseMinimal i.val
  have hQ:(phases d hd c a).ncard=q:=by
    rw [←Nat.card_coe_set_eq]
    exact hCount
  have hM:M.ncard=d^s:=actual_state_periodic_fine_island_degree hd hq hc hy hH Lold Lnew O G S N hSub s i hx
  have hC:=actual_regular_inverse_ray_pairs_card (t:=s*p) hd hc (exact_periodic_shift hPer i.val)
    (M:=M) (fun z hz=>hz.2)
  change (actualRayLandingPairs hd c M).ncard=M.ncard*(phases d hd c a).ncard at hC
  rw [hM,hQ] at hC
  exact hC

end GeneralMultibrot.ActualFineLocalRayCount
