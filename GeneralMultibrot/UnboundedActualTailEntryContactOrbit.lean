/- Actual physical satellite center contact portrait transitivity; the
fan shift is verified from the true marked attachment. -/
module
public import GeneralMultibrot.UnboundedActualEntryContactOrbit
public import GeneralMultibrot.UnboundedActualTailShortenSetup
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualEntryContactOrbit
open ActualMotionQuasisymmetry UnboundedActualDelayChain UnboundedActualTailDelay
open UnboundedActualCenterPortraitRotation ActualSatelliteNoSecondChildLimit
open ActualDynamicalRayOrder ActualRayReturnOrder ActualCoLandingPeriod
open ActualPeriodicRayBranchLocus ActualShortestPortraitSector UnbrokenPeriodicProfile
open CenterContactDynamics CenterContactClassification CenterContactUniqueness
open ParameterRaysCore ActualDynamicalBoettcher
set_option maxHeartbeats 2300000

/-- The selected periodic ray of any physical contact phase is a
bounded-depth pullback of the actual critical-value cap ray. -/
theorem actual_tail_contact_ray_shift {d Q p₀ n:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {c₀ c:ℂ}(hCh:Tail d Q p₀ c₀ n c)(hNon:p₀<n)(hn:2≤n)(hCon:(phaseContacts d c n 0).Nonempty)
    {x y:ℂ}(hx:x∈phaseContacts d c n 1)
    {j:ℕ}(hj:j<n)(hy:y∈phaseContacts d c n j)
    {α θ:ℝ}(hα:α∈landingAngles d hd c x)(hθ:θ∈landingAngles d hd c y)
    (hAP:(phaseAngle α)^(d^n)=phaseAngle α)
    (hTP:(phaseAngle θ)^(d^n)=phaseAngle θ):
    ∃ m<n,orbitPoint d c y m=x∧∃ l:ℤ,(d:ℝ)^m*θ=α+l:=by
  obtain ⟨p,k,a,he,hPre,hL,hK⟩:=hCh.last_link hNon
  subst n
  obtain ⟨q₀,g,hg,hgN,hgDiv,hRep,hContacts,_⟩:=actual_center_contact_classification hd hL.hb hCon
  have hxEq:x=orbitPoint d c q₀ 1:=by rw [hContacts] at hx;exact hx
  have hyEq:y=orbitPoint d c q₀ j:=by rw [hContacts] at hy;exact hy
  have hN:PeriodicPointOfPeriod d c q₀ (p*k):=⟨hL.hb.1,by
    obtain ⟨u,hu⟩:=hgDiv
    rw [hu]
    exact (show IsPeriodicPt (criticalIter d c) g q₀ from hg.periodic.2).mul_const u⟩
  let t:=p*k+1-j
  have htx:orbitPoint d c y t=x:=by
    rw [hyEq,hxEq,←orbitPoint_add,show t+j=p*k+1 by dsimp [t];omega]
    rw [orbitPoint_mod_period hN,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:1<p*k)]
  let β:ℝ:=(d:ℝ)^t*θ
  have hβ:β∈landingAngles d hd c x:=htx ▸ phase_lands_iterate hd hL.hb.mem_multibrotSet hθ t
  obtain ⟨⟨m,hm⟩,_⟩:=actual_link_contact_transitive hd E hE hL hx hα hβ hAP
  have hβPh:phaseAngle β=(phaseAngle θ)^(d^t):=by unfold β;rw [←Nat.cast_pow,phaseAngle_pow]
  rw [hβPh,←pow_mul,←pow_add] at hm
  let u:ℕ:=(t+p*m)%(p*k)
  have hu:u<p*k:=Nat.mod_lt _ hL.hb.1
  have hPhase:(phaseAngle θ)^(d^u)=phaseAngle α:=by
    rw [periodic_phase_mod hd hTP (t+p*m)] at hm
    exact hm
  have hθeq:phaseAngle ((d:ℝ)^u*θ)=phaseAngle α:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hPhase
  have hLand:=phase_lands_iterate hd hL.hb.mem_multibrotSet hθ u
  change Tendsto (DynamicalRays.rayPt (fun z=>ActualDynamicalBoettcher.globalChi d hd z.1 z.2) c (phaseAngle ((d:ℝ)^u*θ))) (𝓝[>]0) (𝓝 (orbitPoint d c y u)) at hLand
  rw [hθeq] at hLand
  exact ⟨u,hu,tendsto_nhds_unique hLand hα,phaseAngle_eq_iff.1 hθeq⟩

end GeneralMultibrot.UnboundedActualEntryContactOrbit
