/- Actual physical satellite center contact portrait transitivity; the
fan shift is verified from the true marked attachment. -/
module
public import GeneralMultibrot.ActualFrameFromPhysicalLink
public import GeneralMultibrot.ActualPeriodicRayBranchLocus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualEntryContactOrbit
open ActualMotionQuasisymmetry UnboundedActualDelayChain
open UnboundedActualCenterPortraitRotation ActualSatelliteNoSecondChildLimit
open ActualDynamicalRayOrder ActualRayReturnOrder ActualCoLandingPeriod
open ActualPeriodicRayBranchLocus ActualShortestPortraitSector UnbrokenPeriodicProfile
open CenterContactDynamics CenterContactClassification CenterContactUniqueness
open ParameterRaysCore ActualDynamicalBoettcher
set_option maxHeartbeats 2300000

lemma angle_fan_shift_phase {d p ν:ℕ}{θ:ℤ→ℝ}
    (hShift:∀j,∃ l:ℤ,(d:ℝ)^p*θ j=θ (j+ν)+l)(j:ℤ):
    (phaseAngle (θ j))^(d^p)=phaseAngle (θ (j+ν)):=by
  obtain ⟨l,hl⟩:=hShift j
  rw [←phaseAngle_pow,Nat.cast_pow,hl,phaseAngle_add_int]

lemma angle_fan_iter_phase {d p ν:ℕ}{θ:ℤ→ℝ}
    (hShift:∀j,∃ l:ℤ,(d:ℝ)^p*θ j=θ (j+ν)+l)(j:ℤ)(m:ℕ):
    (phaseAngle (θ j))^(d^(p*m))=phaseAngle (θ (j+(m:ℤ)*ν)):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [Nat.mul_succ,pow_add,pow_mul,ih,angle_fan_shift_phase hShift]
    congr 2
    push_cast;ring

lemma angle_fan_period_phase {k:ℕ}{θ:ℤ→ℝ}(hPer:∀j,θ (j+k)=θ j+1)(j:ℤ)(m:ℕ):
    phaseAngle (θ (j+(m:ℤ)*k))=phaseAngle (θ j):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show j+((m+1:ℕ):ℤ)*(k:ℤ)=(j+(m:ℤ)*k)+k by push_cast;ring,hPer,←Int.cast_one,phaseAngle_add_int,ih]

/-- At the actual critical-value contact of a satellite link, all
periodic ray angles lie in one transitive relative orbit. -/
theorem actual_link_contact_transitive {d p k:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a c:ℂ}(hL:Link d p k a c){b:ℂ}(hb:b∈phaseContacts d c (p*k) 1)
    {α β:ℝ}(hα:α∈landingAngles d hd c b)(hβ:β∈landingAngles d hd c b)
    (hAP:(phaseAngle α)^(d^(p*k))=phaseAngle α):
    (∃ m:ℕ,(phaseAngle β)^(d^(p*m))=phaseAngle α)∧ExactPeriodicPoint d c b p:=by
  obtain ⟨a₀,c₀,ha₀,hc₀,A,B,F,G,η,z,hA,hB,hF,hFEq,hG,hGEq,hη,hPrim,hAttach,hCl,hz,hzμ⟩:=hL.mark
  have hPrimZ:IsPrimitiveRoot (cycleMultiplier d (G 1) z p) k:=by rwa [hzμ]
  have hCon:=actual_satellite_center_has_contact hd hL.hk E hE hL.hb hCl hz hPrimZ
  obtain ⟨ν,hν,ν',hνeq,hInv⟩:=actual_primitive_rotation_index hL.hk hPrim
  have hν0:0<ν:=by
    by_contra! hh
    have he:ν=0:=by omega
    rw [he] at hInv
    have h1:(k:ℤ)∣(-1:ℤ):=by simpa using hInv
    have h2:=Int.natAbs_dvd_natAbs.2 h1
    simp at h2
    have:=hL.hk;omega
  obtain ⟨q₁,hq₁,hq₁P,hRot⟩:=actual_satellite_center_contact_rotation hd hL.hk E hE hL.hb hCon hCl hz hPrimZ (hzμ.trans hνeq) hInv
  have hqeq:q₁=b:=actual_center_phase_contacts_subsingleton hd hL.hb 1 hq₁ hb
  have hbP:ExactPeriodicPoint d c b p:=hqeq ▸ hq₁P
  obtain ⟨q₀,g,hq₀,hgN,hgDiv,hRep,hQ,_⟩:=actual_center_contact_classification hd hL.hb hCon
  have hb0:b=orbitPoint d c q₀ 1:=by rw [hQ 1] at hb;exact hb
  have hg:g=p:=(exact_periodic_shift hq₀ 1).2.symm.trans (hb0 ▸ hbP).2
  have hbRep:1<‖cycleMultiplier d c b p‖:=by rw [hb0,←hg,cycleMultiplier_periodic_shift hq₀.periodic];exact hRep
  obtain ⟨θ,hθm,hθper,hθrot,hθland⟩:=hRot 0
  let γ:=θ 0
  have hγ:γ∈landingAngles d hd c b:=by simpa [γ,hqeq,orbitPoint_zero] using hθland 0
  let gF:=fun u:ℂ=>u^(d^p)
  have hFanAP:(phaseAngle γ)^(d^(p*k))=phaseAngle γ:=by
    have h:=angle_fan_iter_phase hθrot 0 k
    rw [show (k:ℤ)*(ν:ℤ)=(ν:ℤ)*k by ring] at h
    exact h.trans (angle_fan_period_phase hθper 0 ν)
  have hγP:Function.IsPeriodicPt gF k (phaseAngle γ):=by
    change (fun u:ℂ=>u^(d^p))^[k] (phaseAngle γ)=phaseAngle γ
    rw [iterate_phase_power,←pow_mul]
    exact hFanAP
  have hγNF:gF (phaseAngle γ)≠phaseAngle γ:=by
    dsimp [gF,γ]
    rw [angle_fan_shift_phase hθrot 0,zero_add]
    intro he
    obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 he
    have h1:θ 0<θ (ν:ℤ):=hθm (by exact_mod_cast hν0)
    have h2:θ (ν:ℤ)<θ 0+1:=by rw [←hθper 0,zero_add];exact hθm (by exact_mod_cast hν)
    have hl0:(0:ℝ)<l:=by linarith
    have hl1:(l:ℝ)<1:=by linarith
    have hl0':0<l:=by exact_mod_cast hl0
    have hl1':l<1:=by exact_mod_cast hl1
    omega
  let q:=Function.minimalPeriod gF (phaseAngle γ)
  have hq0:0<q:=hγP.minimalPeriod_pos (by have:=hL.hk;omega)
  have hq:2≤q:=by
    by_contra! h
    have he:q=1:=by omega
    have h1:=Function.iterate_minimalPeriod (f:=gF) (x:=phaseAngle γ)
    change gF^[q] (phaseAngle γ)=phaseAngle γ at h1
    rw [he,Function.iterate_one] at h1
    exact hγNF h1
  obtain ⟨m,hm⟩:=actual_satellite_all_rays_one_orbit hd hq hL.hb.mem_multibrotSet hbP hbRep hγ hα rfl
  have hαP:Function.IsPeriodicPt gF k (phaseAngle α):=by
    change (fun u:ℂ=>u^(d^p))^[k] (phaseAngle α)=phaseAngle α
    rw [iterate_phase_power,←pow_mul];exact hAP
  have hαNF:gF (phaseAngle α)≠phaseAngle α:=by
    intro he
    have hFix:∀ n:ℕ,gF^[n] (phaseAngle α)=phaseAngle α:=by
      intro n;induction n with
      | zero=>rfl
      | succ n ih=>rw [Function.iterate_succ_apply',ih,he]
    have hm':gF^[m] (phaseAngle α)=phaseAngle γ:=by simpa only [gF,iterate_phase_power,←pow_mul] using hm
    have hEq:phaseAngle α=phaseAngle γ:=(hFix m).symm.trans hm'
    exact hγNF (hEq ▸ he)
  let q':=Function.minimalPeriod gF (phaseAngle α)
  have hq'0:0<q':=hαP.minimalPeriod_pos (by have:=hL.hk;omega)
  have hq':2≤q':=by
    by_contra! h
    have he:q'=1:=by omega
    have h1:=Function.iterate_minimalPeriod (f:=gF) (x:=phaseAngle α)
    change gF^[q'] (phaseAngle α)=phaseAngle α at h1
    rw [he,Function.iterate_one] at h1
    exact hαNF h1
  exact ⟨actual_satellite_all_rays_one_orbit hd hq' hL.hb.mem_multibrotSet hbP hbRep hα hβ rfl,hbP⟩

/-- The selected periodic ray of any physical contact phase is a
bounded-depth pullback of the actual critical-value cap ray. -/
theorem actual_chain_contact_ray_shift {d Q n:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hCh:Chain d Q n c)(hn:2≤n)(hCon:(phaseContacts d c n 0).Nonempty)
    {x y:ℂ}(hx:x∈phaseContacts d c n 1)
    {j:ℕ}(hj:j<n)(hy:y∈phaseContacts d c n j)
    {α θ:ℝ}(hα:α∈landingAngles d hd c x)(hθ:θ∈landingAngles d hd c y)
    (hAP:(phaseAngle α)^(d^n)=phaseAngle α)
    (hTP:(phaseAngle θ)^(d^n)=phaseAngle θ):
    ∃ m<n,orbitPoint d c y m=x∧∃ l:ℤ,(d:ℝ)^m*θ=α+l:=by
  cases hCh with
  | main _=>omega
  | @sat p k a c hPre hL hK=>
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
