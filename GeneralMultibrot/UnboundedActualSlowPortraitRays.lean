/- Transport the actual slow marked q-portrait from the genuine center
along the whole actual radial parameter path to the satellite root.
The external words are from the exact degree-d critical-value slit. -/
module
public import GeneralMultibrot.UnboundedActualSlowPortraitCenter
public import GeneralMultibrot.UnboundedActualSlowRayLimit
public import GeneralMultibrot.ActualWakeHyperbolicSupport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSlowPortraitRays
open CriticalValueBlaschkeMotion UnboundedActualSlowPortraitCenter
open UnboundedActualSlowRayLimit UnboundedSiblingMovingAccess
open UnboundedSiblingAnglesGeneral UnboundedActualSiblingAllBinWords UnboundedActualSiblingDigitSystem
open CenterPhaseDynamics ActualDynamicalRayOrder ActualCoLandingPeriod ActualRayStripPullback
open ActualDynamicalBoettcher ActualParameterBoettcher ExteriorCovering ActualWakeHyperbolicSupport
open DynamicalRays ParameterRaysCore
set_option maxHeartbeats 3000000

theorem gam_phase_period {d p q:ℕ} (hd:2≤d) (hp:0<p) (hq:0<q)
    (A B:ℤ) (j:ℕ):phaseAngle (gam d p A B q j)^(d^(p*q))=phaseAngle (gam d p A B q j):=by
  obtain ⟨m,hm⟩:=pow_sub_one_dvd (d:=d) (n:=p) q
  have hmR:(d:ℝ)^(p*q)-1=((d:ℝ)^p-1)*(m:ℝ):=by exact_mod_cast hm
  have hP:((d:ℝ)^p-1)≠0:=(by simpa using (den_pos hd hp (q:=1) one_pos).ne')
  have hPQ:= (den_pos hd hp hq).ne'
  let D:ℤ:=A*m+(d:ℤ)^(p*(q-j))*(B-A)
  have he:(d:ℝ)^(p*q)*gam d p A B q j=gam d p A B q j+D:=by
    unfold gam theta D
    push_cast
    have hA:(d:ℝ)^(p*q)*(A/((d:ℝ)^p-1))=A/((d:ℝ)^p-1)+(A:ℝ)*m:=by
      field_simp [hP]
      linear_combination (A:ℝ)*hmR
    have hB:(d:ℝ)^(p*q)*((d:ℝ)^(p*(q-j))*((B:ℝ)-A)/((d:ℝ)^(p*q)-1))=
        (d:ℝ)^(p*(q-j))*((B:ℝ)-A)/((d:ℝ)^(p*q)-1)+(d:ℝ)^(p*(q-j))*((B:ℝ)-A):=by
      field_simp [hPQ]
      ring
    rw [mul_add,hA,hB];ring
  rw [←phaseAngle_pow,show ((d^(p*q):ℕ):ℝ)=(d:ℝ)^(p*q) by push_cast;rfl,he,phaseAngle_add_int]

theorem actual_slow_portrait_rays {k p q:ℕ} (hk:0<k) (hp:2≤p) (hq:2≤q)
    (E:ExteriorData (k+1)) (hE:∀c,E.chart c=parameterPhi (k+1) (by omega) c)
    {H:Set ℂ}(F:Family (k+1) p H)(C:Ico (0:ℝ) 1→H) (hC:Continuous C)
    (hμ:∀ s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (F.a (C s)) p=(s:ℝ)*phaseAngle (1/(q:ℝ)))
    (P:SlowRadialPortrait hk hq F C)
    (s₀:Ico (0:ℝ) 1) (hs₀:(s₀:ℝ)=0)
    (hc:IsCenter (k+1) (C s₀:ℂ) p)
    (G:MarkedPhaseFamily (k+1) p (C s₀:ℂ))
    {α β:ℝ} (hαβ:α<β) (hβ1:β<α+1)
    (D:Digits (k+1) p (by omega) (C s₀:ℂ) G α β) (hMono:StrictMono D.a)
    {r:ℂ}(hr:r∈multibrotSet (k+1))
    (hApproach:∀ δ>0,∃ τ>0,∀ s:Ico (0:ℝ) 1,1-τ<(s:ℝ)→dist (C s:ℂ) r<δ):
    ∃ j:ℕ,∃ A B:ℤ,∃ hj:j<k, A=D.a ⟨j,by omega⟩ ∧ B=D.a ⟨j+1,by omega⟩ ∧ A<B ∧
      (B:ℝ)-A<((k+1:ℕ):ℝ)^p-1 ∧ ((k+1:ℕ):ℤ)∣B-A-1 ∧
      ∀ i:Fin q,let γ:=gam (k+1) p A B q (q-i.val)
        γ∈Ioo α β ∧ (∀ s:Ico (0:ℝ) 1,
          Tendsto (rayPt (fun u=>globalChi (k+1) (by omega) u.1 u.2) (C s:ℂ) (phaseAngle γ))
            (𝓝[>]0) (𝓝 (P.D i s).z)) ∧
        ∃ z,PeriodicPointOfPeriod (k+1) r z (p*q)∧‖cycleMultiplier (k+1) r z (p*q)‖=1∧
          Tendsto (rayPt (fun u=>globalChi (k+1) (by omega) u.1 u.2) r (phaseAngle γ)) (𝓝[>]0) (𝓝 z):=by
  have hd:2≤k+1:=by omega
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  have hn:0<p*q:=Nat.mul_pos hp0 hq0
  obtain ⟨j,hj,hMark⟩:=actual_slow_center_marks hk hp hq F C hμ P s₀ hs₀ hc G
  obtain ⟨A,B,hA,hB,hAB,hWidth,hRes,hWords⟩:=actual_bin_one_digit_cycle hp hαβ hβ1 hc D hMono j (by omega)
  refine ⟨j,A,B,hj,hA,hB,hAB,hWidth,hRes,?_⟩
  intro i
  let γ:=gam (k+1) p A B q (q-i.val)
  obtain ⟨hγ,hCenter⟩:=hWords q hq (q-i.val) ⟨by omega,by omega⟩
  have hLand:Tendsto (rayPt (fun u=>globalChi (k+1) hd u.1 u.2) (C s₀:ℂ) (phaseAngle γ))
      (𝓝[>]0) (𝓝 (P.D i s₀).z):=by
    rw [hMark i]
    have he:q-(q-i.val)=i.val:=by omega
    simpa only [γ,he,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray] using hCenter
  haveI:ConnectedSpace (Ico (0:ℝ) 1):=isConnected_iff_connectedSpace.1 (isConnected_Ico (by norm_num))
  have hHyp(s:Ico (0:ℝ) 1):HasAttractingCycle (k+1) (C s:ℂ):=
    ⟨p,F.a (C s),(F.a_spec (C s)).2.1.periodic,(F.a_spec (C s)).2.2⟩
  have hCycle(s:Ico (0:ℝ) 1):orbitPoint (k+1) (C s:ℂ) (P.D i s).z (p*q)=(P.D i s).z:=by
    have hS:=(P.Ddata i s).2.2.2.1
    change (criticalIter (k+1) (C s:ℂ))^[p*q] (P.D i s).z=(P.D i s).z
    rw [←hS]
    exact (P.Ddata i s).2.2.2.2.1
  have hPhase:=gam_phase_period hd hp0 hq0 A B (q-i.val)
  have hRays:=actual_periodic_ray_continues_along_hyperbolic_path hd E hE
    (continuous_subtype_val.comp hC) (P.Dcont i) hHyp hCycle (norm_phaseAngle γ) hn hPhase hLand
  refine ⟨hγ,hRays,?_⟩
  apply actual_slow_ray_root hd hn hr (norm_phaseAngle γ) hPhase (fun s=>(C s:ℂ)) (fun s=>(P.D i s).z)
    (fun s=>attracting_mem_multibrotSet hd (hHyp s)) hRays
  intro ε δ hε hδ
  obtain ⟨τ,hτ,hT⟩:=hApproach δ hδ
  obtain ⟨s,hs,hS⟩:=P.slow ε τ hε hτ
  exact ⟨s,hT s hs,hS i⟩

end GeneralMultibrot.UnboundedActualSlowPortraitRays
