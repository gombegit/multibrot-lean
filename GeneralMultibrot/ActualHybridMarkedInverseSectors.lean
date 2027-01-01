/-
Private general-degree Multibrot.
The two actual preperiodic ray tails of a regular physical child
boundary pair transfer to the SAME marked intrinsic inverse sector,
not to arbitrary independent dth roots of the characteristic rays.
-/
module
public import GeneralMultibrot.ActualHybridMarkedPreimagePhases
public import GeneralMultibrot.ActualInverseSectorEveryVertex
public import GeneralMultibrot.ActualOldAttachmentTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualInverseSectorEveryVertex GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualHybridMarkedInverseSectors
set_option maxHeartbeats 1900000

/-- The complete selected physical preimage pair is marked by the
unique true intrinsic inverse-sector branch through its vertex. Its
two full circular limits are obtained by the actual regular landing
power-injectivity theorem, not by selecting unrelated dth roots. -/
theorem actual_hybrid_marked_inverse_sector {d n q:ℕ} (hd:2≤d)
    (hn:0<n) (hq:0<q) {c a b z:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    (L:LittleReturn d c n) {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀w∈V0,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hz:z∈littleFill L) (hF:(criticalIter d c)^[n] z=b) (hbca:J b≠a)
    {A B P Q α β:ℝ}
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(n*q))=phaseAngle B)
    (hα:α∈landingAngles d hd c z) (hβ:β∈landingAngles d hd c z)
    (hαP:(phaseAngle α)^(d^n)=phaseAngle A)
    (hβP:(phaseAngle β)^(d^n)=phaseAngle B)
    (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd a (J b)) (hQ:Q∈landingAngles d hd a (J b))
    (hAL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (phaseAngle P)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (phaseAngle Q)))
    (hS:a∉inside hd a (J b) P Q) :
    ∃ j:ℤ,
      let p:ℝ:=(P+(j:ℝ))/d
      let r:ℝ:=(Q+(j:ℝ))/d
      p<r ∧ r<p+1 ∧ p∈landingAngles d hd a (J z)∧r∈landingAngles d hd a (J z)∧
      Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,α)))) (𝓝[>] 0) (𝓝 (phaseAngle p))∧
      Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,β)))) (𝓝[>] 0) (𝓝 (phaseAngle r))∧
      BijOn (criticalIter d a) (inside hd a (J z) p r) (inside hd a (J b) P Q) := by
  have hJF:criticalIter d a (J z)=J b:=(hConj z (hKV hz)).symm.trans (congrArg J hF)
  have hJz: J z≠0:=by
    intro e
    have he:=hJF
    rw [e] at he
    change (0:ℂ)^d+a=J b at he
    rw [zero_pow (by omega:d≠0),zero_add] at he
    exact hbca he.symm
  have hμ:cycleMultiplier d a (J z) 1≠0:=by
    intro he
    obtain ⟨i,hi,hzero⟩:=(cycleMultiplier_eq_zero_iff hd a (J z) 1).1 he
    have h0:i=0:=by omega
    subst i
    exact hJz (by simpa using hzero)
  have hF':(((criticalIter d c)^[n])^[1]) z=b:=by simpa using hF
  have hαP':(phaseAngle α)^(d^(n*1))=phaseAngle A:=by simpa using hαP
  have hβP':(phaseAngle β)^(d^(n*1))=phaseAngle B:=by simpa using hβP
  obtain ⟨u,hu,huP,huL,huRay⟩:=actual_hybrid_marked_preimage_phase hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hz hF'
    (norm_phaseAngle α) hαP' hAP hα (by simpa only [physicalStrip_eq_angle_ray] using hAL)
  obtain ⟨v,hv,hvP,hvL,hvRay⟩:=actual_hybrid_marked_preimage_phase hd hn hq hc ha L hJc hJi hVo hKV hVU hConj hImg hz hF'
    (norm_phaseAngle β) hβP' hBP hβ (by simpa only [physicalStrip_eq_angle_ray] using hBL)
  obtain ⟨j,g,hg,hInv,hp,hr,hEq,hBij⟩:=actual_inverse_sector_every_vertex hd ha hPQ hQ1 hP hQ hbca hJF hS
  let p:ℝ:=(P+(j:ℝ))/d
  let r:ℝ:=(Q+(j:ℝ))/d
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hpr:p<r:=by dsimp [p,r];exact div_lt_div_of_pos_right (by linarith) hdR
  have hR1:r<p+1:=by
    dsimp [p,r]
    rw [show (P+(j:ℝ))/(d:ℝ)+1=(P+j+d)/d by field_simp]
    exact div_lt_div_of_pos_right (by linarith) hdR
  have hpP:(phaseAngle p)^d=phaseAngle P:=by
    rw [←phaseAngle_pow,show (d:ℝ)*p=P+(j:ℝ) by dsimp [p];field_simp,phaseAngle_add_int]
  have hrP:(phaseAngle r)^d=phaseAngle Q:=by
    rw [←phaseAngle_pow,show (d:ℝ)*r=Q+(j:ℝ) by dsimp [r];field_simp,phaseAngle_add_int]
  have huEq:u=phaseAngle p:=landing_power_injective hd (globalChart d hd) ha (p:=1) hμ hu (norm_phaseAngle p)
    huRay hp (by simpa only [pow_one] using (show u^d=phaseAngle p^d from (by simpa only [pow_one] using huP : u^d=phaseAngle P).trans hpP.symm))
  have hvEq:v=phaseAngle r:=landing_power_injective hd (globalChart d hd) ha (p:=1) hμ hv (norm_phaseAngle r)
    hvRay hr (by simpa only [pow_one] using (show v^d=phaseAngle r^d from (by simpa only [pow_one] using hvP : v^d=phaseAngle Q).trans hrP.symm))
  refine ⟨j,hpr,hR1,hp,hr,?_,?_,hBij⟩
  · rw [←huEq];simpa only [physicalStrip_eq_angle_ray] using huL
  · rw [←hvEq];simpa only [physicalStrip_eq_angle_ray] using hvL

end GeneralMultibrot.ActualHybridMarkedInverseSectors
