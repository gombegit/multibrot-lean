/- Actual outer cap of a marked finite preimage sector reaches a genuine
selected boundary-side ray at uniformly bounded lifted distance.
The angular arc and its physical component incidence are both checked;
no unproved cap chart or side selection is used. -/
module
public import GeneralMultibrot.UnboundedActualCapLift
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualCharacteristicParameterWake

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapLift
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRawBoundaryPairs
open GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCharacteristicParameterWake (strip_zero_phaseAngle)
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCapEndpoint
set_option maxHeartbeats 2500000

lemma physicalStrip_logRay {d:ℕ} (hd:2≤d) (c:ℂ) (s θ:ℝ):
    physicalStrip hd c (s,θ)=logRay d hd c (s+2*π*θ*I):=by
  unfold physicalStrip logRay stripExp
  congr 1;congr 1
  apply Complex.ext <;> simp [stripComplex]

/-- From a point of a true preimage cap at exact highest potential,
follow the true angular equipotential toward the left target side.
The endpoint lands on a selected vertex preimage, and the physical
lifted cap displacement is at most four. -/
theorem actual_cap_to_selected_side {d p n m:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    {q a₀:ℂ} {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    (hReg:q∉criticalValueSet d c n)
    {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[m])⁻¹' centerMarks d c)ᶜ P)
    {z:ℂ}
    (hz:z∈frontier (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B 1 q)) a₀))
    (hzG:greenPotential d c z=1/(d:ℝ)^n):
    ∃ θ:ℝ,∃ x∈closure (connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B 1 q)) a₀),
      (criticalIter d c)^[n] x=q ∧ θ∈landingAngles d hd c x ∧
      (phaseAngle θ)^(d^n)=phaseAngle A ∧
      Near P 4 z (physicalStrip hd c (1/(d:ℝ)^n,θ)):=by
  let V:=sectorBelow hd c A B 1 q
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let U:=connectedComponentIn (F⁻¹' V) a₀
  let D:ℝ:=(d:ℝ)^n
  let s:ℝ:=1/D
  have hD:0<D:=by dsimp [D];positivity
  have hs:0<s:=by dsimp [s];positivity
  have hzG':greenPotential d c z=s:=hzG
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc.mem_multibrotSet one_pos hAB hB1 hA hB
  have hFz:F z∈frontier V:=actual_component_frontier_maps hd c hVJ.isOpen hz
  have hFheight:greenPotential d c (F z)=1:=by
    dsimp [F]
    rw [greenPotential_iterate d hd,hzG]
    have h0:0<(d:ℝ)^n:=by positivity
    field_simp
  have hGate:frontier V∩{z:ℂ|greenPotential d c z=1}=(fun t=>physicalStrip hd c (1,t)) '' Icc A B:=
    actual_truncated_sector_gate_eq hd hc.mem_multibrotSet one_pos hAB hB1 hA hB
  have hFzg:F z∈(fun t=>physicalStrip hd c (1,t)) '' Icc A B:=hGate ▸ ⟨hFz,hFheight⟩
  obtain ⟨β,hβ,hβF⟩:=hFzg
  change physicalStrip hd c (1,β)=F z at hβF
  obtain ⟨⟨s',θ⟩,hs',hs'G,hzP⟩:=physicalStrip_onto hd hc.mem_multibrotSet (hzG' ▸ hs)
  have hss:s'=s:=hs'G.trans hzG'
  subst s'
  have hFphys:F (physicalStrip hd c (s,θ))=physicalStrip hd c (1,D*θ):=by
    dsimp [F,D]
    rw [physicalStrip_iterate hd hc.mem_multibrotSet hs n]
    congr 1
    exact Prod.ext (by dsimp [s,D];field_simp) rfl
  have hcomp:physicalStrip hd c (1,D*θ)=physicalStrip hd c (1,β):=by
    rw [←hFphys,hzP,hβF]
  obtain ⟨_,k,hk⟩:=(physicalStrip_fibers hd hc.mem_multibrotSet
    (show (0:ℝ)<(1, D*θ).1 from one_pos) (show (0:ℝ)<(1,β).1 from one_pos)).mp hcomp
  change β=D*θ+k at hk
  let θ₀:ℝ:=(A-k)/D
  have hθ₀:D*θ₀=A-k:=by dsimp [θ₀];field_simp
  have hθle:θ₀≤θ:=by
    apply le_of_mul_le_mul_left _ hD
    rw [hθ₀];linarith [hβ.1,hk]
  have hθdiff:θ-θ₀≤s:=by
    dsimp [s]
    rw [le_div_iff₀ hD]
    calc (θ-θ₀)*D=β-A:=by nlinarith [hθ₀,hk]
      _≤1:=by linarith [hβ.2]
  let J:ℝ→ℂ:=fun t=>physicalStrip hd c (s,t)
  let S:=J '' Icc θ₀ θ
  have hJ:ContinuousOn J (Icc θ₀ θ):=
    (continuousOn_physicalStrip hd hc.mem_multibrotSet).comp (by fun_prop) (fun t _=>hs)
  have hSc:IsPreconnected S:=isPreconnected_Icc.image _ hJ
  have hSsub:S⊆F⁻¹' closure V:=by
    rintro _ ⟨t,ht,rfl⟩
    have hAng':D*t+k∈Icc A B:=by
      constructor
      · have h1:=mul_le_mul_of_nonneg_left ht.1 hD.le
        rw [hθ₀] at h1;linarith
      · have h2:=mul_le_mul_of_nonneg_left ht.2 hD.le
        linarith [hβ.2,hk]
    have he:F (J t)=physicalStrip hd c (1,D*t+k):=by
      dsimp [F,J]
      rw [physicalStrip_iterate hd hc.mem_multibrotSet hs n]
      apply (physicalStrip_fibers hd hc.mem_multibrotSet (show 0<(d:ℝ)^n*s by positivity) one_pos).mpr
      exact ⟨by dsimp [s,D];field_simp,⟨k,rfl⟩⟩
    have hh:physicalStrip hd c (1,D*t+k)∈frontier V∩{z:ℂ|greenPotential d c z=1}:=
      hGate.symm ▸ ⟨_,hAng',rfl⟩
    change F (J t)∈closure V
    rw [he];exact hh.1.1
  have hSmeet:(S∩closure U).Nonempty:=⟨z,⟨θ,⟨hθle,le_rfl⟩,hzP⟩,hz.1⟩
  have hScl:S⊆closure U:=closed_inverse_connected_capture hd c hVJ.isOpen (jordan_traceConnected hVJ)
    (target_frontier_regular hd hc.mem_multibrotSet one_pos hAB hB1 hA hB hReg) hSc hSsub hSmeet
  have hz₀:physicalStrip hd c (s,θ₀)∈closure U:=hScl ⟨θ₀,⟨le_rfl,hθle⟩,rfl⟩
  let u:=phaseAngle θ₀
  have hu:‖u‖=1:=norm_phaseAngle _
  have huSide:u^(d^n)=phaseAngle A:=by
    dsimp [u]
    rw [←phaseAngle_pow]
    have hh:((d^n:ℕ):ℝ)*θ₀+(k:ℝ)=A:=by push_cast;linarith
    rw [←hh,phaseAngle_add_int]
  have hLandA:Tendsto (rayPt (χ d hd) c (phaseAngle A)) (𝓝[>]0) (𝓝 q):=by
    simpa only [physicalStrip_eq_angle_ray] using hA
  obtain ⟨e,he⟩:=exact_iterate_landing_preimages hd (globalChart d hd) hc.mem_multibrotSet (norm_phaseAngle A) n hReg hLandA
  let x:ℂ:=(e ⟨u,huSide⟩:ℂ)
  have hx:F x=q:=(e ⟨u,huSide⟩).2
  have hLand:θ₀∈landingAngles d hd c x:=he ⟨u,huSide⟩
  have hSeg:((extendLanding (rayPt (χ d hd) c u) x '' Icc 0 s)∩closure U).Nonempty:=by
    refine ⟨physicalStrip hd c (s,θ₀),⟨s,⟨hs.le,le_rfl⟩,?_⟩,hz₀⟩
    rw [extendLanding,ite_eq_left hs,physicalStrip_eq_angle_ray]
  have hxCl:x∈closure U:=by
    have hds:D*s≤1:=by dsimp [s];field_simp;norm_num
    have hCapture:=capture_completed_ray_lift hd hc.mem_multibrotSet one_pos hAB hB1 hA hB hReg
      hu (by rw [huSide,strip_zero_phaseAngle]) (Or.inl rfl) hx hLand hs.le hds hSeg
    exact hCapture ⟨0,⟨le_rfl,hs.le⟩,by simp [extendLanding]⟩
  refine ⟨θ₀,x,hxCl,hx,hLand,huSide,?_⟩
  rw [←hzP,physicalStrip_logRay,physicalStrip_logRay]
  exact actual_cap_near hd hc m hP hs (by rw [abs_of_nonneg (sub_nonneg.mpr hθle)];exact hθdiff)

end GeneralMultibrot.UnboundedActualCapEndpoint
