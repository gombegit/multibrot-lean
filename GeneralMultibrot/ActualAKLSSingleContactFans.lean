/- Exactly one actual landing phase still gives two distinct quotient
contours (one is a literal transverse translate of the other). The
complete fan has one open band; no strict two-ray gap is invented. -/
module
public import GeneralMultibrot.ActualAKLSPairedContactFansRepelling

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSContactFanBuild GeneralMultibrot.ActualAKLSPairedContactFansRepelling
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualAKLSSingleContactFans
set_option maxHeartbeats 4500000

structure SingleContactFan {d:ℕ}(hd:2≤d)(a x:ℂ)(n:ℕ)(θ₀:ℝ) where
  C:ContactCoordinate d hd a x n
  D:ContactFan C 1
  βC:NoWanderingDomains.BeltramiCoeff
  β:ℕ→NoWanderingDomains.BeltramiCoeff
  hC:NoWanderingDomains.IsQCAnalytic C.ψ βC
  hQC:∀j≤1,NoWanderingDomains.IsQCAnalytic (D.R j).F (β j)
  h0:(D.R 0).angle=θ₀
  h1:(D.R 1).angle=θ₀+1
  hL:(D.R 1).L=(D.R 0).L
  hS:(D.R 1).shift=(D.R 0).shift+1
  hV:exp C.v=cycleMultiplier d a x n
  hLin:∀z∈ball x C.R,C.ψ ((criticalIter d a)^[n] z)=cycleMultiplier d a x n*C.ψ z
  hLow:∀j≤1,∀t≤(D.R j).T,realRayTime d hd a (phaseAngle (D.R j).angle) n t∈ball x C.R
  hOnly:∀θ∈landingAngles d hd a x,phaseAngle θ=phaseAngle θ₀

theorem actual_single_complete_contact_fan {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a x:ℂ}(ha:a∈RepellingInfinite d)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)(hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hOnly:∀θ∈landingAngles d hd a x,phaseAngle θ=phaseAngle θ₀):
    Nonempty (SingleContactFan hd a x n θ₀):=by
  have hPA:=actual_repelling_ray_anchor_periodic hd hn ha hθ hPer
  have hRep:=ha.2.1 _ _ hPA
  have hx:x∈filledJuliaSet d a:=periodicPoint_bounded_orbit hPA
  have hx0:0≠x:=by
    intro he
    have h:=critical_orbit_cannot_meet_preperiodic ha (m:=0) (n:=n) hn (by simpa [orbitPoint] using hPA.2) 0
    exact h (by simpa only [criticalOrbit_zero] using he)
  let θ:Fin (0+1)→ℝ:=fun _=>θ₀
  obtain ⟨C,bC,D,e,b,hC,hV,hLin,hQC,hA0,hAL,hAi,hS0,hS1,hL,hLow⟩:=
    actual_contact_fan_for_finite_periodic_accesses hd hn ha.1 hPA.2 (hasDerivAt_orbitPoint d a x n) hRep
      (isCompact_filledJuliaSet hd a) (connected_filledJulia_and_boundary hd ha.1).1.isPreconnected hx
      ⟨0,(mem_multibrotSet_iff_zero_mem_filled d a).1 ha.1,hx0⟩ subset_rfl
      θ (fun _=>hPer) (fun _=>hθ) (fun i j _=>Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega))
  have hS:(D.R 1).shift=(D.R 0).shift+1:=by rw [hS1,hS0,zero_add]
  exact ⟨⟨C,D,bC,b,hC,hQC,hA0,hAL,hL,hS,hV,hLin,hLow,hOnly⟩⟩

/-- Common literal full singleton fans; the source and target
quotient endpoints correspond at the exact same marked angle. -/
theorem actual_paired_single_complete_contact_fans {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hClass:landingAngles d hd a x=landingAngles d hd b y)
    {θ₀:ℝ}(hθ:θ₀∈landingAngles d hd a x)(hPer:(phaseAngle θ₀)^(d^n)=phaseAngle θ₀)
    (hOnly:∀θ∈landingAngles d hd a x,phaseAngle θ=phaseAngle θ₀):
    ∃A:SingleContactFan hd a x n θ₀,∃B:SingleContactFan hd b y n θ₀,
      ∀j≤1,(A.D.R j).angle=(B.D.R j).angle:=by
  obtain ⟨A⟩:=actual_single_complete_contact_fan hd hn ha hθ hPer hOnly
  obtain ⟨B⟩:=actual_single_complete_contact_fan hd hn hb (hClass ▸ hθ) hPer (hClass ▸ hOnly)
  refine ⟨A,B,?_⟩
  intro j hj
  have h:j=0∨j=1:=by omega
  rcases h with h|h
  · rw [h,A.h0,B.h0]
  · rw [h,A.h1,B.h1]

end GeneralMultibrot.ActualAKLSSingleContactFans
