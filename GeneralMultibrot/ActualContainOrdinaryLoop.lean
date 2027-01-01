/- Private assembled true ordinary satellite-loop estimate. Fixed-degree center spacing disks, exact radial continuation, actual terminal noncut, and the physical marked length are combined. The remaining inputs are the actual capture-domain/label theorem and true center cap enclosure, not an assumed terminal loop or multiplier estimate. -/
module
public import GeneralMultibrot.ActualContainValueLoop
public import GeneralMultibrot.ActualContainRadialCarry
public import GeneralMultibrot.ActualContainTransportCost
public import GeneralMultibrot.ActualContainCapturedRay
public import GeneralMultibrot.ActualHybridMarkedAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.ActualContainRadialSteps
open GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedActualBoundaryStepMotion
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.ActualHybridMarkedAccess GeneralMultibrot.ActualRayReturnOrder
set_option maxHeartbeats 3600000

/-- Fixing S, B₀, a₀ and k fixes both the initial radial radius and
the complete physical length constant, independently of n,l,d and
all finite orbit marks. This theorem uses genuine center cap disks
and genuine locally captured rays through the entire continuation. -/
theorem actual_ordinary_radial_loop_budget {S B₀ a₀:ℝ}(hS:1 ≤ S)(hB:0 ≤ B₀)(ha₀:0 < a₀)(k:ℕ):
    ∃ρ A:ℝ,0 < ρ∧ρ ≤ 1/2∧0 < A∧
    ∀{d n l:ℕ}(hd:2 ≤ d)(hn:0 < n){x ε:ℝ}(hx:1 ≤ x)(hε:0 < ε)(hε1:ε ≤ 1)(hεmin:a₀/x^k ≤ ε)
    {ζ:ℂ}(hζ:‖ζ‖=1){t:ℂ}(ht:‖t‖ ≤ 1/2)
    {c α:ℂ → ℂ}{a b:ℝ}(hab:a < b)(hc0:c 0∈multibrotSet d)(hcμ:c (last ζ ε t)∈multibrotSet d)
    {U A₀:Set ℂ}(hUo:IsOpen U)(hUb:Bornology.IsBounded U)(hUc:IsConnected U)
    {J:ℝ → ℂ}{T:Set ℝ}(C:CenterCurve hd (c 0) (l*n) a b (α 0) U J T)
    (hα0:(criticalIter d (c 0))^[n] (α 0)=α 0)
    {ιW:Type*}{w:ιW → ℂ → ℂ}(mark near:ℕ → ιW)
    (hNear:∀i:ℕ,0 < i  →  i ≤ n  → 
      ‖criticalOrbit d (c ((ρ:ℂ)*ζ)) i-w (mark i) ((ρ:ℂ)*ζ)‖ ≤ 4*‖(ρ:ℂ)*ζ‖/(1-‖(ρ:ℂ)*ζ‖)^2 *‖w (near i) ((ρ:ℂ)*ζ)-w (mark i) ((ρ:ℂ)*ζ)‖)
    (hDisk1:closedBall (w (mark 1) 0) (‖w (near 1) 0-w (mark 1) 0‖/(16*S))⊆U)
    (hDisks:∀i:ℕ,2 ≤ i  →  i ≤ n  →  closedBall (w (mark i) 0) (‖w (near i) 0-w (mark i) 0‖/(16*S))⊆A₀)
    (hY:IsOpen (closure U∪A₀)ᶜ)
    {γ:ℝ → ℂ}(hγ:Enclosing (closure U) A₀ γ)(hSmooth:PwSmooth γ)
    (hLen:len (closure U∪A₀)ᶜ γ ≤ ENNReal.ofReal (Real.exp (B₀*Real.sqrt x)))
    (B₁:Branch d n (ball (0:ℂ) 1) c w)(B₂:Branch d n (last ζ ε '' ball (0:ℂ) 1) c w)
    {Y:Bool → ℝ → ℂ → ℂ}
    (Bdry₀:Boundary d ((l+1)*n) (ball (0:ℂ) 1) c
       (Lab.val (roofProfile hd c a b) (fun σ τ ν=> dynamicalDepthPoint d hd (c ν) (pairAngle a b σ) τ) α) w)
    (Bdry₁:Boundary d ((l+1)*n) (last ζ ε '' ball (0:ℂ) 1) c (Lab.val (roofProfile hd c a b) Y α) w)
    (hMatch:∀σ:Bool,∀τ:ℝ,0 < τ  →  Y σ τ (last ζ ε 0)=dynamicalDepthPoint d hd (c (last ζ ε 0)) (pairAngle a b σ) τ)
    (L:LittleReturn d (c (last ζ ε t)) n)
    (hU:L.U=connectedComponentIn (((criticalIter d (c (last ζ ε t)))^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i  →  i < n  →  (criticalIter d (c (last ζ ε t)))^[i] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L)
    (hα:α (last ζ ε t)∈criticalIter d (c (last ζ ε t)) '' littleFill L)
    (hαZ:∀j:ℕ,0 < j  →  j ≤ l*n  →  α (last ζ ε t) ≠ criticalOrbit d (c (last ζ ε t)) j)
    (hYc:∀σ,ContinuousOn (fun u=> Y σ u (last ζ ε t)) (Ioi 0))
    (hYG:∀σ u,0 < u  →  greenPotential d (c (last ζ ε t)) (Y σ u (last ζ ε t))=(d:ℝ)^(-u))
    (hYb:∀σ u,0 < u  →  (criticalIter d (c (last ζ ε t)))^[n] (Y σ (u+n) (last ζ ε t))=Y σ u (last ζ ε t))
    (hYl:∀σ,Tendsto (fun u=> Y σ u (last ζ ε t)) atTop (𝓝 (α (last ζ ε t))))
    (hAP:(phaseAngle a)^(d^n)=phaseAngle a)
    (hYInit:∀u:ℝ,0 < u  →  u ≤ n  →  Y false u (last ζ ε t)=dynamicalDepthPoint d hd (c (last ζ ε t)) a u),
    let K:=criticalIter d (c (last ζ ε t)) '' littleFill L
    ∃φ Θ:ℂ → ℂ,Ext K φ Θ∧∃β:ℝ → ℂ,PwSmooth β∧
      MarkedLoop (K∪otherCriticalValues d (c (last ζ ε t)) n)ᶜ φ β∧
      len (K∪otherCriticalValues d (c (last ζ ε t)) n)ᶜ β ≤ ENNReal.ofReal (Real.exp (A*Real.sqrt x)):=by
  obtain ⟨ρ,hρ,hρ1,hDisks⟩:=actual_initial_marks_in_disks S hS
  obtain ⟨A,hA,hCost⟩:=actual_transport_loop_budget hρ ha₀ hB k
  refine ⟨ρ,A,hρ,hρ1,hA,?_⟩
  intro d n l hd hn x ε hx hε hε1 hεmin ζ hζ t ht c α a b hab hc0 hcμ U A₀ hUo hUb hUc J T C hα0 ιW w mark near hNear hDisk1 hDisks' hY γ hγ hSmooth hLen B₁ B₂ Y Bdry₀ Bdry₁ hMatch L hU hVc hVb hVf hSkip h0 hα hαZ hYc hYG hYb hYl hAP hYInit
  dsimp only
  have hEq:∀b':Lab,Lab.val (roofProfile hd c a b) (fun σ τ ν=> dynamicalDepthPoint d hd (c ν) (pairAngle a b σ) τ) α b' (last ζ ε 0)=
      Lab.val (roofProfile hd c a b) Y α b' (last ζ ε 0):=by
    intro b';cases b' with
    | cap u=> rfl
    | side σ u=> exact (hMatch σ u u.2).symm
    | vertex=> rfl
  obtain ⟨m,M,s,p,hm,hs,hs₀,hM₀,hp,CarryAll,hMarks⟩:=actual_radial_carry hd hζ hρ hρ1 hε hε1 B₁ B₂ Bdry₀ Bdry₁ hEq ht
  have hP:∀i:ℕ,0 < i  →  i ≤ n  →  p i∈closedBall (w (mark i) 0) (‖w (near i) 0-w (mark i) 0‖/(16*S)):=by
    intro i hi hin
    have hs0:‖s 0‖ ≤ ρ:=by rw [hs₀,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le,hζ,mul_one]
    have hs0b:s 0∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hs0.trans_lt (hρ1.trans_lt (by norm_num)))
    rw [hp]
    exact hDisks (n:=n) (M 0) (s 0) hs0 i (mark i) (near i) (hM₀ _ hs0b _) (hM₀ _ hs0b _)
      (by rw [hs₀];exact hNear i hi hin)
  have hp1:p 1∈U:=hDisk1 (hP 1 one_pos hn)
  have hpA:p '' Icc 2 n⊆A₀:=by
    rintro _ ⟨i,hi,rfl⟩
    exact hDisks' i hi.1 hi.2 (hP i (by have hi2 : 2 ≤ i := hi.1; omega) hi.2)
  let μ:=last ζ ε t
  have hLand:a∈landingAngles d hd (c μ) (α μ):=actual_captured_ray_landing_angle hd hn hcμ hAP
    (hYc false) (hYG false) (hYb false) hYInit (hYl false)
  have hNC:=actual_marked_phase_noncut_of_actual_return hd hn hcμ L hU hVc hVb hVf hSkip h0 hα hLand hAP
  obtain ⟨hCont,φ,Θ,X,β,hβ,hMark,hCostβ⟩:=actual_value_loop_from_cap_transport hd hn hab hc0 hcμ hUo hUb hUc C hα0
    M s hs (m+2) p hMarks hp1 hpA hY hγ hSmooth (Real.exp_nonneg _) hLen CarryAll
    L hU hVc hVb hVf hSkip h0 hα hNC hαZ hYc hYG hYb hYl
  exact ⟨φ,Θ,X,β,hβ,hMark,hCostβ.trans (ENNReal.ofReal_le_ofReal (hCost hx hε hεmin hm))⟩

end GeneralMultibrot.ActualContain
