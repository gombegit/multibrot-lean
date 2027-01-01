/- Actual §12.3 interior and final motion profiles from the same
physical Basic family and a genuine capture of its two selected sides.
All finite marked separations, compatibility at the common interior
parameter, and literal terminal-depth identities are derived. -/
module
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.ActualContainInteriorBoundary
public import GeneralMultibrot.ActualContainCapturedRay
public import GeneralMultibrot.UnboundedActualCapturedTailLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCapturedTails GeneralMultibrot.UnboundedActualTailBoundary
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.UnboundedActualCapturedTailLanding GeneralMultibrot.UnboundedActualCapturedTailContinuity
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualContain
set_option maxHeartbeats 1400000

variable {d p k N:ℕ}{D:Set ℂ}{Ψ Z B:ℂ → ℂ}

def shiftedCycleMarks (d n:ℕ)(Ψ Z:ℂ → ℂ)(i:Fin n)(μ:ℂ):ℂ:=
  orbitPoint d (Ψ μ) (orbitPoint d (Ψ μ) (Z μ) 1) i.val

/-- The genuine old phase cannot equal any of the period-pk orbit marks,
by the exact minimal periods, including on the outside cap. -/
lemma old_ne_shifted_cycle (A:Basic d p k N D Ψ Z B){μ:ℂ}(hμ:μ∈D)(i:Fin (p*k)):
    B μ≠shiftedCycleMarks d (p*k) Ψ Z i μ:=by
  intro he
  have hNew:=exact_periodic_shift (exact_periodic_shift (A.ZP μ hμ).1 1) i.val
  change ExactPeriodicPoint d (Ψ μ) (shiftedCycleMarks d (p*k) Ψ Z i μ) (p*k) at hNew
  rw [←he] at hNew
  have hEq:p*k=p:=hNew.2.symm.trans (A.BP μ hμ).2
  have hp:=A.hp;have hk:=A.hk;nlinarith

/-- Both the original ordinary boundary and the captured final one use
one and the same actual cycle marking, no arbitrary regularization. -/
theorem actual_basic_boundaries (A:Basic d p k N D Ψ Z B)
    (hM:∀μ∈ball (0:ℂ) 1,Ψ μ∈multibrotSet d)
    {a b:ℝ}(hab:a<b)(hb1:b<a+1){S:Set ℂ}(hSo:IsOpen S)(hSc:Convex ℝ S)(hSD:S⊆D)
    {m j:ℕ}(hm:m≤N*(p*k)){U:ℂ → Set ℂ}{g:ℂ → ℂ → ℂ}
    (T:TailInput d (p*k) N m j S Ψ B
      (fun σ τ μ=>dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) τ) U g):
    let Y:=tail (p*k) (fun σ τ μ=>dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) τ) g j
    let w:=shiftedCycleMarks d (p*k) Ψ Z
    Boundary d m (ball (0:ℂ) 1) Ψ (Lab.val (roofProfile A.hd Ψ a b)
        (fun σ τ μ=>dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) τ) B) w∧
    Boundary d m S Ψ (Lab.val (roofProfile A.hd Ψ a b) Y B) w:=by
  dsimp only
  have hn:=A.hn
  have hwP:∀μ∈D,∀i:Fin (p*k),(criticalIter d (Ψ μ))^[p*k] (shiftedCycleMarks d (p*k) Ψ Z i μ)=shiftedCycleMarks d (p*k) Ψ Z i μ:=by
    intro μ hμ i
    exact (exact_periodic_shift (exact_periodic_shift (A.ZP μ hμ).1 1) i.val).periodic.2
  have hnN:p*k≤(N+2)*(p*k):=Nat.le_mul_of_pos_left _ (by omega)
  have hHigh:∀μ∈S,greenPotential d (Ψ μ) 0<(d:ℝ)^(-((p*k:ℕ):ℝ)):=fun μ hμ=>A.rayDom (hSD hμ) (by exact_mod_cast hnN)
  have hCrit:∀μ∈S,(d:ℝ)^m*greenPotential d (Ψ μ) 0<1:=by
    intro μ hμ
    have hd':1<(d:ℝ):=A.hnr
    have h1:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd'.le hm) (greenPotential_nonneg d A.hd (Ψ μ) 0)
    have h2:=A.mark_height (hSD hμ)
    have h3:(d:ℝ)^(-(((N+2)*(p*k):ℕ):ℝ))≤1:=Real.rpow_le_one_of_one_le_of_nonpos hd'.le (neg_nonpos.mpr (Nat.cast_nonneg _))
    linarith
  refine ⟨?_,actual_boundary_profile A.hd hab hb1 T hSo hSc (A.BA.differentiableOn.mono hSD) hHigh hCrit
    (shiftedCycleMarks d (p*k) Ψ Z) (fun μ hμ=>hwP μ (hSD hμ)) (fun μ hμ=>old_ne_shifted_cycle A (hSD hμ))⟩
  exact actual_interior_boundary A.hd hn isOpen_ball (A.ΨA.differentiableOn.mono A.dom0) hM hab hb1
    (A.BA.differentiableOn.mono A.dom0) (fun μ hμ=>(A.old_return (A.dom0 hμ)).2)
    (shiftedCycleMarks d (p*k) Ψ Z) (fun μ hμ=>hwP μ (A.dom0 hμ))
    (fun μ hμ=>old_ne_shifted_cycle A (A.dom0 hμ))
    (fun μ hμ i hi him=>(A.prefix_old_avoid (A.dom0 hμ) (by omega) (him.trans hm)).symm)

/-- For actual captured profiles, all depths carry the true Green and
back identities, and coincide on every overlap with the ordinary
connected-parameter exterior rays. Landing at an actual repelling
old vertex then follows from the genuine inverse contraction. -/
theorem actual_basic_tail_profile (A:Basic d p k N D Ψ Z B)
    {a b:ℝ}{S:Set ℂ}(hSo:IsOpen S)(hSc:Convex ℝ S)(hSD:S⊆D)
    (hPer:∀σ,phaseAngle (pairAngle a b σ)^(d^(p*k))=phaseAngle (pairAngle a b σ))
    {m j:ℕ}{U:ℂ → Set ℂ}{g:ℂ → ℂ → ℂ}
    (T:TailInput d (p*k) N m j S Ψ B
      (fun σ τ μ=>dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) τ) U g):
    let Y:=tail (p*k) (fun σ τ μ=>dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) τ) g j
    ∀μ∈S,
    (∀σ,ContinuousOn (fun t=>Y σ t μ) (Ioi 0))∧
    (∀(σ:Bool)(t:ℝ),0<t → greenPotential d (Ψ μ) (Y σ t μ)=(d:ℝ)^(-t))∧
    (∀(σ:Bool)(t:ℝ),0<t → (criticalIter d (Ψ μ))^[p*k] (Y σ (t+((p*k:ℕ):ℝ)) μ)=Y σ t μ)∧
    (∀(σ:Bool)(t:ℝ),0<t → t≤((p*k:ℕ):ℝ) → Y σ t μ=dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) t)∧
    (Ψ μ∈multibrotSet d → ∀(σ:Bool)(t:ℝ),0<t → Y σ t μ=dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) t)∧
    (1<‖deriv ((criticalIter d (Ψ μ))^[p*k]) (B μ)‖ → ∀σ,Tendsto (fun t=>Y σ t μ) atTop (𝓝 (B μ))):=by
  dsimp only
  intro μ hμ
  let Y:=tail (p*k) (fun σ τ μ=>dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) τ) g j
  have hnN:p*k≤(N+2)*(p*k):=Nat.le_mul_of_pos_left _ (by omega)
  have hDom:∀t:ℝ,t≤((p*k:ℕ):ℝ) → greenPotential d (Ψ μ) 0<(d:ℝ)^(-t):=fun t ht=>A.rayDom (hSD hμ) (ht.trans (by exact_mod_cast hnN))
  have hC:∀σ,ContinuousOn (fun t=>Y σ t μ) (Ioi 0):=fun σ=>
    (tail_cont T hSo hSc σ).comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hμ,ht⟩)
  have hG:∀(σ:Bool)(t:ℝ),0<t → greenPotential d (Ψ μ) (Y σ t μ)=(d:ℝ)^(-t):=by
    intro σ t ht
    exact tail_green T A.hd (fun s hs σ τ _ hτ=>depthPoint_green A.hd (A.rayDom (hSD hs) (hτ.trans (by exact_mod_cast hnN)))) σ hμ ht
  have hBack:∀(σ:Bool)(t:ℝ),0<t → (criticalIter d (Ψ μ))^[p*k] (Y σ (t+((p*k:ℕ):ℝ)) μ)=Y σ t μ:=fun σ t ht=>tail_back T σ hμ ht
  have hInit:∀(σ:Bool)(t:ℝ),0<t → t≤((p*k:ℕ):ℝ) → Y σ t μ=dynamicalDepthPoint d A.hd (Ψ μ) (pairAngle a b σ) t:=fun σ t _ ht=>tail_known T σ hμ (ht.trans (by exact_mod_cast hnN))
  exact ⟨hC,hG,hBack,hInit,fun hm σ=>actual_captured_ray_eq_ordinary A.hd A.hn hm (hPer σ) (hC σ) (hG σ) (hBack σ) (hInit σ),
    fun hRep σ=>actual_captured_tails_land T hSo hSc hμ σ (((differentiable_criticalIter d (Ψ μ)).iterate (p*k)) (B μ)).hasDerivAt hRep⟩

end GeneralMultibrot.ActualContain
