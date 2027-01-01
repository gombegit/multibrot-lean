/- Collision-free exact moving boundary of the actual characteristic
cap, including continued low-potential rays. Degree d is explicit.
Adapted from pinned Kurik Transport123 Tails.bdry. -/
module
public import GeneralMultibrot.UnboundedActualTailBoundary
public import GeneralMultibrot.UnboundedActualCapMotionLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualCapturedTailContinuity
open GeneralMultibrot.UnboundedActualTailBoundary
open GeneralMultibrot.UnboundedActualCapMotionLift
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.UnboundedActualMotionBoundaryLabels
set_option maxHeartbeats 2500000

inductive Lab
  | cap (t:Icc (0:ℝ) 1)
  | side (σ:Bool)(s:Ioi (0:ℝ))
  | vertex

def Lab.val (κ:ℝ→ℂ→ℂ)(Y:Bool→ℝ→ℂ→ℂ)(α:ℂ→ℂ):Lab→ℂ→ℂ
  | .cap t=>κ t
  | .side σ s=>Y σ s
  | .vertex=>α

structure Boundary {ι ιW:Type*}(d M:ℕ)(S:Set ℂ)(c:ℂ→ℂ)
    (Γ:ι→ℂ→ℂ)(w:ιW→ℂ→ℂ):Prop where
  diff:∀a,DifferentiableOn ℂ (Γ a) S
  inj:∀ μ∈S,Injective (fun a=>Γ a μ)
  ne_w:∀a μ,μ∈S→∀i,Γ a μ≠w i μ
  ne_z:∀a μ,μ∈S→∀j,0<j→j≤M→Γ a μ≠criticalOrbit d (c μ) j

/-- The vertex and other genuine periodic marks have Green value zero
regardless of whether the full critical orbit is bounded. -/
lemma green_zero_of_periodic {d n:ℕ}(hd:2≤d)(hn:0<n){c z:ℂ}
    (h:(criticalIter d c)^[n] z=z):greenPotential d c z=0:=by
  have hG:=greenPotential_iterate d hd c z n
  rw [h] at hG
  have hp:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega)
  have hz: ((d:ℝ)^n-1)*greenPotential d c z=0:=by linarith
  exact (mul_eq_zero.1 hz).resolve_left (sub_pos.2 hp).ne'


section Tail
variable {d n N M j:ℕ}{S:Set ℂ}{c α:ℂ→ℂ}{y:Bool→ℝ→ℂ→ℂ}
  {U:ℂ→Set ℂ}{g:ℂ→ℂ→ℂ}
variable (B:TailInput d n N M j S c α y U g)
include B

theorem actual_boundary_labels (hd:2≤d)(hSo:IsOpen S)(hSc:Convex ℝ S)
    (hG:∀μ∈S,∀ (σ:Bool)(s:ℝ),0<s → s≤n → greenPotential d (c μ) (y σ s μ)=(d:ℝ)^(-s))
    (hI:∀μ∈S,∀ (σ σ':Bool)(s:ℝ),0<s → s≤n → y σ s μ=y σ' s μ → σ=σ')
    (hαD:DifferentiableOn ℂ α S)
    {κ:ℝ→ℂ→ℂ}(hκD:∀t∈Icc (0:ℝ) 1,DifferentiableOn ℂ (κ t) S)
    (hκG:∀μ∈S,∀t∈Icc (0:ℝ) 1,greenPotential d (c μ) (κ t μ)=1)
    (hκI:∀μ∈S,InjOn (fun t=>κ t μ) (Icc (0:ℝ) 1))
    (hCrit:∀μ∈S,∀j,0<j→j≤M → greenPotential d (c μ) (criticalOrbit d (c μ) j)<1)
    {ιW:Type*}(w:ιW→ℂ→ℂ)
    (hwP:∀μ∈S,∀i,(criticalIter d (c μ))^[n] (w i μ)=w i μ)
    (hαW:∀μ∈S,∀i,α μ≠w i μ):
    Boundary d M S c (Lab.val κ (tail n y g j) α) w:=by
  have hαG:∀ μ∈S,greenPotential d (c μ) (α μ)=0:=by
    intro μ hμ
    have hc:=B.capture μ hμ
    apply green_zero_of_periodic hd B.hn
    have hh:=hc.inv _ hc.mem
    rwa [hc.fix] at hh
  have hwG:∀ μ∈S,∀i,greenPotential d (c μ) (w i μ)=0:=
    fun μ hμ i=>green_zero_of_periodic hd B.hn (hwP μ hμ i)
  have hGT:∀ μ∈S,∀σ,∀s:Ioi (0:ℝ),greenPotential d (c μ) (tail n y g j σ s μ)=(d:ℝ)^(-(s:ℝ)):=
    fun μ hμ σ s=>tail_green B hd hG σ hμ s.2
  have hD:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hlt:∀s:Ioi (0:ℝ),(d:ℝ)^(-(s:ℝ))<1:=
    fun s=>Real.rpow_lt_one_of_one_lt_of_neg hD (neg_lt_zero.2 s.2)
  have hpos:∀s:ℝ,0<(d:ℝ)^(-s):=fun s=>by positivity
  refine ⟨?_,?_,?_,?_⟩
  · rintro (t | ⟨σ,s⟩ | _)
    · exact hκD t t.2
    · exact tail_holo B hSo hSc σ s.2
    · exact hαD
  · intro μ hμ
    rintro (t|⟨σ,s⟩|_) (t'|⟨σ',s'⟩|_) e
    · exact congrArg Lab.cap (Subtype.ext (hκI μ hμ t.2 t'.2 e))
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hGT μ hμ σ' s'] at hh
      exact False.elim ((hlt s').ne' hh)
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hαG μ hμ] at hh
      exact False.elim (one_ne_zero hh)
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hκG μ hμ t' t'.2] at hh
      exact False.elim ((hlt s).ne hh)
    · obtain ⟨hσ,hs⟩:=tail_labels_injective B hd hG hI hμ s.2 s'.2 e
      rw [hσ,Subtype.ext hs]
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hαG μ hμ] at hh
      exact False.elim ((hpos s).ne' hh)
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hαG μ hμ,hκG μ hμ t' t'.2] at hh
      exact False.elim (one_ne_zero hh.symm)
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hαG μ hμ,hGT μ hμ σ' s'] at hh
      exact False.elim ((hpos s').ne' hh.symm)
    · rfl
  · rintro (t|⟨σ,s⟩|_) μ hμ i e
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hwG μ hμ i] at hh
      exact one_ne_zero hh
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hwG μ hμ i] at hh
      exact (hpos s).ne' hh
    · exact hαW μ hμ i e
  · rintro (t|⟨σ,s⟩|_) μ hμ i hi hMi e
    · have hh:=congrArg (greenPotential d (c μ)) e
      simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2] at hh
      exact (hCrit μ hμ i hi hMi).ne hh.symm
    · exact tail_ne_z B σ hμ s.2 (by omega) hMi e
    · exact B.U_avoid μ hμ i hi hMi (by rw [← e];exact (B.capture μ hμ).mem)

end Tail
end GeneralMultibrot.UnboundedActualMotionBoundaryLabels
