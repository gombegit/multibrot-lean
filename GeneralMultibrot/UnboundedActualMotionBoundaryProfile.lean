/- Outer physical profile and characteristic roof for the true
captured-tail boundary. The only low-potential input is capture itself. -/
module
public import GeneralMultibrot.UnboundedActualMotionBoundaryLabels
public import GeneralMultibrot.ActualCharacteristicGapWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCharacteristicGapWidth
namespace GeneralMultibrot.UnboundedActualMotionBoundaryProfile
set_option maxHeartbeats 2200000

lemma depthPoint_phase_eq {d:ℕ}(hd:2≤d){c:ℂ}{s a b:ℝ}
    (h:greenPotential d c 0<(d:ℝ)^(-s))
    (he:dynamicalDepthPoint d hd c a s=dynamicalDepthPoint d hd c b s):
    phaseAngle a=phaseAngle b:=by
  have hA:greenPotential d c 0<(stripComplex ((d:ℝ)^(-s),a)).re:=h
  have hB:greenPotential d c 0<(stripComplex ((d:ℝ)^(-s),b)).re:=h
  have hh:=congrArg (globalPhi d hd c) he
  change globalPhi d hd c (logRay d hd c (stripComplex ((d:ℝ)^(-s),a)))=
    globalPhi d hd c (logRay d hd c (stripComplex ((d:ℝ)^(-s),b))) at hh
  rw [logRay_coordinate hd hA,logRay_coordinate hd hB] at hh
  obtain ⟨-,k,hk⟩:=(stripExp_fibers a b ((d:ℝ)^(-s)) ((d:ℝ)^(-s))).1 hh
  rw [hk,phaseAngle_add_int]

def pairAngle (A B:ℝ):Bool→ℝ
  | false=>A
  | true=>B

def roofProfile {d:ℕ}(hd:2≤d)(c:ℂ→ℂ)(A B:ℝ)(t:ℝ)(μ:ℂ):ℂ :=
  dynamicalDepthPoint d hd (c μ) (A+t*(B-A)) 0

/-- The roof and outer pieces are actual Böttcher rays of the chosen
two characteristic phases; separation follows from exact angle order.
The physical capture extends these profiles; all marked avoidance and
all deeper separation are derived, not assumed. -/
theorem actual_boundary_profile {d n N M j:ℕ}{S:Set ℂ}{c α:ℂ→ℂ}
    {U:ℂ→Set ℂ}{g:ℂ→ℂ→ℂ}(hd:2≤d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (T:TailInput d n N M j S c α
       (fun σ s μ=>dynamicalDepthPoint d hd (c μ) (pairAngle A B σ) s) U g)
    (hSo:IsOpen S)(hSc:Convex ℝ S)
    (hαD:DifferentiableOn ℂ α S)
    (hHigh:∀μ∈S,greenPotential d (c μ) 0<(d:ℝ)^(-(n:ℝ)))
    (hCrit:∀μ∈S,(d:ℝ)^M*greenPotential d (c μ) 0<1)
    {ιW:Type*}(w:ιW→ℂ→ℂ)
    (hwP:∀μ∈S,∀i,(criticalIter d (c μ))^[n] (w i μ)=w i μ)
    (hαW:∀μ∈S,∀i,α μ≠w i μ):
    Boundary d M S c
      (Lab.val (roofProfile hd c A B)
        (tail n (fun σ s μ=>dynamicalDepthPoint d hd (c μ) (pairAngle A B σ) s) g j) α) w:=by
  have hD:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hN:∀ μ∈S,∀s:ℝ,s≤n → greenPotential d (c μ) 0<(d:ℝ)^(-s):=
    fun μ hμ s hs=>(hHigh μ hμ).trans_le (Real.rpow_le_rpow_of_exponent_le hD.le (by linarith))
  have hG:∀μ∈S,∀ (σ:Bool)(s:ℝ),0<s → s≤n →
      greenPotential d (c μ) (dynamicalDepthPoint d hd (c μ) (pairAngle A B σ) s)=(d:ℝ)^(-s):=
    fun μ hμ σ s _ hs=>depthPoint_green hd (hN μ hμ s hs)
  have hI:∀μ∈S,∀ (σ σ':Bool)(s:ℝ),0<s → s≤n →
      dynamicalDepthPoint d hd (c μ) (pairAngle A B σ) s=
      dynamicalDepthPoint d hd (c μ) (pairAngle A B σ') s→σ=σ':=by
    intro μ hμ σ σ' s _ hs he
    have hh:=depthPoint_phase_eq hd (hN μ hμ s hs) he
    cases σ <;> cases σ' <;> simp only [pairAngle] at hh ⊢
    · exact False.elim (phaseAngle_ne_of_strict_turn hAB hB1 hh)
    · exact False.elim (phaseAngle_ne_of_strict_turn hAB hB1 hh.symm)
  have hCrit0:∀μ∈S,greenPotential d (c μ) 0<(d:ℝ)^(-(0:ℝ)):=
    fun μ hμ=>hN μ hμ 0 (Nat.cast_nonneg n)
  refine actual_boundary_labels T hd hSo hSc hG hI hαD ?_ ?_ ?_ ?_ w hwP hαW
  · intro t ht
    exact depthPoint_differentiableOn hd hSo T.c_holo (A+t*(B-A)) 0 hCrit0
  · intro μ hμ t ht
    simpa [roofProfile] using (depthPoint_green hd (θ:=A+t*(B-A)) (hCrit0 μ hμ))
  · intro μ hμ t ht u hu he
    have hphase:=depthPoint_phase_eq hd (hCrit0 μ hμ) he
    have hD':0<B-A:=by linarith
    rcases lt_trichotomy t u with htu|htu|htu
    · exact False.elim (phaseAngle_ne_of_strict_turn
        (by nlinarith [mul_pos (sub_pos.2 htu) hD']) (by nlinarith [mul_nonneg ht.1 hD'.le,mul_nonneg (sub_nonneg.2 hu.2) hD'.le,hB1]) hphase)
    · exact htu
    · exact False.elim (phaseAngle_ne_of_strict_turn
        (by nlinarith [mul_pos (sub_pos.2 htu) hD']) (by nlinarith [mul_nonneg hu.1 hD'.le,mul_nonneg (sub_nonneg.2 ht.2) hD'.le,hB1]) hphase.symm)
  · intro μ hμ i hi hMi
    unfold criticalOrbit
    rw [greenPotential_iterate d hd]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD.le hMi) (greenPotential_nonneg d hd (c μ) 0)).trans_lt (hCrit μ hμ)

end GeneralMultibrot.UnboundedActualMotionBoundaryProfile
