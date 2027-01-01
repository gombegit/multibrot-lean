/- For all parameters in the actual connected hyperbolic interior, the full ordinary exterior characteristic sides and roof are genuine holomorphic distinct moving points. No capture or local-connectivity assumption enters. The proof is the Green-potential/phase argument of the already verified terminal boundary, but here every depth is regular. -/
module
public import GeneralMultibrot.UnboundedActualMotionBoundaryProfile
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels GeneralMultibrot.UnboundedActualMotionBoundaryProfile
namespace GeneralMultibrot.ActualContain
set_option maxHeartbeats 1000000

/-- A true marked ordinary boundary motion on any open chart of bounded
critical orbit. Noncoincidence of the periodic vertex with the finite
marked orbit is the only zero-potential separation hypothesis. -/
theorem actual_interior_boundary {d n M:ℕ}{S:Set ℂ}{c α:ℂ → ℂ}
    (hd:2≤d)(hn:0<n)(hSo:IsOpen S)(hc:DifferentiableOn ℂ c S)
    (hM:∀μ∈S,c μ∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hαD:DifferentiableOn ℂ α S)(hαP:∀μ∈S,(criticalIter d (c μ))^[n] (α μ)=α μ)
    {ιW:Type*}(w:ιW → ℂ → ℂ)(hwP:∀μ∈S,∀i,(criticalIter d (c μ))^[n] (w i μ)=w i μ)
    (hαW:∀μ∈S,∀i,α μ≠w i μ)(hαZ:∀μ∈S,∀j:ℕ,0<j → j≤M → α μ≠criticalOrbit d (c μ) j):
    Boundary d M S c (Lab.val (roofProfile hd c A B)
      (fun σ s μ=>dynamicalDepthPoint d hd (c μ) (pairAngle A B σ) s) α) w:=by
  let Y:Bool → ℝ → ℂ → ℂ:=fun σ s μ=>dynamicalDepthPoint d hd (c μ) (pairAngle A B σ) s
  let κ:=roofProfile hd c A B
  have hD:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hN:∀μ∈S,∀s:ℝ,greenPotential d (c μ) 0<(d:ℝ)^(-s):=by
    intro μ hμ s;rw [greenPotential_zero_of_mem hd (hM μ hμ)];positivity
  have hαG:∀μ∈S,greenPotential d (c μ) (α μ)=0:=fun μ hμ=>green_zero_of_periodic hd hn (hαP μ hμ)
  have hwG:∀μ∈S,∀i,greenPotential d (c μ) (w i μ)=0:=fun μ hμ i=>green_zero_of_periodic hd hn (hwP μ hμ i)
  have hZG:∀μ∈S,∀j:ℕ,greenPotential d (c μ) (criticalOrbit d (c μ) j)=0:=by
    intro μ hμ j;unfold criticalOrbit;rw [greenPotential_iterate d hd,greenPotential_zero_of_mem hd (hM μ hμ),mul_zero]
  have hGT:∀μ∈S,∀σ,∀s:Ioi (0:ℝ),greenPotential d (c μ) (Y σ s μ)=(d:ℝ)^(-(s:ℝ)):=
    fun μ hμ σ s=>depthPoint_green hd (hN μ hμ s)
  have hκG:∀μ∈S,∀t∈Icc (0:ℝ) 1,greenPotential d (c μ) (κ t μ)=1:=by
    intro μ hμ t ht;simpa [κ,roofProfile] using (depthPoint_green hd (θ:=A+t*(B-A)) (hN μ hμ 0))
  have hκI:∀μ∈S,InjOn (fun t=>κ t μ) (Icc (0:ℝ) 1):=by
    intro μ hμ t ht u hu he
    have hphase:=depthPoint_phase_eq hd (hN μ hμ 0) he
    have hD':0<B-A:=by linarith
    rcases lt_trichotomy t u with htu|htu|htu
    · exact False.elim (phaseAngle_ne_of_strict_turn
        (by nlinarith [mul_pos (sub_pos.2 htu) hD']) (by nlinarith [mul_nonneg ht.1 hD'.le,mul_nonneg (sub_nonneg.2 hu.2) hD'.le,hB1]) hphase)
    · exact htu
    · exact False.elim (phaseAngle_ne_of_strict_turn
        (by nlinarith [mul_pos (sub_pos.2 htu) hD']) (by nlinarith [mul_nonneg hu.1 hD'.le,mul_nonneg (sub_nonneg.2 ht.2) hD'.le,hB1]) hphase.symm)
  have hI:∀μ∈S,∀σ σ':Bool,∀s s':Ioi (0:ℝ),Y σ s μ=Y σ' s' μ → σ=σ'∧s=s':=by
    intro μ hμ σ σ' s s' he
    have hg:=congrArg (greenPotential d (c μ)) he
    rw [hGT μ hμ σ s,hGT μ hμ σ' s'] at hg
    have hs:s=s':=Subtype.ext (neg_injective ((Real.strictMono_rpow_of_base_gt_one hD).injective hg))
    subst s'
    have hp:=depthPoint_phase_eq hd (hN μ hμ s) he
    refine ⟨?_,rfl⟩
    cases σ <;> cases σ' <;> simp only [pairAngle] at hp ⊢
    · exact False.elim (phaseAngle_ne_of_strict_turn hAB hB1 hp)
    · exact False.elim (phaseAngle_ne_of_strict_turn hAB hB1 hp.symm)
  have hlt:∀s:Ioi (0:ℝ),(d:ℝ)^(-(s:ℝ))<1:=fun s=>Real.rpow_lt_one_of_one_lt_of_neg hD (neg_lt_zero.2 s.2)
  have hpos:∀s:ℝ,0<(d:ℝ)^(-s):=fun _=>by positivity
  change Boundary d M S c (Lab.val κ Y α) w
  refine ⟨?_,?_,?_,?_⟩
  · rintro (t | ⟨σ,s⟩ | _)
    · exact depthPoint_differentiableOn hd hSo hc (A+t*(B-A)) 0 (fun μ hμ=>hN μ hμ 0)
    · exact depthPoint_differentiableOn hd hSo hc (pairAngle A B σ) s (fun μ hμ=>hN μ hμ s)
    · exact hαD
  · intro μ hμ
    rintro (t|⟨σ,s⟩|_) (t'|⟨σ',s'⟩|_) e
    · exact congrArg Lab.cap (Subtype.ext (hκI μ hμ t.2 t'.2 e))
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hGT μ hμ σ' s'] at hh
      exact False.elim ((hlt s').ne' hh)
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hαG μ hμ] at hh;exact False.elim (one_ne_zero hh)
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hκG μ hμ t' t'.2] at hh;exact False.elim ((hlt s).ne hh)
    · obtain ⟨hσ,hs⟩:=hI μ hμ σ σ' s s' e;rw [hσ,hs]
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hαG μ hμ] at hh;exact False.elim ((hpos s).ne' hh)
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hαG μ hμ,hκG μ hμ t' t'.2] at hh;exact False.elim (one_ne_zero hh.symm)
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hαG μ hμ,hGT μ hμ σ' s'] at hh;exact False.elim ((hpos s').ne' hh.symm)
    · rfl
  · rintro (t|⟨σ,s⟩|_) μ hμ i e
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hwG μ hμ i] at hh;exact one_ne_zero hh
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hwG μ hμ i] at hh;exact (hpos s).ne' hh
    · exact hαW μ hμ i e
  · rintro (t|⟨σ,s⟩|_) μ hμ i hi hMi e
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hκG μ hμ t t.2,hZG μ hμ i] at hh;exact one_ne_zero hh
    · have hh:=congrArg (greenPotential d (c μ)) e; simp only [Lab.val] at hh
      rw [hGT μ hμ σ s,hZG μ hμ i] at hh;exact (hpos s).ne' hh
    · exact hαZ μ hμ i hi hMi e

end GeneralMultibrot.ActualContain
