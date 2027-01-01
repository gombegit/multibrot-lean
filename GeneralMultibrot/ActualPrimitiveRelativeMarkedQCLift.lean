/- Actual relative postcritical QC lift preserving the same marked
asymptotic tangent-one homotopy throughout. The topological lifting
and QC distortion are exactly the existing relative-lift proof. -/
module
public import GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
public import GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
open GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
namespace GeneralMultibrot.ActualPrimitiveRelativeMarkedQCLift
set_option maxHeartbeats 4200000
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
theorem actual_relative_marked_tangent_qc_lift {d:ℕ}(hd:2≤d){a c:ℂ}{H J:ℂ→ℂ}
    {β:BeltramiCoeff}(hJ:IsQCAnalytic J β)
    (hEq:∀z,criticalIter d c (J z)=H (criticalIter d a z))
    (A:Relative d a c H J)(hAT:UniformTangentOne A.P):
    ∃L:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic L γ∧γ.K≤β.K∧
      (∀z,criticalIter d c (L z)=J (criticalIter d a z))∧
      ∃A':Relative d a c J L,UniformTangentOne A'.P:=by
  have h0I:(0:ℝ)∈I:=by simp
  have h1I:(1:ℝ)∈I:=by simp
  have hValue:∀t∈I,A.P (t,a)=c:=by
    intro t ht
    simpa only[criticalOrbit_one_of_pos (by omega : 0<d)] using A.marks t ht 1
  have hJ0:J 0=0:=by rw[←A.finish];simpa using A.marks 1 h1I 0
  let T:=hJ.1.1.homeomorph J
  have hT:(⇑T:ℂ→ℂ)=J:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hT0:T 0=0:=by rw[hT];exact hJ0
  have hInv0:T.symm 0=0:=by
    apply T.injective
    rw[T.apply_symm_apply,hT0]
  obtain ⟨R,S,hRc,hSc,hR0,hS0,hRE,hSE,hRL,hRR,hRs,hSs⟩:=
    actual_global_moving_root_homeomorphisms (by omega : 0<d) continuousOn_const continuousOn_const
      A.Pc A.Qc A.left A.right hValue hJ.1.1.continuous T.symm.continuous
      hJ0 hInv0
      (fun z=>by rw[←hT];exact T.symm_apply_apply z)
      (fun z=>by rw[←hT];exact T.apply_symm_apply z)
      (fun z=>(hEq z).trans (A.start _).symm)
  have hMarks:∀t∈I,∀j:ℕ,R (t,criticalOrbit d a j)=criticalOrbit d c j:=by
    intro t ht j
    let z:=criticalOrbit d a j
    let w:=criticalOrbit d c j
    have hInitial:J z=w:=(A.finish _).symm.trans (A.marks 1 h1I j)
    have hCases:(z=0∧∀u∈I,w=0)∨(∀u∈I,w≠0):=by
      by_cases hz:w=0
      · exact Or.inl ⟨hJ.1.1.injective (hInitial.trans (hz.trans hJ0.symm)),fun u hu=>hz⟩
      · exact Or.inr (fun u hu=>hz)
    exact actual_global_root_preserves_mark (by omega : 0<d) hRc hR0 (z:=z)
      (g:=fun q=>A.P (q.1,criticalIter d a q.2))
      (fun u hu=>hRE u hu z) continuousOn_const
      (fun u hu=>by dsimp[z,w,criticalIter];rw[←criticalOrbit_succ,←criticalOrbit_succ,A.marks u hu (j+1)])
      ((hRs z).trans hInitial) hCases t ht
  let L:ℂ→ℂ:=fun z=>R (1,z)
  have hLc:Continuous L:=(continuousOn_univ (f:=L)).1
    (hRc.comp (f:=fun z:ℂ => ((1:ℝ),z)) (by fun_prop) (fun z hz=>⟨h1I,hz⟩))
  have hJL:∀z,criticalIter d c (L z)=J (criticalIter d a z):=by
    intro z;rw[show L z=R (1,z) from rfl,hRE 1 h1I,A.finish]
  have hJVal:J a=c:=by rw[←A.finish];exact hValue 1 h1I
  obtain ⟨γ,hγ,hKγ⟩:=actual_topological_polynomial_lift_qc hd hJ hJVal hLc (hR0 1 h1I) hJL
  have hT0' : TangentOne (fun z => R (0,z)) := by
    have he : (fun z => R (0,z)) = (fun z => A.P (1,z)) :=
      funext fun z => (hRs z).trans (A.finish z).symm
    rw [he]
    exact actual_uniform_tangent_one_slice hAT h1I
  have hRT : UniformTangentOne R :=
    actual_moving_polynomial_lift_uniform_tangent (by omega : 0 < d)
      (a:=a) (b:=fun _ => c) continuousOn_const hAT hRc hT0' hRE
  exact ⟨L,γ,hγ,hKγ,hJL,⟨R,S,hRc,hSc,hRL,hRR,hRs,fun _=>rfl,hMarks⟩,hRT⟩


end GeneralMultibrot.ActualPrimitiveRelativeMarkedQCLift
