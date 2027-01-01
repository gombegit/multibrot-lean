/- Relative QC pullbacks of actual full postcritical isotopies do not
need exterior normalization when the desired census allows the
finite monic rotation ambiguity. The correct topological lift is
proved QC by comparison with the existing actual polynomial QC lift. -/
module
public import GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
public import GeneralMultibrot.ActualAKLSPolynomialQCLift

@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
open GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
set_option maxHeartbeats 4000000
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1

theorem actual_topological_polynomial_lift_qc {d:ℕ}(hd:2≤d){a c:ℂ}{H L:ℂ→ℂ}
    {β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hValue:H a=c)
    (hL:Continuous L)(hL0:L 0=0)
    (hEq:∀z,criticalIter d c (L z)=H (criticalIter d a z)):
    ∃γ:BeltramiCoeff,IsQCAnalytic L γ∧γ.K≤β.K:=by
  obtain ⟨J,βJ,hJ,hJK,hJ0,hJE,hDeck⟩:=actual_polynomial_QC_lift hd hH hValue
  have hJ1:J 1≠0:=fun he=>one_ne_zero (hJ.1.1.injective (he.trans hJ0.symm))
  have hEq1:= (hEq 1).trans (hJE 1).symm
  obtain ⟨ζ,⟨hζ,hζ1⟩,_⟩:=(criticalIter_eq_iff_rotation hJ1).1 hEq1
  have hζ0:ζ≠0:=by intro h;rw[h,zero_pow (by omega : d≠0)] at hζ;exact zero_ne_one hζ
  have hP:IsPreconnected ({0}:Set ℂ)ᶜ:=(isConnected_compl_singleton_of_one_lt_rank
    (by rw[Complex.rank_real_complex];norm_num) (0:ℂ)).isPreconnected
  have hA:∀z, z∈({0}:Set ℂ)ᶜ→H (criticalIter d a z)≠c:=by
    intro z hz he
    have hf:criticalIter d a z=a:=hH.1.1.injective (he.trans hValue.symm)
    have hp:z^d=0:=by simpa[criticalIter] using hf
    exact hz ((pow_eq_zero_iff (by omega : d≠0)).1 hp)
  have hOn:=moving_parameter_roots_eqOn (by omega : 0<d) hP hL.continuousOn
    (r' := fun z => ζ * J z) (continuous_const.mul hJ.1.1.continuous).continuousOn
    (c:=fun _=>c) (g:=fun z=>H (criticalIter d a z))
    (fun z hz=>hEq z)
    (fun z hz=>by rw[criticalIter_rotation d c _ _ hζ];exact hJE z)
    hA (show (1:ℂ)∈({0}:Set ℂ)ᶜ by simp) hζ1
  have hAll:L=(fun z=>ζ*J z):=by
    funext z
    by_cases hz:z=0
    · simp[hz,hL0,hJ0]
    · exact hOn hz
  obtain ⟨βζ,hQcζ,hKζ⟩:=actual_affine_QC_one hζ0 0
  obtain ⟨γ,hγ,hγK⟩:=actual_qc_comp_bound hQcζ hJ
  have he:L=(fun z=>ζ*z+(0:ℂ))∘J:=by simpa[Function.comp_def] using hAll
  refine ⟨γ,he.symm ▸ hγ,hγK.trans ?_⟩
  calc
    βζ.K*βJ.K≤1*βJ.K:=mul_le_mul_of_nonneg_right hKζ (by linarith[βJ.one_le_K])
    _≤β.K:=by simpa using hJK

structure Relative (d:ℕ)(a c:ℂ)(H J:ℂ→ℂ) where
  P:ℝ × ℂ→ℂ
  Q:ℝ × ℂ→ℂ
  Pc:ContinuousOn P (I×ˢuniv)
  Qc:ContinuousOn Q (I×ˢuniv)
  left:∀t∈I,∀z,Q (t,P (t,z))=z
  right:∀t∈I,∀z,P (t,Q (t,z))=z
  start:∀z,P (0,z)=H z
  finish:∀z,P (1,z)=J z
  marks:∀t∈I,∀j:ℕ,P (t,criticalOrbit d a j)=criticalOrbit d c j

theorem actual_relative_unnormalized_qc_lift {d:ℕ}(hd:2≤d){a c:ℂ}{H J:ℂ→ℂ}
    {β:BeltramiCoeff}(hJ:IsQCAnalytic J β)
    (hEq:∀z,criticalIter d c (J z)=H (criticalIter d a z))
    (A:Relative d a c H J):
    ∃L:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic L γ∧γ.K≤β.K∧
      (∀z,criticalIter d c (L z)=J (criticalIter d a z))∧
      Nonempty (Relative d a c J L):=by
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
  exact ⟨L,γ,hγ,hKγ,hJL,⟨⟨R,S,hRc,hSc,hRL,hRR,hRs,fun _=>rfl,hMarks⟩⟩⟩

end GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
