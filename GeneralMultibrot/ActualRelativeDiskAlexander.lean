/- Actual Alexander isotopy for a supported plane homeomorphism
and its transport to a finite union of genuine marked Jordan cells.
All fixed points outside the cells remain exactly fixed at every
time; no mapping-class theorem or isotopy hypothesis is used. -/
module
public import GeneralMultibrot.ActualRelativePostcriticalIsotopy

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRelativePostcriticalIsotopy
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
namespace GeneralMultibrot.ActualRelativeDiskAlexander
set_option maxHeartbeats 3500000

/-- A disk-supported homeomorphism contracts by the literal scaling
formula. Continuity at the collapsed time follows from bounded
motion in the same unit disk. -/
theorem actual_unit_disk_alexander (F:ℂ≃ₜℂ)
    (hOut:∀z:ℂ,1≤‖z‖→F z=z):
    ∃A:ℝ × ℂ→ℂ,ContinuousOn A (Icc 0 1 ×ˢ univ)∧
      (∀t∈Icc (0:ℝ) 1,Injective (fun z:ℂ=>A (t,z)))∧
      (∀z:ℂ,A (0,z)=z)∧(∀z:ℂ,A (1,z)=F z)∧
      ∀t∈Icc (0:ℝ) 1,∀z:ℂ,1≤‖z‖→A (t,z)=z:=by
  let A:ℝ × ℂ→ℂ:=fun x=>if x.1=0 then x.2 else (x.1:ℂ)*F (x.2/(x.1:ℂ))
  have hFmap(z:ℂ)(hz:‖z‖<1):‖F z‖<1:=by
    by_contra! h
    have he:F (F z)=F z:=hOut _ h
    exact hz.not_ge ((F.injective he) ▸ h)
  have hBound(t:ℝ)(ht:0≤t)(z:ℂ):‖A (t,z)-z‖≤2*t:=by
    by_cases he:t=0
    · subst t;simp [A]
    have ht':0<t:=lt_of_le_of_ne ht (Ne.symm he)
    have htc:(t:ℂ)≠0:=by exact_mod_cast he
    have hDiv:‖z/(t:ℂ)‖=‖z‖/t:=by rw [norm_div,norm_real,Real.norm_of_nonneg ht]
    by_cases hz:‖z‖<t
    · have hSmall:‖z/(t:ℂ)‖<1:=by rw [hDiv];exact (div_lt_one ht').2 hz
      have hImg:=hFmap _ hSmall
      have hA:‖A (t,z)‖<t:=by
        rw [show A (t,z)=(t:ℂ)*F (z/(t:ℂ)) from if_neg he,norm_mul,norm_real,Real.norm_of_nonneg ht]
        nlinarith
      exact (norm_sub_le _ _).trans (by linarith)
    · have hLarge:1≤‖z/(t:ℂ)‖:=by rw [hDiv];exact (one_le_div ht').2 (le_of_not_gt hz)
      have hAz:A (t,z)=z:=by rw [show A (t,z)=(t:ℂ)*F (z/(t:ℂ)) from if_neg he,
        hOut _ hLarge,mul_comm,div_mul_cancel₀ _ htc]
      rw [hAz,sub_self,norm_zero];positivity
  have hCont:ContinuousOn A (Icc 0 1 ×ˢ (univ:Set ℂ)):=by
    intro x hx
    by_cases h0:x.1=0
    · have hAx:A x=x.2:=if_pos h0
      rw [show ContinuousWithinAt A (Icc 0 1 ×ˢ (univ:Set ℂ)) x↔
        Tendsto A (𝓝[Icc 0 1 ×ˢ (univ:Set ℂ)] x) (𝓝 (A x)) from Iff.rfl,hAx]
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hT1:Tendsto (fun y:ℝ × ℂ=>y.1) (𝓝[Icc 0 1 ×ˢ (univ:Set ℂ)] x) (𝓝 0):=
        h0 ▸ continuous_fst.continuousAt.continuousWithinAt
      have hT2:Tendsto (fun y:ℝ × ℂ=>y.2) (𝓝[Icc 0 1 ×ˢ (univ:Set ℂ)] x) (𝓝 x.2):=
        continuous_snd.continuousAt.continuousWithinAt
      filter_upwards [hT1.eventually (Iio_mem_nhds (show 0<ε/4 by positivity)),
        hT2.eventually (ball_mem_nhds x.2 (show 0<ε/2 by positivity)),self_mem_nhdsWithin] with y hy1 hy2 hy
      rw [dist_eq_norm] at hy2
      have hh:‖A y-x.2‖≤‖A y-y.2‖+‖y.2-x.2‖:=by
        calc _ = ‖(A y-y.2)+(y.2-x.2)‖:=by congr 1;ring
             _ ≤ _ := norm_add_le _ _
      rw [dist_eq_norm]
      exact hh.trans_lt (by linarith [hBound y.1 hy.1.1 y.2])
    · have hN:{y:ℝ × ℂ|y.1≠0}∈𝓝 x:=
        ((isClosed_singleton.isOpen_compl).preimage continuous_fst).mem_nhds h0
      have hEq:A=ᶠ[𝓝 x](fun y:ℝ × ℂ=>(y.1:ℂ)*F (y.2/(y.1:ℂ))):=by
        filter_upwards [hN] with y hy;exact if_neg hy
      have hxc:(x.1:ℂ)≠0:=by exact_mod_cast h0
      have hC:ContinuousAt (fun y:ℝ × ℂ=>(y.1:ℂ)*F (y.2/(y.1:ℂ))) x:=by
        have htC:ContinuousAt (fun y:ℝ × ℂ=>(y.1:ℂ)) x:=by fun_prop
        exact htC.mul (F.continuous.continuousAt.comp (continuous_snd.continuousAt.div htC hxc))
      exact (hC.congr hEq.symm).continuousWithinAt
  refine ⟨A,hCont,?_,?_,?_,?_⟩
  · intro t ht z w he
    by_cases ht0:t=0
    · simpa [A,ht0] using he
    have htc:(t:ℂ)≠0:=by exact_mod_cast ht0
    simp only [A,ht0,if_false] at he
    have hEq:=F.injective (mul_left_cancel₀ htc he)
    exact (div_left_inj' htc).1 hEq
  · intro z;simp [A]
  · intro z;simp [A]
  · intro t ht z hz
    by_cases ht0:t=0
    · simp [A,ht0]
    have ht':0<t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htc:(t:ℂ)≠0:=by exact_mod_cast ht0
    have hLarge:1≤‖z/(t:ℂ)‖:=by
      rw [norm_div,norm_real,Real.norm_of_nonneg ht.1]
      exact (one_le_div ht').2 (ht.2.trans hz)
    rw [show A (t,z)=(t:ℂ)*F (z/(t:ℂ)) from if_neg ht0,hOut _ hLarge,mul_comm,div_mul_cancel₀ _ htc]

/-- Transport one Alexander contraction through a true global
plane coordinate. This gives a physical isotopy on a Jordan cell,
fixing every actual point in the cell's complement. -/
theorem actual_cell_alexander (E F:ℂ≃ₜℂ)
    (hOut:∀z∉E '' ball (0:ℂ) 1,F z=z):
    ∃P:ℝ × ℂ→ℂ,ContinuousOn P (Icc 0 1 ×ˢ univ)∧
      (∀t∈Icc (0:ℝ) 1,Injective (fun z:ℂ=>P (t,z)))∧
      (∀z:ℂ,P (0,z)=z)∧(∀z:ℂ,P (1,z)=F z)∧
      ∀t∈Icc (0:ℝ) 1,∀z∉E '' ball (0:ℂ) 1,P (t,z)=z:=by
  let F':ℂ≃ₜℂ:=E.trans (F.trans E.symm)
  have hF'(z:ℂ)(hz:1≤‖z‖):F' z=z:=by
    change E.symm (F (E z))=z
    rw [hOut _ (by
      rintro ⟨w,hw,he⟩
      exact hz.not_gt (E.injective he ▸ mem_ball_zero_iff.1 hw)),E.symm_apply_apply]
  obtain ⟨A,hAc,hAi,hA0,hA1,hAO⟩:=actual_unit_disk_alexander F' hF'
  let P:ℝ × ℂ→ℂ:=fun x=>E (A (x.1,E.symm x.2))
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · exact E.continuous.continuousOn.comp (hAc.comp
      (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)).continuousOn
      (fun x hx=>⟨hx.1,mem_univ _⟩)) (fun _ _=>mem_univ _)
  · intro t ht z w he
    exact E.symm.injective (hAi t ht (E.injective he))
  · intro z;change E (A (0,E.symm z))=z;rw [hA0,E.apply_symm_apply]
  · intro z;change E (A (1,E.symm z))=F z;rw [hA1];simp [F']
  · intro t ht z hz
    have hL:1≤‖E.symm z‖:=by
      by_contra! h
      exact hz ⟨_,mem_ball_zero_iff.2 h,E.apply_symm_apply _⟩
    change E (A (t,E.symm z))=z
    rw [hAO t ht _ hL,E.apply_symm_apply]

/-- A global comparison followed by any actual supported cell
difference gives the exact initial relative path, provided all
postcritical marks and high exterior points are outside that cell. -/
theorem actual_marked_path_single_cell {d:ℕ}(hd:2≤d){a b:ℂ}
    {s:ℝ}{H:ℂ→ℂ}(hH:Continuous H)(hHi:Injective H)
    (hCrit:∀j:ℕ,H (criticalOrbit d a j)=criticalOrbit d b j)
    (hExt:ExteriorMark d hd a b s H)(E F:ℂ≃ₜℂ)
    (hOut:∀z∉E '' ball (0:ℂ) 1,F z=z)
    (hP:∀j:ℕ,criticalOrbit d a j∉E '' ball (0:ℂ) 1)
    (hX:∀z:ℂ,s<greenPotential d a z→z∉E '' ball (0:ℂ) 1):
    MarkedPath d hd a b s H (H∘F):=by
  obtain ⟨A,hAc,hAi,hA0,hA1,hAO⟩:=actual_cell_alexander E F hOut
  let Q:ℝ × ℂ→ℂ:=H∘A
  refine ⟨Q,hH.continuousOn.comp hAc (fun _ _=>mem_univ _),?_,?_,?_,?_,?_⟩
  · intro t ht z w he;exact hAi t ht (hHi he)
  · intro z;change H (A (0,z))=H z;rw [hA0]
  · intro z;change H (A (1,z))=H (F z);rw [hA1]
  · intro t ht j
    change H (A (t,criticalOrbit d a j))=criticalOrbit d b j
    rw [hAO t ht _ (hP j),hCrit]
  · intro t ht z hz
    have he:Q (t,z)=H z:=by change H (A (t,z))=H z;rw [hAO t ht _ (hX z hz)]
    simpa only [he] using hExt z hz

end GeneralMultibrot.ActualRelativeDiskAlexander
