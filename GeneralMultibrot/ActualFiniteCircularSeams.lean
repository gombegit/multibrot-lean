/-
Private general-degree Multibrot. Extension of the already
verified QCCircularSeams ACL theorem to an arbitrary finite
family of physical circles (including radius zero). This is
used for the exact log-cone sewing, whose normalized physical
map is smooth away from the two seam circles and possibly the
filled origin. Every real horizontal/vertical line crosses
only finitely many seams, giving the true global weak gradient.
-/
module
public import GeneralMultibrot.QCCircularSeams

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
noncomputable section
namespace GeneralMultibrot.ActualFiniteCircularSeams
open GeneralMultibrot.QCCircularSeams
open scoped ENNReal
theorem actual_weak_gradient_off_finite_circles {f:ℂ→ℂ} {K:NNReal} (hLip:LipschitzWith K f)
    (S:Finset ℝ) (hd:∀z:ℂ,‖z‖∉S→DifferentiableAt ℝ f z) :
    NoWanderingDomains.MemW12loc f := by
  let gx : ℂ→ℂ := fun z=>fderiv ℝ f z 1
  let gy : ℂ→ℂ := fun z=>fderiv ℝ f z I
  have hxb : ∀z:ℂ,‖gx z‖≤(K:ℝ) := by
    intro z
    have hu := (fderiv ℝ f z).le_opNorm (1:ℂ)
    simpa [gx] using hu.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _))
  have hyb : ∀z:ℂ,‖gy z‖≤(K:ℝ) := by
    intro z
    have hu := (fderiv ℝ f z).le_opNorm I
    simpa [gy] using hu.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _))
  obtain ⟨hxL,hxI⟩ := bounded_measurable_local_L2 (measurable_fderiv_apply_const ℝ f (1:ℂ)) hxb
  obtain ⟨hyL,hyI⟩ := bounded_measurable_local_L2 (measurable_fderiv_apply_const ℝ f I) hyb
  have hfI : LocallyIntegrable f := hLip.continuous.locallyIntegrable
  have hfL := GeneralMultibrot.RigidityLocalQC.continuous_memLpLoc hLip.continuous
  have hACLx : NoWanderingDomains.ACLHorizontal f gx := by
    filter_upwards with y
    have hline : LipschitzWith 1 (fun t:ℝ=>(⟨t,y⟩:ℂ)) := by
      refine LipschitzWith.of_dist_le_mul ?_
      intro x t
      rw [NNReal.coe_one,one_mul,dist_eq_norm,Real.dist_eq]
      have he : ((⟨x,y⟩:ℂ)-⟨t,y⟩)=((x-t:ℝ):ℂ) := by apply Complex.ext <;> simp
      rw [he,Complex.norm_real,Real.norm_eq_abs]
    have hAC := hLip.comp hline
    refine ⟨fun p q=>(hAC.lipschitzOnWith (s:=uIcc p q)).absolutelyContinuousOnInterval,?_⟩
    have hfinit:{t:ℝ|‖(⟨t,y⟩:ℂ)‖∈S}.Finite:=by
      have he:{t:ℝ|‖(⟨t,y⟩:ℂ)‖∈S}=⋃r:(S:Set ℝ),{t:ℝ|‖(⟨t,y⟩:ℂ)‖=r.1}:=by
        ext t;constructor
        · intro ht;exact mem_iUnion.mpr ⟨⟨_,ht⟩,rfl⟩
        · intro ht
          obtain ⟨r,hr⟩:=mem_iUnion.mp ht
          have he:‖(⟨t,y⟩:ℂ)‖=r.1:=hr
          change ‖(⟨t,y⟩:ℂ)‖∈S
          rw [he];exact r.2
      rw [he]
      exact finite_iUnion fun r=>horizontal_circle_finite y r.1
    have hae:∀ᵐ t:ℝ,‖(⟨t,y⟩:ℂ)‖∉S:=ae_iff.mpr (by
      simpa only [not_not] using hfinit.measure_zero volume)
    filter_upwards [hae] with t ht
    exact horizontal_of_real_deriv (hd _ ht)
  have hACLy : NoWanderingDomains.ACLVertical f gy := by
    filter_upwards with x
    have hline : LipschitzWith 1 (fun t:ℝ=>(⟨x,t⟩:ℂ)) := by
      refine LipschitzWith.of_dist_le_mul ?_
      intro y t
      rw [NNReal.coe_one,one_mul,dist_eq_norm,Real.dist_eq]
      have he : ((⟨x,y⟩:ℂ)-⟨x,t⟩)=((y-t:ℝ):ℂ)*I := by apply Complex.ext <;> simp
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    have hAC := hLip.comp hline
    refine ⟨fun p q=>(hAC.lipschitzOnWith (s:=uIcc p q)).absolutelyContinuousOnInterval,?_⟩
    have hfinit:{t:ℝ|‖(⟨x,t⟩:ℂ)‖∈S}.Finite:=by
      have he:{t:ℝ|‖(⟨x,t⟩:ℂ)‖∈S}=⋃r:(S:Set ℝ),{t:ℝ|‖(⟨x,t⟩:ℂ)‖=r.1}:=by
        ext t;constructor
        · intro ht;exact mem_iUnion.mpr ⟨⟨_,ht⟩,rfl⟩
        · intro ht
          obtain ⟨r,hr⟩:=mem_iUnion.mp ht
          have he:‖(⟨x,t⟩:ℂ)‖=r.1:=hr
          change ‖(⟨x,t⟩:ℂ)‖∈S
          rw [he];exact r.2
      rw [he]
      exact finite_iUnion fun r=>vertical_circle_finite x r.1
    have hae:∀ᵐ t:ℝ,‖(⟨x,t⟩:ℂ)‖∉S:=ae_iff.mpr (by
      simpa only [not_not] using hfinit.measure_zero volume)
    filter_upwards [hae] with t ht
    exact vertical_of_real_deriv (hd _ ht)
  exact NoWanderingDomains.memWklocP_one_of_acl hfL hxL hyL hfI hxI hyI hACLx hACLy

/-- Global analytic QC from the true off-seam differential bound. -/
theorem actual_qc_of_lipschitz_off_finite_circles {f:ℂ→ℂ} {K:NNReal}
    (hH:IsHomeomorph f) (hLip:LipschitzWith K f)
    (S:Finset ℝ) {k:ℝ} (hk:0≤k) (hk1:k<1)
    (hd:∀z:ℂ,‖z‖∉S→DifferentiableAt ℝ f z ∧
      NoWanderingDomains.dz f z≠0 ∧
      ‖NoWanderingDomains.dzbar f z‖≤k*‖NoWanderingDomains.dz f z‖) :
    ∃ μ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic f μ := by
  have hOff:∀ᵐ z:ℂ,‖z‖∉S:=by
    have he:{z:ℂ|‖z‖∈S}=⋃r:(S:Set ℝ),sphere (0:ℂ) r.1:=by
      ext z;constructor
      · intro hz;exact mem_iUnion.mpr ⟨⟨_,hz⟩,by simp [dist_zero_right]⟩
      · intro hz;obtain ⟨r,hr⟩:=mem_iUnion.mp hz
        have h:‖z‖=r.1:=by simpa [dist_zero_right] using hr
        change ‖z‖∈S
        rw [h];exact r.2
    rw [ae_iff]
    simp only [not_not]
    rw [he]
    exact measure_iUnion_null fun r=>Measure.addHaar_sphere volume (0:ℂ) r.1
  let μ : ℂ→ℂ := fun z=>NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z
  have hDz : Measurable (NoWanderingDomains.dz f) := by
    unfold NoWanderingDomains.dz
    fun_prop (disch := exact measurable_fderiv_apply_const ℝ f _)
  have hDbar : Measurable (NoWanderingDomains.dzbar f) := by
    unfold NoWanderingDomains.dzbar
    fun_prop (disch := exact measurable_fderiv_apply_const ℝ f _)
  have hμ : Measurable μ := hDbar.div hDz
  have hμb : ∀ᵐ z:ℂ,‖μ z‖≤k := by
    filter_upwards [hOff] with z hzOff
    have hh := hd z hzOff
    change ‖NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z‖≤k
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hh.2.1)]
    exact hh.2.2
  obtain ⟨B,hB⟩ := GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ hk1 hμb
  have hSob := actual_weak_gradient_off_finite_circles hLip S (fun z hzOff=>(hd z hzOff).1)
  refine ⟨B,⟨hH,?_⟩,hSob,?_⟩
  · filter_upwards [hOff] with z hzOff
    rw [NoWanderingDomains.det_fderiv_eq_wirtinger]
    have hh := hd z hzOff
    have hp : 0<‖NoWanderingDomains.dz f z‖ := norm_pos_iff.mpr hh.2.1
    have hlt : ‖NoWanderingDomains.dzbar f z‖<‖NoWanderingDomains.dz f z‖ :=
      hh.2.2.trans_lt (by nlinarith)
    nlinarith [norm_nonneg (NoWanderingDomains.dzbar f z)]
  · filter_upwards [hOff] with z hzOff
    rw [hB]
    change _=(NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z)*NoWanderingDomains.dz f z
    exact (div_mul_cancel₀ _ (hd z hzOff).2.1).symm

end GeneralMultibrot.ActualFiniteCircularSeams
