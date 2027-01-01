/-
A globally Lipschitz homeomorphism, complex-real differentiable with
positive orientation and controlled Wirtinger ratio off finitely many
circular seams, is analytically quasiconformal. The weak derivatives are
proved by the checked ACL ⇒ Sobolev theorem, not assumed.
-/
module
public import GeneralMultibrot.RigidityLocalQC
public import NoWanderingDomains.Analysis.Sobolev.AbsolutelyContinuousLines
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory Metric
open scoped ENNReal NNReal ComplexConjugate
open GeneralMultibrot.RigidityGlobalTransfer
noncomputable section
namespace GeneralMultibrot.QCCircularSeams
set_option maxHeartbeats 1000000

/-- Bounded measurable data have local L² and local integrability. -/
theorem bounded_measurable_local_L2 {u:ℂ→ℂ} (hm:Measurable u)
    {C:ℝ} (hb:∀z,‖u z‖≤C) :
    NoWanderingDomains.MemLpLocOn u 2 univ ∧ LocallyIntegrable u := by
  have hMem : ∀K:Set ℂ,IsCompact K→MemLp u 2 (volume.restrict K) := by
    intro K hK
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    apply (memLp_top_of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hb)).mono_exponent (by simp)
  exact ⟨fun K _ hK=>hMem K hK,locallyIntegrable_iff.mpr (fun K hK=>by
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hMem K hK).integrable (by norm_num))⟩

theorem horizontal_circle_finite (y r:ℝ) : {t:ℝ|‖(⟨t,y⟩:ℂ)‖=r}.Finite := by
  let S : Set ℝ := {t:ℝ|‖(⟨t,y⟩:ℂ)‖=r}
  by_cases hn:S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    apply ((Set.finite_singleton (-x)).insert x).subset
    intro t ht
    have he : ‖(⟨t,y⟩:ℂ)‖^2=‖(⟨x,y⟩:ℂ)‖^2 := by
      change ‖(⟨t,y⟩:ℂ)‖=r at ht
      change ‖(⟨x,y⟩:ℂ)‖=r at hx
      rw [ht,hx]
    simp only [Complex.sq_norm,Complex.normSq_apply] at he
    have hs : t^2=x^2 := by nlinarith
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hs)
  · rw [not_nonempty_iff_eq_empty] at hn
    rw [show {t:ℝ|‖(⟨t,y⟩:ℂ)‖=r}=∅ from hn]
    exact finite_empty

theorem vertical_circle_finite (x r:ℝ) : {t:ℝ|‖(⟨x,t⟩:ℂ)‖=r}.Finite := by
  apply (horizontal_circle_finite x r).subset
  intro t ht
  change ‖(⟨x,t⟩:ℂ)‖=r at ht
  change ‖(⟨t,x⟩:ℂ)‖=r
  have he : ‖(⟨x,t⟩:ℂ)‖=‖(⟨t,x⟩:ℂ)‖ := by
    apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    · simp only [Complex.sq_norm,Complex.normSq_apply]; nlinarith
    · simp only [Complex.sq_norm,Complex.normSq_apply]; nlinarith
  rwa [←he]

/-- Real directional derivatives on horizontal and vertical lines from
the actual ambient real differential at the point. -/
theorem horizontal_of_real_deriv {f:ℂ→ℂ} {x y:ℝ}
    (hd:DifferentiableAt ℝ f (⟨x,y⟩:ℂ)) :
    HasDerivAt (fun t:ℝ=>f (⟨t,y⟩:ℂ)) (fderiv ℝ f (⟨x,y⟩:ℂ) 1) x := by
  have hline : HasDerivAt (fun t:ℝ=>(⟨t,y⟩:ℂ)) (1:ℂ) x := by
    have he : (fun t:ℝ=>(⟨t,y⟩:ℂ))=(fun t:ℝ=>((t:ℂ)+(y:ℂ)*I)) := by
      funext t
      apply Complex.ext <;> simp
    rw [he]
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=x)).add_const ((y:ℂ)*I)
  exact HasFDerivAt.comp_hasDerivAt (l:=f) (f:=fun t:ℝ=>(⟨t,y⟩:ℂ)) x hd.hasFDerivAt hline

theorem vertical_of_real_deriv {f:ℂ→ℂ} {x y:ℝ}
    (hd:DifferentiableAt ℝ f (⟨x,y⟩:ℂ)) :
    HasDerivAt (fun t:ℝ=>f (⟨x,t⟩:ℂ)) (fderiv ℝ f (⟨x,y⟩:ℂ) I) y := by
  have hline : HasDerivAt (fun t:ℝ=>(⟨x,t⟩:ℂ)) I y := by
    have he : (fun t:ℝ=>(⟨x,t⟩:ℂ))=(fun t:ℝ=>((x:ℂ)+(t:ℂ)*I)) := by
      funext t
      apply Complex.ext <;> simp
    rw [he]
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=y)).mul_const I).const_add (x:ℂ)
  exact HasFDerivAt.comp_hasDerivAt (l:=f) (f:=fun t:ℝ=>(⟨x,t⟩:ℂ)) y hd.hasFDerivAt hline

/-- Lipschitz + real differentiability off circular seams gives the
actual global weak gradient, with no hidden smooth seam assumption. -/
theorem weak_gradient_of_lipschitz_off_circles {f:ℂ→ℂ} {K:ℝ≥0} (hLip:LipschitzWith K f)
    {a b:ℝ} (hd:∀z:ℂ,‖z‖≠a→‖z‖≠b→DifferentiableAt ℝ f z) :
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
    have hfinit := (horizontal_circle_finite y a).union (horizontal_circle_finite y b)
    have hae : ∀ᵐ t:ℝ, t∉({t:ℝ|‖(⟨t,y⟩:ℂ)‖=a}∪{t:ℝ|‖(⟨t,y⟩:ℂ)‖=b}) :=
      ae_iff.mpr (by
        rw [show {t:ℝ|¬t∉({t:ℝ|‖(⟨t,y⟩:ℂ)‖=a}∪{t:ℝ|‖(⟨t,y⟩:ℂ)‖=b})}=({t:ℝ|‖(⟨t,y⟩:ℂ)‖=a}∪{t:ℝ|‖(⟨t,y⟩:ℂ)‖=b}) by ext t; exact not_not]
        exact hfinit.measure_zero volume)
    filter_upwards [hae] with t ht
    have hta : ‖(⟨t,y⟩:ℂ)‖≠a := fun he=>ht (Or.inl he)
    have htb : ‖(⟨t,y⟩:ℂ)‖≠b := fun he=>ht (Or.inr he)
    exact horizontal_of_real_deriv (hd _ hta htb)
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
    have hfinit := (vertical_circle_finite x a).union (vertical_circle_finite x b)
    have hae : ∀ᵐ t:ℝ, t∉({t:ℝ|‖(⟨x,t⟩:ℂ)‖=a}∪{t:ℝ|‖(⟨x,t⟩:ℂ)‖=b}) :=
      ae_iff.mpr (by
        rw [show {t:ℝ|¬t∉({t:ℝ|‖(⟨x,t⟩:ℂ)‖=a}∪{t:ℝ|‖(⟨x,t⟩:ℂ)‖=b})}=({t:ℝ|‖(⟨x,t⟩:ℂ)‖=a}∪{t:ℝ|‖(⟨x,t⟩:ℂ)‖=b}) by ext t; exact not_not]
        exact hfinit.measure_zero volume)
    filter_upwards [hae] with t ht
    have hta : ‖(⟨x,t⟩:ℂ)‖≠a := fun he=>ht (Or.inl he)
    have htb : ‖(⟨x,t⟩:ℂ)‖≠b := fun he=>ht (Or.inr he)
    exact vertical_of_real_deriv (hd _ hta htb)
  exact NoWanderingDomains.memWklocP_one_of_acl hfL hxL hyL hfI hxI hyI hACLx hACLy

/-- Global analytic QC from the true off-seam differential bound. -/
theorem qc_of_lipschitz_off_circles {f:ℂ→ℂ} {K:ℝ≥0}
    (hH:IsHomeomorph f) (hLip:LipschitzWith K f)
    {a b k:ℝ} (hk:0≤k) (hk1:k<1)
    (hd:∀z:ℂ,‖z‖≠a→‖z‖≠b→DifferentiableAt ℝ f z ∧
      NoWanderingDomains.dz f z≠0 ∧
      ‖NoWanderingDomains.dzbar f z‖≤k*‖NoWanderingDomains.dz f z‖) :
    ∃ μ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic f μ := by
  have hx : ∀ᵐ z:ℂ,‖z‖≠a := by
    rw [ae_iff]
    have he : {z:ℂ|¬‖z‖≠a}=sphere 0 a := by ext z; simp [dist_zero_right]
    rw [he]
    exact Measure.addHaar_sphere volume 0 a
  have hy : ∀ᵐ z:ℂ,‖z‖≠b := by
    rw [ae_iff]
    have he : {z:ℂ|¬‖z‖≠b}=sphere 0 b := by ext z; simp [dist_zero_right]
    rw [he]
    exact Measure.addHaar_sphere volume 0 b
  let μ : ℂ→ℂ := fun z=>NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z
  have hDz : Measurable (NoWanderingDomains.dz f) := by
    unfold NoWanderingDomains.dz
    fun_prop (disch := exact measurable_fderiv_apply_const ℝ f _)
  have hDbar : Measurable (NoWanderingDomains.dzbar f) := by
    unfold NoWanderingDomains.dzbar
    fun_prop (disch := exact measurable_fderiv_apply_const ℝ f _)
  have hμ : Measurable μ := hDbar.div hDz
  have hμb : ∀ᵐ z:ℂ,‖μ z‖≤k := by
    filter_upwards [hx,hy] with z hza hzb
    have hh := hd z hza hzb
    change ‖NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z‖≤k
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hh.2.1)]
    exact hh.2.2
  obtain ⟨B,hB⟩ := GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ hk1 hμb
  have hSob := weak_gradient_of_lipschitz_off_circles hLip (fun z hza hzb=>(hd z hza hzb).1)
  refine ⟨B,⟨hH,?_⟩,hSob,?_⟩
  · filter_upwards [hx,hy] with z hza hzb
    rw [NoWanderingDomains.det_fderiv_eq_wirtinger]
    have hh := hd z hza hzb
    have hp : 0<‖NoWanderingDomains.dz f z‖ := norm_pos_iff.mpr hh.2.1
    have hlt : ‖NoWanderingDomains.dzbar f z‖<‖NoWanderingDomains.dz f z‖ :=
      hh.2.2.trans_lt (by nlinarith)
    nlinarith [norm_nonneg (NoWanderingDomains.dzbar f z)]
  · filter_upwards [hx,hy] with z hza hzb
    rw [hB]
    change _=(NoWanderingDomains.dzbar f z/NoWanderingDomains.dz f z)*NoWanderingDomains.dz f z
    exact (div_mul_cancel₀ _ (hd z hza hzb).2.1).symm

end GeneralMultibrot.QCCircularSeams
