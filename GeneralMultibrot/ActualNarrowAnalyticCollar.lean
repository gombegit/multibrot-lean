/-
Private general-degree Multibrot. A genuine analytic univalent
period-one reflected strip with correct side signs has a uniform
two-sided closed analytic collar with positive angular derivative.
Its actual normalized global QC plane filling follows from the
proved log-cone construction.
-/
module
public import GeneralMultibrot.ActualNormalizedCollarReflection

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.ActualLogCollarCone
noncomputable section
namespace GeneralMultibrot.ActualNarrowAnalyticCollar
set_option maxHeartbeats 1600000

/-- Uniform collar thickness is obtained from one compact fundamental
axis segment and exact analytic derivative periodicity. -/
theorem actual_uniform_positive_derivative_collar {F:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (hf:DifferentiableOn ℂ F (stripBand (-h) h))
    (hp:∀z∈stripBand (-h) h,F (z+I)=F z+I)
    (hPos:∀t:ℝ,0<(deriv F ((t:ℂ)*I)).re):
    ∃ a>0,a<h ∧ ∀z:ℂ,z.re∈Icc (-a) a→0<(deriv F z).re:=by
  let B:=stripBand (-h) h
  have hBo:IsOpen B:=stripBand_open _ _
  have hD:ContinuousOn (fun z=>(deriv F z).re) B:=
    continuous_re.comp_continuousOn (hf.deriv hBo).continuousOn
  let U:=B∩{z:ℂ|0<(deriv F z).re}
  have hU:IsOpen U:=hD.isOpen_inter_preimage hBo isOpen_Ioi
  let A:=(fun t:ℝ=>(t:ℂ)*I) '' Icc (0:ℝ) 1
  have hA:IsCompact A:=isCompact_Icc.image (by fun_prop)
  have hAU:A⊆U:=by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨by simp [B,stripBand,hh],hPos t⟩
  obtain ⟨δ,hδ,hth⟩:=hA.exists_thickening_subset_open hU hAU
  let a:=min δ h/2
  have ha:0<a:=half_pos (lt_min hδ hh)
  have hah:a<h:=(half_lt_self (lt_min hδ hh)).trans_le (min_le_right _ _)
  have haδ:a<δ:=(half_lt_self (lt_min hδ hh)).trans_le (min_le_left _ _)
  refine ⟨a,ha,hah,fun z hz=>?_⟩
  let n:ℤ:=⌊z.im⌋
  let v:=z-(n:ℂ)*I
  have hvr:v.re=z.re:=by simp [v]
  have hvi:v.im∈Icc (0:ℝ) 1:=by
    simp only [v,sub_im,mul_im,intCast_re,I_im,mul_one,intCast_im,I_re,mul_zero,add_zero]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
  have hvB:v∈B:=by
    change -h<v.re∧v.re<h
    rw [hvr]
    exact ⟨(neg_lt_neg hah).trans_le hz.1,hz.2.trans_lt hah⟩
  have hvT:v∈Metric.thickening δ A:=Metric.mem_thickening_iff.2
    ⟨(v.im:ℂ)*I,⟨v.im,hvi,rfl⟩,by
      rw [dist_eq_norm,show v-(v.im:ℂ)*I=(v.re:ℂ) by apply Complex.ext <;> simp,norm_real,hvr,Real.norm_eq_abs]
      exact (abs_le.mpr hz).trans_lt haδ⟩
  have hpv:0<(deriv F v).re:=(hth hvT).2
  have he:=analytic_strip_deriv_period_int hf hp hvB n
  rw [show v+(n:ℂ)*I=z by dsimp [v];ring] at he
  rwa [he]

/-- No arbitrary collar extension theorem is assumed; the actual
normalized QC homeomorphism follows from the genuine two-sided
positive derivative band around the analytically reflected axis. -/
theorem actual_normalized_two_sided_QC {F:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (hf:DifferentiableOn ℂ F (stripBand (-h) h))
    (hi:InjOn F (stripBand (-h) h))
    (hp:∀z∈stripBand (-h) h,F (z+I)=F z+I)
    (hPos:∀t:ℝ,0<(deriv F ((t:ℂ)*I)).re)
    (hRight:∀z∈verticalStrip h,0<(F z).re)
    (hLeft:∀z∈stripBand (-h) 0,(F z).re<0):
    ∃ a>0,a<h∧∃ Ω:ℂ≃ₜℂ,∃ μ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω μ∧Ω 0=0∧
      ∀z:ℂ,z.re∈Icc (-a) a→Ω (annularExp z)=annularExp (F z):=by
  obtain ⟨a,ha,hah,hA⟩:=actual_uniform_positive_derivative_collar hh hf hp hPos
  have hAB:{z:ℂ|z.re∈Icc (-a) a}⊆stripBand (-h) h:=fun z hz=>
    ⟨(neg_lt_neg hah).trans_le hz.1,hz.2.trans_lt hah⟩
  have C:LogCollar (-a) a F:=by
    refine ⟨by linarith,hf.continuousOn.mono hAB,hi.mono hAB,fun z hz=>hp z (hAB hz),?_,?_,?_⟩
    · intro s hs
      apply strictMono_of_deriv_pos
      intro t
      have hz:pt s t∈stripBand (-h) h:=hAB (by simpa using hs)
      have hD:HasDerivAt (fun w:ℂ=>F ((s:ℂ)+w*I)) (deriv F (pt s t)*I) (t:ℂ):=by
        apply HasDerivAt.comp (h₂:=F) (h:=fun w:ℂ=>(s:ℂ)+w*I)
          (t:ℂ) ((hf.differentiableAt ((stripBand_open _ _).mem_nhds hz)).hasDerivAt)
        simpa using ((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (s:ℂ)
      have hd:HasDerivAt (fun t:ℝ=>(F (pt s t)).im) (deriv F (pt s t)).re t:=by
        convert (hD.const_mul (-I)).real_of_complex using 1
        · ext w;simp [pt,Complex.mul_re]
        · simp [Complex.mul_re,Complex.mul_im]
      rw [hd.deriv];exact hA _ (by simpa using hs)
    · intro t
      exact hLeft _ (by simp [stripBand,ha,hah])
    · intro t
      exact hRight _ (by simp [verticalStrip,ha,hah])
  obtain ⟨Ω,μ,hΩ,hΩ0,hEq⟩:=C.actual_physical_log_cone_QC (neg_lt_neg hah) hah hf hp hA
  exact ⟨a,ha,hah,Ω,μ,hΩ,hΩ0,hEq⟩

end GeneralMultibrot.ActualNarrowAnalyticCollar
