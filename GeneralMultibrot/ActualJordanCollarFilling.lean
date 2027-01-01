/-
Private general-degree Multibrot. Genuine QC physical cap extension.
The arbitrary local annular embedding need not be holomorphic through
its inner disk and need not be globally injective on its larger
annular continuation. We first use the true normalized QC collar,
then extend the INSIDE Riemann map analytically through the physical
seam, and only apply the already-verified disk QC extension to that
genuine larger analytic disk. No arbitrary ambient QC sewing is assumed.
-/
module
public import GeneralMultibrot.ActualJordanCollarNormalize
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import GeneralMultibrot.ActualFilledCollarStraightening

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.AnalyticStripReflectionBound
open GeneralMultibrot.ActualAnalyticDiskRing GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualLowAnnularJordanCollar GeneralMultibrot.ActualJordanCollarNormalize
noncomputable section
namespace GeneralMultibrot.ActualJordanCollarFilling
set_option maxHeartbeats 2100000

/-- An ambient homeomorphism fixing zero and taking the true
unit circle bijectively onto itself takes the true unit disk
bijectively onto itself. -/
theorem actual_homeomorph_unit_disk {Ω:ℂ≃ₜℂ}(h0:Ω 0=0)
    (hS:BijOn Ω (sphere (0:ℂ) 1) (sphere (0:ℂ) 1)):
    BijOn Ω (ball (0:ℂ) 1) (ball (0:ℂ) 1):=by
  have helper(Λ:ℂ≃ₜℂ)(hΛ0:Λ 0=0)
      (hΛS:SurjOn Λ (sphere (0:ℂ) 1) (sphere (0:ℂ) 1)):
      MapsTo Λ (ball (0:ℂ) 1) (ball (0:ℂ) 1):=by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    by_contra! hn
    let f:ℝ→ℝ:=fun t=>‖Λ ((t:ℂ)*z)‖
    have hfc:Continuous f:=continuous_norm.comp (Λ.continuous.comp (by fun_prop))
    have hf0:f 0=0:=by simp [f,hΛ0]
    have hf1:f 1=‖Λ z‖:=by simp [f]
    obtain ⟨t,ht,he⟩:=intermediate_value_Icc (by norm_num:(0:ℝ)≤1) hfc.continuousOn
      (show (1:ℝ)∈Icc (f 0) (f 1) by rw [hf0,hf1];exact ⟨zero_le_one,hn⟩)
    have heS:Λ ((t:ℂ)*z)∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.mpr he
    obtain ⟨u,hu,hlu⟩:=hΛS heS
    have hu':‖u‖=1:=mem_sphere_zero_iff_norm.mp hu
    rw [Λ.injective hlu,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1] at hu'
    have hlt:t*‖z‖<1:=(mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hz)
    linarith
  have h0':Ω.symm 0=0:=by apply Ω.injective;rw [Ω.apply_symm_apply,h0]
  have hS':SurjOn Ω.symm (sphere (0:ℂ) 1) (sphere (0:ℂ) 1):=
    fun z hz=>⟨Ω z,hS.mapsTo hz,Ω.symm_apply_apply z⟩
  have hM:=helper Ω h0 hS.surjOn
  have hM':=helper Ω.symm h0' hS'
  exact ⟨hM,Ω.injective.injOn,fun w hw=>⟨Ω.symm w,hM' hw,Ω.apply_symm_apply w⟩⟩

lemma actual_annular_thickening {U:Set ℂ}(hU:IsOpen U)(hS:sphere (0:ℂ) 1⊆U):
    ∃a>0,a<1 ∧ {z:ℂ|1-a<‖z‖ ∧ ‖z‖<1+a}⊆U:=by
  obtain ⟨δ,hδ,hSub⟩:=(isCompact_sphere (0:ℂ) 1).exists_thickening_subset_open hU hS
  let a:=min δ 1/2
  have ha:0<a:=half_pos (lt_min hδ zero_lt_one)
  have haδ:a<δ:=(half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have ha1:a<1:=(half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  refine ⟨a,ha,ha1,fun z hz=>hSub (Metric.mem_thickening_iff.2 ?_)⟩
  have hzn:0<‖z‖:=by linarith [hz.1]
  let u:=z/(‖z‖:ℂ)
  have hu:‖u‖=1:=by rw [show u=z/(‖z‖:ℂ) from rfl,norm_div,norm_real,Real.norm_of_nonneg hzn.le,div_self hzn.ne']
  refine ⟨u,mem_sphere_zero_iff_norm.mpr hu,?_⟩
  have he:z-u=(((‖z‖-1:ℝ):ℂ))*u:=by
    dsimp [u]
    have hne:(‖z‖:ℂ)≠0:=by exact_mod_cast hzn.ne'
    field_simp
    push_cast
    ring
  rw [dist_eq_norm,he,norm_mul,hu,mul_one,norm_real,Real.norm_eq_abs]
  exact (abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩).trans haδ

/-- True analytic extension on a larger round disk, from the
physical analytic annular projection and its normalized collar. -/
theorem actual_larger_Riemann_disk {K D:Set ℂ}{Q P:ℂ→ℂ}{h:ℝ}
    (C:JordanCollar K h Q D){p:ℂ}(hp:p∈K)
    (hPd:DifferentiableOn ℂ P {w:ℂ|Real.exp (2*Real.pi*(-h))<‖w‖∧‖w‖<Real.exp (2*Real.pi*h)})
    (hQP:∀z∈stripBand (-h) h,P (annularExp z)=Q z):
    ∃ Ω₀:ℂ≃ₜℂ,∃ μ₀:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω₀ μ₀ ∧
      BijOn Ω₀ (ball (0:ℂ) 1) (ball (0:ℂ) 1) ∧
      Ω₀ 0=0 ∧
      ∃ M:ℂ→ℂ,∃ R>1,DifferentiableOn ℂ M (ball (0:ℂ) R)∧InjOn M (ball (0:ℂ) R)∧
        BijOn M (ball (0:ℂ) 1) D ∧
        ∃ O:Set ℂ,IsOpen O ∧ sphere (0:ℂ) 1⊆O ∧ O⊆{w:ℂ|Real.exp (2*Real.pi*(-h))<‖w‖∧‖w‖<Real.exp (2*Real.pi*h)}∧
          Ω₀ '' O⊆ball (0:ℂ) R∧ EqOn (M∘Ω₀) P O:=by
  obtain ⟨m,ψ,R,a,ha,hah,Ω,μ,hΩ,hΩ0,hS,hSigns,hNeg,hΩd⟩:=actual_Jordan_collar_normalized_QC C hp
  have hBall:=actual_homeomorph_unit_disk hΩ0 hS
  let W:Set ℂ:={w|Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a)}
  let V:=Ω '' W
  have hWo:IsOpen W:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVo:IsOpen V:=Ω.isOpenMap _ hWo
  have hWsub:W⊆{w:ℂ|Real.exp (2*Real.pi*(-h))<‖w‖∧‖w‖<Real.exp (2*Real.pi*h)}:=fun w hw=>
    ⟨(Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg hah) Real.two_pi_pos)).trans hw.1,
    hw.2.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hah Real.two_pi_pos))⟩
  have hWS:sphere (0:ℂ) 1⊆W:=by
    intro w hw
    change Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a)
    rw [mem_sphere_zero_iff_norm.mp hw]
    exact ⟨Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.mpr ha)),
      Real.one_lt_exp_iff.mpr (mul_pos Real.two_pi_pos ha)⟩
  have hVS:sphere (0:ℂ) 1⊆V:=fun w hw=>by
    obtain ⟨z,hz,rfl⟩:=hS.surjOn hw
    exact mem_image_of_mem _ (hWS hz)
  obtain ⟨b,hb,hb1,hth⟩:=actual_annular_thickening hVo hVS
  let R₀:=1+b
  have hR₀:1<R₀:=by dsimp [R₀];linarith
  have hCover:ball (0:ℂ) R₀⊆ball (0:ℂ) 1∪V:=by
    intro w hw
    by_cases hn:‖w‖<1
    · exact Or.inl (mem_ball_zero_iff.mpr hn)
    · exact Or.inr (hth ⟨by linarith,mem_ball_zero_iff.mp hw⟩)
  have hWlog(w:ℂ)(hw:w∈W):∃z∈stripBand (-a) a,annularExp z=w:=by
    have hw0:w≠0:=by intro he;have he':Real.exp (2*Real.pi*(-a))<‖w‖:=hw.1;rw [he,norm_zero] at he';linarith [Real.exp_pos (2*Real.pi*(-a))]
    let z:=normalizedLog w
    have he:=annularExp_normalizedLog hw0
    have hn:Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a):=hw
    rw [←he,annular_exp_norm] at hn
    exact ⟨z,⟨lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hn.1) Real.two_pi_pos.le,
      lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hn.2) Real.two_pi_pos.le⟩,he⟩
  have hPi:InjOn P W:=by
    intro u hu v hv he
    obtain ⟨z,hz,rfl⟩:=hWlog u hu
    obtain ⟨w,hw,rfl⟩:=hWlog v hv
    have hz':z∈stripBand (-h) h:=⟨(neg_lt_neg hah).trans hz.1,hz.2.trans hah⟩
    have hw':w∈stripBand (-h) h:=⟨(neg_lt_neg hah).trans hw.1,hw.2.trans hah⟩
    rw [hQP z hz',hQP w hw'] at he
    obtain ⟨n,hn⟩:=C.fibers z hz' w hw' he
    rw [hn,GeneralMultibrot.ActualLogCollarCone.annular_period_int]
  have hPhysLeft(w:ℂ)(hw:w∈W)(hn:‖w‖<1):P w∈D ∧ Ω w=ψ (P w):=by
    obtain ⟨z,hz,rfl⟩:=hWlog w hw
    have hz':z∈stripBand (-h) h:=⟨(neg_lt_neg hah).trans hz.1,hz.2.trans hah⟩
    rw [annular_exp_norm,Real.exp_lt_one_iff] at hn
    have hzneg:=neg_of_mul_neg_right hn Real.two_pi_pos.le
    rw [hQP z hz']
    exact ⟨C.left ⟨hz'.1,hzneg⟩,hNeg z ⟨hz.1.le,hzneg.le⟩⟩
  have hPhysNotLeft(w:ℂ)(hw:w∈W)(hn:1≤‖w‖):P w∉D:=by
    obtain ⟨z,hz,rfl⟩:=hWlog w hw
    have hz':z∈stripBand (-h) h:=⟨(neg_lt_neg hah).trans hz.1,hz.2.trans hah⟩
    rw [annular_exp_norm,Real.one_le_exp_iff] at hn
    have hzn:0≤z.re:=nonneg_of_mul_nonneg_right hn Real.two_pi_pos
    rw [hQP z hz']
    rcases lt_or_eq_of_le hzn with hn|hn
    · exact fun he=>C.right ⟨hn,hz'.2⟩ (subset_closure he)
    · have hzEq:z=(z.im:ℂ)*I:=Complex.ext (by simp [←hn]) (by simp)
      rw [hzEq]
      exact fun he=>(C.axis z.im).2 (C.jordan.isOpen.interior_eq.symm ▸ he)
  have hΩinv:DifferentiableOn ℂ Ω.symm V:=by
    apply (DifferentiableOn.invFunOn hΩd hWo Ω.injective.injOn).congr
    rintro w ⟨z,hz,rfl⟩
    exact (Ω.symm_apply_apply z).trans (Ω.injective.injOn.leftInvOn_invFunOn hz).symm
  let J:=P∘Ω.symm
  have hJd:DifferentiableOn ℂ J V:=(hPd.mono hWsub).comp hΩinv (by rintro _ ⟨z,hz,rfl⟩;simpa)
  have hJi:InjOn J V:=hPi.comp Ω.symm.injective.injOn (by rintro _ ⟨z,hz,rfl⟩;simpa)
  let M:ℂ→ℂ:=fun w=>if ‖w‖<1 then m w else J w
  have hMinside:EqOn M m (ball (0:ℂ) 1):=fun w hw=>if_pos (mem_ball_zero_iff.mp hw)
  have hMV:EqOn M J V:=by
    intro w hw
    by_cases hn:‖w‖<1
    · have hz:Ω.symm w∈ball (0:ℂ) 1:=by
        obtain ⟨z,hz,he⟩:=hBall.surjOn (mem_ball_zero_iff.mpr hn)
        rw [←he,Ω.symm_apply_apply];exact hz
      have hzw:Ω.symm w∈W:=by obtain ⟨z,hz,rfl⟩:=hw;simpa
      obtain ⟨hPD,hEq⟩:=hPhysLeft _ hzw (mem_ball_zero_iff.mp hz)
      have he:ψ (P (Ω.symm w))=w:=by rw [←hEq,Ω.apply_symm_apply]
      exact (hMinside (mem_ball_zero_iff.mpr hn)).trans
        ((congrArg m he.symm).trans (R.right _ (subset_closure hPD)))
    · exact if_neg hn
  have hMd:DifferentiableOn ℂ M (ball (0:ℂ) R₀):=by
    intro w hw
    rcases hCover hw with hI|hV
    · exact ((R.md.congr hMinside).differentiableAt (isOpen_ball.mem_nhds hI)).differentiableWithinAt
    · exact ((hJd.congr hMV).differentiableAt (hVo.mem_nhds hV)).differentiableWithinAt
  have hMnot(w:ℂ)(hw:w∈ball (0:ℂ) R₀)(hn:¬‖w‖<1):M w∉D:=by
    have hwV: w∈V:=(hCover hw).resolve_left (by simpa using hn)
    have hzW:Ω.symm w∈W:=by obtain ⟨z,hz,rfl⟩:=hwV;simpa
    have hnorm:1≤‖Ω.symm w‖:=by
      by_contra! h
      have he:=hBall.mapsTo (mem_ball_zero_iff.mpr h)
      rw [Ω.apply_symm_apply] at he
      exact hn (mem_ball_zero_iff.mp he)
    rw [hMV hwV]
    exact hPhysNotLeft _ hzW hnorm
  have hMi:InjOn M (ball (0:ℂ) R₀):=by
    intro u hu v hv he
    by_cases hu1:‖u‖<1 <;> by_cases hv1:‖v‖<1
    · exact R.mb.injOn (mem_ball_zero_iff.mpr hu1) (mem_ball_zero_iff.mpr hv1)
        (by simpa [M,hu1,hv1] using he)
    · exfalso;apply hMnot _ hv hv1
      rw [←he,hMinside (mem_ball_zero_iff.mpr hu1)]
      exact R.mb.mapsTo (mem_ball_zero_iff.mpr hu1)
    · exfalso;apply hMnot _ hu hu1
      rw [he,hMinside (mem_ball_zero_iff.mpr hv1)]
      exact R.mb.mapsTo (mem_ball_zero_iff.mpr hv1)
    · have huV: u∈V:=(hCover hu).resolve_left (by simpa using hu1)
      have hvV: v∈V:=(hCover hv).resolve_left (by simpa using hv1)
      exact hJi huV hvV (by rwa [←hMV huV,←hMV hvV])
  let O:=W∩Ω ⁻¹' ball (0:ℂ) R₀
  have hO:IsOpen O:=hWo.inter (isOpen_ball.preimage Ω.continuous)
  have hOS:sphere (0:ℂ) 1⊆O:=fun w hw=>⟨hWS hw,mem_ball_zero_iff.mpr
    ((mem_sphere_zero_iff_norm.mp (hS.mapsTo hw)).trans_lt hR₀)⟩
  have hOP:EqOn (M∘Ω) P O:=by
    intro w hw
    have he:=hMV (mem_image_of_mem Ω hw.1)
    simpa [J,Function.comp_def] using he
  exact ⟨Ω,μ,hΩ,hBall,hΩ0,M,R₀,hR₀,hMd,hMi,R.mb.congr hMinside.symm,
    O,hO,hOS,fun w hw=>hWsub hw.1,image_subset_iff.mpr (fun w hw=>hw.2),hOP⟩

/-- Actual global QC physical filling agreeing with the true analytic
annular projection on a genuine two-sided collar, and carrying the
unit disk onto the physical bounded Jordan inside. -/
theorem actual_physical_QC_filling {K D:Set ℂ}{Q P:ℂ→ℂ}{h:ℝ}
    (C:JordanCollar K h Q D){p:ℂ}(hp:p∈K)
    (hPd:DifferentiableOn ℂ P {w:ℂ|Real.exp (2*Real.pi*(-h))<‖w‖∧‖w‖<Real.exp (2*Real.pi*h)})
    (hQP:∀z∈stripBand (-h) h,P (annularExp z)=Q z):
    ∃ Ω:ℂ≃ₜℂ,∃ μ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω μ ∧ BijOn Ω (ball (0:ℂ) 1) D ∧
      ∃ a>0,a<h∧EqOn Ω P {w:ℂ|Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a)}:=by
  obtain ⟨Ω₀,μ₀,hΩ₀,hBall,h0,M,R,hR,hMd,hMi,hMBall,O,hO,hOS,hOP,hOV,hEq⟩:=
    actual_larger_Riemann_disk C hp hPd hQP
  let c:ℝ:=(1+R)/2
  let b:ℝ:=(c+R)/2
  have hc:1<c:=by dsimp [c];linarith
  have hcR:c<R:=by dsimp [c];linarith
  have hcb:c<b:=by dsimp [b];linarith
  have hbR:b<R:=by dsimp [b];linarith
  let r:=b/c
  have hr:1<r:=(one_lt_div (zero_lt_one.trans hc)).mpr hcb
  have hc0:0<c:=zero_lt_one.trans hc
  let m₀:ℂ→ℂ:=fun w=>M ((c:ℂ)*w)
  have hmap:MapsTo (fun w:ℂ=>(c:ℂ)*w) (ball (0:ℂ) r) (ball (0:ℂ) R):=by
    intro w hw
    have hw':=mem_ball_zero_iff.mp hw
    apply mem_ball_zero_iff.mpr
    change ‖(c:ℂ)*w‖<R
    rw [norm_mul,norm_real,Real.norm_of_nonneg hc0.le]
    have he: c*‖w‖<b:=by
      have hx:‖w‖<b/c:=hw'
      nlinarith [(lt_div_iff₀ hc0).mp hx]
    exact he.trans hbR
  have hM₀d:DifferentiableOn ℂ m₀ (ball (0:ℂ) r):=hMd.comp (differentiableOn_id.const_mul _) hmap
  have hM₀i:InjOn m₀ (ball (0:ℂ) r):=hMi.comp
    (fun u hu v hv he=>mul_left_cancel₀ (show (c:ℂ)≠0 by exact_mod_cast hc0.ne') he) hmap
  have hIm:Bornology.IsBounded (M '' closedBall (0:ℂ) b):=
    ((isCompact_closedBall _ _).image_of_continuousOn (hMd.continuousOn.mono (closedBall_subset_ball hbR))).isBounded
  obtain ⟨L,hL⟩:=hIm.exists_norm_le
  let ρ:=max L c+1
  have hcρ:c<ρ:=by dsimp [ρ];linarith [le_max_right L c]
  have hM₀m:MapsTo m₀ (ball (0:ℂ) r) (ball (0:ℂ) ρ):=by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have hw':=mem_ball_zero_iff.mp hw
    have hwB:(c:ℂ)*w∈closedBall (0:ℂ) b:=by
      rw [mem_closedBall_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hc0.le]
      have h:‖w‖<b/c:=hw'
      nlinarith [(lt_div_iff₀ hc0).mp h]
    have h:=hL (m₀ w) (mem_image_of_mem M hwB)
    dsimp [ρ];linarith [le_max_left L c]
  obtain ⟨g,μ₁,hg,hgInner,_⟩:=GeneralMultibrot.ActualAnalyticDiskQCExtension.actual_qc_analytic_disk_extension
    hr hc0 hcρ hM₀d hM₀i hM₀m
  let Ω₁:=hg.1.1.homeomorph g
  have hΩ₁:(⇑Ω₁:ℂ→ℂ)=g:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  let Ω:=Ω₀.trans Ω₁
  obtain ⟨μ,hμ⟩:=GeneralMultibrot.RigidityLocalQC.qc_comp hg hΩ₀
  have hΩ:NoWanderingDomains.IsQCAnalytic Ω μ:=by change NoWanderingDomains.IsQCAnalytic (Ω₁∘Ω₀) μ;rw [hΩ₁];exact hμ
  have hΩ₁M:∀w:ℂ,‖w‖≤c→Ω₁ w=M w:=by
    intro w hw
    change g w=M w
    rw [hgInner w hw]
    change M ((c:ℂ)*(w/(c:ℂ)))=M w
    congr 1
    have hc':(c:ℂ)≠0:=by exact_mod_cast hc0.ne'
    field_simp
  have hΩBall:BijOn Ω (ball (0:ℂ) 1) D:=by
    have hB:=hMBall.comp hBall
    apply hB.congr
    intro w hw
    change M (Ω₀ w)=Ω₁ (Ω₀ w)
    exact (hΩ₁M _ ((mem_ball_zero_iff.mp (hBall.mapsTo hw)).trans hc).le).symm
  let O':=O∩Ω₀ ⁻¹' ball (0:ℂ) c
  have hO':IsOpen O':=hO.inter (isOpen_ball.preimage Ω₀.continuous)
  have hS':sphere (0:ℂ) 1⊆O':=by
    intro w hw
    refine ⟨hOS hw,?_⟩
    have hw0:0<‖w‖:=by rw [mem_sphere_zero_iff_norm.mp hw];norm_num
    have hLE:‖Ω₀ w‖≤1:=by
      -- Preserve the closed disk by continuity from the genuine
      -- open disk, whose image has already been identified.
      have hcl:Ω₀ w∈closure (ball (0:ℂ) 1):=by
        have h:=mem_closure_image Ω₀.continuous.continuousAt
          (show w∈closure (ball (0:ℂ) 1) by rw [closure_ball 0 one_ne_zero];exact sphere_subset_closedBall hw)
        rw [hBall.image_eq] at h
        exact h
      rw [closure_ball 0 one_ne_zero] at hcl;exact mem_closedBall_zero_iff.mp hcl
    exact mem_ball_zero_iff.mpr (hLE.trans_lt hc)
  obtain ⟨ε,hε,hε1,hTh⟩:=actual_annular_thickening hO' hS'
  have hExpC:Continuous (fun s:ℝ=>Real.exp (2*Real.pi*s)):=by fun_prop
  have hN:(fun s:ℝ=>Real.exp (2*Real.pi*s)) ⁻¹' Ioo (1-ε) (1+ε)∈𝓝 (0:ℝ):=
    hExpC.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simp [hε]))
  obtain ⟨η,hη,hηsub⟩:=Metric.mem_nhds_iff.mp hN
  let a:=min η h/2
  have ha:0<a:=half_pos (lt_min hη C.hpos)
  have haη:a<η:=(half_lt_self (lt_min hη C.hpos)).trans_le (min_le_left _ _)
  have hah:a<h:=(half_lt_self (lt_min hη C.hpos)).trans_le (min_le_right _ _)
  refine ⟨Ω,μ,hΩ,hΩBall,a,ha,hah,fun w hw=>?_⟩
  have hneg:Real.exp (2*Real.pi*(-a))∈Ioo (1-ε) (1+ε):=
    hηsub (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_neg,abs_of_pos ha];exact haη))
  have hpos:Real.exp (2*Real.pi*a)∈Ioo (1-ε) (1+ε):=
    hηsub (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ha];exact haη))
  have hW: w∈O':=hTh ⟨hneg.1.trans hw.1,hw.2.trans hpos.2⟩
  change Ω₁ (Ω₀ w)=P w
  rw [hΩ₁M _ (mem_ball_zero_iff.mp hW.2).le,←hEq hW.1]
  rfl

end GeneralMultibrot.ActualJordanCollarFilling
