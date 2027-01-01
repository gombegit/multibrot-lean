/-
Private general-degree Multibrot. Genuine normalized analytic collar
from the physical bounded Jordan interior and its actual Riemann disk.
The inverse Riemann map is used across the closed boundary only by the
proved Carathéodory homeomorphism of THIS analytic contour; no local
connectivity of the designated inner filled continuum is assumed.
-/
module
public import GeneralMultibrot.ActualLowAnnularJordanCollar
public import GeneralMultibrot.ActualNarrowAnalyticCollar
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import GeneralMultibrot.CanonicalPeripheralDescent

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.ActualLowAnnularJordanCollar
open GeneralMultibrot.ActualNarrowAnalyticCollar GeneralMultibrot.ActualNormalizedCollarReflection
noncomputable section
namespace GeneralMultibrot.ActualJordanCollarNormalize
set_option maxHeartbeats 1900000

structure ClosedRiemannDisk (D:Set ℂ)(p:ℂ)(m ψ:ℂ→ℂ):Prop where
  md:DifferentiableOn ℂ m (ball 0 1)
  ψd:DifferentiableOn ℂ ψ D
  mc:ContinuousOn m (closedBall 0 1)
  ψc:ContinuousOn ψ (closure D)
  mb:BijOn m (ball 0 1) D
  ψb:BijOn ψ D (ball 0 1)
  mClosed:BijOn m (closedBall 0 1) (closure D)
  ψClosed:BijOn ψ (closure D) (closedBall 0 1)
  left:∀z∈closedBall (0:ℂ) 1,ψ (m z)=z
  right:∀w∈closure D,m (ψ w)=w
  center:m 0=p
  boundary:∀w∈frontier D,‖ψ w‖=1

theorem actual_closed_Riemann_disk {D:Set ℂ}(hD:TauCeti.IsJordanDomain D)
    {p:ℂ}(hp:p∈D):∃m ψ,ClosedRiemannDisk D p m ψ:=by
  obtain ⟨m,hmc,hmd,hmb,hm0,e,hEm⟩:=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      hD.isOpen hD.isConnected hD.isBounded hD.isJordanCurve_frontier hp
  have hmi:InjOn m (closedBall (0:ℂ) 1):=by
    intro z hz w hw he
    have hsub:e ⟨z,hz⟩=e ⟨w,hw⟩:=Subtype.ext (by rw [hEm,hEm];exact he)
    exact congrArg Subtype.val (e.injective hsub)
  have hmbC:BijOn m (closedBall (0:ℂ) 1) (closure D):=by
    refine ⟨fun z hz=>?_,hmi,fun w hw=>?_⟩
    · have h:((e ⟨z,hz⟩:closure D):ℂ)∈closure D:=(e ⟨z,hz⟩).2
      simpa only [hEm] using h
    · exact ⟨e.symm ⟨w,hw⟩,(e.symm ⟨w,hw⟩).2,by rw [←hEm];simp⟩
  let ψ:=invFunOn m (closedBall (0:ℂ) 1)
  have hInv:=hmbC.invOn_invFunOn
  have hψbC:BijOn ψ (closure D) (closedBall (0:ℂ) 1):=hmbC.symm hInv.symm
  have hψeq:∀w:closure D,ψ w=(e.symm w:ℂ):=by
    intro w
    have hm:m (e.symm w)=w:=by rw [←hEm];simp
    exact hm ▸ hInv.1 (e.symm w).2
  have hψc:ContinuousOn ψ (closure D):=continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp e.symm.continuous).congr (fun w=> (hψeq w).symm))
  have hψb:BijOn ψ D (ball (0:ℂ) 1):=by
    have hInvSmall:=hmb.invOn_invFunOn
    have hEq:EqOn ψ (invFunOn m (ball (0:ℂ) 1)) D:=by
      intro w hw
      obtain ⟨z,hz,rfl⟩:=hmb.surjOn hw
      exact (hInv.1 (ball_subset_closedBall hz)).trans (hInvSmall.1 hz).symm
    exact (hmb.symm hInvSmall.symm).congr hEq.symm
  have hψd:DifferentiableOn ℂ ψ D:=by
    have he:=DifferentiableOn.invFunOn hmd isOpen_ball hmb.injOn
    rw [hmb.image_eq] at he
    apply he.congr
    intro w hw
    obtain ⟨z,hz,rfl⟩:=hmb.surjOn hw
    exact (hInv.1 (ball_subset_closedBall hz)).trans (hmb.invOn_invFunOn.1 hz).symm
  have hbd:∀w∈frontier D,‖ψ w‖=1:=by
    intro w hw
    have hwC:w∈closure D:=frontier_subset_closure hw
    have hle:=mem_closedBall_zero_iff.mp (hψbC.mapsTo hwC)
    apply le_antisymm hle
    by_contra! hlt
    have hwD:=hmb.mapsTo (mem_ball_zero_iff.mpr hlt)
    rw [hInv.2 hwC] at hwD
    exact hw.2 (hD.isOpen.interior_eq.symm ▸ hwD)
  exact ⟨m,ψ,hmd,hψd,hmc,hψc,hmb,hψb,hmbC,hψbC,hInv.1,hInv.2,hm0,hbd⟩

theorem actual_periodic_uniform_boundary {g:ℂ→ℂ}{h:ℝ}
    (hh:0<h)(hgc:ContinuousOn g {z:ℂ|0≤z.re∧z.re<h})
    (hgp:∀z∈verticalStrip h,g (z+I)=g z)
    (hAxis:∀t:ℝ,‖g ((t:ℂ)*I)‖=1):
    ∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→‖g z‖<Real.exp (2*Real.pi*ε):=by
  intro ε hε
  let Q:=(fun p:ℝ×ℝ=>pt p.1 p.2) '' (Icc (0:ℝ) (h/2)×ˢIcc (0:ℝ) 1)
  have hQ:IsCompact Q:=(isCompact_Icc.prod isCompact_Icc).image pt_continuous
  have hQS:Q⊆{z:ℂ|0≤z.re∧z.re<h}:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨by simpa using hp.1.1,by simpa using hp.1.2.trans_lt (half_lt_self hh)⟩
  let e:=Real.exp (2*Real.pi*ε)-1
  have he:0<e:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  obtain ⟨δ,hδ,hU⟩:=Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous (hgc.mono hQS)) e he
  refine ⟨min δ (h/2),lt_min hδ (half_pos hh),fun z hz hzδ=>?_⟩
  let n:ℤ:=⌊z.im⌋
  let v:=z-(n:ℂ)*I
  have hvre:v.re=z.re:=by simp [v]
  have hvim:v.im=z.im-(n:ℝ):=by simp [v]
  have hvimB:v.im∈Icc (0:ℝ) 1:=by rw [hvim];exact ⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
  have hvQ:v∈Q:=by
    refine ⟨(v.re,v.im),⟨?_,hvimB⟩,pt_self v⟩
    rw [hvre]
    exact ⟨hz.1.le,(hzδ.trans_le (min_le_right _ _)).le⟩
  have haxis:(v.im:ℂ)*I∈Q:=⟨(0,v.im),⟨⟨le_rfl,(half_pos hh).le⟩,hvimB⟩,by simp [pt]⟩
  have hvδ:dist v ((v.im:ℂ)*I)<δ:=by
    rw [dist_eq_norm,show v-(v.im:ℂ)*I=(v.re:ℂ) by apply Complex.ext <;> simp,
      norm_real,hvre,Real.norm_of_nonneg hz.1.le]
    exact hzδ.trans_le (min_le_left _ _)
  have hDist:=hU v hvQ ((v.im:ℂ)*I) haxis hvδ
  have hvS:v∈verticalStrip h:=by simpa [verticalStrip,hvre] using hz
  have hEq:=GeneralMultibrot.CanonicalIdeal.peripheral_period_int hvS hgp n
  rw [show v+(n:ℂ)*I=z by dsimp [v];ring] at hEq
  rw [hEq]
  calc
    ‖g v‖≤‖g v-g ((v.im:ℂ)*I)‖+‖g ((v.im:ℂ)*I)‖:=by
      simpa using norm_add_le (g v-g ((v.im:ℂ)*I)) (g ((v.im:ℂ)*I))
    _<Real.exp (2*Real.pi*ε):=by rw [←dist_eq_norm,hAxis];dsimp [e] at hDist;linarith

/-- The full normalized collar is obtained from the true inside
Riemann disk; its exact mark and analytic extension are derived. -/
theorem actual_Jordan_collar_normalized_QC {K D:Set ℂ}{Q:ℂ→ℂ}{h:ℝ}
    (C:JordanCollar K h Q D){p:ℂ}(hp:p∈K):
    ∃ m ψ,ClosedRiemannDisk D p m ψ ∧∃ a>0,a<h ∧
      ∃ Ω:ℂ≃ₜℂ,∃ μ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic Ω μ ∧ Ω 0=0 ∧
      BijOn Ω (sphere (0:ℂ) 1) (sphere (0:ℂ) 1) ∧
      (∀z:ℂ,z.re∈Icc (-a) a→
        (z.re<0→‖Ω (annularExp z)‖<1)∧
        (z.re=0→‖Ω (annularExp z)‖=1)∧
        (0<z.re→1<‖Ω (annularExp z)‖))∧
      (∀z:ℂ,z.re∈Icc (-a) 0→Ω (annularExp z)=ψ (Q z))∧
      DifferentiableOn ℂ Ω {w:ℂ|Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a)} :=by
  obtain ⟨m,ψ,R⟩:=actual_closed_Riemann_disk C.jordan (C.inner hp)
  let S:=verticalStrip h
  let B:=stripBand (-h) h
  let T:Set ℂ:={z|0≤z.re∧z.re<h}
  let g:ℂ→ℂ:=fun z=>(ψ (Q (-z)))⁻¹
  have hneg(z:ℂ)(hz:z∈T):-z∈B:=by
    change -h<(-z).re∧(-z).re<h
    simp only [Complex.neg_re]
    constructor <;> linarith [hz.1,hz.2,C.hpos]
  have hmap:MapsTo (fun z:ℂ=>Q (-z)) T (closure D):=by
    intro z hz
    change Q (-z)∈closure D
    rcases lt_or_eq_of_le hz.1 with hn|he
    · exact subset_closure (C.left (by change -h<(-z).re∧(-z).re<0;simp [Complex.neg_re];exact ⟨hz.2,hn⟩))
    · have he':-z=((-z.im:ℝ):ℂ)*I:=by apply Complex.ext <;> simp [←he]
      rw [he']
      exact frontier_subset_closure (C.axis _)
  have hno(z:ℂ)(hz:z∈T):ψ (Q (-z))≠0:=by
    intro he
    have h:m (ψ (Q (-z)))=Q (-z):=R.right _ (hmap hz)
    rw [he,R.center] at h
    exact C.avoids (hneg z hz) (h ▸ hp)
  have hSneg(z:ℂ)(hz:z∈S):-z∈stripBand (-h) 0:=by
    change -h<(-z).re∧(-z).re<0
    simp only [Complex.neg_re]
    constructor <;> linarith [hz.1,hz.2]
  have hgd:DifferentiableOn ℂ g S:=
    (R.ψd.comp (C.dif.comp (show DifferentiableOn ℂ (fun z:ℂ=>-z) S by fun_prop)
      (fun z hz=>hneg z ⟨hz.1.le,hz.2⟩)) (fun z hz=>C.left (hSneg z hz))).inv
        (fun z hz=>hno z ⟨hz.1.le,hz.2⟩)
  have hgc:ContinuousOn g T:=
    (R.ψc.comp (C.dif.continuousOn.comp (continuous_neg.continuousOn) hneg) hmap).inv₀ hno
  have hgpos:∀z∈S,1<‖g z‖:=by
    intro z hz
    have hm:=mem_ball_zero_iff.mp (R.ψb.mapsTo (C.left (hSneg z hz)))
    change 1<‖(ψ (Q (-z)))⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (hno z ⟨hz.1.le,hz.2⟩))).mpr hm
  have hgp:∀z∈S,g (z+I)=g z:=by
    intro z hz
    have hz':-(z+I)∈B:=hneg _ (by simpa [T,Complex.add_re] using And.intro hz.1.le hz.2)
    have he:=C.periodic _ hz'
    have he':-(z+I)+I=-z:=by ring
    rw [he'] at he
    simp [g,he]
  have hgf:∀z∈T,∀w∈T,g z=g w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    have hqe:=R.ψClosed.injOn (hmap hz) (hmap hw) (inv_injective he)
    obtain ⟨n,hn⟩:=C.fibers _ (hneg z hz) _ (hneg w hw) hqe
    exact ⟨-n,by push_cast;linear_combination -hn⟩
  have hga(t:ℝ):‖g ((t:ℂ)*I)‖=1:=by
    rw [show g ((t:ℂ)*I)=(ψ (Q ((-t:ℂ)*I)))⁻¹ by simp [g,neg_mul]]
    have he:=R.boundary _ (C.axis (-t))
    push_cast at he
    rw [norm_inv,he,inv_one]
  obtain ⟨E,hEc,hEd,hEi,hEp,hEE,hEPos,hENeg,hEA⟩:=actual_normalized_reflected_collar C.hpos hgd hgc hgpos
    (actual_periodic_uniform_boundary C.hpos hgc hgp hga) hgp hgf
  let F:ℂ→ℂ:=fun z=>-E (-z)
  let b:=h/2
  have hb:0<b:=half_pos C.hpos
  let A:=stripBand (-b) b
  have hAm:MapsTo (fun z:ℂ=>-z) A A:=by
    intro z hz;change -b<(-z).re∧(-z).re<b;simp only [Complex.neg_re];constructor <;> linarith [hz.1,hz.2]
  have hFd:DifferentiableOn ℂ F A:=((hEd.comp (show DifferentiableOn ℂ (fun z:ℂ=>-z) A by fun_prop)
    (fun _ hz=>by simpa only [A,b,neg_div] using hAm hz))).neg
  have hFi:InjOn F A:=fun z hz w hw he=>neg_injective (hEi
    (by simpa only [A,b,neg_div] using hAm hz) (by simpa only [A,b,neg_div] using hAm hw) (neg_injective he))
  have hFp:∀z∈A,F (z+I)=F z+I:=by
    intro z hz
    have hz':-(z+I)∈A:=hAm (by simpa [A,stripBand] using hz)
    have he:=hEp (-(z+I)) (by simpa only [A,b,neg_div] using hz')
    rw [show -(z+I)+I=-z by ring] at he
    dsimp [F];linear_combination he
  have hFPos:∀z∈verticalStrip b,0<(F z).re:=by
    intro z hz
    have he:=hENeg (-z) (by change -h/2<(-z).re∧(-z).re<0;simp [Complex.neg_re,b] at *;constructor <;> linarith [hz.1,hz.2])
    exact neg_pos.mpr he
  have hFNeg:∀z∈stripBand (-b) 0,(F z).re<0:=by
    intro z hz
    exact neg_lt_zero.mpr (hEPos (-z) (by change 0<(-z).re∧(-z).re<h/2;simp [Complex.neg_re,b] at *;constructor <;> linarith [hz.1,hz.2]))
  have hFDer:∀t:ℝ,0<(deriv F ((t:ℂ)*I)).re:=by
    intro t
    let z:ℂ:=(t:ℂ)*I
    have hz:z∈A:=by simp [z,A,stripBand,hb]
    have hd:deriv F z=deriv E (-z):=by
      change deriv (-(fun w:ℂ=>E (-w))) z=deriv E (-z)
      rw [deriv.neg,deriv_comp_neg,neg_neg]
    rw [hd,show -z=(-t:ℂ)*I by simp [z,neg_mul]]
    simpa only [ofReal_neg] using (hEA (-t)).2.2
  obtain ⟨a,ha,hab,Ω,μ,hΩ,hΩ0,hEq⟩:=actual_normalized_two_sided_QC hb hFd hFi hFp hFDer hFPos hFNeg
  have hFAxis(t:ℝ):(F ((t:ℂ)*I)).re=0:=by simpa [F,neg_mul] using (hEA (-t)).1
  have hFA(z:ℂ)(hz:z.re∈Icc (-a) 0):annularExp (F z)=ψ (Q z):=by
    have hB:z∈A:=⟨(neg_lt_neg hab).trans_le hz.1,hz.2.trans_lt hb⟩
    have hEz:annularExp (E (-z))=g (-z):=by
      rcases lt_or_eq_of_le hz.2 with hn|he
      · apply hEE
        change 0<(-z).re∧(-z).re<h/2
        simp only [Complex.neg_re]
        constructor <;> linarith [hz.1,show a<h/2 from hab]
      · have hz':-z=(-z.im:ℂ)*I:=by apply Complex.ext <;> simp [he]
        rw [hz'];simpa only [ofReal_neg] using (hEA (-z.im)).2.1
    rw [annularExp,show 2*(Real.pi:ℂ)*F z=-(2*(Real.pi:ℂ)*E (-z)) by dsimp [F];ring,
      exp_neg,←annularExp,hEz]
    simp [g]
  have hSphere:BijOn Ω (sphere (0:ℂ) 1) (sphere (0:ℂ) 1):=by
    have hExpAxis(w:ℂ)(hw:w∈sphere (0:ℂ) 1):∃t:ℝ,annularExp ((t:ℂ)*I)=w:=by
      let u:=GeneralMultibrot.ActualClosedAnnularQuotient.normalizedLog w
      have hw0:w≠0:=by
        intro he;have hN:=mem_sphere_zero_iff_norm.mp hw;rw [he,norm_zero] at hN;norm_num at hN
      have hu:annularExp u=w:=GeneralMultibrot.ActualClosedAnnularQuotient.annularExp_normalizedLog hw0
      have hure:u.re=0:=by
        have hN:=mem_sphere_zero_iff_norm.mp hw
        rw [←hu,GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm,Real.exp_eq_one_iff] at hN
        exact (mul_eq_zero.mp hN).resolve_left Real.two_pi_pos.ne'
      exact ⟨u.im,by rw [show (u.im:ℂ)*I=u by apply Complex.ext <;> simp [hure],hu]⟩
    refine ⟨?_,Ω.injective.injOn,?_⟩
    · intro w hw
      obtain ⟨t,rfl⟩:=hExpAxis w hw
      rw [hEq _ (by simp [ha.le]),mem_sphere_zero_iff_norm,
        GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm,hFAxis,mul_zero,Real.exp_zero]
    · intro w hw
      obtain ⟨t,ht⟩:=hExpAxis w hw
      let A₀:ℝ→ℝ:=fun s=>(F ((s:ℂ)*I)).im
      have hAc:Continuous A₀:=continuous_im.comp ((hEc.comp continuous_neg).neg.comp (by fun_prop))
      have hAp:∀s:ℝ,A₀ (s+1)=A₀ s+1:=by
        intro s
        have he:=hFp ((s:ℂ)*I) (by simp [A,stripBand,hb])
        have hh:=congrArg Complex.im he
        change (F (((s:ℂ)*I)+I)).im=(F ((s:ℂ)*I)).im+1 at hh
        dsimp [A₀]
        rw [show (((s+1:ℝ):ℂ)*I)=((s:ℂ)*I)+I by push_cast;ring]
        exact hh
      obtain ⟨s,hs⟩:=GeneralMultibrot.AnalyticRingInterpolation.periodic_real_surjective hAc hAp t
      refine ⟨annularExp ((s:ℂ)*I),?_,?_⟩
      · rw [mem_sphere_zero_iff_norm,GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm];simp
      · rw [hEq _ (by simp [ha.le]),←ht]
        congr 1
        apply Complex.ext
        · simp [hFAxis]
        · simpa [A₀] using hs
  refine ⟨m,ψ,R,a,ha,hab.trans (half_lt_self C.hpos),Ω,μ,hΩ,hΩ0,hSphere,?_,?_,?_⟩
  · intro z hz
    rw [hEq z hz,GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm]
    refine ⟨fun hn=>Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg Real.two_pi_pos (hFNeg z
      ⟨(neg_lt_neg hab).trans_le hz.1,hn⟩)),fun he=>?_,fun hp=>Real.one_lt_exp_iff.mpr
        (mul_pos Real.two_pi_pos (hFPos z ⟨hp,hz.2.trans_lt hab⟩))⟩
    have hz':z=(z.im:ℂ)*I:=Complex.ext (by simp [he]) (by simp)
    rw [hz',hFAxis,mul_zero,Real.exp_zero]
  · intro z hz
    rw [hEq z ⟨hz.1,hz.2.trans ha.le⟩,hFA z hz]
  · let W:Set ℂ:={w|Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a)}
    have hWo:IsOpen W:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    intro w hw
    let z:=GeneralMultibrot.ActualClosedAnnularQuotient.normalizedLog w
    have hw0:w≠0:=by
      intro he;have hn:=hw.1;rw [he,norm_zero] at hn;linarith [Real.exp_pos (2*Real.pi*(-a))]
    have hz:annularExp z=w:=GeneralMultibrot.ActualClosedAnnularQuotient.annularExp_normalizedLog hw0
    have hzB:z∈stripBand (-a) a:=by
      have he:Real.exp (2*Real.pi*(-a))<‖w‖∧‖w‖<Real.exp (2*Real.pi*a):=hw
      rw [←hz,GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm] at he
      exact ⟨lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp he.1) Real.two_pi_pos.le,
        lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp he.2) Real.two_pi_pos.le⟩
    have hExpA:AnalyticAt ℂ annularExp z:=by unfold annularExp;fun_prop
    obtain ⟨L,hL,hL0,hLd,_,hLright⟩:=GeneralMultibrot.UnboundedPLYLin.exists_local_inverse hExpA hz
      (annularExp_deriv z).differentiableAt.hasDerivAt (annularExp_deriv_ne z)
    have hsmall:∀ᶠ v in 𝓝 w,L v∈stripBand (-a) a:=
      hLd.differentiableAt.continuousAt.eventually_mem (hL0 ▸ (stripBand_open _ _).mem_nhds hzB)
    have hE:(⇑Ω:ℂ→ℂ)=ᶠ[𝓝 w] (fun v=>annularExp (F (L v))):=by
      filter_upwards [hsmall,hLright] with v hv he
      change Ω v=annularExp (F (L v))
      exact (congrArg Ω he.symm).trans (hEq _ ⟨hv.1.le,hv.2.le⟩)
    have hFAt:DifferentiableAt ℂ F (L w):=by
      rw [hL0]
      exact hFd.differentiableAt ((stripBand_open _ _).mem_nhds
        ⟨(neg_lt_neg hab).trans hzB.1,hzB.2.trans hab⟩)
    exact (((annularExp_deriv _).differentiableAt.comp w (hFAt.comp w hLd.differentiableAt)).congr_of_eventuallyEq hE).differentiableWithinAt

end GeneralMultibrot.ActualJordanCollarNormalize
