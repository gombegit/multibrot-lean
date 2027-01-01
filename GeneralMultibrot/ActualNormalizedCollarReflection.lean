/-
Private general-degree Multibrot. Exact normalized reflection of a
one-to-one physical annular collar. The sign and the precise one-turn
degree of its lifted map are DERIVED from the true analytic positive
side and exact ordinary circle boundary identification.
-/
module
public import GeneralMultibrot.ActualLogCollarConePhysicalQC
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.ActualAnnularAnalyticLift

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real ComplexConjugate
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticStripReflection
open GeneralMultibrot.AnalyticStripBoundaryMarking
open GeneralMultibrot.ActualLogCollarCone GeneralMultibrot.CanonicalWinding
noncomputable section
namespace GeneralMultibrot.ActualNormalizedCollarReflection
set_option maxHeartbeats 1600000

lemma strip_add_deck_mem {h:ℝ}{z:ℂ}(hz:z∈verticalStrip h)(n:ℤ):
    z+(n:ℂ)*I∈verticalStrip h:=by simpa [verticalStrip,Complex.add_re,Complex.mul_re] using hz

lemma integer_turn_iteration {h:ℝ}{f:ℂ→ℂ}{m:ℤ}
    (hp:∀z∈verticalStrip h,f (z+I)=f z+(m:ℂ)*I)
    {z:ℂ}(hz:z∈verticalStrip h)(n:ℤ):
    f (z+(n:ℂ)*I)=f z+(n:ℂ)*(m:ℂ)*I:=by
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have h:=hp (z+(n:ℂ)*I) (strip_add_deck_mem hz n)
    push_cast at h ih ⊢
    rw [show z+((n:ℂ)+1)*I=(z+(n:ℂ)*I)+I by ring,h,ih]
    push_cast
    ring
  | pred n ih=>
    have h:=hp (z+(-((n:ℤ)+1):ℤ)*I) (strip_add_deck_mem hz (-((n:ℤ)+1)))
    push_cast at h ih ⊢
    rw [show z+(-( (n:ℂ)+1))*I+I=z+(-(n:ℂ))*I by ring,ih] at h
    rw [show (-((n:ℂ))-1)=-((n:ℂ)+1) by ring]
    linear_combination -h

/-- A true continuous ideal circle curve admitting exactly one ordinary
turn, together with its analytic reflected lift, forces nonzero deck
increment. No prior orientation is needed. -/
lemma axis_increment_ne_zero {A:ℝ→ℝ}{m:ℤ}
    (hA:Continuous A)(hp:A 1=A 0+m)
    (hfib:∀s t:ℝ,annularExp ((A s:ℂ)*I)=annularExp ((A t:ℂ)*I)→∃n:ℤ,t=s+n):
    m≠0:=by
  intro hm
  have h10:A 1=A 0:=by simpa [hm] using hp
  have h50:A (1/2)≠A 0:=by
    intro he
    obtain ⟨n,hn⟩:=hfib 0 (1/2) (by rw [he])
    have hreal:(n:ℝ)=1/2:=by linarith
    have hn0:0<n:=by exact_mod_cast (show (0:ℝ)<n by linarith)
    have hn1:1≤n:=by omega
    have hreal':(1:ℝ)≤n:=by exact_mod_cast hn1
    linarith
  let v:=(A 0+A (1/2))/2
  have hs:∃s∈Ioo (0:ℝ) (1/2),A s=v:=by
    have hv:v∈uIcc (A 0) (A (1/2)):=by rw [mem_uIcc];rcases lt_or_gt_of_ne h50 with he|he <;>
      dsimp [v] <;> first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩
    obtain ⟨s,hs,he⟩:=intermediate_value_uIcc hA.continuousOn hv
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2)] at hs
    refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,he⟩
    · intro h;rw [←h] at he;dsimp [v] at he;exact h50 (by linarith)
    · intro h;rw [h] at he;dsimp [v] at he;exact h50 (by linarith)
  have ht:∃t∈Ioo (1/2:ℝ) 1,A t=v:=by
    have hv:v∈uIcc (A (1/2)) (A 1):=by
      rw [h10,uIcc_comm]
      exact mem_uIcc.mpr (by rcases lt_or_gt_of_ne h50 with he|he <;>
        dsimp [v] <;> first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩)
    obtain ⟨t,ht,he⟩:=intermediate_value_uIcc hA.continuousOn hv
    rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤1)] at ht
    refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
    · intro h;rw [←h] at he;dsimp [v] at he;exact h50 (by linarith)
    · intro h;rw [h,h10] at he;dsimp [v] at he;exact h50 (by linarith)
  obtain ⟨s,hs,he⟩:=hs
  obtain ⟨t,ht,he'⟩:=ht
  obtain ⟨n,hn⟩:=hfib s t (by rw [he,he'])
  have hn0:0<n:=by exact_mod_cast (show (0:ℝ)<n by linarith [hs.2,ht.1])
  have hn1:1≤n:=by omega
  have hreal:(1:ℝ)≤n:=by exact_mod_cast hn1
  linarith [hs.1,ht.2]

/-- Positivity of the physical side gives the positive angular orientation
of a univalent reflected map at every axis point, independent of its
deck-period sign. -/
lemma reflected_axis_derivative {E:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (hE:DifferentiableOn ℂ E (stripBand (-h) h))
    (hi:InjOn E (stripBand (-h) h))
    (hzero:∀z:ℂ,z.re=0→(E z).re=0)
    (hpos:∀z∈verticalStrip h,0<(E z).re)(t:ℝ):
    0<(deriv E ((t:ℂ)*I)).re ∧
    HasDerivAt (fun s:ℝ=>(E ((s:ℂ)*I)).im) (deriv E ((t:ℂ)*I)).re t:=by
  let z:ℂ:=(t:ℂ)*I
  have hz:z∈stripBand (-h) h:=by simp [z,stripBand,hh]
  have hd:HasDerivAt E (deriv E z) z:=(hE.differentiableAt ((stripBand_open _ _).mem_nhds hz)).hasDerivAt
  have hne:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn (stripBand_open _ _) hE hi hz
  have harg:HasDerivAt (fun w:ℂ=>w*I) I (t:ℂ):=by simpa using (hasDerivAt_id' (t:ℂ)).mul_const I
  have hcomp:HasDerivAt (fun w:ℂ=>E (w*I)) (deriv E z*I) (t:ℂ):=
    HasDerivAt.comp (h₂:=E) (h:=fun w:ℂ=>w*I) (t:ℂ) hd harg
  have hconst:HasDerivAt (fun w:ℝ=>(E ((w:ℂ)*I)).re) 0 t:=by
    rw [show (fun w:ℝ=>(E ((w:ℂ)*I)).re)=(fun _=>(0:ℝ)) from funext fun w=>hzero _ (by simp)]
    exact hasDerivAt_const t 0
  have hz' := hcomp.real_of_complex.unique hconst
  have him:(deriv E z).im=0:=by simp [Complex.mul_re] at hz';linarith
  have hA:HasDerivAt (fun w:ℝ=>(E ((w:ℂ)*I)).im) (deriv E z).re t:=by
    convert (hcomp.const_mul (-I)).real_of_complex using 1
    · ext w;simp [Complex.mul_re]
    · simp [Complex.mul_re,Complex.mul_im]
  have hhor:HasDerivAt (fun s:ℝ=>(E ((s:ℂ)+z)).re) (deriv E z).re 0:=by
    have he:HasDerivAt (fun s:ℂ=>E (s+z)) (deriv E z) 0:=by
      have hd':HasDerivAt E (deriv E z) ((0:ℂ)+z):=by simpa using hd
      exact HasDerivAt.comp_add_const 0 z hd'
    simpa using he.real_of_complex
  have hnh:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0<s∧s<h:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)] with s hs hs'
    exact ⟨hs,hs'⟩
  have hnon:0≤(deriv E z).re:=by
    apply ge_of_tendsto hhor.tendsto_slope_zero_right
    filter_upwards [hnh] with s hs
    have hz0:(E z).re=0:=hzero z (by simp [z])
    have hp:0<(E ((s:ℂ)+z)).re:=hpos _ (by simpa [z,verticalStrip] using hs)
    simp only [zero_add,ofReal_zero,zero_add,hz0,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hs.1.le) hp.le
  refine ⟨lt_of_le_of_ne hnon (fun h=>hne (Complex.ext (by simpa using h.symm) (by simpa using him))),hA⟩

/-- The genuine normalized reflected log chart of a physical
annular embedding adjacent to an analytic circular boundary.
Exact fibers on the actual open collar and actual limiting
boundary, rather than a guessed orientation, force period +I. -/
theorem actual_normalized_reflected_collar {g:ℂ→ℂ}{h:ℝ}
    (hh:0<h)(hgd:DifferentiableOn ℂ g (verticalStrip h))
    (hgc:ContinuousOn g {z:ℂ|0≤z.re∧z.re<h})
    (hgpos:∀z∈verticalStrip h,1<‖g z‖)
    (hglow:∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→‖g z‖<Real.exp (2*Real.pi*ε))
    (hgp:∀z∈verticalStrip h,g (z+I)=g z)
    (hgf:∀z∈{z:ℂ|0≤z.re∧z.re<h},∀w∈{z:ℂ|0≤z.re∧z.re<h},
      g z=g w→∃n:ℤ,w=z+(n:ℂ)*I):
    ∃ E:ℂ→ℂ,Continuous E ∧ DifferentiableOn ℂ E (stripBand (-h/2) (h/2)) ∧
      InjOn E (stripBand (-h/2) (h/2)) ∧
      (∀z∈stripBand (-h/2) (h/2),E (z+I)=E z+I) ∧
      (∀z∈verticalStrip (h/2),annularExp (E z)=g z) ∧
      (∀z∈verticalStrip (h/2),0<(E z).re) ∧
      (∀z∈stripBand (-h/2) 0,(E z).re<0) ∧
      (∀t:ℝ,(E ((t:ℂ)*I)).re=0 ∧ annularExp (E ((t:ℂ)*I))=g ((t:ℂ)*I) ∧
        0<(deriv E ((t:ℂ)*I)).re) := by
  let S:=verticalStrip h
  let a:ℂ:=((h/2:ℝ):ℂ)
  have ha:a∈S:=by simp [a,S,verticalStrip,half_pos hh,half_lt_self hh]
  have hSconv:Convex ℝ S:=stripBand_convex _ _
  have hSp:=hSconv.isPreconnected
  have hSo:IsOpen S:=stripBand_open _ _
  obtain ⟨l,hld,hle⟩:=TauCeti.exists_differentiableOn_eqOn_exp_comp
    (hSconv.isSimplyConnected ⟨a,ha⟩) hSo hgd
    (by rintro ⟨z,hz,he⟩;have hp:=hgpos z hz;rw [he,norm_zero] at hp;linarith)
  let f:ℂ→ℂ:=fun z=>l z/(2*(Real.pi:ℂ))
  have hπ:0<2*Real.pi:=Real.two_pi_pos
  have hπc:(2*(Real.pi:ℂ))≠0:=by exact_mod_cast hπ.ne'
  have hfd:DifferentiableOn ℂ f S:=hld.div_const _
  have hfe:∀z∈S,annularExp (f z)=g z:=by
    intro z hz
    rw [annularExp,show 2*(Real.pi:ℂ)*f z=l z by dsimp [f];field_simp]
    exact hle hz
  have hfpos:∀z∈S,0<(f z).re:=by
    intro z hz
    have he:=hgpos z hz
    rw [←hfe z hz,GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm,Real.one_lt_exp_iff] at he
    exact pos_of_mul_pos_right he hπ.le
  have hflow:∀ε>0,∃δ>0,∀z∈S,z.re<δ→(f z).re<ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hg⟩:=hglow ε hε
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have he:=hg z hz hzδ
    rw [←hfe z hz,GeneralMultibrot.ActualAnalyticDiskRing.annular_exp_norm,Real.exp_lt_exp] at he
    exact lt_of_mul_lt_mul_left he hπ.le
  have hSshift:MapsTo (fun z:ℂ=>z+I) S S:=fun z hz=>by simpa using strip_add_deck_mem hz 1
  obtain ⟨m,hm⟩:=annularExp_eq_imp_deck (show annularExp (f a)=annularExp (f (a+I)) by
    rw [hfe a ha,hfe _ (hSshift ha),hgp _ ha])
  have hfp:∀z∈S,f (z+I)=f z+(m:ℂ)*I:=by
    apply GeneralMultibrot.CanonicalIdeal.local_lift_eq hSp
      (hfd.continuousOn.comp (by fun_prop) hSshift) (hfd.continuousOn.add continuousOn_const)
      (q:=annularExp)
    · intro z hz
      have hA:AnalyticAt ℂ annularExp (f (z+I)):=by unfold annularExp;fun_prop
      obtain ⟨U,hU,hi⟩:=(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hA).mpr (annularExp_deriv_ne _)
      obtain ⟨V,hVU,hVo,hVz⟩:=_root_.mem_nhds_iff.mp hU
      exact ⟨V,hVo,hVz,hi.mono hVU⟩
    · intro z hz
      change annularExp (f (z+I))=annularExp (f z+(m:ℂ)*I)
      rw [annular_period_int,hfe _ hz,hfe _ (hSshift hz),hgp _ hz]
    · exact ha
    · exact hm
  have hfpRe:∀z∈S,∀n:ℤ,(f (z+(n:ℂ)*I)).re=(f z).re:=by
    intro z hz n
    rw [integer_turn_iteration hfp hz n]
    simp [Complex.mul_re]
  obtain ⟨E,hEc,hEd,hEq,hzero,hneg,href⟩:=exists_reflected_extension hh hfd hfpRe hfpos hflow
  let B:=stripBand (-h/2) (h/2)
  let S':=verticalStrip (h/2)
  have hh':0<h/2:=half_pos hh
  have hsub:S'⊆S:=fun z hz=>⟨hz.1,hz.2.trans (half_lt_self hh)⟩
  have hEpos:∀z∈S',0<(E z).re:=fun z hz=>hEq hz ▸ hfpos z (hsub hz)
  have hEexp:∀z∈S',annularExp (E z)=g z:=fun z hz=>by rw [hEq hz,hfe _ (hsub hz)]
  have hEper:∀z∈S',E (z+I)=E z+(m:ℂ)*I:=by
    intro z hz
    have hz':z+I∈S':=by simpa using strip_add_deck_mem hz 1
    rw [hEq hz',hEq hz,hfp _ (hsub hz)]
  have hAxisPer(z:ℂ)(hz:z.re=0):E (z+I)=E z+(m:ℂ)*I:=
    (show EqOn (fun z=>E (z+I)) (fun z=>E z+(m:ℂ)*I) S' from hEper).closure
      (hEc.comp (by fun_prop)) (hEc.add continuous_const) (axis_mem_closure_strip hh' hz)
  have hAxisExp(z:ℂ)(hz:z.re=0):annularExp (E z)=g z:=by
    have hz0:z∈{z:ℂ|0≤z.re∧z.re<h}:=by simp [hz,hh]
    have hcl: z∈closure S':=axis_mem_closure_strip hh' hz
    have hrel: S'⊆{z:ℂ|0≤z.re∧z.re<h}:=fun w hw=>⟨hw.1.le,(hsub hw).2⟩
    have hfreq:∃ᶠ w in 𝓝[{z:ℂ|0≤z.re∧z.re<h}] z,w∈S':=by
      rw [mem_closure_iff_frequently] at hcl
      rw [nhdsWithin,frequently_inf_principal]
      exact hcl.mono (fun w hw=>⟨hrel hw,hw⟩)
    have h1:ContinuousWithinAt (annularExp∘E) {z:ℂ|0≤z.re∧z.re<h} z:=
      ((show Continuous annularExp by unfold annularExp;fun_prop).comp hEc).continuousWithinAt
    by_contra he
    have hne:∀ᶠ w in 𝓝[{z:ℂ|0≤z.re∧z.re<h}] z,annularExp (E w)≠g w:=
      (h1.prodMk_nhds (hgc z hz0)).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds he)
    obtain ⟨w,hw,hn⟩:=(hfreq.and_eventually hne).exists
    exact hn (hEexp w hw)
  let A:ℝ→ℝ:=fun t=>(E ((t:ℂ)*I)).im
  have hA:Continuous A:=continuous_im.comp (hEc.comp (by fun_prop))
  have hAeq(t:ℝ):E ((t:ℂ)*I)=((A t:ℝ):ℂ)*I:=by
    apply Complex.ext
    · rw [hzero _ (by simp)];simp
    · simp [A]
  have hAfib:∀s t:ℝ,annularExp ((A s:ℂ)*I)=annularExp ((A t:ℂ)*I)→∃n:ℤ,t=s+n:=by
    intro s t he
    rw [←hAeq,←hAeq,hAxisExp _ (by simp),hAxisExp _ (by simp)] at he
    obtain ⟨n,hn⟩:=hgf ((s:ℂ)*I) (by simp [hh]) ((t:ℂ)*I) (by simp [hh]) he
    exact ⟨n,by simpa using congrArg Complex.im hn⟩
  have hAper:A 1=A 0+m:=by
    simpa [A,Complex.mul_im] using congrArg Complex.im (hAxisPer 0 (by simp))
  have hm0:=axis_increment_ne_zero hA hAper hAfib
  have hfi:InjOn f S':=by
    intro z hz w hw he
    have hgz:g z=g w:=by rw [←hfe z (hsub hz),←hfe w (hsub hw),he]
    obtain ⟨n,hn⟩:=hgf z ⟨hz.1.le,(hsub hz).2⟩ w ⟨hw.1.le,(hsub hw).2⟩ hgz
    have hn':f z=f z+(n:ℂ)*(m:ℂ)*I:=by rw [←integer_turn_iteration hfp (hsub hz),←hn,he]
    have hmul:(n:ℂ)*(m:ℂ)*I=0:=by linear_combination -hn'
    have hmC:(m:ℂ)≠0:=by exact_mod_cast hm0
    have hnC: (n:ℂ)=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right I_ne_zero)).resolve_right hmC
    have hn0:n=0:=by exact_mod_cast hnC
    simpa [hn0] using hn.symm
  have hEi:InjOn E B:=by
    simpa only [B,neg_div] using reflected_injective hh' (by simpa only [neg_div] using hEd)
      hEpos (by simpa only [neg_div] using hneg) hzero hEq (by simpa only [neg_div] using href) hfi
  have hDer(t:ℝ):0<(deriv E ((t:ℂ)*I)).re∧HasDerivAt A (deriv E ((t:ℂ)*I)).re t:=
    reflected_axis_derivative hh' (by simpa only [neg_div] using hEd) (by simpa only [B,neg_div] using hEi) hzero hEpos t
  have hMono:StrictMono A:=strictMono_of_deriv_pos (fun t=>by rw [(hDer t).2.deriv];exact (hDer t).1)
  have hmPos:0<m:=by
    have he:=hMono zero_lt_one
    rw [hAper] at he
    exact_mod_cast (show (0:ℝ)<m by linarith)
  have hm1:m=1:=by
    by_contra hne
    have hm2:2≤m:=by omega
    have hr:(2:ℝ)≤m:=by exact_mod_cast hm2
    obtain ⟨t,ht,he⟩:=intermediate_value_Icc (by norm_num:(0:ℝ)≤1) hA.continuousOn
      (show A 0+1∈Icc (A 0) (A 1) by rw [hAper];constructor <;> linarith)
    have ht0:0<t:=lt_of_le_of_ne ht.1 (by intro h;rw [←h] at he;linarith)
    have ht1:t<1:=lt_of_le_of_ne ht.2 (by intro h;rw [h,hAper] at he;linarith)
    obtain ⟨n,hn⟩:=hAfib 0 t (by rw [he];push_cast;rw [add_mul,one_mul,annularExp_period])
    have hn0:0<n:=by exact_mod_cast (show (0:ℝ)<n by linarith)
    have hn1:1≤n:=by omega
    have hr':(1:ℝ)≤n:=by exact_mod_cast hn1
    linarith
  have hPer(z:ℂ)(hz:z∈B):E (z+I)=E z+I:=by
    rcases lt_trichotomy z.re 0 with hn|he|hp
    · have hzn:z∈stripBand (-h/2) 0:=⟨hz.1,hn⟩
      have hzI:z+I∈stripBand (-h/2) 0:=by simpa [stripBand] using hzn
      have hr:-conj z∈S':=by
        change 0<(-conj z).re ∧ (-conj z).re<h/2
        simp only [Complex.neg_re,Complex.conj_re]
        constructor <;> linarith [hz.1]
      rw [href _ hzI,href _ hzn,show -conj (z+I)=-conj z+I by simp;ring,hfp _ (hsub hr),hm1]
      simp <;> ring
    · simpa [hm1] using hAxisPer z he
    · simpa [hm1] using hEper z ⟨hp,hz.2⟩
  exact ⟨E,hEc,hEd,hEi,hPer,hEexp,hEpos,hneg,fun t=>⟨hzero _ (by simp),hAxisExp _ (by simp),(hDer t).1⟩⟩

end GeneralMultibrot.ActualNormalizedCollarReflection
