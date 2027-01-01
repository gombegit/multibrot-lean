/- An honest analytic annular embedding around a positively wound
Jordan contour has its lower, not upper, collar on the inside.
The sign follows from actual normalized QC disk filling and winding,
not from an assumed orientation convention. Its true inside
Riemann disk extends analytically across the contour. -/
module
public import GeneralMultibrot.ActualJordanCollarFilling
public import GeneralMultibrot.ActualAKLSHomotheticLogLift
public import GeneralMultibrot.ActualAKLSFragmentBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAnalyticDiskRing GeneralMultibrot.AnalyticStripReflectionBound
open GeneralMultibrot.ActualLowAnnularJordanCollar GeneralMultibrot.ActualJordanCollarFilling
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualAKLSAnalyticAnnularContour
set_option maxHeartbeats 5000000

def annularBand (h:ℝ):Set ℂ:={w:ℂ|Real.exp (2*Real.pi*(-h))<‖w‖∧‖w‖<Real.exp (2*Real.pi*h)}

lemma annularBand_open (h:ℝ):IsOpen (annularBand h):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma annularBand_ne {h:ℝ}{w:ℂ}(hw:w∈annularBand h):w≠0:=
  norm_ne_zero_iff.1 ((Real.exp_pos _).trans hw.1).ne'

lemma annularExp_band {h:ℝ}{z:ℂ}(hz:z∈stripBand (-h) h):annularExp z∈annularBand h:=by
  change Real.exp (2*Real.pi*(-h))<‖annularExp z‖∧‖annularExp z‖<Real.exp (2*Real.pi*h)
  rw [annular_exp_norm]
  exact ⟨Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hz.1 Real.two_pi_pos),
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hz.2 Real.two_pi_pos)⟩

lemma annularBand_inv {h:ℝ}{w:ℂ}(hw:w∈annularBand h):w⁻¹∈annularBand h:=by
  have hp:0<‖w‖:=(Real.exp_pos _).trans hw.1
  have e:Real.exp (2*Real.pi*(-h))=(Real.exp (2*Real.pi*h))⁻¹:=by
    rw [show 2*Real.pi*(-h)=-(2*Real.pi*h) by ring,Real.exp_neg]
  change Real.exp (2*Real.pi*(-h))<‖w⁻¹‖∧‖w⁻¹‖<Real.exp (2*Real.pi*h)
  rw [norm_inv,e]
  constructor
  · exact (inv_lt_inv₀ (Real.exp_pos _) hp).2 hw.2
  · have hl:=hw.1
    rw [e] at hl
    have hh:=(inv_lt_inv₀ hp (inv_pos.2 (Real.exp_pos _))).2 hl
    simpa using hh

lemma annularExp_neg_eq (z:ℂ):annularExp (-z)=(annularExp z)⁻¹:=by
  unfold annularExp
  rw [mul_neg,exp_neg]

lemma phaseCircle_formula (t:ℝ):annularExp ((t:ℂ)*I)=exp ((t:ℂ)*angularDeck):=by
  unfold annularExp angularDeck
  congr 1
  ring

theorem actual_QC_boundary_wind_positive {Ω:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hΩ:NoWanderingDomains.IsQCAnalytic Ω b)
    {D:Set ℂ}(hD:IsPreconnected D)(h0:(0:ℂ)∈D)
    (hB:BijOn Ω (ball (0:ℂ) 1) D):
    wind (fun t:ℝ=>Ω (exp ((t:ℂ)*angularDeck))) 0=1:=by
  let J:ℝ→ℂ:=fun t=>Ω (exp ((t:ℂ)*angularDeck))
  have hJ:Continuous J:=Ω.continuous.comp (by fun_prop)
  have hp:J 0=J 1:=by simp [J,exp_angularDeck]
  have hM(t:ℝ):‖exp ((t:ℂ)*angularDeck)‖=1:=by
    rw [norm_exp];simp [angularDeck,mul_re,mul_im]
  have hOff(q:ℂ)(hq:q∈D)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):J t≠q:=by
    rintro he
    obtain ⟨w,hw,hwq⟩:=hB.surjOn hq
    have ee:exp ((t:ℂ)*angularDeck)=w:=Ω.injective (he.trans hwq.symm)
    have h:=mem_ball_zero_iff.1 hw
    rw [←ee,hM] at h
    linarith
  have hΩ0:Ω 0∈D:=hB.mapsTo (mem_ball_self zero_lt_one)
  obtain ⟨β,hβ⟩:=qc_affine (a:=1) one_ne_zero (-Ω 0)
  have hβ':NoWanderingDomains.IsQCAnalytic (fun w:ℂ=>w-Ω 0) β:=by simpa [sub_eq_add_neg] using hβ
  obtain ⟨bG,hG⟩:=qc_comp hβ' hΩ
  let G:ℂ→ℂ:=fun w=>Ω w-Ω 0
  have hG':NoWanderingDomains.IsQCAnalytic G bG:=hG
  have hG0:G 0=0:=sub_self _
  have hWind:=actual_positive_angular_wind hG' hG0
  obtain ⟨L,hL,hLE⟩:=exists_log_path hJ.continuousOn (hOff _ hΩ0)
  have hW₁:=wind_eq hL hLE
  have hW₂:=wind_eq (J:=fun t:ℝ=>G (exp ((t:ℂ)*angularDeck))) (q:=0) hL
    (fun t ht=>by simpa [J,G] using hLE t ht)
  rw [hWind,mul_one] at hW₂
  have he:wind J (Ω 0)=1:=mul_left_cancel₀ angularDeck_ne (by
    change angularDeck*wind J (Ω 0)=angularDeck*1
    unfold angularDeck
    rw [←hW₁,hW₂,mul_one])
  exact (wind_const hJ.continuousOn hp hD hOff h0 hΩ0).trans he

theorem reverse_contour_wind {Q:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (hQ:ContinuousOn Q (stripBand (-h) h))
    (hPer:∀z∈stripBand (-h) h,Q (z+I)=Q z)
    (hOff:∀z∈stripBand (-h) h,Q z≠0):
    wind (fun t:ℝ=>Q (-((t:ℂ)*I))) 0= -wind (fun t:ℝ=>Q ((t:ℂ)*I)) 0:=by
  have hAx(t:ℝ):(t:ℂ)*I∈stripBand (-h) h:=by simp [stripBand,hh]
  let J:ℝ→ℂ:=fun t=>Q ((t:ℂ)*I)
  have hJ:ContinuousOn J (Icc (0:ℝ) 1):=hQ.comp (by fun_prop) (fun t _=>hAx t)
  obtain ⟨L,hL,hLE⟩:=exists_log_path hJ (fun t _=>hOff _ (hAx t))
  let M:ℝ→ℂ:=fun t=>L (1-t)
  have hM:ContinuousOn M (Icc (0:ℝ) 1):=hL.comp (by fun_prop)
    (fun t ht=>⟨sub_nonneg.2 ht.2,by linarith [ht.1]⟩)
  have hME(t:ℝ)(ht:t∈Icc (0:ℝ) 1):exp (M t)=Q (-((t:ℂ)*I))-0:=by
    rw [show exp (M t)=exp (L (1-t)) from rfl,hLE _ ⟨sub_nonneg.2 ht.2,by linarith [ht.1]⟩]
    have he:(((1-t:ℝ):ℂ)*I)=-((t:ℂ)*I)+I:=by push_cast;ring
    change Q (((1-t:ℝ):ℂ)*I)-0=Q (-((t:ℂ)*I))-0
    rw [he,hPer _ (by simpa using hAx (-t))]
  have hW:=wind_eq hL hLE
  have hV:=wind_eq hM hME
  apply mul_left_cancel₀ two_pi_I_ne_zero
  dsimp [J] at hW
  dsimp [M] at hV
  rw [sub_self,sub_zero] at hV
  linear_combination -hV-hW

/-- Either side of the genuine collar is connected and avoids the
Jordan curve; one is inside and one outside. Actual positive winding
then identifies the sign by global QC filling. -/
theorem actual_positive_analytic_contour_disk {P:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (hP:DifferentiableOn ℂ P (annularBand h))(hPi:InjOn P (annularBand h))
    (hOff:∀w∈annularBand h,P w≠0)
    (hW:wind (fun t:ℝ=>P (annularExp ((t:ℂ)*I))) 0=1):
    ∃D:Set ℂ,JordanCollar ({0}:Set ℂ) h (P∘annularExp) D∧
      ∃Ω:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic Ω b∧BijOn Ω (ball (0:ℂ) 1) D∧
        ∃δ>0,δ<h∧EqOn Ω P (annularBand δ):=by
  let Q:=P∘annularExp
  let S:=stripBand (-h) h
  let J:ℝ→ℂ:=fun t=>Q ((t:ℂ)*I)
  have hAx(t:ℝ):(t:ℂ)*I∈S:=by simp [S,stripBand,hh]
  have hQD:DifferentiableOn ℂ Q S:=hP.comp
    (fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt)
    (fun z hz=>annularExp_band hz)
  have hQN(z:ℂ)(hz:z∈S):deriv Q z≠0:=by
    have he:=((hP.differentiableAt ((annularBand_open h).mem_nhds (annularExp_band hz))).hasDerivAt.comp z
      (annularExp_deriv z)).deriv
    rw [show deriv Q z=deriv P (annularExp z)*_ from he]
    refine mul_ne_zero ?_ ?_
    · exact TauCeti.deriv_ne_zero_of_injOn hP (annularBand_open h) hPi (annularExp_band hz)
    · simpa [(annularExp_deriv z).deriv] using annularExp_deriv_ne z
  have hPer(z:ℂ)(hz:z∈S):Q (z+I)=Q z:=by simp [Q,annularExp_period]
  have hFib(z:ℂ)(hz:z∈S)(w:ℂ)(hw:w∈S)(he:Q z=Q w):∃n:ℤ,w=z+(n:ℂ)*I:=
    annularExp_eq_imp_deck (hPi (annularExp_band hz) (annularExp_band hw) he)
  have hQOff(z:ℂ)(hz:z∈S):Q z≠0:=hOff _ (annularExp_band hz)
  have hJc:ContinuousOn J (Icc (0:ℝ) 1):=hQD.continuousOn.comp (by fun_prop) (fun t _=>hAx t)
  have hJp:J 0=J 1:=by simpa [J] using (hPer 0 (by simp [S,stripBand,hh])).symm
  have hJi:InjOn J (Ico (0:ℝ) 1):=by
    intro s hs t ht he
    obtain ⟨n,hn⟩:=hFib _ (hAx s) _ (hAx t) he
    have hi:=congrArg Complex.im hn
    simp at hi
    have h₁:(n:ℝ)<1:=by linarith [hs.1,ht.2]
    have h₂:(-1:ℝ)<n:=by linarith [hs.2,ht.1]
    have h₁':n<1:=by exact_mod_cast h₁
    have h₂':(-1:ℤ)<n:=by exact_mod_cast h₂
    have hn0:n=0:=by omega
    simpa [hn0] using hi.symm
  let Γ:=J '' Icc (0:ℝ) 1
  have hΓ:TauCeti.IsJordanCurve Γ:=TauCeti.isJordanCurve_image_Icc zero_lt_one hJc hJp hJi
  let D:=TauCeti.filledHull Γ\Γ
  have hDo:IsOpen D:=by change IsOpen (TauCeti.filledHull Γ\Γ);rw [←hΓ.interior_filledHull];exact isOpen_interior
  have hDFr:frontier D=Γ:=hΓ.frontier_filledHull_sdiff
  have hDb:Bornology.IsBounded D:=(TauCeti.isBounded_filledHull.mpr hΓ.isCompact.isBounded).subset diff_subset
  have hD:TauCeti.IsJordanDomain D:=⟨hDo,hΓ.isConnected_filledHull_sdiff,hDb,hDFr.symm ▸ hΓ⟩
  have hD0:(0:ℂ)∈D:=actual_inside_of_nonzero_winding hJc hJp hΓ
    (by rintro ⟨t,ht,he⟩;exact hQOff _ (hAx t) he) (by change wind _ 0≠0;rw [show wind J 0=1 from hW];norm_num)
  have hAxis(t:ℝ):Q ((t:ℂ)*I)∈Γ:=by
    let n:ℤ:=⌊t⌋
    let z:=t-(n:ℝ)
    have hz:z∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨z,hz,?_⟩
    change P (annularExp ((z:ℂ)*I))=P (annularExp ((t:ℂ)*I))
    rw [show (t:ℂ)*I=(z:ℂ)*I+(n:ℂ)*I by dsimp [z];push_cast;ring,
      GeneralMultibrot.ActualLogCollarCone.annular_period_int]
  have hAvoid(z:ℂ)(hz:z∈S)(hn:z.re≠0):Q z∉Γ:=by
    rintro ⟨t,ht,he⟩
    obtain ⟨n,hn'⟩:=hFib _ (hAx t) _ hz he
    have hRe:=congrArg Complex.re hn'
    simp at hRe
    exact hn hRe
  let Sminus:=stripBand (-h) 0
  let Splus:=verticalStrip h
  have hMinus:Sminus⊆S:=fun z hz=>⟨hz.1,hz.2.trans hh⟩
  have hPlus:Splus⊆S:=fun z hz=>⟨(neg_lt_zero.mpr hh).trans hz.1,hz.2⟩
  have side(R:Set ℂ)(hRsub:R⊆S)(hRc:IsPreconnected R)(hRn:R.Nonempty)
      (hNo:∀z∈R,z.re≠0):MapsTo Q R D∨MapsTo Q R (closure D)ᶜ:=by
    have hIm:IsPreconnected (Q '' R):=hRc.image _ (hQD.continuousOn.mono hRsub)
    have hOff':Q '' R⊆Γᶜ:=by rintro _ ⟨z,hz,rfl⟩;exact hAvoid z (hRsub hz) (hNo z hz)
    obtain ⟨z,hz⟩:=hRn
    have g:=hIm.subset_connectedComponentIn (mem_image_of_mem _ hz) hOff'
    rcases hΓ.connectedComponentIn_eq_filledHull_sdiff_or_compl (hOff' (mem_image_of_mem _ hz)) with he|he
    · rw [he] at g;exact Or.inl (fun w hw=>g (mem_image_of_mem _ hw))
    · rw [he,←hΓ.closure_filledHull_sdiff] at g;exact Or.inr (fun w hw=>g (mem_image_of_mem _ hw))
  have hL:=side Sminus hMinus (stripBand_convex _ _).isPreconnected
    ⟨(-(h/2:ℝ):ℂ),by simp [Sminus,stripBand,hh]⟩ (fun z hz=>hz.2.ne)
  have hR:=side Splus hPlus (stripBand_convex _ _).isPreconnected
    ⟨(h/2:ℝ),by simp [Splus,verticalStrip,half_pos hh,half_lt_self hh]⟩ (fun z hz=>hz.1.ne')
  have hQ0Γ:Q 0∈Γ:=by simpa using hAxis 0
  have hQ0Fr:Q 0∈frontier D:=hDFr.symm ▸ hQ0Γ
  have hS0:(0:ℂ)∈S:=by simp [S,stripBand,hh]
  have hNbr:Q '' S ∈𝓝 (Q 0):=by
    have hA:=hQD.analyticAt ((stripBand_open _ _).mem_nhds hS0)
    rw [←hA.hasStrictDerivAt.map_nhds_eq (hQN _ hS0)]
    exact image_mem_map ((stripBand_open _ _).mem_nhds hS0)
  have notBothIn(hL:MapsTo Q Sminus D)(hR:MapsTo Q Splus D):False:=by
    have hSub:Q '' S⊆closure D:=by
      rintro _ ⟨z,hz,rfl⟩
      rcases lt_trichotomy z.re 0 with h|h|h
      · exact subset_closure (hL ⟨hz.1,h⟩)
      · have he:z=(z.im:ℂ)*I:=Complex.ext (by simp [h]) (by simp)
        rw [he];exact frontier_subset_closure (hDFr.symm ▸ hAxis _)
      · exact subset_closure (hR ⟨h,hz.2⟩)
    have he:interior (closure D)=D:=by change interior (closure (TauCeti.filledHull Γ\Γ))=TauCeti.filledHull Γ\Γ;rw [hΓ.closure_filledHull_sdiff,hΓ.interior_filledHull]
    have hi:Q 0∈interior (closure D):=mem_interior_iff_mem_nhds.mpr (mem_of_superset hNbr hSub)
    rw [he] at hi
    exact hi.2 hQ0Γ
  have notBothOut(hL:MapsTo Q Sminus (closure D)ᶜ)(hR:MapsTo Q Splus (closure D)ᶜ):False:=by
    have hSub:Q '' S⊆Dᶜ:=by
      rintro _ ⟨z,hz,rfl⟩
      rcases lt_trichotomy z.re 0 with h|h|h
      · exact fun he=>hL ⟨hz.1,h⟩ (subset_closure he)
      · have he:z=(z.im:ℂ)*I:=Complex.ext (by simp [h]) (by simp)
        rw [he]; exact fun he=>he.2 (hAxis _)
      · exact fun he=>hR ⟨h,hz.2⟩ (subset_closure he)
    have hi:Q 0∈interior Dᶜ:=mem_interior_iff_mem_nhds.mpr (mem_of_superset hNbr hSub)
    rw [interior_compl] at hi
    exact hi (frontier_subset_closure hQ0Fr)
  let K: Set ℂ:={0}
  have hKD:K⊆D:=singleton_subset_iff.2 hD0
  have hAvoidK:MapsTo Q S Kᶜ:=fun z hz=>hQOff z hz
  have hAxisFr:∀t:ℝ,Q ((t:ℂ)*I)∈frontier D:=fun t=>hDFr.symm ▸ hAxis t
  have hSides:MapsTo Q Sminus D ∧ MapsTo Q Splus (closure D)ᶜ:=by
    rcases hL with hLi|hLo
    · exact ⟨hLi,hR.resolve_left (notBothIn hLi)⟩
    have hRi:=hR.resolve_right (notBothOut hLo)
    exfalso
    let P':ℂ→ℂ:=fun w=>P w⁻¹
    let Q':ℂ→ℂ:=fun z=>Q (-z)
    have hn(z:ℂ)(hz:z∈S):-z∈S:=by change -h<(-z).re∧(-z).re<h;simp [Complex.neg_re];constructor<;>linarith [hz.1,hz.2]
    have hP'd:DifferentiableOn ℂ P' (annularBand h):=hP.comp
      (fun w hw=>(differentiableAt_inv (annularBand_ne hw)).differentiableWithinAt)
      (fun w hw=>annularBand_inv hw)
    have hQ'P(z:ℂ)(hz:z∈S):P' (annularExp z)=Q' z:=by simp [P',Q',Q,annularExp_neg_eq]
    have C':JordanCollar K h Q' D:=by
      refine ⟨hh,hD,hKD,fun z hz=>hAvoidK (hn z hz),hQD.comp (by fun_prop) hn,?_,?_,?_,?_,?_,?_⟩
      · intro z hz
        have he:=((hQD.differentiableAt ((stripBand_open _ _).mem_nhds (hn z hz))).hasDerivAt.comp z ((hasDerivAt_id' z).neg)).deriv
        rw [show deriv Q' z=deriv Q (-z)*(-1) from he]
        exact mul_ne_zero (hQN _ (hn z hz)) (neg_ne_zero.2 one_ne_zero)
      · intro z hz
        change Q (-(z+I))=Q (-z)
        have hA:-(z+I)∈S:=by change -h<(-(z+I)).re∧(-(z+I)).re<h;simp [Complex.neg_re];exact ⟨by linarith [hz.2],by linarith [hz.1]⟩
        have e:=hPer _ hA
        rw [show -(z+I)+I=-z by ring] at e
        exact e.symm
      · intro z hz w hw he
        obtain ⟨n,hn'⟩:=hFib _ (hn z hz) _ (hn w hw) he
        refine ⟨-n,?_⟩
        push_cast at hn' ⊢;linear_combination -hn'
      · intro z hz
        exact hRi (by change 0<(-z).re∧(-z).re<h;simp [Complex.neg_re];exact ⟨hz.2,by linarith [hz.1]⟩)
      · intro t
        simpa [Q',neg_mul] using hAxisFr (-t)
      · intro z hz
        exact hLo (by change -h<(-z).re∧(-z).re<0;simp [Complex.neg_re];exact ⟨by linarith [hz.2],hz.1⟩)
    obtain ⟨Ω,β,hΩ,hB,e,he,heh,hEP⟩:=actual_physical_QC_filling C' (mem_singleton 0) hP'd hQ'P
    have hWind:=actual_QC_boundary_wind_positive hΩ hD.isConnected.isPreconnected hD0 hB
    have hPath(t:ℝ):Ω (exp ((t:ℂ)*angularDeck))=Q (-((t:ℂ)*I)):=by
      have hm:exp ((t:ℂ)*angularDeck)∈annularBand e:=by
        rw [←phaseCircle_formula]
        exact annularExp_band (by simp [stripBand,he])
      rw [hEP hm,←phaseCircle_formula,hQ'P _ (hAx t)]
    rw [show (fun t:ℝ=>Ω (exp ((t:ℂ)*angularDeck)))=(fun t:ℝ=>Q (-((t:ℂ)*I))) from funext hPath,
      reverse_contour_wind hh hQD.continuousOn hPer hQOff] at hWind
    change -wind J 0=1 at hWind
    rw [show wind J 0=1 from hW] at hWind
    norm_num at hWind
  have C:JordanCollar K h Q D:=⟨hh,hD,hKD,hAvoidK,hQD,hQN,hPer,hFib,hSides.1,hAxisFr,hSides.2⟩
  obtain ⟨Ω,b,hΩ,hB,e,he,heh,hEq⟩:=actual_physical_QC_filling C (mem_singleton 0) hP (fun _ _=>rfl)
  exact ⟨D,C,Ω,b,hΩ,hB,e,he,heh,hEq⟩

end GeneralMultibrot.ActualAKLSAnalyticAnnularContour
