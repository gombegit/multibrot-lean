module
public import GeneralMultibrot.ActualAKLSAnalyticAnnularContour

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
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour
namespace GeneralMultibrot.ActualAKLSOuterSideContourFill
set_option maxHeartbeats 5000000
theorem actual_outer_side_analytic_contour_fill {P:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (hP:DifferentiableOn ℂ P (annularBand h))(hPi:InjOn P (annularBand h))
    (hOut:∀w∈annularBand h,1<‖w‖→P w∉TauCeti.filledHull
      ((fun t:ℝ=>P (annularExp ((t:ℂ)*I))) '' Icc 0 1)):
    ∃Ω:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic Ω β∧
      (Ω '' ball (0:ℂ) 1=TauCeti.filledHull ((fun t:ℝ=>P (annularExp ((t:ℂ)*I))) '' Icc 0 1)
        \((fun t:ℝ=>P (annularExp ((t:ℂ)*I))) '' Icc 0 1))∧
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
  have hRo:MapsTo Q Splus (closure D)ᶜ:=by
    intro z hz
    rw [show closure D=TauCeti.filledHull Γ from hΓ.closure_filledHull_sdiff]
    exact hOut _ (annularExp_band (hPlus hz)) (by
      unfold annularExp;rw [norm_exp];apply Real.one_lt_exp_iff.2;simpa [mul_re] using mul_pos Real.two_pi_pos hz.1)
  have hLi:MapsTo Q Sminus D:=hL.resolve_right (fun hLo=>notBothOut hLo hRo)
  let k:=h/4
  have hk:0<k:=by dsimp [k];positivity
  have hkh:k<h:=by dsimp [k];linarith
  let p:=Q (-(h/2:ℝ):ℂ)
  have hp:p∈D:=hLi (by simp [Sminus,stripBand,hh])
  let K:Set ℂ:={p}
  have hKD:K⊆D:=singleton_subset_iff.2 hp
  let T:=stripBand (-k) k
  have hTS:T⊆S:=by intro z hz;exact ⟨by linarith [hz.1],hz.2.trans hkh⟩
  have hAvoidK:MapsTo Q T Kᶜ:=by
    intro z hz hzK
    have he:Q z=Q (-(h/2:ℝ):ℂ):=hzK
    obtain ⟨n,hn⟩:=hFib _ (hTS hz) _ (by simp [S,stripBand,hh];linarith) he
    have hre:=congrArg Complex.re hn
    simp at hre
    have hz':-k<z.re:=hz.1
    dsimp [k] at hz'
    linarith
  have C:JordanCollar K k Q D:=by
    refine ⟨hk,hD,hKD,hAvoidK,hQD.mono hTS,?_,?_,?_,?_,?_,?_⟩
    · intro z hz;exact hQN z (hTS hz)
    · intro z hz;exact hPer z (hTS hz)
    · intro z hz w hw;exact hFib z (hTS hz) w (hTS hw)
    · intro z hz;exact hLi ⟨by linarith [hz.1],hz.2⟩
    · intro t;exact hDFr.symm ▸ hAxis t
    · intro z hz;exact hRo ⟨hz.1,hz.2.trans hkh⟩
  have hAnn:annularBand k⊆annularBand h:=by
    intro w hw
    exact ⟨(Real.exp_le_exp.2 (by nlinarith [Real.two_pi_pos])).trans_lt hw.1,
      hw.2.trans_le (Real.exp_le_exp.2 (by nlinarith [Real.two_pi_pos]))⟩
  obtain ⟨Ω,b,hΩ,hB,e,he,heh,hEq⟩:=actual_physical_QC_filling C (mem_singleton p) (hP.mono hAnn) (fun _ _=>rfl)
  exact ⟨Ω,b,hΩ,hB.image_eq,e,he,heh.trans hkh,hEq⟩

end GeneralMultibrot.ActualAKLSOuterSideContourFill
