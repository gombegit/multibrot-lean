/- Straightening uniqueness for the genuine connected unicritical
model, via supported QC globalization and marked inverse lifts.
No exterior branch stabilization is necessary: conformality on each
successive high Green region is sufficient. The hybrid agreement is
on an OPEN connected Green cap, so the possibly disconnected
punctured filled Julia set is never used. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalGlobalPatch
public import GeneralMultibrot.ActualPrimitiveMarkedExteriorPullbackLimit
public import GeneralMultibrot.ActualPrimitiveMarkedQCPowerPullback
public import GeneralMultibrot.ActualAKLSPolynomialQCLift
public import GeneralMultibrot.ActualDLContextFiniteConjugacy
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveExternalGlobalPatch
open GeneralMultibrot.ActualPrimitiveMarkedExteriorPullbackLimit
open GeneralMultibrot.ActualPrimitiveMarkedQCPowerPullback
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualDLContextFiniteConjugacy GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
set_option maxHeartbeats 6000000

theorem actual_polynomial_QC_lift_with_mark {d:ℕ}(hd:2≤d){a b m n:ℂ}
    {A:ℂ→ℂ}{β:BeltramiCoeff}(hA:IsQCAnalytic A β)(hAVal:A a=b)(hm:m≠0)
    (hMark:criticalIter d b n=A (criticalIter d a m)):
    ∃J:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic J γ∧γ.K≤β.K∧J 0=0∧J m=n∧
      ∀z,criticalIter d b (J z)=A (criticalIter d a z):=by
  obtain ⟨J,δ,hJ,hδK,hJ0,hEq,_⟩:=actual_polynomial_QC_lift hd hA hAVal
  have hJm:J m≠0:=fun he=>hm (hJ.1.1.injective (he.trans hJ0.symm))
  let ζ:=n/J m
  have hPow:n^d=(J m)^d:=add_right_cancel (hMark.trans (hEq m).symm)
  have hζ:ζ^d=1:=by unfold ζ; rw[div_pow,hPow,div_self (pow_ne_zero _ hJm)]
  have hζ0:ζ≠0:=by intro he;rw[he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
  obtain ⟨η,hη,hηK⟩:=actual_affine_QC_one hζ0 0
  obtain ⟨γ,hγ,hγK⟩:=actual_qc_comp_bound hη hJ
  let T:ℂ→ℂ:=fun z=>ζ*J z
  have hT:IsQCAnalytic T γ:=by simpa only [add_zero] using! hγ
  have hγB:γ.K≤β.K:=hγK.trans ((mul_le_mul_of_nonneg_right hηK (by linarith[δ.one_le_K])).trans
    (by simpa only[one_mul] using hδK))
  refine ⟨T,γ,hT,hγB,by simp[T,hJ0],?_,?_⟩
  · dsimp[T,ζ];field_simp[hJm]
  · intro z
    change (ζ*J z)^d+b=A (criticalIter d a z)
    rw[mul_pow,hζ,one_mul]
    exact hEq z

theorem actual_high_holomorphy_inherited {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d){s:ℝ}(hs:0<s)
    {A J:ℂ→ℂ}(hJ:Continuous J)(hJi:Injective J)(hJ0:J 0=0)
    (hEq:∀z,criticalIter d b (J z)=A (criticalIter d a z))
    (hHol:DifferentiableOn ℂ A {z:ℂ|s<greenPotential d a z}):
    DifferentiableOn ℂ J {z:ℂ|s/(d:ℝ)<greenPotential d a z}:=by
  intro z hz
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hz0:z≠0:=by
    intro he;subst z
    change s/(d:ℝ)<greenPotential d a 0 at hz
    rw[greenPotential_zero_of_mem hd ha] at hz
    exact (div_pos hs hdR).not_gt hz
  have hJz:J z≠0:=fun he=>hz0 (hJi (he.trans hJ0.symm))
  have hFz:criticalIter d a z∈{z:ℂ|s<greenPotential d a z}:=by
    change s<greenPotential d a (criticalIter d a z)
    rw[greenPotential_step d hd a z]
    exact (by simpa only[mul_comm] using (div_lt_iff₀ hdR).1 hz)
  have hG:Continuous (fun z=>greenPotential d a z):=(continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id)
  have hO:IsOpen {z:ℂ|s<greenPotential d a z}:=isOpen_lt continuous_const hG
  have hD:=((hHol.differentiableAt (hO.mem_nhds hFz)).comp z
    (hasDerivAt_criticalIter d a z).differentiableAt).hasDerivAt
  have hNe:(d:ℂ)*(J z)^(d-1)≠0:=mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hJz)
  have hEv:criticalIter d b∘J=ᶠ[𝓝 z]A∘criticalIter d a:=Eventually.of_forall hEq
  exact (HasDerivAt.of_comp_left hJ.continuousAt (hasDerivAt_criticalIter d b (J z))
    hD hNe hEv).differentiableAt.differentiableWithinAt

/-- An arbitrary actual local hybrid between connected models,
globalized as a QC homeomorphism, is affine on the entire fill.
The map need not already agree with the model exterior. -/
theorem actual_connected_hybrid_affine_on_fill {d:ℕ}(hd:2≤d){a b m:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {H:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hH:IsQCAnalytic H γ)
    (hH0:H 0=0)(hm:m∈filledJuliaSet d a)(hm0:m≠0)
    {O:Set ℂ}(hO:IsOpen O)(hKO:filledJuliaSet d a⊆O)
    (hConj:∀z∈O,criticalIter d b (H z)=H (criticalIter d a z))
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d a→DifferentiableAt ℂ H z):
    ∃«λ»:ℂ,«λ»≠0∧«λ»^(d-1)=1∧b=«λ»*a∧∀z∈filledJuliaSet d a,H z=«λ»*z:=by
  let K:=filledJuliaSet d a
  let f:=criticalIter d a
  have hK:IsCompact K:=isCompact_filledJuliaSet hd a
  have h0K:(0:ℂ)∈K:=(mem_multibrotSet_iff_zero_mem_filled d a).1 ha
  have haK:a∈K:=by
    have h:=ActualCriticalPairPuzzleItinerary.criticalOrbit_in_filled_of_connected hd ha 1
    simpa only[criticalOrbit_one_of_pos (by omega:d>0)] using h
  have hHm:H m≠0:=fun he=>hm0 (H.injective (he.trans hH0.symm))
  have hVal:H a=b:=by
    have he:=hConj 0 (hKO h0K)
    rw[hH0,criticalIter_zero (by omega:d>0),criticalIter_zero (by omega:d>0)] at he
    exact he.symm
  have hMap:MapsTo f K K:=by
    intro z hz
    change z∈f⁻¹' K
    rwa[preimage_filledJuliaSet hd a]
  obtain ⟨R,hRK⟩:=((hK.union (hK.image H.continuous)).isBounded).subset_ball (0:ℂ)
  have hR0:0<R:=by simpa using mem_ball_zero_iff.1 (hRK (Or.inl h0K))
  let U:=ball (0:ℂ) R
  obtain ⟨βid,hId,hIdK⟩:=actual_affine_QC_one (a:=1) one_ne_zero 0
  have hId':IsQCAnalytic (Homeomorph.refl ℂ) βid:=by simpa only [one_mul,add_zero] using! hId
  obtain ⟨A0,β0,hA0,⟨W0,hW0o,hKW0,hA0eq⟩,hA0off⟩:=
    actual_hybrid_overwrite_inside_actual_cell isOpen_ball ((convex_ball _ _).isSimplyConnected ⟨0,mem_ball_self hR0⟩)
      Metric.isBounded_ball hK ⟨0,h0K⟩ (fun z hz=>hRK (Or.inl hz)) hId' hH
      (by simpa using (show H ''K⊆U from fun z hz=>hRK (Or.inr hz)))
  obtain ⟨δ,hδ,hSmall⟩:=actual_small_green_neighborhood hd a (hW0o.inter hO)
    (fun z hz=>⟨hKW0 hz,hKO hz⟩)
  have hG:Continuous (fun z=>greenPotential d a z):=(continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨w,hw,hMax⟩:=(isCompact_closedBall (0:ℂ) R).exists_isMaxOn ⟨0,mem_closedBall_self hR0.le⟩ hG.continuousOn
  let s:=max 1 (greenPotential d a w+1)
  have hs:0<s:=zero_lt_one.trans_le (le_max_left _ _)
  have hA0Hol:DifferentiableOn ℂ A0 {z:ℂ|s<greenPotential d a z}:=by
    intro z hz
    have hzR:R<‖z‖:=by
      by_contra! hn
      have he : greenPotential d a z ≤ greenPotential d a w := hMax (mem_closedBall_zero_iff.2 hn)
      have hsG:greenPotential d a w+1≤s:=le_max_right _ _
      change s<greenPotential d a z at hz
      linarith
    have hNear:A0=ᶠ[𝓝 z](Homeomorph.refl ℂ : ℂ→ℂ):=by
      filter_upwards[(isOpen_lt continuous_const continuous_norm).mem_nhds hzR] with x hx
      exact hA0off (fun h=>not_lt_of_ge hx.le (mem_ball_zero_iff.1 h))
    exact (differentiableAt_id.congr_of_eventuallyEq hNear).differentiableWithinAt
  let τ:=fun n:ℕ=>s/(d:ℝ)^n
  let η:=fun n:ℕ=>δ/(d:ℝ)^n
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hdpos:0<(d:ℝ):=zero_lt_one.trans hdR
  have hτ(n:ℕ):0<τ n:=by dsimp[τ];positivity
  have hη(n:ℕ):0<η n:=by dsimp[η];positivity
  have hτstep(n:ℕ):τ (n+1)=τ n/(d:ℝ):=by simp[τ,pow_succ,div_div]
  have hηstep(n:ℕ):η (n+1)=η n/(d:ℝ):=by simp[η,pow_succ,div_div]
  have hηle(n:ℕ):η n≤δ:=div_le_self hδ.le (one_le_pow₀ hdR.le)
  have hAll(n:ℕ):∃A:ℂ→ℂ,∃β:BeltramiCoeff,
      IsQCAnalytic A β∧β.K≤β0.K∧
      EqOn A H {z|greenPotential d a z<η n}∧
      DifferentiableOn ℂ A {z|τ n<greenPotential d a z}:=by
    induction n with
    |zero=>
      refine ⟨A0,β0,hA0,le_rfl,?_,?_⟩
      · intro z hz;exact hA0eq ((hSmall z (hz.le.trans (hηle 0))).1)
      · simpa[τ] using hA0Hol
    |succ n ih=>
      obtain ⟨A,β,hA,hβ,hEq,hHol⟩:=ih
      have hFK(z:ℂ)(hz:z∈K):greenPotential d a z<η n:=by
        rw[greenPotential_zero_of_mem_filled hd hz];exact hη n
      have hAa:A a=b:=(hEq (hFK a haK)).trans hVal
      have hMark:criticalIter d b (H m)=A (f m):=
        (hConj m (hKO hm)).trans (hEq (hFK (f m) (hMap hm))).symm
      obtain ⟨J,βJ,hJ,hβJ,hJ0,hJm,hLift⟩:=
        actual_polynomial_QC_lift_with_mark hd hA hAa hm0 hMark
      have hHol':DifferentiableOn ℂ J {z|τ (n+1)<greenPotential d a z}:=by
        rw[hτstep]
        exact actual_high_holomorphy_inherited hd ha (hτ n) hJ.1.1.continuous hJ.1.1.injective hJ0 hLift hHol
      let C: Set ℂ:={z|greenPotential d a z<η (n+1)}
      let C':Set ℂ:=C\{0}
      obtain ⟨hCo,hCs,_⟩:=actual_green_sublevel_properties hd ha (hη (n+1))
      have hCc:IsPreconnected C:=hCs.isPathConnected.isConnected.isPreconnected
      have hCpre:IsPreconnected C':=
        TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
          (E:=ℂ) (by rw[Complex.rank_real_complex];norm_num) hCo hCc
          isClosed_singleton Set.subsingleton_singleton.isDiscrete
      have hF(z:ℂ)(hz:z∈C):greenPotential d a (f z)<η n:=by
        change greenPotential d a z<η (n+1) at hz
        change greenPotential d a (criticalIter d a z) < η n
        rw[greenPotential_step d hd a z]
        rw[hηstep] at hz
        exact (by simpa only[mul_comm] using (lt_div_iff₀ hdpos).1 hz)
      have hO'(z:ℂ)(hz:z∈C):z∈O:=(hSmall z (hz.le.trans (hηle (n+1)))).2
      have hPow:∀z∈C',(J z)^d=(H z)^d:=by
        intro z hz
        exact add_right_cancel ((hLift z).trans ((hEq (hF z hz.1)).trans (hConj z (hO' z hz.1)).symm))
      have hmC:m∈C':=⟨by change greenPotential d a m<η (n+1);rw[greenPotential_zero_of_mem_filled hd hm];exact hη (n+1),hm0⟩
      have hNon:∀z∈C',H z≠0:=fun z hz he=>hz.2 (H.injective (he.trans hH0.symm))
      have hJH:=actual_power_lifts_agree_on_connected (by omega:0<d) hCpre
        hJ.1.1.continuous.continuousOn H.continuous.continuousOn hNon hPow hmC hJm
      refine ⟨J,βJ,hJ,hβJ.trans hβ,?_,hHol'⟩
      intro z hz
      by_cases he:z=0
      · rw[he,hJ0,hH0]
      · exact hJH ⟨hz,he⟩
  choose A B hA hBK hAEq hAHol using hAll
  let AHomeo:=fun n=>(hA n).1.1.homeomorph (A n)
  have hQC(n:ℕ):IsQCGeometric (AHomeo n) β0.K:=
    isQCGeometric_of_isQCAnalytic β0.one_le_K (normInf_bound_of_K_le β0.one_le_K (hBK n)) (hA n)
  have hEqK:∀n,EqOn (AHomeo n) H K:=by
    intro n z hz
    apply hAEq n
    change greenPotential d a z<η n
    rw[show greenPotential d a z=0 from greenPotential_zero_of_mem_filled hd hz]
    exact hη n
  have hA0mark:∀n,AHomeo n 0=0:=fun n=>(hEqK n h0K).trans hH0
  have hAm:∀n,AHomeo n m=H m:=fun n=>hEqK n hm
  have hτLim:Tendsto τ atTop (𝓝 0):=by
    have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hdpos.le) ((inv_lt_one₀ hdpos).2 hdR)
    simpa[τ,inv_pow,div_eq_mul_inv,mul_comm] using h.const_mul s
  have hExterior:∀z∉K,∃U:Set ℂ,IsOpen U∧z∈U∧
      ∀ᶠ n in atTop,DifferentiableOn ℂ (AHomeo n) U:=by
    intro z hz
    let t:=greenPotential d a z/2
    have ht:0<t:=half_pos (greenPotential_pos_of_not_mem_filled hd hz)
    let V: Set ℂ:={w|t<greenPotential d a w}
    refine ⟨V,isOpen_lt continuous_const hG,by change t<greenPotential d a z;dsimp[t] at *;linarith,?_⟩
    filter_upwards[hτLim.eventually (Iio_mem_nhds ht)] with n hn
    exact (hAHol n).mono (fun w hw=>hn.trans hw)
  obtain ⟨ψ,E,βE,hψ,hE,hJoint,hEH,hE0,hEm,hEhol,«λ»,hLambdaArg,hAff⟩:=
    actual_marked_pullback_limit_affine hK hQC (Ne.symm hm0) (Ne.symm hHm) hA0mark hAm hH hHybrid hEqK hExterior
  have hScale(z:ℂ)(hz:z∈K):H z=«λ»*z:=by rw[←hEH hz,hAff,hE0,add_zero]
  have hbEq:b=«λ»*a:=hVal.symm.trans (hScale a haK)
  have hConjM : criticalIter d b (H m) = H (f m) := hConj m (hKO hm)
  rw[hScale m hm,hScale (f m) (hMap hm),hbEq] at hConjM
  change («λ»*m)^d+«λ»*a=«λ»*(m^d+a) at hConjM
  have hP:«λ»^d*m^d=«λ»*m^d:=by rw[mul_pow] at hConjM;linear_combination hConjM
  have hLambdaArgd:«λ»^d=«λ»:=mul_right_cancel₀ (pow_ne_zero _ hm0) hP
  have hLambdaArgP:«λ»^(d-1)=1:=by
    apply mul_right_cancel₀ hLambdaArg
    rw[one_mul,←pow_succ,show (d-1)+1=d by omega]
    exact hLambdaArgd
  exact ⟨«λ»,hLambdaArg,hLambdaArgP,hbEq,hScale⟩

end GeneralMultibrot.ActualPrimitiveConnectedHybridUniqueness
