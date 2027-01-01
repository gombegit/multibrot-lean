/- Complete grand-orbit removal generalizes the actual original-boundary line-field transfer to countable satellite contacts. No invariant line field is needed from an external theorem.
For an actual primitive little return of an all-repelling boundary
parameter, the global normalized holomorphic deformation disk at the
ORIGINAL parameter rules out invariant coefficients on the model.
The hybrid map is conformal AE on the little filled set, so its exact
parameter model inherits the conclusion by first-hit pullback. -/
module
public import GeneralMultibrot.ActualPrimitiveModelNoInvariantCoefficient
public import GeneralMultibrot.ActualB13CountableContactGrandOrbit
public import GeneralMultibrot.ActualPrimitivePeriodicCoefficientSpread
public import GeneralMultibrot.ActualAKLSNoPeriodicFatou
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityCoefficientSpread
open GeneralMultibrot.ActualPrimitivePeriodicCoefficientSpread
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.ActualAKLSAEEntryDistortion
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualPrimitiveModelNoInvariantCoefficient
set_option maxHeartbeats 3600000

theorem actual_grand_contact_null_model_no_invariant_coefficient {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (R:MarkedReturnData d p a)
    (hContact:∀j:ℕ,0<j→j<p→(littleFill R.L∩((criticalIter d a)^[j] '' littleFill R.L)).Countable)
    {H:ℂ≃ₜℂ}{γ:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H γ)(hH0:H 0=0)
    {O:Set ℂ}(hO:IsOpen O)(hKO:littleFill R.L⊆O)
    (hImage:H '' littleFill R.L=filledJuliaSet d b)
    (hConj:∀z∈O,H ((criticalIter d a)^[p] z)=criticalIter d b (H z))
    (hHybrid:∀ᵐ z:ℂ,z∈littleFill R.L → DifferentiableAt ℂ H z)
    (β:NoWanderingDomains.BeltramiCoeff)
    (hOff:∀z∉filledJuliaSet d b,β.μ z=0)
    (hInv:∀ᵐ z:ℂ,β.μ (criticalIter d b z)*conj (dd d z)=β.μ z*dd d z):
    ∀ᵐ z:ℂ,β.μ z=0:=by
  let K:=littleFill R.L
  let F:ℂ → ℂ:=(criticalIter d a)^[p]
  have hK:IsCompact K:=littleFill_isCompact R.L
  have hReturn:MapsTo F K K:=fun z hz=>littleFill_return_invariant R.L hz
  have hSub:K⊆filledJuliaSet d a:=by
    intro z hz
    apply littleCycle_subset_filled hp R.L
    exact mem_littleCycle.2 ⟨0,hp,z,hz,by simp⟩
  -- Remove the COMPLETE grand orbit; its complement is conull
  -- and invariant in both directions under the actual polynomial.
  let Bad:=⋃j:Fin p,if j.val=0 then (∅:Set ℂ) else K∩((criticalIter d a)^[j.val] ''K)
  have hBad:Bad.Countable:=by
    apply Set.countable_iUnion
    intro j
    by_cases e:j.val=0
    · simp[e]
    · rw[if_neg e]
      exact hContact j.val (Nat.pos_of_ne_zero e) j.isLt
  let Ω:=actualCountableContactGrandOrbit d a Bad
  let Good:=Ωᶜ
  let K':=K∩Good
  have hΩ:Ω.Countable:=actual_countable_contact_grand_orbit_countable hd hBad
  have hGood:MeasurableSet Good:=hΩ.measurableSet.compl
  have hK':MeasurableSet K':=hK.measurableSet.inter hGood
  have hGoodAE:∀ᵐ z:ℂ,z∈Good:=actual_countable_contact_grand_orbit_conull hd hBad
  have hK'Return:MapsTo F K' K':=by
    intro z hz
    exact ⟨hReturn hz.1,(actual_countable_contact_grand_orbit_good_iterate (A:=Bad) z p).2 hz.2⟩
  have hFirst:∀z∈K',∀j:ℕ,0<j → j<p → (criticalIter d a)^[j] z∉K':=by
    intro z hz j hj hjp he
    have hc:(criticalIter d a)^[j] z∈Bad:=mem_iUnion.2 ⟨⟨j,hjp⟩,by
      rw[if_neg (ne_of_gt hj)]
      exact ⟨he.1,mem_image_of_mem _ hz.1⟩⟩
    exact he.2 (actual_countable_contact_grand_orbit_contains hc)
  let κ:=β.normInf
  let raw:ℂ → ℂ:=K.indicator fun z=>β.μ (H z)*conj (dz (⇑H) z)/dz (⇑H) z
  let ν:ℂ → ℂ:=fun z=>if ‖raw z‖≤κ then raw z else 0
  have hdz:Measurable (dz (⇑H)):=by unfold dz;fun_prop (disch:=exact measurable_fderiv_apply_const ℝ (⇑H) _)
  have hraw:Measurable raw:=(((β.measurable.comp H.continuous.measurable).mul
    (continuous_conj.measurable.comp hdz)).div hdz).indicator hK.measurableSet
  have hν:Measurable ν:=Measurable.ite (measurableSet_le hraw.norm measurable_const) hraw measurable_const
  have hνB(z:ℂ):‖ν z‖≤κ:=by
    by_cases he:‖raw z‖≤κ
    · simpa [ν,he] using he
    · simpa [ν,he] using β.normInf_nonneg
  have hν0(z:ℂ)(hz:z∉K):ν z=0:=by
    have he:raw z=0:=indicator_of_notMem hz _
    simp [ν,he]
  have hνRaw:∀ᵐ z:ℂ,ν z=raw z:=by
    filter_upwards [actual_qc_ae_pull hH (GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf β)] with z hz
    have he:‖raw z‖≤κ:=by
      by_cases h:z∈K
      · rw [show raw z=β.μ (H z)*conj (dz (⇑H) z)/dz (⇑H) z from indicator_of_mem h _]
        exact turn_le _ hz
      · rw [show raw z=0 from indicator_of_notMem h _,norm_zero]
        exact β.normInf_nonneg
    simp [ν,he]
  have hνRawF:∀ᵐ z:ℂ,ν (F z)=raw (F z):=
    (actual_ae_along_criticalIter (a:=a) (by omega:0<d) hνRaw).mono fun z hz=>hz p
  have hHae:=local_qc_ae_ratio hH γ.one_le_K le_rfl
  have hHaeF:∀ᵐ z:ℂ,DifferentiableAt ℝ H (F z)∧dz (⇑H) (F z)≠0∧
      ‖dzbar (⇑H) (F z)/dz (⇑H) (F z)‖≤(γ.K-1)/(γ.K+1):=
    (actual_ae_along_criticalIter (a:=a) (by omega:0<d) hHae).mono fun z hz=>hz p
  have hHybridF:∀ᵐ z:ℂ,F z∈K → DifferentiableAt ℂ H (F z):=
    (actual_ae_along_criticalIter (a:=a) (by omega:0<d) hHybrid).mono fun z hz=>hz p
  have hN0:∀ᵐ z:ℂ,z≠0:=measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  have hSeedInv:∀ᵐ z:ℂ,z∈K → ν (F z)*conj (dl d a p z)=ν z*dl d a p z:=by
    filter_upwards [hνRaw,hνRawF,hHae,hHaeF,hHybrid,hHybridF,hN0,
      actual_ae_all_dl_ne_zero (by omega:0<d) a,actual_qc_ae_pull hH hInv]
      with z hzν hzνF hA hAF hHyp hHypF hz0 hdl hI hz
    have hzF:F z∈K:=hReturn hz
    let x:=dz (⇑H) z
    let y:=dz (⇑H) (F z)
    let e:=dl d a p z
    let k:=dd d (H z)
    have hx:x≠0:=hA.2.1
    have hy:y≠0:=hAF.2.1
    have he:e≠0:=hdl p
    have hk:k≠0:=mul_ne_zero (by exact_mod_cast (show d≠0 by omega))
      (pow_ne_zero _ (fun hh=>hz0 (H.injective (hh.trans hH0.symm))))
    have hDz:HasDerivAt H x z:=by
      rw [show x=deriv H z from dz_eq_deriv_of_differentiableAt_complex (hHyp hz)]
      exact (hHyp hz).hasDerivAt
    have hDF:HasDerivAt H y (F z):=by
      rw [show y=deriv H (F z) from dz_eq_deriv_of_differentiableAt_complex (hHypF hzF)]
      exact (hHypF hzF).hasDerivAt
    have hE:H∘F=ᶠ[𝓝 z]criticalIter d b∘H:=
      Filter.eventually_of_mem (hO.mem_nhds (hKO hz)) (fun w hw=>hConj w hw)
    have hder:y*e=k*x:=
      ((hDF.comp z (dl_hasDerivAt d a p z)).congr_of_eventuallyEq hE.symm).unique
        ((hasDerivAt_criticalIter d b (H z)).comp z hDz)
    have hI':β.μ (H (F z))*conj k=β.μ (H z)*k:=by
      rw [hConj z (hKO hz)];exact hI
    have hPull:β.μ (H (F z))*conj k/k=β.μ (H z):=(div_eq_iff hk).2 hI'
    rw [hzν,hzνF,show raw z=β.μ (H z)*conj x/x from indicator_of_mem hz _,
      show raw (F z)=β.μ (H (F z))*conj y/y from indicator_of_mem hzF _]
    change β.μ (H (F z))*conj y/y*conj e=β.μ (H z)*conj x/x*e
    calc _=β.μ (H (F z))*conj (y*e)/(y*e)*e:=by rw [map_mul];field_simp [hy,he] <;> ring
         _=β.μ (H (F z))*conj (k*x)/(k*x)*e:=by rw [hder]
         _=(β.μ (H (F z))*conj k/k)*conj x/x*e:=by rw [map_mul];field_simp [hk,hx] <;> ring
         _=_:=by rw [hPull]
  let ν':ℂ→ℂ:=K'.indicator ν
  have hν':Measurable ν':=hν.indicator hK'
  have hν'B(z:ℂ):‖ν' z‖≤κ:=by
    dsimp only [ν']
    by_cases e:z∈K'
    · rw[indicator_of_mem e];exact hνB z
    · rw[indicator_of_notMem e,norm_zero];exact β.normInf_nonneg
  have hν'0:∀z∉K',ν' z=0:=fun z hz=>indicator_of_notMem hz _
  have hν'Inv:∀ᵐ z:ℂ,z∈K'→ν' (F z)*conj (dl d a p z)=ν' z*dl d a p z:=by
    filter_upwards[hSeedInv] with z hz hzK
    dsimp only [ν']
    rw[indicator_of_mem hzK,indicator_of_mem (hK'Return hzK)]
    exact hz hzK.1
  obtain ⟨μ,hμ,hμB,hμK,hμoff,hμinv⟩:=actual_periodic_coefficient_spread hd hp hK' (inter_subset_left.trans hSub)
    hK'Return hFirst hν' hν'B hν'0 hν'Inv
  obtain ⟨δ,hδ⟩:=GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμ β.normInf_lt_one
    (Filter.Eventually.of_forall hμB)
  have hEmpty:=actual_repellingInfinite_boundary_no_interior hd ha haB
  have hδoff:∀z∉filledJuliaSet d a,δ.μ z=0:=hδ.symm ▸ hμoff
  have hδinv:∀ᵐ z:ℂ,δ.μ (criticalIter d a z)*conj (dd d z)=δ.μ z*dd d z:=hδ.symm ▸ hμinv
  have hδZero:=actual_boundary_empty_interior_no_invariant_coefficient hd haB hEmpty δ hδoff hδinv
  have hzH:∀ᵐ z:ℂ,β.μ (H z)=0:=by
    filter_upwards [hδZero,hνRaw,hHae,hGoodAE] with z hz hzR hzD hzGood
    by_cases h:z∈K
    · have hzK':z∈K':=⟨h,hzGood⟩
      have hνeq:ν' z=ν z:=indicator_of_mem hzK' _
      have he:β.μ (H z)*conj (dz (⇑H) z)/dz (⇑H) z=0:=by
        calc _=raw z:=(indicator_of_mem h _).symm
             _=ν z:=hzR.symm
             _=ν' z:=hνeq.symm
             _=μ z:=(hμK z hzK').symm
             _=δ.μ z:=(congrFun hδ z).symm
             _=0:=hz
      have h0:β.μ (H z)*conj (dz (⇑H) z)=0:=by
        have hh:β.μ (H z)*conj (dz (⇑H) z)=0*dz (⇑H) z:=(div_eq_iff hzD.2.1).1 he
        simpa only [zero_mul] using hh
      exact (mul_eq_zero.mp h0).resolve_right ((map_ne_zero _).2 hzD.2.1)
    · apply hOff
      intro he
      rw [←hImage] at he
      obtain ⟨v,hv,hvEq⟩:=he
      exact h (H.injective hvEq ▸ hv)
  filter_upwards [ae_inverse_of_null_image H (GeneralMultibrot.RigidityMRMT.qc_image_null hH) hzH] with w hw
  simpa only [H.apply_symm_apply] using hw

end GeneralMultibrot.ActualPrimitiveModelNoInvariantCoefficient
