/- A zero at the extracted normalized map belongs to the true
fixed label projector, not merely an arbitrary scalar equation.
Its exact fixed vector gives the entire limiting hybrid core and
the critical value is nonzero because the label is on the actual
boundary and nonzero. Supplies all core inputs to weak reentry.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
public import GeneralMultibrot.ActualPrimitiveWeakProjectorZeroEligibleGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
namespace GeneralMultibrot.ActualPrimitiveFixedScalarLimitHybridCore
set_option maxHeartbeats 5000000

theorem actual_fixed_scalar_limit_hybrid_core
    {d:ℕ}(hd:2≤d)(X:JetChart d hd)
    (D:BoundaryScalarDatum X.toCopyCorridorRoomChart)(hy:X.a≠0)
    {G:ℂ→ℂ}{p:Tan d (cap d X.a X.J.symm D.e)}
    (hG:EqOn (fn p) G (closure (cap d X.a X.J.symm D.e)))
    (hp:p∈ball D.p₀ D.r)(hZero:D.Ψ p=0):
    G 0≠0∧
    ∃K O:Set ℂ,∃H:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      IsCompact K∧IsPreconnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧
      (0:ℂ)∈K∧(1:ℂ)∈K∧
      (fun z:ℂ=>G 0*z) ''K⊆X.Up∧
      MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.model.Q∧
      IsOpen O∧((fun z:ℂ=>G 0*z) ''K)⊆O∧O⊆X.Up∧
      IsQCAnalytic H β∧H 0=0∧
      H ''((fun z:ℂ=>G 0*z) ''K)=filledJuliaSet d X.a∧
      (∀z∈O,H (G z)=criticalIter d X.a (H z))∧
      (∀ᵐ z:ℂ,z∈((fun z:ℂ=>G 0*z) ''K)→DifferentiableAt ℂ H z):=by
  let J:=D.P.J p
  let O:=cap d X.a X.J.symm D.E
  let Kphys:=J ''filledJuliaSet d X.a
  have hP:p∈ball D.p₀ D.P.ε:=ball_subset_ball D.rP hp
  have hFixed:D.P.proj p=tanRestrict D.P.sub p:=(D.fixed p hp).1 hZero
  have hO:IsOpen O:=isOpen_lt (matedGreen_continuous hd X.a X.J.symm) continuous_const
  have hK:IsCompact Kphys:=(isCompact_filledJuliaSet hd X.a).image J.continuous
  have hKc:IsPreconnected Kphys:=(connected_filledJulia_and_boundary hd X.connectedLabel).1.isPreconnected.image _ J.continuous.continuousOn
  have hKf:IsPreconnected Kphysᶜ:=by
    rw[show Kphysᶜ=J ''(filledJuliaSet d X.a)ᶜ from (J.image_compl _).symm]
    exact (filledJuliaSet_compl_connected hd X.a).isPreconnected.image _ J.continuous.continuousOn
  have hZeroM:(0:ℂ)∈filledJuliaSet d X.a:=(mem_multibrotSet_iff_zero_mem_filled d X.a).1 X.connectedLabel
  have hJ0:J 0=0:=D.P.Jzero _ hP
  have hK0:(0:ℂ)∈Kphys:=hJ0 ▸ mem_image_of_mem J hZeroM
  have hHeight:0<(D.c/(d:ℝ)+D.E)/2:=by
    have hc:=D.Epos.trans (D.Eh.trans (D.hb.trans D.bc))
    have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
    exact half_pos (add_pos (div_pos hc hdR) D.Epos)
  have hKO:Kphys⊆O:=by
    apply (image_mono ?_).trans (D.P.inner _ hP)
    intro z hz
    exact (greenPotential_zero_of_mem_filled hd hz).trans_le hHeight.le
  have hVQ:cap d X.a X.J.symm D.e⊆X.model.Q:=
    subset_closure.trans (D.room.trans (subset_closure.trans X.model.WQ))
  have hQ:O⊆X.model.Q:=D.P.sub.trans hVQ
  have hOUp:O⊆X.Up:=D.P.sub.trans (subset_closure.trans
    (D.room.trans (subset_closure.trans X.Wsub)))
  obtain ⟨γ,hJinvQC,hJinvAE⟩:=actual_inverse_hybrid_AE_full_core
    (D.P.Jqc _ hP) (rfl: J ''filledJuliaSet d X.a=Kphys) (D.P.hybrid _ hP)
  have hJinv0:J.symm 0=0:=J.injective (by rw[J.apply_symm_apply,hJ0])
  have hImg:J.symm ''Kphys=filledJuliaSet d X.a:=by
    change J.symm ''(J ''filledJuliaSet d X.a)=_
    rw[image_image];simp
  have hC:∀z∈O,J.symm (G z)=criticalIter d X.a (J.symm z):=by
    intro z hz
    apply J.injective
    rw[J.apply_symm_apply,←hG (subset_closure (D.P.sub hz)),
      ←fn_tanRestrict_eq D.P.sub p (subset_closure hz),←hFixed,D.P.ret _ hP _ (subset_closure hz)]
  have hG0val:G 0=J X.a:=by
    apply J.symm.injective
    rw[J.symm_apply_apply,hC 0 (hKO hK0),hJinv0]
    simp only[criticalIter,zero_pow (show d≠0 by omega),zero_add]
  have hG0:G 0≠0:=by
    rw[hG0val,←hJ0]
    exact fun he=>hy (J.injective he)
  have hG0K:G 0∈Kphys:=by
    rw[hG0val]
    refine mem_image_of_mem J ?_
    have hMap:MapsTo (criticalIter d X.a) (filledJuliaSet d X.a) (filledJuliaSet d X.a):=
      fun z hz=>by
        change z∈criticalIter d X.a ⁻¹' filledJuliaSet d X.a
        rw[preimage_filledJuliaSet hd X.a]
        exact hz
    simpa only[criticalIter,zero_pow (show d≠0 by omega),zero_add] using hMap hZeroM
  have hInv:MapsTo G Kphys Kphys:=by
    intro z hz
    obtain ⟨w,hw,hwz⟩:=hz
    have hzK:z∈Kphys:=⟨w,hw,hwz⟩
    have hGval:G z=J (criticalIter d X.a w):=by
      apply J.symm.injective
      rw[J.symm_apply_apply,hC z (hKO hzK),←hwz,J.symm_apply_apply]
    rw[hGval]
    apply mem_image_of_mem
    change w∈criticalIter d X.a ⁻¹' filledJuliaSet d X.a
    rw[preimage_filledJuliaSet hd X.a]
    exact hw
  let A:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ (G 0) hG0
  let K:=A.symm ''Kphys
  have hScaled:(fun z:ℂ=>G 0*z) ''K=Kphys:=by
    change A ''(A.symm ''Kphys)=_
    rw[image_image];simp
  have h0:(0:ℂ)∈K:=by
    refine ⟨0,hK0,A.injective ?_⟩
    change A (A.symm 0)=G 0*0
    rw[A.apply_symm_apply,mul_zero]
  have h1:(1:ℂ)∈K:=by
    refine ⟨G 0,hG0K,A.injective ?_⟩
    change A (A.symm (G 0))=G 0*1
    rw[A.apply_symm_apply,mul_one]
  refine ⟨hG0,K,O,J.symm,γ,hK.image A.symm.continuous,
    hKc.image _ A.symm.continuous.continuousOn,?_,
    ⟨0,h0,1,h1,zero_ne_one⟩,h0,h1,?_,?_,hO,?_,hOUp,hJinvQC,hJinv0,?_,hC,?_⟩
  · change IsPreconnected (A.symm ''Kphys)ᶜ
    rw[←A.symm.image_compl]
    exact hKf.image _ A.symm.continuous.continuousOn
  · rw[hScaled];exact hKO.trans hOUp
  · rw[hScaled];exact hInv.mono_right (hKO.trans hQ)
  · rw[hScaled];exact hKO
  · rw[hScaled];exact hImg
  · rw[hScaled];exact hJinvAE

end GeneralMultibrot.ActualPrimitiveFixedScalarLimitHybridCore
