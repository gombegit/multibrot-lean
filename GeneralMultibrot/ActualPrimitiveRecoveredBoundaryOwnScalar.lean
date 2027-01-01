/- Genuine fixed-boundary chart scalar on a measured core cap, from the
actual recovered frame and retained degree-d jet. The radius is chosen
before physical OO election. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedFrameJet
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
public import GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
public import GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
public import GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Asymptotics
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveNormalizedFrameJet
open GeneralMultibrot.ActualPrimitiveMatedCriticalOrder
open GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
open GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
namespace GeneralMultibrot.ActualPrimitiveRecoveredBoundaryOwnScalar
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_recovered_boundary_own_scalar
    {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)
    (hy:X.a∈frontier (multibrotSet d))
    (hJet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0)
    {height:ℝ}(hHeight:0<height):
    let H:=X.J.symm
    ∃β:BeltramiCoeff,IsQCAnalytic H β∧H 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d X.a→DifferentiableAt ℂ H z)∧
      ∃e h b c a' a E r ξext:ℝ,∃χ:ℂ→ℝ,
      0<E∧E<h∧h<b∧b<c∧c<e∧0<a'∧a'<a∧a<c/(d:ℝ)∧c/(d:ℝ)<E∧
      ContDiff ℝ 1 χ∧(∀z,χ z∈Icc (0:ℝ) 1)∧
      (∀z,matedGreen d X.a H z≤a'→χ z=0)∧
      (∀z,matedGreen d X.a H z∈Icc a b→χ z=1)∧
      (∀z,c≤matedGreen d X.a H z→χ z=0)∧
      0<r∧e<ξext∧ξext<height∧closure (cap d X.a H e)⊆X.model.W∧
      cap d X.a H ξext⊆X.O∧
      DifferentiableOn ℂ (conjugateIter d X.a H) (cap d X.a H ξext)∧
      iteratedDeriv d (conjugateIter d X.a H) (H 0)=(d.factorial:ℂ)∧
      ∃P₀:Tan d (cap d X.a H e),EqOn (fn P₀) X.G (closure (cap d X.a H e))∧
      EqOn (fn P₀) (conjugateIter d X.a H) (closure (cap d X.a H e))∧
      ∃P:Projection d X.a H (cap d X.a H e) P₀ a' a h b c E χ,
      ∃Ψ:Tan d (cap d X.a H e)→ℂ,
      ∃α:Tan d (cap d X.a H E)→L[ℂ]ℂ,
        AnalyticOnNhd ℂ Ψ (ball P₀ r)∧Ψ P₀=0∧
        (∀q,Ψ q=α (tanRestrict P.sub q-P.proj q))∧
        (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hV:cap d X.a H e⊆Z,
          (fderiv ℂ Ψ P₀).comp (tanRestrict hV)≠0)∧
        (∀q∈ball P₀ r,Ψ q=0↔P.proj q=tanRestrict P.sub q)∧r≤P.ε:=by
  let H:=X.J.symm
  have hH0:H 0=0:=by apply X.J.injective;simpa[H] using X.zero.symm
  obtain ⟨β,hH,hAE⟩:=actual_inverse_hybrid_AE_full_core X.qc X.map X.hol
  have hK:H ''filledJuliaSet d X.a=fill X.frame:=by
    rw[←X.map,image_image]
    simp[H]
  have hK0:(0:ℂ)∈fill X.frame:=by rw[←hK];exact ⟨0,(mem_multibrotSet_iff_zero_mem_filled d X.a).1 X.connectedLabel,hH0⟩
  have hKMW:fill X.frame⊆X.model.W:=by
    rw[←X.scaled]
    exact X.model.core.trans (subset_closure.trans X.model.HW)
  have hKOpen:fill X.frame⊆X.O∩X.model.W:=subset_inter X.core hKMW
  have hKOpen':H ''filledJuliaSet d X.a⊆X.O∩X.model.W:=by rw[hK];exact hKOpen
  obtain ⟨t,ht,ht1,hCap⟩:=actual_positive_mated_cap_inside_core_neighborhood
    hd X.connectedLabel H (X.Oopen.inter X.model.Wopen) hKOpen' (E:=height) hHeight
  let U:=cap d X.a H (t/2)
  obtain ⟨hUo,hUc,hUb,hUcomp,hUcl,hUzero⟩:=actual_mated_open_cap hd X.connectedLabel H (half_pos ht)
  have hU0:(0:ℂ)∈U:=hH0 ▸ hUzero
  have hUcap:closure U⊆cap d X.a H (3*t/4):=fun z hz=>(hUcl hz).trans_lt (show t/2<3*t/4 by linarith)
  have hHolG:DifferentiableOn ℂ X.G X.O:=(actual_jet_frame_holomorphic hd X.frame).mono X.sub
  have hConj:EqOn X.G (conjugateIter d X.a H) X.O:=by
    intro z hz
    apply X.J.injective
    change X.J (X.G z)=X.J (H (criticalIter d X.a (H.symm z)))
    rw[X.conj z hz]
    simp[H]
  have hSmallCap:cap d X.a H (3*t/4)⊆X.O:=fun z hz=>
    (hCap (subset_closure (show z∈cap d X.a H t from hz.trans (show 3*t/4<t by linarith)))).1
  have hHol:DifferentiableOn ℂ (conjugateIter d X.a H) (cap d X.a H (3*t/4)):=
    (hHolG.mono hSmallCap).congr (fun z hz=>(hConj (hSmallCap hz)).symm)
  have hG0:AnalyticAt ℂ X.G 0:=(hHolG.analyticOnNhd X.Oopen) _ (X.core hK0)
  have hM0:(0:ℂ)∈cap d X.a H (3*t/4):=hUcap (subset_closure hU0)
  have hGA:AnalyticAt ℂ (conjugateIter d X.a H) 0:=
    (hHol.analyticOnNhd (actual_mated_open_cap hd X.connectedLabel H (by positivity:0<3*t/4)).1) _ hM0
  have hOrd:=actual_mated_critical_order hd H hH0 hGA
  have hLoc:X.G=ᶠ[𝓝 (0:ℂ)] conjugateIter d X.a H:=
    by
      filter_upwards [X.Oopen.mem_nhds (X.core hK0)] with z hz
      exact hConj hz
  have hOrdG:analyticOrderAt (fun z=>X.G z-X.G 0) 0=d:=by
    have heq : (fun z=>X.G z-X.G 0) =ᶠ[𝓝 (0:ℂ)] (fun z=>conjugateIter d X.a H z - conjugateIter d X.a H 0) :=
      hLoc.mono fun z hz=>congrArg₂ (· - ·) hz hLoc.eq_of_nhds
    rw [analyticOrderAt_congr heq]
    exact hOrd
  obtain ⟨hN,hD⟩:=actual_normalized_frame_jet hd X.frame hG0 hOrdG hJet
  have hUO:closure U⊆X.O:=hUcap.trans hSmallCap
  have hDiff:DiffContOnCl ℂ X.G U:=⟨hHolG.mono (subset_closure.trans hUO),hHolG.continuousOn.mono hUO⟩
  obtain ⟨p₀,hp₀⟩:=exists_tan hUb (d:=d) (F:=fun z=>X.G z-z^d)
    (hDiff.sub ((differentiable_pow d).diffContOnCl)) (by
      simpa only [Nrm, zero_pow (by omega:d≠0), sub_zero, sub_right_comm] using hN)
  have hpEq:EqOn (fn p₀) X.G (closure U):=by
    intro z hz
    rw[fn_of p₀ hz,hp₀ ⟨z,hz⟩]
    ring
  have hpBase:EqOn (fn p₀) (conjugateIter d X.a H) (closure U):=
    fun z hz=>(hpEq hz).trans (hConj (hUO hz))
  have hJet':iteratedDeriv d (conjugateIter d X.a H) (H 0)=(d.factorial:ℂ):=by
    rw[hH0,←hLoc.iteratedDeriv_eq d]
    exact hD
  obtain ⟨e,h,b,c,a',a,χ,he,he21,he10,he0,ha',haa,hOrd,hc0,hc1,hc2,hχ,A,B,C,Γ,
    hComp₀,hRet₀,hComp₁,hRet₁,Ψ,hΨ,hΨ0,hΨD,hΨPull,hα,hAny,hClass⟩:=
    actual_boundary_nondegenerate_any_common_scalar_literal hd hy hH hH0 hAE
      hUo hUb hU0 (ξ:=t/4) (ξext:=3*t/4) (by positivity) (by linarith)
      (fun z hz=>hz.trans (show t/4 < t/2 by linarith)) hUcap hHol p₀ hpBase hJet'
  obtain ⟨α,hαEq,hαD⟩:=hα
  let P₀:=tanRestrict A.sub p₀
  have hP₀:EqOn (fn P₀) X.G (closure (cap d X.a H (e 0))):=by
    intro z hz
    rw[fn_tanRestrict_eq A.sub p₀ hz]
    exact hpEq (closure_mono A.sub hz)
  have hW:closure (cap d X.a H (e 0))⊆X.model.W:=fun z hz=>
    (hCap (closure_mono (show cap d X.a H (e 0) ⊆ cap d X.a H t from fun z hz=>hz.trans (he0.trans (by linarith))) hz)).2
  have hLocal:∀ᶠ q in 𝓝 P₀,AnalyticAt ℂ Ψ q∧
      (Ψ q=0↔B.proj q=tanRestrict B.sub q):=
    hΨ.eventually_analyticAt.and hClass
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.1 hLocal
  let r':ℝ:=min r (B.ε/2)
  have hr':0<r':=lt_min hr (half_pos B.εpos)
  have hAll(q:Tan d (cap d X.a H (e 0)))(hq:q∈ball P₀ r'):=hBall (ball_subset_ball (min_le_left _ _) hq)
  exact ⟨β,hH,hH0,hAE,e 0,h 1,b 1,c 1,a',a,e 1,r',3*t/4,χ 1,
    he 1,(hOrd 1).2.1,(hOrd 1).2.2.1,(hOrd 1).2.2.2.1,hc1,ha',haa,
    (hOrd 1).2.2.2.2.1,(hOrd 1).2.2.2.2.2,
    (hχ 1).1,(hχ 1).2.1,(hχ 1).2.2.1,(hχ 1).2.2.2.1,(hχ 1).2.2.2.2,
    hr',he0.trans (by linarith),(show 3*t/4<t by linarith).trans ht1,hW,hSmallCap,hHol,hJet',P₀,hP₀,
    (fun z hz=>(hP₀ hz).trans (hConj (hUO (closure_mono A.sub hz)))),B,Ψ,α,(fun q hq=>(hAll q hq).1),hΨ0,hαEq,hAny,
    (fun q hq=>(hAll q hq).2),(min_le_right _ _).trans (by linarith[B.εpos])⟩
end GeneralMultibrot.ActualPrimitiveRecoveredBoundaryOwnScalar
