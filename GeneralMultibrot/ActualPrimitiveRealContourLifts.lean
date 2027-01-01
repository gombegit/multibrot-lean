/- Genuine finite regular contour lifts for a smooth corrected map.
The actual map need not be holomorphic: true local real inverse branches
and covering uniqueness prove complete physical contours. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
namespace GeneralMultibrot.ActualPrimitiveRealContourLifts
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem actual_full_real_contour_lifts {F:ℂ→ℂ}(hF:IsProperMap F)(hFc:ContDiff ℝ 1 F)
    {U:Set ℂ}(hCov:IsCoveringMapOn F U)
    (hDer:∀z,F z∈U→∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt F (E:ℂ→L[ℝ]ℂ) z)
    (C:ℝ→ℂ)(hC:∀t,DifferentiableAt ℝ (C) t)(hCU:∀t,C t∈U):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
      (∀i t,DifferentiableAt ℝ (Q i) t)∧
      (∀i t,F (Q i t)=C t)∧(∀t z,F z=C t→∃i,Q i t=z):=by
  let S:={z:ℂ|F z=C 0}
  have hFin:S.Finite:=by
    have hK:IsCompact S:=hF.isCompact_preimage (isCompact_singleton (x:=C 0))
    refine hK.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl (fun z hz=>?_))
    obtain ⟨E,hE⟩:=hDer z (show F z∈U from (show F z=C 0 from hz).symm ▸ hCU 0)
    let hs:=(hFc.contDiffAt (x:=z)).hasStrictFDerivAt hE (by norm_num)
    exact ⟨hs.toOpenPartialHomeomorph F,hs.mem_toOpenPartialHomeomorph_source,rfl⟩
  haveI:Finite S:=hFin.to_subtype
  letI:Fintype S:=Fintype.ofFinite S
  have hCc:Continuous C:=continuous_iff_continuousAt.2 fun t=>(hC t).continuousAt
  let f:ContinuousMap ℝ ℂ:=⟨C,hCc⟩
  have hEx(s:S):∃! L : ContinuousMap ℝ ℂ, L 0 = s.val ∧ F ∘ L = f:=hCov.existsUnique_continuousMap_lifts f s.property hCU
  let L:S→ContinuousMap ℝ ℂ:=fun s=>Classical.choose (hEx s)
  have hL(s:S):L s 0 = s.val ∧ F ∘ L s = f:=(Classical.choose_spec (hEx s)).1
  let q:S→ℝ→ℂ:=fun s t=>L s t
  have hq(s:S)(t:ℝ):F (q s t)=C t:=congrFun (hL s).2 t
  have hQc(s:S):Continuous (q s):=(L s).continuous
  have hQdiff(s:S)(t:ℝ):DifferentiableAt ℝ (q s) t:=by
    obtain ⟨E,hE⟩:=hDer (q s t) (by rw[hq];exact hCU t)
    have hAD:=hFc.contDiffAt (x:=q s t)
    let B:=hAD.localInverse hE (by norm_num)
    have hBc:ContDiffAt ℝ 1 B (F (q s t)):=hAD.to_localInverse hE (by norm_num)
    have hBg:DifferentiableAt ℝ (B∘C) t:=by
      rw[hq s t] at hBc
      exact (hBc.differentiableAt (by norm_num)).comp t (hC t)
    have hInv:∀ᶠ w in 𝓝 (q s t),B (F w)=w:=(hAD.hasStrictFDerivAt hE (by norm_num)).eventually_left_inverse
    have hEv:∀ᶠ v in 𝓝 t,B (F (q s v))=q s v:=(hQc s).continuousAt.eventually hInv
    have hEq:B∘C=ᶠ[𝓝 t]q s:=by
      filter_upwards[hEv] with v hv
      change B (C v)=q s v
      rw[←hq s v];exact hv
    exact hBg.congr_of_eventuallyEq hEq.symm
  have hAll(t:ℝ)(z:ℂ)(hz:F z=C t):∃s:S,q s t=z:=by
    obtain ⟨A,⟨hAt,hA⟩,_⟩:=hCov.existsUnique_continuousMap_lifts f hz hCU
    let s:S:=⟨A 0,congrFun hA 0⟩
    have hEq:A=L s:=(Classical.choose_spec (hEx s)).2 A ⟨rfl,hA⟩
    exact ⟨s,(congrArg (fun B:ContinuousMap ℝ ℂ=>B t) hEq).symm.trans hAt⟩
  let e:=Fintype.equivFin S
  refine ⟨Fintype.card S,fun i=>q (e.symm i),fun i=>hQdiff _,fun i=>hq _,?_⟩
  intro t z hz
  obtain ⟨s,hs⟩:=hAll t z hz
  exact ⟨e s,by simpa using hs⟩

theorem actual_pseudo_full_real_contour_lifts {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{K:Set ℂ}
    {β:NoWanderingDomains.BeltramiCoeff}(hφQC:NoWanderingDomains.IsQCAnalytic φ β)
    (hK:IsClosed K)(hKE:K⊆D.E)(hq:ContDiff ℝ 1 q)
    (hφ:∀z,φ z=z+q z)(hφ0:φ 0=0)(hOff:∀z∉K,φ z=z)
    {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
    (L n:ℕ)(hn:n≤L*p)(C:ℝ→ℂ)(hC:∀t,DifferentiableAt ℝ C t)
    (hAvoid:∀t,C t∉actualPseudoValues (criticalIter d c∘φ) n):
    ∃m:ℕ,∃Q:Fin m→ℝ→ℂ,
      (∀i t,DifferentiableAt ℝ (Q i) t)∧
      (∀i t,(criticalIter d c∘φ)^[n] (Q i t)=C t)∧
      (∀t z,(criticalIter d c∘φ)^[n] z=C t→∃i,Q i t=z):=by
  let F:=criticalIter d c∘φ
  obtain ⟨hFc,hDer⟩:=actual_pseudo_smooth_horizon_derivatives hd hp D hK hKE hq hφ hφ0 hOff he he2 hSmall L n hn
  refine actual_full_real_contour_lifts (actual_pseudo_iterate_proper (by omega:0<d) c φ n)
      hFc (actual_pseudo_regular_cover (by omega:0<d) hφQC hφ0 n) ?_ C hC hAvoid
  intro z hz
  have hAvoid0:∀i<n,F^[i] z≠0:=by
    intro i hi h
    apply hz
    refine ⟨n-i,⟨by omega,by omega⟩,?_⟩
    change F^[n-i] 0=F^[n] z
    rw[←h,←iterate_add_apply,Nat.sub_add_cancel hi.le]
  obtain ⟨E,hE,_⟩:=hDer z hAvoid0
  exact ⟨E,hE⟩
end GeneralMultibrot.ActualPrimitiveRealContourLifts
