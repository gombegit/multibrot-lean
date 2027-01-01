/- Recover the actual normalized critical jet from the exact source and
target conformal disk coordinates and their degree-d derivative relation.
No rescaling of the physical frame is made. -/
module
public import GeneralMultibrot.FramedUnicriticalGerm
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
public import GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
public import GeneralMultibrot.ActualPrimitiveGenericFixedChartMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
namespace GeneralMultibrot.ActualPrimitiveNormalizedFrameJet
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_analytic_first_factor {f:ℂ→ℂ}(hf:AnalyticAt ℂ f 0)
    (hDer:deriv f 0≠0):
    ∃S:ℂ→ℂ,AnalyticAt ℂ S 0∧S 0=deriv f 0∧
      (∀ᶠ z in 𝓝 (0:ℂ),f z-f 0=z*S z):=by
  let g:ℂ→ℂ:=fun z=>f z-f 0
  have hg:AnalyticAt ℂ g 0:=hf.sub analyticAt_const
  have hOrd:(1:ℕ∞)≤analyticOrderAt g 0:=by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).2
    intro i hi
    have :i=0:=by omega
    subst i
    simp[g]
  obtain ⟨S,hS,hFac⟩:=(natCast_le_analyticOrderAt hg).1 hOrd
  have hFac':∀ᶠ z in 𝓝 (0:ℂ),g z=z*S z:=hFac.mono
    (fun z hz=>by simpa only[sub_zero,pow_one,smul_eq_mul] using hz)
  have hD:HasDerivAt (fun z:ℂ=>z*S z) (S 0) 0:=by
    simpa using! (hasDerivAt_id (0:ℂ)).mul hS.differentiableAt.hasDerivAt
  have hD':HasDerivAt g (S 0) 0:=hD.congr_of_eventuallyEq hFac'
  refine ⟨S,hS,?_,hFac'⟩
  rw[←hD'.deriv]
  simp[g,deriv_sub_const]

theorem actual_normalized_frame_jet {d:ℕ}(hd:2≤d){G:ℂ→ℂ}(L:Frame d G)
    (hG:AnalyticAt ℂ G 0)
    (hOrd:analyticOrderAt (fun z=>G z-G 0) 0=d)
    (hJet:(deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0):
    Nrm d G∧iteratedDeriv d G 0=(d.factorial:ℂ):=by
  have hS:L.source.φ 0=0:=L.source.φ0
  have hT:L.target.φ 0=G 0:=L.target.φ0
  have h0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  have hSa:AnalyticAt ℂ L.source.φ 0:=(L.source.φd.analyticOnNhd isOpen_ball) _ h0
  have hTa:AnalyticAt ℂ L.target.φ 0:=(L.target.φd.analyticOnNhd isOpen_ball) _ h0
  have hSn:deriv L.source.φ 0≠0:=ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball L.source.φd L.source.φb.injOn h0
  have hTn:deriv L.target.φ 0≠0:=ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball L.target.φd L.target.φb.injOn h0
  obtain ⟨S,hSa',hSd,hSE⟩:=actual_analytic_first_factor hSa hSn
  obtain ⟨T,hTa',hTd,hTE⟩:=actual_analytic_first_factor hTa hTn
  have hGA:AnalyticAt ℂ (fun z=>G z-G 0) 0:=hG.sub analyticAt_const
  obtain ⟨Q,hQ,hQ0,hQE⟩:=hGA.analyticOrderAt_eq_natCast.1 hOrd
  have hQlim:Tendsto L.source.φ (𝓝 (0:ℂ)) (𝓝 0):=by simpa[hS] using hSa.continuousAt.tendsto
  have hVlim:Tendsto (fun z:ℂ=>L.ω*z^d) (𝓝 0) (𝓝 0):=by
    have hv:=((continuousAt_id.pow d).const_mul L.ω : ContinuousAt (fun z:ℂ=>L.ω*z^d) 0).tendsto
    simpa[zero_pow (by omega:d≠0)] using hv
  have hE : (fun z=>S z^d*Q (L.source.φ z)) =ᶠ[𝓝[≠](0:ℂ)] (fun z=>L.ω*T (L.ω*z^d)) := by
    filter_upwards[(hSE.filter_mono nhdsWithin_le_nhds),
      (hQlim.eventually hQE).filter_mono nhdsWithin_le_nhds,
      (hVlim.eventually hTE).filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝[≠](0:ℂ), z ∈ ball 0 1 from nhdsWithin_le_nhds (ball_mem_nhds _ one_pos)),
      self_mem_nhdsWithin] with z hse hqe hte hz hne
    have hzn:z≠0:=hne
    rw[hS,sub_zero] at hse
    rw[←L.power z hz,hT] at hte
    simp only[sub_zero,smul_eq_mul] at hqe
    rw [hqe, show L.source.φ z ^ d = z^d * S z^d by rw [hse, mul_pow]] at hte
    apply mul_left_cancel₀ (pow_ne_zero d hzn)
    calc _=(z^d*S z^d)*Q (L.source.φ z):=by ring
      _=(L.ω*z^d)*T (L.ω*z^d):=hte
      _=_:=by ring
  have hAt:S 0^d*Q 0=L.ω*T 0:=by
    have hL:=((hSa'.continuousAt.tendsto).pow d).mul (hQ.continuousAt.tendsto.comp hQlim)
    have hR:= (hTa'.continuousAt.tendsto.comp hVlim).const_mul L.ω
    have he:=tendsto_nhds_unique (hL.mono_left nhdsWithin_le_nhds)
      ((hR.mono_left nhdsWithin_le_nhds).congr' hE.symm)
    exact he
  rw[hSd,hTd,←hJet] at hAt
  have hQone:Q 0=1:=mul_left_cancel₀ (pow_ne_zero _ hSn) (by simpa using hAt)
  have hBig:(fun z:ℂ=>Q z-Q 0)=O[𝓝 0](fun z:ℂ=>z):=
    by simpa only[sub_zero] using hQ.differentiableAt.hasFDerivAt.isBigO_sub
  have hN:Nrm d G:=by
    have hh:= (isBigO_refl (fun z:ℂ=>z^d) (𝓝 0)).mul hBig
    apply hh.congr' ?_ ?_
    · filter_upwards[hQE] with z hz
      simp only[sub_zero,smul_eq_mul] at hz
      rw[hz,hQone]
      ring
    · exact Eventually.of_forall fun z=>by exact (pow_succ z d).symm
  exact ⟨hN, ActualPrimitiveBoundaryNormalizedJet.actual_boundary_normalized_jet
    (by omega : 0 < d) hG hN⟩
end GeneralMultibrot.ActualPrimitiveNormalizedFrameJet
