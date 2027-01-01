/- Exact local analytic unit on overlapping nested fixed-label
scalar residual charts. Unlike equality of their zero sets, this
controls all intersection multiplicities of a tangent parameter
curve. Literal projector compatibility and genuine rank-one
residual directions are explicit geometric inputs. -/
module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveNestedResidualOverlapUnit
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E F G:Type*}
  [NormedAddCommGroup E][NormedSpace ℂ E]
  [NormedAddCommGroup F][NormedSpace ℂ F]
  [NormedAddCommGroup G][NormedSpace ℂ G]

/-- The leading vector of a nontrivial analytic chord obeys the
literal derivative identity. This does not assume the chord has
nonzero first derivative, so all orders of tangency are retained. -/
theorem actual_chord_leading_derivative
    {p:F}{c:ℂ}{u v:ℂ→F}{R:F→G}{τ:F→L[ℂ]G}
    (hR:AnalyticAt ℂ R p)
    (hu:Tendsto u (𝓝 c) (𝓝 p))(hv:Tendsto v (𝓝 c) (𝓝 p))
    {w:ℂ→F}{k:ℕ}(hw:ContinuousAt w c)
    (hFac:∀ᶠ t in 𝓝 c,u t-v t=(t-c)^k•w t)
    (hChord:∀ᶠ t in 𝓝 c,R (u t)-R (v t)=τ (u t-v t)):
    (fderiv ℂ R p) (w c)=τ (w c):=by
  let L:=fderiv ℂ R p
  let S:F→G:=fun x=>R x-L x
  have hSA:AnalyticAt ℂ S p:=hR.sub (L.analyticAt _)
  have hSD:fderiv ℂ S p=0:=by
    have h:HasFDerivAt S (L-L) p:=hR.differentiableAt.hasFDerivAt.sub L.hasFDerivAt
    rw[h.fderiv,sub_self]
  have hStrict:HasStrictFDerivAt S (0:F→L[ℂ]G) p:=hSD ▸ hSA.hasStrictFDerivAt
  let A:=τ-L
  have hA:∀ᶠ t in 𝓝 c,S (u t)-S (v t)=A (u t-v t):=by
    filter_upwards[hChord] with t ht
    change R (u t) - L (u t) - (R (v t) - L (v t)) = (τ-L) (u t-v t)
    rw [sub_apply, ← ht, map_sub]
    abel
  by_contra hne
  have hAz:A (w c)≠0:=by
    intro he;apply hne
    exact (sub_eq_zero.1 he).symm
  have hw0:w c≠0:=fun he=>hAz (by rw[he,map_zero])
  have hAzP:0<‖A (w c)‖:=norm_pos_iff.2 hAz
  have hwP:0<‖w c‖:=norm_pos_iff.2 hw0
  let ε:NNReal:=⟨‖A (w c)‖/(2*‖w c‖),by positivity⟩
  have hε:0<(ε:ℝ):=div_pos hAzP (mul_pos (by norm_num) hwP)
  obtain ⟨N,hN,hLip⟩:=hStrict.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa using hε)
  have hDiff:∀ᶠ t in 𝓝 c,‖A (u t-v t)‖≤(ε:ℝ)*‖u t-v t‖:=by
    filter_upwards[hu.eventually hN,hv.eventually hN,hA] with t htU htV htA
    have h:=lipschitzOnWith_iff_norm_sub_le.1 hLip htU htV
    rwa[htA] at h
  have hBound:∀ᶠ t in 𝓝[≠] c,‖A (w t)‖≤(ε:ℝ)*‖w t‖:=by
    filter_upwards[hDiff.filter_mono nhdsWithin_le_nhds,hFac.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hfac hneT
    change t≠c at hneT
    have htP:0<‖t-c‖^k:=pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hneT)) _
    simp only[hfac,map_smul,norm_smul,norm_pow] at ht
    apply (mul_le_mul_iff_right₀ htP).1
    exact ht.trans_eq (by ring)
  have hLim:=hw.tendsto.mono_left (show 𝓝[≠] c≤𝓝 c from nhdsWithin_le_nhds)
  have hALim:Tendsto (fun t=>‖A (w t)‖) (𝓝[≠] c) (𝓝 ‖A (w c)‖):=
    (A.continuous.continuousAt.tendsto.comp hLim).norm
  have hB:=le_of_tendsto_of_tendsto hALim (Tendsto.const_mul (ε:ℝ) hLim.norm) hBound
  have hHalf:(ε:ℝ)*‖w c‖=‖A (w c)‖/2:=by
    change (‖A (w c)‖ / (2*‖w c‖)) * ‖w c‖ = _
    field_simp [hwP.ne']
  rw[hHalf] at hB
  linarith

/-- For two genuine nested residual charts related by literal
injective restriction ν, the scalar denominators along any one
nontrivial analytic parameter germ differ by an analytic unit,
including at higher tangencies. No fixed-point transversality in
the parameter direction is needed. -/
theorem actual_nested_scalar_overlap_unit
    {p:E}{c:ℂ}{q:ℂ→E}{P:E→E}{Q:F→F}
    (ν:E→L[ℂ]F)(hν:Injective ν)
    (hq:AnalyticAt ℂ q c)(hq0:q c=p)
    (hP:AnalyticAt ℂ P p)(hP0:P p=p)(hQ:AnalyticAt ℂ Q (ν p))(hQ0:Q (ν p)=ν p)
    (hRet:∀ᶠ x in 𝓝 p,P (P x)=P x)
    (hCompat:∀ᶠ x in 𝓝 p,Q (ν x)=ν (P x))
    {α ℓ:E→L[ℂ]ℂ}{w:E}{α' ℓ':F→L[ℂ]ℂ}{w':F}
    (hRank:fderiv ℂ (fun x=>x-P x) p=α.smulRight w)
    (hRank':fderiv ℂ (fun x=>x-Q x) (ν p)=α'.smulRight w')
    (hℓ:ℓ w=1)(hℓ':ℓ' w'=1)
    (hNon:¬∀ᶠ t in 𝓝 c,q t-P (q t)=0):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u c∧u c≠0∧
      (∀ᶠ t in 𝓝 c,ℓ' (ν (q t)-Q (ν (q t)))=u t*ℓ (q t-P (q t))):=by
  let R:E→E:=fun x=>x-P x
  let R':F→F:=fun x=>x-Q x
  let B:ℂ→E:=fun t=>q t-P (q t)
  have hRq:AnalyticAt ℂ R p:=analyticAt_id.sub hP
  have hR'q:AnalyticAt ℂ R' (ν p):=analyticAt_id.sub hQ
  have hB:AnalyticAt ℂ B c:=by exact (hq.sub ((hq0.symm ▸ hP).comp hq))
  have hOrd:analyticOrderAt B c≠⊤:=fun h=>hNon (analyticOrderAt_eq_top.1 h)
  obtain ⟨W,hW,hW0,hFactor⟩:=hB.analyticOrderAt_ne_top.1 hOrd
  have hqT:Tendsto q (𝓝 c) (𝓝 p):=hq0 ▸ hq.continuousAt.tendsto
  have hPT:Tendsto (P∘q) (𝓝 c) (𝓝 p):=hP0 ▸ (hP.continuousAt.tendsto.comp hqT)
  have hChord:∀ᶠ t in 𝓝 c,R (q t)-R (P (q t))=(ContinuousLinearMap.id ℂ E) (q t-P (q t)):=by
    filter_upwards[hqT.eventually hRet] with t ht
    simp[R,ht]
  have hLead:=actual_chord_leading_derivative hRq hqT hPT hW.continuousAt hFactor hChord
  rw[hRank] at hLead
  change α (W c)•w=W c at hLead
  have hα:α (W c)≠0:=by intro he;rw[he,zero_smul] at hLead;exact hW0 hLead.symm
  have hL0:ℓ (W c)≠0:=by
    rw[←hLead,map_smul,hℓ,smul_eq_mul,mul_one];exact hα
  have hTν:Tendsto (fun t=>ν (q t)) (𝓝 c) (𝓝 (ν p)):=ν.continuous.continuousAt.tendsto.comp hqT
  have hTνP:Tendsto (fun t=>ν (P (q t))) (𝓝 c) (𝓝 (ν p)):=ν.continuous.continuousAt.tendsto.comp hPT
  have hFac':∀ᶠ t in 𝓝 c,ν (q t)-ν (P (q t))=(t-c)^(analyticOrderNatAt B c)•ν (W t):=by
    filter_upwards[hFactor] with t ht
    rw[←map_sub,show q t-P (q t)=(t-c)^(analyticOrderNatAt B c)•W t from ht,map_smul]
  have hChord':∀ᶠ t in 𝓝 c,R' (ν (q t))-R' (ν (P (q t)))=
      (ContinuousLinearMap.id ℂ F) (ν (q t)-ν (P (q t))):=by
    filter_upwards[hqT.eventually hCompat,hPT.eventually hCompat,hqT.eventually hRet] with t h1 h2 h3
    change Q (ν (q t))=ν (P (q t)) at h1
    change Q (ν (P (q t)))=ν (P (P (q t))) at h2
    simp[R',h1,h2,h3]
  have hLead':=(actual_chord_leading_derivative hR'q hTν hTνP
    (ν.continuous.continuousAt.comp hW.continuousAt) hFac' hChord')
  rw[hRank'] at hLead'
  change α' (ν (W c))•w'=ν (W c) at hLead'
  have hα':α' (ν (W c))≠0:=by
    intro he;rw[he,zero_smul] at hLead'
    exact hW0 (hν (hLead'.symm.trans (map_zero ν).symm))
  have hL'0:ℓ' (ν (W c))≠0:=by
    rw[←hLead',map_smul,hℓ',smul_eq_mul,mul_one];exact hα'
  let u:ℂ→ℂ:=fun t=>ℓ' (ν (W t))/ℓ (W t)
  have hUA:AnalyticAt ℂ u c:=((ℓ'.analyticAt _).comp ((ν.analyticAt _).comp hW)).div
    ((ℓ.analyticAt _).comp hW) hL0
  have hu0:u c≠0:=div_ne_zero hL'0 hL0
  refine ⟨u,hUA,hu0,?_⟩
  filter_upwards[hqT.eventually hCompat,hFactor,
    ((ℓ.continuous.continuousAt.comp hW.continuousAt).eventually_ne hL0)] with t ht hF hn
  rw[ht,←map_sub]
  change ℓ' (ν (B t))=u t*ℓ (B t)
  rw[hF,map_smul,map_smul,map_smul]
  dsimp[u]
  change ℓ (W t) ≠ 0 at hn
  field_simp [hn]

end GeneralMultibrot.ActualPrimitiveNestedResidualOverlapUnit
