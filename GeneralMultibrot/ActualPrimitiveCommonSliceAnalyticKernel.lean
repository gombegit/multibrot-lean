/- Two genuine submersive analytic defining functions of one local
hybrid class have equal order along ANY analytic parameter curve.
Even one-way inclusion of local zero sets suffices on the COMMON Banach slice, together
with both nonzero Fréchet derivatives, never just the one-dimensional
parameter zero sets. This is the analytic transition alternative to
literal equality of two restricted vector residuals. -/
module
public import GeneralMultibrot.ActualPrimitiveSharedRestrictionAnalyticKernel
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
open GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
namespace GeneralMultibrot.ActualPrimitiveCommonSliceAnalyticUnit
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- Analytic finite orders are detected by asymptotic norm comparison. -/
theorem actual_analytic_order_eq_theta {f g:ℂ→ℂ}{c:ℂ}
    (hf:AnalyticAt ℂ f c)(hg:AnalyticAt ℂ g c)
    (hfN:analyticOrderAt f c≠⊤)(hgN:analyticOrderAt g c≠⊤)
    (hΘ:f=Θ[𝓝 c]g):analyticOrderAt f c=analyticOrderAt g c:=by
  let k:=analyticOrderNatAt f c
  let l:=analyticOrderNatAt g c
  have hPow:(fun t:ℂ=>(t-c)^k)=Θ[𝓝 c](fun t:ℂ=>(t-c)^l):=
    (hf.isTheta_pow_sub hfN).symm.trans (hΘ.trans (hg.isTheta_pow_sub hgN))
  have hT:Tendsto (fun t:ℂ=>t-c) (𝓝 c) (𝓝 0):=by
    have hT := (tendsto_id (x := 𝓝 c)).sub (tendsto_const_nhds (x := c))
    simpa using hT
  have hNot {a b:ℕ}(hab:a<b)
      (hBig:(fun t:ℂ=>(t-c)^a)=O[𝓝 c](fun t:ℂ=>(t-c)^b)):False:=by
    have hLittle:(fun t:ℂ=>(t-c)^b)=o[𝓝 c](fun t:ℂ=>(t-c)^a):=
      (Asymptotics.isLittleO_pow_pow (𝕜:=ℂ) hab).comp_tendsto hT
    have h:=hBig.trans_isLittleO hLittle
    have hne:∃ᶠ t:ℂ in 𝓝[≠] c,(t-c)^a≠0:=
      (show ∀ᶠ t:ℂ in 𝓝[≠] c,(t-c)^a≠0 by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_ne_zero _ (sub_ne_zero.2 ht)).frequently
    exact isLittleO_irrefl hne (h.mono nhdsWithin_le_nhds)
  have he:k=l:=le_antisymm (le_of_not_gt fun h=>hNot h hPow.2)
    (le_of_not_gt fun h=>hNot h hPow.1)
  rw[←Nat.cast_analyticOrderNatAt hfN,←Nat.cast_analyticOrderNatAt hgN,show analyticOrderNatAt f c=analyticOrderNatAt g c from he]

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

/-- At an actual simple transverse direction, the analytic function's
chord is asymptotically equivalent to the amount of transverse
translation, even when the main parameter curve is highly tangent. -/
theorem actual_scalar_transverse_chord_theta {p:E}{c:ℂ}{F:E→ℂ}
    (hF:AnalyticAt ℂ F p){v:E}(hv:fderiv ℂ F p v≠0)
    {q:ℂ→E}{ξ:ℂ→ℂ}(hqt:Tendsto q (𝓝 c) (𝓝 p))
    (hξt:Tendsto ξ (𝓝 c) (𝓝 0)):
    (fun t=>F (q t)-F (q t+ξ t•v))=Θ[𝓝 c]ξ:=by
  let L:=fderiv ℂ F p
  have hv0:v≠0:=fun he=>hv (by rw[he,map_zero])
  have hLv:0<‖L v‖:=norm_pos_iff.2 hv
  have hvP:0<‖v‖:=norm_pos_iff.2 hv0
  let S:E→ℂ:=fun x=>F x-L x
  have hS:AnalyticAt ℂ S p:=hF.sub (L.analyticAt _)
  have hSd:fderiv ℂ S p=0:=by
    have h : HasFDerivAt S (L-L) p := hF.differentiableAt.hasFDerivAt.sub L.hasFDerivAt
    rw [h.fderiv,sub_self]
  have hStrict:HasStrictFDerivAt S (0:E→L[ℂ]ℂ) p:=hSd ▸ hS.hasStrictFDerivAt
  let ε:NNReal:=⟨‖L v‖/(2*‖v‖),by positivity⟩
  have hε:0<(ε:ℝ):=div_pos hLv (mul_pos (by norm_num) hvP)
  obtain ⟨N,hN,hLip⟩:=hStrict.exists_lipschitzOnWith_of_nnNorm_lt ε (by simpa using hε)
  have hvt:Tendsto (fun t=>q t+ξ t•v) (𝓝 c) (𝓝 p):=by
    simpa using hqt.add (hξt.smul tendsto_const_nhds)
  have hErr:∀ᶠ t in 𝓝 c,‖F (q t)-F (q t+ξ t•v)+ξ t*L v‖≤(‖L v‖/2)*‖ξ t‖:=by
    filter_upwards[hqt.eventually hN,hvt.eventually hN] with t ht ht'
    have h:=lipschitzOnWith_iff_norm_sub_le.1 hLip ht ht'
    have hSsub:S (q t)-S (q t+ξ t•v)=F (q t)-F (q t+ξ t•v)+ξ t*L v:=by
      dsimp[S];rw[map_add,map_smul,smul_eq_mul];ring
    have hVsub:q t-(q t+ξ t•v)=-(ξ t•v):=by abel
    rw[hSsub,hVsub,norm_neg,norm_smul] at h
    have he:(ε:ℝ)*(‖ξ t‖*‖v‖)=(‖L v‖/2)*‖ξ t‖:=by
      change (‖L v‖/(2*‖v‖)) * (‖ξ t‖ * ‖v‖) = _
      field_simp [hvP.ne']
    exact h.trans_eq he
  have hUpper:∀ᶠ t in 𝓝 c,‖F (q t)-F (q t+ξ t•v)‖≤(3*‖L v‖/2)*‖ξ t‖:=by
    filter_upwards[hErr] with t ht
    let A:=F (q t)-F (q t+ξ t•v)
    have he:A=A+ξ t*L v-(ξ t*L v):=by ring
    calc ‖A‖=‖A+ξ t*L v-ξ t*L v‖:=congrArg norm he
      _≤‖A+ξ t*L v‖+‖ξ t*L v‖:=norm_sub_le _ _
      _≤(3*‖L v‖/2)*‖ξ t‖:=by rw[norm_mul];change ‖A+ξ t*L v‖≤_ at ht;linarith
  have hLower:∀ᶠ t in 𝓝 c,(‖L v‖/2)*‖ξ t‖≤‖F (q t)-F (q t+ξ t•v)‖:=by
    filter_upwards[hErr] with t ht
    let A:=F (q t)-F (q t+ξ t•v)
    have he:ξ t*L v=A+ξ t*L v-A:=by ring
    have h:‖ξ t*L v‖≤‖A+ξ t*L v‖+‖A‖:=by
      calc ‖ξ t*L v‖=‖A+ξ t*L v-A‖:=congrArg norm he
        _≤‖A+ξ t*L v‖+‖A‖:=norm_sub_le _ _
    rw[norm_mul] at h
    change ‖A+ξ t*L v‖≤_ at ht
    change _≤‖A‖
    linarith
  refine ⟨isBigO_iff.2 ⟨3*‖L v‖/2,hUpper⟩,isBigO_iff.2 ⟨2/‖L v‖,?_⟩⟩
  filter_upwards[hLower] with t ht
  rw[div_mul_eq_mul_div]
  apply (le_div_iff₀ hLv).2
  nlinarith [ht]


/-- One-way inclusion between two submersive local analytic classes
already determines all finite intersection
multiplicities of genuine local defining equations on the same slice. -/
theorem actual_common_slice_submersion_unit [CompleteSpace E] {p:E}{c:ℂ}
    {F G:E→ℂ}(hF:AnalyticAt ℂ F p)(hG:AnalyticAt ℂ G p)
    (hF0:F p=0)(hG0:G p=0)
    (hDF:fderiv ℂ F p≠0)(hDG:fderiv ℂ G p≠0)
    (hClass:∀ᶠ x in 𝓝 p,F x=0→G x=0)
    {q:ℂ→E}(hq:AnalyticAt ℂ q c)(hq0:q c=p)
    (hNon:¬∀ᶠ t in 𝓝 c,F (q t)=0):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u c∧u c≠0∧
      ∀ᶠ t in 𝓝 c,G (q t)=u t*F (q t):=by
  obtain ⟨v,hvF,hvG⟩:∃v:E,fderiv ℂ F p v≠0∧fderiv ℂ G p v≠0:=by
    have hEx {L:E→L[ℂ]ℂ}(h:L≠0):∃x,L x≠0:=by
      by_contra! he;apply h;ext x;exact he x
    obtain ⟨v₁,h₁⟩:=hEx hDF
    obtain ⟨v₂,h₂⟩:=hEx hDG
    by_cases ht:fderiv ℂ G p v₁=0
    · by_cases ht':fderiv ℂ F p v₂=0
      · refine ⟨v₁+v₂,?_,?_⟩
        · rw[map_add,ht',add_zero];exact h₁
        · rw[map_add,ht,zero_add];exact h₂
      · exact ⟨v₂,ht',h₂⟩
    · exact ⟨v₁,h₁,ht⟩
  let L:(E × ℂ) →L[ℂ] E:=ContinuousLinearMap.fst ℂ E ℂ+(ContinuousLinearMap.snd ℂ E ℂ).smulRight v
  have hL(x:E × ℂ):L x=x.1+x.2•v:=by simp[L]
  have hLp:L (p,0)=p:=by simp[hL]
  let P : E × ℂ → ℂ := fun x => F (L x)
  have hP:AnalyticAt ℂ P (p,0):=(hLp.symm ▸ hF).comp (L.analyticAt _)
  have hP0:P (p,0)=0:=by simp[P,hLp,hF0]
  have hDP:fderiv ℂ P (p,0) (0,1)≠0:=by
    have hDer:HasFDerivAt F (fderiv ℂ F p) (L (p,0)):=hLp.symm ▸ hF.differentiableAt.hasFDerivAt
    have hDerP : HasFDerivAt P ((fderiv ℂ F p).comp L) (p, 0) := hDer.comp _ L.hasFDerivAt
    rw [hDerP.fderiv]
    simpa[hL] using hvF
  obtain ⟨ξ,hξ,hξ0,hξeq⟩:=impl hP hP0 hDP
  have hqT:Tendsto q (𝓝 c) (𝓝 p):=hq0 ▸ hq.continuousAt.tendsto
  let η:=ξ∘q
  have hη:AnalyticAt ℂ η c:=(hq0.symm ▸ hξ).comp hq
  have hη0:η c=0:=by simp[η,hq0,hξ0]
  have hηT:Tendsto η (𝓝 c) (𝓝 0):=hη0 ▸ hη.continuousAt.tendsto
  let Z:ℂ→E:=fun t=>q t+η t•v
  have hZ:Tendsto Z (𝓝 c) (𝓝 p):=by simpa[Z] using hqT.add (hηT.smul tendsto_const_nhds)
  have hFZ:∀ᶠ t in 𝓝 c,F (Z t)=0:=by
    filter_upwards[(hqT.prodMk_nhds hηT).eventually hξeq] with t ht
    have hh:=ht.2 (show ξ (q t)=η t from rfl)
    simpa[P,hL,Z,η] using hh
  have hGZ:∀ᶠ t in 𝓝 c,G (Z t)=0:=by
    filter_upwards[hZ.eventually hClass,hFZ] with t ht hu
    exact ht hu
  have hFCh:=(actual_scalar_transverse_chord_theta hF hvF hqT hηT)
  have hGCh:=(actual_scalar_transverse_chord_theta hG hvG hqT hηT)
  have hFEq:(F∘q)=ᶠ[𝓝 c]fun t=>F (q t)-F (Z t):=by
    filter_upwards[hFZ] with t ht;change F (q t)=F (q t)-F (Z t);rw[ht,sub_zero]
  have hGEq:(G∘q)=ᶠ[𝓝 c]fun t=>G (q t)-G (Z t):=by
    filter_upwards[hGZ] with t ht;change G (q t)=G (q t)-G (Z t);rw[ht,sub_zero]
  have hΘF:(F∘q)=Θ[𝓝 c]η:=hFEq.isTheta.trans hFCh
  have hΘG:(G∘q)=Θ[𝓝 c]η:=hGEq.isTheta.trans hGCh
  have hFA:AnalyticAt ℂ (F∘q) c:=(hq0.symm ▸ hF).comp hq
  have hGA:AnalyticAt ℂ (G∘q) c:=(hq0.symm ▸ hG).comp hq
  have hFN:analyticOrderAt (F∘q) c≠⊤:=fun h=>hNon (analyticOrderAt_eq_top.1 h)
  have hGN:analyticOrderAt (G∘q) c≠⊤:=by
    intro he;apply hNon
    obtain ⟨C,hC⟩:=isBigO_iff.1 ((hΘF.trans hΘG.symm).1)
    filter_upwards[hC,analyticOrderAt_eq_top.1 he] with t ht hz
    rw[show (G∘q) t=0 from hz,norm_zero,mul_zero] at ht
    exact norm_eq_zero.1 (le_antisymm ht (norm_nonneg _))
  exact actual_equal_order_scalar_unit hFA hGA hFN
    (actual_analytic_order_eq_theta hFA hGA hFN hGN (hΘF.trans hΘG.symm))

end GeneralMultibrot.ActualPrimitiveCommonSliceAnalyticUnit
