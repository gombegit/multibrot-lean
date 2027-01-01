/- Literal angular order of two accesses in one and the same
global exterior logarithm. In contrast to circle representatives,
the result controls the actual integer winding of the connecting
physical exterior sector. -/
module
public import GeneralMultibrot.ActualOrdinaryAccessCommonLog
public import GeneralMultibrot.ActualCharacteristicGapWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDLOrdinaryGlobalOrder GeneralMultibrot.ActualAKLSExteriorArcOrder
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ArcOrder
namespace GeneralMultibrot.ActualOrdinaryAccessCommonLog
set_option maxHeartbeats 2900000

theorem actual_common_ordinary_log_weak_order {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ L:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)
    (hKG:K⊆filledJuliaSet d c)
    (hLd:DifferentiableOn ℂ L half)(hLE:∀z∈half,exp (L z)=θ (globalChi d hd c (exp z)))
    {b:ℂ}(hInf:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b))
    {α β a a':ℝ}(hAB:α<β)(hNe:phaseAngle α≠phaseAngle β)
    (hA:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*α:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*a:ℝ)*I)))
    (hB:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*β:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*a':ℝ)*I))):
    a≤a':=by
  let u:ℝ→ℝ→ℂ:=fun A s=>(Real.exp s:ℂ)+(2*π*A:ℝ)*I
  let G:ℝ→ℝ→ℂ:=fun A s=>L (u A s)
  have hDom(A s:ℝ):u A s∈half:=by
    change 0<((Real.exp s:ℂ)+(2*π*A:ℝ)*I).re
    simpa only[add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero] using Real.exp_pos s
  have hCont(A:ℝ):Continuous (G A):=hLd.continuousOn.comp_continuous (by unfold u;fun_prop) (hDom A)
  have hPr(A s:ℝ):exp (G A s)=θ (pr d hd c A s):=by
    dsimp[G,u,pr]
    rw[hLE _ (hDom A s),exp_add,←ofReal_exp,phaseAngle]
    rfl
  obtain ⟨lam,hLam,hRatio⟩:=theta_principal_ratio E hK
  have hActual(A:ℝ):Continuous (θ∘pr d hd c A)∧
      (∀s,1<‖θ (pr d hd c A s)‖)∧Tendsto (fun s=>‖θ (pr d hd c A s)‖) atTop atTop∧
      Tendsto (fun s=>θ (pr d hd c A s)/(‖θ (pr d hd c A s)‖:ℂ)) atTop
        (𝓝 ((lam/(‖lam‖:ℂ))*phaseAngle A)):=
    actual_ordinary_exterior_path hd hc E hK hKG hLam hRatio A
  have hPos(A s:ℝ):0<(G A s).re:=by
    have H:1<‖exp (G A s)‖:=by rw[hPr];exact (hActual A).2.1 s
    rwa[norm_exp,Real.one_lt_exp_iff] at H
  have hHigh(A:ℝ):Tendsto (fun s=>(G A s).re) atTop atTop:=by
    refine (Real.tendsto_log_atTop.comp (hActual A).2.2.1).congr ?_
    intro s
    change Real.log ‖θ (pr d hd c A s)‖=(G A s).re
    rw[←hPr,norm_exp,Real.log_exp]
  have hInput(A:ℝ):Tendsto (u A) atTop (comap re atTop):=
    tendsto_comap_iff.2 (Real.tendsto_exp_atTop.congr (fun s=>by
      change Real.exp s=((Real.exp s:ℂ)+(2*π*A:ℝ)*I).re
      simp only[add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]))
  have hFar(A:ℝ):Tendsto (fun s=>(G A s).im) atTop (𝓝 (2*π*A+b.im)):=by
    have H:=((continuous_im.continuousAt.tendsto).comp (hInf.comp (hInput A))).const_add (2*π*A)
    refine H.congr ?_
    intro s
    change 2*π*A+(L (u A s)-u A s).im=(G A s).im
    simp [G,u]
  have hLowA:Tendsto (G α) atBot (𝓝 ((2*π*a:ℝ)*I)):=
    hA.comp Real.tendsto_exp_atBot_nhdsGT
  have hLowB:Tendsto (G β) atBot (𝓝 ((2*π*a':ℝ)*I)):=
    hB.comp Real.tendsto_exp_atBot_nhdsGT
  have hDis:Dis (G α) (G β):=by
    intro s t he
    have H:=congrArg exp he
    rw[hPr,hPr] at H
    exact actual_ordinary_rays_disjoint hd hc E hKG hNe s t H
  have H:=actual_exterior_log_arc_ends_order (hCont α) (hCont β) (hPos α) (hPos β) hDis
    (show Tendsto (fun s=>(G α s).re) atBot (𝓝 0) by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hLowA)
    (show Tendsto (fun s=>(G β s).re) atBot (𝓝 0) by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hLowB)
    (hHigh α) (hHigh β)
    (show Tendsto (fun s=>(G α s).im) atBot (𝓝 (2*π*a)) by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hLowA)
    (show Tendsto (fun s=>(G β s).im) atBot (𝓝 (2*π*a')) by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hLowB)
    (hFar α) (hFar β) (by linarith[mul_lt_mul_of_pos_left hAB Real.two_pi_pos])
  exact le_of_mul_le_mul_left H Real.two_pi_pos

theorem actual_common_ordinary_log_one_turn {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ L:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)
    (hKG:K⊆filledJuliaSet d c)
    (hLd:DifferentiableOn ℂ L half)(hLE:∀z∈half,exp (L z)=θ (globalChi d hd c (exp z)))
    (hLp:∀z∈half,L (z+2*π*I)=L z+2*π*I)
    {b:ℂ}(hInf:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b))
    {α β a a':ℝ}(hAB:α<β)(hB1:β<α+1)
    (hA:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*α:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*a:ℝ)*I)))
    (hB:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*β:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*a':ℝ)*I))):
    a≤a'∧a'≤a+1:=by
  have hA1:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*(α+1):ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*(a+1):ℝ)*I)):=by
    have H:=hA.add_const (2*π*I)
    rw[show ((2*π*a:ℝ)*I)+(2*π*I)=((2*π*(a+1):ℝ)*I) by push_cast;ring] at H
    refine H.congr' ?_
    filter_upwards[self_mem_nhdsWithin] with t ht
    have hMem:((t:ℂ)+(2*π*α:ℝ)*I)∈half:=by simpa[half] using ht
    rw[show (t:ℂ)+(2*π*(α+1):ℝ)*I=((t:ℂ)+(2*π*α:ℝ)*I)+2*π*I by push_cast;ring,hLp _ hMem]
  exact ⟨actual_common_ordinary_log_weak_order hd hc E hK hKG hLd hLE hInf hAB
      (phaseAngle_ne_of_strict_turn hAB hB1) hA hB,
    actual_common_ordinary_log_weak_order hd hc E hK hKG hLd hLE hInf hB1
      (phaseAngle_ne_of_strict_turn hB1 (by linarith)) hB hA1⟩

end GeneralMultibrot.ActualOrdinaryAccessCommonLog
