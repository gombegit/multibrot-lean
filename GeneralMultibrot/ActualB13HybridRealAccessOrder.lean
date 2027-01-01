/- Genuine angular order of literal real accesses through a
globally extended hybrid chart. The single calibrated logarithm
preserves the full turn, not only a circular phase list. -/
module
public import GeneralMultibrot.ActualB13HybridCommonExteriorLog
public import GeneralMultibrot.ActualArcOrderCore
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualCharacteristicGapWidth
public import GeneralMultibrot.ActualB13OneTurnDeckSynchronization
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ArcOrder
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

/- Local order comparison, from the existing ArcOrderCore and the
   pinned ActualAKLSExteriorArcOrder argument, kept private here
   so the actual continuous hybrid log proof depends directly on
   the checked core, without a central rebuild of the old module. -/
/-- If the imaginary limits at the right end are strictly ordered,
the corresponding left-end imaginary limits have the same weak order. -/
private theorem actual_B13_rank_proper_arc_ends_order {g h:ℝ→ℂ}
    (hg:Arc g)(hh:Arc h)(hDis:Dis g h)
    (hgR:Tendsto (fun s=>(g s).re) atTop atTop)
    (hhR:Tendsto (fun s=>(h s).re) atTop atTop)
    {a b c e:ℝ}
    (hg0:Tendsto (fun s=>(g s).im) atBot (𝓝 a))
    (hh0:Tendsto (fun s=>(h s).im) atBot (𝓝 b))
    (hg1:Tendsto (fun s=>(g s).im) atTop (𝓝 c))
    (hh1:Tendsto (fun s=>(h s).im) atTop (𝓝 e))
    (hce:c < e):a≤b:=by
  by_contra! hba
  have hNear:∀ᶠ s in atBot,(h s).im < (a+b)/2 ∧ (a+b)/2 < (g s).im:=
    (hh0.eventually_lt_const (by linarith)).and (hg0.eventually_const_lt (by linarith))
  obtain ⟨T,hT⟩:=eventually_atBot.1 hNear
  obtain ⟨u,hu,v,hv,hGu,hGv,hE⟩:=exists_good2 hh hg T
  have hBelow:Below h g:=⟨u,v,hGu,hGv,hE,(hT u hu).1.trans (hT v hv).2⟩
  have hRight(s:ℝ):∀ᶠ t in atTop,(h s).re < (h t).re ∧ (g s).re < (h t).re ∧
      (h s).re < (g t).re ∧ (g s).re < (g t).re:=by
    exact (hhR.eventually_gt_atTop (h s).re).and ((hhR.eventually_gt_atTop (g s).re).and
      ((hgR.eventually_gt_atTop (h s).re).and (hgR.eventually_gt_atTop (g s).re)))
  exact not_le_of_gt hce (hBelow.le_end hh hg hDis.symm hRight hh1 hg1)

/-- Straighten only the real coordinate of a lifted exterior arc;
this is an actual coordinate injection from positive real half-plane
to the entire strip-log plane. -/
private def rankLogSqueeze (z:ℂ):ℂ:=(Real.log z.re:ℂ)+(z.im:ℂ)*I

private lemma actual_B13_rank_squeeze_inj {z w:ℂ}(hz:0 < z.re)(hw:0 < w.re)
    (he:rankLogSqueeze z=rankLogSqueeze w):z=w:=by
  have hR:Real.log z.re=Real.log w.re:=by simpa [rankLogSqueeze] using congrArg Complex.re he
  have hI:z.im=w.im:=by simpa [rankLogSqueeze] using congrArg Complex.im he
  apply Complex.ext
  · have h:=congrArg Real.exp hR
    simpa only [Real.exp_log hz,Real.exp_log hw] using h
  · exact hI

/-- The proper-arc ordering theorem applied to two genuine logarithmic
lifts of disjoint exterior curves. Real coordinates tend to zero on
the inner end and infinity on the outer end. -/
private theorem actual_B13_rank_exterior_ends_order {g h:ℝ→ℂ}
    (hg:Continuous g)(hh:Continuous h)
    (hPosg:∀s,0 < (g s).re)(hPosh:∀s,0 < (h s).re)
    (hDis:Dis g h)
    (hgB:Tendsto (fun s=>(g s).re) atBot (𝓝 0))
    (hhB:Tendsto (fun s=>(h s).re) atBot (𝓝 0))
    (hgR:Tendsto (fun s=>(g s).re) atTop atTop)
    (hhR:Tendsto (fun s=>(h s).re) atTop atTop)
    {a b c e:ℝ}
    (hg0:Tendsto (fun s=>(g s).im) atBot (𝓝 a))
    (hh0:Tendsto (fun s=>(h s).im) atBot (𝓝 b))
    (hg1:Tendsto (fun s=>(g s).im) atTop (𝓝 c))
    (hh1:Tendsto (fun s=>(h s).im) atTop (𝓝 e))
    (hce:c < e):a≤b:=by
  let G:=rankLogSqueeze∘g
  let H:=rankLogSqueeze∘h
  have hCont (f:ℝ→ℂ)(hf:Continuous f)(hP:∀s,0<(f s).re):Continuous (rankLogSqueeze∘f):=by
    unfold rankLogSqueeze Function.comp
    exact (continuous_ofReal.comp ((continuous_re.comp hf).log (fun s=>(hP s).ne'))).add
      ((continuous_ofReal.comp (continuous_im.comp hf)).mul continuous_const)
  have hBot (f:ℝ→ℂ)(hP:∀s,0<(f s).re)(hB:Tendsto (fun s=>(f s).re) atBot (𝓝 0)):
      Tendsto (fun s=>((rankLogSqueeze∘f) s).re) atBot atBot:=by
    have h:=Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hB,Eventually.of_forall hP⟩)
    simpa [rankLogSqueeze,Function.comp_def] using h
  have hTop (f:ℝ→ℂ)(hR:Tendsto (fun s=>(f s).re) atTop atTop):
      Tendsto (fun s=>((rankLogSqueeze∘f) s).re) atTop atTop:=by
    simpa [rankLogSqueeze,Function.comp_def] using Real.tendsto_log_atTop.comp hR
  have hD:Dis G H:=fun s t he=>hDis s t (actual_B13_rank_squeeze_inj (hPosg s) (hPosh t) he)
  apply actual_B13_rank_proper_arc_ends_order ⟨hCont g hg hPosg,hBot g hPosg hgB⟩
    ⟨hCont h hh hPosh,hBot h hPosh hhB⟩ hD (hTop g hgR) (hTop h hhR)
  · simpa [G,rankLogSqueeze,Function.comp_def] using hg0
  · simpa [H,rankLogSqueeze,Function.comp_def] using hh0
  · simpa [G,rankLogSqueeze,Function.comp_def] using hg1
  · simpa [H,rankLogSqueeze,Function.comp_def] using hh1
  · exact hce


theorem actual_hybrid_real_access_weak_order {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d){K:Set ℂ}(hK:K⊆filledJuliaSet d c)
    (J:ℂ≃ₜℂ)(hImg:J '' K=filledJuliaSet d a)
    {L:ℂ→ℂ}(hL:ContinuousOn L exteriorLogHalf)
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    (hPos:∀z∈exteriorLogHalf,0<(L z).re){b:ℂ}
    (hInf:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b))
    {A A' B B':ℝ}(hAA':A<A')(hNe:phaseAngle A≠phaseAngle A')
    (hB:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*Real.pi*B:ℝ)*I)))
    (hB':Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A':ℝ)*I)) (𝓝[>]0) (𝓝 ((2*Real.pi*B':ℝ)*I))):
    B≤B':=by
  let u:ℝ→ℝ→ℂ:=fun A s=>(Real.exp s:ℂ)+(2*Real.pi*A:ℝ)*I
  let G:ℝ→ℝ→ℂ:=fun A s=>L (u A s)
  have hRe(A s:ℝ):(u A s).re=Real.exp s:=by
    simp only[u,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
  have hIm(A s:ℝ):(u A s).im=2*Real.pi*A:=by simp[u,add_im,mul_im,mul_re]
  have hDom(A s:ℝ):u A s∈exteriorLogHalf:=by
    change 0<(u A s).re
    rw[hRe]
    exact Real.exp_pos _
  have hCont(A:ℝ):Continuous (G A):=hL.comp_continuous (by unfold u;fun_prop) (hDom A)
  have hP(A s:ℝ):0<(G A s).re:=hPos _ (hDom A s)
  have hInput(A:ℝ):Tendsto (u A) atTop (comap re atTop):=
    tendsto_comap_iff.2 (Real.tendsto_exp_atTop.congr (fun s=>(hRe A s).symm))
  have hRdiff(A:ℝ):Tendsto (fun s=>(L (u A s)-u A s).re) atTop (𝓝 b.re):=
    continuous_re.continuousAt.tendsto.comp (hInf.comp (hInput A))
  have hHigh(A:ℝ):Tendsto (fun s=>(G A s).re) atTop atTop:=by
    refine tendsto_atTop.2 fun M=>?_
    filter_upwards[(hRdiff A).eventually (Ioi_mem_nhds (by linarith:b.re-1<b.re)),
      Real.tendsto_exp_atTop.eventually_ge_atTop (M-b.re+1)] with s hs ht
    change M≤(L (u A s)).re
    rw[sub_re,hRe] at hs
    linarith
  have hFar(A:ℝ):Tendsto (fun s=>(G A s).im) atTop (𝓝 (2*Real.pi*A+b.im)):=by
    have H:=((continuous_im.continuousAt.tendsto).comp (hInf.comp (hInput A))).const_add (2*Real.pi*A)
    refine H.congr ?_
    intro s
    change 2*Real.pi*A+(L (u A s)-u A s).im=(G A s).im
    rw[sub_im,hIm]
    dsimp[G]
    ring
  have hLow:Tendsto (G A) atBot (𝓝 ((2*Real.pi*B:ℝ)*I)):=hB.comp Real.tendsto_exp_atBot_nhdsGT
  have hLow':Tendsto (G A') atBot (𝓝 ((2*Real.pi*B':ℝ)*I)):=hB'.comp Real.tendsto_exp_atBot_nhdsGT
  let Ec:=actual_global_exterior_pair hd hc
  let Ea:=actual_global_exterior_pair hd ha
  have hE(A s:ℝ):exp (u A s)∈exterior:=by
    change 1<‖exp (u A s)‖
    rw[norm_exp,Real.one_lt_exp_iff]
    exact hDom A s
  have hY(A s:ℝ):J (globalChi d hd c (exp (u A s)))∈(filledJuliaSet d a)ᶜ:=by
    intro hk
    obtain ⟨w,hw,he⟩:=(hImg.symm ▸ hk:J (globalChi d hd c (exp (u A s)))∈J '' K)
    exact Ec.phi_maps (hE A s) (J.injective he ▸ hK hw)
  have hDis:Dis (G A) (G A'):=by
    intro s t he
    have H:=congrArg exp he
    change exp (L (u A s))=exp (L (u A' t)) at H
    rw[hExp _ (hDom A s),hExp _ (hDom A' t)] at H
    have HY:=congrArg (globalChi d hd a) H
    rw[Ea.right _ (hY A s),Ea.right _ (hY A' t)] at HY
    have HE:=congrArg (globalPhi d hd c) (J.injective HY)
    rw[Ec.left _ (hE A s),Ec.left _ (hE A' t)] at HE
    have hPhase(A s:ℝ):exp (u A s)=(Real.exp (Real.exp s):ℂ)*phaseAngle A:=by
      dsimp[u,phaseAngle]
      rw[exp_add,←ofReal_exp]
    rw[hPhase,hPhase] at HE
    have hN:=congrArg norm HE
    rw[norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le,norm_phaseAngle,norm_phaseAngle,mul_one,mul_one] at hN
    rw[hN] at HE
    exact hNe (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos (Real.exp t)).ne') HE)
  have H:=actual_B13_rank_exterior_ends_order (hCont A) (hCont A') (hP A) (hP A') hDis
    (show Tendsto (fun s=>(G A s).re) atBot (𝓝 0) by simpa [Function.comp_def,mul_re] using continuous_re.continuousAt.tendsto.comp hLow)
    (show Tendsto (fun s=>(G A' s).re) atBot (𝓝 0) by simpa [Function.comp_def,mul_re] using continuous_re.continuousAt.tendsto.comp hLow')
    (hHigh A) (hHigh A')
    (show Tendsto (fun s=>(G A s).im) atBot (𝓝 (2*Real.pi*B)) by simpa [Function.comp_def,mul_im,mul_re] using continuous_im.continuousAt.tendsto.comp hLow)
    (show Tendsto (fun s=>(G A' s).im) atBot (𝓝 (2*Real.pi*B')) by simpa [Function.comp_def,mul_im,mul_re] using continuous_im.continuousAt.tendsto.comp hLow')
    (hFar A) (hFar A') (by linarith[mul_lt_mul_of_pos_left hAA' Real.two_pi_pos])
  exact le_of_mul_le_mul_left H Real.two_pi_pos

/-- The literal lower marks of a whole finite actual family are
in the same one turn. The only full-turn duplicate, when used as
a cap's final endpoint, is the true +1 deck translate. -/
theorem actual_hybrid_real_access_one_turn {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d){K:Set ℂ}(hK:K⊆filledJuliaSet d c)
    (J:ℂ≃ₜℂ)(hImg:J '' K=filledJuliaSet d a)
    {L:ℂ→ℂ}(hL:ContinuousOn L exteriorLogHalf)
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    (hDeck:∀z∈exteriorLogHalf,L (z+2*(Real.pi:ℂ)*I)=L z+2*(Real.pi:ℂ)*I)
    (hPos:∀z∈exteriorLogHalf,0<(L z).re){b:ℂ}
    (hInf:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b))
    {ι:Type*}(i₀:ι)(A B:ι→ℝ)
    (hA:∀i,A i∈Ico (A i₀) (A i₀+1))
    (hAi:Injective A)(hBi:Injective (fun i=>phaseAngle (B i)))
    (hLim:∀i,Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*B i:ℝ)*I))):
    ∀i,B i∈Ico (B i₀) (B i₀+1):=by
  have hL1:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*(A i₀+1):ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*(B i₀+1):ℝ)*I)):=by
    have H:=(hLim i₀).add_const (2*(Real.pi:ℂ)*I)
    rw[show ((2*Real.pi*B i₀:ℝ):ℂ)*I+2*(Real.pi:ℂ)*I=((2*Real.pi*(B i₀+1):ℝ):ℂ)*I by push_cast;ring] at H
    refine H.congr' ?_
    filter_upwards[self_mem_nhdsWithin] with t ht
    have hMem:((t:ℂ)+(2*Real.pi*A i₀:ℝ)*I)∈exteriorLogHalf:=by
      change 0<((t:ℂ)+(2*Real.pi*A i₀:ℝ)*I).re
      simpa[add_re,mul_re] using (show 0<t from ht)
    rw[show (t:ℂ)+(2*Real.pi*(A i₀+1):ℝ)*I=((t:ℂ)+(2*Real.pi*A i₀:ℝ)*I)+2*(Real.pi:ℂ)*I by push_cast;ring,hDeck _ hMem]
  intro i
  by_cases e:i=i₀
  · subst i;exact ⟨le_rfl,by linarith⟩
  have hLt:A i₀<A i:=lt_of_le_of_ne (hA i).1 (fun he=>e (hAi he.symm))
  have hLe:=actual_hybrid_real_access_weak_order hd hc ha hK J hImg hL hExp hPos hInf
    hLt (phaseAngle_ne_of_strict_turn hLt (hA i).2) (hLim i₀) (hLim i)
  have hUp:=actual_hybrid_real_access_weak_order hd hc ha hK J hImg hL hExp hPos hInf
    (hA i).2 (phaseAngle_ne_of_strict_turn (hA i).2 (by linarith)) (hLim i) hL1
  have hNe:B i≠B i₀+1:=by
    intro he
    apply e
    apply hBi
    change phaseAngle (B i)=phaseAngle (B i₀)
    rw[he,show B i₀+1=B i₀+(1:ℤ) by norm_num,phaseAngle_add_int]
  exact ⟨hLe,lt_of_le_of_ne hUp hNe⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
