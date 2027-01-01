/- Actual completed access to a true positive Green cap lifts
to the chosen global outer AF with a specified ordinary mark.
The analytic cap chart is from ActualALOuterGreenReflection;
one exact local inverse pins the whole open path in the true
multi-hole covering. No global integer-fiber assumption.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALOuterGreenMarks
public import GeneralMultibrot.CanonicalActualGapOrdinaryLift

@[expose] public section
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3700000


-- Keep the elementary algebra out of the large dependent AF context.
private theorem actual_outer_mark_exp_ratio (H b:ℝ) {v q:ℂ}
    (hq:q=stripExp (H,b))(hq0:q≠0)(hv:v≠0):
    exp ((H:ℂ)+2*π*I*((b:ℂ)+log (v/q)/(2*π*I)))=v:=by
  have he:(H:ℂ)+2*π*I*((b:ℂ)+log (v/q)/(2*π*I))=
      ((H:ℂ)+2*π*I*(b:ℂ))+log (v/q):=by
    rw [mul_add,mul_div_cancel₀ _ two_pi_I_ne_zero,←add_assoc]
  rw [he,exp_add,exp_log (div_ne_zero hv hq0)]
  have hq':exp ((H:ℂ)+2*π*I*(b:ℂ))=q:=by
    rw [hq]
    dsimp [stripExp,stripComplex]
    congr 1
    apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
  rw [hq',mul_div_cancel₀ _ hq0]

private theorem actual_outer_mark_im_positive {H T:ℝ}{w:ℂ}
    (hT:T<H)(he:‖exp ((H:ℂ)+2*π*I*w)‖=Real.exp T):0<w.im:=by
  rw [norm_exp] at he
  have hRe:((H:ℂ)+2*π*I*w).re=H-(2*π)*w.im:=by
    simp [add_re,mul_re,mul_im] <;> ring
  have hEq:H-(2*π)*w.im=T:=hRe.symm.trans (Real.exp_injective he)
  have hProd:0<(2*π)*w.im:=by linarith only [hT,hEq]
  exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) Real.pi_pos)).1 hProd


-- Explicitly fix the parameter-coordinate pair before projection through GlobalChart.
private theorem actual_outer_mark_chart_norm (d : ℕ) (hd : 2 ≤ d) (c z : ℂ)
    (hz : greenPotential d c 0 < greenPotential d c z) :
    ‖globalPhi d hd c z‖ = Real.exp (greenPotential d c z) := by
  have hp : (c,z) ∈ dynamicalDomain d := hz
  exact (globalChart d hd).phi_norm (c,z) hp

private theorem actual_outer_mark_chart_inverse (d : ℕ) (hd : 2 ≤ d) (c z : ℂ)
    (hz : greenPotential d c 0 < greenPotential d c z) :
    globalChi d hd c (globalPhi d hd c z) = z := by
  have hp : (c,z) ∈ dynamicalDomain d := hz
  exact (globalChart d hd).chi_phi (c,z) hp

theorem actual_AL_outer_access_lift_from_mark {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){Y:Set ℂ}(hY:IsOpen Y)(hYU:Y⊆{z:ℂ|greenPotential d c z<H})
    {N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}(B:AF Y N P h)(A:OuterGreenMark hd c H P h)(x:ℝ)
    {γ:ℝ→ℂ}(hγc:ContinuousOn γ (Ioo 0 1))(hγ:MapsTo γ (Ioo 0 1) Y)
    (hStart:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 (physicalStrip hd c (H,A.b x)))):
    ∃ζ:ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      (∀t∈Ioo (0:ℝ) 1,P (ζ t)=γ t)∧Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
  let pot : ℂ → ℝ := greenPotential d c
  let Φ : ℂ → ℂ := globalPhi d hd c
  let χ : ℂ → ℂ := globalChi d hd c
  let p : ℂ := physicalStrip hd c (H,A.b x)
  let q : ℂ := stripExp (H,A.b x)
  have hp:pot p=H:=physicalStrip_green hd hc (q:=(H,A.b x)) hH
  have hZero:pot 0=0:=greenPotential_zero_of_mem hd hc
  have hpDom:p∈{z:ℂ|pot 0<pot z}:=by rw [mem_setOf_eq,hp,hZero];exact hH
  have hDomO:IsOpen {z:ℂ|pot 0<pot z}:=isOpen_lt continuous_const
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
  have hPT:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈{z:ℂ|pot 0<pot z}:=hStart.eventually (hDomO.mem_nhds hpDom)
  have hPhi:Φ p=q:=physicalStrip_phi hd hc (q:=(H,A.b x)) hH
  have hqn:‖q‖=Real.exp H:=stripExp_norm (H,A.b x)
  have hq:q≠0:=norm_ne_zero_iff.1 (by rw [hqn];exact (Real.exp_pos _).ne')
  have hPhiC:ContinuousAt Φ p:=(differentiableOn_globalPhi d hd c).continuousOn.continuousAt
    (hDomO.mem_nhds hpDom)
  let ratio : ℝ → ℂ := fun t => Φ (γ t)/q
  have hPhiLim : Tendsto (fun t : ℝ => Φ (γ t)) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    rw [← hPhi]
    exact hPhiC.tendsto.comp hStart
  have hR : Tendsto ratio (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)) := by
    have hh : Tendsto ratio (𝓝[>] (0:ℝ)) (𝓝 (q/q)) := hPhiLim.div_const q
    simpa only [div_self hq] using hh
  let M : ℝ → ℂ := fun t => (A.b x:ℂ)+Complex.log (ratio t)/(2*π*I)
  have hLog1 : ContinuousAt Complex.log (1:ℂ) :=
    continuousAt_clog (Or.inl (show (0:ℝ)<(1:ℂ).re by simp))
  have hLog : Tendsto (Complex.log ∘ ratio) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [Complex.log_one] using hLog1.tendsto.comp hR
  have hM : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 (A.b x:ℂ)) := by
    have hh : Tendsto M (𝓝[>] (0:ℝ))
          (𝓝 ((A.b x:ℂ)+(0:ℂ)/(2*π*I))) :=
      (hLog.div_const (2*π*I:ℂ)).const_add (A.b x:ℂ)
    simpa only [zero_div,add_zero] using hh
  have hExp:∀ᶠ t in 𝓝[>] (0:ℝ),exp ((H:ℂ)+2*π*I*M t)=Φ (γ t):=by
    filter_upwards [hPT] with t ht
    have ht' : pot 0 < pot (γ t) := ht
    have hNorm : ‖Φ (γ t)‖ = Real.exp (pot (γ t)) :=
      actual_outer_mark_chart_norm d hd c (γ t) ht'
    have hne:Φ (γ t)≠0:=norm_ne_zero_iff.1 (by rw [hNorm];exact (Real.exp_pos _).ne')
    exact actual_outer_mark_exp_ratio H (A.b x) (q:=q) (v:=Φ (γ t)) rfl hq hne
  have hPos:∀ᶠ t in 𝓝[>] (0:ℝ),0<(M t).im:=by
    filter_upwards [hExp,hPT,Ioo_mem_nhdsGT one_pos] with t hE hD ht
    have hD' : pot 0 < pot (γ t) := hD
    have hn : ‖Φ (γ t)‖ = Real.exp (pot (γ t)) :=
      actual_outer_mark_chart_norm d hd c (γ t) hD'
    have hn' : ‖exp ((H:ℂ)+2*π*I*M t)‖=Real.exp (pot (γ t)) :=
      (congrArg (fun z : ℂ => ‖z‖) hE).trans hn
    have hG:pot (γ t)<H:=hYU (hγ ht)
    exact actual_outer_mark_im_positive hG hn'
  let D : Set ℂ := idealBand A.ρ
  let V : Set ℂ := A.G '' D
  let G : ℂ → ℂ := invFunOn A.G D
  have hV:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (idealBand_open _) A.Gd A.Gi
  have hInv : (∀ z ∈ V, G z ∈ D ∧ A.G (G z) = z) ∧ DifferentiableOn ℂ G V :=
    GeneralMultibrot.CanonicalQuadCore.inv_holo (idealBand_open A.ρ) A.Gd A.Gi
  obtain ⟨hGL,Gd⟩ := hInv
  have hx:(x:ℂ)∈D:=by simp [D,idealBand,A.pos]
  have hy:(A.b x:ℂ)∈V:=⟨x,hx,A.ax x⟩
  have hGx:G (A.b x:ℂ)=x:=by rw [←A.ax x];exact A.Gi.leftInvOn_invFunOn hx
  let g : ℝ → ℂ := G ∘ M
  have hg0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    rw [←hGx]
    exact (Gd.continuousOn.continuousAt (hV.mem_nhds hy)).tendsto.comp hM
  have hMnear:∀ᶠ t in 𝓝[>] (0:ℝ),M t∈V:=hM.eventually (hV.mem_nhds hy)
  have hLow:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈S A.ρ:=by
    filter_upwards [hMnear,hPos] with t ht hpos
    have hG:=hGL (M t) ht
    change G (M t)∈D∧A.G (G (M t))=M t at hG
    have hGpos:0<(G (M t)).im:=by
      by_contra! hn
      rcases hn.lt_or_eq with hlt|he
      · exact (not_lt_of_ge hpos.le) (hG.2 ▸ A.neg _ hG.1 hlt)
      · have hz:G (M t)=((G (M t)).re:ℂ):=by apply Complex.ext <;> simp [he]
        have hReal:(A.G (G (M t))).im=0:=by rw [hz,A.ax];simp
        exact hpos.ne' (hG.2 ▸ hReal)
    exact ⟨hGpos,hG.1.2⟩
  have hProj:∀ᶠ t in 𝓝[>] (0:ℝ),P (g t)=γ t:=by
    filter_upwards [hPT,hExp,hMnear,hLow] with t hD hE hnear hlow
    have hTG : A.T (g t) = A.G (g t) := (A.Eq hlow).symm
    have hGM : A.G (g t) = M t := (hGL (M t) hnear).2
    have hTM : A.T (g t) = M t := hTG.trans hGM
    have hD' : pot 0 < pot (γ t) := hD
    calc
      P (g t) = χ (exp ((H:ℂ)+2*π*I*A.T (g t))) := A.phys (g t) hlow
      _ = χ (exp ((H:ℂ)+2*π*I*M t)) :=
        congrArg (fun u : ℂ => χ (exp ((H:ℂ)+2*π*I*u))) hTM
      _ = χ (Φ (γ t)) := congrArg χ hE
      _ = γ t := actual_outer_mark_chart_inverse d hd c (γ t) hD'
  have hRatioRe : Tendsto (Complex.re ∘ ratio) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) := by
    simpa only [Complex.one_re] using
      (continuous_re.tendsto (1:ℂ)).comp hR
  have hRnear : ∀ᶠ t in 𝓝[>] (0:ℝ),0<(ratio t).re :=
    hRatioRe.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hAll : ∀ᶠ t in 𝓝[>] (0:ℝ),
      γ t ∈ {z:ℂ | pot 0 < pot z} ∧ 0 < (ratio t).re ∧
        M t ∈ V ∧ g t ∈ S A.ρ ∧ P (g t) = γ t :=
    hPT.and (hRnear.and (hMnear.and (hLow.and hProj)))
  obtain ⟨W,hW,hWsub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hAll
  obtain ⟨ε,hε,hεW⟩:=Metric.mem_nhds_iff.mp hW
  let δ:=min ε 1
  have hδ:0<δ:=lt_min hε one_pos
  let C:=Ioo (0:ℝ) δ
  have hCI:C⊆Ioo 0 1:=fun t ht=>⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have hLocal:∀t∈C,γ t∈{z:ℂ|pot 0<pot z}∧0<(ratio t).re∧M t∈V∧g t∈S A.ρ∧P (g t)=γ t:=by
    intro t ht
    have hB:t∈ball (0:ℝ) ε:=by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2.trans_le (min_le_left _ _)
    exact hWsub ⟨hεW hB,ht.1⟩
  have hRatioC:ContinuousOn ratio C:=((differentiableOn_globalPhi d hd c).continuousOn.comp
    (hγc.mono hCI) (fun t ht=>(hLocal t ht).1)).div_const q
  have hLogC:ContinuousOn log {w:ℂ|0<w.re}:=fun z hz=>
    (continuousAt_clog (Or.inl hz)).continuousWithinAt
  have hLogRatioC : ContinuousOn (Complex.log ∘ ratio) C :=
    hLogC.comp hRatioC (fun t ht => (hLocal t ht).2.1)
  have hMC : ContinuousOn M C :=
    (hLogRatioC.div_const (2*π*I:ℂ)).const_add (A.b x:ℂ)
  have hgC:ContinuousOn g C:=Gd.continuousOn.comp hMC (fun t ht=>(hLocal t ht).2.2.1)
  have hSmall:MapsTo g C (S h):=fun t ht=>⟨(hLocal t ht).2.2.2.1.1,
    (hLocal t ht).2.2.2.1.2.trans A.lt⟩
  let t₀:=δ/2
  have ht₀:t₀∈C:=⟨half_pos hδ,half_lt_self hδ⟩
  obtain ⟨ζ,ζc,ζm,ζP,ζ0⟩ := actual_AF_open_access_lift_at hY B (γ:=γ) hγc hγ
    (t₀:=t₀) (hCI ht₀) (z₀:=g t₀) (hSmall ht₀) (hLocal _ ht₀).2.2.2.2
  have hEq : ∀ t ∈ C, g t = ζ t :=
    B.uniq (C:=C) (f:=g) (g:=ζ) isPreconnected_Ioo hgC (ζc.mono hCI) hSmall
      (fun t ht => (hLocal _ ht).2.2.2.2.trans (ζP t (hCI ht)).symm) ht₀ ζ0.symm
  refine ⟨ζ,ζc,ζm,ζP,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · refine hg0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hEq t ht
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact ζm ht

end GeneralMultibrot.ActualALMeasuredSelection
