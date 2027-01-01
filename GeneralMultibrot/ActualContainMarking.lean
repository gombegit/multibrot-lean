/- Private all-degree Multibrot research. Actual transported cap marking for §12.4: physical center curve, actual polynomial orbit, full finite-label transport, true terminal Green values, genuine invariant captured rays and noncut intrinsic vertex. All detour contact hypotheses follow from these actual physical data; no separate artificial Marked curve is postulated. -/
module
public import GeneralMultibrot.ActualContainDetours
public import GeneralMultibrot.UnboundedActualCenterCurveLabel
public import GeneralMultibrot.UnboundedActualBoundaryStepMotion
public import GeneralMultibrot.UnboundedActualMotionBoundaryProfile
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedActualBoundaryStepMotion
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.LittleReturnGeometry
set_option maxHeartbeats 800000

/-- The true little filled set trapped under the full polynomial iterate
has zero actual ambient Green function. -/
theorem actual_dyn_green_zero {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}{K D D':Set ℂ}
    (Y:Dyn d ((criticalIter d c)^[n]) K D D') {z:ℂ}(hz:z∈K):greenPotential d c z=0:=by
  have hpC:Continuous (fun z:ℂ=>(c,z)):=continuous_const.prodMk continuous_id
  have hc:=(continuous_greenPotential d hd).comp hpC
  change Continuous (greenPotential d c) at hc
  obtain ⟨B,hB⟩:=Y.isCompact_K.exists_bound_of_continuousOn hc.continuousOn
  have hp:∀m:ℕ,((criticalIter d c)^[n])^[m] z∈K:=fun m=>(show MapsTo ((criticalIter d c)^[n]) K K from Y.K_inv).iterate m hz
  have h0:=greenPotential_nonneg d hd c z
  by_contra! hne
  have hpos:0<greenPotential d c z:=lt_of_le_of_ne h0 hne.symm
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (B/greenPotential d c z) hD
  have hB' := hB _ (hp m)
  rw [←iterate_mul,greenPotential_iterate d hd,pow_mul,Real.norm_of_nonneg (mul_nonneg (by positivity) h0)] at hB'
  have hlt:B<((d:ℝ)^n)^m*greenPotential d c z:=(div_lt_iff₀ hpos).1 hm
  linarith

lemma depth_eq_strip {d:ℕ}(hd:2≤d){c:ℂ}{θ τ r:ℝ}(h:(d:ℝ)^(-τ)=r):
    dynamicalDepthPoint d hd c θ τ=physicalStrip hd c (r,θ):=by
  unfold dynamicalDepthPoint logRay physicalStrip stripExp
  rw [h]

lemma positive_height_depth {d:ℕ}(hd:2≤d){r:ℝ}(hr:0<r)(hr1:r<1):
    ∃τ:ℝ,0<τ∧(d:ℝ)^(-τ)=r:=by
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  exact ⟨-Real.logb (d:ℝ) r,neg_pos.mpr (Real.logb_neg hd1 hr hr1),by rw [neg_neg,Real.rpow_logb (by linarith) hd1.ne' hr]⟩

/-- Actual terminal marked contour from a true center cap and full
label carry. The ray profiles here are precisely the captured physical
profiles exported by the motion construction, not assumed radiality
in the intrinsic exterior of the little filled set. -/
theorem actual_carried_marked_contour {d n l:ℕ}(hd:2≤d)(hn:0<n)
    {c α:ℂ→ℂ}{μ:ℂ}{a b:ℝ}(hab:a<b)(hc0:c 0∈multibrotSet d)(hcμ:c μ∈multibrotSet d)
    {U K D D':Set ℂ}{J:ℝ→ℂ}{T:Set ℝ}
    (C:CenterCurve hd (c 0) (l*n) a b (α 0) U J T)
    (hα0:(criticalIter d (c 0))^[n] (α 0)=α 0)
    {Y:Bool→ℝ→ℂ→ℂ}{ιW:Type*}{w:ιW→ℂ→ℂ}{H:ℂ≃ₜℂ}
    (A:Carry d (l*n) c
      (Lab.val (roofProfile hd c a b) (fun σ τ ν=>dynamicalDepthPoint d hd (c ν) (pairAngle a b σ) τ) α)
      (Lab.val (roofProfile hd c a b) Y α) w 0 μ H)
    (V:Dyn d ((criticalIter d (c μ))^[n]) K D D')
    (hα:α μ∈K)(hNC:IsPreconnected (K\{α μ}))
    (hαZ:∀j:ℕ,0<j→j≤l*n→α μ≠criticalOrbit d (c μ) j)
    (hYc:∀σ,ContinuousOn (fun t=>Y σ t μ) (Ioi 0))
    (hYG:∀σ t,0<t → greenPotential d (c μ) (Y σ t μ)=(d:ℝ)^(-t))
    (hYb:∀σ t,0<t→(criticalIter d (c μ))^[n] (Y σ (t+n) μ)=Y σ t μ)
    (hYl:∀σ,Tendsto (fun t=>Y σ t μ) atTop (𝓝 (α μ))):
    Marked ((criticalIter d (c μ))^[n]) K (α μ)
      (fun σ t=>Y σ ((n:ℝ)*(t+1)) μ) l (fun t=>H (J t)) T:=by
  let f:=criticalIter d (c μ)
  let F:=f^[n]
  let J':ℝ→ℂ:=fun t=>H (J t)
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hF:F^[l]=f^[l*n]:=by dsimp [F];rw [←iterate_mul,Nat.mul_comm]
  have hKnownRoof (t:ℝ)(θ:ℝ)(hθ:θ∈Icc a b)
    (he:(criticalIter d (c 0))^[l*n] (J t)=physicalStrip hd (c 0) (1,θ)):
    ∃ v∈Icc (0:ℝ) 1,f^[l*n] (J' t)=roofProfile hd c a b v μ:=by
    let v:=(θ-a)/(b-a)
    have hv:v∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.2 hθ.1) (sub_pos.2 hab).le,
      (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hθ.2 _)⟩
    have hEq:a+v*(b-a)=θ:=by dsimp [v];field_simp [sub_ne_zero.2 hab.ne'];ring
    have H0:roofProfile hd c a b v 0=physicalStrip hd (c 0) (1,θ):=by
      unfold roofProfile;rw [hEq];exact depth_eq_strip hd (by simp)
    have hT:=A.lift (.cap ⟨v,hv⟩) (J t) (by simpa only [Lab.val,H0] using he)
    exact ⟨v,hv,hT⟩
  have hKnownSide (t:ℝ)(σ:Bool)(r:ℝ)(hr:0<r)(hr1:r<1)
    (he:(criticalIter d (c 0))^[l*n] (J t)=physicalStrip hd (c 0) (r,if σ then b else a)):
    ∃ τ>0,f^[l*n] (J' t)=Y σ τ μ:=by
    obtain ⟨τ,hτ,hExp⟩:=positive_height_depth hd hr hr1
    have H0:dynamicalDepthPoint d hd (c 0) (pairAngle a b σ) τ=physicalStrip hd (c 0) (r,if σ then b else a):=by
      have hAngle:pairAngle a b σ=(if σ then b else a):=by cases σ <;> rfl
      rw [hAngle];exact depth_eq_strip hd hExp
    have hT:=A.lift (.side σ ⟨τ,hτ⟩) (J t) (by simpa only [Lab.val,H0] using he)
    exact ⟨τ,hτ,hT⟩
  have hHon:∀t∈T,f^[l*n] (J' t)=α μ:=fun t ht=>A.lift .vertex (J t) (C.atVertex t ht)
  have hKGreen:∀z∈K,greenPotential d (c μ) z=0:=fun z hz=>actual_dyn_green_zero hd hn V hz
  have hKl:MapsTo (f^[l*n]) K K:=by rw [←hF];exact (show MapsTo F K K from V.K_inv).iterate l
  have hMeet:∀t∈Icc (0:ℝ) 1,J' t∈K→t∈T:=by
    intro t ht hKt
    by_contra hT
    have hz:=hKGreen _ (hKl hKt)
    rcases C.off t ht hT with ⟨θ,hθ,he⟩|⟨σ,r,hr,he⟩
    · obtain ⟨v,hv,hEq⟩:=hKnownRoof t θ hθ he
      have hRoofG:greenPotential d (c μ) 0<(d:ℝ)^(-(0:ℝ)):=by rw [greenPotential_zero_of_mem hd hcμ];simp
      rw [hEq,roofProfile,depthPoint_green hd hRoofG] at hz
      norm_num at hz
    · obtain ⟨τ,hτ,hEq⟩:=hKnownSide t σ r hr.1 hr.2 he
      rw [hEq,hYG σ τ hτ] at hz
      exact (Real.rpow_pos_of_pos (by linarith) _).ne' hz
  have hαG0:=green_zero_of_periodic hd hn hα0
  have hCenterSide {t:ℝ}(ht:t∈T){W:Filter ℝ}(hW:W≤𝓝 t)
      (hSide:∃ σ:Bool,∀ᶠ u in W,∃ r>0,(criticalIter d (c 0))^[l*n] (J u)=physicalStrip hd (c 0) (r,if σ then b else a)):
      ∃σ,∀ᶠ u in W,∃τ>0,f^[l*n] (J' u)=Y σ τ μ:=by
    obtain ⟨σ,hσ⟩:=hSide
    have hJc:=C.cont.continuousAt (Icc_mem_nhds (C.base ht).1 (C.base ht).2)
    have hfunc:ContinuousAt (fun u=>greenPotential d (c 0) ((criticalIter d (c 0))^[l*n] (J u))) t:=
      ((continuous_greenPotential d hd).comp (continuous_const.prodMk (return_continuous d (c 0) (l*n)))).continuousAt.comp hJc
    have hG:∀ᶠ u in 𝓝 t,greenPotential d (c 0) ((criticalIter d (c 0))^[l*n] (J u))<1:=
      hfunc.eventually_lt_const (by beta_reduce;rw [C.atVertex t ht,hαG0];exact one_pos)
    refine ⟨σ,?_⟩
    filter_upwards [hσ,hW hG] with u hu huG
    obtain ⟨r,hr,he⟩:=hu
    rw [he,physicalStrip_green hd hc0 (q:=(r,if σ then b else a)) hr] at huG
    exact hKnownSide u σ r hr huG he
  have hTerminalSide {t:ℝ}(ht:t∈T){W:Filter ℝ}(hW:W≤𝓝 t)
      (hSide:∃ σ:Bool,∀ᶠ u in W,∃ r>0,(criticalIter d (c 0))^[l*n] (J u)=physicalStrip hd (c 0) (r,if σ then b else a)):
      ∃σ,∀ᶠ u in W,F^[l] (J' u)∈(fun t=>Y σ ((n:ℝ)*(t+1)) μ) '' Ici 0:=by
    obtain ⟨σ,hσ⟩:=hCenterSide ht hW hSide
    have hJc:=C.cont.continuousAt (Icc_mem_nhds (C.base ht).1 (C.base ht).2)
    have hfunc:ContinuousAt (fun u=>greenPotential d (c μ) (f^[l*n] (J' u))) t:=
      ((continuous_greenPotential d hd).comp (continuous_const.prodMk ((return_continuous d (c μ) (l*n)).comp H.continuous))).continuousAt.comp hJc
    have hG:∀ᶠ u in 𝓝 t,greenPotential d (c μ) (f^[l*n] (J' u))<(d:ℝ)^(-(n:ℝ)):=
      hfunc.eventually_lt_const (by beta_reduce;rw [hHon t ht,hKGreen _ hα];positivity)
    refine ⟨σ,?_⟩
    filter_upwards [hσ,hW hG] with u hu huG
    obtain ⟨τ,hτ,he⟩:=hu
    rw [he,hYG σ τ hτ] at huG
    have hDeep: (n:ℝ)<τ:=by have h: -τ< -(n:ℝ):=(Real.rpow_lt_rpow_left_iff hdR).1 huG;linarith
    refine ⟨τ/n-1,by rw [mem_Ici,sub_nonneg,le_div_iff₀ hnR];linarith,?_⟩
    rw [hF,he];congr 2;field_simp;ring_nf
  have hpos:∀t≥(0:ℝ),0<(n:ℝ)*(t+1):=fun t ht=>by positivity
  refine ⟨hα,hNC,?_,?_,?_,?_,?_,H.continuous.comp_continuousOn C.cont,congrArg H C.closed,C.fin,C.base,hMeet,?_,?_,?_,?_⟩
  · intro σ;exact (hYc σ).comp (by fun_prop) (fun t ht=>hpos t ht)
  · intro σ u hu v hv he
    have eh:=congrArg (greenPotential d (c μ)) he
    rw [hYG σ _ (hpos u hu),hYG σ _ (hpos v hv)] at eh
    have eh':-((n:ℝ)*(u+1))=-((n:ℝ)*(v+1)):=by
      have zz:=congrArg (Real.logb (d:ℝ)) eh
      rw [Real.logb_rpow (by linarith) hdR.ne',Real.logb_rpow (by linarith) hdR.ne'] at zz
      linarith
    have hh:(n:ℝ)*(u-v)=0:=by linarith [eh']
    exact sub_eq_zero.mp ((mul_eq_zero.1 hh).resolve_left hnR.ne')
  · intro σ t ht hk
    have e:=hKGreen _ hk
    rw [hYG σ _ (hpos t ht)] at e
    exact (Real.rpow_pos_of_pos (by linarith) _).ne' e
  · intro σ t ht
    have e:=hYb σ _ (hpos t ht)
    change F (Y σ ((n:ℝ)*(t+1+1)) μ)=Y σ ((n:ℝ)*(t+1)) μ
    rw [show (n:ℝ)*(t+1+1)=(n:ℝ)*(t+1)+n by ring];exact e
  · intro σ;exact (hYl σ).comp (Tendsto.const_mul_atTop hnR (tendsto_atTop_add_const_right _ 1 tendsto_id))
  · intro t ht _;rw [hF];exact hHon t ht
  · intro t ht _
    rw [hF]
    intro hzero
    let P:=iteratedPolynomial d (c μ) (l*n)
    have e:(fun z=>P.eval z)=f^[l*n]:=funext fun z=>iteratedPolynomial_eval d (c μ) z (l*n)
    have hdP:((P.derivative).eval (J' t))=0:=by
      have h:deriv (fun z=>P.eval z) (J' t)=P.derivative.eval (J' t):=(Polynomial.hasDerivAt P _).deriv
      rw [e,hzero] at h;exact h.symm
    have hx:α μ∈criticalValueSet d (c μ) (l*n):=by
      rw [←iterate_exact_critical_values hd]
      exact ⟨J' t,hdP,(iteratedPolynomial_eval d (c μ) (J' t) (l*n)).trans (hHon t ht)⟩
    exact (not_mem_criticalValueSet_iff.2 hαZ) hx
  · intro t ht _;exact hTerminalSide ht nhdsWithin_le_nhds (C.left t ht)
  · intro t ht _;exact hTerminalSide ht nhdsWithin_le_nhds (C.right t ht)

end GeneralMultibrot.ActualContain
