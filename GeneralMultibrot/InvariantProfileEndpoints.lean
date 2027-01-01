module

public import GeneralMultibrot.PrecriticalFreeProfiles
public import GeneralMultibrot.ParameterFatou

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.DynamicalBoettcherGlobal

namespace GeneralMultibrot.InvariantProfileEndpoints
set_option maxHeartbeats 750000

/-- A bounded injective analytic strip has uniformly vanishing
derivative along the real axis at both ends. Actual Koebe disks
prevent separated profile arguments from having nearly the same
bounded image while the derivative stays large. -/
theorem strip_deriv_small {ψ : ℂ→ℂ} (hψ : DifferentiableOn ℂ ψ logStrip)
    (hinj : InjOn ψ logStrip) {K : Set ℂ} (hK : IsCompact K)
    (hmem : ∀ s : ℝ, ψ (s:ℂ)∈K) {ε : ℝ} (hε : 0<ε) :
    ∃ S : ℝ,∀ s : ℝ,S≤|s| → ‖deriv ψ (s:ℂ)‖<ε := by
  by_contra! hbad
  choose s hs hsmall using fun j : ℕ=>hbad j
  let r := Real.pi/4
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨x,hx,σ,hσ,hlim⟩ := hK.tendsto_subseq (x:=fun j : ℕ=>ψ (s j:ℂ)) (fun j=>hmem _)
  have hrad : 0<r*ε/8 := by positivity
  have hev := (Metric.tendsto_nhds.mp hlim) (r*ε/8) hrad
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hev
  have hfar : ∀ᶠ j in atTop, |s (σ J)|+r < |s (σ j)| := by
    obtain ⟨M,hM⟩ := exists_nat_gt (|s (σ J)|+r)
    filter_upwards [hσ.tendsto_atTop.eventually_ge_atTop M] with j hj
    have hMj : (M:ℝ)≤σ j := by exact_mod_cast hj
    exact hM.trans_le (hMj.trans (hs (σ j)))
  obtain ⟨j,hj,hfar'⟩ := ((eventually_ge_atTop J).and hfar).exists
  have h₁ := hJ j hj
  have h₂ := hJ J le_rfl
  simp only [Function.comp_apply] at h₁ h₂
  have hd : dist (ψ (s (σ j):ℂ)) (ψ (s (σ J):ℂ)) < r*ε/4 := by
    have h := dist_triangle (ψ (s (σ j):ℂ)) x (ψ (s (σ J):ℂ))
    rw [dist_comm x] at h
    exact h.trans_lt (by linarith)
  have hball : ball (s (σ J):ℂ) r ⊆ logStrip :=
    ball_real_subset_logStrip _
  have hq := KoebeQuarter.quarter' hr (hψ.mono hball) (hinj.mono hball)
  have hsmall' := hsmall (σ J)
  have hm : ψ (s (σ j):ℂ)∈ball (ψ (s (σ J):ℂ)) (r*‖deriv ψ (s (σ J):ℂ)‖/4) :=
    mem_ball.mpr (hd.trans_le (by gcongr))
  obtain ⟨w,hw,he⟩ := hq hm
  have hjS : (s (σ j):ℂ)∈logStrip :=
    ball_real_subset_logStrip _ (mem_ball_self hr)
  have hwEq := hinj (hball hw) hjS he
  rw [hwEq,mem_ball_iff_norm,← Complex.ofReal_sub,Complex.norm_real] at hw
  change |s (σ j)-s (σ J)|<r at hw
  have habs := abs_sub_abs_le_abs_sub (s (σ j)) (s (σ J))
  linarith

/-- Small derivative on an analytic strip gives vanishing bounded
horizontal displacement on its real-axis tails. -/
theorem strip_real_small_step {ψ : ℂ→ℂ} (hψ : DifferentiableOn ℂ ψ logStrip)
    (hsmall : ∀ ε>0,∃ S : ℝ,∀ s : ℝ,S≤|s| → ‖deriv ψ (s:ℂ)‖<ε)
    {L : ℝ} (hL : 0<L) :
    (Tendsto (fun s : ℝ=>‖ψ ((s+L:ℝ):ℂ)-ψ (s:ℂ)‖) atBot (𝓝 0)) ∧
    (Tendsto (fun s : ℝ=>‖ψ ((s+L:ℝ):ℂ)-ψ (s:ℂ)‖) atTop (𝓝 0)) := by
  let p := fun s : ℝ=>ψ (s:ℂ)
  have hp (s : ℝ) : HasDerivAt p (deriv ψ (s:ℂ)) s := by
    have hs := ball_real_subset_logStrip s (mem_ball_self (by positivity : 0<Real.pi/4))
    exact ((hψ.differentiableAt (isOpen_logStrip.mem_nhds hs)).hasDerivAt.comp_ofReal)
  have hmain (ε : ℝ) (hε : 0<ε) : ∃ S : ℝ,∀ s : ℝ,
      (s+L≤ -max S 0 ∨ max S 0≤s) →
      ‖p (s+L)-p s‖<ε := by
    obtain ⟨S,hS⟩ := hsmall (ε/(2*L)) (by positivity)
    refine ⟨S,fun s hs=>?_⟩
    have hbound : ∀ z∈Icc s (s+L),‖deriv p z‖≤ε/(2*L) := by
      intro z hz
      rw [(hp z).deriv]
      apply (hS z ?_).le
      rcases hs with h | h
      · rw [abs_of_nonpos (by linarith [hz.2,le_max_right S 0])]
        linarith [hz.2,le_max_left S 0]
      · rw [abs_of_nonneg (by linarith [hz.1,le_max_right S 0])]
        linarith [hz.1,le_max_left S 0]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun z _=>(hp z).differentiableAt) hbound (convex_Icc s (s+L))
      (show s∈Icc s (s+L) from ⟨le_rfl,by linarith⟩)
      (show s+L∈Icc s (s+L) from ⟨by linarith,le_rfl⟩)
    rw [add_sub_cancel_left,Real.norm_of_nonneg hL.le] at h
    have he : ε/(2*L)*L=ε/2 := by field_simp
    rw [he] at h
    exact h.trans_lt (by linarith)
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := hmain ε hε
    filter_upwards [eventually_le_atBot (-max S 0-L)] with s hs
    have h := hS s (Or.inl (by linarith))
    simpa [p,Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using h
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := hmain ε hε
    filter_upwards [eventually_ge_atTop (max S 0)] with s hs
    have h := hS s (Or.inr hs)
    simpa [p,Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using h

/-- If a bounded continuous curve satisfies an exact positive iterate
translation and each tail's step goes to zero, each tail approaches
an actual periodic point. Compactness and finiteness of fixed points
suffice; no local-connectivity or boundary extension is assumed. -/
theorem translation_curve_endpoints {d : ℕ} (hd : 2≤d) {c : ℂ} {q : ℕ} (hq : 0<q)
    {p : ℝ→ℂ} (hp : Continuous p) {K : Set ℂ} (hK : IsCompact K)
    (hmem : ∀ s,p s∈K) {L : ℝ}
    (hshift : ∀ s,(criticalIter d c)^[q] (p s)=p (s+L))
    (hstepBot : Tendsto (fun s=>‖p (s+L)-p s‖) atBot (𝓝 0))
    (hstepTop : Tendsto (fun s=>‖p (s+L)-p s‖) atTop (𝓝 0)) :
    ∃ x y, (criticalIter d c)^[q] x=x ∧ (criticalIter d c)^[q] y=y ∧
      Tendsto p atBot (𝓝 x) ∧ Tendsto p atTop (𝓝 y) := by
  let Z := {z : ℂ | (criticalIter d c)^[q] z=z}
  have hZ : Z.Finite := finite_fixed_iterate hd c hq
  have hf : Continuous (criticalIter d c) := by unfold criticalIter; fun_prop
  have hdisp : Continuous (fun w : ℂ=>‖(criticalIter d c)^[q] w-w‖) :=
    ((hf.iterate q).sub continuous_id).norm
  have hnear {l : Filter ℝ} (hl : Tendsto (fun s=>‖p (s+L)-p s‖) l (𝓝 0)) :
      ∀ ε>0,∀ᶠ s in l,∃ w∈Z,‖p s-w‖<ε := by
    intro ε hε
    let B := K∩{w : ℂ | ∀ v∈Z,ε≤‖w-v‖}
    have hclosed : IsClosed {w : ℂ | ∀ v∈Z,ε≤‖w-v‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_le continuous_const (by fun_prop)
    have hB := hK.inter_right hclosed
    obtain ⟨δ,hδ,hmin⟩ : ∃ δ>0,∀ w∈B,δ≤‖(criticalIter d c)^[q] w-w‖ := by
      rcases B.eq_empty_or_nonempty with he | hn
      · exact ⟨1,one_pos,fun w hw=>(Set.notMem_empty w (he ▸ hw)).elim⟩
      · obtain ⟨w₀,hw₀,hmin⟩ := hB.exists_isMinOn hn hdisp.continuousOn
        refine ⟨_,norm_pos_iff.mpr ?_,hmin⟩
        intro hz
        have hZ₀ : w₀∈Z := sub_eq_zero.mp hz
        have h := hw₀.2 w₀ hZ₀
        rw [sub_self,norm_zero] at h
        linarith
    filter_upwards [Metric.tendsto_nhds.mp hl δ hδ] with s hs
    by_contra! hn
    have hpB : p s∈B := ⟨hmem s,hn⟩
    have hh := hmin _ hpB
    rw [hshift] at hh
    have h' : ‖p (s+L)-p s‖<δ := by simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs
    exact (not_le_of_gt h') hh
  obtain ⟨x,hx,hxlim⟩ := tendsto_of_finite hp hZ (hnear hstepBot)
  have hnearTop : ∀ ε>0,∀ᶠ s in atBot,∃ w∈Z,‖p (-s)-w‖<ε :=
    fun ε hε=>(tendsto_neg_atBot_atTop.eventually (hnear hstepTop ε hε))
  obtain ⟨y,hy,hylim⟩ := tendsto_of_finite (hp.comp continuous_neg) hZ hnearTop
  have hyTop := hylim.comp tendsto_neg_atTop_atBot
  refine ⟨x,y,hx,hy,hxlim,?_⟩
  simpa [Function.comp_def] using hyTop

/-- The invariant half-plane profile of a hypothetical preperiodic
parabolic parameter ray determines a real analytic curve with two
actual periodic endpoints. The curve is wholly in Fatou interior;
both endpoints are on its frontier (not its interior). -/
theorem invariant_profile_has_periodic_endpoints {d : ℕ} (hd : 2≤d) {c : ℂ} {q : ℕ} (hq : 0<q)
    {G : ℂ→ℂ} (hG : DifferentiableOn ℂ G positiveProfileDomain)
    (hinj : InjOn G positiveProfileDomain)
    (hmem : MapsTo G positiveProfileDomain (filledJuliaSet d c))
    (hconj : ∀ w∈positiveProfileDomain,(criticalIter d c)^[q] (G w)=G ((d:ℂ)^q*w)) :
    ∃ x y, (criticalIter d c)^[q] x=x ∧ (criticalIter d c)^[q] y=y ∧
      Tendsto (fun s : ℝ=>G (Complex.exp s)) atBot (𝓝 x) ∧
      Tendsto (fun s : ℝ=>G (Complex.exp s)) atTop (𝓝 y) := by
  let ψ := fun w : ℂ=>G (Complex.exp w)
  have hmaps : MapsTo Complex.exp logStrip positiveProfileDomain := by
    intro w hw
    change 0<(Complex.exp w).re
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))
  have hψ : DifferentiableOn ℂ ψ logStrip :=
    hG.comp Complex.differentiable_exp.differentiableOn hmaps
  have hψinj : InjOn ψ logStrip := by
    intro w hw v hv he
    have hEq := hinj (hmaps hw) (hmaps hv) he
    change |w.im|<Real.pi/2 at hw
    change |v.im|<Real.pi/2 at hv
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.mp hw).1,Real.pi_pos])
      (by linarith [(abs_lt.mp hw).2,Real.pi_pos])
      (by linarith [(abs_lt.mp hv).1,Real.pi_pos])
      (by linarith [(abs_lt.mp hv).2,Real.pi_pos]) hEq
  have hReal : ∀ s : ℝ,(s:ℂ)∈logStrip := fun s=>
    ball_real_subset_logStrip s (mem_ball_self (by positivity : 0<Real.pi/4))
  have hψmem : ∀ s : ℝ,ψ (s:ℂ)∈filledJuliaSet d c := fun s=>hmem (hmaps (hReal s))
  have hsmall : ∀ ε>0,∃ S : ℝ,∀ s : ℝ,S≤|s| → ‖deriv ψ (s:ℂ)‖<ε :=
    fun ε hε=>strip_deriv_small hψ hψinj (isCompact_filledJuliaSet hd c) hψmem hε
  let L := Real.log ((d:ℝ)^q)
  have hL : 0<L := Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne')
  have hstep := strip_real_small_step hψ hsmall hL
  have hcont : Continuous (fun s : ℝ=>ψ (s:ℂ)) :=
    hψ.continuousOn.comp_continuous Complex.continuous_ofReal hReal
  have hshift (s : ℝ) : (criticalIter d c)^[q] (ψ (s:ℂ))=ψ ((s+L:ℝ):ℂ) := by
    unfold ψ
    rw [hconj _ (hmaps (hReal s)),Complex.ofReal_add,Complex.exp_add,
      ← Complex.ofReal_exp s,← Complex.ofReal_exp L,show Real.exp L=(d:ℝ)^q from Real.exp_log (by positivity),
      Complex.ofReal_pow,Complex.ofReal_natCast,mul_comm]
  exact translation_curve_endpoints hd hq hcont (isCompact_filledJuliaSet hd c)
    hψmem hshift hstep.1 hstep.2


/-- Exact iterate translation along the real curve. -/
theorem curve_iterate_translation {F : ℂ→ℂ} {p : ℝ→ℂ} {L : ℝ}
    (hshift : ∀ s,F (p s)=p (s+L)) (j : ℕ) (s : ℝ) :
    F^[j] (p s)=p (s+(j:ℝ)*L) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,hshift]
    push_cast
    ring_nf

/-- Bounded iterates at a filled-Julia interior disk rule out a
backward profile endpoint there. This uses quantitative Schwarz
oscillation and the exact translated orbit, not Fatou classification. -/
theorem backward_endpoint_not_interior {d q : ℕ} (hd : 2≤d) {c x : ℂ} {p : ℝ→ℂ}
    {L : ℝ} (hL : 0<L) (hinj : Injective p)
    (hshift : ∀ s,(criticalIter d c)^[q] (p s)=p (s+L))
    (hfix : (criticalIter d c)^[q] x=x)
    (hlim : Tendsto p atBot (𝓝 x)) :
    x∉interior (filledJuliaSet d c) := by
  intro hx
  let F := (criticalIter d c)^[q]
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨M,hM⟩ := (isCompact_filledJuliaSet hd c).isBounded |> isBounded_iff_forall_norm_le.mp
  have hFmap : MapsTo F (filledJuliaSet d c) (filledJuliaSet d c) := by
    intro w hw
    apply (mem_filledJuliaSet_iff_green hd).mpr
    rw [show F w=(criticalIter d c)^[q] w from rfl,greenPotential_iterate d hd,
      greenPotential_zero_of_mem_filled hd hw,mul_zero]
  have hdiff : Differentiable ℂ F := (differentiable_criticalIter d c).iterate q
  obtain ⟨t,ht⟩ : ∃ t,p t≠x := by
    by_cases h : p 0=x
    · refine ⟨1,fun e=>?_⟩
      have he := hinj (h.trans e.symm)
      norm_num at he
    · exact ⟨0,h⟩
  have htime : Tendsto (fun j : ℕ=>t-(j:ℝ)*L) atTop atBot := by
    have h := (tendsto_natCast_atTop_atTop.const_mul_atTop hL)
    have h' : Tendsto (fun j : ℕ=>(j:ℝ)*L) atTop atTop := by simpa [mul_comm] using h
    simpa [sub_eq_add_neg,add_comm] using (tendsto_atBot_add_const_right _ t (tendsto_neg_atTop_atBot.comp h'))
  have hp := hlim.comp htime
  have hbound : ∀ᶠ j : ℕ in atTop, ‖p t-x‖≤2*M/r*‖p (t-(j:ℝ)*L)-x‖ := by
    filter_upwards [hp.eventually (ball_mem_nhds x hr)] with j hj
    have h := RayNormalFamily.osc (g:=F^[j]) ((hdiff.iterate j).differentiableOn.mono (subset_rfl))
      (fun w hw=>hM _ (hFmap.iterate j (hsub hw))) hj
    have he := curve_iterate_translation (F:=F) hshift j (t-(j:ℝ)*L)
    have he' : F^[j] (p (t-(j:ℝ)*L))=p t := by rw [he]; ring_nf
    have hfixF : F x=x := hfix
    simpa only [Function.comp_apply,Function.iterate_fixed hfixF,he'] using h
  have hzero : Tendsto (fun j : ℕ=>2*M/r*‖p (t-(j:ℝ)*L)-x‖) atTop (𝓝 0) := by
    simpa using ((hp.sub_const x).norm).const_mul (2*M/r)
  have hz := ge_of_tendsto hzero hbound
  exact ht (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))))

/-- A forward endpoint in the filled interior must be attracting:
the norm of its multiplier is bounded by one by Cauchy estimates on
uniformly bounded iterates, and unit-modulus is excluded by taking
a normal limit of iterates with nonvanishing derivative. -/
theorem forward_endpoint_interior_attracting {d q : ℕ} (hd : 2≤d) {c y : ℂ} {p : ℝ→ℂ}
    {L : ℝ} (hL : 0<L) (hinj : Injective p)
    (hshift : ∀ s,(criticalIter d c)^[q] (p s)=p (s+L))
    (hfix : (criticalIter d c)^[q] y=y) (hlim : Tendsto p atTop (𝓝 y))
    (hy : y∈interior (filledJuliaSet d c)) :
    ‖cycleMultiplier d c y q‖<1 := by
  let F := (criticalIter d c)^[q]
  let μ := cycleMultiplier d c y q
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨M,hM⟩ := (isCompact_filledJuliaSet hd c).isBounded |> isBounded_iff_forall_norm_le.mp
  have hFmap : MapsTo F (filledJuliaSet d c) (filledJuliaSet d c) := by
    intro w hw
    apply (mem_filledJuliaSet_iff_green hd).mpr
    rw [show F w=(criticalIter d c)^[q] w from rfl,greenPotential_iterate d hd,
      greenPotential_zero_of_mem_filled hd hw,mul_zero]
  have hdiff : Differentiable ℂ F := (differentiable_criticalIter d c).iterate q
  have hder : HasDerivAt F μ y := hasDerivAt_orbitPoint d c y q
  have hder' (j : ℕ) : HasDerivAt (F^[j]) (μ^j) y := HasDerivAt.iterate y hder hfix j
  have hderbound (j : ℕ) : ‖μ‖^j≤M/(r/2) := by
    have hr' : 0<r/2 := by positivity
    have hlt : r/2<r := by linarith
    have hc : DiffContOnCl ℂ (F^[j]) (ball y (r/2)) :=
      (hdiff.iterate j).differentiableOn.diffContOnCl_ball (closedBall_subset_ball hlt)
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr' hc
      (fun w hw=>hM _ (hFmap.iterate j (hsub (sphere_subset_ball hlt hw))))
    rwa [(hder' j).deriv,norm_pow] at h
  have hle : ‖μ‖≤1 := by
    by_contra! h
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (M/(r/2)) h
    exact (not_le_of_gt hj) (hderbound j)
  by_contra! hnot
  have hμ : ‖μ‖=1 := le_antisymm hle hnot
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ)≤atTop := Ultrafilter.of_le _
  let D := ball y r
  obtain ⟨G,hG,hGlim⟩ := RayNormalFamily.montel (𝒰:=𝒰) (F:=fun j : ℕ=>F^[j]) isOpen_ball
    (fun w hw=>by
      obtain ⟨ρ,hρ,hs⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
      exact ⟨ρ,hρ,M,Eventually.of_forall fun j=>⟨(hdiff.iterate j).differentiableOn,
        fun a ha=>hM _ (hFmap.iterate j (hsub (hs ha)))⟩⟩)
  have hyD : y∈D := mem_ball_self hr
  have hGy : G y=y := by
    have ht := (hGlim.tendsto_at hyD)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j=>(Function.iterate_fixed hfix j).symm)
  have hGDer := (hGlim.deriv (Eventually.of_forall fun j=>(hdiff.iterate j).differentiableOn) isOpen_ball).tendsto_at hyD
  have hGnorm : ‖deriv G y‖=1 := by
    have h := hGDer.norm
    have he : ∀ j : ℕ,‖deriv (F^[j]) y‖=1 := by intro j; rw [(hder' j).deriv,norm_pow,hμ,one_pow]
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun j=>(he j).symm)
  have hpG : ∀ s, p s∈D → G (p s)=y := by
    intro s hs
    have htime : Tendsto (fun j : ℕ=>s+(j:ℝ)*L) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop.const_mul_atTop hL)
      have h' : Tendsto (fun j : ℕ=>(j:ℝ)*L) atTop atTop := by simpa [mul_comm] using h
      simpa [add_comm] using (tendsto_atTop_add_const_right _ s h')
    have hp := (hlim.comp htime).mono_left h𝒰
    have he : ∀ j : ℕ, F^[j] (p s)=p (s+(j:ℝ)*L) :=
      fun j=>curve_iterate_translation (F:=F) hshift j s
    exact tendsto_nhds_unique (hGlim.tendsto_at hs) (hp.congr fun j=>(he j).symm)
  have hGsmall := ((hG.differentiableAt (isOpen_ball.mem_nhds hyD)).hasDerivAt.isLittleO.def
    (by norm_num : (0:ℝ)<1/2))
  have hne : ∀ᶠ s in atTop,p s≠y := by
    by_cases h : ∃ t,p t=y
    · obtain ⟨t,ht⟩ := h
      filter_upwards [eventually_gt_atTop t] with s hs he
      exact hs.ne' (hinj (he.trans ht.symm))
    · exact Eventually.of_forall fun t ht=>h ⟨t,ht⟩
  obtain ⟨s,hs,hs',hsne⟩ := ((hlim.eventually hGsmall).and
    ((hlim.eventually (ball_mem_nhds y hr)).and hne)).exists
  have hGs := hpG s hs'
  rw [hGs,hGy,sub_self,zero_sub,norm_neg,norm_smul,hGnorm,mul_one] at hs
  exact absurd (norm_pos_iff.mpr (sub_ne_zero.mpr hsne)) (by linarith)


/-- A full invariant strip at a boundary parameter has genuine Julia
endpoints at both ends (not merely periodic points in the filled set).
The endpoints need not yet be distinct. -/
theorem invariant_profile_has_Julia_endpoints {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∉interior (multibrotSet d)) {q : ℕ} (hq : 0<q)
    {G : ℂ→ℂ} (hG : DifferentiableOn ℂ G positiveProfileDomain)
    (hinj : InjOn G positiveProfileDomain)
    (hmem : MapsTo G positiveProfileDomain (interior (filledJuliaSet d c)))
    (hconj : ∀ w∈positiveProfileDomain,(criticalIter d c)^[q] (G w)=G ((d:ℂ)^q*w)) :
    ∃ x y,
      x∈frontier (filledJuliaSet d c) ∧ y∈frontier (filledJuliaSet d c) ∧
      (criticalIter d c)^[q] x=x ∧ (criticalIter d c)^[q] y=y ∧
      Tendsto (fun s : ℝ=>G (Complex.exp s)) atBot (𝓝 x) ∧
      Tendsto (fun s : ℝ=>G (Complex.exp s)) atTop (𝓝 y) := by
  obtain ⟨x,y,hx,hy,hxlim,hylim⟩ := invariant_profile_has_periodic_endpoints hd hq hG hinj
    (hmem.mono_right interior_subset) hconj
  let L := Real.log ((d:ℝ)^q)
  have hL : 0<L := Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne')
  let p : ℝ→ℂ := fun s=>G (Complex.exp s)
  have hpdom (s : ℝ) : Complex.exp s∈positiveProfileDomain := by
    change 0<(Complex.exp s).re
    rw [← Complex.ofReal_exp,Complex.ofReal_re]
    positivity
  have hpinj : Injective p := by
    intro s t h
    have he := hinj (hpdom s) (hpdom t) h
    rw [← Complex.ofReal_exp,← Complex.ofReal_exp] at he
    exact Real.exp_injective (Complex.ofReal_injective he)
  have hshift (s : ℝ) : (criticalIter d c)^[q] (p s)=p (s+L) := by
    unfold p
    rw [hconj _ (hpdom s),Complex.ofReal_add,Complex.exp_add,
      ← Complex.ofReal_exp s,← Complex.ofReal_exp L,show Real.exp L=(d:ℝ)^q from Real.exp_log (by positivity),
      Complex.ofReal_pow,Complex.ofReal_natCast,mul_comm]
  have hxI := backward_endpoint_not_interior hd hL hpinj hshift hx hxlim
  have hyI : y∉interior (filledJuliaSet d c) := by
    intro hyI
    have hm := forward_endpoint_interior_attracting hd hL hpinj hshift hy hylim hyI
    apply hc
    exact attracting_mem_interior_multibrotSet hd ⟨q,y,⟨hq,hy⟩,hm⟩
  have hpK : ∀ s,p s∈filledJuliaSet d c := fun s=>interior_subset (hmem (hpdom s))
  have hclosed := isClosed_filledJuliaSet hd c
  have hxK := hclosed.mem_of_tendsto hxlim (Eventually.of_forall hpK)
  have hyK := hclosed.mem_of_tendsto hylim (Eventually.of_forall hpK)
  rw [hclosed.frontier_eq]
  exact ⟨x,y,⟨hxK,hxI⟩,⟨hyK,hyI⟩,hx,hy,hxlim,hylim⟩

end GeneralMultibrot.InvariantProfileEndpoints
