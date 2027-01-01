/-
Global root chart from a normalized local chart and proper punctured covering.
There is no appeal to a classification of coverings or to simple connectedness of U.
A radial homotopy lift is injective by uniqueness, relatively closed by compactness,
and open by its nonzero derivative. Thus its image is all of the connected component.
-/
module

public import GeneralMultibrot.MultiplierCovering

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped unitInterval

namespace GeneralMultibrot

/-- Global normalized root chart for a proper analytic map whose only branch
value is zero and whose domain is open and connected. -/
theorem exists_global_root_chart {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f U) (hmaps : MapsTo f U (ball 0 1))
    (hproper : ∀ {K : Set ℂ}, IsCompact K→K⊆ball (0:ℂ) 1→IsCompact (U∩f⁻¹'K))
    (hcrit : ∀ z∈U,f z≠0→deriv f z≠0)
    {c : ℂ} (hc : c∈U) {k : ℕ} (hk : 0<k)
    (horder : analyticOrderAt f c=(↑k:ℕ∞)) :
    ∃ ψ : ℂ→ℂ, ψ 0=c ∧ AnalyticOnNhd ℂ ψ (ball 0 1) ∧
      (∀ ζ∈ball (0:ℂ) 1,deriv ψ ζ≠0) ∧ InjOn ψ (ball 0 1) ∧
      ψ '' ball 0 1=U ∧ ∀ ζ∈ball (0:ℂ) 1,f (ψ ζ)=ζ^k := by
  classical
  obtain ⟨r,ψ₀,hr,hψ₀0,hψ₀d,hψ₀a,hψ₀U,hψ₀inj,hψ₀eq⟩ :=
    exists_local_root_chart hk (hf c hc) horder (hU.mem_nhds hc)
  have hfc : f c=0 := by
    have h := hψ₀eq 0 (mem_ball_self hr)
    rwa [hψ₀0,zero_pow hk.ne'] at h
  let V : Set ℂ := U∩ {z | f z≠0}
  let M : V→puncturedDisk := fun z=>⟨f z.1,hmaps z.2.1,z.2.2⟩
  have cov : IsCoveringMap M := punctured_proper_holomorphic_covering hU hf hmaps hproper hcrit
  let τ : ℝ := min r 1/2
  have hτp : 0<τ := by dsimp [τ]; positivity
  have hτ1 : τ<1 := by dsimp [τ]; linarith [min_le_right r (1:ℝ)]
  have hτr : τ<r := by dsimp [τ]; linarith [min_le_left r (1:ℝ)]
  let s (t : unitInterval) : ℝ := τ+(1-τ)*(t:ℝ)
  have hsPos (t : unitInterval) : 0<s t := by
    dsimp [s]
    have := mul_nonneg (sub_nonneg.mpr hτ1.le) t.2.1
    linarith
  have hsLe (t : unitInterval) : s t≤1 := by
    dsimp [s]
    have := mul_nonneg (sub_nonneg.mpr hτ1.le) (sub_nonneg.mpr t.2.2)
    linarith
  let scale (t : unitInterval) (a : puncturedDisk) : ℂ := (s t:ℂ)*a.1
  have hscale0 (a : puncturedDisk) : scale 0 a=(τ:ℂ)*a.1 := by simp [scale,s]
  have hscale1 (a : puncturedDisk) : scale 1 a=a.1 := by simp [scale,s]
  have hscaleNorm (t : unitInterval) (a : puncturedDisk) : ‖scale t a‖≤‖a.1‖ := by
    change ‖((s t:ℂ)*a.1)‖≤‖a.1‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hsPos t).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hsLe t)
  have hscaleDisk (t : unitInterval) (a : puncturedDisk) : scale t a∈ball (0:ℂ) 1 :=
    mem_ball_zero_iff.2 ((hscaleNorm t a).trans_lt (mem_ball_zero_iff.1 a.2.1))
  have hscaleNe (t : unitInterval) (a : puncturedDisk) : scale t a≠0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (hsPos t).ne') a.2.2
  have hsmall (a : puncturedDisk) : (τ:ℂ)*a.1∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hτp.le]
    exact (mul_le_of_le_one_right hτp.le (mem_ball_zero_iff.1 a.2.1).le).trans_lt hτr
  let F : C(unitInterval×puncturedDisk,puncturedDisk) :=
    ⟨fun x=>⟨(scale x.1 x.2)^k,mem_ball_zero_iff.2 (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (hscaleDisk x.1 x.2)) hk.ne'),
      pow_ne_zero _ (hscaleNe x.1 x.2)⟩,
      Continuous.subtype_mk (by dsimp [scale,s]; fun_prop) _⟩
  have hψ₀cont : ContinuousOn ψ₀ (ball 0 r) := hψ₀a.continuousOn
  let g₀ : C(puncturedDisk,V) :=
    ⟨fun a=>⟨ψ₀ ((τ:ℂ)*a.1),hψ₀U (hsmall a),by
      change f (ψ₀ ((τ:ℂ)*a.1))≠0
      rw [hψ₀eq _ (hsmall a)]
      exact pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτp.ne') a.2.2)⟩,
      Continuous.subtype_mk (hψ₀cont.comp_continuous (by fun_prop) hsmall) _⟩
  have F0 : ∀ a,F (0,a)=M (g₀ a) := by
    intro a
    apply Subtype.ext
    change (scale 0 a)^k=f (ψ₀ ((τ:ℂ)*a.1))
    exact (hscale0 a ▸ (hψ₀eq _ (hsmall a)).symm)
  let L := cov.liftHomotopy F g₀ F0
  have hLproject (t : unitInterval) (a : puncturedDisk) :
      f (L (t,a)).1=(scale t a)^k :=
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts F g₀ F0) (t,a))
  have hLzero (a : puncturedDisk) : L (0,a)=g₀ a := cov.liftHomotopy_zero F g₀ F0 a
  let Ψ : ℂ→ℂ := fun a=>if ha:a∈puncturedDisk then (L (1,⟨a,ha⟩)).1 else c
  have hstar (a : puncturedDisk) : Ψ a.1=(L (1,a)).1 := by simp [Ψ,a.2]
  have hΨ0 : Ψ 0=c := by simp [Ψ,puncturedDisk]
  have hΨmaps : MapsTo Ψ (ball 0 1) U := by
    intro z hz
    by_cases hz0:z=0
    · simpa [hz0,hΨ0] using hc
    · let a : puncturedDisk := ⟨z,hz,hz0⟩
      rw [show Ψ z=(L (1,a)).1 from hstar a]
      exact (L (1,a)).2.1
  have hΨeq (z : ℂ) (hz : z∈ball (0:ℂ) 1) : f (Ψ z)=z^k := by
    by_cases hz0:z=0
    · simp [hz0,hΨ0,hfc,zero_pow hk.ne']
    · let a : puncturedDisk := ⟨z,hz,hz0⟩
      rw [show Ψ z=(L (1,a)).1 from hstar a,hLproject,hscale1]
  have hΨcontStar : ContinuousOn Ψ puncturedDisk := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun a : puncturedDisk => (L (1,a)).1) := by fun_prop
    exact h.congr (fun a=>(hstar a).symm)
  have hΨinj : InjOn Ψ (ball 0 1) := by
    intro x hx y hy he
    have hpow : x^k=y^k := by rw [← hΨeq x hx,he,hΨeq y hy]
    by_cases hx0:x=0
    · rw [hx0,zero_pow hk.ne'] at hpow
      exact hx0.trans ((pow_eq_zero_iff hk.ne').1 hpow.symm).symm
    by_cases hy0:y=0
    · rw [hy0,zero_pow hk.ne'] at hpow
      exact ((pow_eq_zero_iff hk.ne').1 hpow).trans hy0.symm
    let a : puncturedDisk := ⟨x,hx,hx0⟩
    let b : puncturedDisk := ⟨y,hy,hy0⟩
    have hconta : Continuous (fun t : unitInterval=>L (t,a)) := by fun_prop
    have hcontb : Continuous (fun t : unitInterval=>L (t,b)) := by fun_prop
    have hproj : M ∘ (fun t : unitInterval=>L (t,a)) = M ∘ (fun t : unitInterval=>L (t,b)) := by
      funext t
      apply Subtype.ext
      change f (L (t,a)).1=f (L (t,b)).1
      rw [hLproject,hLproject,mul_pow,mul_pow]
      change (s t:ℂ)^k*x^k=(s t:ℂ)^k*y^k
      rw [hpow]
    have hlast : L (1,a)=L (1,b) := Subtype.ext
      ((hstar a).symm.trans (he.trans (hstar b)))
    have hpaths := cov.eq_of_comp_eq hconta hcontb hproj 1 hlast
    have hfirst := congrArg Subtype.val (congrFun hpaths (0:unitInterval))
    rw [hLzero,hLzero] at hfirst
    change ψ₀ ((τ:ℂ)*x)=ψ₀ ((τ:ℂ)*y) at hfirst
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hτp.ne') (hψ₀inj (hsmall a) (hsmall b) hfirst)
  have hmatch (z : ℂ) (hz : z∈ball (0:ℂ) 1) (hzr : z∈ball (0:ℂ) r) : Ψ z=ψ₀ z := by
    by_cases hz0:z=0
    · simp [hz0,hΨ0,hψ₀0]
    let a : puncturedDisk := ⟨z,hz,hz0⟩
    have htR (t : unitInterval) : scale t a∈ball (0:ℂ) r :=
      mem_ball_zero_iff.2 ((hscaleNorm t a).trans_lt (mem_ball_zero_iff.1 hzr))
    let G : unitInterval→V := fun t=>⟨ψ₀ (scale t a),hψ₀U (htR t),by
      change f (ψ₀ (scale t a))≠0
      rw [hψ₀eq _ (htR t)]
      exact pow_ne_zero _ (hscaleNe t a)⟩
    have hGc : Continuous G :=
      Continuous.subtype_mk (hψ₀cont.comp_continuous (by dsimp [scale,s]; fun_prop) htR) _
    have hLc : Continuous (fun t : unitInterval=>L (t,a)) := by fun_prop
    have hproj : M∘(fun t : unitInterval=>L (t,a))=M∘G := by
      funext t
      apply Subtype.ext
      change f (L (t,a)).1=f (ψ₀ (scale t a))
      rw [hLproject,hψ₀eq _ (htR t)]
    have hzero : L (0,a)=G 0 := by
      rw [hLzero]
      apply Subtype.ext
      change ψ₀ ((τ:ℂ)*z)=ψ₀ (scale 0 a)
      rw [hscale0]
    have he := cov.eq_of_comp_eq hLc hGc hproj 0 hzero
    have he' := congrArg Subtype.val (congrFun he (1:unitInterval))
    change (L (1,a)).1=ψ₀ (scale 1 a) at he'
    rw [hscale1] at he'
    exact (hstar a).trans he'
  have hnear : Ψ=ᶠ[𝓝 (0:ℂ)] ψ₀ := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1),ball_mem_nhds (0:ℂ) hr] with z hz hzr
    exact hmatch z hz hzr
  have hA0 : AnalyticAt ℂ Ψ 0 := (hψ₀a 0 (mem_ball_self hr)).congr hnear.symm
  have hD0 : deriv Ψ 0≠0 := hnear.deriv_eq.symm ▸ hψ₀d
  have hderAway (z : ℂ) (hz : z∈ball (0:ℂ) 1) (hne : z≠0) :
      HasDerivAt Ψ (((k:ℂ)*z^(k-1))/deriv f (Ψ z)) z := by
    have hz' : z∈puncturedDisk := ⟨hz,hne⟩
    have hΨc := hΨcontStar.continuousAt (isOpen_puncturedDisk.mem_nhds hz')
    have hfd := (hf _ (hΨmaps hz)).differentiableAt.hasDerivAt
    have hfn := hcrit _ (hΨmaps hz) (by rw [hΨeq z hz]; exact pow_ne_zero _ hne)
    exact HasDerivAt.of_comp_left hΨc hfd (hasDerivAt_pow k z) hfn
      (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact hΨeq w hw)
  have hdiff : DifferentiableOn ℂ Ψ (ball 0 1) := by
    intro z hz
    by_cases h:z=0
    · exact h.symm ▸ hA0.differentiableAt.differentiableWithinAt
    · exact (hderAway z hz h).differentiableAt.differentiableWithinAt
  have hΨa : AnalyticOnNhd ℂ Ψ (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
  have hΨd (z : ℂ) (hz : z∈ball (0:ℂ) 1) : deriv Ψ z≠0 := by
    by_cases h:z=0
    · exact h.symm ▸ hD0
    · rw [(hderAway z hz h).deriv]
      exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ h))
        (hcrit _ (hΨmaps hz) (by rw [hΨeq z hz]; exact pow_ne_zero _ h))
  let W := Ψ '' ball 0 1
  have hWopen : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro t ⟨z,hz,rfl⟩
    rw [← ((hΨa z hz).hasStrictDerivAt.map_nhds_eq (hΨd z hz))]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  have hWsub : W⊆U := image_subset_iff.2 hΨmaps
  have hWclosed (t : ℂ) (ht : t∈closure W) (htU : t∈U) : t∈W := by
    have hft : ‖f t‖<1 := mem_ball_zero_iff.1 (hmaps htU)
    obtain ⟨q,hq,hq1⟩ := exists_between hft
    have hqpos : 0<q := (norm_nonneg _).trans_lt hq
    have h1 : (1:ℝ)∈closure (Ioo 0 1) := by
      rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
      norm_num
    have hpowOpen : {R : ℝ | q<R^k}∈𝓝 (1:ℝ) :=
      (isOpen_lt continuous_const (continuous_pow k)).mem_nhds (by simpa using hq1)
    obtain ⟨R,hRpow,hR⟩ := (mem_closure_iff_nhds.1 h1) _ hpowOpen
    have hR0 : 0<R := hR.1
    have hR1 : R<1 := hR.2
    have hN : {w : ℂ | ‖f w‖<q}∈𝓝 t :=
      (hf t htU).continuousAt.norm.preimage_mem_nhds (Iio_mem_nhds hq)
    have hcompact : IsCompact (Ψ '' closedBall (0:ℂ) R) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hΨa.continuousOn.mono (closedBall_subset_ball hR1))
    have hcl : t∈closure (Ψ '' closedBall (0:ℂ) R) := by
      rw [mem_closure_iff_nhds]
      intro N hN'
      obtain ⟨w,⟨hwN,hwq⟩,⟨ζ,hζ,rfl⟩⟩ := (mem_closure_iff_nhds.1 ht) _ (inter_mem hN' hN)
      have hnorm : ‖ζ‖^k<q := by
        change ‖f (Ψ ζ)‖<q at hwq
        rwa [hΨeq ζ hζ,norm_pow] at hwq
      have hζR : ‖ζ‖≤R := by
        by_contra! h
        exact (not_lt_of_ge ((pow_le_pow_left₀ hR0.le h.le k)))
          (lt_trans hnorm hRpow)
      exact ⟨Ψ ζ,hwN,ζ,mem_closedBall_zero_iff.2 hζR,rfl⟩
    have hm : t∈Ψ '' closedBall (0:ℂ) R := by rwa [hcompact.isClosed.closure_eq] at hcl
    exact (image_mono (closedBall_subset_ball hR1)) hm
  have hcov : U⊆W∪(closure W)ᶜ := by
    intro t ht
    by_cases h:t∈closure W
    · exact Or.inl (hWclosed t h ht)
    · exact Or.inr h
  have hnon : (U∩W).Nonempty := ⟨c,hc,0,mem_ball_self (by norm_num),hΨ0⟩
  have hfull : U⊆W := hUconn.subset_left_of_subset_union hWopen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcov hnon
  exact ⟨Ψ,hΨ0,hΨa,hΨd,hΨinj,Subset.antisymm hWsub hfull,hΨeq⟩


/-- An analytic bijective chart with nonvanishing derivative has an analytic inverse
on its entire target. -/
theorem exists_global_analytic_inverse {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {ψ : ℂ→ℂ} (hψ : AnalyticOnNhd ℂ ψ U) (hψd : ∀ z∈U,deriv ψ z≠0)
    (hinj : InjOn ψ U) (himage : ψ '' U=V) :
    ∃ χ : ℂ→ℂ, AnalyticOnNhd ℂ χ V ∧ MapsTo χ V U ∧
      LeftInvOn χ ψ U ∧ RightInvOn χ ψ V := by
  classical
  have hex (z : ℂ) (hz : z∈V) : ∃ w∈U,ψ w=z := by
    rwa [← himage] at hz
  let χ : ℂ→ℂ := fun z=>if hz:z∈V then Classical.choose (hex z hz) else 0
  have hχspec (z : ℂ) (hz : z∈V) : χ z∈U ∧ ψ (χ z)=z := by
    simpa [χ,hz] using Classical.choose_spec (hex z hz)
  have hχmap : MapsTo χ V U := fun z hz=>(hχspec z hz).1
  have hχRight : RightInvOn χ ψ V := fun z hz=>(hχspec z hz).2
  have hχLeft : LeftInvOn χ ψ U := by
    intro w hw
    have hψw : ψ w∈V := by rw [← himage]; exact ⟨w,hw,rfl⟩
    exact hinj (hχmap hψw) hw (hχRight hψw)
  refine ⟨χ,?_,hχmap,hχLeft,hχRight⟩
  intro z hz
  obtain ⟨w,hw,hwz⟩ := hex z hz
  let R := (hψ w hw).hasStrictDerivAt.localInverse ψ (deriv ψ w) w (hψd w hw)
  have hR : AnalyticAt ℂ R z := hwz ▸ (hψ w hw).analyticAt_localInverse (hψd w hw)
  have hRz : R z=w := hwz ▸ ((hψ w hw).hasStrictDerivAt.eventually_left_inverse (hψd w hw)).self_of_nhds
  have hRi : ∀ᶠ u in 𝓝 z, ψ (R u)=u :=
    hwz ▸ (hψ w hw).hasStrictDerivAt.eventually_right_inverse (hψd w hw)
  have hRin : ∀ᶠ u in 𝓝 z, R u∈U := hR.continuousAt.preimage_mem_nhds (by rw [hRz]; exact hU.mem_nhds hw)
  apply hR.congr
  filter_upwards [hRi,hRin,hV.mem_nhds hz] with u hu huU huV
  exact hinj huU (hχmap huV) (hu.trans (hχRight huV).symm)

/-- Actual all-degree normalized chart of one hyperbolic component. Both directions are
analytic; the unique zero multiplier will be the center, and every nonzero multiplier
has exactly d−1 preimages. No density assumption or global MLC enters. -/
structure HyperbolicMultiplierChart (d p : ℕ) (c : ℂ) where
  center : ℂ
  center_mem : center∈connectedComponentIn (hyperbolicLocus d) c
  center_exact : IsCenter d center p
  ψ : ℂ→ℂ
  χ : ℂ→ℂ
  ψ_zero : ψ 0=center
  ψ_analytic : AnalyticOnNhd ℂ ψ (ball 0 1)
  ψ_deriv_ne : ∀ ζ∈ball (0:ℂ) 1,deriv ψ ζ≠0
  ψ_maps : MapsTo ψ (ball 0 1) (connectedComponentIn (hyperbolicLocus d) c)
  χ_analytic : AnalyticOnNhd ℂ χ (connectedComponentIn (hyperbolicLocus d) c)
  χ_maps : MapsTo χ (connectedComponentIn (hyperbolicLocus d) c) (ball 0 1)
  left_inverse : LeftInvOn χ ψ (ball 0 1)
  right_inverse : RightInvOn χ ψ (connectedComponentIn (hyperbolicLocus d) c)
  normalize : ∀ ζ∈ball (0:ℂ) 1,attractingMultiplier d p (ψ ζ)=ζ^(d-1)

/-- Every actual degree-d hyperbolic component admits a normalized biholomorphic chart.
All assertions concern the actual components of the attracting parameter locus. -/
theorem hyperbolicComponent_biholomorphic_multiplier_chart {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) :
    Nonempty (HyperbolicMultiplierChart d p c) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  obtain ⟨a,ha,z,hz,hm⟩ := hyperbolicComponent_multiplier_surjective hd hc 0 (by norm_num)
  have hcenter : IsCenter d a p := center_of_zeroMultiplier hd hz hm
  have hap : a∈attractingPeriodLocus d p := ⟨0,hcenter,by rw [hcenter.multiplier_zero hd,norm_zero]; norm_num⟩
  obtain ⟨z₀,hz₀,hm₀⟩ := hc
  have hcH : c∈hyperbolicLocus d := ⟨p,z₀,hz₀.periodic,hm₀⟩
  have hp : H⊆attractingPeriodLocus d p :=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) ⟨z₀,hz₀,hm₀⟩
  have hf : AnalyticOnNhd ℂ (attractingMultiplier d p) H :=
    fun t ht=>analyticAt_attractingMultiplier hd (hp ht)
  have hmaps : MapsTo (attractingMultiplier d p) H (ball 0 1) := by
    intro t ht
    rw [← attractingMultiplier_component_surjective hd (show c∈attractingPeriodLocus d p from ⟨z₀,hz₀,hm₀⟩)]
    exact ⟨t,ht,rfl⟩
  have hproper {L : Set ℂ} (hL : IsCompact L) (hsub : L⊆ball (0:ℂ) 1) :
      IsCompact (H∩(attractingMultiplier d p)⁻¹'L) :=
    isCompact_hyperbolicComponent_multiplier_preimage hd ⟨z₀,hz₀,hm₀⟩ hL hsub
  have hcrit (t : ℂ) (ht : t∈H) (hn : attractingMultiplier d p t≠0) :
      deriv (attractingMultiplier d p) t≠0 := Levin.attractingMultiplier_deriv_ne_zero_off_center hd (hp ht) hn
  obtain ⟨ψ,hψ0,hψa,hψd,hψinj,hψimage,hψnorm⟩ := exists_global_root_chart
    (isOpen_hyperbolicComponent d c) isPreconnected_connectedComponentIn hf hmaps
    hproper hcrit ha (by omega : 0<d-1) (analyticOrderAt_attractingMultiplier_center hd hcenter)
  obtain ⟨χ,hχa,hχmap,hχleft,hχright⟩ := exists_global_analytic_inverse isOpen_ball
    (isOpen_hyperbolicComponent d c) hψa hψd hψinj hψimage
  have hψmap : MapsTo ψ (ball 0 1) H := by
    intro t ht
    change ψ t ∈ connectedComponentIn (hyperbolicLocus d) c
    rw [← hψimage]
    exact ⟨t,ht,rfl⟩
  exact ⟨⟨a,ha,hcenter,ψ,χ,hψ0,hψa,hψd,hψmap,hχa,hχmap,hχleft,hχright,hψnorm⟩⟩

/-- The chart has exactly one zero-multiplier parameter. -/
theorem HyperbolicMultiplierChart.center_unique {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (C : HyperbolicMultiplierChart d p c) {a : ℂ}
    (ha : a∈connectedComponentIn (hyperbolicLocus d) c)
    (hzero : attractingMultiplier d p a=0) : a=C.center := by
  have hζ := C.χ_maps ha
  have hζpow := C.normalize (C.χ a) hζ
  rw [C.right_inverse ha,hzero] at hζpow
  have hζ0 : C.χ a=0 := (pow_eq_zero_iff (by omega : d-1≠0)).1 hζpow.symm
  rw [← C.right_inverse ha,hζ0,C.ψ_zero]

/-- Every actual hyperbolic component contains exactly one center of its exact period. -/
theorem hyperbolicComponent_unique_center {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) :
    ∃! a : ℂ,a∈connectedComponentIn (hyperbolicLocus d) c∧IsCenter d a p := by
  obtain ⟨C⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hc
  refine ⟨C.center,⟨C.center_mem,C.center_exact⟩,?_⟩
  intro a ha
  have hzero : attractingMultiplier d p a=0 := by
    rw [attractingMultiplier_eq_of_exact_attracting hd ha.2 (by rw [ha.2.multiplier_zero hd,norm_zero]; norm_num),
      ha.2.multiplier_zero hd]
  exact C.center_unique hd ha.1 hzero

/-- Exact d−1 distinct fibers at every nonzero multiplier in the disk, for each actual
hyperbolic component separately. -/
theorem HyperbolicMultiplierChart.nonzero_fiber_natCard {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (C : HyperbolicMultiplierChart d p c) {μ : ℂ} (hμ : ‖μ‖<1) (hm0 : μ≠0) :
    Nat.card {a : ℂ // a∈connectedComponentIn (hyperbolicLocus d) c ∧
      attractingMultiplier d p a=μ}=d-1 := by
  have hrootDisk (ζ : ℂ) (hz : ζ^(d-1)=μ) : ζ∈ball (0:ℂ) 1 := by
    have he : ‖ζ‖^(d-1)<1 := by rwa [← norm_pow,hz]
    exact mem_ball_zero_iff.2 ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 he)
  let e : {a : ℂ // a∈connectedComponentIn (hyperbolicLocus d) c ∧
      attractingMultiplier d p a=μ} ≃ {ζ : ℂ // ζ^(d-1)=μ} :=
    { toFun := fun a=>⟨C.χ a.1,by
        have he := C.normalize _ (C.χ_maps a.2.1)
        rw [C.right_inverse a.2.1,a.2.2] at he
        exact he.symm⟩
      invFun := fun ζ=>⟨C.ψ ζ.1,C.ψ_maps (hrootDisk _ ζ.2),by
        rw [C.normalize _ (hrootDisk _ ζ.2),ζ.2]⟩
      left_inv := fun a=>Subtype.ext (C.right_inverse a.2.1)
      right_inv := fun ζ=>Subtype.ext (C.left_inverse (hrootDisk _ ζ.2)) }
  exact (Nat.card_congr e).trans (PowerCovering.powerFiber_natCard (d-1) (by omega) μ hm0)

end GeneralMultibrot
