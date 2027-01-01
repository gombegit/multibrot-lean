/-
Actual preperiodic exterior access from a periodic one. A finite power
root of the full periodic circular limit is selected by the genuine
connected access tail. The exact logarithmic periodic approach sequence
then lifts to an angular approach sequence at the model preimage ray,
which proves actual landing at the specified access endpoint.
-/
module
public import GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
public import GeneralMultibrot.RayPullbackLanding

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.PowerCovering GeneralMultibrot.ActualInvariantPeriodicPhaseLimit
open GeneralMultibrot.InvariantAccessPhaseLimit GeneralMultibrot.RepellingAccessibility GeneralMultibrot.ActualParameterBoettcher
noncomputable section
namespace GeneralMultibrot.ActualInvariantPreperiodicAccess
set_option maxHeartbeats 2200000

/-- Local connected root selection, retaining the exact principal
logarithmic representation near the genuine circular limit. -/
theorem local_power_root_limit_and_representation {M:ℕ} (hM:0<M)
    {f:ℝ→ℂ} {r:ℝ} (hr:0<r) (hf:ContinuousOn f (Ioo 0 r)) {v:ℂ} (hv:‖v‖=1)
    (hL:Tendsto (fun t=>f t^M) (𝓝[>] 0) (𝓝 v)) :
    ∃ p:ℂ,‖p‖=1 ∧ p^M=v ∧ Tendsto f (𝓝[>] 0) (𝓝 p) ∧
      ∀ᶠ t in 𝓝[>] 0,f t=p*Complex.exp (Complex.log (f t^M/v)/(M:ℂ)) := by
  have hv0:v≠0 := by intro he;rw [he,norm_zero] at hv;norm_num at hv
  let b:=v^((M:ℂ)⁻¹)
  have hb:b^M=v := Complex.cpow_nat_inv_pow _ hM.ne'
  have hb0:b≠0 := fun he => hv0 (hb.symm.trans (by simp [he,hM.ne']))
  let R:ℝ→ℂ:=fun t=>f t^M/v
  have hR:Tendsto R (𝓝[>] 0) (𝓝 1) := by
    have h:=hL.div_const v
    simpa [R,hv0,div_self hv0] using h
  have hNear:∀ᶠ t in 𝓝[>] 0,R t∈slitPlane := hR.eventually (isOpen_slitPlane.mem_nhds (by simp))
  obtain ⟨η0,hη0,hNear0⟩:=mem_nhdsGT_iff_exists_Ioc_subset.1 hNear
  let η:=min η0 (r/2)
  have hη:0<η := lt_min hη0 (half_pos hr)
  have hSub:Ioc 0 η⊆Ioo 0 r := fun t ht=>⟨ht.1,ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))⟩
  have hNear':∀t∈Ioc 0 η,R t∈slitPlane := fun t ht=>hNear0 ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  let g:ℝ→ℂ:=fun t=>b*Complex.exp (Complex.log (R t)/(M:ℂ))
  have hMC:(M:ℂ)≠0 := Nat.cast_ne_zero.mpr hM.ne'
  have hglim:Tendsto g (𝓝[>] 0) (𝓝 b) := by
    have hlog:ContinuousAt Complex.log (1:ℂ) := continuousAt_clog (by simp)
    have hE:=Complex.continuous_exp.continuousAt.tendsto.comp ((hlog.tendsto.comp hR).div_const (M:ℂ))
    simpa [g] using hE.const_mul b
  have hRc:ContinuousOn R (Ioc 0 η) := ((hf.mono hSub).pow M).div_const v
  have hg:ContinuousOn g (Ioc 0 η) := by
    unfold g
    exact continuousOn_const.mul (Complex.continuous_exp.continuousOn.comp ((hRc.clog hNear').div_const _) (mapsTo_univ _ _))
  have hg0:∀t∈Ioc 0 η,g t≠0 := fun t _=>mul_ne_zero hb0 (Complex.exp_ne_zero _)
  have hPow:∀t∈Ioc 0 η,f t^M=g t^M := by
    intro t ht
    change f t^M=(b*Complex.exp (Complex.log (R t)/(M:ℂ)))^M
    rw [mul_pow,hb,←Complex.exp_nat_mul,show (M:ℂ)*(Complex.log (R t)/(M:ℂ))=Complex.log (R t) from by field_simp,
      Complex.exp_log (slitPlane_ne_zero (hNear' t ht))]
    dsimp [R];field_simp
  let ζ:=f η/g η
  have hηI:η∈Ioc (0:ℝ) η := ⟨hη,le_rfl⟩
  have hEq:∀t∈Ioc 0 η,f t=ζ*g t := by
    intro t ht
    have he:=root_ratio_eqOn hM isPreconnected_Ioc (hf.mono hSub) hg hPow hg0 hηI t ht
    exact (div_eq_iff (hg0 t ht)).mp he
  have hζ:ζ^M=1 := by unfold ζ;rw [div_pow,hPow _ hηI,div_self (pow_ne_zero _ (hg0 _ hηI))]
  let p:=ζ*b
  have hp:p^M=v := by dsimp [p];rw [mul_pow,hζ,hb,one_mul]
  have hpN:‖p‖=1 := by
    have he:=congrArg norm hp
    rw [norm_pow,hv] at he
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').mp he
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioc 0 η := mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨η,hη,Subset.rfl⟩
  have hpLim:Tendsto f (𝓝[>] 0) (𝓝 p) := by
    apply (hglim.const_mul ζ).congr'
    filter_upwards [hEv] with t ht using (hEq t ht).symm
  refine ⟨p,hpN,hp,hpLim,?_⟩
  filter_upwards [hEv] with t ht
  calc f t=ζ*g t := hEq t ht
       _=p*Complex.exp (Complex.log (f t^M/v)/(M:ℂ)) := by dsimp [g,p,R];ring

/-- The exact staircase logarithmic approach data of a true periodic
invariant exterior access. Full ray and circular landing accompany the
explicit exponential sequence. -/
theorem actual_invariant_periodic_access_log_sequence {d q:ℕ} (hd:2≤d) (hq:0<q)
    {a b:ℂ} (ha:a∈multibrotSet d) {r L:ℝ} (hr:0<r) (hL:1<L)
    {γ:ℝ→ℂ} (hγ:ContinuousOn γ (Ioo 0 r))
    (hOut:∀t∈Ioo 0 r,γ t∉filledJuliaSet d a)
    (hMap:∀t∈Ioo 0 (r/L),(criticalIter d a)^[q] (γ t)=γ (L*t))
    (hLim:Tendsto γ (𝓝[>] 0) (𝓝 b)) :
    ∃ v w:ℂ,∃ s:ℝ,‖v‖=1 ∧ v^(d^q)=v ∧ 0<w.re ∧ 0<s ∧
      Tendsto (fun t=>globalPhi d hd a (γ t)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 b) ∧
      ∀j:ℕ,globalPhi d hd a (γ (s/L^j))=Complex.exp ((((1/((d^q:ℕ):ℝ))^j:ℝ):ℂ)*w)*v := by
  obtain ⟨v,hv,hvP,hvL,hvRay⟩:=invariant_exterior_access_periodic_ray_and_limit hd hq ha hr hL hγ hOut hMap hLim
  let F:=fun t=>globalPhi d hd a (γ t)
  have hDom (t:ℝ) (ht:t∈Ioo 0 r):(a,γ t)∈dynamicalDomain d := by
    change greenPotential d a 0<greenPotential d a (γ t)
    rw [greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hF:ContinuousOn F (Ioo 0 r) := (globalChart d hd).phi_cont.comp (continuousOn_const.prodMk hγ) hDom
  have hNorm:∀t∈Ioo 0 r,1<‖F t‖ := by
    intro t ht
    have he:=(globalChart d hd).phi_norm _ (hDom t ht)
    change ‖F t‖=Real.exp (greenPotential d a (γ t)) at he
    rw [he,Real.one_lt_exp_iff]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hEq:∀t∈Ioo 0 (r/L),F (L*t)=F t^(d^q) := by
    intro t ht
    have ht':t∈Ioo 0 r := ⟨ht.1,ht.2.trans (div_lt_self hr hL)⟩
    have he:=globalPhi_iterate d hd (hDom t ht') q
    change globalPhi d hd a ((criticalIter d a)^[q] (γ t))=F t^(d^q) at he
    rw [hMap t ht] at he
    exact he
  have hD:2≤d^q := by have h:=one_lt_pow₀ (by omega:1<d) hq.ne';omega
  obtain ⟨v',w,s,_,_,hw,hs,hCircle,hOrbit⟩:=invariant_exterior_phase_limit hD hL hr hF hNorm hEq
  have he:v'=v := tendsto_nhds_unique hCircle hvL
  rw [he] at hOrbit
  exact ⟨v,w,s,hv,hvP,hw,hs,hvL,hvRay,hOrbit⟩

/-- Positive geometric approach to zero, for the exact access sequences. -/
theorem tendsto_positive_geometric {L s:ℝ} (hL:1<L) (hs:0<s) :
    Tendsto (fun j:ℕ=>s/L^j) atTop (𝓝[>] (0:ℝ)) := by
  have hL0:0<L := zero_lt_one.trans hL
  have hInv:1/L<1 := (div_lt_one hL0).2 hL
  have h:= (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity:0≤1/L) hInv).const_mul s
  refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall (fun j=>div_pos hs (pow_pos hL0 _))⟩
  convert h using 1
  · funext n;simp [div_pow,div_eq_mul_inv]
  · simp

/-- A finite actual preperiodic exterior access which maps to a genuine
periodic invariant exterior access has a full actual intrinsic phase
limit, and its actual external ray lands exactly at the declared
endpoint. The d^m power relation is exact. -/
theorem actual_preperiodic_access_lifts {d m q:ℕ} (hd:2≤d) (hq:0<q)
    {a b z:ℂ} (ha:a∈multibrotSet d) {r0 r L D:ℝ} (hr0:0<r0) (hr:0<r) (hL:1<L) (hD:0<D)
    {γ Γ:ℝ→ℂ} (hγ:ContinuousOn γ (Ioo 0 r0)) (hΓ:ContinuousOn Γ (Ioo 0 r))
    (hOut:∀t∈Ioo 0 r0,γ t∉filledJuliaSet d a) (hOutΓ:∀t∈Ioo 0 r,Γ t∉filledJuliaSet d a)
    (hMapΓ:∀t∈Ioo 0 (r/L),(criticalIter d a)^[q] (Γ t)=Γ (L*t))
    (hγLim:Tendsto γ (𝓝[>] 0) (𝓝 z)) (hΓLim:Tendsto Γ (𝓝[>] 0) (𝓝 b))
    (hMap:∀ᶠ t in 𝓝[>] (0:ℝ),(criticalIter d a)^[m] (γ t)=Γ (D*t)) :
    ∃ p v:ℂ,‖p‖=1 ∧ ‖v‖=1 ∧ p^(d^m)=v ∧ v^(d^q)=v ∧
      Tendsto (fun t=>globalPhi d hd a (γ t)) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun t=>globalPhi d hd a (Γ t)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a p) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨v,w,s,hv,hvP,hw,hs,hvL,hvRay,hOrbit⟩:=actual_invariant_periodic_access_log_sequence hd hq ha hr hL hΓ hOutΓ hMapΓ hΓLim
  let F:=fun t=>globalPhi d hd a (γ t)
  let G:=fun t=>globalPhi d hd a (Γ t)
  let M:=d^m
  have hM:0<M := by dsimp [M];positivity
  have hDom(t:ℝ) (ht:t∈Ioo 0 r0):(a,γ t)∈dynamicalDomain d := by
    change greenPotential d a 0<greenPotential d a (γ t)
    rw [greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hF:ContinuousOn F (Ioo 0 r0) := (globalChart d hd).phi_cont.comp (continuousOn_const.prodMk hγ) hDom
  have hPowEq:∀ᶠ t in 𝓝[>] (0:ℝ),F t^M=G (D*t) := by
    filter_upwards [hMap,Ioo_mem_nhdsGT hr0] with t ht htr
    have he:=globalPhi_iterate d hd (hDom t htr) m
    change globalPhi d hd a ((criticalIter d a)^[m] (γ t))=F t^M at he
    rw [ht] at he
    exact he.symm
  have hMul:Tendsto (fun t:ℝ=>D*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul D
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hD ht
  have hPowEq' : (fun t=>F t^M)=ᶠ[𝓝[>] (0:ℝ)] (fun t=>G (D*t)) := hPowEq
  have hPowL:Tendsto (fun t=>F t^M) (𝓝[>] 0) (𝓝 v) := (hvL.comp hMul).congr' hPowEq'.symm
  obtain ⟨p,hp,hpPow,hpL,hRoot⟩:=local_power_root_limit_and_representation hM hr0 hF hv hPowL
  have hpPerRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (p^(d^m))) (𝓝[>] 0) (𝓝 b) := by
    rw [hpPow];exact hvRay
  obtain ⟨z',_,_,hzRay⟩:=ray_landing_pullback_iterate hd (globalChart d hd) ha hp m hpPerRay
  let α:ℕ→ℝ:=fun j=>(1/((d^q:ℕ):ℝ))^j
  let τ:ℕ→ℝ:=fun j=>(s/D)/L^j
  have hτ:Tendsto τ atTop (𝓝[>] (0:ℝ)) := tendsto_positive_geometric hL (div_pos hs hD)
  have hDq:1<((d^q:ℕ):ℝ) := by exact_mod_cast (one_lt_pow₀ (by omega:1<d) hq.ne')
  have hα:Tendsto α atTop (𝓝[>] (0:ℝ)) := by
    simpa only [α,div_pow,one_pow] using tendsto_positive_geometric hDq one_pos
  have hαw:Tendsto (fun j=>((α j:ℝ):ℂ)*w) atTop (𝓝 0) := by
    have he: Tendsto (fun j=>((α j:ℝ):ℂ)) atTop (𝓝 (0:ℂ)) := by
      simpa only [Function.comp_def,ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hα.mono_right nhdsWithin_le_nhds)
    simpa only [zero_mul] using he.mul_const w
  have hIm:Tendsto (fun j=>(((α j:ℝ):ℂ)*w).im) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp hαw
  have hLogEv:∀ᶠ j in atTop,Complex.log (Complex.exp (((α j:ℝ):ℂ)*w))=((α j:ℝ):ℂ)*w := by
    filter_upwards [hIm.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)] with j hj
    exact Complex.log_exp hj.1 hj.2.le
  have hv0:v≠0 := by intro he;rw [he,norm_zero] at hv;norm_num at hv
  have he:∀ᶠ j in atTop,F (τ j)=Complex.exp (((α j:ℝ):ℂ)*(w/(M:ℂ)))*p := by
    filter_upwards [hτ.eventually hRoot,hτ.eventually hPowEq,hLogEv] with j hRootj hPowj hLogj
    have hτEq:D*τ j=s/L^j := by dsimp [τ];field_simp
    rw [hτEq] at hPowj
    have hG:G (s/L^j)=Complex.exp (((α j:ℝ):ℂ)*w)*v := hOrbit j
    rw [hG] at hPowj
    calc F (τ j)=p*Complex.exp (Complex.log (F (τ j)^M/v)/(M:ℂ)) := hRootj
         _=p*Complex.exp (((α j:ℝ):ℂ)*w/(M:ℂ)) := by rw [hPowj,mul_div_cancel_right₀ _ hv0,hLogj]
         _=Complex.exp (((α j:ℝ):ℂ)*(w/(M:ℂ)))*p := by rw [mul_comm p]; congr 1; ring
  have hwM:0<(w/(M:ℂ)).re := by rw [Complex.div_natCast_re];exact div_pos hw (by exact_mod_cast hM)
  have hAngular:=angular_landing hd (globalChart d hd) ha hp hwM hzRay
  have hγSeq:=hγLim.comp hτ
  have hχSeq:=hAngular.comp hα
  have hSeqEq:(fun j=>γ (τ j)) =ᶠ[atTop]
    (fun j=>globalChi d hd a (Complex.exp (((α j:ℝ):ℂ)*(w/(M:ℂ)))*p)) := by
    filter_upwards [he,hτ.eventually (Ioo_mem_nhdsGT hr0)] with j hj htr
    have hh:=(globalChart d hd).chi_phi _ (hDom _ htr)
    change globalChi d hd a (F (τ j))=γ (τ j) at hh
    rw [hj] at hh
    exact hh.symm
  have hz:z=z' := tendsto_nhds_unique hγSeq (hχSeq.congr' hSeqEq.symm)
  exact ⟨p,v,hp,hv,hpPow,hvP,hpL,hvL,hz.symm ▸ hzRay,hvRay⟩

end GeneralMultibrot.ActualInvariantPreperiodicAccess
