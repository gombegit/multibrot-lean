/- Continuous normalized real-radius family on the actual
hyperbolic radial path. The critical direction is extended
through the center by its forced nonzero power relation. -/
module
public import GeneralMultibrot.UnboundedActualFamilyDirectionPhase
public import GeneralMultibrot.UnboundedActualFamilyCriticalRadius
public import GeneralMultibrot.UnboundedSiblingRealPowerLimit
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open ActualDynamicalRayOrder UnboundedSiblingRealPowerLimit UnboundedComplexTransfer
open ActualBasinBlaschke
set_option maxHeartbeats 2500000

theorem Family.radial_normalized_family {k p:ℕ} (hk:0<k) {H:Set ℂ}(F:Family (k+1) p H)
    (C:Ico (0:ℝ) 1→H) (hC:Continuous C) (θ:ℝ)
    (hμ:∀ s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (F.a (C s)) p=(s:ℝ)*phaseAngle θ):
    ∃ η:Ico (0:ℝ) 1→ℂ,Continuous η ∧
      (∀ s,‖η s‖=1) ∧
      (∀ s:Ico (0:ℝ) 1,0<(s:ℝ)→η s=F.u (C s)/‖F.u (C s)‖) ∧
      ∀ s:Ico (0:ℝ) 1,∀ z∈closedBall (0:ℂ) 1,
        F.returnMap (C s) (η s*z)=η s*phaseAngle θ*complexReturn (k+1) (‖F.u (C s)‖:ℂ) z := by
  have hd:2≤k+1:=by omega
  let d:=k+1
  let ω:=phaseAngle θ
  have hω:‖ω‖=1:=norm_phaseAngle _
  have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw [hω];exact one_ne_zero)
  let s₀:Ico (0:ℝ) 1:=⟨0,by norm_num⟩
  let c:ℝ→H:=fun s=>if hs:s∈Ico 0 1 then C ⟨s,hs⟩ else C s₀
  have hce(s:Ico (0:ℝ) 1):c s=C s:=by
    dsimp only [c]
    rw [dif_pos s.2]
  have hcc:ContinuousOn c (Ico 0 1):=by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun x:Ico (0:ℝ) 1=>c x)
    rw [funext hce]
    exact hC
  let u:ℝ→ℂ:=fun s=>F.u (c s)
  let χ:ℝ→ℂ:=fun s=>F.χ (c s)
  have huC:ContinuousOn u (Ico 0 1):=(F.u_continuous hd).comp_continuousOn hcc
  have hχC:ContinuousOn χ (Ico 0 1):=(F.χ_continuous hd).comp_continuousOn hcc
  have hμRaw(s:ℝ)(hs:s∈Ico 0 1):cycleMultiplier d (c s:ℂ) (F.a (c s)) p=(s:ℂ)*ω:=by
    rw [show c s=C ⟨s,hs⟩ by exact hce ⟨s,hs⟩]
    exact hμ ⟨s,hs⟩
  have hu0:u 0=0:=by
    apply F.critical_radius_zero hd
    rw [hμRaw 0 (by norm_num),ofReal_zero,zero_mul]
  have huNE(s:ℝ)(hs:s∈Ioo 0 1):u s≠0:=by
    have hM:cycleMultiplier d (c s:ℂ) (F.a (c s)) p≠0:=by
      rw [hμRaw s (Ioo_subset_Ico_self hs)]
      exact mul_ne_zero (by exact_mod_cast hs.1.ne') hω0
    obtain ⟨η,P,hη,hU,_,_⟩:=F.normalized_closed_product hk (c s) hM
    exact norm_pos_iff.1 hU
  let raw:ℝ→ℂ:=fun s=>u s/‖u s‖
  have hRawC:ContinuousOn raw (Ioo 0 1):=(huC.mono Ioo_subset_Ico_self).div
    (Complex.continuous_ofReal.comp_continuousOn ((huC.mono Ioo_subset_Ico_self).norm))
    (fun s hs=>by exact_mod_cast norm_ne_zero_iff.2 (huNE s hs))
  have hRawN(s:ℝ)(hs:s∈Ioo 0 1):‖raw s‖=1:=by dsimp [raw];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 (huNE s hs))]
  have hχN(s:ℝ):‖χ s‖=1:=(F.data (c s)).2.2.1
  have hχ0:χ 0≠0:=norm_ne_zero_iff.1 (by rw [hχN];exact one_ne_zero)
  have hL:ω/(χ 0*(-1:ℂ)^k)≠0:=div_ne_zero hω0 (mul_ne_zero hχ0 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
  have hRawPow(s:ℝ)(hs:s∈Ioo 0 1):
      raw s^k=ω/(χ s*(-1:ℂ)^k):=by
    have hm:=hμRaw s (Ioo_subset_Ico_self hs)
    have hM:cycleMultiplier d (c s:ℂ) (F.a (c s)) p≠0:=hm ▸ mul_ne_zero (by exact_mod_cast hs.1.ne') hω0
    have hDir:=F.direction_power hk (c s) hM
    change (cycleMultiplier d (c s:ℂ) (F.a (c s)) p)/‖cycleMultiplier d (c s:ℂ) (F.a (c s)) p‖=χ s*(-raw s)^k at hDir
    rw [hm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le,hω,mul_one] at hDir
    have hW:(s:ℂ)*ω/(s:ℂ)=ω:=by field_simp [hs.1.ne']
    rw [hW,←neg_one_mul (raw s),mul_pow] at hDir
    apply (eq_div_iff (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hχN];exact one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))).2
    rw [hDir]
    ring
  have hIco:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s∈Ico 0 1:=(show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono Ioo_subset_Ico_self
  have hFilt:𝓝[>] (0:ℝ)≤𝓝[Ico (0:ℝ) 1]0:=le_inf nhdsWithin_le_nhds (le_principal_iff.2 hIco)
  have hχLim:Tendsto χ (𝓝[>] (0:ℝ)) (𝓝 (χ 0)):=(hχC 0 (by norm_num)).mono_left hFilt
  have hPowLim:Tendsto (fun s=>raw s^k) (𝓝[>] (0:ℝ)) (𝓝 (ω/(χ 0*(-1:ℂ)^k))):=by
    have hConst:Tendsto (fun _ : ℝ=>ω) (𝓝[>] (0:ℝ)) (𝓝 ω):=tendsto_const_nhds
    have hh:=hConst.div (hχLim.mul_const ((-1:ℂ)^k)) (mul_ne_zero hχ0 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
    apply hh.congr'
    exact (show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono (fun s hs=>(hRawPow s hs).symm)
  obtain ⟨η₀,hη₀,hηPow,hηLim⟩:=continuous_real_power_limit hk zero_lt_one hRawC hL hPowLim
  have hηN:‖η₀‖=1:=tendsto_nhds_unique hηLim.norm
    (tendsto_const_nhds.congr' ((show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono fun s hs=>(hRawN s hs).symm))
  let ext:ℝ→ℂ:=fun s=>if s=0 then η₀ else raw s
  have hExtC:ContinuousOn ext (Ico 0 1):=by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with he|hp
    · subst s
      have he:Ico (0:ℝ) 1=Ioo 0 1∪{0}:=by
        ext x
        simp only [mem_Ico,mem_union,mem_Ioo,mem_singleton_iff]
        constructor
        · rintro ⟨h1,h2⟩
          rcases eq_or_lt_of_le h1 with h|h
          · exact Or.inr h.symm
          · exact Or.inl ⟨h,h2⟩
        · rintro (⟨h1,h2⟩|h)
          · exact ⟨h1.le,h2⟩
          · subst x;norm_num
      change Tendsto ext (𝓝[Ico (0:ℝ) 1]0) (𝓝 (ext 0))
      rw [he,nhdsWithin_union,tendsto_sup,nhdsWithin_singleton,show ext 0=η₀ by simp [ext]]
      refine ⟨?_,by simpa only [ext,if_pos rfl] using (tendsto_pure_nhds ext (0:ℝ))⟩
      exact (hηLim.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)).congr'
        ((show ∀ᶠ s:ℝ in 𝓝[Ioo (0:ℝ) 1]0,s∈Ioo 0 1 from self_mem_nhdsWithin).mono fun s hs=>by have hh:0<s:=hs.1; rw [show ext s=raw s by simp only [ext,if_neg hh.ne']])
    · have hCAt:=hRawC.continuousAt (isOpen_Ioo.mem_nhds ⟨hp,hs.2⟩)
      have hAt:ContinuousAt ext s:=hCAt.congr
        ((show ∀ᶠ t:ℝ in 𝓝 s,t≠0 from continuousAt_id.eventually_ne hp.ne').mono fun t ht=>by simp only [ext,if_neg ht])
      exact hAt.continuousWithinAt
  let η:Ico (0:ℝ) 1→ℂ:=fun s=>ext s
  have hηC:Continuous η:=continuousOn_iff_continuous_restrict.1 hExtC
  have hηEq(s:Ico (0:ℝ) 1)(hs:0<(s:ℝ)):η s=F.u (C s)/‖F.u (C s)‖:=by
    change ext s=_
    rw [show ext s=raw s by simp only [ext,if_neg hs.ne']]
    dsimp [raw,u]
    rw [hce]
  refine ⟨η,hηC,?_,hηEq,?_⟩
  · intro s
    rcases eq_or_lt_of_le s.2.1 with he|hs
    · change ‖ext s‖=1
      rw [show ext s=η₀ by simp only [ext,if_pos he.symm]]
      exact hηN
    · change ‖ext s‖=1
      simpa [ext,hs.ne'] using hRawN s ⟨hs,s.2.2⟩
  · intro s z hz
    rcases eq_or_lt_of_le s.2.1 with he|hs
    · have he':s=s₀:=Subtype.ext he.symm
      subst s
      have hU:F.u (C s₀)=0:=by simpa [u,c,s₀] using hu0
      have hV:F.v (C s₀)=0:=by
        have h: -F.v (C s₀)=F.χ (C s₀)*(-F.u (C s₀))^(k+1):=(F.data (C s₀)).2.2.2.2.2.1
        rw [hU,neg_zero,zero_pow (by omega),mul_zero] at h
        exact neg_eq_zero.1 h
      have hη0:η s₀=η₀:=by simp [η,ext,s₀]
      have hPow:F.χ (C s₀)*η₀^k=ω*((-1:ℂ)^k) :=by
        have he:η₀^k*(χ 0*(-1:ℂ)^k)=ω:=(eq_div_iff (mul_ne_zero hχ0 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))).1 hηPow
        have hSign:((-1:ℂ)^k)*((-1:ℂ)^k)=1:=by rw [←mul_pow];simp
        dsimp [χ,c] at he
        simp only [mem_Ico,le_refl,zero_lt_one,and_self,dif_pos] at he
        have he' := congrArg (fun w:ℂ=>w*(-1:ℂ)^k) he
        dsimp at he'
        linear_combination he' - F.χ (C s₀)*η₀^k*hSign
      rw [hη0,hU,norm_zero,ofReal_zero,Family.returnMap,hU,hV,neg_zero]
      have hR0:complexReturn (k+1) 0 z=(-1:ℂ)^k*z^(k+1):=by
        unfold complexReturn mobius
        simp only [zero_pow (show k+1≠0 by omega),zero_mul,sub_zero,zero_sub,div_one]
        rw [show -z=(-1:ℂ)*z by ring,mul_pow,pow_succ (-1:ℂ) k]
        ring
      rw [hR0]
      simp only [m,map_zero,zero_mul,sub_zero,div_one]
      rw [mul_pow,pow_succ η₀ k]
      calc
        _=(F.χ (C s₀)*η₀^k)*η₀*z^(k+1):=by ring
        _=_:=by rw [hPow];dsimp [ω];ring
    · have hM:cycleMultiplier d (C s:ℂ) (F.a (C s)) p≠0:=by
        rw [hμ s]
        exact mul_ne_zero (by exact_mod_cast hs.ne') hω0
      obtain ⟨η',P,hN,hu0,hu1,hη',hMu,hNorm,hZ,hPB,hB⟩:=F.normalized_closed_product hk (C s) hM
      have hE:η s=η':= (hηEq s hs).trans hη'.symm
      have hArg:P.μ/‖P.μ‖=ω:=by
        rw [hMu,hμ s,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,hω,mul_one]
        have hsC:((s:ℝ):ℂ)≠0:=by exact_mod_cast hs.ne'
        field_simp [hsC] <;> rfl
      rw [hE,hB z hz,hPB z hz,hArg]
      ring

end GeneralMultibrot.CriticalValueBlaschkeMotion
