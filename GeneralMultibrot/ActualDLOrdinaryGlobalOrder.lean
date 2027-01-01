/- Genuine positive global angular order of distinct landed accesses
in the ordinary exterior of an arbitrary compact full little continuum.
Use the actual external curves, their principal slope at infinity and
the checked proper logarithmic arc order; no LC or symbolic tuning. -/
module
public import GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels
public import GeneralMultibrot.CanonicalFullContinuumExterior
public import GeneralMultibrot.CanonicalLandedArcMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSExteriorPathAngle GeneralMultibrot.ActualAKLSExteriorArcOrder
open GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels GeneralMultibrot.ArcOrder
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualDLOrdinaryGlobalOrder
set_option maxHeartbeats 2200000

/-- The true inverse ordinary chart has reciprocal principal slope. -/
theorem theta_principal_ratio {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (hK:IsCompact K):
    ∃α:ℂ,α≠0∧Tendsto (fun z=>θ z/z) (cobounded ℂ) (𝓝 α):=by
  obtain ⟨lam,hlam,hLim⟩:=E.phi_norm
  have h:=hLim.comp E.theta_far
  have hE:∀ᶠ z:ℂ in cobounded ℂ,z∈Kᶜ:=by
    exact Bornology.isBounded_def.1 hK.isBounded
  have h':Tendsto (fun z=>z/θ z) (cobounded ℂ) (𝓝 lam):=h.congr' (hE.mono fun z hz=>by
    change φ (θ z)/θ z=z/θ z
    rw[E.right z hz])
  exact ⟨lam⁻¹,inv_ne_zero hlam,(h'.inv₀ hlam).congr (fun z=>by rw[inv_div])⟩

/-- A literal physical global ray in the ordinary exterior chart
has the same far angular order, up to one common additive phase. -/
theorem actual_ordinary_exterior_path {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)
    (hKG:K⊆filledJuliaSet d c){α:ℂ}(hα:α≠0)
    (hInf:Tendsto (fun z=>θ z/z) (cobounded ℂ) (𝓝 α))(A:ℝ):
    let W:=θ∘pr d hd c A
    Continuous W∧(∀s,1<‖W s‖)∧
    Tendsto (fun s=>‖W s‖) atTop atTop∧
    Tendsto (fun s=>W s/(‖W s‖:ℂ)) atTop (𝓝 ((α/(‖α‖:ℂ))*phaseAngle A)):=by
  intro W
  let γ:=pr d hd c A
  have hOut(s:ℝ):γ s∈Kᶜ:=by
    intro h
    have hG:=greenPotential_zero_of_mem_filled hd (hKG h)
    change greenPotential d c (pr d hd c A s)=0 at hG
    rw[pr_green hd hc] at hG
    exact (Real.exp_pos s).ne' hG
  have hGc:=pr_cobounded hd hc A
  have hθc:=E.theta_far.comp hGc
  have hTopN:Tendsto (fun s=>‖W s‖) atTop atTop:=tendsto_norm_atTop_iff_cobounded.2 hθc
  have hWc:Continuous W:=E.theta_diff.continuousOn.comp_continuous (continuous_pr hd hc A) hOut
  have hPos:∀s,1<‖W s‖:=fun s=>E.theta_maps (hOut s)
  let R:ℝ→ℝ:=fun s=>Real.exp (Real.exp s)
  have hR(s:ℝ):0<R s:=Real.exp_pos _
  let u:=phaseAngle A
  have hu:‖u‖=1:=norm_phaseAngle _
  have hPhi:∀s,globalPhi d hd c (γ s)=(R s:ℂ)*u:=by
    intro s
    rw[show globalPhi d hd c (γ s)=exp ((Real.exp s:ℂ)+(2*Real.pi*A:ℝ)*I) from pr_phi hd hc A s,
      exp_add,←ofReal_exp]
    rfl
  have hG: Tendsto (fun s=>globalPhi d hd c (γ s)/γ s) atTop (𝓝 1):=
    (global_ratio_normalization d hd c).comp hGc
  have hWratio:Tendsto (fun s=>W s/(R s:ℂ)) atTop (𝓝 (α*u)):=by
    have h:=((hInf.comp hGc).div hG one_ne_zero).mul (tendsto_const_nhds (x:=u))
    rw[div_one] at h
    refine h.congr' ?_
    filter_upwards [hGc.eventually eventually_ne_zero_cobounded] with s hs
    change γ s≠0 at hs
    change (θ (γ s)/γ s)/(globalPhi d hd c (γ s)/γ s)*u=θ (γ s)/(R s:ℂ)
    rw[hPhi]
    field_simp [hs,norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero),show (R s:ℂ)≠0 by exact_mod_cast (hR s).ne']
  have hWN:Tendsto (fun s=>‖W s‖/R s) atTop (𝓝 ‖α‖):=by
    have h:=hWratio.norm
    rw[norm_mul,hu,mul_one] at h
    exact h.congr (fun s=>by rw[norm_div,norm_real,Real.norm_of_nonneg (hR s).le])
  have hNormC:Tendsto (fun s=>((‖W s‖/R s:ℝ):ℂ)) atTop (𝓝 ((‖α‖:ℝ):ℂ)):=
    continuous_ofReal.continuousAt.tendsto.comp hWN
  have hαN:(‖α‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.2 hα
  have hTop:Tendsto (fun s=>W s/(‖W s‖:ℂ)) atTop (𝓝 ((α/(‖α‖:ℂ))*u)):=by
    have h:=hWratio.div hNormC hαN
    rw[show α*u/(‖α‖:ℂ)=α/(‖α‖:ℂ)*u by ring] at h
    refine h.congr ?_
    intro s
    change (W s/(R s:ℂ))/((‖W s‖/R s:ℝ):ℂ)=W s/(‖W s‖:ℂ)
    push_cast
    exact div_div_div_cancel_right₀ (by exact_mod_cast (hR s).ne') _ _
  exact ⟨hWc,hPos,hTopN,hTop⟩

lemma actual_ordinary_rays_disjoint {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hKG:K⊆filledJuliaSet d c)
    {A B:ℝ}(hne:phaseAngle A≠phaseAngle B):
    ∀s t,θ (pr d hd c A s)≠θ (pr d hd c B t):=by
  have hOut(A s:ℝ):pr d hd c A s∈Kᶜ:=by
    intro h
    have hG:=greenPotential_zero_of_mem_filled hd (hKG h)
    rw[pr_green hd hc] at hG
    exact (Real.exp_pos s).ne' hG
  intro s t he
  have he':pr d hd c A s=pr d hd c B t:=by
    rw[←E.right _ (hOut A s),←E.right _ (hOut B t),he]
  have hHt:=congrArg (greenPotential d c) he'
  rw[pr_green hd hc,pr_green hd hc] at hHt
  have hs:s=t:=Real.exp_injective hHt
  subst t
  have hΦ:=congrArg (globalPhi d hd c) he'
  rw[pr_phi hd hc,pr_phi hd hc,exp_add,exp_add] at hΦ
  exact hne (mul_left_cancel₀ (exp_ne_zero _) hΦ)

/-- One positively ordered real lift of all true distinct ordinary
directions, normalized by physical global rays at infinity. -/
theorem actual_ordinary_global_circular_labels {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)
    (hKG:K⊆filledJuliaSet d c)
    {ι:Type*}(A:ι→ℝ)(q:ι→ℂ)
    (hA:Injective (fun i=>phaseAngle (A i)))(hq:Injective q)(hqNorm:∀i,‖q i‖=1)
    (hLim:∀i,Tendsto (fun t=>θ (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (A i)) t)) (𝓝[>]0) (𝓝 (q i))):
    ∃B:ι→ℝ,(∀i,phaseAngle (B i)=q i)∧
      ∀i j,A i<A j→A j<A i+1→B i<B j∧B j<B i+1:=by
  obtain ⟨α,hα,hInf⟩:=theta_principal_ratio E hK
  have hαN:‖α/(‖α‖:ℂ)‖=1:=by
    rw[norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 hα)]
  obtain ⟨ϑ,hϑ⟩:=exists_real_angle hαN
  let W(i:ι):ℝ→ℂ:=θ∘pr d hd c (A i)
  have hW(i:ι):Continuous (W i)∧(∀s,1<‖W i s‖)∧
    Tendsto (fun s=>‖W i s‖) atTop atTop∧
    Tendsto (fun s=>W i s/(‖W i s‖:ℂ)) atTop (𝓝 (phaseAngle (A i+ϑ))):=by
    have h:=actual_ordinary_exterior_path hd hc E hK hKG hα hInf (A i)
    rw[←hϑ,←phaseAngle_add,add_comm ϑ (A i)] at h
    exact h
  have hWB(i:ι):Tendsto (W i) atBot (𝓝 (q i)):=(hLim i).comp Real.tendsto_exp_atBot_nhdsGT
  choose L B hLc hLE hLP hLB hLT hIB hIT hB using fun i=>
    actual_exterior_path_log_with_outer_angle (hW i).1 (hW i).2.1
      (hqNorm i) (hWB i) (hW i).2.2.1 (hW i).2.2.2
  refine ⟨B,hB,?_⟩
  intro i j hij hji
  have hne:i≠j:=fun h=>hij.ne (congrArg A h)
  have hDis:Dis (L i) (L j):=by
    intro s t he
    have he':W i s=W j t:=by rw [←hLE i,←hLE j,he]
    exact actual_ordinary_rays_disjoint hd hc E hKG (fun he=>hne (hA he)) s t he'
  have hOrd:2*Real.pi*B i≤2*Real.pi*B j:=
    actual_exterior_log_arc_ends_order (hLc i) (hLc j) (hLP i) (hLP j) hDis
      (hLB i) (hLB j) (hLT i) (hLT j) (hIB i) (hIB j) (hIT i) (hIT j)
      (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)
  have hBOrd:B i≤B j:=le_of_mul_le_mul_left hOrd Real.two_pi_pos
  have hBne:B i≠B j:=fun he=>hne (hq (by rw [←hB i,←hB j,he]))
  let T:ℂ:=2*(Real.pi:ℂ)*I
  have hTR:T.re=0:=by simp [T,mul_re]
  have hTI:T.im=2*Real.pi:=by simp [T,mul_im,mul_re]
  have hTE:exp T=1:=exp_two_pi_mul_I
  let L':ℝ→ℂ:=fun s=>L i s+T
  have hL'c:Continuous L':=(hLc i).add continuous_const
  have hL'e(s:ℝ):exp (L' s)=W i s:=by
    change exp (L i s+T)=W i s
    rw [exp_add,hLE,hTE,mul_one]
  have hL'R(s:ℝ):(L' s).re=(L i s).re:=by simp [L',add_re,hTR]
  have hL'P(s:ℝ):0<(L' s).re:=by rw [hL'R];exact hLP i s
  have hL'B:Tendsto (fun s=>(L' s).re) atBot (𝓝 0):=(hLB i).congr (fun s=>(hL'R s).symm)
  have hL'T:Tendsto (fun s=>(L' s).re) atTop atTop:=(hLT i).congr (fun s=>(hL'R s).symm)
  have hL'I0:Tendsto (fun s=>(L' s).im) atBot (𝓝 (2*Real.pi*(B i+1))):=by
    simpa [L',add_im,hTI,mul_add] using (hIB i).add_const T.im
  have hL'I1:Tendsto (fun s=>(L' s).im) atTop (𝓝 (2*Real.pi*(A i+ϑ+1))):=by
    simpa [L',add_im,hTI,mul_add] using (hIT i).add_const T.im
  have hDis':Dis (L j) L':=by
    intro s t he
    have he':W i t=W j s:=by rw [←hL'e t,←hLE j s,he]
    exact actual_ordinary_rays_disjoint hd hc E hKG (fun he=>hne (hA he)) t s he'
  have hGap:2*Real.pi*B j≤2*Real.pi*(B i+1):=
    actual_exterior_log_arc_ends_order (hLc j) hL'c (hLP j) hL'P hDis'
      (hLB j) hL'B (hLT j) hL'T (hIB j) hL'I0 (hIT j) hL'I1
      (mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos)
  have hG:B j≤B i+1:=le_of_mul_le_mul_left hGap Real.two_pi_pos
  have hGne:B j≠B i+1:=fun he=>hne (hq (by
    rw [←hB i,←hB j,he]
    simpa only [Int.cast_one] using (phaseAngle_add_int (B i) 1).symm))
  exact ⟨lt_of_le_of_ne hBOrd hBne,lt_of_le_of_ne hG hGne⟩

end GeneralMultibrot.ActualDLOrdinaryGlobalOrder
