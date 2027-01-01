/- Genuine closed Jordan cap normal form. The finite preimage
component is a true compact disk, and its proper branched return
is an exact power map in actual conformal disk coordinates. -/
module
public import GeneralMultibrot.UnboundedCenterCapBoundary
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.CenterPrimitiveSphereLift
public import GeneralMultibrot.PrimitiveActualOneStepSheets
public import GeneralMultibrot.ActualRawStripExactSides
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedCenterCapBoundary GeneralMultibrot.UnboundedCenterCapComponent
open GeneralMultibrot.CenterPrimitiveSphereLift (ext_lift)
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PrimitiveActualOneStepSheets (actual_criticalIter_proper)
open GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.ProperDiskPower GeneralMultibrot.PowerCovering
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedDiskMetric (mem_ball1)
open GeneralMultibrot.ActualCompletedBoundaryLifts
namespace GeneralMultibrot.UnboundedActualCapJordanPower
set_option maxHeartbeats 3500000

/-- Genuine compact disk chart and its literal same-power return. -/
structure ClosedPowerChart (U V:Set ℂ) (F:ℂ→ℂ) (a:ℂ) (N:ℕ) where
  g : ℂ→ℂ
  H : ℂ→ℂ
  g_cont : ContinuousOn g (closedBall 0 1)
  H_cont : ContinuousOn H (closedBall 0 1)
  g_holo : DifferentiableOn ℂ g (ball 0 1)
  H_holo : DifferentiableOn ℂ H (ball 0 1)
  g_inner : BijOn g (ball 0 1) V
  H_inner : BijOn H (ball 0 1) U
  g_closed : BijOn g (closedBall 0 1) (closure V)
  H_closed : BijOn H (closedBall 0 1) (closure U)
  g_zero : g 0=F a
  H_zero : H 0=a
  power : ∀ z∈closedBall (0:ℂ) 1,F (H z)=g (z^N)

lemma proper_actual_iterate {d:ℕ} (hd:2≤d) (c:ℂ) (m:ℕ):
    IsProperMap ((criticalIter d c)^[m]):=by
  induction m with
  | zero=>simp
  | succ m ih=>rw [iterate_succ];exact ih.comp (actual_criticalIter_proper hd c)

/-- A proper actual finite component over a Jordan domain, with one
fiber point over the marked center and no critical value on the
target frontier, has a closed conformal power chart. -/
theorem actual_closed_component_power {d m:ℕ} (hd:2≤d) (c:ℂ)
    {V:Set ℂ} (hV:TauCeti.IsJordanDomain V) {a:ℂ} (ha:(criticalIter d c)^[m] a∈V)
    (hUnique:∀ z∈connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a,
      (criticalIter d c)^[m] z=(criticalIter d c)^[m] a→z=a)
    (hReg:∀ z,(criticalIter d c)^[m] z∈frontier V→deriv ((criticalIter d c)^[m]) z≠0):
    ∃ N:ℕ,0<N∧Nonempty (ClosedPowerChart (connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a) V ((criticalIter d c)^[m]) a N):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[m]
  let U:=connectedComponentIn (F⁻¹' V) a
  have hFc:Continuous F:=return_continuous d c m
  have hFd:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c m
  have hFp:=proper_actual_iterate hd c m
  have hUo:IsOpen U:=(hV.isOpen.preimage hFc).connectedComponentIn
  have hUm:MapsTo F U V:=connectedComponentIn_subset _ _
  have haU:a∈U:=mem_connectedComponentIn ha
  have hUb:Bornology.IsBounded U:=(iterate_preimage_bounded hd c m hV.isBounded).subset (connectedComponentIn_subset _ _)
  have hUf:IsPreconnected Uᶜ:=actual_return_source_full hd hV.isOpen hV.isBounded (ActualRawStripExactSides.jordan_compl_preconnected hV)
  have hUs:IsSimplyConnected U:=actual_full_target_simplyConnected hUo isPreconnected_connectedComponentIn hUb hUf ⟨a,haU⟩
  obtain ⟨C⟩:=actual_disk_coordinates hUo hUs hUb haU
  obtain ⟨g,hgc,hgd,hgb,hg0,e,he⟩:=TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
    hV.isOpen hV.isConnected hV.isBounded hV.isJordanCurve_frontier ha
  have hgbc:BijOn g (closedBall (0:ℂ) 1) (closure V):=by
    refine ⟨fun z hz=>he ⟨z,hz⟩ ▸ (e ⟨z,hz⟩).2,?_,?_⟩
    · intro z hz z' hz' h
      have hEq:e ⟨z,hz⟩=e ⟨z',hz'⟩:=Subtype.ext (by rw [he,he];exact h)
      exact congrArg Subtype.val (e.injective hEq)
    · intro z hz
      let u:=e.symm ⟨z,hz⟩
      exact ⟨u,u.2,(he u).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩))⟩
  let ψ:=invFunOn g (ball (0:ℂ) 1)
  have hψB:BijOn ψ V (ball 0 1):=hgb.symm hgb.invOn_invFunOn.symm
  have hψd:DifferentiableOn ℂ ψ V:=by
    have h:=DifferentiableOn.invFunOn hgd isOpen_ball hgb.injOn
    rwa [hgb.image_eq] at h
  have hψLeft:∀ w∈ball (0:ℂ) 1,ψ (g w)=w:=fun w hw=>hgb.injOn.leftInvOn_invFunOn hw
  have hψRight:∀ y∈V,g (ψ y)=y:=fun y hy=>hgb.surjOn.rightInvOn_invFunOn hy
  have hψ0:ψ (F a)=0:=by rw [show F a=g 0 from hg0.symm];exact hψLeft 0 (mem_ball_self one_pos)
  let L:ℂ→ℂ:=fun z=>ψ (F (C.φ z))
  have hLd:DifferentiableOn ℂ L (ball 0 1):=hψd.comp (hFd.differentiableOn.comp C.φd (mapsTo_univ _ _))
    (fun z hz=>hUm (C.φb.mapsTo hz))
  have hLm:MapsTo L (ball 0 1) (ball 0 1):=fun z hz=>hψB.mapsTo (hUm (C.φb.mapsTo hz))
  have hL0:L 0=0:=by dsimp [L];rw [C.φ0,hψ0]
  have hLUnique:∀ z∈ball (0:ℂ) 1,L z=0→z=0:=by
    intro z hz he'
    have h1:F (C.φ z)=F a:=hψB.injOn (hUm (C.φb.mapsTo hz)) ha (he'.trans hψ0.symm)
    have h2:=hUnique _ (C.φb.mapsTo hz) h1
    rw [←C.right z hz,h2,C.ψ0]
  have hLproper:∀ t∈Ioo (0:ℝ) 1,IsCompact (ball (0:ℂ) 1∩L⁻¹' closedBall 0 t):=by
    intro t ht
    let K:=g '' closedBall (0:ℂ) t
    have hK:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn (hgd.continuousOn.mono (closedBall_subset_ball ht.2))
    have hKV:K⊆V:=by rintro z ⟨w,hw,rfl⟩;exact hgb.mapsTo (closedBall_subset_ball ht.2 hw)
    let A:=U∩F⁻¹' K
    have hAc:IsCompact A:=component_preimage_compact hd c hV.isOpen hV.isBounded a hK hKV
    have hAus:A⊆U:=inter_subset_left
    have hEq:C.ψ '' A=ball (0:ℂ) 1∩L⁻¹' closedBall 0 t:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨C.ψb.mapsTo hw.1,?_⟩
        obtain ⟨u,hu,he⟩:=hw.2
        change ψ (F (C.φ (C.ψ w)))∈closedBall 0 t
        rw [C.left w hw.1,←he,hψLeft u (closedBall_subset_ball ht.2 hu)]
        exact hu
      · rintro ⟨hz,hzL⟩
        refine ⟨C.φ z,⟨C.φb.mapsTo hz,?_⟩,C.right z hz⟩
        refine ⟨L z,hzL,?_⟩
        exact hψRight _ (hUm (C.φb.mapsTo hz))
    rw [←hEq]
    exact hAc.image_of_continuousOn (C.ψd.continuousOn.mono hAus)
  obtain ⟨N,hN,ω,hω,hPower⟩:=proper_disk_single_zero_power hLd hLm hL0 hLUnique hLproper
  let q:ℂ→ℂ:=fun z=>g (ω*z^N)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw [hω];norm_num)
  have hPowMap:MapsTo (fun z:ℂ=>ω*z^N) (closedBall 0 1) (closedBall 0 1):=by
    intro z hz;rw [mem_closedBall_zero_iff,norm_mul,hω,one_mul,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  have hPowInner:MapsTo (fun z:ℂ=>ω*z^N) (ball 0 1) (ball 0 1):=by
    intro z hz;rw [mem_ball1,norm_mul,hω,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball1.1 hz) hN.ne'
  have hPower':∀ z∈ball (0:ℂ) 1,F (C.φ z)=q z:=by
    intro z hz
    apply hψB.injOn (hUm (C.φb.mapsTo hz)) (hgb.mapsTo (hPowInner hz))
    change L z=ψ (g (ω*z^N))
    rw [hPower hz,hψLeft _ (hPowInner hz)]
  have hqC:ContinuousOn q (closedBall 0 1):=hgc.comp (by fun_prop) hPowMap
  obtain ⟨H,hHc,hHe,hHF⟩:=ext_lift hFc hFp.isClosedMap
    (fun w=>finite_actual_iterate_fiber hd c w m) ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    (fun z hz O hO=>by
      obtain ⟨δ,hδ,hδO⟩:=Metric.mem_nhds_iff.1 hO
      exact ⟨ball z δ,ball_mem_nhds _ hδ,hδO,((convex_ball z δ).inter (convex_ball 0 1)).isPreconnected⟩)
    hqC C.φd.continuousOn hPower'
  have hHb:BijOn H (ball 0 1) U:=C.φb.congr (fun z hz=>(hHe z hz).symm)
  have hHd:DifferentiableOn ℂ H (ball 0 1):=C.φd.congr (fun z hz=>hHe z hz)
  have hHimage:H '' closedBall (0:ℂ) 1=closure U:=by
    rw [←hHb.image_eq,←closure_ball (0:ℂ) one_ne_zero]
    exact TauCeti.image_closure_eq_closure_image isBounded_ball
      (by rwa [closure_ball _ one_ne_zero]) (fun _ _=>rfl)
  have hHmap:MapsTo H (closedBall 0 1) (closure U):=fun z hz=>hHimage ▸ mem_image_of_mem _ hz
  have hHinj:InjOn H (closedBall 0 1):=by
    intro z hz v hv hh
    have hPow:ω*z^N=ω*v^N:=hgbc.injOn (hPowMap hz) (hPowMap hv)
      (by rw [←show F (H z)=g (ω*z^N) from hHF z hz,←show F (H v)=g (ω*v^N) from hHF v hv,hh])
    have hEq:z^N=v^N:=mul_left_cancel₀ hω0 hPow
    have hNorm:‖z‖^N=‖v‖^N:=by rw [←norm_pow,hEq,norm_pow]
    have hIff:‖z‖<1↔‖v‖<1:=by
      rw [←pow_lt_one_iff_of_nonneg (norm_nonneg z) hN.ne',←pow_lt_one_iff_of_nonneg (norm_nonneg v) hN.ne',hNorm]
    by_cases hzi:‖z‖<1
    · exact hHb.injOn (mem_ball1.2 hzi) (mem_ball1.2 (hIff.1 hzi)) hh
    have hzn:‖z‖=1:=le_antisymm (mem_closedBall_zero_iff.1 hz) (le_of_not_gt hzi)
    have hvn:‖v‖=1:=le_antisymm (mem_closedBall_zero_iff.1 hv) (le_of_not_gt (fun h=>hzi (hIff.2 h)))
    have hFfr:F (H z)∈frontier V:=by
      rw [hV.isOpen.frontier_eq,hHF z hz]
      refine ⟨hgbc.mapsTo (hPowMap hz),?_⟩
      intro hIn
      obtain ⟨w,hw,hwe⟩:=hgb.surjOn hIn
      have hI:=hgbc.injOn (ball_subset_closedBall hw) (hPowMap hz) hwe
      have h1:‖ω*z^N‖=1:=by rw [norm_mul,hω,norm_pow,hzn,one_pow,mul_one]
      rw [hI,mem_ball1,h1] at hw
      exact lt_irrefl 1 hw
    have hReg':deriv F (H z)≠0:=hReg _ hFfr
    have hstrict:HasStrictDerivAt F (deriv F (H z)) (H z):=(hFd.analyticAt _).hasStrictDerivAt
    let e':= (hstrict.hasStrictFDerivAt_equiv hReg').toOpenPartialHomeomorph F
    have hsrc:H z∈e'.source:=(hstrict.hasStrictFDerivAt_equiv hReg').mem_toOpenPartialHomeomorph_source
    have hRad:∀ x:ℂ,‖x‖=1→∀ r∈Icc (0:ℝ) 1,(r:ℂ)*x∈closedBall 0 1:=by
      intro x hx r hr;rw [mem_closedBall_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hr.1,hx,mul_one];exact hr.2
    have hLim (x:ℂ) (hx:‖x‖=1):Tendsto (fun r:ℝ=>H ((r:ℂ)*x)) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (H x)):=by
      have hCc:ContinuousOn (fun r:ℝ=>H ((r:ℂ)*x)) (Icc 0 1):=hHc.comp (by fun_prop) (hRad x hx)
      simpa using ((hCc 1 (by norm_num)).mono Ioo_subset_Icc_self).tendsto
    have hEvz:∀ᶠ r:ℝ in 𝓝[Ioo (0:ℝ) 1] 1,H ((r:ℂ)*z)∈e'.source:=(hLim z hzn).eventually (e'.open_source.mem_nhds hsrc)
    have hEvv:∀ᶠ r:ℝ in 𝓝[Ioo (0:ℝ) 1] 1,H ((r:ℂ)*v)∈e'.source:=(hLim v hvn).eventually (e'.open_source.mem_nhds (hh ▸ hsrc))
    haveI:NeBot (𝓝[Ioo (0:ℝ) 1] 1):=mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one];norm_num)
    obtain ⟨r,hrZ,hrV,hr⟩:=(hEvz.and (hEvv.and self_mem_nhdsWithin)).exists
    have hZi:(r:ℂ)*z∈ball (0:ℂ) 1:=by rw [mem_ball1,norm_mul,norm_real,Real.norm_of_nonneg hr.1.le,hzn,mul_one];exact hr.2
    have hVi:(r:ℂ)*v∈ball (0:ℂ) 1:=by rw [mem_ball1,norm_mul,norm_real,Real.norm_of_nonneg hr.1.le,hvn,mul_one];exact hr.2
    have hFsame:F (H ((r:ℂ)*z))=F (H ((r:ℂ)*v)):=by
      rw [hHF _ (ball_subset_closedBall hZi),hHF _ (ball_subset_closedBall hVi)]
      simp [q,mul_pow,hEq]
    have hHs:H ((r:ℂ)*z)=H ((r:ℂ)*v):=e'.injOn hrZ hrV hFsame
    have heq:=hHb.injOn hZi hVi hHs
    exact mul_left_cancel₀ (by exact_mod_cast hr.1.ne') heq
  have hHbc:BijOn H (closedBall (0:ℂ) 1) (closure U):=⟨hHmap,hHinj,fun z hz=>hHimage.symm ▸ hz⟩
  let g':ℂ→ℂ:=fun z=>g (ω*z)
  have hRotB:BijOn (fun z:ℂ=>ω*z) (ball 0 1) (ball 0 1):=by
    refine ⟨fun z hz=>by change ω*z∈ball (0:ℂ) 1;rw [mem_ball1,norm_mul,hω,one_mul];exact mem_ball1.1 hz,?_,?_⟩
    · intro z _ w _ he;exact mul_left_cancel₀ hω0 he
    · intro z hz
      refine ⟨z/ω,?_,?_⟩
      · rw [mem_ball1,norm_div,hω,div_one];exact mem_ball1.1 hz
      · change ω*(z/ω)=z;rw [mul_comm,div_mul_cancel₀ _ hω0]
  have hRotC:BijOn (fun z:ℂ=>ω*z) (closedBall 0 1) (closedBall 0 1):=by
    refine ⟨fun z hz=>by change ω*z∈closedBall (0:ℂ) 1;rw [mem_closedBall_zero_iff,norm_mul,hω,one_mul];exact mem_closedBall_zero_iff.1 hz,?_,?_⟩
    · intro z _ w _ he;exact mul_left_cancel₀ hω0 he
    · intro z hz
      refine ⟨z/ω,?_,?_⟩
      · rw [mem_closedBall_zero_iff,norm_div,hω,div_one];exact mem_closedBall_zero_iff.1 hz
      · change ω*(z/ω)=z;rw [mul_comm,div_mul_cancel₀ _ hω0]
  refine ⟨N,hN,⟨⟨g',H,hgc.comp (by fun_prop) hRotC.mapsTo,hHc,
    hgd.comp (by fun_prop) hRotB.mapsTo,hHd,hgb.comp hRotB,hHb,hgbc.comp hRotC,hHbc,?_,?_,?_⟩⟩⟩
  · simp [g',hg0]
  · rw [hHe 0 (mem_ball_self one_pos),C.φ0]
  · exact hHF

end GeneralMultibrot.UnboundedActualCapJordanPower
