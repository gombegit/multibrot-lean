/- True physical parabolic basin orbit has vanishing disk pseudohyperbolic steps.
The absorbing Abel chart is actual; no Jordan boundary or parameter MLC assumed. -/
module
public import GeneralMultibrot.SatelliteParabolicDiskModel
public import GeneralMultibrot.ParabolicBasinAbel
public import GeneralMultibrot.SatelliteTwoCoordsBranchInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.ParabolicBasinAbel
open GeneralMultibrot.SatelliteTwoCoords
namespace GeneralMultibrot.SatelliteParabolicDiskModel
set_option maxHeartbeats 1500000

theorem actual_parabolic_disk_steps {d n:ℕ}(hd:2≤d){c b:ℂ}(hn:0<n)
    (hfix:(criticalIter d c)^[n] b=b)(hμ:cycleMultiplier d c b n=1)
    (h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hPer:(criticalIter d c)^[n] '' fatouComponent d c 0=fatouComponent d c 0)
    (hConv:∀ z∈fatouComponent d c 0,Tendsto (fun j:ℕ=>(((criticalIter d c)^[n])^[j]) z) atTop (𝓝 b))
    (G:BasinDisc (fatouComponent d c 0) 0):
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    let w:ℕ→ℂ:=fun j=>G.φ (F^[j] 0)
    (∀ j,‖w j‖<1) ∧ Tendsto (fun j=>‖w j‖) atTop (𝓝 1) ∧
      Tendsto (fun j=>‖m (w j) (w (j+1))‖) atTop (𝓝 0) := by
  intro F w
  letI : GeneralMultibrot.UnboundedCuspTheory.CuspDegree := ⟨d,hd⟩
  let U:=fatouComponent d c 0
  have h0U:(0:ℂ)∈U:=mem_connectedComponentIn h0
  have hF:MapsTo F U U:=by
    intro z hz
    have h:=mem_image_of_mem F hz
    change F '' U=U at hPer
    rwa [hPer] at h
  have hFU:∀ j,F^[j] 0∈U:=fun j=>(hF.iterate j) h0U
  have hw:∀ j,‖w j‖<1:=fun j=>mem_ball_zero_iff.1 (G.normφ.mapsTo (hFU j))
  have hbOut:b∉U:=fun h=>parabolic_fixed_not_interior hd hn hfix hμ (connectedComponentIn_subset _ _ h)
  have hrad:Tendsto (fun j=>‖w j‖) atTop (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      by_cases hneg:r≤0
      · by_cases hlt:r<0
        · exact Eventually.of_forall (fun j=>hlt.trans_le (norm_nonneg _))
        · have he:r=0:=le_antisymm hneg (le_of_not_gt hlt)
          subst r
          have hne:∀ᶠ j:ℕ in atTop,F^[j] 0≠0 :=
            (hConv 0 h0U).eventually (isOpen_compl_singleton.mem_nhds
              (show b∈({0}:Set ℂ)ᶜ from fun h=>hbOut ((show b=0 from h).symm ▸h0U)))
          exact hne.mono (fun j hj=>norm_pos_iff.2 (fun hzero=>hj (G.normφ.injOn (hFU j) h0U
            (hzero.trans G.normφ.map_base.symm))))
      · have hr0:0<r:=lt_of_not_ge hneg
        let K:=G.ψ '' closedBall (0:ℂ) r
        have hK:IsCompact K:=(isCompact_closedBall 0 r).image_of_continuousOn
          (G.ψholo.continuousOn.mono (closedBall_subset_ball hr))
        have hKU:K⊆U:=image_subset_iff.2 (G.ψbij.mapsTo.mono_left (closedBall_subset_ball hr))
        have hOut:∀ᶠ j:ℕ in atTop,F^[j] 0∉K:=
          (hConv 0 h0U).eventually (hK.isClosed.isOpen_compl.mem_nhds (fun h=>hbOut (hKU h)))
        filter_upwards [hOut] with j hj
        by_contra! hn'
        exact hj ⟨w j,mem_closedBall_zero_iff.2 hn',G.inv.2 (hFU j)⟩
    · intro r hr
      exact Eventually.of_forall (fun j=>(hw j).trans hr)
  obtain ⟨V,Φ,hVo,hΦ,hVm,hInj,hShift,hEntry,_,hVU,hAbs⟩:=
    actual_global_abel_with_absorbing_chart hd hn hfix hμ h0 hPer hConv
  have hΦV:DifferentiableOn ℂ Φ V:=hΦ.mono hVU
  have hIV:InjOn Φ V:=fun a ha b hb h=>hInj ⟨ha,hVU ha⟩ ⟨hb,hVU hb⟩ h
  obtain ⟨hInv,hInvd⟩:=inv_holo hVo hΦV hIV
  let J:=Function.invFunOn Φ V
  have hVj:∀ᶠ j:ℕ in atTop,F^[j] 0∈V:=by
    obtain ⟨N,hN⟩:=hEntry 0 h0U
    refine eventually_atTop.2 ⟨N,?_⟩
    intro j hj
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm,Function.iterate_add_apply]
    exact (hVm.iterate k) hN
  refine ⟨hw,hrad,?_⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun j=>ha.trans_le (norm_nonneg _))
  · intro ε hε
    let M:ℝ:=1+2/ε
    have hM:1<M:=by dsimp [M];linarith [div_pos (by norm_num : (0:ℝ)<2) hε]
    have hM0:0<M:=by linarith
    have hMε:1/M<ε:=by rw [div_lt_iff₀ hM0];dsimp [M];field_simp [hε.ne'];nlinarith
    filter_upwards [hVj,hAbs 0 h0U M hM0] with j hjV hjBall
    let a:=Φ (F^[j] 0)
    let T:ℂ→ℂ:=fun z=>a+M*z
    have hT:MapsTo T (ball (0:ℂ) 1) (Φ '' V):=by
      intro z hz
      apply hjBall
      change a+M*z∈ball a M
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hM0.le]
      exact mul_lt_of_lt_one_right hM0 (mem_ball_zero_iff.1 hz)
    have hJ:MapsTo J (Φ '' V) V:=fun z hz=>(hInv z hz).1
    have hFj0:J a=F^[j] 0:=hIV.leftInvOn_invFunOn hjV
    have hFj1:F^[j+1] 0∈V:=by rw [Function.iterate_succ_apply'];exact hVm hjV
    have ha1:Φ (F^[j+1] 0)=a+1:=by rw [Function.iterate_succ_apply',hShift _ (hFU j)]
    have hFj1J:J (a+1)=F^[j+1] 0:=by rw [←ha1];exact hIV.leftInvOn_invFunOn hFj1
    let H:ℂ→ℂ:=fun z=>m (w j) (G.φ (J (T z)))
    have hHd:DifferentiableOn ℂ H (ball 0 1):=(m_holo (hw j)).comp
      (G.normφ.differentiableOn.comp (hInvd.comp (by fun_prop) hT)
          ((hJ.comp hT).mono_right hVU))
      (G.normφ.mapsTo.comp ((hJ.comp hT).mono_right hVU))
    have hHm:MapsTo H (ball 0 1) (closedBall 0 1):=
      (m_maps (hw j)).mono_right ball_subset_closedBall |>.comp (G.normφ.mapsTo.comp ((hJ.comp hT).mono_right hVU))
    have hH0:H 0=0:=by simp [H,T,hFj0,w]
    have hz:‖(1/M:ℂ)‖<1:=by
      rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hM0.le,div_lt_one hM0]
      exact hM
    have hS:=Complex.norm_le_norm_of_mapsTo_ball hHd hHm hH0 (z:=(1/M:ℂ)) hz
    have hEq:H (1/M:ℂ)=m (w j) (w (j+1)):=by
      dsimp [H,T]
      have hMC:(M:ℂ)≠0:=by exact_mod_cast hM0.ne'
      rw [mul_one_div,div_self hMC,hFj1J]
    rw [hEq,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hM0.le] at hS
    exact hS.trans_lt hMε

end GeneralMultibrot.SatelliteParabolicDiskModel
