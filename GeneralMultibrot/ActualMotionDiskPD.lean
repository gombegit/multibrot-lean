/- Arbitrarily small true pseudo-hyperbolic displacements survive every
half-time holomorphic motion uniformly, in arbitrary actual Riemann disks. -/
module
public import GeneralMultibrot.ActualMotionSmallRatio
public import GeneralMultibrot.ActualMotionBasinRadius
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1700000

theorem univalent_disk_relative_small {U:Set ℂ}{P:ℂ→ℂ}
    (hP:DifferentiableOn ℂ P (ball 0 1))(hPi:InjOn P (ball 0 1))
    (hPm:MapsTo P (ball 0 1) U)(hU:Uᶜ.Nonempty)
    {δ:ℝ}(hδ:0≤δ){v:ℂ}(hv:‖v‖≤1/2)(hvδ:‖v‖≤δ/48):
    ‖P v-P 0‖≤δ*infDist (P 0) Uᶜ:=by
  let R:=‖deriv P 0‖
  have hR:0<R:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hP hPi (mem_ball_self one_pos))
  have hb:ball (P 0) (R/4)⊆U:=(KoebeQuarter.quarter hP hPi).trans (image_subset_iff.2 hPm)
  have hInf:R/4≤ infDist (P 0) Uᶜ:=by
    refine (le_infDist hU).2 fun y hy=>?_
    by_contra! h
    exact hy (hb (by rwa [mem_ball,dist_comm]))
  have hSub:closedBall (0:ℂ) (1/2)⊆ball 0 1:=closedBall_subset_ball (by norm_num)
  have hD (z:ℂ)(hz:z∈closedBall (0:ℂ) (1/2)):‖deriv P z‖≤12*R:=by
    have hz' := mem_closedBall_zero_iff.1 hz
    have h1:‖deriv P z‖≤R*(1+‖z‖)/(1-‖z‖)^3 :=
      (UnboundedKoebeGrowth.distortion hP hPi (mem_ball_zero_iff.1 (hSub hz))).1
    have h2:(1/8:ℝ)≤(1-‖z‖)^3:=by
      have h:=pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) (show (1/2:ℝ)≤1-‖z‖ by linarith) 3
      norm_num at h ⊢;exact h
    have hpos:0<(1-‖z‖)^3:=pow_pos (by linarith) _
    apply h1.trans
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg hR.le (show 0≤1/2-‖z‖ by linarith),mul_nonneg hR.le (sub_nonneg.mpr h2)]
  have hL := (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>hP.differentiableAt (isOpen_ball.mem_nhds (hSub hz))) hD
    (mem_closedBall_self (by norm_num)) (mem_closedBall_zero_iff.2 hv)
  rw [sub_zero] at hL
  calc _≤12*R*‖v‖:=hL
       _≤12*R*(δ/48):=mul_le_mul_of_nonneg_left hvδ (by positivity)
       _=δ*(R/4):=by ring
       _≤_:=mul_le_mul_of_nonneg_left hInf hδ

theorem actual_motion_relative_arbitrarily_small (ε:ℝ)(hε:0<ε):
    ∃ δ:ℝ,0<δ∧δ≤1∧∀ M:GeneralMultibrot.Slod.Motion,∀ E:Set ℂ,
      E.Nonempty→∀ a z:ℂ,‖z-a‖≤δ*infDist a E→∀ s:ℂ,‖s‖≤1/2→
      ‖M.H s z-M.H s a‖≤ε*infDist (M.H s a) (M.H s '' E):=by
  obtain ⟨δ,hδ,hδ1,hQ⟩:=actual_motion_arbitrarily_small_time_ratio ε hε
  refine ⟨δ,hδ,hδ1,?_⟩
  intro M E hE a z hz s hs
  have h1:‖M.H s z-M.H s a‖/ε≤ infDist (M.H s a) (M.H s '' E):=by
    apply (le_infDist (hE.image (M.H s))).2
    rintro _ ⟨b,hb,rfl⟩
    have hh:‖z-a‖≤δ*‖b-a‖:=hz.trans (mul_le_mul_of_nonneg_left
      (by rw [←dist_eq_norm,dist_comm];exact infDist_le_dist_of_mem hb) hδ.le)
    have h:=hQ M a b z hh s hs
    rw [dist_comm,dist_eq_norm]
    exact (div_le_iff₀ hε).2 (by linarith)
  exact (div_le_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)

/-- Actual Riemann chart conjugacy of a holomorphic time map is uniformly
small in the disk pseudohyperbolic metric, even arbitrarily close to the unit circle. -/
theorem actual_motion_disk_pd_small (ε:ℝ)(hε:0<ε)(hε1:ε<1):
    ∃ δ:ℝ,0<δ∧δ≤1/2∧∀ (M:GeneralMultibrot.Slod.Motion) (s:ℂ),‖s‖≤1/2→
      ∀ {U V:Set ℂ} {z w:ℂ}, IsOpen U→Uᶜ.Nonempty→IsOpen V→
      ∀ (B:BasinDisc U z) (D:BasinDisc V w), M.H s '' U=V→
      ∀ x y:ℂ,‖x‖<1→‖y‖<1→pd x y≤δ→
      pd (D.φ (M.H s (B.ψ x))) (D.φ (M.H s (B.ψ y)))≤ε:=by
  obtain ⟨η,hη,hη1,hsmall⟩:=actual_motion_relative_arbitrarily_small ε hε
  let δ:=η/48
  refine ⟨δ,by positivity,by dsimp [δ];linarith,?_⟩
  intro M s hs U V z w hU hUn hV B D hMV x y hx hy hxy
  let P:ℂ→ℂ:=B.ψ∘mob x
  have hP:DifferentiableOn ℂ P (ball 0 1):=B.ψholo.comp (differentiableOn_mob hx) (mapsTo_mob hx)
  have hPi:InjOn P (ball 0 1):=by
    intro a ha b hb he
    have h1:mob x a=mob x b:=B.ψbij.injOn (mapsTo_mob hx ha) (mapsTo_mob hx hb) he
    have ha':‖a‖<1:=mem_ball_zero_iff.1 ha
    have hb':‖b‖<1:=mem_ball_zero_iff.1 hb
    rw [←mob_mob_neg hx ha',h1,mob_mob_neg hx hb']
  have hPm:MapsTo P (ball 0 1) U:=B.ψbij.mapsTo.comp (mapsTo_mob hx)
  let v:=mob (-x) y
  have hv:‖v‖≤δ:=by rwa [pd_eq] at hxy
  have hPv:P v=B.ψ y:=by dsimp [P,v];rw [mob_neg_mob hx hy]
  have hP0:P 0=B.ψ x:=by simp [P,mob_zero]
  have hOrg:=univalent_disk_relative_small hP hPi hPm hUn hη.le
    (hv.trans (by dsimp [δ];linarith)) hv
  rw [hPv,hP0] at hOrg
  have hDst:=hsmall M Uᶜ hUn (B.ψ x) (B.ψ y) hOrg s hs
  rw [Set.image_compl_eq (M.H s).bijective,hMV] at hDst
  let a:=M.H s (B.ψ x)
  let b:=M.H s (B.ψ y)
  have ha:a∈V:=hMV ▸ mem_image_of_mem _ (B.ψbij.mapsTo (mem_ball_zero_iff.2 hx))
  have hb:b∈V:=hMV ▸ mem_image_of_mem _ (B.ψbij.mapsTo (mem_ball_zero_iff.2 hy))
  have hVn:Vᶜ.Nonempty:=by rw [←hMV,←Set.image_compl_eq (M.H s).bijective];exact hUn.image _
  let r:=infDist a Vᶜ
  have hr:0<r:=(hV.isClosed_compl.notMem_iff_infDist_pos hVn).1 (not_not_intro ha)
  have hBall:ball a r⊆V:=by
    intro q hq
    by_contra hh
    have h1:=infDist_le_dist_of_mem (s:=Vᶜ) (x:=a) hh
    rw [dist_comm] at h1
    exact (not_lt_of_ge h1) hq
  let F:ℂ→ℂ:=fun t=>D.φ (a+r*t)
  have hFMap:MapsTo (fun t:ℂ=>a+r*t) (ball 0 1) V:=by
    intro t ht;apply hBall
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ht)
  have hFd:DifferentiableOn ℂ F (ball 0 1):=D.normφ.differentiableOn.comp (by fun_prop) hFMap
  have hFm:MapsTo F (ball 0 1) (ball 0 1):=D.normφ.mapsTo.comp hFMap
  let t:ℂ:=(b-a)/r
  have ht:‖t‖≤ε:=by
    dsimp [t];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
    exact hDst
  have hF0:F 0=D.φ a:=by simp [F]
  have hFt:F t=D.φ b:=by
    dsimp [F,t]
    have hr':(r:ℂ)≠0:=by exact_mod_cast hr.ne'
    congr 1
    field_simp
    ring
  have hdd:=dd_map hFd hFm (a:=0) (b:=t) (by simp) (ht.trans_lt hε1)
  rw [hF0,hFt] at hdd
  have hpd:=pd_le_of_dd (mem_ball_zero_iff.1 (D.normφ.mapsTo ha)) (mem_ball_zero_iff.1 (D.normφ.mapsTo hb))
    (by simp) (ht.trans_lt hε1) hdd
  exact hpd.trans (by simpa [pd_zero] using ht)
end GeneralMultibrot.ActualMotionQuasisymmetry
