/- The actual canonical low end strips carry their literal
ordinary winding -1 around every point of the full compact hole;
their horizontal loops wind zero about every point outside the
true bounded full collar domain. -/
module
public import GeneralMultibrot.ActualBoundedFunnelCollar
public import GeneralMultibrot.CanonicalUniversalEndMarking
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

theorem actual_horizontal_end_winding_nonzero {K Y:Set ℂ}{P φ θ:ℂ→ℂ}{h y:ℝ}
    (hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)(A:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hy:0<y)(hyh:y<h){a:ℂ}(ha:a∈K):
    wind (fun t:ℝ=>P ((t:ℂ)+(y:ℂ)*I)) a≠0:=by
  obtain ⟨lam,hLam,hInf⟩:=E.phi_norm
  obtain ⟨M,hMd,hMe,hMp⟩:=exterior_log_increment E.phi_diff (fun z hz H=>E.phi_maps hz (H ▸ ha)) hLam hInf
  obtain ⟨l,hld,hle,hlp⟩:=A.log_mark
  have hMap:MapsTo l (S h) half:=by
    intro z hz
    have H:=E.theta_maps (hY (A.af.maps hz))
    change 1<‖θ (P z)‖ at H
    rwa [←hle z hz,norm_exp,Real.one_lt_exp_iff] at H
  let g:ℝ→ℂ:=fun t=>((t:ℂ)+(y:ℂ)*I)
  have hg:MapsTo g univ (S h):=by
    intro t ht
    change 0<(g t).im∧(g t).im<h
    simpa [g,Complex.add_im,Complex.mul_im] using And.intro hy hyh
  let F:ℝ→ℂ:=fun t=>M (l (g t))
  have hFc:ContinuousOn F (Icc 0 1):=
    (hMd.continuousOn.comp hld.continuousOn hMap).comp (by fun_prop)
      (hg.mono_left (subset_univ _))
  have hExp:∀t∈Icc (0:ℝ) 1,exp (F t)=P (g t)-a:=by
    intro t ht
    have H:=hg (mem_univ t)
    dsimp[F]
    rw [hMe _ (hMap H),hle _ H,E.right _ (hY (A.af.maps H))]
  have hΔ:F 1-F 0=-(2*π*I):=by
    have h0:g 0∈S h:=hg (mem_univ _)
    have he:g 1=g 0+1:=by simp [g,add_comm]
    dsimp[F];rw [he,hlp _ h0]
    have hLow:l (g 0)-2*π*I∈half:=by
      rw [←hlp _ h0]
      exact hMap (by simpa [he] using hg (mem_univ (1:ℝ)))
    have H:=hMp _ hLow
    rw [show l (g 0)-2*π*I+2*π*I=l (g 0) by ring] at H
    linear_combination -H
  have H:=wind_eq hFc hExp
  change F 1-F 0=2*π*I*wind (fun t:ℝ=>P ((t:ℂ)+(y:ℂ)*I)) a at H
  intro hZero
  rw [hZero,mul_zero,hΔ] at H
  exact (neg_ne_zero.2 two_pi_I_ne_zero) H

theorem actual_bounded_collar_wind_zero {D:Set ℂ}(hD:TauCeti.IsJordanDomain D)
    {γ:ℝ→ℂ}(hγ:ContinuousOn γ (Icc 0 1))(h01:γ 0=γ 1)
    (hγD:MapsTo γ (Icc 0 1) D){b:ℂ}(hb:b∉D):
    wind γ b=0:=by
  have hFull:=ActualCircleEnergySeparation.actual_Jordan_compl_preconnected hD
  obtain ⟨R,hR⟩:=hD.isBounded.exists_norm_le
  let q:ℂ:=((max 0 R+1:ℝ):ℂ)
  have hqNorm:‖q‖=max 0 R+1:=by dsimp[q];rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hq:q∉D:=by intro H;have K:=hR q H;rw[hqNorm] at K;linarith[le_max_right 0 R]
  have hFar:∀t∈Icc (0:ℝ) 1,‖γ t‖<‖q‖:=by
    intro t ht
    rw [hqNorm]
    linarith [hR (γ t) (hγD ht),le_max_right 0 R]
  have hW:=wind_const hγ h01 hFull (fun w hw t ht H=>hw (H ▸ hγD ht)) hb hq
  exact hW.trans (wind_far hγ h01 hFar)

end GeneralMultibrot.ActualCircleEnergySeparation
