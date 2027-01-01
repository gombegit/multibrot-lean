/- Actual endpoint marking from polynomial inverse-iterate limits.
No identification of the first neighbor with an opposite root ray. -/
module
public import GeneralMultibrot.UnboundedActualSiblingInverseLimit
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualSiblingEndpointCode
open UnboundedActualSiblingInverseLimit
open CenterPhaseDynamics CenterPhaseJordan CenterContactDynamics
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualOrbitPortraitUnlink ActualCoLandingPeriod
open ActualRayStripPullback ActualDynamicalBoettcher DynamicalRays RationalRayLanding
set_option maxHeartbeats 2500000

/-- If the genuine fixed exterior angle of an actual inverse branch
lies in the characteristic slit, its ray lands at precisely the
fixed internal boundary mark of that branch. -/
theorem actual_branch_fixed_angle_landing {d n:ℕ} {c:ℂ} (hd:2≤d) (hn:2≤n)
    (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c)
    {A B:ℝ} {Ω:Set ℂ} (hΩo:IsOpen Ω) (hΩc:IsPreconnected Ω)
    (hInner:∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,G.H 1 ((r:ℂ)*phaseAngle t)∈Ω)
    (hExt:exteriorSector hd c A B⊆Ω)
    {g:ℂ→ℂ} (hGd:DifferentiableOn ℂ g Ω) (hGm:MapsTo g Ω Ω)
    (hEq:∀ w∈Ω,(criticalIter d c)^[n] (g w)=w)
    (j:ℕ) (hj:j<d)
    (hIn:∀ r∈Ioc (0:ℝ) 1,∀ t∈Ioo (0:ℝ) 1,
      g (G.H 1 (((r^d:ℝ):ℂ)*phaseAngle t))=
        G.H 1 ((r:ℂ)*phaseAngle (((j:ℝ)+t)/d)))
    (a:ℤ)
    (hOut:∀ s>0,∀ θ∈Ioo A B,
      g (physicalStrip hd c (s,θ))=
        physicalStrip hd c (s/(d:ℝ)^n,(a+θ)/(d:ℝ)^n))
    (hγ:(a:ℝ)/((d:ℝ)^n-1)∈Ioo A B) :
    Tendsto (fun t=>physicalStrip hd c (t,(a:ℝ)/((d:ℝ)^n-1))) (𝓝[>]0)
      (𝓝 (G.H 1 (phaseAngle ((j:ℝ)/((d:ℝ)-1))))) := by
  let γ:ℝ:=(a:ℝ)/((d:ℝ)^n-1)
  let v:=G.H 1 (phaseAngle ((j:ℝ)/((d:ℝ)-1)))
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ hdR (by omega)
  have hγfix:(d:ℝ)^n*γ=γ+a:=by dsimp [γ];field_simp [show (d:ℝ)^n-1≠0 by linarith];ring
  have hγback:(a+γ)/(d:ℝ)^n=γ:=(div_eq_iff (zero_lt_one.trans hD).ne').2 (by linarith)
  obtain ⟨U,hU⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  obtain ⟨h,hhD,hhL⟩:=actual_inverse_iterates_normal hd hΩo hGd hGm hEq U
  let r:ℝ:=Real.exp (-1)
  have hr : r∈Ioc 0 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.2 (by norm_num)⟩
  have hr1:r<1:=Real.exp_lt_one_iff.2 (by norm_num)
  let t₀:ℝ:=1/2
  have ht₀:t₀∈Ioo (0:ℝ) 1:=by norm_num [t₀]
  let H:=fun t:ℝ=>G.H 1 ((r:ℂ)*phaseAngle t)
  have hH (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):H t∈Ω:=hInner r hr t ht
  have hConst (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):h (H t)=v := by
    have hL: Tendsto (fun m:ℕ=>(g^[m]) (H t)) atTop (𝓝 v) :=
      actual_internal_inverse_iterates hd hn G j hj hIn 1 one_pos t ht
    exact tendsto_nhds_unique (hhL.tendsto_at (hH t ht)) (hL.mono_left hU)
  obtain ⟨C,hC⟩:=G.chart 1 (by omega)
  have hHc:ContinuousOn (G.H 1) (closedBall 0 1):=hC.symm ▸ C.cont
  have hHi:InjOn (G.H 1) (closedBall 0 1):=hC.symm ▸ C.bijClosed.injOn
  have hInDisk (t:ℝ): (r:ℂ)*phaseAngle t∈closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,norm_phaseAngle,mul_one]
    exact hr.2
  have hHC:Continuous H:=continuousOn_univ.1 (hHc.comp (by unfold phaseAngle;fun_prop) (fun t _=>hInDisk t))
  have hInj:InjOn H (Ioo 0 1):=by
    intro t ht s hs h
    have he:=hHi (hInDisk t) (hInDisk s) h
    have hR:(r:ℂ)≠0:=by exact_mod_cast hr.1.ne'
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (mul_left_cancel₀ hR he)
    have hk0:(-1:ℝ)<k:=by linarith [ht.1,hs.2]
    have hk1:(k:ℝ)<1:=by linarith [ht.2,hs.1]
    have hk0':(-1:ℤ)<k:=by exact_mod_cast hk0
    have hk1':k<1:=by exact_mod_cast hk1
    have hkz:k=0:=by omega
    simpa [hkz] using hk
  have hT : Tendsto H (𝓝[≠] t₀) (𝓝[≠] (H t₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hHC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2),self_mem_nhdsWithin] with t ht hne he
    exact hne (hInj ht ht₀ he)
  have hFreq:∃ᶠ z in 𝓝[≠] (H t₀), h z=v := by
    have hE:∀ᶠ t in 𝓝[≠] t₀,h (H t)=v :=
      (show ∀ᶠ t in 𝓝[≠] t₀,t∈Ioo (0:ℝ) 1 from mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)).mono (fun t ht=>hConst t ht)
    exact hT.frequently (hE.frequently)
  have hAll:EqOn h (fun _=>v) Ω :=
    (hhD.analyticOnNhd hΩo).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hΩc (hH t₀ ht₀) hFreq
  let y:=physicalStrip hd c (1,γ)
  have hy:y∈Ω:=hExt ⟨(1,γ),⟨one_pos,hγ⟩,rfl⟩
  have hRaySeq (m:ℕ):(g^[m]) y=physicalStrip hd c (1/((d:ℝ)^n)^m,γ) := by
    induction m with
    | zero=>simp [y]
    | succ m ih=>
      rw [iterate_succ_apply',ih,hOut _ (by positivity) γ hγ,hγback,pow_succ]
      congr 1
      congr 1
      ring
  have hPow:Tendsto (fun m:ℕ=>((d:ℝ)^n)^m) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt hD
  have hTime : Tendsto (fun m:ℕ=>1/((d:ℝ)^n)^m) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(show Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).div_atTop hPow,Eventually.of_forall fun m=>by change 0<1/((d:ℝ)^n)^m;positivity⟩
  have hPer : (phaseAngle γ)^(d^n)=phaseAngle γ := by rw [←phaseAngle_pow,Nat.cast_pow,hγfix,phaseAngle_add_int]
  obtain ⟨x,_,_,hxL⟩:=periodic_ray_lands hd (globalChart d hd) hc.mem_multibrotSet (norm_phaseAngle γ) (by omega:0<n) hPer
  have hxL' : Tendsto (fun t=>physicalStrip hd c (t,γ)) (𝓝[>]0) (𝓝 x) := by
    simpa only [physicalStrip_eq_angle_ray] using hxL
  have hTseq := (hxL'.comp hTime).mono_left hU
  have hHseq : Tendsto (fun m:ℕ=>(g^[m]) y) U (𝓝 v) := by
    have he:h y=v:=hAll hy
    rw [←he]
    exact hhL.tendsto_at hy
  have he:x=v := tendsto_nhds_unique hTseq (hHseq.congr hRaySeq)
  change Tendsto (fun t=>physicalStrip hd c (t,γ)) (𝓝[>]0) (𝓝 v)
  rwa [he] at hxL'

end GeneralMultibrot.UnboundedActualSiblingEndpointCode
