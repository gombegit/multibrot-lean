/- Generic actual AF ordinary mark uniqueness for any end,
INCLUDING the true outer end. Only bounded physical image and
the already verified local low injectivity are used. The
parametric disk collar is chosen by the true Cayley chart,
and has finite Dirichlet area by actual local holomorphic
injectivity, not by assumed Jordan extension.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalAccessInverseUniqueness
public import GeneralMultibrot.CanonicalDeckStrip

@[expose] public section
open Set Filter Topology Complex Function Bornology Metric MeasureTheory
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip (sg gs sg_im gs_norm sg_gs gs_sg sg_diff gs_diff)
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2800000

theorem actual_AL_any_end_shared_mark_landing {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h)(hY:IsBounded Y){x:ℝ}{p q:ℂ}{g k:ℝ→ℂ}
    (hg:ContinuousOn g (Ioi 0))(hk:ContinuousOn k (Ioi 0))
    (hgS:∀t>0,g t∈S h)(hkS:∀t>0,k t∈S h)
    (hg0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (hk0:Tendsto k (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (hgP:Tendsto (P∘g) (𝓝[>] (0:ℝ)) (𝓝 p))
    (hkP:Tendsto (P∘k) (𝓝[>] (0:ℝ)) (𝓝 q)):p=q:=by
  obtain ⟨ε,hε,hInj⟩:=A.inj
  let ψ:ℂ→ℂ:=fun w=>(x:ℂ)+sg (-1:ℂ) w
  let χ:ℂ→ℂ:=fun z=>gs (-1:ℂ) (z-x)
  have hu:‖(-1:ℂ)‖=1:=by simp
  have hψ1:ψ 1=(x:ℂ):=by dsimp [ψ,sg];norm_num
  have hχx:χ (x:ℂ)=1:=by simp [χ,gs,Complex.I_ne_zero]
  have hψC:ContinuousAt ψ 1:=by
    unfold ψ sg
    fun_prop (disch:=norm_num)
  have hχC:ContinuousAt χ (x:ℂ):=by
    unfold χ gs
    fun_prop (disch:=simp)
  let δ:=min (min ε h) (1/4)
  have hδ:0<δ:=lt_min (lt_min hε A.h_pos) (by norm_num)
  have hEvent:∀ᶠ w in 𝓝 (1:ℂ),dist (ψ w) (x:ℂ)<δ:=
    hψC.tendsto.eventually (by rw [hψ1];exact ball_mem_nhds _ hδ)
  obtain ⟨r,hr,hrw⟩:=Metric.mem_nhds_iff.mp hEvent
  let O:=ball (0:ℂ) 1∩ball (1:ℂ) r
  have hO:IsOpen O:=isOpen_ball.inter isOpen_ball
  have hψS:MapsTo ψ O (S h):=by
    intro w hw
    have hNorm:‖w‖<1:=mem_ball_zero_iff.1 hw.1
    have hIm:0<(ψ w).im:=by simpa [ψ] using sg_im hu hNorm
    have hDist:=hrw hw.2
    change dist (ψ w) (x:ℂ)<δ at hDist
    have hLow:(ψ w).im<δ:=by
      have hi:=Complex.abs_im_le_norm (ψ w-(x:ℂ))
      rw [dist_eq_norm] at hDist
      simp only [sub_im,ofReal_im,sub_zero,abs_of_pos hIm] at hi
      exact hi.trans_lt hDist
    exact ⟨hIm,hLow.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hψlow:∀w∈O,(ψ w).im<ε:=by
    intro w hw
    have hDist:=hrw hw.2
    change dist (ψ w) (x:ℂ)<δ at hDist
    rw [dist_eq_norm] at hDist
    have hi:=Complex.abs_im_le_norm (ψ w-(x:ℂ))
    simp only [sub_im,ofReal_im,sub_zero,abs_of_pos (hψS hw).1] at hi
    exact hi.trans_lt (hDist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hχψ(w:ℂ)(hw:w∈ball (0:ℂ) 1):χ (ψ w)=w:=by
    dsimp [χ,ψ]
    rw [add_sub_cancel_left,gs_sg hu (mem_ball_zero_iff.1 hw)]
  have hψχ(z:ℂ)(hz:z∈S h):ψ (χ z)=z:=by
    dsimp [χ,ψ]
    have hi:0<(z-(x:ℂ)).im:=by simpa using hz.1
    rw [sg_gs hu hi]
    ring
  let f:=P∘ψ
  have hf:DifferentiableOn ℂ f O:=A.diff.comp
    ((sg_diff hu).const_add _ |>.mono inter_subset_left) hψS
  have hfi:InjOn f O:=by
    intro u hu' v hv' he
    obtain ⟨n,hn⟩:=hInj _ (hψS hu') _ (hψS hv') (hψlow _ hu') (hψlow _ hv') he
    have hdU:=hrw hu'.2
    have hdV:=hrw hv'.2
    change dist (ψ u) (x:ℂ)<δ at hdU
    change dist (ψ v) (x:ℂ)<δ at hdV
    have hD:dist (ψ v) (ψ u)<(1:ℝ):=by
      have hh:=dist_triangle (ψ v) (x:ℂ) (ψ u)
      rw [dist_comm (x:ℂ) (ψ u)] at hh
      have hδ':δ≤1/4:=min_le_right _ _
      linarith
    rw [hn,dist_eq_norm,add_sub_cancel_left,Complex.norm_intCast] at hD
    have hn0:n=0:=by
      have he:|(n:ℝ)|<1:=hD
      have h1:(-1:ℝ)<n:=(abs_lt.1 he).1
      have h2:(n:ℝ)<1:=(abs_lt.1 he).2
      have h1':-1<n:=by exact_mod_cast h1
      have h2':n<1:=by exact_mod_cast h2
      omega
    have he':ψ v=ψ u:=by simpa [hn0] using hn
    exact ((hχψ u hu'.1).symm.trans ((congrArg χ he').symm.trans (hχψ v hv'.1)))
  have hfb:IsBounded (f '' O):=hY.subset (image_subset_iff.2 (A.maps.comp hψS))
  have hfin:=TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
    (fun z hz=>hf.differentiableAt (hO.mem_nhds hz)) hO.measurableSet.nullMeasurableSet hfi hfb
  have hcut:∀r'∈Ioo (0:ℝ) r,ball (0:ℂ) 1∩sphere (1:ℂ) r'⊆O:=by
    intro r' hr' z hz
    exact ⟨hz.1,mem_ball.2 ((mem_sphere.1 hz.2).trans_lt hr'.2)⟩
  have hχmaps:MapsTo χ (S h) (ball (0:ℂ) 1):=by
    intro z hz
    exact mem_ball_zero_iff.2 (gs_norm hu (show 0<(z-(x:ℂ)).im by simpa using hz.1))
  have hχc:ContinuousOn χ (S h):=
    (gs_diff (u:=(-1:ℂ))).continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      (fun z hz=>show 0<(z-(x:ℂ)).im by simpa using hz.1)
  let γ:=χ∘g
  let η:=χ∘k
  have hγ:=hχc.comp hg (fun t ht=>hgS t ht)
  have hη:=hχc.comp hk (fun t ht=>hkS t ht)
  have hγ0:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 1):=by rw [←hχx];exact hχC.tendsto.comp hg0
  have hη0:Tendsto η (𝓝[>] (0:ℝ)) (𝓝 1):=by rw [←hχx];exact hχC.tendsto.comp hk0
  have hγP:Tendsto (f∘γ) (𝓝[>] (0:ℝ)) (𝓝 p):=by
    refine hgP.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change P (g t)=P (ψ (χ (g t)))
    rw [hψχ _ (hgS t ht)]
  have hηP:Tendsto (f∘η) (𝓝[>] (0:ℝ)) (𝓝 q):=by
    refine hkP.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change P (k t)=P (ψ (χ (k t)))
    rw [hψχ _ (hkS t ht)]
  exact unique_landing_in_disk_collar hO hf hfin (by simp) hr hcut hγ hη
    (fun t ht=>hχmaps (hgS t ht)) (fun t ht=>hχmaps (hkS t ht)) hγ0 hη0 hγP hηP

end GeneralMultibrot.ActualALMeasuredSelection
