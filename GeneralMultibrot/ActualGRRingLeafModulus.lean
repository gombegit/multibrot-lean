/- Reciprocal actual one-hole height is bounded by the full modulus
of a separating (possibly QC-boundary) physical subring. Each
analytic canonical radial leaf contains a compact C¹ crossing of
the chosen strict round-image subring. -/
module
public import GeneralMultibrot.ActualGRFullModulusSubarc
public import GeneralMultibrot.ActualGRPeripheralHeightInclusion
public import GeneralMultibrot.ActualMeasuredAnnularLeaves
public import GeneralMultibrot.ActualPhysicalCrossingSubsegment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnnularHeightCoordinate
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.ActualPhysicalCrossingSubsegment GeneralMultibrot.ActualGRFullModulusSubarc
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open NoWanderingDomains
namespace GeneralMultibrot.ActualGRRingLeafModulus
set_option maxHeartbeats 2100000

/-- A continuous real-parametric path segment with two strict
physical side approaches contains a genuine compact reverse crossing
of an intermediate homeomorphic round ring. -/
theorem actual_leaf_crosses_round_image_subring
    {g:ℝ→ℂ}(gc:ContinuousOn g (Ioo (0:ℝ) 1))
    (J:ℂ≃ₜℂ)
    (hOuter:∀ᶠ t:ℝ in 𝓝[>] 0,6<‖J (g t)‖)
    (hInner:∀ᶠ t:ℝ in 𝓝[<] 1,‖J (g t)‖<4):
    ∃p q:ℝ,0<p∧p<q∧q<1 ∧
      g q∈J.symm '' innerCircle 0 4 ∧ g p∈J.symm '' outerCircle 0 6 ∧
      MapsTo g (Ioo p q) (J.symm '' RoundAnnulus 0 4 6):=by
  have hPN:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 (1/3):=Ioo_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)
  have hQN:∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (2/3) 1:=Ioo_mem_nhdsLT (show (2/3:ℝ)<1 by norm_num)
  obtain ⟨p₀,hp₀,hOut⟩:=(hPN.and hOuter).exists
  obtain ⟨q₀,hq₀,hIn⟩:=(hQN.and hInner).exists
  have h0pq:p₀<q₀:=by linarith[hp₀.2,hq₀.1]
  let τ:ℝ→ℝ:=fun t=>p₀+t*(q₀-p₀)
  let f:=g∘τ
  let U:Set ℂ:=J.symm '' ball (0:ℂ) 6
  let K:Set ℂ:=J.symm '' closedBall (0:ℂ) 4
  have hU:IsOpen U:=J.symm.isOpenMap _ isOpen_ball
  have hK:IsClosed K:=J.symm.isClosedMap _ isClosed_closedBall
  have hNest:K⊆U:=image_mono (closedBall_subset_ball (by norm_num))
  have hτ:MapsTo τ (Icc (0:ℝ) 1) (Ioo 0 1):=by
    intro t ht
    change 0<p₀+t*(q₀-p₀)∧p₀+t*(q₀-p₀)<1
    constructor
    · nlinarith[hp₀.1,mul_nonneg ht.1 (sub_pos.2 h0pq).le]
    · nlinarith[hq₀.2,mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h0pq).le]
  have hfc:ContinuousOn f (Icc (0:ℝ) 1):=gc.comp (by unfold τ;fun_prop) hτ
  have h0:f 0∉U:=by
    intro hz
    obtain ⟨w,hw,he⟩:=hz
    have he':J (g p₀)=w:=by apply J.symm.injective;rw [J.symm_apply_apply,he];simp[f,τ]
    rw [he'] at hOut
    linarith[mem_ball_zero_iff.1 hw]
  have h1:f 1∈K:=by
    refine ⟨J (g q₀),mem_closedBall_zero_iff.2 hIn.le,?_⟩
    simp [f,τ]
  obtain ⟨p,q,hp,hpq,hq,hFront,hInner,hMap⟩:=actual_closed_path_ring_subinterval hU hK hNest hfc h0 h1
  have hSub:Icc p q⊆Icc (0:ℝ) 1:=Icc_subset_Icc hp hq
  have hOutK:MapsTo f (Ioo p q) Kᶜ:=fun t ht=>(hMap ht).2
  have hCl:MapsTo f (closure (Ioo p q)) (closure Kᶜ):=
    hOutK.closure_of_continuousOn (by rw [closure_Ioo hpq.ne];exact hfc.mono hSub)
  have hQ: f q∈frontier K:=by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hInner,hCl (by rw [closure_Ioo hpq.ne];exact ⟨hpq.le,le_rfl⟩)⟩
  have hKI:frontier K=J.symm '' innerCircle 0 4:=by
    rw [←J.symm.image_frontier,frontier_closedBall _ (by norm_num: (4:ℝ)≠0)]
    rfl
  have hUO:frontier U=J.symm '' outerCircle 0 6:=by
    rw [←J.symm.image_frontier,frontier_ball _ (by norm_num:(6:ℝ)≠0)]
    rfl
  have hUK:U\K=J.symm '' RoundAnnulus 0 4 6:=by
    change J.symm '' ball (0:ℂ) 6\J.symm '' closedBall (0:ℂ) 4=J.symm '' RoundAnnulus 0 4 6
    have hi:InjOn J.symm (ball (0:ℂ) 6):=J.symm.injective.injOn
    rw [←hi.image_sdiff_subset (closedBall_subset_ball (by norm_num))]
    have he:ball (0:ℂ) 6\closedBall (0:ℂ) 4=RoundAnnulus 0 4 6:=by
      ext z
      simp [RoundAnnulus,mem_ball,mem_closedBall,not_le,and_comm]
    rw [he]
  have hP':τ p∈Ioo 0 1:=hτ ⟨hp,hpq.le.trans hq⟩
  have hQ':τ q∈Ioo 0 1:=hτ ⟨hp.trans hpq.le,hq⟩
  have hτpq:τ p<τ q:=by dsimp[τ];nlinarith[mul_pos (sub_pos.2 hpq) (sub_pos.2 h0pq)]
  refine ⟨τ p,τ q,hP'.1,hτpq,hQ'.2,?_ ,?_ ,?_⟩
  · exact hKI ▸ hQ
  · exact hUO ▸ hFront
  · intro x hx
    let t:ℝ:=(x-p₀)/(q₀-p₀)
    have ht : t∈Ioo p q:=by
      constructor
      · apply (lt_div_iff₀ (sub_pos.2 h0pq)).2
        have h:=hx.1
        dsimp[τ] at h
        linarith
      · apply (div_lt_iff₀ (sub_pos.2 h0pq)).2
        dsimp[τ] at hx
        linarith[hx.2]
    have he:τ t=x:=by dsimp[τ,t];field_simp[h0pq.ne'] <;> ring
    rw [←hUK,←he]
    exact hMap ht

/-- Actual canonical radial leaves of the true one-hole domain
cross the strict intermediate ring, and their exact width is
reciprocal to its canonical height. -/
theorem actual_ring_height_inverse_le_round_image_modulus {U K:Set ℂ}
    (hU:IsOpen U)(hUc:IsCompact (closure U))(hK:IsCompact K)(hKU:K⊆U)
    (C:RingCoordinates U K)(J:ℂ≃ₜℂ)
    (hUeq:U=J.symm '' ball (0:ℂ) 8)
    (hK4:K⊆J.symm '' ball (0:ℂ) 4):
    (ENNReal.ofReal C.h)⁻¹ ≤
      curveModulus (connectingCurveFamily (J.symm '' innerCircle 0 4)
        (J.symm '' outerCircle 0 6) (J.symm '' RoundAnnulus 0 4 6)):=by
  let Γ:=measuredLeaves C (Ioo (0:ℝ) 1)
  have hWidth:=actual_measured_annular_width C (Ioo (0:ℝ) 1) subset_rfl measurableSet_Ioo
  have hVol:volume (Ioo (0:ℝ) 1)=1:=by rw [Real.volume_Ioo];norm_num
  rw [hVol,mul_one] at hWidth
  rw [←hWidth]
  apply actual_analytic_leaf_width_le_full_modulus
  rintro γ ⟨x,hx,rfl⟩
  let g:=measuredLeaf C x
  have hφ:ContDiffOn ℝ 1 g (Ioo (0:ℝ) 1):=by
    unfold g measuredLeaf
    have hA:ContDiff ℝ 1 (fun t:ℝ=>((C.h*(1-t):ℝ):ℂ)):=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id) : ContDiff ℝ 1 (fun t:ℝ=>C.h*(1-t)))
    have hB:ContDiff ℝ 1 (fun t:ℝ=>-(x:ℂ)+((C.h*(1-t):ℝ):ℂ)*Complex.I):=
      contDiff_const.add (hA.mul contDiff_const)
    exact (((C.chart.af.diff.contDiffOn (isOpen_S C.h)).restrict_scalars ℝ : ContDiffOn ℝ 1 C.P (S C.h))).comp
      hB.contDiffOn (measuredLeaf_maps C x)
  refine ⟨g,hφ,rfl,?_⟩
  obtain ⟨u,uc,uK,uOut,uY,uP,_⟩:=actual_canonical_ring_height_function hU hK hKU C
  have hMap:MapsTo g (Ioo (0:ℝ) 1) (U\K):=fun t ht=>C.chart.af.maps (measuredLeaf_maps C x ht)
  have hUeq':∀t∈Ioo (0:ℝ) 1,u (g t)=1-t:=by
    intro t ht
    unfold g measuredLeaf
    rw [uP _ (measuredLeaf_maps C x ht)]
    simp [C.chart.af.h_pos.ne',mul_div_cancel_left₀ _ C.chart.af.h_pos.ne']
  have h0:Tendsto (u∘g) (𝓝[>] 0) (𝓝 1):=by
    have h: Tendsto (fun t:ℝ=>1-t) (𝓝[>] 0) (𝓝 (1-0)):=((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact (hUeq' t ht).symm
  have h1:Tendsto (u∘g) (𝓝[<] 1) (𝓝 0):=by
    have h: Tendsto (fun t:ℝ=>1-t) (𝓝[<] 1) (𝓝 (1-1)):=((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
    exact (hUeq' t ht).symm
  have hNear0:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
  have hNear1:∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo 0 1:=Ioo_mem_nhdsLT one_pos
  have hOut:= (physical_outer_height_limit_iff hU hUc hKU uc uK uOut uY
    (hNear0.mono (fun t ht=>hMap ht))).1 h0
  have hIn:= (physical_inner_height_limit_iff hU hUc hKU uc uK uOut uY
    (hNear1.mono (fun t ht=>hMap ht))).1 h1
  have hOuter : ∀ᶠ t:ℝ in 𝓝[>] 0,6<‖J (g t)‖:=by
    let W:=J ⁻¹' {z:ℂ|6<‖z‖}
    have hW:IsOpen W:=(isOpen_lt continuous_const continuous_norm).preimage J.continuous
    have hSub:frontier U⊆W:=by
      rw [hUeq,←J.symm.image_frontier,frontier_ball _ (by norm_num:(8:ℝ)≠0)]
      rintro _ ⟨w,hw,rfl⟩
      change 6<‖J (J.symm w)‖
      rw [J.apply_symm_apply,mem_sphere_zero_iff_norm.1 hw]
      norm_num
    exact hOut (hW.mem_nhdsSet.mpr hSub)
  have hInner : ∀ᶠ t:ℝ in 𝓝[<] 1,‖J (g t)‖<4:=by
    let W:=J ⁻¹' ball (0:ℂ) 4
    have hW:IsOpen W:=isOpen_ball.preimage J.continuous
    have hSub:K⊆W:=by
      intro z hz
      obtain ⟨w,hw,rfl⟩:=hK4 hz
      change J (J.symm w)∈ball _ _
      rwa [J.apply_symm_apply]
    have hEv:∀ᶠ t:ℝ in 𝓝[<] 1,g t∈W:=hIn (hW.mem_nhdsSet.mpr hSub)
    exact hEv.mono (fun t ht=>mem_ball_zero_iff.1 ht)
  exact actual_leaf_crosses_round_image_subring hφ.continuousOn J hOuter hInner
end GeneralMultibrot.ActualGRRingLeafModulus
