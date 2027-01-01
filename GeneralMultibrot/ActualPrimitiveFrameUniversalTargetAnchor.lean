/- General nondegenerate target anchor, including the model center.
The scale cannot collapse if the actual target fills retain any uniformly
separated point (not necessarily the critical value). -/
module
public import GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
public import GeneralMultibrot.ActualCriticalPairPuzzleItinerary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
set_option maxHeartbeats 2400000

/-- Universal nontriviality of all connected unicritical fills,
including the model center, with one absolute separated anchor. -/
theorem actual_model_uniform_filled_anchor {d:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d):
    ∃v∈filledJuliaSet d a,(1/4:ℝ)≤‖v‖:=by
  by_cases h:(1/4:ℝ)≤‖a‖
  · refine ⟨a,?_,h⟩
    simpa only[criticalOrbit_one_of_pos (by omega:d>0)] using criticalOrbit_in_filled_of_connected hd ha 1
  · have hT:MapsTo (criticalIter d a) (closedBall (0:ℂ) (1/2)) (closedBall (0:ℂ) (1/2)):=by
      intro z hz
      rw[mem_closedBall_zero_iff,criticalIter]
      calc
        ‖z^d+a‖≤‖z‖^d+‖a‖:=by simpa only[norm_pow] using norm_add_le (z^d) a
        _≤(1/2:ℝ)^d+‖a‖:=add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz) _) _
        _≤1/2:=by
          have he:(1/2:ℝ)^d≤(1/2:ℝ)^2:=by
            rw[show d=2+(d-2) by omega,pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
          norm_num at he
          linarith
    have hFill:closedBall (0:ℂ) (1/2)⊆filledJuliaSet d a:=by
      intro z hz
      change Bornology.IsBounded (range fun n:ℕ=>(criticalIter d a)^[n] z)
      apply isBounded_iff_forall_norm_le.2
      refine ⟨1/2,?_⟩
      rintro w ⟨n,rfl⟩
      exact mem_closedBall_zero_iff.1 (hT.iterate n hz)
    exact ⟨(1/2:ℂ),hFill (by norm_num[mem_closedBall_zero_iff]),by norm_num⟩

theorem actual_frame_QC_compact_from_core_two_anchors
    {ι:Type*}(l:Ultrafilter ι){d:ℕ}(hd:2≤d){a:ι→ℂ}
    (ha:∀j,a j∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ)(hTarget:∀ᶠ j in l,∃v∈filledJuliaSet d (a j),δ≤‖v‖)
    {M:ℝ}(hM:∀j,‖a j‖≤M)
    {K:ι→Set ℂ}{J:ι→ℂ≃ₜℂ}{Δ:ℝ}
    (hJ:∀j,IsQCGeometric (J j) Δ)(hJ0:∀j,J j 0=0)
    (hMap:∀j,J j ''K j=filledJuliaSet d (a j))
    {b C:ℝ}(hb:0<b)(hBound:∀j,K j⊆closedBall (0:ℂ) C)
    (hLarge:∀j,∃x∈K j,b≤‖x‖):
    ∃J₀:ℂ≃ₜℂ,IsQCGeometric J₀ Δ∧J₀ 0=0∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (J₀ z)))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (J₀.symm z))):=by
  classical
  choose x hxK hxLower using hLarge
  have hxUpper:∀j,‖x j‖≤C:=fun j=>mem_closedBall_zero_iff.1 (hBound j (hxK j))
  have hx:∀j,x j≠0:=fun j=>norm_ne_zero_iff.1 (ne_of_gt (hb.trans_le (hxLower j)))
  let y(j:ι):ℂ:=J j (x j)
  have hy:∀j,y j≠0:=fun j hz=>hx j ((J j).injective (hz.trans (hJ0 j).symm))
  have hyK(j:ι):y j∈filledJuliaSet d (a j):=hMap j ▸ mem_image_of_mem _ (hxK j)
  have hyUpper:∀j,‖y j‖≤1+M:=fun j=>
    (mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall hd _ (hyK j))).trans
      (add_le_add_right (hM j) 1)
  obtain ⟨x₀,hX,hXUpper⟩:=exists_lim (𝒰:=l) (u:=x) (Eventually.of_forall hxUpper)
  obtain ⟨y₀,hY,hYUpper⟩:=exists_lim (𝒰:=l) (u:=y) (Eventually.of_forall hyUpper)
  have hx₀b:b≤‖x₀‖:=ge_of_tendsto' hX.norm hxLower
  have hx₀:x₀≠0:=norm_ne_zero_iff.1 (ne_of_gt (hb.trans_le hx₀b))
  let D(j:ι):ℂ→ℂ:=fun z=>(y j)⁻¹*J j (x j*z)
  have hD(j:ι):IsQCGeometric (D j) Δ:=by
    have he:=isQCGeometric_affine_comp (isQCGeometric_comp_affine (hJ j) (hx j) 0)
      (d:=0) (inv_ne_zero (hy j))
    convert he using 1
    funext z
    simp [D,affineMap,Function.comp_apply]
  have hD0(j:ι):D j 0=0:=by simp[D,hJ0]
  have hD1(j:ι):D j 1=1:=by
    change (y j)⁻¹*J j (x j*1)=1
    rw[mul_one]
    exact inv_mul_cancel₀ (hy j)
  let R:ℝ:=max 1 (C/b)
  have hR1:1≤R:=le_max_left _ _
  have hR0:0≤R:=zero_le_one.trans hR1
  have hRoom0:(0:ℂ)∈closedBall 0 R:=mem_closedBall_self hR0
  have hRoom1:(1:ℂ)∈closedBall 0 R:=by rw[mem_closedBall_zero_iff,norm_one];exact hR1
  obtain ⟨Q,hQ⟩:=exists_uniform_image_bound hD (isCompact_closedBall _ _) hRoom0 hRoom1 zero_ne_one
    (M:=1) (fun j=>by rw[hD0,hD1,dist_zero_left,norm_one])
  have hScale:∀ᶠ j in l,δ≤Q*‖y j‖:=by
    filter_upwards[hTarget] with j hj
    obtain ⟨v,hv,hvL⟩:=hj
    obtain ⟨w,hw,he⟩:=(hMap j).symm ▸ hv
    have hwb:‖w‖≤C:=mem_closedBall_zero_iff.1 (hBound j hw)
    have hW: w/(x j)∈closedBall (0:ℂ) R:=by
      rw[mem_closedBall_zero_iff,norm_div]
      exact (div_le_div₀ ((norm_nonneg _).trans hwb) hwb hb (hxLower j)).trans (le_max_right _ _)
    have hQw:=hQ j 0 hRoom0 (w/(x j)) hW
    rw[hD0,dist_zero_left] at hQw
    have hDe:D j (w/x j)=(y j)⁻¹*v:=by
      dsimp[D]
      rw[show x j*(w/x j)=w by field_simp[hx j],he]
    rw[hDe,norm_mul,norm_inv] at hQw
    have hYn:0<‖y j‖:=norm_pos_iff.2 (hy j)
    apply (inv_mul_le_iff₀ hYn).1 at hQw
    exact hvL.trans (hQw.trans_eq (by ring))
  have hy₀:y₀≠0:=by
    intro he
    have hB:=ge_of_tendsto (hY.norm.const_mul Q) hScale
    rw[he,norm_zero,mul_zero] at hB
    exact (not_le_of_gt hδ) hB
  obtain ⟨J₀,hJ₀,hJ00,hMark,hLim,hLimI⟩:=actual_moving_anchors_QC_ultrafilter l hJ hJ0 x y hx hy
    (fun _=>rfl) hx₀ hy₀ hX hY
  exact ⟨J₀,hJ₀,hJ00,hLim,hLimI⟩

end GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
