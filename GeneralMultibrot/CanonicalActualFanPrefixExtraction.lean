/-
Private general-degree Multibrot. Actual geometric extraction for the
fan prefix: a common fine-side low rectangle avoids a true coarse
marked ray without any physical LC; truncate the original proper
fine path inside it. The true fan-tip ray can be shortened so its
entire positive segment lies in the verified avoiding D, then
reversed at the actual bounded hit of the constructed marked hop.
-/
module
public import GeneralMultibrot.CanonicalActualFanAvoidingCuts
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- Whole common low rectangle avoids the specified true physical
mark ray and lies inside the chosen small ambient O. It suffices
that its compact marked interval excludes the ray's true ordinary
phase in the fine chart. No claim of boundary continuity. -/
theorem actual_low_rectangle_avoids_landed_trace {A O Y : Set ℂ}
    {ψ ξ P : ℂ→ℂ} {h : ℝ} (E : ExteriorPair A ψ ξ) (hA : IsCompact A)
    (hO : IsOpen O) (hAO : A⊆O) (hYA : Y⊆Aᶜ)
    (F : AF Y (𝓝ˢ A) P h) (R : ReflectedOrdinaryEnd ξ P h)
    {r : ℝ→ℂ} (hr : Continuous r) (hr0 : r 0∈A)
    (hrout : ∀ t∈Ioc 0 1,r t∈Aᶜ)
    {q : ℂ} (hq : ‖q‖=1) (hrPhase : Tendsto (ξ∘r) (𝓝[>] (0:ℝ)) (𝓝 q))
    {l u : ℝ} (hSide : ∀ x∈Icc l u,R.axisPhase x≠q) :
    ∃ τ>0,∀ z∈S h,z∈lowRect l u τ→P z∈(O\A)\(r '' Icc 0 1) := by
  obtain ⟨q',hq',hrPhase',hrUnique⟩ := actual_landed_arc_direction E hA hr hr0 hrout
  have hqq : q'=q := tendsto_nhds_unique hrPhase' hrPhase
  obtain ⟨ε,hε,hLow⟩ := F.low O (hO.mem_nhdsSet.mpr hAO)
  let C := closure (ξ '' (r '' Ioc (0:ℝ) 1))
  apply actual_uniform_low_rectangle
  intro x hx
  have hxC : R.axisPhase x∉C := fun he=>
    hSide x hx ((hrUnique _ he (R.axisPhase_norm x)).trans hqq)
  have hAway := (actual_reflected_general_phase R x).eventually
    (isClosed_closure.isOpen_compl.mem_nhds hxC)
  have hLowE : ∀ᶠ z in 𝓝[S h] (x:ℂ),z.im<ε :=
    ((continuous_im.tendsto (x:ℂ)).eventually (gt_mem_nhds (by simpa using hε))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hAway,hLowE,self_mem_nhdsWithin] with z hAway' hzε hz
  refine ⟨⟨hLow _ hz hzε,hYA (F.maps hz)⟩,?_⟩
  rintro ⟨t,ht,he⟩
  by_cases ht0 : t=0
  · rw [ht0] at he
    exact hYA (F.maps hz) (he ▸ hr0)
  · have ht' : t∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩
    have hIn : ξ (P z)∈C := subset_closure ⟨r t,⟨t,ht',rfl⟩,congrArg ξ he⟩
    exact hAway' hIn

/-- A true proper lower path can be shortened so every positive-time
point of its initial portion belongs to a prescribed common low
rectangle containing its exact lower endpoint in the interior of
the real interval. -/
theorem actual_truncate_lower_path_low_rect {h e : ℝ} {J L : Set ℝ}
    (α : ProperIdealPath h 0 e J L) {l u τ : ℝ} (hτ : 0<τ)
    (hx : (α.path 0).re∈Ioo l u) :
    ∃ t∈Ioo (0:I) 1,∀ s∈Ioc (0:I) t,α.path s∈lowRect l u τ := by
  let W : Set ℂ := {z|z.re∈Ioo l u∧z.im<τ}
  have hW : IsOpen W := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_Iio.preimage continuous_im)
  have hα0 : α.path 0∈W := ⟨hx,by rw [α.start.2];exact hτ⟩
  have hNd : α.path ⁻¹' W∈𝓝 (0:I) :=
    (α.path.continuous.isOpen_preimage W hW).mem_nhds hα0
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNd
  let δ := min ε 1/2
  have hδ : 0<δ := half_pos (lt_min hε one_pos)
  have hδ1 : δ<1 := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_right _ _)
  have hδε : δ<ε := (half_lt_self (lt_min hε one_pos)).trans_le (min_le_left _ _)
  let t : I := ⟨δ,hδ.le,hδ1.le⟩
  refine ⟨t,⟨hδ,hδ1⟩,?_⟩
  intro s hs
  have hBall' : s∈ball (0:I) ε := by
    change dist (s:ℝ) (0:ℝ)<ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg s.2.1]
    exact (show (s:ℝ)≤δ from hs.2).trans_lt hδε
  have hαs := hBall hBall'
  have hs1 : s<1 := hs.2.trans_lt hδ1
  exact ⟨⟨hαs.1.1.le,hαs.1.2.le⟩,(α.interior s ⟨hs.1,hs1⟩).1,hαs.2⟩

/-- Positive scaling retains the actual ordinary phase. -/
lemma actual_positive_scale_lower_nhds {s : ℝ} (hs : 0<s) :
    Tendsto (fun t:ℝ=>s*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun t:ℝ=>s*t) := continuous_const.mul continuous_id
    simpa using ((hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hs ht

/-- A short actual tip-ray parameterization for the checked hop. All
positive points up to parameter 1 lie inside the true coarse cap
domain, so the bounded hit-time theorem gives a reverseable tail
wholly avoiding the forbidden traces. Both fine and coarse phases
are retained exactly. -/
theorem actual_short_tip_ray_in_cap {K A D : Set ℂ} {φ θ ψ ξ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (E' : ExteriorPair A ψ ξ) (hKA : K⊆A)
    {r : ℝ→ℂ} (hr : Continuous r) (hrE : ∀ t>0,r t∈Aᶜ)
    {q Q : ℂ} (hFine : Tendsto (ξ∘r) (𝓝[>] (0:ℝ)) (𝓝 Q))
    (hCoarse : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 q))
    {δ : ℝ} (hδ : 0<δ) (hCap : φ '' (ball q δ\closedBall (0:ℂ) 1)⊆D) :
    ∃ s>0,∃ γ : ℝ→ℂ,ContinuousOn γ (Ioi 0)∧(∀ t>0,γ t∈exterior)∧
      Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 Q)∧
      Tendsto (θ∘ψ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q)∧
      (∀ t>0,ψ (γ t)=r (s*t))∧∀ t∈Ioc (0:ℝ) 1,r (s*t)∈D := by
  have hEv := hCoarse.eventually (ball_mem_nhds q hδ)
  obtain ⟨W,hW,hWE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEv
  obtain ⟨ε,hε,hεW⟩ := Metric.mem_nhds_iff.mp hW
  let s := ε/2
  have hs : 0<s := half_pos hε
  let γ : ℝ→ℂ := fun t=>ξ (r (s*t))
  have hPos : MapsTo (fun t:ℝ=>r (s*t)) (Ioi 0) Aᶜ := fun t ht=>hrE _ (mul_pos hs ht)
  have hc : ContinuousOn γ (Ioi 0) := E'.theta_diff.continuousOn.comp
    (hr.comp (continuous_const.mul continuous_id)).continuousOn hPos
  have hE : ∀ t>0,γ t∈exterior := fun t ht=>E'.theta_maps (hPos ht)
  have hFine' := hFine.comp (actual_positive_scale_lower_nhds hs)
  have he : ∀ t>0,ψ (γ t)=r (s*t) := fun t ht=>E'.right _ (hPos ht)
  have hCoarse' : Tendsto (θ∘ψ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    refine (hCoarse.comp (actual_positive_scale_lower_nhds hs)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change θ (r (s*t))=θ (ψ (γ t))
    rw [he t ht]
  refine ⟨s,hs,γ,hc,hE,hFine',hCoarse',he,?_⟩
  intro t ht
  have htpos : 0<s*t := mul_pos hs ht.1
  have hb : s*t∈ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos htpos]
    exact (mul_le_of_le_one_right hs.le ht.2).trans_lt (half_lt_self hε)
  have hθ : θ (r (s*t))∈ball q δ := hWE ⟨hεW hb,htpos⟩
  have hK : r (s*t)∈Kᶜ := fun hz=>hrE _ htpos (hKA hz)
  exact hCap ⟨θ (r (s*t)),⟨hθ,fun he=>not_le_of_gt (E.theta_maps hK) (mem_closedBall_zero_iff.mp he)⟩,
    E.right _ hK⟩

/-- Reverse the true shortened tip ray at the actual fine-hop
intersection. The entire before-end tail remains in the physical
avoiding D and has its true coarse ordinary phase at the tip. -/
theorem actual_reverse_tip_ray_tail {D : Set ℂ} {θ : ℂ→ℂ}
    {r : ℝ→ℂ} (hr : Continuous r) {s : ℝ} (hs : 0<s)
    (hD : ∀ t∈Ioc (0:ℝ) s,r t∈D)
    {q : ℂ} (hPhase : Tendsto (θ∘r) (𝓝[>] (0:ℝ)) (𝓝 q))
    {u : ℝ} (hu : u∈Ioc (0:ℝ) s) :
    ∃ ρ : Path (r u) (r 0),(∀ t:I,t<1→ρ t∈D)∧
      Tendsto (θ∘ρ.extend) (𝓝[<] (1:ℝ)) (𝓝 q) := by
  let f : I→ℂ := fun t=>r (u*(1-(t:ℝ)))
  let ρ : Path (r u) (r 0) := ⟨⟨f,hr.comp (by fun_prop)⟩,by simp [f],by simp [f]⟩
  have hT : Tendsto (fun t:ℝ=>u*(1-t)) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun t:ℝ=>u*(1-t)) := by fun_prop
      simpa using ((hc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hu.1 (sub_pos.mpr ht)
  refine ⟨ρ,?_,(hPhase.comp hT).congr' ?_⟩
  · intro t ht
    exact hD _ ⟨mul_pos hu.1 (sub_pos.mpr ht),
      (mul_le_of_le_one_right hu.1.le (sub_le_self _ t.2.1)).trans hu.2⟩
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 from one_pos)] with t ht
    change θ (r (u*(1-t)))=θ (ρ.extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rfl

end GeneralMultibrot.CanonicalFullContinuum
