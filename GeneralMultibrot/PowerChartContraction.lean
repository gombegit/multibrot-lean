module

public import GeneralMultibrot.CompactFiniteFiberShrink

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CompactFiniteFiberShrink
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualFilledPowerComponent

namespace GeneralMultibrot.PowerChartContraction

set_option maxHeartbeats 1000000

/-- Genuine power charts are open on the whole disk, including the
center over the critical value. A connected subset of the physical
component therefore lifts to a connected set of normalized coordinates. -/
theorem chart_preimage_connected {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hHi : InjOn H (ball 0 1))
    {W : Set ℂ} (hW : IsPreconnected W) (hWsub : W⊆H '' ball 0 1) :
    IsPreconnected (ball (0:ℂ) 1 ∩ H ⁻¹' W) := by
  let U := ball (0:ℂ) 1
  let F : U→ℂ := fun z=>H z
  have hFinj : Function.Injective F := fun x y h=>Subtype.ext (hHi x.property y.property h)
  have hFopen : IsOpenMap F := by
    intro V hV
    obtain ⟨V',hV',hVeq⟩ := isOpen_induced_iff.1 hV
    have hEq : F '' V = H '' (U∩V') := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        refine ⟨v,⟨v.property,?_⟩,rfl⟩
        change v ∈ (Subtype.val : U→ℂ) ⁻¹' V'
        rwa [hVeq]
      · rintro ⟨v,⟨hvU,hvV⟩,rfl⟩
        refine ⟨⟨v,hvU⟩,?_,rfl⟩
        rwa [← hVeq]
    rw [hEq]
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨z,hz,rfl⟩
    have hopen : IsOpen (U∩V') := isOpen_ball.inter hV'
    have hne := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hH hHi hz.1
    have hd := (hH.analyticAt (isOpen_ball.mem_nhds hz.1)).hasStrictDerivAt
    rw [← hd.map_nhds_eq hne]
    exact image_mem_map (hopen.mem_nhds hz)
  have hWr : W⊆range F := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := hWsub hz
    exact ⟨⟨v,hv⟩,rfl⟩
  have hpre := hW.preimage_of_isOpenMap hFinj hFopen hWr
  have hE : (Subtype.val : U→ℂ) '' (F ⁻¹' W)=U ∩ H ⁻¹' W := by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.property,hv⟩
    · rintro ⟨hz,hz'⟩; exact ⟨⟨z,hz⟩,hz',rfl⟩
  rw [← hE]
  exact hpre.image _ continuous_subtype_val.continuousOn

/-- Normalized coordinate derivative bound is linear in the previous
physical component diameter, rather than its fractional power. -/
theorem chart_inner_lipschitz {H : ℂ→ℂ} {q D : ℝ}
    (hq : 0<q) (hq1 : q≤1) (hD : 0≤D)
    (hH : DifferentiableOn ℂ H (ball 0 1))
    (hbound : ∀ u∈ball (0:ℂ) q,∀ v∈ball (0:ℂ) q,dist (H u) (H v)≤D) :
    ∀ x∈closedBall (0:ℂ) (q/2),∀ y∈closedBall (0:ℂ) (q/2),
      dist (H x) (H y)≤(4*D/q)*dist x y := by
  have hsub : closedBall (0:ℂ) (q/2)⊆ball 0 1 := closedBall_subset_ball (by linarith)
  have hDer : ∀ z∈closedBall (0:ℂ) (q/2),‖deriv H z‖≤4*D/q := by
    intro z hz
    have hz' := mem_closedBall.1 hz
    have hsmall : ball z (q/4)⊆ball 0 q := by
      intro w hw
      exact mem_ball.2 ((dist_triangle w z 0).trans_lt (by have := mem_ball.1 hw; linarith))
    have hmap : MapsTo H (ball z (q/4)) (closedBall (H z) D) :=
      fun w hw=>mem_closedBall.2 (hbound w (hsmall hw) z (mem_ball.2 (by linarith)))
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball
      (hH.mono (hsmall.trans (ball_subset_ball hq1))) hmap (by linarith)
    convert h using 1
    ring
  intro x hx y hy
  have h := (convex_closedBall (0:ℂ) (q/2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hH.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hDer hx hy
  simpa [dist_eq_norm,norm_sub_rev] using h

/-- Analytic inverse charts shrink by a fixed factor once the image
of a connected physical subset is uniformly small. The only
hypothesis on the previous physical size is a diameter bound for the
inner disk, and no regularity of the next preimage boundary is needed. -/
theorem compact_chart_contraction {d : ℕ} (hd : 2≤d) :
    ∃ η>0,∀ (k : ℕ),0<k → k≤d → ∀ {H : ℂ→ℂ}
      (hH : DifferentiableOn ℂ H (ball 0 1)) (hHi : InjOn H (ball 0 1))
      {D : ℝ},0≤D →
      (∀ u∈ball (0:ℂ) ((1/2:ℝ)^d),∀ v∈ball (0:ℂ) ((1/2:ℝ)^d),dist (H u) (H v)≤D) →
      ∀ {W : Set ℂ},IsPreconnected W → W⊆H '' ball 0 ((1/2:ℝ)^d/2) →
      (∀ u∈ball (0:ℂ) 1,∀ v∈ball (0:ℂ) 1,H u∈W → H v∈W → dist (u^k) (v^k)<η) →
      ∀ x∈W,∀ y∈W,dist x y≤D/2 := by
  let q : ℝ := (1/2:ℝ)^d
  have hq : 0<q := by dsimp [q]; positivity
  have hq1 : q≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨η,hη,hηbound⟩ := uniformly_small_power_images (d:=d) (r:=q/2) (q/8) (by positivity)
  refine ⟨η,hη,fun k hk hkd H hH hHi D hD hbound W hW hWsub himg x hx y hy=>?_⟩
  have hq2 : q/2<1 := by linarith
  have hWsub' : W⊆H '' ball 0 1 := hWsub.trans (image_mono (ball_subset_ball hq2.le))
  let S := ball (0:ℂ) 1 ∩ H ⁻¹' W
  have hS : IsPreconnected S := chart_preimage_connected hH hHi hW hWsub'
  have hSsub : S⊆closedBall 0 (q/2) := by
    intro u hu
    obtain ⟨v,hv,hvu⟩ := hWsub hu.2
    have hu' : u∈ball 0 1 := hu.1
    have he := hHi (ball_subset_ball hq2.le hv) hu' hvu
    rw [← he]
    exact ball_subset_closedBall hv
  obtain ⟨u,hu,rfl⟩ := hWsub' hx
  obtain ⟨v,hv,rfl⟩ := hWsub' hy
  have huS : u∈S := ⟨hu,hx⟩
  have hvS : v∈S := ⟨hv,hy⟩
  have hnear := hηbound k hk hkd S hSsub hS u huS v hvS
    (fun z hz=>himg z hz.1 u hu hz.2 hx)
  have hLip := chart_inner_lipschitz hq hq1 hD hH hbound u (hSsub huS) v (hSsub hvS)
  calc
    _≤(4*D/q)*dist u v := hLip
    _≤(4*D/q)*(q/8) := mul_le_mul_of_nonneg_left hnear.le (by positivity)
    _=D/2 := by field_simp; ring

end GeneralMultibrot.PowerChartContraction
