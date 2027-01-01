module

public import GeneralMultibrot.PowerChartContraction

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualFilledPowerComponent
open GeneralMultibrot.PowerChartContraction GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.ActualPullbackBlock

set_option maxHeartbeats 1500000

/-- Every small concentric physical preimage component through x
contains a true preimage of its center, by connected radial coordinates. -/
theorem small_component_meets_center {d n k : ℕ} {c a x : ℂ} {R r : ℝ}
    (hR : 0<R) (hr : 0<r) (hrR : r≤R) (hk : 0<k)
    {H : ℂ→ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hproj : ∀ z∈ball (0:ℂ) 1,orbitPoint d c (H z) n=a+(R:ℂ)*z^k)
    (hcomp : connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a R) x=H '' ball 0 1)
    (hx : orbitPoint d c x n∈ball a r) :
    H 0∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a r) x ∧
    orbitPoint d c (H 0) n=a := by
  have hxR := ball_subset_ball hrR hx
  have hxU : x∈H '' ball 0 1 := hcomp ▸ mem_connectedComponentIn hxR
  obtain ⟨u,hu,rfl⟩ := hxU
  have hu' := mem_ball_zero_iff.1 hu
  have hup : R*‖u‖^k<r := by
    rw [hproj u hu,mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,
      Real.norm_of_nonneg hR.le,norm_pow] at hx
    exact hx
  let S := H '' closedBall (0:ℂ) ‖u‖
  have hsub : closedBall (0:ℂ) ‖u‖⊆ball 0 1 := closedBall_subset_ball hu'
  have hS : IsPreconnected S := (convex_closedBall (0:ℂ) ‖u‖).isPreconnected.image _
    (hH.continuousOn.mono hsub)
  have hSsub : S⊆(fun z=>orbitPoint d c z n) ⁻¹' ball a r := by
    rintro _ ⟨v,hv,rfl⟩
    change orbitPoint d c (H v) n∈ball a r
    rw [hproj v (hsub hv),mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,
      Real.norm_of_nonneg hR.le,norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hv) _) hR.le).trans_lt hup
  have hxS : H u∈S := mem_image_of_mem _ (mem_closedBall_zero_iff.2 le_rfl)
  have h0S : H 0∈S := mem_image_of_mem _ (mem_closedBall_self (norm_nonneg _))
  refine ⟨hS.subset_connectedComponentIn hxS hSsub h0S,?_⟩
  rw [hproj 0 (mem_ball_self one_pos),zero_pow hk.ne',mul_zero,add_zero]

/-- Actual connected pullback W contracts by one half in n preceding
iterates whenever its image is sufficiently small and fits inside a
marked inner target. All inverse coordinates are derived from the
actual iterate; the previous diameter hypothesis covers the actual
connected components of the larger inner disk. -/
theorem actual_pullback_one_block {d : ℕ} (hd : 2≤d) :
    ∃ η>0,∀ {c a : ℂ} {R D : ℝ},0<R → 0≤D →
      ∀ n : ℕ,
      (∀ p : ℕ,0<p → orbitPoint d c 0 p≠0) →
      (ball a R\{a}⊆(criticalValueSet d c n)ᶜ) →
      (∀ x,orbitPoint d c x n∈ball a (R*(1/2:ℝ)^d) →
        ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R*(1/2:ℝ)^d)) x,
          dist x y≤D) →
      ∀ W : Set ℂ,IsPreconnected W →
      (∀ x∈W,orbitPoint d c x n∈ball a (R*((1/2:ℝ)^d/2)^d)) →
      (∀ x∈W,∀ y∈W,dist (orbitPoint d c x n) (orbitPoint d c y n)<R*η) →
      ∀ x∈W,∀ y∈W,dist x y≤D/2 := by
  obtain ⟨η,hη,hηprop⟩ := compact_chart_contraction hd
  refine ⟨η,hη,?_⟩
  intro c a R D hR hD n h0 havoid hDprop W hW hsmall hnear x hx y hy
  let q : ℝ := (1/2:ℝ)^d
  have hq : 0<q := by dsimp [q]; positivity
  have hq1 : q<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega : d≠0)
  have hq2 : q/2<1 := by linarith
  have hqR : R*(q/2)^d≤R := mul_le_of_le_one_right hR.le
    (pow_le_one₀ (by positivity) hq2.le)
  have hxR := ball_subset_ball hqR (hsmall x hx)
  obtain ⟨k,hk,hkd,H,hH,hHi,hproj,hcomp⟩ := actual_filled_power_component hd hR havoid h0 hxR
  have hWU : W⊆H '' ball 0 1 := by
    rw [← hcomp]
    exact hW.subset_connectedComponentIn hx (fun z hz=>ball_subset_ball hqR (hsmall z hz))
  have hWsub : W⊆H '' ball 0 (q/2) := by
    intro w hw
    obtain ⟨u,hu,huW⟩ := hWU hw
    have hh := hsmall w hw
    rw [← huW,hproj u hu,mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,
      Real.norm_of_nonneg hR.le,norm_pow] at hh
    have hpow : ‖u‖^k<(q/2)^d := lt_of_mul_lt_mul_left hh hR.le
    have huSmall : ‖u‖<q/2 := by
      by_contra! h
      have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ)≤q/2) h k
      have h2 := pow_le_pow_of_le_one (by positivity : (0:ℝ)≤q/2) hq2.le hkd
      exact not_lt_of_ge (h2.trans h1) hpow
    exact ⟨u,mem_ball_zero_iff.2 huSmall,huW⟩
  have hsmallH : ∀ u∈ball (0:ℂ) q,orbitPoint d c (H u) n∈ball a (R*q) := by
    intro u hu
    rw [hproj u (ball_subset_ball hq1.le hu),mem_ball_iff_norm,add_sub_cancel_left,
      norm_mul,norm_real,Real.norm_of_nonneg hR.le,norm_pow]
    have hu' := mem_ball_zero_iff.1 hu
    have hpow : ‖u‖^k≤‖u‖ := by
      calc
        ‖u‖^k ≤ ‖u‖^1 := pow_le_pow_of_le_one (norm_nonneg _) (hu'.le.trans hq1.le) (by omega)
        _=‖u‖ := pow_one _
    exact mul_lt_mul_of_pos_left (hpow.trans_lt hu') hR
  have hballH : ∀ u∈ball (0:ℂ) q,∀ v∈ball (0:ℂ) q,dist (H u) (H v)≤D := by
    intro u hu v hv
    let S := H '' ball (0:ℂ) q
    have hS : IsPreconnected S := (convex_ball (0:ℂ) q).isPreconnected.image _
      (hH.continuousOn.mono (ball_subset_ball hq1.le))
    have hs : S⊆(fun z=>orbitPoint d c z n) ⁻¹' ball a (R*q) := by
      rintro _ ⟨z,hz,rfl⟩
      exact hsmallH z hz
    exact hDprop (H u) (hsmallH u hu) (H v)
      (hS.subset_connectedComponentIn (mem_image_of_mem _ hu) hs (mem_image_of_mem _ hv))
  have himg : ∀ u∈ball (0:ℂ) 1,∀ v∈ball (0:ℂ) 1,H u∈W → H v∈W → dist (u^k) (v^k)<η := by
    intro u hu v hv huW hvW
    have hh := hnear (H u) huW (H v) hvW
    rw [hproj u hu,hproj v hv,dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,
      norm_mul,norm_real,Real.norm_of_nonneg hR.le] at hh
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left hh hR.le
  exact hηprop k hk hkd hH hHi hD hballH hW hWsub himg x hx y hy

end GeneralMultibrot.ActualPullbackBlock
