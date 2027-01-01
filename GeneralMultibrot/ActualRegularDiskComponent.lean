module

public import GeneralMultibrot.ActualFilledPowerComponent

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFilledPowerComponent

namespace GeneralMultibrot.ActualRegularDiskComponent

set_option maxHeartbeats 1500000

/-- A regular disk avoids every actual iterate-critical value. For
any point over its inner half disk, the outer disk inverse with a
true center anchor contains that point, and its image is the entire
connected preimage component. No critical nonrecurrence premise. -/
theorem actual_regular_disk_component {d n : ℕ} (hd : 2≤d) {c a x : ℂ}
    {R : ℝ} (hR : 0<R) (havoid : ball a R⊆(criticalValueSet d c n)ᶜ)
    (hx : orbitPoint d c x n∈ball a (R/2)) :
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G (ball a R) ∧
      (∀ w∈ball a R,orbitPoint d c (G w) n=w) ∧
      G (orbitPoint d c x n)=x ∧
      connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a R) x=G '' ball a R := by
  let b := orbitPoint d c x n
  have hb : dist b a<R/2 := mem_ball.1 hx
  have hsub : ball b (R/2)⊆ball a R := by
    intro z hz
    exact mem_ball.2 ((dist_triangle z b a).trans_lt (by have := mem_ball.1 hz; linarith))
  have haB : a∈ball b (R/2) := mem_ball.2 (by rwa [dist_comm])
  obtain ⟨F,hF,hFeq,hFb⟩ := inverse_on_ball hd c n (half_pos hR) (a:=b) (z:=x) rfl (hsub.trans havoid)
  obtain ⟨G,hG,hGeq,hGa⟩ := inverse_on_ball hd c n hR (hFeq a haB) havoid
  have hFG : EqOn F G (ball b (R/2)) := by
    apply moving_iterate_roots_eqOn (by omega : 0<d) n (convex_ball b (R/2)).isPreconnected
      (c:=fun _=>c) (g:=id) (r:=F) (r':=G) continuousOn_const
      hF.continuousOn (hG.continuousOn.mono hsub) hFeq
      (fun w hw=>hGeq w (hsub hw)) (fun w hw=>havoid (hsub hw))
      (y:=a) haB hGa.symm
  have hGb : G b=x := (hFG (mem_ball_self (half_pos hR))).symm.trans hFb
  let H := fun z : ℂ=>G (a+(R:ℂ)*z)
  have hAff : MapsTo (fun z : ℂ=>a+(R:ℂ)*z) (ball 0 1) (ball a R) := by
    intro z hz
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hR
  have hH : DifferentiableOn ℂ H (ball 0 1) := hG.comp (by fun_prop) hAff
  have hGi : InjOn G (ball a R) := by
    intro u hu v hv huv
    rw [← hGeq u hu,← hGeq v hv,huv]
  have hHi : InjOn H (ball 0 1) := by
    intro u hu v hv huv
    have hh := hGi (hAff hu) (hAff hv) huv
    exact mul_left_cancel₀ (by exact_mod_cast hR.ne') (add_left_cancel hh)
  have hproj : ∀ z∈ball (0:ℂ) 1,orbitPoint d c (H z) n=a+(R:ℂ)*z^1 := by
    intro z hz
    simpa [H,orbitPoint] using hGeq _ (hAff hz)
  have hImages : H '' ball 0 1=G '' ball a R := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨a+(R:ℂ)*u,hAff hu,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      let u := (w-a)/(R:ℂ)
      have hu : u∈ball (0:ℂ) 1 := by
        apply mem_ball_zero_iff.2
        dsimp [u]
        rw [norm_div,norm_real,Real.norm_of_nonneg hR.le,div_lt_one hR]
        exact mem_ball_iff_norm.1 hw
      refine ⟨u,hu,?_⟩
      unfold H u
      congr 1
      have hRc : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
      field_simp [hRc] <;> ring
  have hxH : x∈H '' ball 0 1 := by
    rw [hImages]
    exact ⟨b,ball_subset_ball (by linarith : R/2≤R) hx,hGb⟩
  have hcomp := power_chart_image_component (k:=1) Nat.one_pos hR hH hHi hproj hxH
  rw [hImages] at hcomp
  exact ⟨G,hG,hGeq,hGb,hcomp⟩

end GeneralMultibrot.ActualRegularDiskComponent
