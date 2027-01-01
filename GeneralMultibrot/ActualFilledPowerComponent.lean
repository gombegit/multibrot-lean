module

public import GeneralMultibrot.ActualPuncturedPowerCover
public import GeneralMultibrot.UniformBoundedReturnShrinking

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPuncturedPowerCover GeneralMultibrot.AnalyticPowerFill
open GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.ActualFilledPowerComponent

set_option maxHeartbeats 1000000

/-- The image of a genuine filled power chart is a whole connected
component of the physical preimage disk. Closedness relative to the
target preimage is derived using compact smaller concentric disks
and exact powers; no global boundary extension is postulated. -/
theorem power_chart_image_component {d n k : ℕ} (hk : 0<k) {c a : ℂ}
    {R : ℝ} (hR : 0<R) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hHi : InjOn H (ball 0 1))
    (hproj : ∀ z ∈ ball (0:ℂ) 1,orbitPoint d c (H z) n=a+(R:ℂ)*z^k)
    {x : ℂ} (hx : x ∈ H '' ball (0:ℂ) 1) :
    connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a R) x=H '' ball (0:ℂ) 1 := by
  let U := H '' ball (0:ℂ) 1
  let V := (fun z=>orbitPoint d c z n) ⁻¹' ball a R
  have hUV : U ⊆ V := by
    rintro _ ⟨w,hw,rfl⟩
    change orbitPoint d c (H w) n ∈ ball a R
    rw [hproj w hw,mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le,norm_pow]
    have hw' := mem_ball_zero_iff.1 hw
    simpa using mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) hw' hk.ne') hR
  have hUopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨w,hw,rfl⟩
    have hder := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hH hHi hw
    have hs := (hH.analyticAt (isOpen_ball.mem_nhds hw)).hasStrictDerivAt
    rw [← hs.map_nhds_eq hder]
    exact image_mem_map (isOpen_ball.mem_nhds hw)
  have hclose : closure U∩V ⊆ U := by
    rintro y ⟨hy,hV⟩
    have hv : ‖orbitPoint d c y n-a‖<R := mem_ball_iff_norm.1 hV
    have hev : ∀ᶠ s : ℝ in 𝓝[<] 1,0<s ∧ ‖orbitPoint d c y n-a‖<R*s^k := by
      have hc : Continuous (fun s : ℝ=>R*s^k) := by fun_prop
      have hsmall : ∀ᶠ s : ℝ in 𝓝 1,‖orbitPoint d c y n-a‖<R*s^k :=
        hc.continuousAt.eventually (lt_mem_nhds (by simpa using hv))
      exact ((lt_mem_nhds (by norm_num : (0:ℝ)<1)).and hsmall).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hs1,hs0,hs⟩ := ((show ∀ᶠ s : ℝ in 𝓝[<] 1,s<1 from self_mem_nhdsWithin).and hev).exists
    let W : Set ℂ := {z | ‖orbitPoint d c z n-a‖<R*s^k}
    have hF : Continuous (fun z : ℂ=>orbitPoint d c z n) :=
      (continuous_orbitPoint_joint d n).comp (continuous_const.prodMk continuous_id)
    have hW : IsOpen W := isOpen_lt (hF.sub continuous_const).norm continuous_const
    have hyW : y ∈ W := hs
    let K := H '' closedBall (0:ℂ) s
    have hK : IsCompact K := (isCompact_closedBall 0 s).image_of_continuousOn
      (hH.continuousOn.mono (closedBall_subset_ball hs1))
    have hUK : U∩W ⊆ K := by
      rintro _ ⟨⟨w,hw,rfl⟩,hwW⟩
      refine ⟨w,mem_closedBall_zero_iff.2 ?_,rfl⟩
      change ‖orbitPoint d c (H w) n-a‖<R*s^k at hwW
      rw [hproj w hw,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le,norm_pow] at hwW
      have he := lt_of_mul_lt_mul_left hwW hR.le
      by_contra! hn
      exact not_lt_of_ge (pow_le_pow_left₀ hs0.le hn.le _) he
    have hyK : y ∈ closure K := by
      rw [mem_closure_iff_nhds] at hy ⊢
      intro S hS
      obtain ⟨z,hz,hzU⟩ := hy (S∩W) (inter_mem hS (hW.mem_nhds hyW))
      exact ⟨z,hz.1,hUK ⟨hzU,hz.2⟩⟩
    rw [hK.isClosed.closure_eq] at hyK
    exact image_mono (closedBall_subset_ball hs1) hyK
  have hxV : x ∈ V := hUV hx
  have hconn : IsPreconnected U := (convex_ball (0:ℂ) 1).isPreconnected.image _ hH.continuousOn
  apply subset_antisymm
  · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUopen
      ⟨x,mem_connectedComponentIn hxV,hx⟩
    exact (inter_subset_inter_right _ (connectedComponentIn_subset V x)).trans hclose
  · exact hconn.subset_connectedComponentIn hx hUV

/-- Every connected component of the true preimage of a disk containing
at most its center as a critical value is an actual full power chart.
This includes the original physical roots above the central value. -/
theorem actual_filled_power_component {d n : ℕ} (hd : 2 ≤ d) {c a x : ℂ}
    {R : ℝ} (hR : 0<R) (havoid : ball a R \ {a} ⊆ (criticalValueSet d c n)ᶜ)
    (h0 : ∀ p : ℕ,0<p  →  orbitPoint d c 0 p≠0)
    (hx : orbitPoint d c x n ∈ ball a R) :
    ∃ k : ℕ,0<k ∧ k ≤ d ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      InjOn H (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1,orbitPoint d c (H z) n=a+(R:ℂ)*z^k) ∧
      connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a R) x=H '' ball (0:ℂ) 1 := by
  let V := (fun z=>orbitPoint d c z n) ⁻¹' ball a R
  have hVopen : IsOpen V := isOpen_ball.preimage
    ((continuous_orbitPoint_joint d n).comp (continuous_const.prodMk continuous_id))
  obtain ⟨ρ,hρ,hρB⟩ := Metric.isOpen_iff.1 hVopen x hx
  obtain ⟨y,hy,hyne⟩ : ∃ y ∈ ball x ρ,orbitPoint d c y n≠a := by
    by_contra! h
    have hf := finite_actual_iterate_fiber hd c a n
    exact not_isOpen_singleton x (isOpen_singleton_of_finite_mem_nhds _
      (mem_of_superset (ball_mem_nhds x hρ) (fun y hy=>h y hy)) hf)
  have hyV : y ∈ V := hρB hy
  have hyX : y ∈ connectedComponentIn V x :=
    (convex_ball x ρ).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ) hρB hy
  obtain ⟨k,hk,h,hcont,hinj,heq,hyimage⟩ := actual_punctured_chart_at hd hR havoid ⟨hyV,hyne⟩
  obtain ⟨H,hHol,hHi,hHh,hproj,hkd⟩ := fill_actual_punctured_power hd hk hR hcont hinj heq havoid h0
  obtain ⟨t,ht,hty⟩ := hyimage
  have hy' : y ∈ H '' ball (0:ℂ) 1 := ⟨t,ht.1,(hHh ht).trans hty⟩
  have hcEq := power_chart_image_component hk hR hHol hHi hproj hy'
  exact ⟨k,hk,hkd,H,hHol,hHi,hproj,(connectedComponentIn_eq hyX).trans hcEq⟩

end GeneralMultibrot.ActualFilledPowerComponent
