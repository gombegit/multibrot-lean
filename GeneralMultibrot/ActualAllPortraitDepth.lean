/- Private GeneralMultibrot research development.
Actual all-portrait ray lift radius from one established access. The
degree-d exponent and exact depth shift are retained.
-/
module
public import GeneralMultibrot.ActualBasedRayTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualBasedRayTransfer
namespace GeneralMultibrot.ActualAllPortraitDepth

theorem depthPoint_angle_int {d : ℕ} (hd : 2≤d) (c : ℂ) (τ θ θ' : ℝ)
    (h : ∃ j : ℤ,θ'=θ+j) :
    dynamicalDepthPoint d hd c θ τ=dynamicalDepthPoint d hd c θ' τ := by
  have he : stripExp ((d:ℝ)^(-τ),θ)=stripExp ((d:ℝ)^(-τ),θ') :=
    (stripExp_fibers _ _ _ _).2 ⟨rfl,h⟩
  unfold dynamicalDepthPoint logRay
  exact congrArg (GeneralMultibrot.ActualDynamicalBoettcher.globalChi d hd c) he

/-- One actual based ray lift controls all members of its marked orbit.
Only the one-ray bound and the exact cyclic phase identification are
assumed; all inverse branches, lift transport and radius estimates are
proved. The additive loss in normalized depth is at most n, regardless
of the degree d or multiplier. -/
theorem actual_all_portrait_depth_radius {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {P : Fin n → ℂ → ℂ} {θ : Fin n → ℝ}
    (hP : ∀ j,Univ (centerMarks d c)ᶜ (P j))
    (j₀ : Fin n) (s b : ℝ) (hb : b≤1)
    (hrot : ∀ j : Fin n,∃ m : ℕ,m<n ∧ (criticalIter d c)^[m] (P j 0)=P j₀ 0 ∧
      ∃ k : ℤ,θ j₀=(d:ℝ)^m*θ j+k)
    (hland : ∀ j : Fin n,Tendsto (dynamicalDepthPoint d hd c (θ j)) atTop (𝓝 (P j 0)))
    {L : ℝ → ℂ} (hLc : ContinuousOn L (Ici s)) (hL0 : Tendsto L atTop (𝓝 0))
    (hL : ∀ t∈Ici s,‖L t‖<b ∧ P j₀ (L t)=dynamicalDepthPoint d hd c (θ j₀) t) :
    ∀ j : Fin n,∀ t : ℝ,s+n≤t →∃ u : ℂ,‖u‖<b ∧ P j u=dynamicalDepthPoint d hd c (θ j) t := by
  intro j t ht
  obtain ⟨m,hm,hbase,hangle⟩ := hrot j
  have hL' : ∀ u∈Ici s,L u∈ball (0:ℂ) 1 ∧ P j₀ (L u)=dynamicalDepthPoint d hd c ((d:ℝ)^m*θ j) u := by
    intro u hu
    obtain ⟨hLu,hEq⟩ := hL u hu
    refine ⟨mem_ball_zero_iff.mpr (hLu.trans_le hb),?_⟩
    rw [hEq,depthPoint_angle_int hd c u ((d:ℝ)^m*θ j) (θ j₀) hangle]
  have hland' : Tendsto (fun u : ℝ=>dynamicalDepthPoint d hd c (θ j) (u+(m:ℝ))) atTop (𝓝 (P j 0)) :=
    (hland j).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨R,hR,hR0,hRm,hRe⟩ := actual_based_ray_transfer hd hc m (hP j) (hP j₀) hbase
    (θ j) s hLc hL0 hL' hland'
  have hm' : (m:ℝ)<n := by exact_mod_cast hm
  have hts : t-(m:ℝ)∈Ici s := by change s≤t-(m:ℝ); linarith
  refine ⟨R (L (t-m)),(hRm _ (hL' _ hts).1).2.trans_lt ((hL _ hts).1),?_⟩
  rw [hRe _ hts,sub_add_cancel]

end GeneralMultibrot.ActualAllPortraitDepth
