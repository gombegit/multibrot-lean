/-
SPDX-License-Identifier: Apache-2.0
Actual uniform expansion on the entire degree-d Julia boundary at
centers with finite postcritical orbit in the filled interior. This
is the uniform moving-target strengthening of PrimitiveLiftShrink,
needed for extension of the internal Böttcher chart.
-/
module
public import GeneralMultibrot.PrimitiveLiftShrink
public import GeneralMultibrot.ActualMarkedPreimageIsolation

@[expose] public section

open Set Filter Topology Metric Function
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveLiftShrink GeneralMultibrot.ActualMarkedPreimageIsolation

namespace GeneralMultibrot.CenterUniformExpansion

noncomputable section

/-- True Julia boundary is fully invariant under the actual polynomial
iterate. This follows from full filled-set invariance and openness of
the holomorphic polynomial, not an assumed dynamical Julia topology. -/
theorem iterate_preimage_frontier {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) :
    (criticalIter d c)^[n] ⁻¹' frontier (filledJuliaSet d c)=frontier (filledJuliaSet d c) := by
  have hK : ∀ n : ℕ,(criticalIter d c)^[n] ⁻¹' filledJuliaSet d c=filledJuliaSet d c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      ext z
      rw [mem_preimage,iterate_succ_apply']
      change (criticalIter d c)^[n] z∈criticalIter d c ⁻¹' filledJuliaSet d c ↔ _
      rw [preimage_filledJuliaSet hd c,←mem_preimage,ih]
  rw [(iterate_isOpenMap hd c n).preimage_frontier_eq_frontier_preimage
    (iterate_holo d c n).continuous,hK n]

/-- Uniform degree-d expansion at all Julia points when the entire
finite positive postcritical orbit avoids the true Julia boundary.
Unlike fixed-target expansion, moving arbitrary Julia target
F^[n](y) is allowed throughout the proof. -/
theorem uniform_julia_expand {d : ℕ} (hd : 2≤d) (c : ℂ)
    (hFin : (range fun j=>criticalOrbit d c j).Finite)
    (hPO : ∀ j,1≤j→criticalOrbit d c j∈interior (filledJuliaSet d c))
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ y∈frontier (filledJuliaSet d c),
      ‖deriv ((criticalIter d c)^[n]) y‖⁻¹<δ := by
  let J := frontier (filledJuliaSet d c)
  have hK := isCompact_filledJuliaSet hd c
  have hJ : IsCompact J := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  let P := criticalOrbit d c '' Ici 1
  have hP : P.Finite := hFin.subset (image_subset_range _ _)
  have hJP : J⊆Pᶜ := by
    rintro y hy ⟨j,hj,rfl⟩
    exact hy.2 (hPO j hj)
  obtain ⟨R,hR,hR'⟩ := hJ.exists_thickening_subset_open hP.isClosed.isOpen_compl hJP
  have hAvoid (a : ℂ) (ha : a∈J) : ∀ j,1≤j→criticalOrbit d c j∉ball a R := by
    intro j hj hjR
    exact hR' (mem_thickening_iff.mpr ⟨a,ha,hjR⟩) ⟨j,hj,rfl⟩
  obtain ⟨B,hB⟩ := hJ.isBounded.exists_norm_le
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ν,hν,h1⟩ := extraction_of_frequently_atTop hcon
  push Not at h1
  choose y hy hyδ using h1
  let a := fun k=>(criticalIter d c)^[ν k] (y k)
  have haJ (k : ℕ) : a k∈J := by
    change y k∈(criticalIter d c)^[ν k] ⁻¹' J
    rw [show J=frontier (filledJuliaSet d c) from rfl,iterate_preimage_frontier hd c]
    exact hy k
  obtain ⟨y₀,hy₀,ψ,hψ,hlim⟩ := hJ.tendsto_subseq hy
  have key : ∀ k,ball (y k) (R*δ/4)⊆(criticalIter d c)^[ν k] ⁻¹' ball (a k) R := by
    intro k
    have hNo : ball (a k) R⊆(criticalValueSet d c (ν k))ᶜ := by
      intro w hw
      rw [mem_compl_iff,not_mem_criticalValueSet_iff]
      intro j hj _ he
      exact hAvoid (a k) (haJ k) j (by omega) (he ▸ hw)
    obtain ⟨G,hG,hEq,hGa⟩ := inverse_on_ball hd c (ν k) hR (rfl : (criticalIter d c)^[ν k] (y k)=a k) hNo
    have hder := branch_derivative hG hEq (mem_ball_self hR)
    rw [hGa] at hder
    have hNorm : ‖deriv G (a k)‖=‖deriv ((criticalIter d c)^[ν k]) (y k)‖⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left hder,norm_inv]
    have hinj : InjOn G (ball (a k) R) := by
      intro u hu v hv he
      rw [←hEq u hu,←hEq v hv,he]
    have hQ := GeneralMultibrot.KoebeQuarter.quarter' hR hG hinj
    rw [hGa,hNorm] at hQ
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hQ (ball_subset_ball (by have := hyδ k;gcongr) hz)
    rw [mem_preimage,hEq w hw]
    exact hw
  have hInt : ball y₀ (R*δ/8)⊆filledJuliaSet d c := by
    intro w hw
    apply filled_of_frequent_bounded hd (B:=B+R)
    have h3 : ∀ᶠ k in atTop,(criticalIter d c)^[ν (ψ k)] w∈ball (a (ψ k)) R := by
      filter_upwards [hlim.eventually (ball_mem_nhds y₀ (by positivity : 0<R*δ/8))] with k hk
      refine key _ ?_
      rw [mem_ball] at hw ⊢
      have h5 : dist (y (ψ k)) y₀<R*δ/8 := hk
      calc
        dist w (y (ψ k))≤dist w y₀+dist y₀ (y (ψ k)) := dist_triangle _ _ _
        _<R*δ/4 := by rw [dist_comm y₀];linarith
    have h4 : ∀ᶠ k in atTop,‖(criticalIter d c)^[ν (ψ k)] w‖≤B+R := by
      filter_upwards [h3] with k hk
      rw [mem_ball,dist_eq_norm] at hk
      linarith [norm_sub_norm_le ((criticalIter d c)^[ν (ψ k)] w) (a (ψ k)),hB _ (haJ (ψ k))]
    exact (hν.comp hψ).tendsto_atTop.frequently h4.frequently
  exact hy₀.2 (mem_interior.mpr ⟨_,hInt,isOpen_ball,mem_ball_self (by positivity)⟩)



end
end GeneralMultibrot.CenterUniformExpansion
