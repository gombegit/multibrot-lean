/- Continuous extension of the true ordinary exterior modulus by
one over the entire physical full compact continuum. -/
module
public import GeneralMultibrot.ActualExteriorInverseScale
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def ordinaryNorm (K:Set ℂ)(θ:ℂ→ℂ)(z:ℂ):ℝ:=by
  classical
  exact if z∈K then 1 else ‖θ z‖

theorem ordinaryNorm_ge_one {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(z:ℂ):
    1≤ordinaryNorm K θ z:=by
  by_cases h:z∈K
  · simp [ordinaryNorm,h]
  · rw [ordinaryNorm,if_neg h]
    exact (E.theta_maps h).le

theorem ordinaryNorm_continuous {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ):Continuous (ordinaryNorm K θ):=by
  refine continuous_iff_continuousAt.2 fun z=>?_
  by_cases hz:z∈K
  · rw [Metric.continuousAt_iff]
    intro e he
    obtain ⟨s,hs,hS⟩:=Metric.mem_nhds_iff.1 (E.near hz (show 1<1+e by linarith))
    refine ⟨s,hs,fun w hw=>?_⟩
    rw [show ordinaryNorm K θ z=1 from if_pos hz,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (ordinaryNorm_ge_one E w))]
    by_cases hwK:w∈K
    · rw [ordinaryNorm,if_pos hwK,sub_self];exact he
    · rw [ordinaryNorm,if_neg hwK]
      have H:=hS (show w∈ball z s from hw) hwK
      linarith
  · have ho:IsOpen Kᶜ:=hK.isClosed.isOpen_compl
    have hθ:=E.theta_diff.continuousOn.continuousAt (ho.mem_nhds hz)
    exact hθ.norm.congr (by
      filter_upwards [ho.mem_nhds hz] with w hw
      simp [ordinaryNorm,show w∉K from hw])

theorem ordinaryNorm_roundInside_eq {K:Set ℂ}{θ:ℂ→ℂ}{R:ℝ}(hR:1<R):
    roundInside K θ R={z|ordinaryNorm K θ z<R}:=by
  ext z;constructor
  · rintro (hz|⟨hz,h⟩)
    · simp [ordinaryNorm,hz,hR]
    · simp [ordinaryNorm,hz,h]
  · intro hz
    by_cases hk:z∈K
    · exact Or.inl hk
    · refine Or.inr ⟨hk,?_⟩
      simpa [ordinaryNorm,hk] using hz

theorem ordinaryNorm_closed_sublevel_bounded {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){p:ℂ}(hp:p∈K){R:ℝ}(hR:1≤R):
    IsBounded {z|ordinaryNorm K θ z≤R}:=by
  obtain ⟨r,hr⟩:=Metric.isBounded_iff_subset_closedBall p |>.mp hK.isBounded
  have hr0:0≤r:=dist_nonneg.trans (mem_closedBall.1 (hr hp))
  let s:=r+1
  have hs:0<s:=by dsimp [s];linarith
  have hKball:K⊆closedBall p s:=hr.trans (closedBall_subset_closedBall (by dsimp[s];linarith))
  refine Metric.isBounded_iff_subset_closedBall p |>.2 ⟨s*R,?_⟩
  intro z hz
  by_cases hk:z∈K
  · exact mem_closedBall.2 ((mem_closedBall.1 (hKball hk)).trans (le_mul_of_one_le_right hs.le hR))
  · have h:=actual_exterior_radius_upper hK E hs hKball (E.theta_maps hk)
    rw [E.right z hk] at h
    have hN:‖θ z‖≤R:=by simpa [ordinaryNorm,hk] using hz
    exact mem_closedBall.2 (h.trans (mul_le_mul_of_nonneg_left hN hs.le))

end GeneralMultibrot.ActualCircleEnergySeparation
