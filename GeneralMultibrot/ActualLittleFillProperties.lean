/-
All geometric hypotheses for the physical annular separator of an
old genuine critical little fill and a larger full return target.
Nontriviality includes the superattracting-center case, established
from the actual polynomial secant at zero.
-/
module
public import GeneralMultibrot.ActualLittleFillEquality
public import GeneralMultibrot.ActualPreimageFullness
public import GeneralMultibrot.LittleCycleFullness
public import GeneralMultibrot.RepellingRayStability
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.RepellingRayStability
namespace GeneralMultibrot.ActualLittleFillProperties
set_option maxHeartbeats 1000000

/-- A true trapped critical little fill is nontrivial. If the first
return of zero is zero, an entire small attracting disk is trapped by
the exact secant multiplier, rather than only a formal periodic orbit. -/
theorem actual_little_fill_nontrivial {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L : LittleReturn d c n) (h0 : (0:ℂ)∈littleFill L) :
    (littleFill L).Nontrivial := by
  let F := (criticalIter d c)^[n]
  by_cases hF0 : F 0=0
  · have hμ0 : cycleMultiplier d c 0 n=0 :=
      (cycleMultiplier_eq_zero_iff hd c 0 n).2 ⟨0,hn,by simp [orbitPoint]⟩
    let O : Set ℂ := {z | ‖secant d c z 0 n‖<1}
    have hCon : Continuous (fun z : ℂ=>secant d c z 0 n) :=
      (continuous_secant_joint d n).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hOo : IsOpen O := isOpen_lt hCon.norm continuous_const
    have h0O : (0:ℂ)∈O := by
      change ‖secant d c 0 0 n‖<1
      rw [secant_diagonal,hμ0,norm_zero]
      exact zero_lt_one
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp
      ((L.Uopen.inter hOo).mem_nhds ⟨littleFill_subset_U L h0,h0O⟩)
    have hMap : MapsTo F (ball (0:ℂ) r) (ball 0 r) := by
      intro z hz
      have hS : ‖secant d c z 0 n‖<1 := (hrU hz).2
      have hsec := secant_sub_identity d c z 0 n
      change F z-F 0=(z-0)*secant d c z 0 n at hsec
      rw [hF0,sub_zero,sub_zero] at hsec
      rw [mem_ball_zero_iff,hsec,norm_mul]
      have hzn : ‖z‖<r := mem_ball_zero_iff.mp hz
      exact (mul_le_of_le_one_right (norm_nonneg _) hS.le).trans_lt hzn
    have hBallK : ball (0:ℂ) r⊆littleFill L := by
      intro z hz j
      exact (hrU ((hMap.iterate j) hz)).1
    let w : ℂ := ((r/2:ℝ):ℂ)
    have hwB : w∈ball (0:ℂ) r := by
      rw [mem_ball_zero_iff]
      dsimp [w]
      rw [Complex.norm_real,Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hwne : (0:ℂ)≠w := by
      dsimp [w]
      exact_mod_cast (show (0:ℝ)≠r/2 from (half_pos hr).ne)
    exact ⟨0,h0,w,hBallK hwB,hwne⟩
  · exact ⟨F 0,littleFill_return_invariant L h0,0,h0,hF0⟩

/-- Actual old critical little filled set compact, connected, full,
and nontrivial, with no global local connectivity assumption. -/
theorem actual_little_fill_geometry {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVb : Bornology.IsBounded L.V) (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L) :
    IsCompact (littleFill L) ∧ IsPreconnected (littleFill L) ∧
      IsPreconnected (littleFill L)ᶜ ∧ (littleFill L).Nontrivial := by
  have hUf : IsPreconnected L.Uᶜ := by
    rw [hU]; exact actual_return_source_full hd L.Vopen hVb hVf
  exact ⟨littleFill_isCompact L,(actual_littleFill_connected hd hn L hU hVb hVf hSkip h0).isPreconnected,
    littleFill_full_of_source_full hd L hUf,actual_little_fill_nontrivial hd hn L h0⟩

/-- Every nonempty actual bounded full target domain is simply
connected, from the filled-hull characterization. -/
theorem actual_full_target_simplyConnected {V : Set ℂ}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVb : Bornology.IsBounded V)
    (hVf : IsPreconnected Vᶜ) (hVne : V.Nonempty) : IsSimplyConnected V := by
  have hFill : TauCeti.filledHull V=V :=
    TauCeti.filledHull_eq_self hVf (unbounded_compl_of_bounded hVb)
  exact TauCeti.isSimplyConnected_of_filledHull_subset hVo ⟨hVne,hVc⟩ hFill.le

end GeneralMultibrot.ActualLittleFillProperties
