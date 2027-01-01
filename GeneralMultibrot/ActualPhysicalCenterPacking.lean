/- Quantitative Euclidean packing of actual separated centers;
disjoint physical balls and true Lebesgue area, with relative scale. -/
module
public import GeneralMultibrot.ActualPhaseAFixedAnchorGap
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_separated_center_packing {l:ℕ}{p:ℂ}{s r:ℝ}
    (hs:0≤s)(hr:0<r)(x:Fin l→ℂ)
    (hB:∀i,dist (x i) p≤s)(hSep:∀i j,i≠j → 2*r≤dist (x i) (x j)):
    (l:ℝ)*r^2≤(s+r)^2:=by
  let B:=fun i:Fin l=>ball (x i) r
  have hDis:Pairwise (Disjoint on B):=by
    intro i j hij
    rw [Function.onFun,disjoint_left]
    intro z hz hw
    have hT:=dist_triangle (x i) z (x j)
    rw [dist_comm (x i) z] at hT
    have hi:dist z (x i)<r:=mem_ball.1 hz
    have hj:dist z (x j)<r:=mem_ball.1 hw
    linarith [hSep i j hij]
  have hInc:(⋃i,B i)⊆ball p (s+r):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    have H:=dist_triangle z (x i) p
    have hi':dist z (x i)<r:=mem_ball.1 hi
    exact mem_ball.2 (by linarith [hB i])
  have hMeasure:=measure_mono (μ:=(volume:Measure ℂ)) hInc
  rw [measure_iUnion hDis (fun _=>measurableSet_ball),tsum_fintype] at hMeasure
  have hπ:(↑NNReal.pi:ℝ≥0∞)=ENNReal.ofReal π:=by rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi]
  have hEq:∀i,volume (B i)=ENNReal.ofReal π*(ENNReal.ofReal r)^2:=by
    intro i;rw [Complex.volume_ball,hπ,mul_comm]
  rw [show volume (ball p (s+r))=ENNReal.ofReal π*(ENNReal.ofReal (s+r))^2 by rw [Complex.volume_ball,hπ,mul_comm]] at hMeasure
  simp_rw [hEq] at hMeasure
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hMeasure
  have hTop:ENNReal.ofReal π*(ENNReal.ofReal (s+r))^2≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have H:=ENNReal.toReal_mono hTop hMeasure
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.pi_pos.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity :0≤s+r)] at H
  have H':π*((l:ℝ)*r^2)≤π*(s+r)^2:=by nlinarith [H]
  exact (mul_le_mul_iff_left₀ Real.pi_pos).1 (by simpa [mul_comm] using H')

theorem actual_collar_external_center_separation {K D:Set ℂ}
    {ε:ℝ}(he:0<ε)
    (hSep:∀x∈K,∀t∈K,∀y∉D,dist x t*ε≤dist x y)
    {x y:ℂ}(hx:x∈K)(hy:y∉D):
    ε/2*Metric.diam K≤dist x y:=by
  have hT:∀z∈K,dist x z≤dist x y/ε:=by
    intro z hz
    exact (le_div_iff₀ he).2 (hSep x hx z hz y hy)
  have hD:Metric.diam K≤2*(dist x y/ε):=Metric.diam_le_of_forall_dist_le (by positivity)
    (fun a ha b hb=>by
      have H:=dist_triangle a x b
      rw [dist_comm a x] at H
      linarith [hT a ha,hT b hb])
  have hh:=mul_le_mul_of_nonneg_left hD (show 0≤ε/2 by positivity)
  convert hh using 1
  field_simp [he.ne'] <;>ring

end GeneralMultibrot.ActualCircleEnergySeparation
