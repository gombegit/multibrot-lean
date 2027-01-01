/- Lebesgue density contradicts actual relative round holes at
a sequence of radii tending to zero. This supplies the exact
measure-theoretic endpoint of the actual AKLS nonentry branch. -/
module
public import GeneralMultibrot.ActualAKLSKoebePorosity
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
open Set Filter Topology Metric Real Complex MeasureTheory
open scoped ENNReal
namespace GeneralMultibrot.ActualAKLSDensityHoles
set_option maxHeartbeats 2200000

/-- Any actual density-zero point of a measurable set cannot
contain proportional interior holes of that set at arbitrarily
small centered radii. -/
theorem actual_relative_holes_contradict_density_zero {E:Set ℂ}{x:ℂ}
    (hDensity:Tendsto (fun r:ℝ=>volume (E∩closedBall x r)/volume (closedBall x r))
      (𝓝[>]0) (𝓝 (0:ℝ≥0∞)))
    {κ:ℝ}(hκ:0<κ){R:ℕ→ℝ}{y:ℕ→ℂ}(hR:∀n,0<R n)
    (hLim:Tendsto R atTop (𝓝 0))
    (hHole:∀n,ball (y n) (κ*R n)⊆E∩closedBall x (R n)):False:=by
  let δ:ℝ≥0∞:=ENNReal.ofReal κ ^ 2
  have hδ:0<δ:=by dsimp [δ];positivity
  have hRat(n:ℕ):δ≤volume (E∩closedBall x (R n))/volume (closedBall x (R n)):=by
    have hB₀:volume (closedBall x (R n))≠0:=by
      rw [Complex.volume_closedBall]
      have hPos:0<(ENNReal.ofReal (R n))^2 * (↑NNReal.pi:ℝ≥0∞):=
        ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 (hR n)).ne') (ENNReal.coe_pos.2 NNReal.pi_pos).ne'
      exact hPos.ne'
    have hBtop:volume (closedBall x (R n))≠⊤:=(isCompact_closedBall x (R n)).measure_lt_top.ne
    have hEq:volume (ball (y n) (κ*R n))=δ*volume (closedBall x (R n)):=by
      rw [Complex.volume_ball,Complex.volume_closedBall,ENNReal.ofReal_mul hκ.le,mul_pow]
      dsimp [δ]
      ring
    calc
      _=(δ*volume (closedBall x (R n)))/volume (closedBall x (R n)):=
        (ENNReal.mul_div_cancel_right hB₀ hBtop).symm
      _=volume (ball (y n) (κ*R n))/volume (closedBall x (R n)):=by rw [hEq]
      _≤_:=by gcongr;exact hHole n
  have hRlim:Tendsto R atTop (𝓝[>]0):=
    tendsto_nhdsWithin_iff.2 ⟨hLim,Filter.Eventually.of_forall hR⟩
  have hLim':Tendsto (fun n=>volume (E∩closedBall x (R n))/volume (closedBall x (R n)))
      atTop (𝓝 (0:ℝ≥0∞)):=hDensity.comp hRlim
  obtain ⟨n,hn⟩:=(hLim'.eventually_lt_const hδ).exists
  exact not_lt_of_ge (hRat n) hn

/-- At almost every point of a measurable K there is no such
proportional exterior hole sequence, even when the constants
and the sequence depend on the point. -/
theorem actual_ae_no_exterior_relative_holes {K:Set ℂ}(hK:MeasurableSet K):
    ∀ᵐ x:ℂ,x∈K→¬∃κ:ℝ,0<κ∧∃R:ℕ→ℝ,∃y:ℕ→ℂ,(∀n,0<R n)∧
      Tendsto R atTop (𝓝 0)∧∀n,ball (y n) (κ*R n)⊆Kᶜ∩closedBall x (R n):=by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hK.compl] with x hx hxK
  have he:(Kᶜ.indicator 1 x:ℝ≥0∞)=0:=indicator_of_notMem (by simpa using hxK) _
  rw [he] at hx
  rintro ⟨κ,hκ,R,y,hR,hLim,hHole⟩
  exact actual_relative_holes_contradict_density_zero hx hκ hR hLim hHole

end GeneralMultibrot.ActualAKLSDensityHoles
