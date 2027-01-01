/- Exact physical membership of every iterated literal raw-band
parameterization. At the full marked return the integer angle is
removed in the physical plane, not by an independent lift choice. -/
module
public import GeneralMultibrot.ActualRawBandReturnLifts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_raw_band_forward_physical {d n:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {α β U V:ℝ}{k:ℤ}(hU:(d:ℝ)^n*U=α+k)(hV:(d:ℝ)^n*V=β+k):
    let D:ℝ:=(d:ℝ)^n
    let C:=Icc α β×ˢIoo (0:ℝ) 1
    let w:=fun z:ℝ×ℝ=>physicalStrip hd c (z.2/D,(z.1+k)/D)
    (∀l:ℕ,MapsTo ((criticalIter d c)^[l]∘w) C
      (physicalRayBand hd c ((d:ℝ)^l/D) ((d:ℝ)^l*U) ((d:ℝ)^l*V)))∧
    MapsTo ((criticalIter d c)^[n]∘w) C (physicalRayBand hd c 1 α β):=by
  intro D C w
  have hD:0<D:=by dsimp[D];positivity
  have hw:MapsTo w C (physicalRayBand hd c (1/D) U V):=by
    intro z hz
    refine ⟨(z.2/D,(z.1+k)/D),⟨⟨div_pos hz.2.1 hD,(div_lt_div_iff_of_pos_right hD).2 hz.2.2⟩,
      ⟨(le_div_iff₀ hD).2 ?_,(div_le_iff₀ hD).2 ?_⟩⟩,rfl⟩
    · rw[mul_comm U];change (d:ℝ)^n*U≤z.1+k;rw[hU];linarith[hz.1.1]
    · rw[mul_comm V];change z.1+k≤(d:ℝ)^n*V;rw[hV];linarith[hz.1.2]
  have hForward:∀l:ℕ,MapsTo ((criticalIter d c)^[l]∘w) C
      (physicalRayBand hd c ((d:ℝ)^l/D) ((d:ℝ)^l*U) ((d:ℝ)^l*V)):=by
    intro l z hz
    have hI:((criticalIter d c)^[l]) (w z)∈((criticalIter d c)^[l]) '' physicalRayBand hd c (1/D) U V:=
      ⟨w z,hw hz,rfl⟩
    rw[actual_physical_ray_band_iterate hd hc,show (d:ℝ)^l*(1/D)=(d:ℝ)^l/D by ring] at hI
    exact hI
  refine ⟨hForward,?_⟩
  intro z hz
  have H:=hForward n hz
  change ((criticalIter d c)^[n]∘w) z∈physicalRayBand hd c (D/D) (D*U) (D*V) at H
  rw[div_self hD.ne',show D*U=α+k from hU,show D*V=β+k from hV,actual_physical_ray_band_turn hd 1 α β k] at H
  exact H

end GeneralMultibrot.ActualNormalizedFilledEnd
