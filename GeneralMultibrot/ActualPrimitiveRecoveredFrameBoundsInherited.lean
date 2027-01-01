/- The uniform source/target derivative bounds, critical-value cap,
nested cutoff and exact normalized jet survive on the SAME extended
recovered actual frame. These are precisely the common class-atlas inputs. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
public import GeneralMultibrot.ActualPrimitiveFrameNormalFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveFrameNormalFamily
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
namespace GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
set_option maxHeartbeats 2500000

theorem actual_recovered_frame_inherits_uniform_bounds
    {d:ℕ}{n:ℕ→ℕ}{c σ Z a:ℕ→ℂ}{K:Set ℂ}{lo Hi ρ r Bcrit C:ℝ}(hρ:ρ<1)
    (S:∀j,ScaledSample d (n j) (c j) (σ j) (Z j) (a j) K lo Hi ρ r Bcrit C)
    (l:Ultrafilter ℕ)
    {P:ℂ→ℂ}(L:Frame d P)
    (hf:TendstoLocallyUniformlyOn (fun j=>(S j).f) L.source.φ l (ball 0 1))
    (hg:TendstoLocallyUniformlyOn (fun j=>(S j).g) L.target.φ l (ball 0 1))
    (hω:Tendsto (fun j=>(S j).sample.ω) l (𝓝 L.ω)):
    lo≤‖deriv L.source.φ 0‖∧‖deriv L.source.φ 0‖≤Hi∧
    lo≤‖deriv L.target.φ 0‖∧‖deriv L.target.φ 0‖≤Hi∧‖P 0‖≤Bcrit∧
    L.U⊆L.target.φ ''closedBall (0:ℂ) ρ∧
    (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0:=by
  have h0:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  have hDf:=(hf.deriv (Eventually.of_forall (fun j=>(S j).fDiff)) isOpen_ball).tendsto_at h0
  have hDg:=(hg.deriv (Eventually.of_forall (fun j=>(S j).gDiff)) isOpen_ball).tendsto_at h0
  have hCrit:‖P 0‖≤Bcrit:=by
    rw[←L.target.φ0]
    exact le_of_tendsto (hg.tendsto_at h0).norm
      (Eventually.of_forall fun j=>by rw[(S j).gZero];exact (S j).criticalBound)
  have hNest:L.U⊆L.target.φ ''closedBall (0:ℂ) ρ:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=L.source.φb.surjOn hz
    apply actual_compact_image_limit l hg L.target.φd.continuousOn hρ _ (hf.tendsto_at hw)
    exact Eventually.of_forall (fun j=>(S j).nest (mem_image_of_mem _ hw))
  have hJet:(deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0:=tendsto_nhds_unique (hDf.pow d)
    ((hω.mul hDg).congr' (Eventually.of_forall (fun j=>(S j).jet.symm)))
  exact ⟨ge_of_tendsto hDf.norm (Eventually.of_forall (fun j=>(S j).fLo)),
    le_of_tendsto hDf.norm (Eventually.of_forall (fun j=>(S j).fHi)),
    ge_of_tendsto hDg.norm (Eventually.of_forall (fun j=>(S j).gLo)),
    le_of_tendsto hDg.norm (Eventually.of_forall (fun j=>(S j).gHi)),hCrit,hNest,hJet⟩
end GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
