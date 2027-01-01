/- Reverse physical normalized-basin radial transfer is again an
actual holomorphic motion, obtained by recentering at the destination
and rotating the parameter disk. No inverse QC postulate. -/
module
public import GeneralMultibrot.ActualHyperbolicStageB
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

theorem actual_basin_radial_frame_both :
    ∃ C:ℝ,2≤C∧∃ E:ℕ,∀ (M:Motion)(r:ℝ),0≤r → r<1 →
      ∀ (F:BasinRayFrame) (G:ℝ→BasinRayFrame),
        G 0=F→(∀ a∈Icc (0:ℝ) r,BasinFrameMove F (G a) (M.H a))→
      ∀ℓ:ℝ,0≤ℓ→
        (Short F.Eᶜ (ed F.E) F.path ℓ→
         Short (G r).Eᶜ (ed (G r).E) (G r).path (C*(1/(1-r))^E*(1+ℓ)))∧
        (Short (G r).Eᶜ (ed (G r).E) (G r).path ℓ→
         Short F.Eᶜ (ed F.E) F.path (C*(1/(1-r))^E*(1+ℓ))) := by
  obtain ⟨C,hC,E,hPoly⟩:=actual_basin_radial_frame_polynomial
  refine ⟨C,hC,E,?_⟩
  intro M r hr hr1 F G hG0 hMove ℓ hℓ
  refine ⟨hPoly M r hr hr1 F G hG0 hMove ℓ hℓ,?_⟩
  intro hStart
  have hrN:‖(r:ℂ)‖<1:=by rw [Complex.norm_real,Real.norm_of_nonneg hr];exact hr1
  let N:=rotateMotion (diskRecentering M (r:ℂ) hrN) (-1) (by simp)
  let a:ℝ→ℝ:=fun t=>(r-t)/(1-r*t)
  have haDen (t:ℝ)(ht:t∈Icc (0:ℝ) r):0<1-r*t:=by
    nlinarith [mul_nonneg hr (show 0≤1-t by linarith [ht.2])]
  have ha (t:ℝ)(ht:t∈Icc (0:ℝ) r):a t∈Icc (0:ℝ) r:=by
    dsimp [a]
    refine ⟨div_nonneg (by linarith [ht.2]) (haDen t ht).le,?_⟩
    apply (div_le_iff₀ (haDen t ht)).2
    have hR:0≤1-r^2:=by nlinarith
    nlinarith [mul_nonneg ht.1 hR]
  have ha0:a 0=r:=by simp [a]
  have har:a r=0:=by simp [a]
  have hParam (t:ℝ)(ht:t∈Icc (0:ℝ) r):mob (r:ℂ) ((t:ℂ)*(-1))=(a t:ℂ):=by
    dsimp [a,mob]
    push_cast
    simp
    congr 1 <;> ring
  have hMove' (t:ℝ)(ht:t∈Icc (0:ℝ) r):BasinFrameMove (G r) (G (a t)) (N.H t):=by
    change BasinFrameMove (G r) (G (a t)) ((M.H r).symm.trans (M.H (mob (r:ℂ) ((t:ℂ)*(-1)))))
    rw [hParam t ht]
    exact (hMove r ⟨hr,le_rfl⟩).between (hMove _ (ha t ht))
  have hh:=hPoly N r hr hr1 (G r) (G∘a) (by simp [ha0]) hMove' ℓ hℓ hStart
  change Short (G (a r)).Eᶜ (ed (G (a r)).E) (G (a r)).path (C*(1/(1-r))^E*(1+ℓ)) at hh
  rwa [har,hG0] at hh

end GeneralMultibrot.ActualMotionQuasisymmetry
