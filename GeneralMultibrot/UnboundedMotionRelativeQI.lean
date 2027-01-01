/- Uniform distance of two physical motion lifts with identical
marked punctures and base mark. The deck displacement has been
proved, so only the ordinary lifted-motion coarse QI remains input. -/
module
public import GeneralMultibrot.UnboundedMotionLiftCompare
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedMotionDisplace
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMotionRelativeQI
set_option maxHeartbeats 2200000

def QI (C:ℝ)(h:ℂ→ℂ):Prop :=
  ∀u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,
    dd (h u) (h v)≤C*(1+dd u v)∧dd u v≤C*(1+dd (h u) (h v))

/-- The bounded relative displacement is independent of puncture
configuration and number. The two actual coarse inequalities
come from the same absolute constant. -/
theorem actual_relative_motion_lifts {C:ℝ}(hC:1≤C):
    ∃D:ℝ,0≤D∧∀ (M M':Motion)(W:Finset ℂ)(s α α':ℂ)(P Q h h':ℂ→ℂ),
      ‖s‖≤1/2 →
      (∀ t∈ball (0:ℂ) 1,∀w∈W,M.H t w=M'.H t w) →
      (∀ t∈ball (0:ℂ) 1,M.H t α=M'.H t α) → M.H s α=α' →
      Based (W:Set ℂ)ᶜ α P → Based (M.H s '' (W:Set ℂ))ᶜ α' Q →
      Lift P Q (M.H s) h → Lift P Q (M'.H s) h' →
      QI C h → QI C h' → ∀u∈ball (0:ℂ) 1,dd (h u) (h' u)≤D:=by
  obtain ⟨D,hD,hBound⟩:=actual_equivariant_displacement (2*C^2)
  refine ⟨C*(1+D),by positivity,?_⟩
  intro M M' W s α α' P Q h h' hs hW hα hα' B B' L L' q q'
  have hsD:s∈ball (0:ℂ) 1:=mem_ball1.2 (by linarith)
  have hWs:M'.H s '' (W:Set ℂ)=M.H s '' (W:Set ℂ):=
    image_congr fun w hw=>(hW s hsD w hw).symm
  have hY:∀z,M'.H s z∈(M.H s '' (W:Set ℂ))ᶜ↔z∈(W:Set ℂ)ᶜ:=by
    intro z
    rw [←hWs,mem_compl_iff,mem_compl_iff,(M'.H s).injective.mem_set_image]
  have hY':∀z,M.H s z∈(M.H s '' (W:Set ℂ))ᶜ↔z∈(W:Set ℂ)ᶜ:=by
    intro z
    rw [mem_compl_iff,mem_compl_iff,(M.H s).injective.mem_set_image]
  obtain ⟨k',K',e1,e2⟩:=L'.inverse B B' W.finite_toSet.isClosed.isOpen_compl hY (by rw [←hα s hsD,hα'])
  have hm:∀u∈ball (0:ℂ) 1,k' (h u)∈ball (0:ℂ) 1:=fun u hu=>K'.maps _ (L.maps u hu)
  have hq:QI (2*C^2) (fun u=>k' (h u)):=by
    intro u hu v hv
    have a1:=q u hu v hv
    have a2:=q' _ (hm u hu) _ (hm v hv)
    rw [e2 _ (L.maps u hu),e2 _ (L.maps v hv)] at a2
    have a3:=dd_nonneg (mem_ball1.1 hu) (mem_ball1.1 hv)
    have a4:=dd_nonneg (mem_ball1.1 (hm u hu)) (mem_ball1.1 (hm v hv))
    constructor
    · calc _ ≤ C*(1+C*(1+dd u v)) := a2.2.trans (by gcongr;exact a1.1)
        _ ≤ _ := by nlinarith [mul_nonneg (by linarith:0≤C) a3,mul_nonneg (by linarith:0≤C-1) (by linarith:0≤C)]
    · calc _ ≤ C*(1+C*(1+dd (k' (h u)) (k' (h v)))) := a1.2.trans (by gcongr;exact a2.1)
        _ ≤ _ := by nlinarith [mul_nonneg (by linarith:0≤C) a4,mul_nonneg (by linarith:0≤C-1) (by linarith:0≤C)]
  have hr:=hBound W P (fun u=>k' (h u)) B.univ (K'.cont.comp L.cont L.maps) hm hq
    (fun g hg hgm=>actual_relative_lift_commutes hs hW hα B B' L L' e1 hg.continuousOn hgm)
  intro u hu
  have a1:=(q' _ (hm u hu) u hu).1
  rw [e2 _ (L.maps u hu)] at a1
  exact a1.trans (by gcongr;exact hr u hu)

end GeneralMultibrot.UnboundedMotionRelativeQI
