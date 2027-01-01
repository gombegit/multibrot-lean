/- Short circular crosscuts of a punctured disk exterior chart,
using only the Dirichlet integral on the outer annulus. No local
connectivity / endpoint theorem is required. -/
module
public import GeneralMultibrot.TauCeti.Topology.Circle.Metric
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ShortCrosscut
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Area
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Bornology
open scoped ENNReal Real
open TauCeti
namespace GeneralMultibrot.ActualPrimitivePuncturedDiskShortCrosscut
set_option maxHeartbeats 1600000

abbrev Ann : Set ℂ:=ball 0 1 \ closedBall 0 (1/2)

/-- Every sufficiently small round crosscut centred on the unit
circle is wholly in the outer annulus, where the pole-free external
chart has finite Dirichlet integral. -/
theorem actual_crosscut_subset_ann {ζ:ℂ}(hζ:‖ζ‖=1){ρ:ℝ}(hρ:ρ<1/2) :
    ball (0:ℂ) 1∩sphere ζ ρ⊆Ann:=by
  intro z hz
  refine ⟨hz.1,?_⟩
  have hdist:dist z ζ=ρ:=mem_sphere.1 hz.2
  have htri:‖ζ‖≤dist z ζ+‖z‖:=by
    calc
      ‖ζ‖=‖(ζ-z)+z‖:=by congr 1 <;> ring
      _≤‖ζ-z‖+‖z‖:=norm_add_le _ _
      _=dist z ζ+‖z‖:=by rw [dist_comm,dist_eq_norm]
  rw [hζ,hdist] at htri
  rw [mem_closedBall_zero_iff]
  linarith

/-- The classical short-image estimate on the literal outer annulus,
with the disk's genuine connected circular crosscut geometry. -/
theorem actual_punctured_disk_crosscut_small {f:ℂ→ℂ}
    (hf:DifferentiableOn ℂ f Ann)(hi:InjOn f Ann)
    (hb:IsBounded (f '' Ann)) {ζ:ℂ}(hζ:‖ζ‖=1)
    {ε R:ℝ}(hε:0<ε)(hR:0<R) :
    ∃ρ∈Ioo 0 R,ρ<1/2 ∧
      ∀ z∈ball (0:ℂ) 1∩sphere ζ ρ,∀ w∈ball (0:ℂ) 1∩sphere ζ ρ,
        dist (f z) (f w)<ε := by
  have hA:IsOpen Ann:=isOpen_ball.sdiff isClosed_closedBall
  have hfin:=TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
    (fun z hz=>(hf z hz).differentiableAt (hA.mem_nhds hz))
    hA.measurableSet.nullMeasurableSet hi hb
  obtain ⟨ρ,hρ,hlen⟩:=TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top
    f ζ hfin (ENNReal.ofReal_pos.mpr hε).ne' (lt_min hR (by norm_num:0<(1:ℝ)/2))
  have hρhalf:ρ<1/2:=hρ.2.trans_le (min_le_right _ _)
  refine ⟨ρ,⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩,hρhalf,?_⟩
  have hp:=actual_crosscut_subset_ann hζ hρhalf
  have key:∀ z w:ℂ,z∈ball (0:ℂ) 1∩sphere ζ ρ→w∈ball (0:ℂ) 1∩sphere ζ ρ→
      ∀ t₁∈Icc (-Real.pi) Real.pi,∀ t₂∈Icc (-Real.pi) Real.pi,t₁≤t₂→
      circleMap ζ ρ (((0:ℂ)-ζ).arg+t₁)=z→circleMap ζ ρ (((0:ℂ)-ζ).arg+t₂)=w→
      dist (f z) (f w)<ε:=by
    rintro z w hz hw t₁ ht₁ t₂ ht₂ hle rfl rfl
    have ha:∀ θ∈Icc (((0:ℂ)-ζ).arg+t₁) (((0:ℂ)-ζ).arg+t₂),
        circleMap ζ ρ θ∈Ann:=by
      intro θ hθ
      apply hp
      refine ⟨?_,?_⟩
      · exact TauCeti.circleMap_mem_ball_of_mem_Icc hρ.1.le
          (by rw [add_sub_cancel_left];exact ht₁.1)
          (by rw [add_sub_cancel_left];exact ht₂.2) hθ hz.1 hw.1
      · exact circleMap_mem_sphere _ hρ.1.le _
    have hh:=TauCeti.ofReal_dist_le_circleImageLength hA hf ζ hρ.1 (by linarith) ha ha
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hh.trans_lt hlen)
  intro z hz w hw
  obtain ⟨t₁,ht₁,hz'⟩:=exists_mem_Icc_circleMap_eq (((0:ℂ)-ζ).arg) hz.2
  obtain ⟨t₂,ht₂,hw'⟩:=exists_mem_Icc_circleMap_eq (((0:ℂ)-ζ).arg) hw.2
  rcases le_total t₁ t₂ with h|h
  · exact key z w hz hw t₁ ht₁ t₂ ht₂ h hz' hw'
  · rw [dist_comm];exact key w z hw hz t₂ ht₂ t₁ ht₁ h hw' hz'
end GeneralMultibrot.ActualPrimitivePuncturedDiskShortCrosscut
