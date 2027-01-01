/- Normalized center direction for ANY fixed phase boundary mark,
including satellite shared contacts. -/
module
public import GeneralMultibrot.PrimitiveCenterDirectionWitness

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.CenterNormalizedMarkDirection GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.PrimitiveCenterDirectionWitness GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.CenterBoundaryMarkDirection
set_option maxHeartbeats 1000000

theorem actual_center_boundary_mark_direction {d p:ℕ} (hd:2≤d) {c a q:ℂ}
    (hc:IsCenter d c p) (hp:2≤p)
    (hqFr:q∈frontier (fatouComponent d c c))
    (hqFix:(criticalIter d c)^[p] q=q)
    (ha:a∈fatouComponent d c c) (hFix:(criticalIter d c)^[p] a=a)
    (G:BasinDisc (fatouComponent d c c) a) {u v χ:ℂ}
    (hχ:‖χ‖=1) (hvc:v=G.φ c) (hV:-v=χ*(-u)^d)
    (hEq:∀ z∈ball (0:ℂ) 1,G.φ ((criticalIter d c)^[p] (G.ψ z))=
      m (-v) (χ*(m u z)^d)) :
    u=0 ∧ v=0 ∧ ∃ η:ℂ,‖η‖=1 ∧ χ*(-η)^d= -η ∧
      Tendsto (fun x:ℝ=>G.ψ (η*(x:ℂ))) (𝓝[>] (-1)) (𝓝 q) := by
  have hAc := center_critical_value_phase hd hc ha hFix
  subst a
  have hv0 : v=0 := hvc.trans G.normφ.map_base
  have hu0 : u=0 := by
    have hχne : χ≠0 := norm_pos_iff.mp (hχ.symm ▸ one_pos)
    rw [hv0,neg_zero] at hV
    have hPow := (mul_eq_zero.mp hV.symm).resolve_left hχne
    exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero hPow)
  have hPow (z:ℂ) (hz:z∈ball (0:ℂ) 1) :
      G.φ ((criticalIter d c)^[p] (G.ψ z))=χ*z^d := by
    rw [hEq z hz,hu0,hv0]
    simp [m]
  obtain ⟨B⟩ := actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩ := B.chart 1 (by omega)
  have he : (criticalIter d c)^[1] (0:ℂ)=c := by simp [criticalIter,zero_pow (by omega:d≠0)]
  let C' : ClosedPhaseChart (fatouComponent d c c) c :=
    cast (congrArg (fun z=>ClosedPhaseChart (fatouComponent d c z) z) he) C
  have hCast {x y:ℂ} (h:x=y) (C:ClosedPhaseChart (fatouComponent d c x) x) :
      (cast (congrArg (fun z=>ClosedPhaseChart (fatouComponent d c z) z) h) C).H=C.H := by cases h;rfl
  have hCH : C'.H=B.H 1 := (hCast he C).trans hC.symm
  have hReturn (w:ℂ) (hw:w∈closedBall (0:ℂ) 1) :
      (criticalIter d c)^[p] (C'.H w)=C'.H (w^d) := by
    rw [hCH]
    exact actual_marked_phase_return hc.periodic.1 B 1 (by omega) w hw
  obtain ⟨η,hη,hηχ,hLand⟩ := actual_closed_mark_normalized_direction hd
    (fatouComponent_isOpen d c c) C' G χ hReturn hPow hqFr hqFix
  exact ⟨hu0,hv0,η,hη,hηχ,hLand⟩


end GeneralMultibrot.CenterBoundaryMarkDirection
