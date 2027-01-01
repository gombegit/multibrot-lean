/- Extract a physical primitive center divider and its compatible
normalized internal radial direction from the actual marked center
family and the genuine Blaschke disk chart. -/
module
public import GeneralMultibrot.CenterPrimitiveRayDivider
public import GeneralMultibrot.CenterNormalizedMarkDirection
public import GeneralMultibrot.CriticalValueBlaschkeMotion

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.CenterNormalizedMarkDirection GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterPrimitiveRayDivider GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.PrimitiveCenterDirectionWitness
set_option maxHeartbeats 1200000

/-- At a center, the attracting phase in the true critical-value
component is precisely the critical value c. -/
theorem center_critical_value_phase {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:IsCenter d c p) (ha:a∈fatouComponent d c c)
    (hFix:(criticalIter d c)^[p] a=a) : a=c := by
  have he : orbitPoint d c 0 1=c := by simp [orbitPoint,criticalIter,zero_pow (by omega:d≠0)]
  have hcP : PeriodicPointOfPeriod d c c p := by simpa only [he] using hc.periodic.iterate 1
  have hcM : cycleMultiplier d c c p=0 := by
    have h := cycleMultiplier_periodic_shift hc.periodic 1
    rw [hc.multiplier_zero hd] at h
    simpa only [he] using h
  exact actual_attracting_return_fixed_unique hd hcP.1 hcP.2
    (by rw [hcM,norm_zero];norm_num) ha hFix

/-- In any coherent actual normalized chart, a primitive center has a
repelling dividing point with two exact-period-p dynamic rays and an
explicit internal unit direction compatible with its power return. -/
theorem actual_primitive_center_direction_witness {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:IsCenter d c p) (hp:2≤p)
    (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint
      (closure (fatouComponent d c ((criticalIter d c)^[i] 0))) 
      (closure (fatouComponent d c ((criticalIter d c)^[j] 0))))
    (ha:a∈fatouComponent d c c) (hFix:(criticalIter d c)^[p] a=a)
    (G:BasinDisc (fatouComponent d c c) a) {u v χ:ℂ}
    (hχ:‖χ‖=1) (hvc:v=G.φ c) (hV:-v=χ*(-u)^d)
    (hEq:∀ z∈ball (0:ℂ) 1,G.φ ((criticalIter d c)^[p] (G.ψ z))=
      m (-v) (χ*(m u z)^d)) :
    u=0 ∧ v=0 ∧
    ∃ q η:ℂ,ExactPeriodicPoint d c q p ∧ 1<‖cycleMultiplier d c q p‖ ∧
      ‖η‖=1 ∧ χ*(-η)^d= -η ∧
      Tendsto (fun x:ℝ=>G.ψ (η*(x:ℂ))) (𝓝[>] (-1)) (𝓝 q) ∧
      ∃ α β:ℝ,α<β ∧ β<α+1 ∧
        α∈landingAngles d hd c q ∧ β∈landingAngles d hd c q ∧
        phaseAngle α≠phaseAngle β ∧
        phaseAngle α^(d^p)=phaseAngle α ∧ phaseAngle β^(d^p)=phaseAngle β ∧
        (∀ n:ℕ,0<n→phaseAngle α^(d^n)=phaseAngle α→p∣n) := by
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
  obtain ⟨M⟩ := actual_marked_coordinates hd hc
  have hDisj' : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)) := hDisj
  obtain ⟨q,hq,hqP,hqRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP,hAM,_⟩ :=
    actual_primitive_ray_divider hd hc M hDisj' hp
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
  have hqFr : q∈frontier (fatouComponent d c c) := by
    change q∈frontier (fatouComponent d c ((criticalIter d c)^[1] 0)) at hq
    rwa [he] at hq
  obtain ⟨η,hη,hηχ,hLand⟩ := actual_closed_mark_normalized_direction hd
    (fatouComponent_isOpen d c c) C' G χ hReturn hPow hqFr hqP.periodic.2
  exact ⟨hu0,hv0,q,η,hqP,hqRep,hη,hηχ,hLand,α,β,hAB,hB1,hA,hB,hne,hAP,hBP,hAM⟩

end GeneralMultibrot.PrimitiveCenterDirectionWitness
