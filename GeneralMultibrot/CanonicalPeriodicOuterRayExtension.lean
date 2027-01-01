/-
Private general-degree Multibrot. The normalized polynomial AL
setting has actual V={G<H} and U_1={G<H/d}. Extend the lifted outer
end along its true constant-angle external ray, not an arbitrary
Jordan-domain path. A ray starting off the complete old cut Γ never
crosses Γ, and its positive-time extension misses every interior
inverse horizontal arc.
-/
module
public import GeneralMultibrot.CanonicalActualOldCutPaths

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal

/-- Actual external equipotential-to-equipotential outer extension
with no old-ray intersections, injective and strictly rising Green
height. All lower-level obstacles are avoided at positive time. -/
theorem actual_cut_free_outer_ray_extension {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {a b : ℝ} (ha : 0<a) (hab : a<b)
    {X : Set ℂ} {z : ℂ} (hz : greenPotential d c z=a)
    (hzCut : z∉oldCuts d hd c X) :
    ∃ w : ℂ,∃ γ : Path z w,Injective γ∧
      (∀ t : I,greenPotential d c (γ t)=a+(b-a)*(t:ℝ))∧
      (∀ t : I,γ t∉oldCuts d hd c X)∧
      (∀ Z : Set ℂ,Z⊆{y|greenPotential d c y≤a}→∀ t : I,0<t→γ t∉Z) := by
  obtain ⟨q,hq,hqa,hqz⟩ := physicalStrip_onto hd hc (hz.symm ▸ ha)
  rcases q with ⟨u,θ⟩
  have hua : u=a := hqa.trans hz
  subst u
  have hθ : phaseAngle θ∉oldPhaseUnion hd c X := by
    intro he
    exact hzCut (hqz ▸ (actual_old_cut_phase_iff hd hc ha).mpr he)
  let p : I→ℝ×ℝ := fun t=>(a+(b-a)*(t:ℝ),θ)
  have ppos : ∀ t,0<(p t).1 := by
    intro t
    dsimp [p]
    linarith [mul_nonneg (sub_nonneg.mpr hab.le) t.2.1]
  have pc : Continuous p := by dsimp [p];fun_prop
  let g : C(I,ℂ) := ⟨physicalStrip hd c∘p,
    (continuousOn_physicalStrip hd hc).comp_continuous pc ppos⟩
  let w := physicalStrip hd c (b,θ)
  have g0 : g 0=z := by simpa [g,p] using hqz
  have g1 : g 1=w := by simp [g,p,w]
  let γ : Path z w := ⟨g,g0,g1⟩
  have hG : ∀ t : I,greenPotential d c (γ t)=a+(b-a)*(t:ℝ) :=
    fun t=>physicalStrip_green hd hc (ppos t)
  refine ⟨w,γ,?_,hG,?_,?_⟩
  · intro s t he
    have h := congrArg (greenPotential d c) he
    rw [hG s,hG t] at h
    apply Subtype.ext
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab.ne')
    linarith
  · intro t he
    exact hθ ((actual_old_cut_phase_iff hd hc (ppos t)).mp he)
  · intro Z hZ t ht he
    have h := hZ he
    change greenPotential d c (γ t)≤a at h
    rw [hG t] at h
    exact not_le_of_gt (by linarith [mul_pos (sub_pos.mpr hab) (show 0<(t:ℝ) from ht)]) h

end GeneralMultibrot.CanonicalIdeal
