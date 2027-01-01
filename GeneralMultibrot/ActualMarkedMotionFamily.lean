/- Private GeneralMultibrot research development.
Actual holomorphic motion of any collision-free family of marked
holomorphic functions, by the checked Słodkowski theorem.
-/
module
public import GeneralMultibrot.ActualHolomorphicMotion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMarkedMotionFamily

/-- A family of moving marks with no collisions extends to a genuine
motion of the plane; all marks are preserved exactly. -/
theorem motion_of_marked_functions {T : Set (ℂ → ℂ)}
    (hD : ∀ g∈T,DifferentiableOn ℂ g (ball 0 1))
    (hI : ∀ g∈T,∀ g'∈T,∀ s∈ball (0:ℂ) 1,g s=g' s→g=g') :
    ∃ M : Motion,∀ g∈T,∀ s∈ball (0:ℂ) 1,M.H s (g 0)=g s := by
  classical
  let A := (fun g : ℂ → ℂ=>g 0) '' T
  have hch : ∀ p : ℂ,∃ g : ℂ → ℂ,p∈A→g∈T ∧ g 0=p := by
    intro p
    by_cases hp : p∈A
    · obtain ⟨g,hg,hgp⟩ := hp
      exact ⟨g,fun _=>⟨hg,hgp⟩⟩
    · exact ⟨0,fun h=>absurd h hp⟩
  choose G hG using hch
  let m : ℂ → ℂ → ℂ := fun s p=>G p s
  have hMot : IsMot A m := ⟨fun a ha=>(hG a ha).2,fun a ha=>hD _ (hG a ha).1,
    fun s hs a ha b hb he=>by
      have hEq := hI (G a) (hG a ha).1 (G b) (hG b hb).1 s hs he
      rw [←(hG a ha).2,←(hG b hb).2,hEq]⟩
  obtain ⟨M,hM⟩ := exists_motion hMot
  refine ⟨M,?_⟩
  intro g hg s hs
  have ha : g 0∈A := ⟨g,hg,rfl⟩
  have hEq := hI (G (g 0)) (hG _ ha).1 g hg 0 (mem_ball_self one_pos) (hG _ ha).2
  rw [hM s hs _ ha]
  change G (g 0) s=g s
  rw [hEq]

end GeneralMultibrot.ActualMarkedMotionFamily
