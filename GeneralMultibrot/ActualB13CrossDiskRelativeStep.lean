/- Relative B8 step for the SAME physical parent and child
disk maps with their checked literal cross-lift. Only maps
to the disk and physical composition are required; no global
injectivity, no independent winding choice. -/
module
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 1700000
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_relative_cross_disk_step_class {O:Set ℂ}{Φ Ψ G:ℂ→ℂ}
    (hΨ:ContinuousOn Ψ 𝔻)(hΨm:MapsTo Ψ 𝔻 O)
    (hG:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hPhysical:∀u∈𝔻,Ψ (G u)=Φ u)
    {a b:ℂ}{g h:ℝ→ℂ}
    (P:FullPath 𝔻 a b g)(Q:FullPath 𝔻 (G a) (G b) h):
    Lnd O (Φ∘g) (Ψ∘h):=by
  have hGPath:FullPath 𝔻 (G a) (G b) (G∘g):=
    ⟨hG.comp P.1 P.2.1,hGm.comp P.2.1,
      congrArg G P.2.2.1,congrArg G P.2.2.2⟩
  exact (actual_convex_projection_class (convex_ball (0:ℂ) 1) hΨ hΨm hGPath Q).congr
    (fun t ht=>hPhysical _ (P.2.1 ht)) (fun _ _=>rfl)

/-- If the first physical piece goes through the actual parent
disk and the second through the actual child disk, their common
lifted endpoint gives the exact one-step class as a SINGLE child
disk path. This is the algebraic B8→B10 class junction. -/
theorem actual_common_pin_cross_step {O:Set ℂ}{Φ Ψ G:ℂ→ℂ}
    (hΨ:ContinuousOn Ψ 𝔻)(hΨm:MapsTo Ψ 𝔻 O)
    (hG:ContinuousOn G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hPhysical:∀u∈𝔻,Ψ (G u)=Φ u)
    {a b w:ℂ}{g h k:ℝ→ℂ}
    (P:FullPath 𝔻 a b g)(Q:FullPath 𝔻 (G b) w h)(R:FullPath 𝔻 (G a) w k):
    Lnd O (join (Φ∘g) (Ψ∘h)) (Ψ∘k):=by
  have hGPath:FullPath 𝔻 (G a) (G b) (G∘g):=
    ⟨hG.comp P.1 P.2.1,hGm.comp P.2.1,
      congrArg G P.2.2.1,congrArg G P.2.2.2⟩
  refine (actual_convex_projection_class (convex_ball (0:ℂ) 1) hΨ hΨm (hGPath.cat Q) R).congr ?_ (fun _ _=>rfl)
  intro t ht
  by_cases he:t≤1/2
  · simp only[Function.comp_apply,join,if_pos he]
    exact hPhysical _ (P.2.1 ⟨by linarith[ht.1],by linarith⟩)
  · simp only[Function.comp_apply,join,if_neg he]

end GeneralMultibrot.ActualB13LandedPathClass
