/-  Side.tail need only the coarse prefix punctures.
The already controlled marked Side.last lands in the same
chart disk with exactly one such puncture. Its terminal part
is consequently equivalent to the chart radial landing.
No extra true E comparison or annular winding is assumed. -/
module
public import GeneralMultibrot.ActualB13OnePunctureLandingClass
public import GeneralMultibrot.ActualB13PhysicalChartPieceMargins
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 2500000

theorem actual_coarse_single_mark_radial_tail
    {P:Set ℂ}(χ:ℂ≃ₜℂ){x:ℂ}(hx:x∈P)(hx0:χ x=0)
    (hOnly:∀z:ℂ,‖χ z‖≤1→z∈P→z=x)
    {g:ℝ→ℂ}(G:LandedPath Pᶜ (χ.symm 1) x g)
    (hInside:∀t∈I₁,‖χ (g t)‖≤1):
    Lnd Pᶜ g (fun t:ℝ=>χ.symm ((1-t:ℝ):ℂ)):=by
  let V:=closedBall (0:ℂ) 1
  have G':LandedPath (V\{0}) 1 0 (χ∘g):=by
    refine ⟨χ.continuous.continuousOn.comp G.1 (mapsTo_univ _ _),?_,?_,?_⟩
    · intro t ht
      refine ⟨mem_closedBall_zero_iff.2 (hInside t (landed_sub ht)),?_⟩
      intro he
      have h:χ (g t)=χ x:=(mem_singleton_iff.1 he).trans hx0.symm
      exact G.2.1 ht ((χ.injective h).symm ▸ hx)
    · simp[G.2.2.1]
    · simp[G.2.2.2,hx0]
  have H:=actual_sole_puncture_convex_landing (convex_closedBall (0:ℂ) 1)
    (mem_closedBall_self (show (0:ℝ)≤1 by norm_num)) G'
  have hMap:MapsTo χ.symm (V\{0}) Pᶜ:=by
    intro z hz hp
    have h:=hOnly (χ.symm z) (by simpa only[Homeomorph.apply_symm_apply] using mem_closedBall_zero_iff.1 hz.1) hp
    exact hz.2 (mem_singleton_iff.2 (by rw[←χ.apply_symm_apply z,h,hx0]))
  have hC:=H.comp χ.symm.continuous hMap
  refine hC.congr ?_ ?_
  · intro t ht
    simp[Function.comp_def]
  · intro t ht
    simp[Function.comp_def,Complex.real_smul]

theorem actual_coarse_tail_from_last_access
    {P P':Set ℂ}(hP:P⊆P')
    (χ:ℂ≃ₜℂ){x p:ℂ}(hx:x∈P)(hx0:χ x=0)
    (hOnly:∀z:ℂ,‖χ z‖≤1→z∈P→z=x)
    {ω g E:ℝ→ℂ}(W:FullPath Pᶜ p (χ.symm 1) ω)
    (G:LandedPath (P')ᶜ (χ.symm 1) x g)
    (hInside:∀t∈I₁,‖χ (g t)‖≤1)
    (hLast:Lnd (P')ᶜ (join ω g) E):
    Lnd Pᶜ (join ω (fun t:ℝ=>χ.symm ((1-t:ℝ):ℂ))) E:=by
  have hG:LandedPath Pᶜ (χ.symm 1) x g:=
    ⟨G.1,G.2.1.mono_right (compl_subset_compl.2 hP),G.2.2⟩
  have hT:=actual_coarse_single_mark_radial_tail χ hx hx0 hOnly hG hInside
  have hW:=W.refl_class.cat hT (W.2.2.2.trans G.2.2.1.symm)
  exact hW.symm.trans (hLast.mono (compl_subset_compl.2 hP))

end GeneralMultibrot.ActualNormalizedFilledEnd
