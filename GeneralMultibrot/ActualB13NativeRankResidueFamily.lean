/- Source-only. Keep a whole selected residue chain's actual
rank metadata, chosen native labels, full child-disk bridges and
bounded signed corrections simultaneously, before choosing the
physical metric paths or the one finite comparison dictionary. -/
module
public import GeneralMultibrot.ActualB13SelectedNativeRankStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1

structure SelectedNativeRankStepData
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Emax Kshift:ℝ)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1))) where
  angle:ℝ
  angleLand:angle∈landingAngles d hd c (T.cell (n+2)).y
  rectangle:RetainedActualB10PinRectangle X n angle Emax
  census:RawRankCensus hd c (T.p (n+1)) (T.cell (n+1)).y (T.cell (n+1)).A (T.cell (n+1)).B 1
    (criticalIter d c '' littleFill (T.L (n+1))) ((T.cell (n+1)).W ⟨0,T.p_pos _⟩)
  cyc:∀k,census.w k=census.v (rankSuccessor hd k)
  rank:Fin d
  rankLo:census.Uall rank<rectangle.base.α
  rankHi:rectangle.base.α<census.Vall rank
  G:ℂ→ℂ
  Gd:DifferentiableOn ℂ G 𝔻
  Gm:MapsTo G 𝔻 𝔻
  Gphys:∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z
  shift:ℤ
  shiftBd:|(shift:ℝ)|≤Kshift
  native:∀z∈S ((V.W n i).childH j),
    G (((V.W n i).g j).T' z)=X.cross.G n i j u (((V.W n i).g j).T' (z+shift))
  path:ℝ→ℂ
  pathDisk:FullPath 𝔻 (G 0) 0 path
  pathPhysical:EqOn ((V.W (n+1) (T.child n i j)).Φ∘path)
    ((criticalIter d c)^[(T.child n i j).val]∘
      actual_rank_partial_bridge census rank (T.cell (n+2)).y rectangle.base.α (1/(d:ℝ)^(T.p (n+1)))) (Icc 0 1)

  parentPath:ℝ→ℂ
  parentDisk:FullPath 𝔻 ((V.W n i).p 0)
    ((V.W n i).D.ψ ((V.W n i).A.H ((criticalIter d c)^[(T.child n i j).val] (T.cell (n+2)).y))) parentPath
  parentPhysical:EqOn ((V.W n i).σ∘parentPath)
    ((criticalIter d c)^[(T.child n i j).val]∘
      actual_rank_partial_bridge census rank (T.cell (n+2)).y rectangle.base.α (1/(d:ℝ)^(T.p (n+1)))) (Icc 0 1)

theorem actual_selected_native_rank_residue_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx):
    ∃Emax Kshift:ℝ,0≤Emax∧0≤Kshift∧
      ∀n l (v:Fin (T.p (n+l)))(j:∀t:ℕ,Fin (T.q (n+t))),
        Nonempty (∀t:ℕ,SelectedNativeRankStepData X Emax Kshift (n+t)
          (T.residue n l v t) (j t) (j (t+1))):=by
  obtain ⟨δ,hδ,hδAll⟩:=actual_retained_uniform_child_hole_diameter V
  obtain ⟨Emax,hE,hR⟩:=actual_retained_B10_pin_rectangle X hm hH hC
  let Kshift:=max 0 (2*(Real.log 2+1-Real.log (δ/4))*
            Real.exp (C+max (Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m) Cx))/Real.pi
  have hK:0≤Kshift:=by dsimp[Kshift];positivity
  refine ⟨Emax,Kshift,hE,hK,?_⟩
  intro n l v j
  have hF:∀t:ℕ,Nonempty (SelectedNativeRankStepData X Emax Kshift (n+t)
      (T.residue n l v t) (j t) (j (t+1))) :=by
    intro t
    obtain ⟨ϑ,hϑ,R,Census,hCyc,k,hLU,hUV,G,hGd,hGm,hPhys,s,hs,hNative,r,hr,hβ,η,hη,hParent⟩:=
      actual_selected_native_rank_step X hm hC hCx hδ hE hδAll hR
        (n+t) (T.residue n l v t) (j t) (j (t+1))
    exact ⟨⟨ϑ,hϑ,R,Census,hCyc,k,hLU,hUV,G,hGd,hGm,hPhys,s,hs,hNative,r,hr,hβ,η,hη,hParent⟩⟩
  exact ⟨fun t=>Classical.choice (hF t)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
