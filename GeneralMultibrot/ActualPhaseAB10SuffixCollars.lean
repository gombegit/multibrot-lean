/- Actual B9 deep collar theorem at an arbitrary intermediate
literal residue, retaining exact finite indices by a transport
through the equality of the two absolute periods. -/
module
public import GeneralMultibrot.ActualPhaseAB10DescendantPiece
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 2600000

lemma actual_roundInside_level_cast {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B){m n:ℕ}(e:m=n)(a:Fin (T.p m))(r:ℝ):
    roundInside (T.K m a) (T.θ m a) r=
      roundInside (T.K n (Fin.cast (congrArg T.p e) a)) (T.θ n (Fin.cast (congrArg T.p e) a)) r:=by
  subst n
  simp

theorem actual_uniform_suffix_collar_inclusion {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)(hδ:0<δ)(hγ:0<γ)
    {r s L:ℝ}(hr:1<r)(hs:1<s)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃depth:ℕ,0<depth∧∀n l (a:Fin (T.p (n+l))) j,j+depth≤l→
      roundInside (T.K (n+l) a) (T.θ (n+l) a) s⊆
      roundInside (T.K (n+j) (T.residue n l a j)) (T.θ (n+j) (T.residue n l a j)) r:=by
  obtain ⟨depth,hDepth,hDeep⟩:=M.actual_residue_deep_ordinary_inclusion hc hδ hγ hr hs hL0 hL
  refine ⟨depth,hDepth,?_⟩
  intro n l a j hj
  have he:(n+j)+(l-j)=n+l:=by omega
  let a':Fin (T.p ((n+j)+(l-j))):=Fin.cast (congrArg T.p he.symm) a
  have hLast:Fin.cast (congrArg T.p he) a'=a:=Fin.ext (by simp[a'])
  have hFirst:T.residue (n+j) (l-j) a' 0=T.residue n l a j:=Fin.ext (by simp [a',Tower.residue])
  have H:=hDeep (l-j) (by omega) (n+j) a'
  rw[hFirst,actual_roundInside_level_cast T he a' s,hLast] at H
  exact H

end GeneralMultibrot.ActualPhaseAB10
