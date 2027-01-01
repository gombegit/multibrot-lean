/- Uniform finite-depth physical piece paths: genuine chain of
original normalized-disk bridges, concatenated in ONE physical
ancestor piece. The complete ordinary ray coordinate is unchanged
at every step; no independently reselected ray angle. -/
module
public import GeneralMultibrot.ActualPhaseAB10DescendantPiece
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedNoWinding (cat cat_zero cat_one)
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 4500000
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1

def concatenate (z:ℂ)(g:ℕ→ℝ→ℂ):ℕ→ℝ→ℂ
  | 0=>fun _=>z
  | m+1=>cat (concatenate z g m) (g m)

lemma bp_const {O:Set ℂ}{z:ℂ}(hz:z∈O):Bp O 0 (fun _:ℝ=>z):=by
  apply bp_map (G:=fun _:ℂ=>z) (g:=fun _:ℝ=>(0:ℂ)) (differentiableOn_const _)
    (fun _ _=>hz) continuousOn_const (fun _ _=>mem_ball_self one_pos)
  rw[dd_self]

theorem concatenate_bounded {O:Set ℂ}{Lb:ℝ}{z:ℕ→ℂ}{g:ℕ→ℝ→ℂ}{l:ℕ}
    (h0:z 0∈O)(hStep:∀m<l,Pth O (z m) (z (m+1)) (g m)∧Bp O Lb (g m)):
    ∀m≤l,Pth O (z 0) (z m) (concatenate (z 0) g m)∧
      Bp O ((m:ℝ)*Lb) (concatenate (z 0) g m):=by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨⟨continuousOn_const,fun _ _=>h0,rfl,rfl⟩,by simpa[concatenate] using bp_const h0⟩
  | succ m ih =>
    intro hm
    obtain ⟨hp,hb⟩:=ih (by omega)
    obtain ⟨hq,hc⟩:=hStep m (by omega)
    have hE:concatenate (z 0) g m 1=g m 0:=hp.2.2.2.trans hq.2.2.1.symm
    have H:=hb.cat hc hE
    rw[show ((m:ℝ)*Lb+Lb)=((m+1:ℕ):ℝ)*Lb by push_cast;ring] at H
    refine ⟨⟨H.1,H.2.1,?_,?_⟩,H⟩
    · change cat _ _ 0=z 0
      exact cat_zero.trans hp.2.2.1
    · change cat _ _ 1=z (m+1)
      exact cat_one.trans hq.2.2.2

/-- The selected literal disk lifts now give uniformly bounded pieces
for any finite depth. The inner ordinary collar is chosen (possibly
very thin) after the fixed desired outer radius; this theorem does
not yet assert the stronger prescribed-radii B10 schedule. -/
theorem actual_uniform_finite_depth_piece_paths {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hB:0<B)
    (hc:c∈RepellingInfinite d)(hδ:0<δ)(hR₀:1<R₀)
    {θ Cref Ls rO:ℝ}(hθ:0<θ)(hrO:1<rO)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃y rI Lb:ℝ,0<y∧y<θ∧1<rI∧0≤Lb∧
      ∀n l:ℕ,0<l→∀a:Fin (T.p (n+l)),
      ∀W:∀m:ℕ,LocalStrips T (n+m) (T.residue n l a m) θ Cref,
      ∀O:Set ℂ,descendantPiece T n l a rO rI⊆O→
      ∃j:∀m:ℕ,Fin (T.q (n+m)),∃g:ℕ→ℝ→ℂ,
        (∀m,T.child (n+m) (T.residue n l a m) (j m)=T.residue n l a (m+1))∧
        (∀m<l,Pth 𝔻 ((W m).oldLift (j m) ((y:ℂ)*I))
          ((W m).childLift (j m) ((y:ℂ)*I)) (g m)∧Bp O Lb ((W m).Φ∘g m))∧
        let z:=fun m=>ordinaryPx (T.φ (n+m) (T.residue n l a m)) ((y:ℂ)*I)
        let Γ:=concatenate (z 0) (fun m=>(W m).Φ∘g m) l
        Pth O (z 0) (ordinaryPx (T.φ (n+l) a) ((y:ℂ)*I)) Γ∧Bp O ((l:ℝ)*Lb) Γ:=by
  let r:=min rO R₀
  have hr:1<r:=lt_min hrO hR₀
  obtain ⟨t,ht,htB,hThin⟩:=actual_tower_uniform_funnel_thin T M hB hc hδ hLs0 hLs hr
  have htB':t<1/(2*B):=htB.trans (by
    have hEq:(1/(16*B):ℝ)=1/B/16:=by ring
    have hEq':(1/(2*B):ℝ)=1/B/2:=by ring
    rw[hEq,hEq'];linarith [show 0<1/B by positivity])
  obtain ⟨y,hy,hyθ,hPaths⟩:=actual_tower_low_bridge T hB hc hθ ht htB' hLs0 hLs (Cref:=Cref)
  obtain ⟨aChild,Lb,haChild,hLb,hPath⟩:=hPaths y hy le_rfl
  let rI:=min aChild R₀
  refine ⟨y,rI,Lb,hy,hyθ,lt_min haChild hR₀,hLb,?_⟩
  intro n l hl a W O hO
  choose j hj using fun m:ℕ=>T.residue_child n l a m
  -- The residue-child helper returns the child label and its exact
  -- physical equality, retained for every step.
  have hBridge:∀m<l,Br (W m).Φ O Lb ((W m).oldLift (j m) ((y:ℂ)*I))
      ((W m).childLift (j m) ((y:ℂ)*I)):=by
    intro m hm
    have hS:=actual_local_piece_in_descendant_piece T M hc hm a (aChild:=aChild) (rI:=rI) (r:=r)
      (min_le_left rO R₀) (min_le_right rO R₀) (min_le_right aChild R₀) (min_le_left aChild R₀) (hThin (n+m) (T.residue n l a m))
    exact hPath _ _ (W m) (j m) O (hS.trans hO) y ⟨le_rfl,le_rfl⟩ y ⟨le_rfl,le_rfl⟩
  have hEx:∀m:ℕ,∃g:ℝ→ℂ,m<l→Pth 𝔻 ((W m).oldLift (j m) ((y:ℂ)*I))
      ((W m).childLift (j m) ((y:ℂ)*I)) g∧Bp O Lb ((W m).Φ∘g):=by
    intro m
    by_cases hm:m<l
    · obtain ⟨g,hg,hb⟩:=hBridge m hm
      exact ⟨g,fun _=>⟨hg,hb⟩⟩
    · exact ⟨fun _=>0,fun h=>False.elim (hm h)⟩
  choose g hg using hEx
  let z:=fun m=>ordinaryPx (T.φ (n+m) (T.residue n l a m)) ((y:ℂ)*I)
  have hyS:((y:ℂ)*I)∈S θ:=by simp[S,hy,hyθ]
  have hStep:∀m<l,Pth O (z m) (z (m+1)) ((W m).Φ∘g m)∧Bp O Lb ((W m).Φ∘g m):=by
    intro m hm
    obtain ⟨hG,hB⟩:=hg m hm
    refine ⟨⟨hB.1,hB.2.1,?_,?_⟩,hB⟩
    · change (W m).Φ (g m 0)=z m
      rw[hG.2.2.1]
      exact (W m).oldProject _ _ hyS
    · change (W m).Φ (g m 1)=z (m+1)
      rw[hG.2.2.2]
      have H:=(W m).childProject (j m) _ hyS
      rwa[hj m] at H
  have h0:z 0∈O:=(hStep 0 hl).1.2.2.1 ▸ (hStep 0 hl).1.2.1 zero_mem
  obtain ⟨hP,hBp⟩:=concatenate_bounded h0 hStep l le_rfl
  refine ⟨j,g,hj,hg,?_⟩
  change Pth O (z 0) (ordinaryPx (T.φ (n+l) a) ((y:ℂ)*I))
    (concatenate (z 0) (fun m=>(W m).Φ∘g m) l)∧_
  have hLast:z l=ordinaryPx (T.φ (n+l) a) ((y:ℂ)*I):=by dsimp[z];rw[T.residue_last n l a]
  rw[←hLast]
  exact ⟨hP,hBp⟩

end GeneralMultibrot.ActualPhaseAB10
