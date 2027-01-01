/- Compose the genuine one-step inverse branches around any complete
marked periodic orbit. The same stabilized depth is used throughout;
all critical values are excluded by absolute nonreturn. -/
module
public import GeneralMultibrot.ActualClusterStarInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualClusterStar GeneralMultibrot.ActualClusterStarInverse
namespace GeneralMultibrot.ActualClusterReturn
set_option maxHeartbeats 2000000

theorem cluster_map_iterate {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n k:ℕ):
    MapsTo ((criticalIter d c)^[k]) (clusterStar hd c Q R (n+k) b)
      (clusterStar hd c Q R n ((criticalIter d c)^[k] b)):=by
  induction k generalizing n with
  | zero=>simp;exact mapsTo_id _
  | succ k ih=>
    intro z hz
    rw [show n+k.succ=n+1+k by omega] at hz
    have hF:=ih (n+1) hz
    rw [iterate_succ_apply',iterate_succ_apply']
    exact clusterStar_forward hd hQ hc ((vertices_forward hd hQ hc).iterate k hb) hR n hF

theorem actual_cluster_inverse_iterate {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:b∈markedVertices d hd c Q){R:ℝ}(hR:0<R)(n:ℕ)(hS:StableDepth hd c Q R n)
    (hEscape:∀y∈markedVertices d hd c Q,c∉clusterStar hd c Q R n y)(k:ℕ):
    let F:=criticalIter d c
    let y:=F^[k] b
    let V:=clusterStar hd c Q R n y
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G V∧
      (∀w∈V,F^[k] (G w)=w)∧G y=b∧
      MapsTo G V (clusterStar hd c Q R n b)∧
      ∀w∈clusterStar hd c Q R (n+k) b,G (F^[k] w)=w:=by
  induction k with
  | zero=>
    dsimp only
    simp only [iterate_zero,id_eq,Nat.add_zero]
    exact ⟨id,differentiableOn_id,fun _ _=>rfl,rfl,mapsTo_id _,fun _ _=>rfl⟩
  | succ k ih=>
    dsimp only at ih ⊢
    let F:=criticalIter d c
    let x:=F^[k] b
    have hx:x∈markedVertices d hd c Q:=(vertices_forward hd hQ hc).iterate k hb
    obtain ⟨G,hG,hGLeft,hGx,hGMap,hGRight⟩:=ih
    obtain ⟨H,hH,hHLeft,hHx,hHMap,hHRight⟩:=
      actual_cluster_inverse_step hd hQ hc hx hR n hS (hEscape (F x) (vertices_forward hd hQ hc hx))
    have hY:F^[k.succ] b=F x:=iterate_succ_apply' F k b
    refine ⟨G∘H,?_,?_,?_,?_,?_⟩
    · rw [hY];exact hG.comp hH hHMap
    · intro w hw
      rw [hY] at hw
      change F^[k.succ] (G (H w))=w
      rw [iterate_succ_apply',hGLeft (H w) (hHMap hw)]
      exact hHLeft w hw
    · change G (H (F^[k.succ] b))=b
      rw [hY,hHx,hGx]
    · rw [hY];exact hGMap.comp hHMap
    · intro w hw
      change G (H (F^[k.succ] w))=w
      rw [iterate_succ_apply']
      have hMap:F^[k] w∈clusterStar hd c Q R (n+1) x:=
        cluster_map_iterate hd hQ hc hb hR (n+1) k (by rwa [show n+1+k=n+k.succ by omega])
      rw [hHRight _ hMap]
      exact hGRight w (clusterStar_antitone hd hQ hc hR (by omega) hw)

end GeneralMultibrot.ActualClusterReturn
