/- The original entire positive postcritical orbit is in the true
flower family at every tower level. Hence the actual selected
normalized physical projections avoid it, including all phases,
not only their own immediate child. -/
module
public import GeneralMultibrot.ActualPhaseAB10FinitePiecePaths
public import GeneralMultibrot.ActualNormalizedParentProjectionGlobalGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3000000

def postcritical (d:ℕ)(c:ℂ):Set ℂ:=range (fun k:ℕ=>(criticalIter d c)^[k+1] 0)

theorem actual_postcritical_in_tower_flowers {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ):postcritical d c⊆⋃i:Fin (T.p n),T.K n i:=by
  rintro z ⟨k,rfl⟩
  let f:=criticalIter d c
  let N:=T.p (n+1)
  have hN:0<N:=T.p_pos (n+1)
  let u:Fin N:=⟨k%N,Nat.mod_lt _ hN⟩
  obtain ⟨i,j,he⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) u
  have hInv:MapsTo (f^[N]) (littleFill (T.L (n+1))) (littleFill (T.L (n+1))):=
    fun z hz=>littleFill_return_invariant _ hz
  have h0:(f^[N*(k/N)]) 0∈littleFill (T.L (n+1)):=by
    rw[iterate_mul]
    exact (hInv.iterate (k/N)) (T.G (n+1)).zero
  have hRe:k+1=(u.val+1)+N*(k/N):=by
    dsimp[u]
    have H:=Nat.mod_add_div k N
    omega
  refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨j,?_⟩⟩
  change (f^[k+1]) 0∈(f^[j.val*T.p n+i.val+1]) '' littleFill (T.L (n+1))
  have hu:j.val*T.p n+i.val=u.val:=congrArg Fin.val he
  refine ⟨(f^[N*(k/N)]) 0,h0,?_⟩
  rw[hu,←iterate_add_apply,←hRe]

theorem LocalStrips.Φ_avoid_postcritical {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    {T:Tower hd c b B}(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)
    {n:ℕ}{i:Fin (T.p n)}{θ C:ℝ}(W:LocalStrips T n i θ C):
    MapsTo W.Φ (ball (0:ℂ) 1) (postcritical d c)ᶜ:=by
  have hDis:Pairwise (Disjoint on fun j:Fin (T.p n)=>T.K n j):=by
    intro j k hne
    exact (M.disjoint n hne).mono
      (by rw[(M.jordan n j).2];exact subset_union_left)
      (by rw[(M.jordan n k).2];exact subset_union_left)
  have hV:∀j:Fin (T.p n),T.K n j⊆(outer d c 1)ᶜ:=by
    intro j z hz
    have H:=actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n) (show (0:ℝ)<1 by norm_num)
      (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n) j
    have Hz:=H.2.2.2.2.2.2 hz
    exact fun h=>connectedComponentIn_subset _ _ Hz (Or.inr h)
  have H:=actual_normalized_parent_projection_global_gap (V:=(outer d c 1)ᶜ)
    (fun j:Fin (T.p n)=>T.K n j) (fun j:Fin (T.p (n+1))=>T.K (n+1) j)
    (T.child_subset hc n) hDis i W.A W.D hV
  intro u hu hBad
  have hProj:=H (W.cover.maps hu)
  exact hProj.2 (actual_postcritical_in_tower_flowers T (n+1) hBad)

end GeneralMultibrot.ActualPhaseAB10
