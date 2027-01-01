/-  The actual B10 physical piece sits inside the literal χ piece
with strict margins. In particular the excluded ordinary inner
radius is taken STRICTLY greater than the desired χ-hole radius;
no endpoint clamp or metric monotonicity in a false host is used. -/
module
public import GeneralMultibrot.ActualB13CalibratedQCChartSideAnnulus
public import GeneralMultibrot.ActualB13AllAccessLastMetricPaths
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveRoundHost
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_closed_ordinary_sublevel_strict_round
    {K:Set ℂ}{θ:ℂ→ℂ}{r R:ℝ}(h:r<R):
    ActualPrimitiveRoundHost.closedOrdinaryDisk K θ r ⊆
      ActualCircleEnergySeparation.roundInside K θ R:=by
  intro z hz
  by_cases hK:z∈K
  · exact Or.inl hK
  · refine Or.inr ⟨hK,?_⟩
    have hN:‖θ z‖≤r:=by
      simpa only[ActualPrimitiveRoundHost.closedOrdinaryDisk,ActualPrimitiveRoundHost.radius,
        mem_setOf_eq,if_neg hK] using hz
    exact hN.trans_lt h

theorem actual_descendant_piece_sub_literal_χ_piece
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (χ:∀n i,ℂ≃ₜℂ)(n l:ℕ)(v:Fin (T.p (n+l)))
    {r Λ Rχ rO rI:ℝ}(hΛ:0<Λ)(hr:0<r)
    (hO:rO≤Rχ*(r/Λ))(hI:Rχ*(1/r)<rI)
    (hParent:{z:ℂ|‖χ n (T.residue n l v 0) z‖<r/Λ}=
      ActualCircleEnergySeparation.roundInside (T.K n (T.residue n l v 0))
        (T.θ n (T.residue n l v 0)) (Rχ*(r/Λ)))
    (hChild:∀w:Fin (T.p (n+l)),{z:ℂ|‖χ (n+l) w z‖≤1/r}=
      ActualPrimitiveRoundHost.closedOrdinaryDisk (T.K (n+l) w) (T.θ (n+l) w) (Rχ*(1/r))):
    descendantPiece T n l v rO rI⊆
      {z:ℂ|Λ*‖χ n (T.residue n l v 0) z‖<r ∧
        ∀w:Fin (T.p (n+l)),T.residue n l w 0=T.residue n l v 0→1/r<‖χ (n+l) w z‖}:=by
  intro z hz
  have hZ:z∈ActualCircleEnergySeparation.roundInside (T.K n (T.residue n l v 0))
      (T.θ n (T.residue n l v 0)) (Rχ*(r/Λ)):=round_radius_mono hO hz.1
  have hχ:‖χ n (T.residue n l v 0) z‖<r/Λ:=(Set.ext_iff.mp hParent z).mpr hZ
  refine ⟨by simpa only[mul_comm Λ,lt_div_iff₀ hΛ] using hχ,?_⟩
  intro w hw
  by_contra he
  have hIn:‖χ (n+l) w z‖≤1/r:=le_of_not_gt he
  have hC:z∈ActualPrimitiveRoundHost.closedOrdinaryDisk (T.K (n+l) w)
      (T.θ (n+l) w) (Rχ*(1/r)):=hChild w ▸ hIn
  have hD:=actual_closed_ordinary_sublevel_strict_round hI hC
  exact hz.2 (mem_iUnion.2 ⟨⟨w,hw⟩,hD⟩)

theorem actual_side_piece_sub_literal_χ_last
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (χ:∀n i,ℂ≃ₜℂ)(n:ℕ)(i:Fin (T.p n))
    {r Λ Rχ rO c₁:ℝ}(hΛ:0<Λ)(hr:0<r)
    (hO:rO≤Rχ*(r/Λ))
    (hParent:{z:ℂ|‖χ n i z‖<r/Λ}=
      ActualCircleEnergySeparation.roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ))):
    sidePiece T n i rO c₁ r⊆
      {z:ℂ|Λ*‖χ n i z‖<r ∧
        ∀j:Fin (T.q n),c₁*Metric.diam (T.K (n+1) (T.child n i j))/r <
          ‖z-orbitMark T (n+1) (T.child n i j)‖}:=by
  intro z hz
  have hχ:‖χ n i z‖<r/Λ:=(Set.ext_iff.mp hParent z).mpr (round_radius_mono hO hz.1)
  refine ⟨by simpa only[mul_comm Λ,lt_div_iff₀ hΛ] using hχ,?_⟩
  intro j
  by_contra he
  have hD:z∈closedBall (orbitMark T (n+1) (T.child n i j))
      (c₁*Metric.diam (T.K (n+1) (T.child n i j))/r):=by
    rw[mem_closedBall,dist_eq]
    exact le_of_not_gt he
  exact hz.2 (mem_iUnion.2 ⟨j,hD⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
