/- Literal finite-depth physical descendant piece. A local low bush
bridge avoiding its immediate child's collars stays in the ancestor
piece, after choosing a sufficiently thin inner ordinary collar.
The proof uses actual ancestor residues and B9 pairwise collar
disjointness, not an abstract descendant tree. -/
module
public import GeneralMultibrot.ActualPhaseAB10LocalBridge
public import GeneralMultibrot.ActualOrdinaryExteriorMonotone
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3400000

def descendantPiece {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n l:ℕ)(a:Fin (T.p (n+l)))(rO rI:ℝ):Set ℂ:=
  roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) rO\
    ⋃v:{v:Fin (T.p (n+l))//T.residue n l v 0=T.residue n l a 0},
      roundInside (T.K (n+l) v) (T.θ (n+l) v) rI

lemma round_radius_mono {K:Set ℂ}{θ:ℂ→ℂ}{r s:ℝ}(h:r≤s):
    roundInside K θ r⊆roundInside K θ s:=by
  rintro z (hz|hz)
  · exact Or.inl hz
  · exact Or.inr ⟨hz.1,hz.2.trans_le h⟩

theorem actual_residue_between {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(n l:ℕ)(a:Fin (T.p (n+l)))
    {j k:ℕ}(hjk:j≤k):
    T.K (n+k) (T.residue n l a k)⊆T.K (n+j) (T.residue n l a j):=by
  let K:=fun m:ℕ=>T.K (n+m) (T.residue n l a m)
  have hA:Antitone K:=antitone_nat_of_succ_le (by
    intro m
    obtain ⟨j,hj⟩:=T.residue_child n l a m
    change T.K (n+m+1) (T.residue n l a (m+1))⊆T.K (n+m) (T.residue n l a m)
    rw[←hj]
    exact M.nest _ _ _)
  exact hA hjk

theorem actual_local_piece_in_descendant_piece {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)
    {n l m:ℕ}(hm:m<l)(a:Fin (T.p (n+l)))
    {t r aChild rO rI:ℝ}(hrO:r≤rO)(hrR:r≤R₀)(hiR:rI≤R₀)(hiChild:rI≤aChild)
    (hThin:Lower (T.K (n+m) (T.residue n l a m))
      (T.P (n+m) (T.idx (n+m) (T.residue n l a m))) t⊆
      roundInside (T.K (n+m) (T.residue n l a m)) (T.θ (n+m) (T.residue n l a m)) r):
    PhysicalLowPiece (T.K (n+m) (T.residue n l a m))
      (T.P (n+m) (T.idx (n+m) (T.residue n l a m))) t
      (fun j:Fin (T.q (n+m))=>T.K (n+m+1) (T.child (n+m) (T.residue n l a m) j))
      (fun j:Fin (T.q (n+m))=>T.θ (n+m+1) (T.child (n+m) (T.residue n l a m) j)) aChild
      ⊆descendantPiece T n l a rO rI:=by
  let i:=T.residue n l a m
  intro z hz
  have hZ: z∈roundInside (T.K (n+m) i) (T.θ (n+m) i) r:=hThin hz.1
  have hNest:=actual_residue_between T M n l a (j:=0) (k:=m) (Nat.zero_le m)
  have h₀:z∈roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) rO:=by
    have H:=actual_round_inside_mono (T.flower_geometry hc (n+m) i).1 hNest
      (T.exterior (n+m) i) (T.exterior n (T.residue n l a 0)) hZ
    exact round_radius_mono hrO H
  refine ⟨h₀,?_⟩
  intro h
  obtain ⟨v,hv⟩:=mem_iUnion.1 h
  let i':=T.residue n l v.val m
  have hNv:=actual_residue_between T M n l v.val (j:=m) (k:=l) hm.le
  rw[T.residue_last n l v.val] at hNv
  have hV:z∈roundInside (T.K (n+m) i') (T.θ (n+m) i') rI:=
    actual_round_inside_mono (T.flower_geometry hc (n+l) v.val).1 hNv
      (T.exterior (n+l) v.val) (T.exterior (n+m) i') hv
  by_cases hEq:i'=i
  · obtain ⟨k,hk⟩:=T.residue_child n l v.val m
    have hN:=actual_residue_between T M n l v.val (j:=m+1) (k:=l) (by omega)
    rw[T.residue_last n l v.val,←hk] at hN
    have hChild:z∈roundInside (T.K (n+m+1) (T.child (n+m) i' k))
      (T.θ (n+m+1) (T.child (n+m) i' k)) rI:=
      actual_round_inside_mono (T.flower_geometry hc (n+l) v.val).1 hN
        (T.exterior (n+l) v.val) (T.exterior (n+m+1) (T.child (n+m) i' k)) hv
    rw[hEq] at hChild
    exact hz.2 (mem_iUnion.2 ⟨k,round_radius_mono hiChild hChild⟩)
  · have hPos:0<n+m:=by
      by_contra! H
      have hm0:m=0:=by omega
      subst m
      exact hEq v.property
    exact disjoint_left.1 (M.positive_level_collars hPos (Ne.symm hEq))
      (round_radius_mono hrR hZ) (round_radius_mono hiR hV)

end GeneralMultibrot.ActualPhaseAB10
