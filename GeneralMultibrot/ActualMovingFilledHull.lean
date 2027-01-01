/-
Upper semicontinuity of actual filled planar compact curves under upper
Hausdorff convergence of their frontiers. Avoids any assumption of
continuous boundary extension off the marked ray pair.
-/
module
public import GeneralMultibrot.ActualOldGateArc
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
open Set Filter Topology Metric Function Complex TauCeti
namespace GeneralMultibrot.ActualMovingFilledHull
set_option maxHeartbeats 1200000

theorem not_bounded_compl_ball {R:ℝ}:¬Bornology.IsBounded (ball (0:ℂ) R)ᶜ:=by
  intro h
  have hh:=h.union (isBounded_ball (x:=(0:ℂ)) (r:=R))
  rw [compl_union_self] at hh
  exact NormedSpace.unbounded_univ ℝ ℂ hh

theorem compl_ball_preconnected {R:ℝ}(hR:0<R):IsPreconnected (ball (0:ℂ) R)ᶜ:=by
  rw [←interior_closedBall (0:ℂ) hR.ne',←closure_compl]
  exact (TauCeti.isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) (0:ℂ) R).isConnected.isPreconnected.closure

theorem filled_hull_moving_disjoint_neighborhood {ι:Type*}{l:Filter ι}{K:ι→Set ℂ}{K₀:Set ℂ}
    (hK:IsCompact K₀)(hMove:∀ε>0,∀ᶠ i in l,K i⊆thickening ε K₀)
    {z₀:ℂ}(hz:z₀∉filledHull K₀):
    ∃δ>0,∀ᶠ i in l,Disjoint (filledHull (K i)) (ball z₀ δ):=by
  let W:=connectedComponentIn K₀ᶜ z₀
  have hz' : z₀∈K₀ᶜ:=fun h=>hz (subset_filledHull h)
  have hzW:z₀∈W:=mem_connectedComponentIn hz'
  have hWo:IsOpen W:=hK.isClosed.isOpen_compl.connectedComponentIn
  have hWu:¬Bornology.IsBounded W:=fun h=>hz (mem_filledHull_iff.mpr h)
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.1 hWo _ hzW
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:ℂ)
  let M:=max 1 (R+1)
  have hM:0<M:=lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKM:K₀⊆ball (0:ℂ) M:=
    hR.trans (closedBall_subset_ball (by dsimp [M];linarith [le_max_right 1 (R+1)]))
  have hWt:∃ w∈W,w∈(ball (0:ℂ) M)ᶜ:=by
    by_contra! h
    exact hWu (isBounded_ball.subset (fun w hw=>not_not.mp (h w hw)))
  obtain ⟨w,hwW,hwOut⟩:=hWt
  have hWc:IsConnected W:=⟨⟨z₀,hzW⟩,isPreconnected_connectedComponentIn⟩
  have hp:= (hWo.isConnected_iff_isPathConnected.1 hWc).joinedIn z₀ hzW w hwW
  let γ:=hp.somePath
  let P:=range γ
  have hPc:IsCompact P:=isCompact_range γ.continuous
  have hPW:P⊆W:=range_subset_iff.2 hp.somePath_mem
  have hzP:z₀∈P:=⟨0,γ.source⟩
  have hwP:w∈P:=⟨1,γ.target⟩
  let Q:=(closedBall z₀ (r/2)∪P)∪(ball (0:ℂ) M)ᶜ
  have hQcl:IsClosed Q:=(isClosed_closedBall.union hPc.isClosed).union isOpen_ball.isClosed_compl
  have hQconn:IsPreconnected Q:=
    (((convex_closedBall z₀ (r/2)).isPreconnected.union _ (mem_closedBall_self (half_pos hr).le) hzP
      (isPreconnected_range γ.continuous)).union _ (Or.inr hwP) hwOut (compl_ball_preconnected hM))
  have hQdis:K₀⊆Qᶜ:=by
    intro x hx hxQ
    have hW:W⊆K₀ᶜ:=connectedComponentIn_subset _ _
    rcases hxQ with (hxB|hxP)|hxOut
    · exact hW (hBall (closedBall_subset_ball (half_lt_self hr) hxB)) hx
    · exact hW (hPW hxP) hx
    · exact hxOut (hKM hx)
  obtain ⟨ε,hε,hE⟩:=hK.exists_thickening_subset_open hQcl.isOpen_compl hQdis
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hMove ε hε] with i hi
  have hQi:Q⊆(K i)ᶜ:=by
    intro x hx hxK
    exact hE (hi hxK) hx
  refine Set.disjoint_left.2 (fun x hx hxB=>?_ )
  have hxQ:x∈Q:=Or.inl (Or.inl (ball_subset_closedBall hxB))
  have hB:= (mem_filledHull_iff.mp hx).subset
    (hQconn.subset_connectedComponentIn hxQ hQi)
  exact not_bounded_compl_ball (hB.subset (fun _ h=>Or.inr h))

theorem filled_hull_moving_inside_compact {ι:Type*}{l:Filter ι}{K:ι→Set ℂ}{K₀ V:Set ℂ}
    (hK:IsCompact K₀)(hMove:∀ε>0,∀ᶠ i in l,K i⊆thickening ε K₀)
    (hVo:IsOpen V)(hVb:Bornology.IsBounded V)(hVf:IsPreconnected Vᶜ)(hKV:K₀⊆V):
    ∃C:Set ℂ,IsCompact C∧C⊆V∧∀ᶠ i in l,filledHull (K i)⊆C:=by
  obtain ⟨ε,hε,hE⟩:=hK.exists_cthickening_subset_open hVo hKV
  let D:=cthickening ε K₀
  let C:=filledHull D
  have hD:IsCompact D:=Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  have hUnb:¬Bornology.IsBounded Vᶜ:=by
    intro h
    have he:=h.union hVb
    rw [compl_union_self] at he
    exact NormedSpace.unbounded_univ ℝ ℂ he
  have hC:IsCompact C:=Metric.isCompact_of_isClosed_isBounded hD.isClosed.isClosed_filledHull (isBounded_filledHull.mpr hD.isBounded)
  have hCV:C⊆V:=by
    have h:=filledHull_mono hE
    rwa [filledHull_eq_self hVf hUnb] at h
  exact ⟨C,hC,hCV,(hMove ε hε).mono (fun i hi=>filledHull_mono (hi.trans (thickening_subset_cthickening _ _)))⟩

end GeneralMultibrot.ActualMovingFilledHull
