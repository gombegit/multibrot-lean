/- Finite exceptional primitive boundary parameters need no separate
chart estimate. A nontrivial compact connected plane set has no
isolated boundary points, and a closed-ball bound on the remaining
boundary implies the identical bound on the whole compact set. -/
module
public import GeneralMultibrot.PeriodicLandingMonodromy
public import GeneralMultibrot.ActualRepellingColandingLocus
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
set_option maxHeartbeats 1300000

theorem actual_nontrivial_closed_connected_boundary_no_isolated {N:Set ℂ}
    (hN:IsClosed N)(hConn:IsPreconnected N)(hNon:N.Nontrivial)
    {c:ℂ}(hc:c∈frontier N){r:ℝ}(hr:0<r):
    ∃z∈frontier N,z∈ball c r∧z≠c:=by
  by_contra h
  push_neg at h
  have hcN:c∈N:=hN.closure_eq ▸ frontier_subset_closure hc
  have hcI:c∉interior N:=(hN.frontier_eq ▸ hc).2
  let P:=ball c r\{c}
  have hP:IsPreconnected P:=isPreconnected_punctured_ball c hr
  have hCover:P⊆interior N∪Nᶜ:=by
    intro z hz
    by_cases hzN:z∈N
    · left
      by_contra hzI
      have hzF:z∈frontier N:=hN.frontier_eq.symm ▸ ⟨hzN,hzI⟩
      exact hz.2 (by simpa using h z hzF hz.1)
    · exact Or.inr hzN
  have hDis:Disjoint (interior N) Nᶜ:=disjoint_left.2 (fun z hz hz' =>hz' (interior_subset hz))
  rcases IsPreconnected.subset_or_subset isOpen_interior hN.isOpen_compl hDis hCover hP with hAll|hNone
  · apply hcI
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (ball_mem_nhds _ hr) ?_)
    intro z hz
    by_cases he:z=c
    · exact he.symm ▸ hcN
    · exact interior_subset (hAll ⟨hz,he⟩)
  · let U:=ball c (r/2)
    let V:={z:ℂ|r/2<dist z c}
    have hUo:IsOpen U:=isOpen_ball
    have hVo:IsOpen V:=isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hUV:Disjoint U V:=disjoint_left.2 (fun z hz hz'=>not_lt_of_ge (mem_ball.1 hz).le hz')
    have hNcover:N⊆U∪V:=by
      intro z hz
      by_cases he:z=c
      · left;subst z;exact mem_ball_self (by positivity)
      · right
        have hFar:r≤dist z c:=by
          by_contra! hf
          exact hNone ⟨mem_ball.2 hf,he⟩ hz
        exact lt_of_lt_of_le (by linarith) hFar
    rcases IsPreconnected.subset_or_subset hUo hVo hUV hNcover hConn with hIn|hOut
    · obtain ⟨x,hx,y,hy,hxy⟩:=hNon
      have hEq(z:ℂ)(hz:z∈N):z=c:=by
        by_contra hne
        exact hNone ⟨ball_subset_ball (by linarith) (hIn hz),hne⟩ hz
      exact hxy ((hEq x hx).trans (hEq y hy).symm)
    · have he:=hOut hcN
      change r/2<dist c c at he
      simpa [dist_self,not_lt_of_ge (show 0≤r/2 by positivity)] using he

theorem actual_boundary_minus_finite_dense {N E:Set ℂ}(hN:IsClosed N)
    (hConn:IsPreconnected N)(hNon:N.Nontrivial)(hE:E.Finite):
    frontier N⊆closure (frontier N\E):=by
  intro c hc
  apply _root_.mem_closure_iff.2
  intro O hO hcO
  let O':=O∩(E\{c})ᶜ
  have hO':IsOpen O':=hO.inter (hE.sdiff.isClosed.isOpen_compl)
  have hcO':c∈O':=⟨hcO,by simp⟩
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.1 (hO'.mem_nhds hcO')
  obtain ⟨z,hzF,hzB,hzne⟩:=actual_nontrivial_closed_connected_boundary_no_isolated hN hConn hNon hc hr
  have hzO:=hB hzB
  exact ⟨z,hzO.1,hzF,fun hzE=>hzO.2 ⟨hzE, hzne⟩⟩

theorem actual_compact_whole_bound_of_regular_boundary {N E:Set ℂ}
    (hN:IsCompact N)(hConn:IsPreconnected N)(hNon:N.Nontrivial)(hE:E.Finite)
    {c:ℂ}{R:ℝ}(hR:0≤R)
    (hBound:frontier N\E⊆closedBall c R):
    N⊆closedBall c R:=by
  have hFr:frontier N⊆closedBall c R:=
    (actual_boundary_minus_finite_dense hN.isClosed hConn hNon hE).trans
      (closure_minimal hBound isClosed_closedBall)
  obtain ⟨z,hz,hMax⟩:=hN.exists_isMaxOn hNon.nonempty
    (show ContinuousOn (fun w:ℂ=>dist w c) N from
      (continuous_id.dist continuous_const).continuousOn)
  intro q hq
  by_contra hqFar
  have hFar:R<dist z c:=lt_of_lt_of_le (not_le.1 (fun hle=>hqFar (mem_closedBall.2 hle))) (hMax hq)
  have hzF:z∈frontier N:=by
    rw[hN.isClosed.frontier_eq]
    refine ⟨hz,?_⟩
    intro hzI
    obtain ⟨δ,hδ,hδB⟩:=Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzI)
    have hzNorm:0<‖z-c‖:=by rw[←dist_eq_norm];exact hR.trans_lt hFar
    let t:ℝ:=δ/(2*‖z-c‖)
    have ht:0<t:=by positivity
    let w:=z+(t:ℂ)*(z-c)
    have hw:dist w z<δ:=by
      rw[dist_eq_norm,show w-z=(t:ℂ)*(z-c) by dsimp[w];ring,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      calc
        t*‖z-c‖=δ/2:=by dsimp[t];field_simp [hzNorm.ne']
        _<δ:=by linarith
    have hwN:w∈N:=hδB (mem_ball.2 hw)
    have hMax':dist w c≤dist z c:=hMax hwN
    rw[dist_eq_norm,show w-c=(1+(t:ℂ))*(z-c) by dsimp[w];ring,
      norm_mul,show (1+(t:ℂ))=((1+t:ℝ):ℂ) by push_cast;rfl,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),dist_eq_norm] at hMax'
    have hPos:0<t*‖z-c‖:=mul_pos ht hzNorm
    nlinarith
  exact not_lt_of_ge (mem_closedBall.1 (hFr hzF)) hFar

end GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
