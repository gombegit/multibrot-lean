/- Literal ball-contained subarc of a physical winding loop.
A point on the segment to a nearby exterior mark plus genuine
loop span guarantees a first-exit arc with length at least half
the span. Combining this with the shared ball density avoids any
unbounded-pocket contribution. -/
module
public import GeneralMultibrot.ActualRingLoopPhysicalSpan
public import GeneralMultibrot.ActualLocalWeightedLoopLength
public import GeneralMultibrot.TauCeti.Topology.Order.Interval
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 1500000

theorem actual_ring_ball_subarc {γ:ℝ→ ℂ}(hγ:ContinuousOn γ (Icc (0:ℝ) 1))
    {p:ℂ}{r D:ℝ}(hD:0<D)
    {t₀ x y:ℝ}(h₀:t₀∈Icc (0:ℝ) 1)(hx:x∈Icc (0:ℝ) 1)(hy:y∈Icc (0:ℝ) 1)
    (hNear:dist (γ t₀) p≤r)(hSpan:D≤dist (γ x) (γ y)):
    ∃a b:ℝ,0≤a∧a≤b∧b≤1∧D/2≤dist (γ a) (γ b)∧
      ∀t∈Icc a b,γ t∈ball p (r+D):=by
  let L:=D/2
  have hL:0<L:=half_pos hD
  have hfar:∃u∈Icc (0:ℝ) 1,L≤dist (γ u) (γ t₀):=by
    by_cases H:L≤dist (γ x) (γ t₀)
    · exact ⟨x,hx,H⟩
    · refine ⟨y,hy,?_⟩
      have hT:=dist_triangle (γ x) (γ t₀) (γ y)
      rw [dist_comm (γ t₀) (γ y)] at hT
      dsimp[L] at H ⊢
      linarith
  obtain ⟨u,hu,hFar⟩:=hfar
  let σ:ℝ→ ℝ:=fun t=>t₀+(u-t₀)*t
  have hσc:Continuous σ:=by dsimp[σ];fun_prop
  have hσ:MapsTo σ (Icc (0:ℝ) 1) (Icc 0 1):=by
    intro t ht
    have H: (1-t)*t₀+t*u∈Icc (0:ℝ) 1:=
      (convex_Icc (0:ℝ) 1) h₀ hu (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert H using 1 <;> dsimp[σ] <;> ring
  have hσ0:σ 0=t₀:=by simp[σ]
  have hσ1:σ 1=u:=by dsimp[σ];ring
  let η:=γ∘σ
  have hηc:ContinuousOn η (Icc (0:ℝ) 1):=hγ.comp hσc.continuousOn hσ
  have hη0:η 0∈ball (γ t₀) L:=by change γ (σ 0)∈_;rw [hσ0];exact mem_ball_self hL
  have hη1:η 1∉ball (γ t₀) L:=by change γ (σ 1)∉_;rw [hσ1];exact not_lt.2 hFar
  obtain ⟨T,hT,hT0,hTout,hTcl,hBefore⟩:=isOpen_ball.exists_first_exit hηc hη0
    ⟨1,⟨zero_le_one,le_rfl⟩,hη1⟩
  have hEnd:dist (η T) (γ t₀)=L:=by
    have H:η T∈closedBall (γ t₀) L:=by rw [←closure_ball _ hL.ne'];exact hTcl
    exact le_antisymm (mem_closedBall.1 H) (not_lt.1 hTout)
  let a:=min t₀ (σ T)
  let b:=max t₀ (σ T)
  have hσT:=hσ hT
  have ha:0≤a:=le_min h₀.1 hσT.1
  have hb:b≤1:=max_le h₀.2 hσT.2
  have hab:a≤b:=(min_le_left _ _).trans (le_max_left _ _)
  have hSpan':L≤dist (γ a) (γ b):=by
    dsimp[a,b]
    rcases le_total t₀ (σ T) with H|H
    · rw [min_eq_left H,max_eq_right H,dist_comm];exact hEnd.ge
    · rw [min_eq_right H,max_eq_left H];exact hEnd.ge
  let J:=σ '' Icc 0 T
  have hJ:OrdConnected J:=(isPreconnected_Icc.image σ hσc.continuousOn).ordConnected
  have hJ₀:t₀∈J:=⟨0,⟨le_rfl,hT0.le⟩,hσ0⟩
  have hJT:σ T∈J:=⟨T,⟨hT0.le,le_rfl⟩,rfl⟩
  have hIJ:Icc a b⊆J:=hJ.uIcc_subset hJ₀ hJT
  have hInside:∀t∈Icc a b,γ t∈ball p (r+D):=by
    intro t ht
    obtain ⟨s,hs,rfl⟩:=hIJ ht
    change dist (η s) p<r+D
    have hDist:dist (η s) (γ t₀)≤L:=by
      rcases hs.2.eq_or_lt with he|hlt
      · rw [he,hEnd]
      · exact (mem_ball.1 (hBefore s ⟨hs.1,hlt⟩)).le
    have hTr:=dist_triangle (η s) (γ t₀) p
    dsimp[L] at hDist
    linarith
  exact ⟨a,b,ha,hab,hb,hSpan',hInside⟩

theorem actual_ring_weighted_loop_length {γ γ':ℝ→ ℂ}
    (hγ:ContinuousOn γ (Icc (0:ℝ) 1))(hγ':ContinuousOn γ' (Icc (0:ℝ) 1))
    (hDerivative:∀t∈Icc (0:ℝ) 1,HasDerivAt γ (γ' t) t)
    {p:ℂ}{r D:ℝ}(hD:0<D){t₀ x y:ℝ}(h₀:t₀∈Icc (0:ℝ) 1)
    (hx:x∈Icc (0:ℝ) 1)(hy:y∈Icc (0:ℝ) 1)
    (hNear:dist (γ t₀) p≤r)(hSpan:D≤dist (γ x) (γ y)):
    ENNReal.ofReal (D/2)≤∫⁻t in Ico (0:ℝ) 1,
      (ball p (r+D)).indicator (fun _=>(1:ℝ≥0∞)) (γ t)*‖γ' t‖ₑ:=by
  obtain ⟨a,b,ha,hab,hb,hDist,hInside⟩:=actual_ring_ball_subarc hγ hD h₀ hx hy hNear hSpan
  exact actual_local_weighted_subarc_length hγ hγ' hDerivative ha hab hb hDist hInside

end GeneralMultibrot.ActualCircleEnergySeparation
