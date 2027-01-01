/- Actual unbounded relative periods force diameter decay of the
entire nested physical satellite copies, over any fixed physical
initial center. Unlike an equality of a chosen pair alone, this
asserts shrinkage of every point of the actual survivor copy. -/
module
public import GeneralMultibrot.ActualUnboundedTailAllPriorRigidity
public import GeneralMultibrot.PreperiodicParameterLanding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualTailDelay GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualSatelliteRecordSubsequence GeneralMultibrot.ActualLimbRationalFiber
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualSibling21
namespace GeneralMultibrot.ActualUnboundedTailCopyShrinkage
set_option maxHeartbeats 2400000
variable [Deg:CuspDegree]

theorem actual_unbounded_physical_tower_small_copy
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {a b:ℂ}{base:ℕ}(T:PhysicalTower Deg.d Deg.hd E a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j):
    ∀ ε:ℝ,0<ε→∃ i:ℕ,∀ x∈(T.stage i).S.copy,∀ y∈(T.stage i).S.copy,‖x-y‖≤ε:=by
  let n:=towerPeriod base T.q
  let c:ℕ→ℂ:=fun i=>match i with
    | 0 => (T.stage 0).parent
    | j+1 => (T.stage j).S.center
  have hN:∀ j,n (j+1)=n j*T.q j:=fun _=>rfl
  have hcBase:IsCenter Deg.d (c 0) (n 0):=(T.stage 0).link.ha
  have hL:∀j,Link Deg.d (n j) (T.q j) (c j) (c (j+1)):=by
    intro j
    cases j with
    |zero=>exact (T.stage 0).link
    |succ j=>exact (T.actual_adjacent hE j).1
  obtain ⟨bExp,θ,C₀,Qord,hθ,hθ1,hb,hC₀,hOrd⟩:=
    actual_tail_all_prior_ordinary_triple_copy_estimate hcBase E hE
  obtain ⟨C,hC,Qmin,growth,hGrowth,hSize⟩:=actual_all_tail_record_triple_copies_of_ordinary
    hcBase E hE hΦ hθ hθ1 hb (by norm_num:0<(9/10:ℝ)) hC₀ hOrd
  intro ε hε
  obtain ⟨Q₀,hQ₀⟩:=eventually_atTop.1 (hGrowth.eventually_gt_atTop (4*C/ε))
  obtain ⟨j,hj,hQ,hRec,hTail,hPrev,hNext⟩:=actual_unbounded_tail_record_links
    n T.q c hcBase hN hL hU (max Q₀ Qmin) 2
  let Q:=T.q (j+1)
  let P:Stage Deg.hd E a (n j) (T.q j):=(T.stage j).S
  let S:Stage Deg.hd E a (n j*T.q j) Q:=(T.stage (j+1)).S
  have hQ0:Q₀≤Q:=(le_max_left _ _).trans hQ
  have hQmin:Qmin≤Q:=(le_max_right _ _).trans hQ
  have hk:T.q j≤Q:=(hRec j (by omega)).le
  let i:=j-1
  have hi:i+1=j:=by dsimp [i];omega
  let Older:Stage Deg.hd E a (n i) (T.q i):=(T.stage i).S
  have hOldPer:n j=n i*T.q i:=by rw [←hi,hN i]
  have hOldQ:T.q i≤Q:=(hRec i (by omega)).le
  have hOldTail:Tail Deg.d Q (n 0) (c 0) (n i) (c i):=
    actual_tail_prefix n T.q c hcBase hN hL Q i (fun l hl=>(hRec l (by omega)).le)
  have hOldLink:Link Deg.d (n i) (T.q i) (c i) (c j):=by rw [←hi];exact hL i
  have hOldCenter:Older.center=c j:=by rw [←hi] <;> rfl
  obtain ⟨A,hDiam⟩:=hSize Q (n j) (T.q j) hQmin hk (c j) (c (j+1)) (c (j+2)) a
    hTail hPrev hNext (n i) (T.q i) (c i) hOldPer hOldQ hOldTail hOldLink Older P S hOldCenter rfl rfl
  have hG:4*C/ε<growth Q:=hQ₀ Q hQ0
  have hG0:0<growth Q:=(by positivity:0<4*C/ε).trans hG
  have hBound:C*‖deriv A.ψ 0‖/growth Q≤ε:=by
    have hD:=actual_component_center_derivative_le_four Deg.hd A
    rw [div_lt_iff₀ hε] at hG
    rw [div_le_iff₀ hG0]
    nlinarith [mul_le_mul_of_nonneg_left hD hC.le]
  exact ⟨j+1,fun x hx y hy=>(hDiam x hx y hy).trans hBound⟩

theorem actual_unbounded_physical_tower_diam_zero
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {a b:ℂ}{base:ℕ}(T:PhysicalTower Deg.d Deg.hd E a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j):
    Tendsto (fun i:ℕ=>Metric.diam (T.stage i).S.copy) atTop (𝓝 (0:ℝ)):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i,hi⟩:=actual_unbounded_physical_tower_small_copy E hE hΦ T hU (ε/2) (half_pos hε)
  refine ⟨i,?_⟩
  intro j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.diam_nonneg]
  have hD:Metric.diam (T.stage j).S.copy≤ε/2:=by
    apply Metric.diam_le_of_forall_dist_le (half_pos hε).le
    intro x hx y hy
    rw [dist_eq_norm]
    exact hi x (T.nested hE hj hx) y (T.nested hE hj hy)
  exact hD.trans_lt (half_lt_self hε)

theorem actual_unbounded_physical_tower_singleton
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {a b:ℂ}{base:ℕ}(T:PhysicalTower Deg.d Deg.hd E a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j):
    (⋂i:ℕ,(T.stage i).S.copy)={a}:=by
  apply subset_antisymm
  · intro x hx
    rw [mem_singleton_iff]
    by_contra hne
    have hD:0<‖x-a‖:=norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨i,hi⟩:=actual_unbounded_physical_tower_small_copy E hE hΦ T hU (‖x-a‖/2) (half_pos hD)
    have h:=hi x (mem_iInter.1 hx i) a (T.member_left i)
    linarith
  · rintro x rfl
    exact mem_iInter.2 T.member_left

omit Deg in
/-- Canonical exterior charts are actual constructions, not hypotheses. -/
theorem actual_unbounded_satellite_tower_diam_zero {d base:ℕ}(hd:2≤d)
    {a b:ℂ}(T:PhysicalTower d hd (canonicalExteriorData d hd) a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j):
    Tendsto (fun i:ℕ=>Metric.diam (T.stage i).S.copy) atTop (𝓝 (0:ℝ)):=by
  letI : CuspDegree:=⟨d,hd⟩
  obtain ⟨Φ,hΦ⟩:=actual_parameter_extMap hd
  exact actual_unbounded_physical_tower_diam_zero (canonicalExteriorData d hd)
    (canonicalExteriorData_eq d hd) hΦ T hU

omit Deg in
theorem actual_unbounded_satellite_tower_singleton {d base:ℕ}(hd:2≤d)
    {a b:ℂ}(T:PhysicalTower d hd (canonicalExteriorData d hd) a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j):
    (⋂i:ℕ,(T.stage i).S.copy)={a}:=by
  letI : CuspDegree:=⟨d,hd⟩
  obtain ⟨Φ,hΦ⟩:=actual_parameter_extMap hd
  exact actual_unbounded_physical_tower_singleton (canonicalExteriorData d hd)
    (canonicalExteriorData_eq d hd) hΦ T hU

end GeneralMultibrot.ActualUnboundedTailCopyShrinkage
