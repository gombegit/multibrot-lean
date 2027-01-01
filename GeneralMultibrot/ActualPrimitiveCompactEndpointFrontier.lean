/- Genuine endpoint-frontier identification for a completed physical
gap path. Only actual disjointness of its interior from a chosen
closed disk is used; no assumed boundary access. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
@[expose] public section
noncomputable section
open Set Topology Metric Filter Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
namespace GeneralMultibrot.ActualPrimitiveRawSameCompact
theorem completed_start_frontier {A B:Set ℂ}{γ:C(I₀,ℂ)}
    (hA:IsClosed A)(hD:Disjoint B A)(h0:γ 0∈A)
    (hγ:∀t:I₀,t≠0→t≠1→γ t∈B):γ 0∈frontier A:=by
  rw [frontier,hA.closure_eq]
  refine ⟨h0,?_⟩
  intro hInt
  have hO:IsOpen (γ⁻¹' interior A):=isOpen_interior.preimage γ.continuous
  have hN:γ⁻¹' interior A∈𝓝 (0:I₀):=hO.mem_nhds hInt
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.1 hN
  let s:=min (ε/2) (1/2)
  have hs:0<s:=lt_min (half_pos hε) (by norm_num)
  have hs1:s<1:=(min_le_right _ _).trans_lt (by norm_num)
  let t:I₀:=⟨s,hs.le,hs1.le⟩
  have ht0:t≠0:=fun h=>hs.ne' (congrArg Subtype.val h)
  have ht1:t≠1:=fun h=>hs1.ne (congrArg Subtype.val h)
  have htB:t∈ball (0:I₀) ε:=by
    rw [mem_ball]
    change dist s 0<ε
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact disjoint_left.1 hD (hγ t ht0 ht1) (interior_subset (hBall htB))

theorem completed_finish_frontier {A B:Set ℂ}{γ:C(I₀,ℂ)}
    (hA:IsClosed A)(hD:Disjoint B A)(h1:γ 1∈A)
    (hγ:∀t:I₀,t≠0→t≠1→γ t∈B):γ 1∈frontier A:=by
  rw [frontier,hA.closure_eq]
  refine ⟨h1,?_⟩
  intro hInt
  have hO:IsOpen (γ⁻¹' interior A):=isOpen_interior.preimage γ.continuous
  have hN:γ⁻¹' interior A∈𝓝 (1:I₀):=hO.mem_nhds hInt
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.1 hN
  let s:=min (ε/2) (1/2)
  have hs:0<s:=lt_min (half_pos hε) (by norm_num)
  have hs1:s<1:=(min_le_right _ _).trans_lt (by norm_num)
  let t:I₀:=⟨1-s,(sub_pos.2 hs1).le,(sub_lt_self 1 hs).le⟩
  have ht0:t≠0:=fun h=>(sub_pos.2 hs1).ne' (congrArg Subtype.val h)
  have ht1:t≠1:=fun h=>(sub_lt_self 1 hs).ne (congrArg Subtype.val h)
  have htB:t∈ball (1:I₀) ε:=by
    rw [mem_ball]
    change dist (1-s) 1<ε
    rw [Real.dist_eq,show 1-s-1= -s by ring,abs_neg,abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact disjoint_left.1 hD (hγ t ht0 ht1) (interior_subset (hBall htB))
end GeneralMultibrot.ActualPrimitiveRawSameCompact
#print axioms GeneralMultibrot.ActualPrimitiveRawSameCompact.completed_start_frontier
#print axioms GeneralMultibrot.ActualPrimitiveRawSameCompact.completed_finish_frontier
