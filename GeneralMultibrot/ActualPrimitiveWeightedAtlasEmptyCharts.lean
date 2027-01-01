/- Some finite atlas charts are empty in an actual physical copy.
The maximum argument only uses nonempty charts and never adds a
dummy physical point or chart. -/
module
public import GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveWeightedQuotientMaximum
namespace GeneralMultibrot.ActualPrimitiveWeightedAtlasEmptyCharts
set_option maxHeartbeats 2000000

theorem actual_finite_weighted_atlas_bound_allow_empty
    {I:Type*}[Fintype I]
    (O:I→Set ℂ)(Q:I→ℂ→ℂ)(w:I→ℂ→ℝ)(hO:∀i,IsOpen (O i))
    (hCompact:∀i,IsCompact (closure (O i)))
    (hCont:∀i,ContinuousOn (fun z=>‖Q i z‖*Real.exp (w i z)) (closure (O i)))
    {B M Wlo:ℝ}(hB:0<B)(hM:0<M)
    (hSmall:∀i z,z∈closure (O i)→‖Q i z‖≤M→‖Q i z‖*Real.exp (w i z)≤B)
    (hNoMax:∀i z,z∈O i→Q i z≠0→¬IsLocalMax (fun u=>‖Q i u‖*Real.exp (w i u)) z)
    (hTransfer:∀i z,z∈frontier (O i)→M<‖Q i z‖→
      ∃j,z∈O j∧‖Q i z‖≤M*‖Q j z‖∧M*Real.exp (w i z)<Real.exp (w j z))
    (hW:∀i z,z∈closure (O i)→Wlo≤w i z):
    ∀i z,z∈closure (O i)→‖Q i z‖≤B/Real.exp Wlo:=by
  classical
  intro i z hz
  let J := {j:I//(closure (O j)).Nonempty}
  letI:Fintype J:=Fintype.ofFinite J
  letI:Nonempty J:=⟨⟨i,⟨z,hz⟩⟩⟩
  have hTrans:∀j:J,∀x,x∈frontier (O j.val)→M<‖Q j.val x‖→
      ∃k:J,x∈O k.val∧‖Q j.val x‖≤M*‖Q k.val x‖∧M*Real.exp (w j.val x)<Real.exp (w k.val x):=by
    intro j x hx hM'
    obtain ⟨k,hk,hQ,hGap⟩:=hTransfer j.val x hx hM'
    exact ⟨⟨k,⟨x,subset_closure hk⟩⟩,hk,hQ,hGap⟩
  exact actual_finite_weighted_atlas_bound (fun j:J=>O j.val) (fun j=>Q j.val) (fun j=>w j.val)
    (fun j=>hO j.val) (fun j=>hCompact j.val) (fun j=>j.property) (fun j=>hCont j.val)
    hB hM (fun j=>hSmall j.val) (fun j=>hNoMax j.val) hTrans (fun j=>hW j.val) ⟨i,⟨z,hz⟩⟩ z hz
end GeneralMultibrot.ActualPrimitiveWeightedAtlasEmptyCharts
