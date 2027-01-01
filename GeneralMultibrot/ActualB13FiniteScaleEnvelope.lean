/- Exact finite uniformity over bounded relative periods. No
absolute-period dependence enters the lower/upper scales. -/
module
public import GeneralMultibrot.CanonicalStripAutomorphism
@[expose] public section
noncomputable section
open Set
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 800000

theorem actual_positive_finite_scale_envelope {ι:Type*}[Fintype ι]
    (q:ι)(m H C:ι→ℝ)(hm:∀j,0<m j)(hH:∀j,0<H j)(hC:∀j,0<C j):
    ∃m₀ H₀ C₀:ℝ,0<m₀∧0<H₀∧0<C₀∧∀j,m₀≤m j∧H j≤H₀∧C j≤C₀:=by
  classical
  let s:=∑j:ι,(m j)⁻¹
  let H₀:=∑j:ι,H j
  let C₀:=∑j:ι,C j
  have hS:0<s:=by
    have hQ:(m q)⁻¹≤s:=Finset.single_le_sum
      (fun j _=>inv_nonneg.2 (hm j).le) (Finset.mem_univ q)
    exact (inv_pos.2 (hm q)).trans_le hQ
  have hH₀:0<H₀:=(hH q).trans_le (Finset.single_le_sum (fun j _=>(hH j).le) (Finset.mem_univ q))
  have hC₀:0<C₀:=(hC q).trans_le (Finset.single_le_sum (fun j _=>(hC j).le) (Finset.mem_univ q))
  refine ⟨s⁻¹,H₀,C₀,inv_pos.2 hS,hH₀,hC₀,?_⟩
  intro j
  have hJ:(m j)⁻¹≤s:=Finset.single_le_sum
    (fun j _=>inv_nonneg.2 (hm j).le) (Finset.mem_univ j)
  have hM:s⁻¹≤m j:=by
    have h:= (inv_le_inv₀ hS (inv_pos.2 (hm j))).2 hJ
    simpa using h
  exact ⟨hM,Finset.single_le_sum (fun j _=>(hH j).le) (Finset.mem_univ j),
    Finset.single_le_sum (fun j _=>(hC j).le) (Finset.mem_univ j)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
