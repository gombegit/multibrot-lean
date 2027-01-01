/- One null set for every compact actual vertical slab: finite contacts,
noncritical inverse-chart real projection, and no parameter seam. -/
module
public import GeneralMultibrot.ActualALEscapeNullRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualPrimitiveRectangleContacts
open GeneralMultibrot.ActualALEscapeNullRegistry
namespace GeneralMultibrot.ActualALRegularLabelNull
set_option maxHeartbeats 1200000
theorem actual_regular_label_null {m:ℕ}{q:ℂ→ℂ}{O:Set ℂ}
    (hO:IsOpen O)(hq:DifferentiableOn ℂ q O)(hi:InjOn q O)
    (C:Fin m→ℝ→ℂ)(hC:∀i t,DifferentiableAt ℝ (C i) t):
    let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
    ∃E:Set ℝ,MeasurableSet E∧volume E=0∧
      ∀x∉E,
        (∀i, ∀t∈Icc (0:ℝ) 1,C i t∈Q.target→(Q.symm (C i t)).re=x→
          t∈Ioo (0:ℝ) 1∧deriv (fun v:ℝ=>(Q.symm (C i v)).re) t≠0)∧
        ∀a b:ℝ,(∀y∈Icc a b,((x:ℂ)+(y:ℂ)*I)∈O)→
          {y∈Icc a b|∃i,q ((x:ℂ)+(y:ℂ)*I)∈C i '' Icc 0 1}.Finite:=by
  classical
  let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
  have hTarget:Q.target=q '' O:=by simp [Q]
  have hInv:DifferentiableOn ℂ Q.symm Q.target:=by
    rw [hTarget]
    exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hq hO hi
  let g:Fin m→ℝ→ℝ:=fun i t=>(Q.symm (C i t)).re
  let S:Fin m→Set ℝ:=fun i=>(C i)⁻¹' Q.target
  have hDiff(i:Fin m):∀t∈S i,DifferentiableAt ℝ (g i) t:=by
    intro t ht
    have hI:=hInv.differentiableAt (Q.open_target.mem_nhds ht)
    have hIR:DifferentiableAt ℝ Q.symm (C i t):=hI.restrictScalars ℝ
    exact Complex.reCLM.differentiableAt.comp t (hIR.comp t (hC i t))
  let N:Set ℝ:=⋃i,g i '' {t∈S i|deriv (g i) t=0}
  have hNull(i:Fin m):volume (g i '' {t∈S i|deriv (g i) t=0})=0:=
    real_critical_values_null (hDiff i)
  have hN:volume N=0:=by
    apply le_antisymm _ bot_le
    calc
      volume N≤∑'i,volume (g i '' {t∈S i|deriv (g i) t=0}):=measure_iUnion_le _
      _=0:=by simp only [hNull,tsum_zero]
  let B:Set ℝ:=⋃i,{g i 0,g i 1}
  have hBfin:B.Finite:=Set.finite_iUnion fun i=>by simp
  have hB:volume B=0:=hBfin.measure_zero volume
  obtain ⟨P,hP,hPfin⟩:=actual_finite_open_lift_contour_contacts hO hq hi C hC
  let E:=toMeasurable volume (N∪B∪P)
  have hE:volume (N∪B∪P)=0:=by
    apply le_antisymm _ bot_le
    calc
      volume (N∪B∪P)≤volume (N∪B)+volume P:=measure_union_le _ _
      _≤(volume N+volume B)+volume P:=add_le_add_left (measure_union_le _ _) _
      _=0:=by rw [hN,hB,hP];simp
  refine ⟨E,measurableSet_toMeasurable _ _,(measure_toMeasurable (μ:=volume) _).trans hE,?_⟩
  intro x hx
  have hxU:x∉N∪B∪P:=fun h=>hx (subset_toMeasurable volume _ h)
  refine ⟨?_,hPfin x (fun h=>hxU (Or.inr h))⟩
  intro i t ht hT he
  have hzero:t≠0:=by
    intro h
    subst t
    exact hxU (Or.inl (Or.inr (mem_iUnion.2 ⟨i,mem_insert_iff.2 (Or.inl he.symm)⟩)))
  have hone:t≠1:=by
    intro h
    subst t
    exact hxU (Or.inl (Or.inr (mem_iUnion.2 ⟨i,mem_insert_iff.2 (Or.inr (mem_singleton_iff.2 he.symm))⟩)))
  refine ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm hzero),lt_of_le_of_ne ht.2 hone⟩,?_⟩
  intro hz
  exact hxU (Or.inl (Or.inl (mem_iUnion.2 ⟨i,t,⟨hT,hz⟩,he⟩)))
end GeneralMultibrot.ActualALRegularLabelNull
