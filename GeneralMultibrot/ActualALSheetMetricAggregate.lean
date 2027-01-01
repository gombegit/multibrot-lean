/- Reconstructed AL S4/8.1 sheet metric assembly. Finite selected
physical sheets are the actual ones in a common complete analytic
sheet census; their individual true trim-area and support are
supplied by ActualMarkedFullSheetGain/ActualMarkedLocalSheetGain.
Only the local selected sheet count is charged, never the absolute
return degree. Fresh checker pending. -/
module
public import GeneralMultibrot.ActualMarkedLocalSheetGain
public import GeneralMultibrot.CanonicalActualStarFlowGain
public import GeneralMultibrot.ActualALMetricStarRegistry
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory Complex
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.FoliatedRectangleFlow.Flow
namespace GeneralMultibrot.ActualALSheetMetricAggregate
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {m:ℕ}{X:Fin m→ℝ}{J:Type}[Fintype J]

/-- A shared complete physical trim-sheet registry. Actual individual
metrics and support areas are exactly those of the chosen analytic
lifts. Their indices retain the target's original rectangle labels. -/
structure SheetAtlas where
  label:J→Fin m
  U:J→Set ℂ
  disjoint:Pairwise (Disjoint on U)
  ρ:J→ℂ→ℝ≥0∞
  meas:∀j,Measurable (ρ j)
  area:∀j,∫⁻z,(ρ j z)^2=ENNReal.ofReal (X (label j))
  zero:∀j z,z∉U j→ρ j z=0

variable (A:SheetAtlas (X:=X) (J:=J))

def metric(V:Finset J)(z:ℂ):ℝ≥0∞:=(∑j∈V,(A.ρ j z)^2)^(1/2:ℝ)

theorem actual_metric_meas(V:Finset J):Measurable (metric A V):=
  (Finset.measurable_fun_sum V (fun j _=>(A.meas j).pow_const 2)).pow_const _

theorem actual_metric_area(V:Finset J):
    ∫⁻z,(metric A V z)^2=∑j∈V,ENNReal.ofReal (X (A.label j)):=by
  have h(z:ℂ):(metric A V z)^2=∑j∈V,(A.ρ j z)^2:=by
    unfold metric
    rw[←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  simp_rw[h]
  rw[lintegral_finsetSum _ (fun j _=>(A.meas j).pow_const 2)]
  simp_rw[A.area]

theorem actual_metric_dominates(V:Finset J)(j:J)(hj:j∈V)(z:ℂ):
    A.ρ j z≤metric A V z:=by
  calc
    A.ρ j z=((A.ρ j z)^2)^(1/2:ℝ):=by rw[←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
    _≤_:=ENNReal.rpow_le_rpow (Finset.single_le_sum (f:=fun j=>A.ρ j z^2) (fun _ _=>bot_le) hj) (by norm_num)

theorem actual_metric_zero(V:Finset J)(z:ℂ)(hz:∀j∈V,z∉A.U j):metric A V z=0:=by
  unfold metric
  have he:(∑j∈V,(A.ρ j z)^2)=0:=Finset.sum_eq_zero (fun j hj=>by rw[A.zero j z (hz j hj)];norm_num)
  rw[he];norm_num

/-- True physical support disjointness for two disjoint selected
partitions of the same physical metric atlas. -/
theorem actual_metric_disjoint(V W:Finset J)(hVW:Disjoint V W)(z:ℂ):
    metric A V z=0∨metric A W z=0:=by
  by_cases hz:∃j∈V,z∈A.U j
  · right
    obtain ⟨j,hj,hz⟩:=hz
    apply actual_metric_zero A W z
    intro k hk hzk
    have hne:j≠k:=fun he=>Finset.disjoint_left.1 hVW hj (he.symm ▸ hk)
    exact disjoint_left.1 (A.disjoint hne) hz hzk
  · left
    exact actual_metric_zero A V z (fun j hj h=>hz ⟨j,hj,h⟩)

variable (hX:∀k,0≤X k)

include hX in
/-- The only scalar bound is a count of selected physical sheets
of each original label. The local selected atlas can be a tiny
subset of a very large global return covering. -/
theorem actual_metric_local_area(V:Finset J)(K:Finset (Fin m))(Dmax:ℕ)
    (hLabel:∀j∈V,A.label j∈K)
    (hCount:∀k∈K,(V.filter (fun j=>A.label j=k)).card≤Dmax):
    ∫⁻z,(metric A V z)^2≤ENNReal.ofReal ((Dmax:ℝ)*∑k∈K,X k):=by
  rw[actual_metric_area A V]
  rw[←ENNReal.ofReal_sum_of_nonneg (fun j _=>hX (A.label j))]
  apply ENNReal.ofReal_le_ofReal
  have he:∑j∈V,X (A.label j)=∑k∈K,((V.filter (fun j=>A.label j=k)).card:ℝ)*X k:=by
    calc
      _=∑j∈V,∑k∈K,if A.label j=k then X k else 0:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw[Finset.sum_eq_single (A.label j)]
        · simp
        · intro b hb hne;simp[Ne.symm hne]
        · exact fun h=>False.elim (h (hLabel j hj))
      _=∑k∈K,∑j∈V,if A.label j=k then X k else 0:=Finset.sum_comm
      _=∑k∈K,((V.filter (fun j=>A.label j=k)).card:ℝ)*X k:=by
        apply Finset.sum_congr rfl
        intro k hk
        rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw[he,Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk=>mul_le_mul_of_nonneg_right (by exact_mod_cast hCount k hk) (hX k)

end GeneralMultibrot.ActualALSheetMetricAggregate
