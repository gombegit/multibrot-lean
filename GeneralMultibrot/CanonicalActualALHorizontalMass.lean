/-
Private general-degree Multibrot AL9.1. Horizontal mass is the
actual measured mass of the retained genuine canonical rectangles
having BOTH ends on inner flowers. Exact end incidence and real
width deficit of the physical diagram determine its lower mass;
no separately postulated horizontal flow weight. The vertical
contribution can be paid by any proved actual annular width bound,
including the outer peripheral width via its own incidence.
-/
module
public import GeneralMultibrot.CanonicalActualFullMarkedPhysicalDiagram

@[expose] public section
open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
namespace GeneralMultibrot.CanonicalActualALHorizontalMass
set_option maxHeartbeats 1600000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}
  {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys Y N P h}
  (a:Fin m→Arc P h)

def innerHorizontal (k:Fin m):Prop:=(a k).e≠none∧(a k).f≠none

def innerVertical (k:Fin m):Prop:=((a k).e=none∧(a k).f≠none)∨((a k).e≠none∧(a k).f=none)

/-- Exact actual canonical transverse mass of ANY finite retained
collection of actual rectangle labels. -/
theorem actual_diagram_selected_leaf_mass (D:MeasuredCanonicalFamily H a)(J:Finset (Fin m)):
    let S:Set (Fin m×ℝ):={ell|ell.1∈J∧ell∈Lv D.X}
    MeasurableSet S∧(lm D.X S).toReal=∑k∈J,D.X k:=by
  classical
  dsimp only
  let S:Set (Fin m×ℝ):={ell|ell.1∈J∧ell∈Lv D.X}
  have hS:MeasurableSet S:=(J.finite_toSet.measurableSet.preimage measurable_fst).inter meas_Lv
  have hX(k:Fin m):0≤D.X k:=by rw [D.width_eq];exact le_max_left _ _
  refine ⟨hS,?_⟩
  have hMass:lm D.X S=ENNReal.ofReal (∑k∈J,D.X k):=by
    have hId:∑k∈J,D.X k=∑k,if k∈J then D.X k else 0:=by
      rw [←Finset.sum_filter,show Finset.univ.filter (·∈J)=J from by simp]
    rw [hId,lm_apply hS,ENNReal.ofReal_sum_of_nonneg (fun k _=>by split_ifs;exact hX k;exact le_rfl)]
    refine Finset.sum_congr rfl fun k _=>?_
    by_cases hk:k∈J
    · have hEq:{x|(k,x)∈S}∩Ioo 0 (D.X k)=Ioo 0 (D.X k):=by ext x;simp [S,hk,Lv]
      rw [hEq,Real.volume_Ioo,sub_zero]
      simp [hk]
    · have hEq:{x|(k,x)∈S}∩Ioo 0 (D.X k)=∅:=by ext x;simp [S,hk,Lv]
      rw [hEq,measure_empty]
      simp [hk]
  rw [hMass,ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _=>hX k)]

/-- Exact multiplicity of an actual retained rectangle at the
inner physical flowers; an outer-to-outer path contributes zero. -/
theorem actual_inner_incidence_split (k:Fin m):
    (∑i:Fin p,incid a k (some i))=(if innerHorizontal a k then 2 else 0)+(if innerVertical a k then 1 else 0):=by
  classical
  unfold incid innerHorizontal innerVertical
  rw [Finset.sum_add_distrib]
  cases he:(a k).e <;> cases hf:(a k).f <;> simp [he,hf,eq_comm] <;> norm_num

/-- Actual AL9.1 measured horizontal mass with explicit constants
from the true degree-neutral complete physical diagram. -/
theorem actual_horizontal_mass_lower (D:MeasuredCanonicalFamily H a)(J:Finset (Fin m))
    (hInc:∀e,∑k∈J,incid a k e*D.X k≤1/h e)
    (hErr:∑e,(1/h e-∑k∈J,incid a k e*D.X k)≤53*(p:ℝ))
    {W V:ℝ}(hInner:∀i:Fin p,W/2≤1/h (some i))
    (hVert:∑k∈J.filter (innerVertical a),D.X k≤V):
    let S:Set (Fin m×ℝ):={ell|ell.1∈J∧innerHorizontal a ell.1∧ell∈Lv D.X}
    MeasurableSet S∧(p:ℝ)*W/4-V/2-53*(p:ℝ)/2≤(lm D.X S).toReal:=by
  classical
  dsimp only
  let JH:=J.filter (innerHorizontal a)
  let JV:=J.filter (innerVertical a)
  let S:Set (Fin m×ℝ):={ell|ell.1∈J∧innerHorizontal a ell.1∧ell∈Lv D.X}
  have hSet:S={ell|ell.1∈JH∧ell∈Lv D.X}:=by ext ell;simp [S,JH,Finset.mem_filter,and_assoc]
  obtain ⟨hS,hMass⟩:=actual_diagram_selected_leaf_mass a D JH
  change MeasurableSet S∧(p:ℝ)*W/4-V/2-53*(p:ℝ)/2≤(lm D.X S).toReal
  refine ⟨hSet.symm ▸ hS,?_⟩
  rw [hSet,hMass]
  have hErrI:∑i:Fin p,(1/h (some i)-∑k∈J,incid a k (some i)*D.X k)≤53*(p:ℝ):=by
    rw [Fintype.sum_option] at hErr
    linarith [hInc none]
  have hInnerSum:(p:ℝ)*W/2≤∑i:Fin p,1/h (some i):=by
    calc
      _=∑_i:Fin p,W/2:=by simp;ring
      _≤_:=Finset.sum_le_sum fun i _=>hInner i
  have hIncEq:(∑i:Fin p,∑k∈J,incid a k (some i)*D.X k)=2*(∑k∈JH,D.X k)+(∑k∈JV,D.X k):=by
    rw [Finset.sum_comm]
    have he(k:Fin m): (∑i:Fin p,incid a k (some i)*D.X k)=
        2*(if innerHorizontal a k then D.X k else 0)+(if innerVertical a k then D.X k else 0):=by
      rw [←Finset.sum_mul,actual_inner_incidence_split]
      split_ifs <;> ring
    simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [JH,JV,Finset.sum_filter]
  rw [Finset.sum_sub_distrib,hIncEq] at hErrI
  have hV:∑k∈JV,D.X k≤V:=hVert
  linarith

/-- Actual vertical weight is bounded by genuine outer peripheral
capacity of the same CD diagram. -/
theorem actual_vertical_le_outer (D:MeasuredCanonicalFamily H a)(J:Finset (Fin m)):
    ∑k∈J.filter (innerVertical a),D.X k≤∑k∈J,incid a k none*D.X k:=by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k hk
  have hX:0≤D.X k:=by rw [D.width_eq];exact le_max_left _ _
  by_cases hv:innerVertical a k
  · rw [if_pos hv]
    rcases hv with ⟨he,hf⟩|⟨he,hf⟩ <;> simp [incid,he,hf]
  · rw [if_neg hv]
    exact mul_nonneg (incid_nonneg a k none) hX

end GeneralMultibrot.CanonicalActualALHorizontalMass
