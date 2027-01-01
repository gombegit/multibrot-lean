/- Exact retention of measured harmonic route mass across all actual
target annuli. Wide classes each lose exactly 12, narrow classes are
discarded only within that loss. The route-count threshold is uniform
in the physical islands' geometry. -/
module
public import GeneralMultibrot.ActualPlanarHarmonicPanels
public import GeneralMultibrot.ActualRouteWidthGrouping

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPlanarHarmonicPanels GeneralMultibrot.ActualPlanarMeasuredRouteCells
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.ActualHarmonicQuantileBuffers
open GeneralMultibrot.QuasiAdditivityArithmetic GeneralMultibrot.ParametricWidth
namespace GeneralMultibrot.ActualPlanarRetainedMass
set_option maxHeartbeats 7000000

theorem routeBound_pos (N:ℕ):0<routeBound N:=by unfold routeBound;positivity

theorem routeBound_mono {N M:ℕ} (h: N≤M):routeBound N≤routeBound M:=by
  unfold routeBound
  dsimp
  have hs:N+1≤M+1:=Nat.add_le_add_right h 1
  have hb:(N+1)+(N+1)+(N+1)*(N+1)*(3*N+3)≤
      (M+1)+(M+1)+(M+1)*(M+1)*(3*M+3):=by gcongr
  have hss:(N+1)^(N+1)≤(M+1)^(M+1):=
    (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by omega) hs)
  have hbb:(((N+1)+(N+1)+(N+1)*(N+1)*(3*N+3))*((N+1)+(N+1)+(N+1)*(N+1)*(3*N+3)))^(N+1)≤
      (((M+1)+(M+1)+(M+1)*(M+1)*(3*M+3))*((M+1)+(M+1)+(M+1)*(M+1)*(3*M+3)))^(M+1):=
    (Nat.pow_le_pow_left (Nat.mul_le_mul hb hb) _).trans (Nat.pow_le_pow_right (by positivity) hs)
  gcongr

variable {ι:Type} [Fintype ι] {A:Arch ℂ (Option ι)} {V:Set ℂ} {K:ι→ Set ℂ}
variable (C:∀j:ι,RingCoordinates V (K j)) (D:∀j:ι,Panel (C j) A j)

/-- A true finite physical marked route row, in one true target panel. -/
abbrev Row:=Σ j:ι,↥((D j).P)

/-- Width of the original actual measured route row. -/
def rowWidth (r:Row C D):ℝ:=
  (width volume (measuredLeaves (C r.1) (physicalAngles r.2))).toReal

/-- Retained rows are exactly those where the physical width exceeds
the fixed 12 loss. -/
abbrev Active:= {r:Row C D//12<rowWidth C D r}

theorem actual_rows_card:
    Fintype.card (Row C D)≤(Fintype.card ι)*routeBound (Fintype.card ι):=by
  classical
  rw [Fintype.card_sigma]
  calc
    _=∑j:ι,(D j).P.card:=Finset.sum_congr rfl (fun j _=>Fintype.card_coe _)
    _≤∑j:ι,routeBound (Fintype.card ι):=Finset.sum_le_sum fun j _=>(D j).card
    _=_:=by simp [Nat.mul_comm]

theorem actual_rows_width_sum:
    ∑r:Row C D,rowWidth C D r=∑j:ι,(C j).h⁻¹:=by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j hj
  have hEach(S:Set Λ)(hS:S∈(D j).P):width volume (measuredLeaves (C j) (physicalAngles S))≠∞:=
    (actual_annular_measure_real_width (C j) _ (physicalAngles_open S) (physicalAngles_measurable S ((D j).cells S hS).2.1)).1
  have H:=congrArg ENNReal.toReal (D j).widthSum
  rw [ENNReal.toReal_sum hEach,ENNReal.toReal_inv,ENNReal.toReal_ofReal (C j).chart.af.h_pos.le] at H
  change (∑S:↥(D j).P,(width volume (measuredLeaves (C j) (physicalAngles S))).toReal)=_
  have he:(∑S:↥(D j).P,(width volume (measuredLeaves (C j) (physicalAngles S))).toReal)=
      ∑S∈(D j).P,(width volume (measuredLeaves (C j) (physicalAngles S))).toReal:=by
    convert (Finset.sum_coe_sort (D j).P (fun S:Set Λ=>(width volume (measuredLeaves (C j) (physicalAngles S))).toReal)) using 1 <;>
      congr 1 <;> first | exact Subsingleton.elim _ _ | ext z; simp
  exact he.trans H

theorem actual_retained_row_sum (hLarge:72*(Fintype.card ι:ℝ)*routeBound (Fintype.card ι)≤∑j:ι,(C j).h⁻¹):
    (5/6:ℝ)*(∑j:ι,(C j).h⁻¹)≤∑r:Active C D,(rowWidth C D r-12):=by
  classical
  let p(r:Row C D):ℝ:=rowWidth C D r
  let q(r:Row C D):ℝ:=if 12<p r then p r-12 else 0
  have hBound:(Fintype.card (Row C D):ℝ)≤(Fintype.card ι:ℝ)*routeBound (Fintype.card ι):=by
    exact_mod_cast actual_rows_card C D
  have hLarge':6*(Fintype.card (Row C D):ℝ)*12≤∑j:ι,(C j).h⁻¹:=by nlinarith
  have H:=retained_route_mass (Finset.univ:Finset (Row C D)) p q (M:=12)
    (Y:=∑j:ι,(C j).h⁻¹) (actual_rows_width_sum C D)
    (fun r _=>by by_cases hr:12<p r <;> simp [q,hr] <;> linarith)
    (by simpa using hLarge')
  have hEq:(∑r:Active C D,(rowWidth C D r-12))=∑r:Row C D,q r:=by
    let F:=Finset.univ.filter (fun r:Row C D=>12<p r)
    let e:Active C D≃↥F:=
      { toFun:=fun r=>⟨r,Finset.mem_filter.2 ⟨Finset.mem_univ _,r.2⟩⟩
        invFun:=fun r=>⟨r,(Finset.mem_filter.1 r.2).2⟩
        left_inv:=fun r=>rfl
        right_inv:=fun r=>rfl }
    calc
      _=∑r:↥F,(p r-12):=Fintype.sum_equiv e (fun r:Active C D=>rowWidth C D r-12) (fun r:↥F=>p r-12) (fun _=>rfl)
      _=∑r∈F,(p r-12):=by
        convert (Finset.sum_coe_sort F (fun r:Row C D=>p r-12)) using 1 <;>
          congr 1 <;> first | exact Subsingleton.elim _ _ | ext z; simp
      _=∑r:Row C D,q r:=by unfold F;rw [Finset.sum_filter]
  rwa [hEq]

end GeneralMultibrot.ActualPlanarRetainedMass
