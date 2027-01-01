/-
Independent homogeneous H1 width-gain route. This imports ONLY the
actual fixed-lag selected homogeneous record and scalar cutoff/GR
profile, not the bounded-tail rigidity endpoint or mixed full-K
theorem. The source selection uses actual disjoint ordinary flowers.
-/
module
public import GeneralMultibrot.ActualB13H4SelectedVerifiedRecord
public import GeneralMultibrot.ActualB13RecordAbsoluteCutoff
public import GeneralMultibrot.ActualB13ShiftedMarkedGRProfile
public import GeneralMultibrot.ActualB13CompleteRecordAtFixedLag
public import GeneralMultibrot.ActualGRExponentialPeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualALNoncircularConstants GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualGRExponentialPeripheralWidth
open GeneralMultibrot.ActualDLRecordGain (recordConstant recordConstant_pos)
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

/-- One uniform positive balanced width cap, for every coherent
physical normalized tower of the fixed degree and relative bound. -/
theorem actual_H4_uniform_balanced_width_cap_direct {d b:ℕ}(hd:2≤d)(hb:2≤b)
    (E:ExteriorData d)(hED:∀z,E.chart z=parameterPhi d hd z):
    ∃B:ℝ,0<B∧∀{c:ℂ}(hc:c∈RepellingInfinite d)
      (U:BoundedTower hd E c b)(T:PhysicalTower d hd E c c 1)
      (hT:∀n,T.q n≤b)(S:∀n,ControlledStage U n)
      (M:∀n,ShiftedModelMarkedSystem S n)
      (X:ActualRecordPhysicalProfile T M),∀n,actualShiftedModelWidth M n≤B:=by
  obtain ⟨Δ,hΔ,hGR⟩:=actual_bounded_tower_real_exponential_gr_width hd E hED b
  let C:ℝ:=2*Real.pi/Real.log (6/4:ℝ)
  have hC:0<C:=div_pos (by positivity) (Real.log_pos (by norm_num))
  let B₀:ℝ:=C*Δ
  have hB₀:0<B₀:=mul_pos hC (zero_lt_one.trans_le hΔ)
  let N:=registryMax d b
  let Dmax:=degreeMax d b
  let m:=dyadicMax d b
  let V:ℝ:=3*(Dmax:ℝ)
  have hD:0<Dmax:=by dsimp[Dmax,degreeMax];exact Nat.pow_pos (by omega)
  have hV:0<V:=mul_pos (by norm_num) (by exact_mod_cast hD)
  let A:=recordConstant N Dmax m V
  have hA:0<A:=recordConstant_pos N Dmax m hV
  let e:=4*d*b^2
  have he:2≤e:=(show 2≤4*d by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<b by omega)))
  let gain:ℝ:=max 3 (Δ+1)
  have hg:2<gain:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hgΔ:Δ<gain:=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨δ,hδ,hδ',hfactor⟩:=BoundedWidth.choose_loss he hA (show 0<gain by linarith)
  let η:=δ/2
  have hη:0<η:=by dsimp[η];positivity
  have hη':η<1/8:=by dsimp[η];linarith
  obtain ⟨Par,hBudget⟩:=actual_choose_parameters d b hd hb
    (fun s D v z=>actualTraceClassBound D s v z) hη hη'
  obtain ⟨K₀,hK₀,hCut⟩:=actual_complete_AL_record_absolute_cutoff hd hb hη Par V
  let B:ℝ:=max K₀ (B₀*Δ^Par.lag+1)
  have hB:0<B:=hK₀.trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro c hc U T hT S M X n
  let w:=actualShiftedModelWidth M
  have hGrow:∀j,w j≤B₀*Δ^j:=by
    intro j
    obtain ⟨hE',hU,hK,hKn⟩:=actual_shifted_marked_GR_data U S M j
    have hW:=hGR hc U (j+1) hE' hU hK hKn
    change w j≤C*Δ^(j+1) at hW
    exact hW.trans_eq (by rw[pow_succ];dsimp[B₀];ring)
  have hAll:=BoundedWidth.finite_lag_envelope (lag:=Par.lag) (w:=w)
    hK₀ hB₀ hΔ hg hgΔ hGrow (by
      intro r hLate hKr hMax
      let j:=r-Par.lag
      let i:=Par.lag-1
      have hLag:i+1=Par.lag:=by dsimp[i];have:=Par.lagpos;omega
      have hN:j+i+1=r:=by dsimp[i,j];have:=Par.lagpos;omega
      have hPrev:j+i=r-1:=by omega
      have hNext:j+i+2=r+1:=by omega
      obtain ⟨hPos,hC',hLarge,hVc,hLight,hCorner₀,hCorner₁,hDegree,hBig⟩:=
        hCut (w r) hKr
      obtain ⟨Sel⟩:=actual_fixed_lag_selected_record X hED hc hT j i Par hη hη' hLag
        (by rw[hN];exact hMax) (by rw[hN];exact hPos) (by rw[hN];exact hC')
        (by rw[hN];exact hLarge) (by rw[hN];exact hLight) (by rw[hN];exact hCorner₀)
        (by rw[hN];exact hCorner₁) (by rw[hN];exact hBig) hBudget
      letI:NeZero (towerPeriod 1 Sel.T'.relative (i+1)):=⟨by have:=Sel.hp;omega⟩
      obtain ⟨Rec⟩:=actual_H4_selected_verified_record Sel hED hc hT hη hη'
      let R:=Sel.selection.D.X Sel.selection.selected.k
      have hBig':6/δ≤R:=by
        have hE:η≤δ:=by dsimp[η];linarith
        exact (div_le_div_of_nonneg_left (by norm_num) hη hE).trans Sel.selection.selected.big
      have hAL:w r/(8*(e:ℝ))≤R:=by
        have h:=Sel.selection.selected.relativeWidth
        change w (j+i+1)/(32*(d:ℝ)*(b:ℝ)^2) ≤ R at h
        rw[hN] at h
        have he':8*((4*d*b^2:ℕ):ℝ)=32*(d:ℝ)*(b:ℝ)^2:=by push_cast;ring
        dsimp[e];rw[he'];exact h
      have hRec:Nonempty (VerifiedRecordData R
          (max (w (r-1)+w (r-Par.lag)) (w (r+1))) δ N Dmax m V):=by
        rw[←hPrev,←hNext]
        have hEta:2*η=δ:=by dsimp[η];ring
        rw[←hEta]
        exact ⟨Rec⟩
      obtain ⟨W,_,hLo,hHi⟩:=actual_verified_record_data_gain
        (show 1≤R from ((le_div_iff₀ hδ).2 (by linarith : 1*δ≤6)).trans hBig')
        ((actual_shifted_model_width_nonnegative M (r+1)).trans (le_max_right _ _))
        hδ hδ' hV.le (Classical.choice hRec)
      exact BoundedWidth.gain_from_rectangle he
        (((le_div_iff₀ hδ).2 (by linarith : 1*δ≤6)).trans hBig') hA hδ
        (by linarith) hfactor hAL hLo hHi)
  exact (hAll n).le


end GeneralMultibrot.ActualNormalizedFilledEnd
