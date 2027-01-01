/- Assemble actual finite smooth physical disk arcs covering a
separator level. The finite arclength subdivision of each arc
feeds the genuine canonical-column width estimate, so total width
is bounded by a universal multiple of total intrinsic length plus
the actual number of physical arcs. -/
module
public import GeneralMultibrot.ActualDiskArcBallCover
public import GeneralMultibrot.ActualDrachColumnWidth
public import GeneralMultibrot.ActualDrachCoveringNumerics

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachArcWidth
open GeneralMultibrot.ActualDiskLoopLocalMetric GeneralMultibrot.ActualDiskArcBallCover
open GeneralMultibrot.ActualDrachColumnWidth GeneralMultibrot.ActualDrachCoveringNumerics
open GeneralMultibrot.ActualDiskPunctureCurvature (D)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualReturnDiskNormalForm
set_option maxHeartbeats 2500000

theorem arcLength_nonneg (γ:ℝ→ℂ):0≤arcLength γ:=by
  unfold arcLength speed
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t=>
    mul_nonneg (GeneralMultibrot.UnboundedCuspTheory.lam_nonneg _ _) (norm_nonneg _))

/-- Genuine width upper bound from actual finite physical arcs.
Their union only needs to meet every canonical column; individual
arcs need not close. This is suited to the exact regular finite
lift family over an annular horizontal level. -/
theorem actual_arc_separator_width {U K:Set ℂ}
    (hU:TauCeti.IsJordanDomain U){a:ℂ}(ha:a∈U)
    (R:DiskCoordinates U a)(A:RingCoordinates U K)(M:MarkedRingHeight A)
    {e:ℕ}{γ:Fin e→ℝ→ℂ}(hγ:∀i,SmoothDiskArc (γ i))
    {L:ℝ}(hL:0<L)(hψ:∀v:ℝ,‖deriv Real.smoothTransition v‖≤L)
    (hMeet:∀x∈Ico (0:ℝ) 1,∃y∈Ioo (0:ℝ) A.h,∃i,∃t∈Icc (0:ℝ) 1,
      R.ψ (A.P ((x:ℂ)+(y:ℂ)*I))=γ i t):
    1/A.h≤widthConstant L*(20*L*(∑i:Fin e,arcLength (γ i))+(e:ℝ)):=by
  classical
  have hW:=widthConstant_pos hL
  have hA:0<A.h:=A.chart.af.h_pos
  have hCover:∀i:Fin e,∃N:ℕ,(N:ℝ)≤20*L*arcLength (γ i)+1∧
      ∃z:Fin N→ℂ,(∀j,z j∈D)∧∀t∈Icc (0:ℝ) 1,∃j,γ i t∈innerBall (z j):=
    fun i=>actual_arc_ball_cover (hγ i) hL hψ
  choose N hN z hz hCov using hCover
  let IndexPair:=Σ i:Fin e,Fin (N i)
  let m:=Fintype.card IndexPair
  let E:Fin m≃IndexPair:=(Fintype.equivFin IndexPair).symm
  let Z:Fin m→ℂ:=fun j=>z (E j).1 (E j).2
  have hZD:∀j,Z j∈D:=fun j=>hz _ _
  have hM:∀x∈Ico (0:ℝ) 1,∃y∈Ioo (0:ℝ) A.h,∃j,
      R.ψ (A.P ((x:ℂ)+(y:ℂ)*I))∈innerBall (Z j):=by
    intro x hx
    obtain ⟨y,hy,i,t,ht,he⟩:=hMeet x hx
    obtain ⟨j,hj⟩:=hCov i t ht
    let k:=E.symm ⟨i,j⟩
    refine ⟨y,hy,k,?_⟩
    rw [he,show Z k=z i j by
      change z (E (E.symm ⟨i,j⟩)).1 (E (E.symm ⟨i,j⟩)).2=z i j
      rw [E.apply_symm_apply]]
    exact hj
  have hMcard:(m:ℝ)≤20*L*(∑i:Fin e,arcLength (γ i))+(e:ℝ):=by
    have hm:m=∑i:Fin e,N i:=by
      change Fintype.card IndexPair=_
      rw [Fintype.card_sigma]
      simp
    rw [hm,Nat.cast_sum]
    calc
      _≤∑i:Fin e,(20*L*arcLength (γ i)+1):=Finset.sum_le_sum (fun i hi=>hN i)
      _=_:=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp
  have hn:=actual_disk_separator_ball_width hU ha R A M hZD hL.le hψ hM
  have hn':ENNReal.ofReal (1/A.h)≤ENNReal.ofReal (widthConstant L*(m:ℝ)):=by
    rw [one_div,ENNReal.ofReal_inv_of_pos hA]
    exact hn
  have hR:1/A.h≤widthConstant L*(m:ℝ):=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hn'
  exact hR.trans (mul_le_mul_of_nonneg_left hMcard hW.le)

end GeneralMultibrot.ActualDrachArcWidth
