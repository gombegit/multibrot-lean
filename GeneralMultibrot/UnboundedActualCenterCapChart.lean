/- The actual finite center cap power is exactly d^l, identified
from the complete true marked boundary fiber. Includes the physical
Jordan circle and finite landing parameters for the source CenterCurve. -/
module
public import GeneralMultibrot.UnboundedActualCapJordanPower
public import GeneralMultibrot.ActualRawStripExactSides
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapJordanPower
open GeneralMultibrot.UnboundedCenterCapBoundary GeneralMultibrot.UnboundedCenterCapComponent
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.PowerCovering GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualRawStripExactSides GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.UnboundedActualCenterCapChart
set_option maxHeartbeats 2800000

lemma ClosedPowerChart.closed_fiber_count {U V:Set ℂ} {F:ℂ→ℂ} {a:ℂ} {N:ℕ}
    (C:ClosedPowerChart U V F a N) (hN:0<N) {q:ℂ} (hq:q∈closure V) (hq0:q≠F a):
    Nat.card {z:ℂ // z∈closure U∧F z=q}=N:=by
  obtain ⟨w,hw,hgw⟩:=C.g_closed.surjOn hq
  have hw0:w≠0:=fun h=>hq0 (by rw [←hgw,h,C.g_zero])
  have hb:∀z:ℂ,z^N=w→z∈closedBall 0 1:=by
    intro z hz
    rw [mem_closedBall_zero_iff,←pow_le_one_iff_of_nonneg (norm_nonneg z) hN.ne',←norm_pow,hz]
    exact mem_closedBall_zero_iff.1 hw
  let A:={z:ℂ//z^N=w}
  let B:={z:ℂ//z∈closure U∧F z=q}
  let h:A→B:=fun z=>⟨C.H z,⟨C.H_closed.mapsTo (hb z z.2),by rw [C.power z (hb z z.2),z.2,hgw]⟩⟩
  have hi:Injective h:=fun z z' he=>Subtype.ext (C.H_closed.injOn (hb z z.2) (hb z' z'.2) (congrArg Subtype.val he))
  have hs:Surjective h:=by
    intro z
    obtain ⟨v,hv,hvH⟩:=C.H_closed.surjOn z.2.1
    have hvP:v^N=w:=by
      apply C.g_closed.injOn (mem_closedBall_zero_iff.2 (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hv))) hw
      rw [←C.power v hv,hvH,z.2.2,hgw]
    exact ⟨⟨v,hvP⟩,Subtype.ext hvH⟩
  exact (Nat.card_congr (Equiv.ofBijective h ⟨hi,hs⟩)).symm.trans (powerFiber_natCard N hN w hw0)

/-- Actual degree-d^l closed cap chart, with no unknown degree or
boundary topology hypothesis beyond the established true target
Jordan cap and its actual postcritical exclusion. -/
theorem actual_center_closed_cap_chart {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n) (l:ℕ)
    {V:Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (hB:G.H j '' ball 0 1⊆V)
    (hOnly:∀ z∈centerMarks d c,z∈V→z=orbitPoint d c 0 j)
    (hAvoid:Disjoint (frontier V) (centerMarks d c))
    (hq:G.H j 1∈frontier V):
    Nonempty (ClosedPowerChart (connectedComponentIn (((criticalIter d c)^[l*n])⁻¹' V) (orbitPoint d c 0 j))
      V ((criticalIter d c)^[l*n]) (orbitPoint d c 0 j) (d^l)):=by
  let a:=orbitPoint d c 0 j
  let F:ℂ→ℂ:=(criticalIter d c)^[l*n]
  let U:=connectedComponentIn (F⁻¹' V) a
  let q:=G.H j 1
  obtain ⟨D,hD⟩:=G.chart j hj.le
  have h0:G.H j 0=a:=by rw [hD,D.base];rfl
  have haV:a∈V:=hB ⟨0,mem_ball_self one_pos,h0⟩
  have haFix:F a=a:=by
    rw [←h0]
    change (criticalIter d c)^[l*n] (G.H j 0)=G.H j 0
    rw [actual_phase_power_return hd hc G hj l (by simp),zero_pow (by positivity)]
  have haFa:F a∈V:=by rw [haFix];exact haV
  have hUf:=jordan_compl_preconnected hV
  have hUnique:∀z∈U,F z=F a→z=a:=
    (marked_component_unique hd hV.isOpen hV.isBounded hUf (l*n) (a:=a) ⟨j,rfl⟩
      haFa (fun z hz hzV=>(hOnly z hz hzV).trans haFix.symm)).1
  have hReg:∀ z,F z∈frontier V→deriv F z≠0:=boundary_regular_of_postcritical_avoidance hd c
    (fun i _ _=>fun hi=>Set.disjoint_left.mp hAvoid hi ⟨i,rfl⟩)
  obtain ⟨N,hN,⟨C⟩⟩:=actual_closed_component_power hd c hV (a:=a) haFa hUnique hReg
  have hq0:q≠F a:=by
    intro h
    have hqN:q∉interior V:=hq.2
    rw [h,haFix,hV.isOpen.interior_eq] at hqN
    exact hqN haV
  have hCount:Nat.card {z:ℂ//z∈closure U∧F z=q}=N:=ClosedPowerChart.closed_fiber_count C hN hq.1 hq0
  have hEq:=actual_center_cap_vertices hd hc G hj l hV.isOpen hV.isBounded hUf (jordan_traceConnected hV)
    hB hOnly hAvoid hq
  change {z:ℂ|z∈closure U∧F z=q}=G.H j '' {ζ:ℂ|ζ^(d^l)=1} at hEq
  have hDl:0<d^l:=pow_pos (by omega) l
  have hRoot:∀z:ℂ,z^(d^l)=1→z∈closedBall 0 1:=by
    intro z hz
    rw [mem_closedBall_zero_iff,←pow_le_one_iff_of_nonneg (norm_nonneg z) hDl.ne',←norm_pow,hz,norm_one]
  let S:={z:ℂ//z^(d^l)=1}
  let T:={z:ℂ//z∈closure U∧F z=q}
  let h:S→T:=fun z=>⟨G.H j z,show G.H j z∈{z:ℂ|z∈closure U∧F z=q} from hEq.symm ▸ mem_image_of_mem _ z.2⟩
  have hInj:Injective h:=fun z v he=>Subtype.ext (D.bijClosed.injOn (hRoot z z.2) (hRoot v v.2) (by
    change D.H z=D.H v
    have hh:=congrArg Subtype.val he
    simpa [h,hD] using hh))
  have hSurj:Surjective h:=by
    intro z
    have hz:(z:ℂ)∈{x:ℂ|x∈closure U∧F x=q}:=z.2
    rw [hEq] at hz
    obtain ⟨w,hw,he⟩:=hz
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  have hT:Nat.card T=d^l:=(Nat.card_congr (Equiv.ofBijective h ⟨hInj,hSurj⟩)).symm.trans
    (powerFiber_natCard (d^l) hDl 1 one_ne_zero)
  have hN':N=d^l:=hCount.symm.trans hT
  exact ⟨hN' ▸ C⟩

end GeneralMultibrot.UnboundedActualCenterCapChart
