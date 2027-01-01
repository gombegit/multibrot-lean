/- At every positive pulled depth of an actual dividing fixed
portrait there are at least two distinct true landing vertices.
Use a different actual noncritical inverse of the fixed mark,
not a symbolic cardinality or a new marking assumption. -/
module
public import GeneralMultibrot.ActualPairedRelativePuzzleComponents
public import GeneralMultibrot.ActualAKLSAlignedSharedCharts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualAKLSMarkedDistinctVertex
set_option maxHeartbeats 2800000

theorem actual_positive_depth_marking_two_vertices {d n m:ℕ}{hd:2≤d}
    {a b:ℂ}{S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)
    (hm:0<m)(M:PairedPuzzleMarking S C.Ca C.Cb C.x C.y m):
    ∃i j:M.X,M.za i≠M.za j:=by
  let a':=C.Ca.a
  let x':=C.Ca.J C.x
  let A:=actualLandedPhases d hd a' x'
  have ha':a'∈RepellingInfinite d:=C.Ca.ha
  have hxF:criticalIter d a' x'=x':=C.hxMod.periodic.2
  have hxR:1<‖cycleMultiplier d a' x' 1‖:=ha'.2.1 x' 1 C.hxMod.periodic
  have hx0:x'≠0:=by
    intro h
    rw [cycleMultiplier_one,h,zero_pow (show d-1≠0 by omega),mul_zero,norm_zero] at hxR
    linarith
  obtain ⟨u,hu,v,hv,hUV⟩:=C.hDivA
  have huA:u∈A:=hu
  let ω:=phaseAngle (1/(d:ℝ))
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hωP:ω^d=1:=by
    dsimp [ω]
    rw [←phaseAngle_pow,show (d:ℝ)*(1/(d:ℝ))=1 by field_simp,show (1:ℝ)=(0:ℝ)+(1:ℤ) by norm_num,phaseAngle_add_int]
    simp [phaseAngle]
  have hωNe:ω≠1:=by
    have hε:0<1/(d:ℝ):=by positivity
    have hε':1/(d:ℝ)<1:=(div_lt_one (by positivity)).2 hdR
    have h:=phaseAngle_ne_of_strict_turn (a:=0) hε (by simpa using hε')
    simpa [ω,phaseAngle] using h.symm
  let z:=ω*x'
  have hzN:z≠x':=fun he=>hωNe (mul_right_cancel₀ hx0 (he.trans (one_mul _).symm))
  have hzF:criticalIter d a' z=x':=by
    change (ω*x')^d+a'=x'
    rw [mul_pow,hωP,one_mul]
    exact hxF
  obtain ⟨θ,hθ⟩:=exists_real_angle huA.1
  have hθL:θ∈landingAngles d hd a' x':=by
    change Tendsto (rayPt _ a' (phaseAngle θ)) _ _
    rw [hθ];exact huA.2
  obtain ⟨φ,hφ,hφPow⟩:=iterate_preimage_of_landing_ray_exact_phase hd ha'.1 hθL
    (n:=1) (x:=z) hzF
  have hφA:phaseAngle φ∈pulledPhases d 1 A:=by
    refine ⟨norm_phaseAngle _,?_⟩
    rw [hφPow,hθ];exact huA
  have hu0:u∈pulledPhases d 0 A:=⟨huA.1,by simpa⟩
  have hFW:=actual_fixed_portrait_forward hd ha'.1 C.hxMod.periodic.2
  have hMono:Monotone (fun m=>pulledPhases d m A):=monotone_nat_of_le_succ (fun _=>pulledPhases_forward_nested hFW)
  have huM:u∈pulledPhases d m A:=hMono (Nat.zero_le _) hu0
  have hφM:phaseAngle φ∈pulledPhases d m A:=hMono (by omega:1≤m) hφA
  rw [←M.qaRange] at huM hφM
  obtain ⟨i,hi⟩:=huM
  obtain ⟨j,hj⟩:=hφM
  have hiLand:rayPt (fun p=>globalChi d hd p.1 p.2) a' u = rayPt (fun p=>globalChi d hd p.1 p.2) a' (M.qa i):=by rw [hi]
  have hxI:x'=C.Ca.J (M.za i):=by
    have he:=M.qaLand i
    rw [hi] at he
    exact tendsto_nhds_unique huA.2 he
  have hzJ:z=C.Ca.J (M.za j):=by
    have he:=M.qaLand j
    rw [hj] at he
    exact tendsto_nhds_unique hφ he
  exact ⟨i,j,fun he=>hzN (hzJ.trans ((congrArg C.Ca.J he.symm).trans hxI.symm))⟩

theorem actual_marking_third_vertex {d n m:ℕ}{hd:2≤d}
    {a b:ℂ}{S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)
    (hm:0<m)(M:PairedPuzzleMarking S C.Ca C.Cb C.x C.y m)(i:M.X):
    ∃k:M.X,M.za k≠M.za i:=by
  obtain ⟨j,k,hjk⟩:=actual_positive_depth_marking_two_vertices C hm M
  by_cases he:M.za j=M.za i
  · exact ⟨k,fun hk=>hjk (he.trans hk.symm)⟩
  · exact ⟨j,he⟩

end GeneralMultibrot.ActualAKLSMarkedDistinctVertex
