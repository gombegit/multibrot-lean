/- A literal forward-invariant holomorphic room for a center: shrink
one attracting return disk, retain its first p phase images, and add
a sufficiently distant invariant exterior. Every point away from
the Julia boundary eventually enters this room. -/
module
public import GeneralMultibrot.CenterActualBasin
public import GeneralMultibrot.ParameterFatou

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.CenterActualBasin GeneralMultibrot.FinitePostcriticalDynamics
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualPrimitiveCenterCaptureOpen
set_option maxHeartbeats 5500000
set_option autoImplicit false

theorem actual_center_forward_holomorphic_room {d p:ℕ}(hd:2≤d){a:ℂ}(ha:IsCenter d a p)
    {O:Set ℂ}(hO:IsOpen O)(hMarks:∀j,criticalOrbit d a j∈O)
    {B:ℝ}(hFar:∀z,B<‖z‖→z∈O):
    ∃U:Set ℂ,IsOpen U∧U⊆O∧MapsTo (criticalIter d a) U U∧
      (∀j,criticalOrbit d a j∈U)∧
      ∀z∉frontier (filledJuliaSet d a),∃n:ℕ,(criticalIter d a)^[n] z∈U:=by
  let F:=criticalIter d a
  have hp:0<p:=ha.periodic.1
  have hFix:F^[p] 0=0:=ha.periodic.2
  have hμ:‖cycleMultiplier d a 0 p‖<1:=by rw[ha.multiplier_zero hd];norm_num
  obtain ⟨r₀,κ,hr₀,hκ,hκ1,hRet⟩:=attracting_return_disk ha.periodic hμ
  have hE:∀j∈Iio p,∀ᶠ z:ℂ in 𝓝 0,F^[j] z∈O:=by
    intro j hj
    have hC:Continuous (F^[j]):=(show Continuous F by unfold F; fun_prop[criticalIter]).iterate _
    exact hC.continuousAt.eventually (hO.mem_nhds (hMarks j))
  have hBoth:∀ᶠ z:ℂ in 𝓝 0,∀j∈Iio p,F^[j] z∈O:=
    ((Set.finite_Iio p).eventually_all).2 hE
  obtain ⟨r₁,hr₁,hRoom⟩:=Metric.eventually_nhds_iff_ball.1 hBoth
  let r:=min r₀ r₁
  have hr:0<r:=lt_min hr₀ hr₁
  have hFirst:∀j<p,MapsTo (F^[j]) (ball 0 r) O:=by
    intro j hj z hz
    exact hRoom z (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _))) j hj
  have hReturn:MapsTo (F^[p]) (ball 0 r) (ball 0 r):=by
    intro z hz
    have hz0:z∈ball 0 r₀:=mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _))
    have h:=hRet z hz0 1
    simp only[iterate_one,pow_one,sub_zero] at h
    exact mem_ball_zero_iff.2 (h.trans_lt (calc
      κ*‖z‖≤κ*r:=mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hκ
      _<r:=mul_lt_of_lt_one_left hr hκ1))
  let T:Set ℂ:=⋃j∈Iio p,(F^[j]) '' ball 0 r
  have hFopen:IsOpenMap F:=criticalIter_isOpenMap hd a
  have hItOpen:∀j:ℕ,IsOpenMap (F^[j]):=by
    intro j;induction j with
    | zero=>intro V hV; simpa using hV
    | succ j ih=>rw[iterate_succ'];exact hFopen.comp ih
  have hT:IsOpen T:=isOpen_iUnion fun j=>isOpen_iUnion fun hj=>hItOpen j _ isOpen_ball
  have hTO:T⊆O:=by
    intro w hw
    obtain ⟨j,hj⟩:=mem_iUnion.1 hw
    obtain ⟨hjp,hImg⟩:=mem_iUnion.1 hj
    obtain ⟨z,hz,rfl⟩:=hImg
    exact hFirst j hjp hz
  have hTforward:MapsTo F T T:=by
    intro w hw
    obtain ⟨j,hj⟩:=mem_iUnion.1 hw
    obtain ⟨hjp,hImg⟩:=mem_iUnion.1 hj
    obtain ⟨z,hz,rfl⟩:=hImg
    have hEq:F (F^[j] z)=F^[j+1] z:=by rw[iterate_succ_apply']
    rw[hEq]
    change j < p at hjp
    by_cases he:j+1=p
    · rw[he]
      exact mem_iUnion.2 ⟨0,mem_iUnion.2 ⟨hp,⟨F^[p] z,hReturn hz,by simp⟩⟩⟩
    · exact mem_iUnion.2 ⟨j+1,mem_iUnion.2 ⟨by change j+1 < p; omega,⟨z,hz,rfl⟩⟩⟩
  have hMod:∀j:ℕ,F^[j] 0=F^[j%p] 0:=by
    intro j
    have hMul:∀k:ℕ,F^[p*k] 0=0:=by
      intro k;rw[iterate_mul];exact Function.iterate_fixed hFix k
    nth_rw 1 [←Nat.mod_add_div j p]
    rw[iterate_add_apply,hMul]
  have hTmarks:∀j,criticalOrbit d a j∈T:=by
    intro j
    change F^[j] 0∈T
    rw[hMod j]
    exact mem_iUnion.2 ⟨j%p,mem_iUnion.2 ⟨Nat.mod_lt _ hp,⟨0,mem_ball_self hr,rfl⟩⟩⟩
  let Release:=max B (2+‖a‖)
  let E:Set ℂ:={z|Release<‖z‖}
  have hEo:IsOpen E:=isOpen_lt continuous_const continuous_norm
  have hEO:E⊆O:=fun z hz=>hFar z ((le_max_left _ _).trans_lt hz)
  have hEf:MapsTo F E E:=by
    intro z hz
    have hZ:2+‖a‖<‖z‖:=(le_max_right _ _).trans_lt hz
    have hZ1:1≤‖z‖:=by linarith[norm_nonneg a]
    have hPow:‖z‖^2≤‖z‖^d:=pow_le_pow_right₀ hZ1 hd
    have hTri:=norm_sub_le (F z) a
    rw[show F z-a=z^d by simp[F,criticalIter],norm_pow] at hTri
    change Release<‖F z‖
    exact hz.trans (by nlinarith [norm_nonneg a,sq_nonneg (‖z‖-1)])
  let U:=T∪E
  have hU:IsOpen U:=hT.union hEo
  have hUO:U⊆O:=union_subset hTO hEO
  have hUf:MapsTo F U U:=by
    intro z hz;exact hz.elim (fun h=>Or.inl (hTforward h)) (fun h=>Or.inr (hEf h))
  have hMarksU:∀j,criticalOrbit d a j∈U:=fun j=>Or.inl (hTmarks j)
  refine ⟨U,hU,hUO,hUf,hMarksU,?_⟩
  intro z hz
  by_cases hzK:z∈filledJuliaSet d a
  · have hInt:z∈interior (filledJuliaSet d a):=by
      by_contra h
      exact hz (by rw[frontier,(isClosed_filledJuliaSet hd a).closure_eq];exact ⟨hzK,h⟩)
    obtain ⟨s,hs,hsub⟩:=Metric.isOpen_iff.1 isOpen_interior z hInt
    obtain ⟨hFin,hPO,hM⟩:=center_finite_interiority hd ha
    exact (eventually_near_finite_postcritical hd hFin (fun j hj=>mem_range_self j) hs
      (hsub.trans interior_subset) hU (by rintro _ ⟨j,rfl⟩;exact hMarksU j)).exists
  · by_contra! hn
    apply hzK
    change Bornology.IsBounded (range fun n:ℕ=>F^[n] z)
    apply isBounded_iff_forall_norm_le.2
    refine ⟨Release,?_⟩
    rintro _ ⟨n,rfl⟩
    exact le_of_not_gt (fun h=>hn n (Or.inr h))

end GeneralMultibrot.ActualPrimitiveCenterCaptureOpen
