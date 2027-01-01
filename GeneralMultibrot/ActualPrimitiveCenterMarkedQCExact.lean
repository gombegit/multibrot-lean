/- Exact-center QC rigidity with the actual marked exterior tangent.
The relative topology and all analytic capture conditions are those
of the existing center pullback argument. A fixed invariant exterior
is added to the captured room, and every normalized homotopy lift
retains tangent one. The final affine limit therefore fixes a and c
as the same point, rather than merely giving a rotation. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterQCPullbackRigidity
public import GeneralMultibrot.ActualPrimitiveRelativeMarkedQCLift
public import GeneralMultibrot.ActualPrimitiveCenterMarkedAffineLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
open GeneralMultibrot.ActualPrimitiveCenterCaptureOpen
open GeneralMultibrot.ActualPrimitiveCenterJuliaNull
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
open GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
open GeneralMultibrot.ActualPrimitiveRelativeMarkedQCLift
open GeneralMultibrot.ActualPrimitiveCenterMarkedAffineLimit
open GeneralMultibrot.ActualAKLSLocalQCGlobal (normInf_bound_of_K_le)
namespace GeneralMultibrot.ActualPrimitiveCenterMarkedQCExact
set_option maxHeartbeats 6500000
set_option autoImplicit false
theorem actual_center_marked_qc_seed_exact {d p:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:IsCenter d a p)(ha0:a≠0)(hc0:c≠0)
    {H J:ℂ→ℂ}{βH βJ:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hJ:IsQCAnalytic J βJ)
    (hEq:∀z,criticalIter d c (J z)=H (criticalIter d a z))
    (A:Relative d a c H J)(hAT:UniformTangentOne A.P){O:Set ℂ}(hO:IsOpen O)(hOH:DifferentiableOn ℂ H O)
    (hMarks:∀j,criticalOrbit d a j∈O)
    {R:ℝ}(hFar:∀z,R<‖z‖→z∈O):
    c=a:=by
  obtain ⟨U₀,hU₀,hU₀O,hU₀F,hU₀M,hCapture₀⟩:=actual_center_forward_holomorphic_room hd ha hO hMarks hFar
  let F:=criticalIter d a
  let Release:=max R (2+‖a‖)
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
  let U:=U₀∪E
  have hU:IsOpen U:=hU₀.union hEo
  have hUO:U⊆O:=union_subset hU₀O hEO
  have hUF:MapsTo F U U:=by
    intro z hz;exact hz.elim (fun h=>Or.inl (hU₀F h)) (fun h=>Or.inr (hEf h))
  have hCapture:∀z∉frontier (filledJuliaSet d a),∃n:ℕ,F^[n] z∈U:=by
    intro z hz
    obtain ⟨n,hn⟩:=hCapture₀ z hz
    exact ⟨n,Or.inl hn⟩
  let W:ℕ→Set ℂ:=fun n=>(F^[n]) ⁻¹' U
  have hW0:W 0=U:=by ext z;simp[W]
  have hWo:∀n,IsOpen (W n):=fun n=>hU.preimage ((show Continuous F by unfold F criticalIter; fun_prop).iterate n)
  have hWS:∀n,F⁻¹'W n=W (n+1):=by
    intro n
    ext z
    change F^[n] (F z)∈U↔F^[n+1] z∈U
    rw[iterate_succ_apply]
  have hMono:Monotone W:=monotone_nat_of_le_succ (fun n z hz=>by
    change F^[n] z∈U at hz
    change F^[n+1] z∈U
    rw[iterate_succ_apply'];exact hUF hz)
  let K:=max βH.K βJ.K
  have hK:1≤K:=βH.one_le_K.trans (le_max_left _ _)
  have h0I:(0:ℝ)∈Icc 0 1:=by simp
  have h1I:(1:ℝ)∈Icc 0 1:=by simp
  have hJ0:J 0=0:=by rw[←A.finish];simpa using A.marks 1 h1I 0
  have hHJ:DifferentiableOn ℂ H (W 0):=by rw[hW0];exact hOH.mono hUO
  have hJJ:DifferentiableOn ℂ J (W 1):=by
    rw[←hWS 0]
    exact actual_qc_polynomial_lift_holomorphic hd hJ hJ0 hEq (hWo _) hHJ
  have hAll:∀n:ℕ,∃P Q:ℂ→ℂ,∃B C:BeltramiCoeff,
      IsQCAnalytic P B∧IsQCAnalytic Q C∧B.K≤K∧C.K≤K∧
      (∀z,criticalIter d c (Q z)=P (F z))∧
      (∃M:Relative d a c P Q,UniformTangentOne M.P)∧
      DifferentiableOn ℂ P (W n)∧DifferentiableOn ℂ Q (W (n+1)):=by
    intro n
    induction n with
    | zero=>exact ⟨H,J,βH,βJ,hH,hJ,le_max_left _ _,le_max_right _ _,hEq,⟨A,hAT⟩,hHJ,hJJ⟩
    | succ n ih=>
      obtain ⟨P,Q,B,C,hP,hQ,hPB,hQC,hE,⟨M,hMT⟩,hPH,hQH⟩:=ih
      obtain ⟨L,D,hL,hDK,hLE,M',hMT'⟩:=actual_relative_marked_tangent_qc_lift hd hQ hE M hMT
      have hL0:L 0=0:=by rw[←M'.finish];simpa using M'.marks 1 h1I 0
      have hLH:DifferentiableOn ℂ L (W (n+1+1)):=by
        rw[←hWS (n+1)]
        exact actual_qc_polynomial_lift_holomorphic hd hL hL0 hLE (hWo _) hQH
      exact ⟨Q,L,C,D,hQ,hL,hQC,hDK.trans hQC,hLE,⟨M',hMT'⟩,hQH,hLH⟩
  choose P Q B C hP hQ hPB hQC hE hM hPH hQH using hAll
  choose M hMT using hM
  have hPT(n:ℕ):TangentOne (P n):=by
    have hEqP:(P n)=(fun z=>(M n).P (0,z)):=funext fun z=>((M n).start z).symm
    rw[hEqP]
    exact actual_uniform_tangent_one_slice (hMT n) h0I
  have hGeomP(n:ℕ):IsQCGeometric (P n) K:=
    isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hPB n)) (hP n)
  have hGeomQ(n:ℕ):IsQCGeometric (Q n) K:=
    isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hQC n)) (hQ n)
  have hP0(n:ℕ):P n 0=0:=by rw[←(M n).start];simpa using (M n).marks 0 h0I 0
  have hQ0(n:ℕ):Q n 0=0:=by rw[←(M n).finish];simpa using (M n).marks 1 h1I 0
  have hPa(n:ℕ):P n a=c:=by
    rw[←(M n).start]
    simpa only[criticalOrbit_one_of_pos (by omega : 0<d)] using (M n).marks 0 h0I 1
  have hQa(n:ℕ):Q n a=c:=by
    rw[←(M n).finish]
    simpa only[criticalOrbit_one_of_pos (by omega : 0<d)] using (M n).marks 1 h1I 1
  let L:=frontier (filledJuliaSet d a)
  have hL : IsCompact L := (isCompact_filledJuliaSet hd a).closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hNull:volume L=0:=actual_center_julia_boundary_null hd ha
  have hPevent:∀z∉L,∃V:Set ℂ,IsOpen V∧z∈V∧∀ᶠ n in atTop,DifferentiableOn ℂ (P n) V:=by
    intro z hz
    obtain ⟨k,hk⟩:=hCapture z hz
    refine ⟨W k,hWo k,hk,?_⟩
    filter_upwards[eventually_ge_atTop k] with n hn
    exact (hPH n).mono (hMono hn)
  have hQevent:∀z∉L,∃V:Set ℂ,IsOpen V∧z∈V∧∀ᶠ n in atTop,DifferentiableOn ℂ (Q n) V:=by
    intro z hz
    obtain ⟨k,hk⟩:=hCapture z hz
    refine ⟨W k,hWo k,hk,?_⟩
    filter_upwards[eventually_ge_atTop k] with n hn
    exact (hQH n).mono (hMono (by omega))
  have hExt(n:ℕ):DifferentiableOn ℂ (P n) E:=
    (hPH n).mono (fun z hz=>hMono (Nat.zero_le n) (hW0.symm ▸ (show z∈U from Or.inr hz)))
  exact actual_center_qc_limit_exact ha0 hc0 hL hNull hGeomP hP0 hPa hPevent hPT
    (show 0<Release from (by positivity:0<2+‖a‖).trans_le (le_max_right _ _)) hExt


end GeneralMultibrot.ActualPrimitiveCenterMarkedQCExact
