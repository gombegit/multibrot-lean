/- Assemble the unnormalized marked QC pullback sequence from one
actual seed with holomorphic germs around the finite postcritical
orbit and far exterior. No Thurston rigidity premise is introduced. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
public import GeneralMultibrot.ActualPrimitiveCenterCaptureOpen

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
open GeneralMultibrot.ActualPrimitiveCenterCaptureOpen
open GeneralMultibrot.ActualPrimitiveCenterJuliaNull
open GeneralMultibrot.ActualPrimitiveUnnormalizedMarkedQCPullback
open GeneralMultibrot.ActualAKLSLocalQCGlobal (normInf_bound_of_K_le)
namespace GeneralMultibrot.ActualPrimitiveCenterQCPullbackRigidity
set_option maxHeartbeats 6000000
set_option autoImplicit false

theorem actual_center_unnormalized_qc_seed_rigidity {d p:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:IsCenter d a p)(ha0:a≠0)(hc0:c≠0)
    {H J:ℂ→ℂ}{βH βJ:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hJ:IsQCAnalytic J βJ)
    (hEq:∀z,criticalIter d c (J z)=H (criticalIter d a z))
    (A:Relative d a c H J){O:Set ℂ}(hO:IsOpen O)(hOH:DifferentiableOn ℂ H O)
    (hMarks:∀j,criticalOrbit d a j∈O)
    {R:ℝ}(hFar:∀z,R<‖z‖→z∈O):
    ∃ζ:ℂ,ζ^(d-1)=1∧c=ζ*a:=by
  obtain ⟨U,hU,hUO,hUF,hUM,hCapture⟩:=actual_center_forward_holomorphic_room hd ha hO hMarks hFar
  let F:=criticalIter d a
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
      (∀z,criticalIter d c (Q z)=P (F z))∧Nonempty (Relative d a c P Q)∧
      DifferentiableOn ℂ P (W n)∧DifferentiableOn ℂ Q (W (n+1)):=by
    intro n
    induction n with
    | zero=>exact ⟨H,J,βH,βJ,hH,hJ,le_max_left _ _,le_max_right _ _,hEq,⟨A⟩,hHJ,hJJ⟩
    | succ n ih=>
      obtain ⟨P,Q,B,C,hP,hQ,hPB,hQC,hE,⟨M⟩,hPH,hQH⟩:=ih
      obtain ⟨L,D,hL,hDK,hLE,⟨M'⟩⟩:=actual_relative_unnormalized_qc_lift hd hQ hE M
      have hL0:L 0=0:=by rw[←M'.finish];simpa using M'.marks 1 h1I 0
      have hLH:DifferentiableOn ℂ L (W (n+1+1)):=by
        rw[←hWS (n+1)]
        exact actual_qc_polynomial_lift_holomorphic hd hL hL0 hLE (hWo _) hQH
      exact ⟨Q,L,C,D,hQ,hL,hQC,hDK.trans hQC,hLE,⟨M'⟩,hQH,hLH⟩
  choose P Q B C hP hQ hPB hQC hE hM hPH hQH using hAll
  let M(n:ℕ):Relative d a c (P n) (Q n):=Classical.choice (hM n)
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
  exact actual_center_pair_qc_limit_rotation hd ha0 hc0 hL hNull hGeomP hGeomQ
    hP0 hQ0 hPa hQa hE hPevent hQevent

end GeneralMultibrot.ActualPrimitiveCenterQCPullbackRigidity
