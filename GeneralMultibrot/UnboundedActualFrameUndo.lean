/- Proposition 9.5(a) on the genuine satellite center Frame:
periodicity, partial images and no-loss critical-value transport.
The only remaining analytic input to part_a is the all-phase
shortening conclusion of §9.4, stated as a separate premise. -/
module
public import GeneralMultibrot.UnboundedActualPairPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPeriodicAngle
open GeneralMultibrot.UnboundedActualPairPartialReturn GeneralMultibrot.UnboundedActualPairUndo
open GeneralMultibrot.UnboundedActualPartialArmShift
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedCenterGeometry.Data (per_congr)
open GeneralMultibrot.UnboundedFiniteOrbitArea (DynamicsDegree)
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnboundedActualSideAngleApprox
namespace GeneralMultibrot.UnboundedActualFrameUndo
set_option maxHeartbeats 2500000

lemma periodic_iter_power_ne_neg_one {d:ℕ} {α:ℝ} (hα:α∈Ioo (-(1/2):ℝ) (1/2))
    (hP:Per d α) (m:ℕ):phaseAngle α^(d^m)≠-1:=by
  induction m with
  | zero=>simpa using phaseAngle_ne_neg_one hα
  | succ m ih=>
    intro he
    have hN:‖phaseAngle α^(d^m)‖=1:=by rw [norm_pow,norm_phaseAngle,one_pow]
    obtain ⟨β,hβL,hβU,hβ⟩:=angle_centered hN
    have hβL':-(1/2:ℝ)<β:=lt_of_le_of_ne hβL (fun h=>ih (hβ.symm.trans (h ▸ phaseAngle_neg_half)))
    obtain ⟨q,hq,hqP⟩:=hP.2
    have hnon:phaseAngle β≠1:=by
      intro h
      rw [hβ] at h
      have hh:∀l:ℕ,(phaseAngle α)^(d^(q*l))=phaseAngle α:=by
        intro l;induction l with
        | zero=>simp
        | succ l ih=>rw [Nat.mul_succ,pow_add,pow_mul,ih,hqP]
      have hL:q*(m+1)≥m:=by nlinarith
      have hh':phaseAngle α^(d^(q*(m+1)))=1:=by
        rw [show q*(m+1)=m+(q*(m+1)-m) by omega,pow_add,pow_mul,h,one_pow]
      exact hP.1 ((hh (m+1)).symm.trans hh')
    have hPβ:Per d β:=⟨hnon,q,hq,by rw [hβ,←pow_mul,mul_comm,pow_mul,hqP]⟩
    exact periodic_power_ne_neg_one ⟨hβL',hβU⟩ hPβ (by rw [hβ,←pow_mul,←pow_succ];exact he)

theorem actual_pair_image_full_centered {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:j<n) {α θ:ℝ}
    (h:Pair d n hd c G j α θ) (hα:α∈Ioo (-(1/2):ℝ) (1/2)) (m:ℕ):
    ∃β∈Ioo (-(1/2):ℝ) (1/2),∃r:ℤ,(d:ℝ)^m*α=β+r∧
      Pair d n hd c G j β ((d:ℝ)^(m*n)*θ):=by
  have hN:‖phaseAngle α^(d^m)‖=1:=by rw [norm_pow,norm_phaseAngle,one_pow]
  obtain ⟨β,hβL,hβU,hβ⟩:=angle_centered hN
  have hn:=periodic_iter_power_ne_neg_one hα (show Per d α from ⟨h.nonzero,h.periodic⟩) m
  have hβL':-(1/2:ℝ)<β:=lt_of_le_of_ne hβL (fun h=>hn (hβ.symm.trans (h ▸ phaseAngle_neg_half)))
  obtain ⟨r,hr⟩:=phaseAngle_eq_iff.1 (show phaseAngle ((d:ℝ)^m*α)=phaseAngle β by
    rw [hβ,←phaseAngle_pow];push_cast;rfl)
  exact ⟨β,⟨hβL',hβU⟩,r,hr,actual_pair_return hd hc G hj h m r hr⟩

section physical
variable [Deg:CuspDegree]
variable {C:ℝ} (F:Frame C) {c:ℂ} (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
variable (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
variable (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
include hS hT

lemma frame_cover (i:ℤ):Univ (centerMarks Deg.d c)ᶜ (F.P i):=hS ▸ F.P_univ i

lemma F_cover_congr {i j:ℤ} (he:idx F.n i=idx F.n j):F.P i=F.P j:=by
  have he':i%F.n=j%F.n:=by
    have h:=congrArg (fun k:ℕ=>(k:ℤ)) he
    rwa [idx_cast F.n_pos,idx_cast F.n_pos] at h
  have hdvd:(F.nm:ℤ)∣j-i:=by
    have h0:(F.n:ℤ)∣j-i:=Int.modEq_iff_dvd.1 he'
    exact dvd_trans (by change (F.nm:ℤ)∣((F.k*F.nm:ℕ):ℤ);push_cast;exact dvd_mul_left _ _) h0
  exact (per_congr F.P_per hdvd).symm

lemma frame_arm_congr {i j:ℤ} (he:idx F.n i=idx F.n j) {y:ℂ} (hy:y∈H):
    (T i).A y=(T j).A y:=by
  have hP:=F_cover_congr F G T hS hT he
  have hQ:=frame_cover F G T hS hT i
  have hE:∀ y∈H,F.P i ((T i).A y)=F.P i ((T j).A y):=fun y hy=>by
    rw [(hT i).A_eq _ hy,hP,(hT j).A_eq _ hy,he]
  exact lift_eq (q:=F.P i) Hconvex.isPreconnected (hT i).A_cont (hT j).A_cont
    (fun y hy=>hQ.inj_near ((hT i).A_maps _ hy)) hE wire_zero
    ((hT i).A_zero.trans (hT j).A_zero.symm) _ hy

/-- Shift from a physical phase to the uniquely corresponding finite
representative within one full period. -/
lemma exists_phase_shift (i:ℤ) (j:ℕ) (hj:j<F.n):
    ∃m<F.n,idx F.n (i+m)=j:=by
  let m:=idx F.n ((j:ℤ)-i)
  have hm:m<F.n:=idx_lt F.n_pos _
  refine ⟨m,hm,?_⟩
  have he : i+(m:ℤ)≡(j:ℤ) [ZMOD (F.n:ℤ)]:=by
    have h0:(m:ℤ)≡((j:ℤ)-i) [ZMOD (F.n:ℤ)]:=by
      change (m:ℤ)%F.n=((j:ℤ)-i)%F.n
      rw [show (m:ℤ)=((j:ℤ)-i)%F.n from idx_cast F.n_pos _,Int.emod_emod]
    simpa using h0.add_left i
  have hh:(idx F.n (i+m):ℤ)=(j:ℤ):=by
    rw [idx_cast F.n_pos]
    change (i+(m:ℤ))%(F.n:ℤ)=(j:ℤ)%(F.n:ℤ) at he
    exact he.trans (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj))
  exact_mod_cast hh

lemma idx_nat {j:ℕ} (hj:j<F.n):idx F.n j=j:=by
  have hh:=idx_cast F.n_pos (j:ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)] at hh
  exact_mod_cast hh

/-- The phase after the critical point has local multiplier exponent
one throughout each proper forward traverse. -/
lemma critical_value_partial_exponent {j m:ℕ} (hj:j=1) (hm:m<F.n):
    partialExponent Deg.d F.n j m=1:=by
  unfold partialExponent
  rw [if_neg (by omega)]

/-- Transport a pair to every actual physical phase within one period.
The critical-value phase has no logarithmic loss. -/
theorem actual_frame_undo_with_mid (hc:IsCenter Deg.d c F.n)
    {M:ℝ} (hM:0<M) (hMid:∀i,dd 0 ((T i).A (Real.log 2))≤Real.log F.k+M):
    ∀(i:ℤ) (m:ℕ),m<F.n→
      ∀{α θ:ℝ} {L:ℝ→ℂ},α∈Ioo (-(1/2):ℝ) (1/2)→Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
      End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
      ∃β∈Ioo (-(1/2):ℝ) (1/2),∃L':ℝ→ℂ,
        Pair Deg.d F.n Deg.hd c G (idx F.n (i+m)) β ((Deg.d:ℝ)^m*θ)∧
        End Deg.d Deg.hd c (F.P (i+m)) (T (i+m)).A β ((Deg.d:ℝ)^m*θ) L'∧
        ∀s:ℝ,dd 0 (L (s+m))≤dd 0 (L' s)+(2+2*M+(2*π/Real.log 2)*(Deg.d:ℝ))*Real.log (2*F.k)∧
          (idx F.n i=1→dd 0 (L (s+m))≤dd 0 (L' s)):=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  intro i m hm α θ L hα hPair hEnd
  have hj:=idx_lt F.n_pos i
  have hIdx:=idx_add_nat F.n_pos i m
  obtain ⟨β,hβ,r,hr,hPair'⟩:=actual_partial_pair_image_centered Deg.hd hc G hj hm.le hPair hα
  rw [←hIdx] at hPair'
  have hQ:=frame_cover F G T hS hT (i+m)
  obtain ⟨L',hL'⟩:=actual_pair_end Deg.hd hc G hQ (hT (i+m)).A_maps (hT (i+m)).A_eq hPair'.lands
  refine ⟨β,hβ,L',hPair',hL',?_⟩
  have hHolo:=actual_based_arm_hol G (idx_lt F.n_pos (i+m)).le hQ (hT (i+m)).A_cont (hT (i+m)).A_maps (hT (i+m)).A_eq
  have hBe:∀y∈H,F.P (i+m) ((T (i+m)).A y)=G.H ((idx F.n i+m)%F.n) (exp (-y)):=by rw [←hIdx];exact (hT (i+m)).A_eq
  have hU:=actual_partial_pair_undo Deg.hd hc G hj hm.le (frame_cover F G T hS hT i) hQ
    (hT i).A_cont (hT i).A_maps (hT i).A_eq (hT i).A_zero
    (hT (i+m)).A_cont (hT (i+m)).A_maps hBe (hT (i+m)).A_zero
    hα hβ r hr hEnd hL' (hMid (i+m))
    (dd_arm_horizontal hHolo (hT (i+m)).A_maps)
  intro s
  obtain ⟨h1,h2⟩:=hU s
  refine ⟨h1.trans ?_,fun hi=>h2 (critical_value_partial_exponent F G T hS hT hi hm)⟩
  have hk:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
  have hl1:Real.log F.k≤Real.log (2*F.k):=Real.log_le_log (by linarith) (by linarith)
  have hl2:1≤Real.log (2*F.k):=by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  nlinarith [mul_nonneg (show 0≤2*M+(2*π/Real.log 2)*(Deg.d:ℝ) by positivity) (show 0≤Real.log (2*F.k)-1 by linarith)]

end physical

/-- Uniform in **every** actual center Frame of fixed degree and C. -/
theorem actual_frame_undo [Deg:CuspDegree] {C:ℝ} (hC:1≤C):
    ∃ B:ℝ,0<B∧∀ (F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
    (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
    (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
    ∀(i:ℤ) (m:ℕ),m<F.n→
      ∀{α θ:ℝ} {L:ℝ→ℂ},α∈Ioo (-(1/2):ℝ) (1/2)→Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
      End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
      ∃β∈Ioo (-(1/2):ℝ) (1/2),∃L':ℝ→ℂ,
        Pair Deg.d F.n Deg.hd c G (idx F.n (i+m)) β ((Deg.d:ℝ)^m*θ)∧
        End Deg.d Deg.hd c (F.P (i+m)) (T (i+m)).A β ((Deg.d:ℝ)^m*θ) L'∧
        ∀s:ℝ,dd 0 (L (s+m))≤dd 0 (L' s)+B*Real.log (2*F.k)∧
          (idx F.n i=1→dd 0 (L (s+m))≤dd 0 (L' s)):=by
  obtain ⟨M,hM,hMid⟩:=actual_frame_midpoint_distance (Deg:=Deg) hC
  refine ⟨2+2*M+(2*π/Real.log 2)*(Deg.d:ℝ),by positivity,?_⟩
  intro F c hc G T hS hT hTau
  exact actual_frame_undo_with_mid F G T hS hT hc hM (hMid F c G T hT hTau)

end GeneralMultibrot.UnboundedActualFrameUndo
