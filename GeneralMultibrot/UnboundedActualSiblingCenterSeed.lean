/- General-degree physical center seed for sibling passage §19.1.
The only metric input is the actual uniform radial Pair estimate of
Lemma 11.1 (it is already supplied by the checked actual frame/chain
shortening result once genuine Prop10.7 InitialLength is available).
No abstract tuning or boundary ray identification is assumed. -/
module
public import GeneralMultibrot.UnboundedActualLemma111
public import GeneralMultibrot.UnboundedActualFrameReturnControls
public import GeneralMultibrot.UnboundedBasedTurns
public import GeneralMultibrot.UnboundedActualProp113
public import GeneralMultibrot.UnboundedActualSiblingWordOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingCenterSeed
open UnboundedCuspTheory UnboundedCenterGeometry UnboundedActualCenterFrame
open UnboundedActualCenterCuspFamily UnboundedCenterIntegerIndex UnboundedDiskMetric
open UnboundedActualFrameUndo UnboundedActualFrameReturnPhysical UnboundedActualArmHalfplane
open UnboundedPunctureCharts (lift_eq)
open UnboundedActualFrameReturnControls UnboundedBasedTurns UnboundedActualProp113
open UnboundedActualRayPairEnd UnboundedActualCenterWind UnboundedActualArmCusp
open UnboundedActualSiblingWordOrbit UnboundedSiblingAnglesGeneral
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualRayReturnOrder
open ActualMovingDepthFamily CenterPhaseDynamics UnboundedActualCapSideSeed ActualRayStripPullback UnboundedActualCenterNetLift
open UnboundedCenterPick
variable [Deg:CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

def φ (d q j:ℕ):ℝ:=(d:ℝ)^(q-j)/((d:ℝ)^q-1)

lemma phi_mem {d q j:ℕ}(hd:2≤d)(hq:2≤q)(hj:2≤j)(hjq:j≤q):φ d q j∈Ioo (0:ℝ) (1/2):=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hD:0<(d:ℝ)^q-1:=sub_pos.2 (one_lt_pow₀ hdR (by omega))
  have hPow:(d:ℝ)^(q-j)≤(d:ℝ)^(q-2):=pow_le_pow_right₀ hdR.le (by omega)
  have hQ:(d:ℝ)^q=(d:ℝ)^(q-2)*(d:ℝ)^2:=by rw [←pow_add];congr 1;omega
  have hMin:1≤(d:ℝ)^(q-2):=one_le_pow₀ hdR.le
  have hd2:4≤(d:ℝ)^2:=by
    have hh:(2:ℝ)≤d:=by exact_mod_cast hd
    nlinarith
  have hBound:2*(d:ℝ)^(q-j)<(d:ℝ)^q-1:=by rw [hQ];nlinarith [mul_le_mul_of_nonneg_right hd2 (show 0≤(d:ℝ)^(q-2) by positivity)]
  exact ⟨div_pos (by positivity) hD,(div_lt_iff₀ hD).2 (by linarith)⟩

/-- Every selected internal sibling angle beyond the first index is genuinely
nonfixed for the degree-d first return, including d>2. -/
lemma phi_nonfixed {d q j:ℕ}(hd:2≤d)(hq:2≤q)(hj:2≤j)(hjq:j≤q):
    phaseAngle (φ d q j)^d≠phaseAngle (φ d q j):=by
  let x:=φ d q j
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hD:0<(d:ℝ)^q-1:=sub_pos.2 (one_lt_pow₀ hd1 (by omega))
  have hx:(d:ℝ)^q-1>0:=hD
  have hPow:(d:ℝ)^(q-j)≤(d:ℝ)^(q-1):=pow_le_pow_right₀ hd1.le (by omega)
  have hQ:(d:ℝ)^q=(d:ℝ)^(q-1)*(d:ℝ):=by rw [←pow_succ];congr 1;omega
  have hGt:1<(d:ℝ)^(q-1):=one_lt_pow₀ hd1 (by omega)
  have hxpos:0<x:=(phi_mem hd hq hj hjq).1
  have hBound:((d:ℝ)-1)*x<1:=by
    dsimp [x,φ]
    rw [←mul_div_assoc,div_lt_iff₀ hD,one_mul,hQ]
    nlinarith [mul_le_mul_of_nonneg_left hPow (show 0≤(d:ℝ)-1 by linarith)]
  intro he
  rw [←phaseAngle_pow] at he
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 he
  have hm0:(0:ℝ)<(m:ℝ):=by nlinarith
  have hm1:(m:ℝ)<1:=by linarith
  have hm0':0<m:=by exact_mod_cast hm0
  have hm1':m<1:=by exact_mod_cast hm1
  omega

lemma phi_periodic {d q:ℕ}(hd:2≤d)(hq:2≤q)(j:ℕ):
    (phaseAngle (φ d q j))^(d^q)=phaseAngle (φ d q j):=by
  have hD:((d:ℝ)^q-1)≠0:=(sub_pos.2 (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega:q≠0))).ne'
  have he:(d:ℝ)^q*φ d q j=φ d q j+((d:ℤ)^(q-j):ℤ):=by unfold φ;push_cast;field_simp [hD];ring
  rw [←phaseAngle_pow,show ((d^q:ℕ):ℝ)=(d:ℝ)^q by push_cast;rfl,he,phaseAngle_add_int]

lemma phi_shift {d q j₀ j:ℕ}(h₀:j₀≤j)(hj:j≤q):
    (d:ℝ)^(j-j₀)*φ d q j=φ d q j₀:=by
  unfold φ
  rw [←mul_div_assoc,←pow_add,show j-j₀+(q-j)=q-j₀ by omega]

lemma gam_phase_shift {d n q j₀ j:ℕ}(hd:2≤d)(hn:0<n)(h₀:j₀≤j)(hj:j≤q)(A B:ℤ):
    phaseAngle ((d:ℝ)^((j-j₀)*n)*gam d n A B q j)=phaseAngle (gam d n A B q j₀):=by
  have hG(j':ℕ):phaseAngle (gam d n A B q j')=(phaseAngle (gam d n A B q q))^(d^(n*(q-j'))):=by
    obtain ⟨m,hm⟩:=gam_double hd hn A B q j'
    rw [←phaseAngle_pow,show ((d^(n*(q-j')):ℕ):ℝ)=(d:ℝ)^(n*(q-j')) by push_cast;rfl,hm,phaseAngle_add_int]
  rw [show (d:ℝ)^((j-j₀)*n)=((d^((j-j₀)*n):ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,hG j,hG j₀,←pow_mul,←pow_add]
  congr 3
  rw [mul_comm (j-j₀) n,←mul_add,show q-j+(j-j₀)=q-j₀ by omega]

theorem actual_center_sibling_seed {C X a:ℝ}(hC:1≤C)(hX:0≤X)(ha:1≤a):
    ∃ K:ℝ,1≤K∧∀ (F:Frame C)(c:ℂ)(hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c)(T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ (i:ℤ),idx F.n i=1→∀L:ℝ,1≤L→2*a≤(F.k:ℝ)→
      (∀ {f θ:ℝ} {V:ℝ→ℂ} {s:ℝ},f∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) f θ→
        phaseAngle f^Deg.d≠phaseAngle f→
        End Deg.d Deg.hd c (F.P i) (T i).A f θ V→2*(F.n:ℝ)*L^2≤s→
        dd 0 (V s)≤Real.log F.k+X*Real.sqrt L)→
      ∀ q:ℕ,2≤q→∀ A B:ℤ,
      (∀j∈Icc (1:ℕ) q,gam Deg.d F.n A B q j∈landingAngles Deg.d Deg.hd c (G.H 1 (phaseAngle (φ Deg.d q j))))→
      ∀j:ℕ,K*L^2≤j→j≤q→∀s:ℝ,-4≤s→
      dynamicalDepthPoint Deg.d Deg.hd c (gam Deg.d F.n A B q j) ((F.n:ℝ)*(j+s)-1)∈
        F.P i '' ball (0:ℂ) (1-a/F.k):=by
  obtain ⟨C₅,c₇,q₀,hC₅,hc₇,hc₇',hq₀,hq₀',hControl⟩:=actual_frame_return_controls (Deg:=Deg) hC
  obtain ⟨K₄,hK₄,hTurn⟩:=turns (C₅:=C₅) hc₇ hc₇' hq₀ hq₀'
  let K:=10+K₄*(X+1+2*a)
  refine ⟨K,by dsimp [K];nlinarith,?_⟩
  intro F c hc G T hS hT hTau i hi L hL hkA hRad q hq A B hLand j hj hjq s hs
  have hd:=Deg.hd
  have hn:0<(F.n:ℝ):=by exact_mod_cast F.n_pos
  have hn1:1≤(F.n:ℝ):=by exact_mod_cast F.n_pos
  have hk0:0<(F.k:ℝ):=by exact_mod_cast (show 0<F.k by have:=F.two_le;omega)
  have hL2:1≤L^2:=by nlinarith
  have hSqrt:Real.sqrt L≤L:=by rw [Real.sqrt_le_left (by linarith)];nlinarith
  let j₀:ℕ:=⌈2*L^2⌉₊+6
  have hj₀1:2*L^2+6≤(j₀:ℝ):=by dsimp [j₀];push_cast;linarith [Nat.le_ceil (2*L^2)]
  have hj₀2:(j₀:ℝ)≤2*L^2+7:=by dsimp [j₀];push_cast;linarith [Nat.ceil_lt_add_one (show 0≤2*L^2 by positivity)]
  have hj₀:2≤j₀:=by dsimp [j₀];omega
  have hj₀j:j₀≤j:=by exact_mod_cast (show (j₀:ℝ)≤j by dsimp [K] at hj; nlinarith [mul_nonneg (show 0≤K₄*(X+1+2*a) by positivity) (show 0≤L^2 by positivity)])
  have hj₀q:j₀≤q:=hj₀j.trans hjq
  let α₀:=φ Deg.d q j₀
  let α:=φ Deg.d q j
  let θ₀:=gam Deg.d F.n A B q j₀
  let θ:=gam Deg.d F.n A B q j
  have hα₀:=phi_mem hd hq hj₀ hj₀q
  have hα:=phi_mem hd hq (hj₀.trans hj₀j) hjq
  have hPair:Pair Deg.d F.n hd c G (idx F.n i) α₀ θ₀:=by
    have hA0:phaseAngle α₀≠1:=by
      intro he
      have h01:phaseAngle 0=1:=by simp [phaseAngle]
      obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 (he.trans h01.symm)
      have hh0:0<(m:ℝ):=by linarith [hα₀.1]
      have hh1:(m:ℝ)<1:=by linarith [hα₀.2]
      have h0:0<m:=by exact_mod_cast hh0
      have h1:m<1:=by exact_mod_cast hh1
      omega
    refine ⟨hA0,⟨q,by omega,phi_periodic hd hq j₀⟩,?_⟩
    rw [hi];exact hLand j₀ ⟨by omega,hj₀q⟩
  have hQ:=frame_cover F G T hS hT i
  obtain ⟨V₀,hV₀⟩:=actual_pair_end hd hc G hQ (hT i).A_maps (hT i).A_eq hPair.lands
  have hLθ:θ∈landingAngles Deg.d hd c (G.H (idx F.n i) (phaseAngle α)):=by rw [hi];exact hLand j ⟨by omega,hjq⟩
  obtain ⟨V,hV⟩:=actual_pair_end hd hc G hQ (hT i).A_maps (hT i).A_eq hLθ
  let m:=j-j₀
  have hPh:phaseAngle ((Deg.d:ℝ)^(m*F.n)*θ)=phaseAngle θ₀:=gam_phase_shift hd F.n_pos hj₀j hjq A B
  have hV₀':End Deg.d hd c (F.P i) (T i).A α₀ ((Deg.d:ℝ)^(m*F.n)*θ) V₀:=by
    refine ⟨hV₀.cont,hV₀.lim,fun t=>⟨(hV₀.lift t).1,?_⟩⟩
    rw [(hV₀.lift t).2]
    change physicalStrip hd c ((Deg.d:ℝ)^(-t),θ₀)=physicalStrip hd c ((Deg.d:ℝ)^(-t),(Deg.d:ℝ)^(m*F.n)*θ)
    rw [ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray,ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray,hPh]
  have hασ:(Deg.d:ℝ)^m*α=α₀+(0:ℤ):=by push_cast;rw [add_zero];exact phi_shift hj₀j hjq
  obtain ⟨D₀,hDd,hDm,hDe,hDi,hDA,hShift⟩:=actual_pair_end_return hd hc G (idx_lt F.n_pos i)
    hQ (hT i).A_cont (hT i).A_maps (hT i).A_eq (F.I_diff i F.n) (F.I_maps i F.n)
    (actual_frame_full_return F G T hT hTau i) (actual_frame_full_arm_complex F hc G T hS hT hTau i)
    m 0 hασ hV hV₀'
  have hD0:D₀ 0=0:=by have hh:=hDA 0 wire_zero;simpa [(hT i).A_zero,angleLog] using hh
  have hDId:∀u∈ball (0:ℂ) 1,D₀ u=u:=lift_eq (q:=F.P i) isPreconnected_ball hDd.continuousOn continuousOn_id
    (fun z hz=>hQ.inj_near (mem_ball1.1 (hDm hz))) (fun z hz=>hDe z (mem_ball1.1 hz)) (mem_ball_self one_pos) hD0
  let t₀:ℝ:=(F.n:ℝ)*(j₀+s)-1
  have ht₀:2*(F.n:ℝ)*L^2≤t₀:=by
    dsimp [t₀]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*L^2+2≤(j₀:ℝ)+s by linarith) hn.le]
  have hdd:=hRad (show α₀∈Ioo (-(1/2):ℝ) (1/2) from ⟨by linarith [hα₀.1],hα₀.2⟩) hPair (phi_nonfixed hd hq hj₀ hj₀q) hV₀ ht₀
  have hm: (m:ℝ)=(j:ℝ)-j₀:=by dsimp [m];rw [Nat.cast_sub hj₀j]
  have hmL:K₄*(X*Real.sqrt L+1)+K₄*(2*a)≤m:=by
    have h1:X*Real.sqrt L≤X*L^2:=mul_le_mul_of_nonneg_left (hSqrt.trans (by nlinarith)) hX
    have h2:(X+1+2*a)≤(X+1+2*a)*L^2:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL2 (by positivity : 0≤X+1+2*a)
    have h3:K₄*(X*Real.sqrt L+1+2*a)≤K₄*(X+1+2*a)*L^2:=by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith : 0≤K₄)
      nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : 0≤1+2*a)]
    rw [hm];dsimp [K] at hj
    nlinarith
  have hBound:=hTurn F.k (F.I i F.n) (hControl F i).1 (hControl F i).2 (V₀ t₀) (X*Real.sqrt L)
    (mem_ball1.1 ((hV₀.lift t₀).1)) (by positivity) hdd (2*a) (by linarith) m hmL
  have hAx: a/(F.k:ℝ)≤1/2:=by rw [div_le_iff₀ hk0];linarith
  have hEx:=one_sub_exp (show 0≤a/(F.k:ℝ) by positivity) hAx
  rw [←mul_div_assoc] at hEx
  have hRad':‖(F.I i F.n)^[m] (V₀ t₀)‖<1-a/F.k:=hBound.trans_le
    ((mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [one_div_nonneg.2 hk0.le])).trans hEx)
  have ht:t₀+(m*F.n:ℕ)=(F.n:ℝ)*(j+s)-1:=by dsimp [t₀];push_cast;rw [hm];ring
  refine ⟨V ((F.n:ℝ)*(j+s)-1),mem_ball_zero_iff.2 ?_,(hV.lift _).2⟩
  rw [←ht,hShift,hDId _ (hV₀.lift t₀).1]
  exact hRad'

end GeneralMultibrot.UnboundedActualSiblingCenterSeed
