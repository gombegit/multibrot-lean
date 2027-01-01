/- Uniform actual radial arm length from the checked center-return
estimates, using the true marked normalized Frame. -/
module
public import GeneralMultibrot.UnboundedActualFrameReturnControls
public import GeneralMultibrot.UnboundedCenterArmCone
public import GeneralMultibrot.UnboundedActualArmMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualFrameReturnControls
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedActualCuspPeriod
open GeneralMultibrot.UnboundedActualCenterAreaStep (pt)
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedFiniteOrbitArea (DynamicsDegree)
open GeneralMultibrot.UnboundedActualCenterArmLength GeneralMultibrot.UnboundedActualArmMetric
namespace GeneralMultibrot.UnboundedActualFrameArmLength
set_option maxHeartbeats 3200000
variable [Deg:CuspDegree]

lemma frame_arm_real {C:ℝ} (F:Frame C) {c:ℂ} (G:MarkedPhaseFamily Deg.d F.n c)
    (T:ℤ→CuspTuple) (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
    (hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i) (i:ℤ) {s:ℝ} (hs:0<s):
    (T i).A s=pt (F.η i) (F.y i) (F.τ i) (s/(2*π)):=by
  have hpos:0<s/(2*π):=by positivity
  have h:=(hT i).A_real _ hpos
  rw [(hTau i).1,(hTau i).2.1,(hTau i).2.2] at h
  have eqn:2*π*(s/(2*π))=s:=by field_simp
  simpa [eqn] using h

lemma frame_arm_mid {C:ℝ} (F:Frame C) {c:ℂ} (G:MarkedPhaseFamily Deg.d F.n c)
    (T:ℤ→CuspTuple) (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
    (hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i) (i:ℤ):
    (T i).A (Real.log 2)=F.x i:=by
  rw [frame_arm_real F G T hT hTau i (Real.log_pos one_lt_two)]
  rfl

/-- Uniform actual full radial-arm cone (including its base point). -/
theorem actual_frame_arm_cone {C:ℝ} (hC:1≤C):
    ∃ K:ℝ,1≤K∧∀(F:Frame C) (c:ℂ)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀i,∀s:ℝ,0≤s→‖(T i).A s-F.η i‖≤K*(1-‖(T i).A s‖):=by
  obtain ⟨C',hCC,hData⟩:=data_of_frame hC
  obtain ⟨K,hK,hCone⟩:=uniform_arm_cone (hC.trans hCC)
  refine ⟨K,hK,?_⟩
  intro F c G T hT hTau i s hs
  obtain ⟨D,P,hk,hnm,hν,hν',hI,hη,hy,hτ,hx,hℓ⟩:=hData F
  have hn:D.n=F.n:=by simp [Data.n,Frame.n,hk,hnm]
  have hFull:∀ (l:ℤ) t,0<t→D.R l (pt (D.η l) (D.y l) (P.τ l) t)=pt (D.η l) (D.y l) (P.τ l) (t/(Deg.d:ℝ)):=by
    intro l t ht
    rw [hη,hy,hτ]
    change D.I l D.n _=_
    rw [hI,hn]
    exact F.full_arm_shift l t ht
  rcases hs.eq_or_lt with h0|h0
  · rw [←h0,ofReal_zero,(hT i).A_zero,zero_sub,norm_neg,F.η_norm,norm_zero,sub_zero,mul_one]
    exact hK
  · rw [frame_arm_real F G T hT hTau i h0,←hη,←hy,←hτ]
    exact hCone D P hFull i _ (by positivity)

/-- A fixed number of actual full returns places every point of the
initial fundamental arm segment at depth comparable to 1/k. -/
theorem actual_frame_arm_entry {C:ℝ} (hC:1≤C):
    ∃ N:ℕ,∃ B:ℝ,1≤B∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀i,∀s∈Icc (Real.log 2/(Deg.d:ℝ)) (Real.log 2),
        1/(F.k:ℝ)≤1-‖(F.I i F.n)^[N] (arm (T i).A s)‖∧
        1-‖(F.I i F.n)^[N] (arm (T i).A s)‖≤B/F.k:=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨C',hCC,hData⟩:=data_of_frame hC
  obtain ⟨C₉,hC₉,h69⟩:=lemma_6_9a (hC.trans hCC)
  obtain ⟨M,hM,hBound⟩:=actual_frame_arm_radial_bound (Deg:=Deg) hC
  obtain ⟨K,hK,hCone⟩:=actual_frame_arm_cone (Deg:=Deg) hC
  have hd:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0:0<(Deg.d:ℝ):=by linarith
  let A:=2*(Deg.d:ℝ)*C₉*K
  let B:=Real.exp M
  have hA:1≤A:=by
    dsimp [A]
    have h1:1≤(2:ℝ)*Deg.d:=by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hC₉) hK
  have hB:1≤B:=Real.one_le_exp hM.le
  obtain ⟨N,B',hB',hEnter⟩:=enter (hC.trans hCC) hA hB
  refine ⟨N,B',hB',?_⟩
  intro F c hc G T hS hT hTau i s hs
  obtain ⟨D,P,hk,hnm,hν,hν',hI,hη,hy,hτ,hx,hℓ⟩:=hData F
  have hR:D.R i=F.I i F.n:=by simp [Data.R,Data.n,Frame.n,hI,hk,hnm]
  let u:ℂ:=(T i).A s
  let x:ℂ:=(T i).A (Real.log 2)
  have hs0:0<s:=(div_pos (Real.log_pos one_lt_two) hd0).trans_le hs.1
  have hSu:‖u‖<1:=(hT i).A_maps _ (by change 0≤(s:ℂ).re;simpa using hs0.le)
  have hSx:‖x‖<1:=(hT i).A_maps _ (by change 0≤((Real.log 2:ℝ):ℂ).re;rw [ofReal_re];exact Real.log_nonneg one_le_two)
  have hke:0<(F.k:ℝ):=by exact_mod_cast F.k_pos
  have hxEq:x=D.x i:=by dsimp [x];rw [frame_arm_mid F G T hT hTau i,hx]
  have hxD:1-‖x‖≤C₉/F.k:=by
    rw [hxEq,hk.symm]
    exact (h69 D P i).2.1
  have hdd:dd 0 u≤Real.log F.k+M:=hBound F c hc G T hS hT hTau i s ⟨hs0.le,hs.2⟩
  have hEu:Pick.E u≤(F.k:ℝ)*B:=by
    rw [←exp_dd_zero hSu]
    calc
      _≤Real.exp (Real.log F.k+M):=Real.exp_le_exp.2 hdd
      _=_:=by rw [Real.exp_add,Real.exp_log hke]
  have hDef:1/(B*F.k)≤1-‖u‖:=by
    rw [Pick.E,div_le_iff₀ (by linarith)] at hEu
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  have hAd:=actual_based_arm_hol G (idx_lt F.n_pos i).le (frame_cover F G T hS hT i) (hT i).A_cont (hT i).A_maps (hT i).A_eq
  have hVert:=dd_arm_vertical hAd (hT i).A_maps 0 (Real.log_pos one_lt_two) hs0
  rw [show angleLog 0=0 by simp [angleLog],add_zero,add_zero,abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hs0 hs.2))] at hVert
  have hlog:Real.log (Real.log 2)-Real.log s≤Real.log Deg.d:=by
    have hh:=Real.log_le_log (div_pos (Real.log_pos one_lt_two) hd0) hs.1
    rw [Real.log_div (Real.log_pos one_lt_two).ne' hd0.ne'] at hh
    linarith
  have hDU:dd u x≤Real.log Deg.d:=by rw [dd_comm];exact hVert.trans hlog
  have hTR:=dd_tri (a:=0) (b:=u) (c:=x) (by simp) hSu hSx
  have hEux:Pick.E x≤(Deg.d:ℝ)*Pick.E u:=by
    rw [←exp_dd_zero hSx,←exp_dd_zero hSu]
    calc
      _≤Real.exp (Real.log Deg.d+dd 0 u):=Real.exp_le_exp.2 (by linarith)
      _=_:=by rw [Real.exp_add,Real.exp_log hd0]
  have hElo:(F.k:ℝ)/C₉≤Pick.E x:=by
    rw [Pick.E,le_div_iff₀ (by linarith)]
    have hh:=mul_le_mul_of_nonneg_left hxD (show 0≤(F.k:ℝ)/C₉ by positivity)
    have he:(F.k:ℝ)/C₉*(C₉/F.k)=1:=by field_simp
    rw [he] at hh
    linarith [norm_nonneg x]
  have hDhi:1-‖u‖≤2*(Deg.d:ℝ)*C₉/F.k:=by
    have hh:(F.k:ℝ)/C₉≤(Deg.d:ℝ)*Pick.E u:=hElo.trans hEux
    rw [Pick.E,←mul_div_assoc,le_div_iff₀ (by linarith)] at hh
    rw [le_div_iff₀ hke]
    have ha:=mul_le_mul_of_nonneg_left hh (show 0≤C₉ by linarith)
    have he:C₉*((F.k:ℝ)/C₉*(1-‖u‖))=F.k*(1-‖u‖):=by field_simp
    rw [he] at ha
    nlinarith [mul_nonneg (show 0≤(Deg.d:ℝ)*C₉ by positivity) (show 0≤1-‖u‖ by linarith)]
  have hCu:‖D.η i-u‖≤A/D.k:=by
    rw [hη,hk,norm_sub_rev]
    have hh:=mul_le_mul_of_nonneg_left hDhi (show 0≤K by linarith)
    calc
      _≤K*(1-‖u‖):=hCone F c G T hT hTau i s hs0.le
      _≤K*(2*(Deg.d:ℝ)*C₉/F.k):=hh
      _=_:=by dsimp [A];ring
  have hEn:=hEnter D i u hSu hCu (by simpa [hk] using hDef)
  rw [hR,hk] at hEn
  refine ⟨by change 1/(F.k:ℝ)≤1-‖(F.I i F.n)^[N] u‖;linarith [hEn.1],?_⟩
  have hh:=hEn.2 N le_rfl
  have hn:=norm_sub_norm_le (D.η i) ((F.I i F.n)^[N] u)
  rw [D.norm_η] at hn
  exact hn.trans hh

/-- The true marked center radial arm has all dyadic truncations of
hyperbolic length ≤ C log(10k). -/
theorem actual_frame_arm_length {C:ℝ} (hC:1≤C):
    ∃ K:ℝ,1≤K∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀i,∀ J:ℕ,∫ s in (Real.log 2/(Deg.d:ℝ)^J)..(Real.log 2),vel (T i).A s≤K*Real.log (10*F.k):=by
  obtain ⟨C₅,c₇,q,hC₅,hc₇,hc₇',hq,hq',hControls⟩:=actual_frame_return_controls (Deg:=Deg) hC
  obtain ⟨N,B,hB,hEntry⟩:=actual_frame_arm_entry (Deg:=Deg) hC
  obtain ⟨K,hK,hLen⟩:=actual_center_arm_length Deg.hd hc₇ hc₇' hC₅ hB N
  refine ⟨K,hK,?_⟩
  intro F c hc G T hS hT hTau i J
  exact hLen G (idx_lt F.n_pos i) (frame_cover F G T hS hT i) (hT i).A_cont (hT i).A_maps (hT i).A_eq
    (actual_frame_full_arm_complex F hc G T hS hT hTau i) (hControls F i).1 (hEntry F c hc G T hS hT hTau i) J
end GeneralMultibrot.UnboundedActualFrameArmLength
