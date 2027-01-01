/- The actual degree-d shortening recurrence, Proposition 9.5.
The simultaneous area estimate (Lemma 9.4) is a separate explicit
input; every other analytic and physical ingredient is proved. -/
module
public import GeneralMultibrot.UnboundedActualFrameProp95b
public import GeneralMultibrot.UnboundedActualProp95a
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualAdmissiblePull
open GeneralMultibrot.UnboundedActualFrameProp95b GeneralMultibrot.UnboundedActualProp95a
namespace GeneralMultibrot.UnboundedActualProp95
set_option maxHeartbeats 3000000

lemma log_twoK_le_three_sqrt {K:ℝ} (hK:2≤K):Real.log (2*K)≤3*Real.sqrt K:=by
  have hK0:0<K:=by linarith
  have hS:1≤Real.sqrt K:=by rw [Real.le_sqrt (by norm_num) hK0.le];linarith
  have hS0:0<Real.sqrt K:=by linarith
  have h1:=Real.log_le_sub_one_of_pos hS0
  have h2:Real.log K=2*Real.log (Real.sqrt K):=by
    calc Real.log K=Real.log ((Real.sqrt K)^2):=by rw [Real.sq_sqrt hK0.le]
      _=2*Real.log (Real.sqrt K):=by rw [Real.log_pow];norm_num
  have h3:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]
  rw [Real.log_mul (by norm_num) hK0.ne',h2]
  linarith

/-- Quantitative input from the genuine simultaneous area estimate. -/
def Lemma94 [Deg:CuspDegree] {C:ℝ} (F:Frame C) {c:ℂ}
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple) (B₀ C₁₁ L:ℝ):Prop:=
  ∀K≥2,∀τ:ℕ,B₀*(Real.log (2*K)+Real.log L)≤τ→
    Shortening F G T τ K (Real.log F.k+C₁₁*(1+τ+Real.sqrt K))

/-- The complete actual recurrence conditional solely on Lemma 9.4.
Unlike the quadratic formula, the pull-back contribution is τ log d;
the absolute constant may depend on the fixed degree, never on n,k. -/
theorem actual_prop95 [Deg:CuspDegree] {C B₀ C₁₁:ℝ} (hC:1≤C) (hB₀:2≤B₀) (hC₁₁:0<C₁₁):
    ∃ B C₁₄:ℝ,2≤B∧0<C₁₄∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→(∀i,F.F i=G.H (idx F.n i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ L₀:ℝ,Real.log (10*F.k)≤L₀→Lemma94 F G T B₀ C₁₁ L₀→
      ∀(K:ℝ) (τ:ℕ),2≤K→τ=⌈B*(Real.log (2*K)+Real.log L₀)⌉₊→
      ∀x₁ x₂:ℝ,0≤x₁→
      (∀i α θ V s,α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ V→
        (F.n:ℝ)*x₁≤s→s≤(F.n:ℝ)*x₂→
        PairLen Deg.d F.n c G (F.P i) (T i).A α V s K)→
      ∀(i:ℤ) {α θ:ℝ} {V:ℝ→ℂ} {s:ℝ},α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ V→s≤(F.n:ℝ)*x₂→
        ((F.n:ℝ)*(x₁+τ+1)≤s→
          dd 0 (V s)≤Real.log F.k+C₁₁*(1+τ+Real.sqrt K)+C₁₄*Real.log (2*F.k)∧
          (idx F.n i=1→dd 0 (V s)≤Real.log F.k+C₁₁*(1+τ+Real.sqrt K)))∧
        ((F.n:ℝ)*(x₁+2*τ+1)≤s→
          PairLen Deg.d F.n c G (F.P i) (T i).A α V s (C₁₄*(L₀+Real.sqrt K))):=by
  obtain ⟨Ca,hCa,ha⟩:=actual_prop95a (Deg:=Deg) hC
  obtain ⟨Bb,Cb,hBb,hCb,hb⟩:=actual_frame_prop95b (Deg:=Deg) hC
  let B:=B₀+Bb
  have hB:2≤B:=by dsimp [B];linarith
  have hB0:0<B:=by linarith
  have hdR:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hld:0≤Real.log (Deg.d:ℝ):=Real.log_nonneg (by linarith)
  let C₁₄:ℝ:=(Real.log (Deg.d:ℝ)+C₁₁)*(4*B+1)+2+Ca+2*C₁₁+Cb
  have hC₁₄:0<C₁₄:=by dsimp [C₁₄];positivity
  refine ⟨B,C₁₄,hB,hC₁₄,?_⟩
  intro F c hc G T hS hT hw hF hTau L₀ hL₀ h94 K τ hK hτ x₁ x₂ hx₁ hlen i α θ V s hα hP hE hs₂
  have hk:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
  have hL1:1≤L₀:=by
    refine le_trans ?_ hL₀
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hL0:0<L₀:=by linarith
  have hlogL:0≤Real.log L₀:=Real.log_nonneg hL1
  have hlogK:0≤Real.log (2*K):=Real.log_nonneg (by linarith)
  have hQ:0≤Real.log (2*K)+Real.log L₀:=by positivity
  have hτ₀:B*(Real.log (2*K)+Real.log L₀)≤τ:=by rw [hτ];exact Nat.le_ceil _
  have hτ₁:B₀*(Real.log (2*K)+Real.log L₀)≤τ:=
    (mul_le_mul_of_nonneg_right (by dsimp [B];linarith) hQ).trans hτ₀
  have hτ₂:Bb*Real.log (2*K)≤τ:=
    (mul_le_mul (by dsimp [B];linarith) (by linarith) hlogK hB0.le).trans hτ₀
  have hτ₃:(τ:ℝ)≤B*(Real.log (2*K)+Real.log L₀)+1:=by rw [hτ];exact (Nat.ceil_lt_add_one (by positivity)).le
  let R:=Real.log F.k+C₁₁*(1+τ+Real.sqrt K)
  have hA:=ha F c hc G T hS hT hTau K R x₁ x₂ τ hx₁ hlen (h94 K hK τ hτ₁)
  refine ⟨fun hs₁=>?_,fun hs₁=>?_⟩
  · obtain ⟨h1,h2⟩:=hA i hα hP hE hs₁ hs₂
    refine ⟨h1.trans ?_,h2⟩
    have hlog:0≤Real.log (2*F.k):=Real.log_nonneg (by linarith)
    have hC':Ca≤C₁₄:=by
      dsimp [C₁₄]
      nlinarith [mul_nonneg (by linarith:0≤Real.log (Deg.d:ℝ)+C₁₁) (by linarith:0≤4*B+1)]
    dsimp [R];linarith [mul_le_mul_of_nonneg_right hC' hlog]
  · obtain ⟨β,hβ,r,hr,hP'⟩:=actual_pair_image_full_centered Deg.hd hc G (idx_lt F.n_pos i) hP hα τ
    obtain ⟨V',hE'⟩:=actual_pair_end Deg.hd hc G (frame_cover F G T hS hT i) (hT i).A_maps (hT i).A_eq hP'.lands
    have hn:0<(F.n:ℝ):=by exact_mod_cast F.n_pos
    have he:((τ*F.n:ℕ):ℝ)=(F.n:ℝ)*τ:=by push_cast;ring
    have hs₁':(F.n:ℝ)*(x₁+τ+1)≤s-(τ*F.n:ℕ):=by rw [he];nlinarith
    have hs₂':s-(τ*F.n:ℕ)≤(F.n:ℝ)*x₂:=by rw [he];linarith [mul_nonneg hn.le (Nat.cast_nonneg τ)]
    have hR:dd 0 (V' (s-(τ*F.n:ℕ)))≤R+Ca*Real.log (2*F.k):=(hA i hβ hP' hE' hs₁' hs₂').1
    have hlen':PairLen Deg.d F.n c G (F.P i) (T i).A β V' (s-(τ*F.n:ℕ)) K:=
      hlen i _ _ _ _ hβ hP' hE' (by nlinarith [mul_nonneg hn.le (Nat.cast_nonneg τ)]) hs₂'
    have hPath:=hb F c hc G T hS hT hw hF hTau i K (R+Ca*Real.log (2*F.k)) hK τ hτ₂ hE hr hE'
      (abs_le.2 ⟨hβ.1.le,hβ.2.le⟩) hlen' hR
    apply PairLen.of_path
    refine PairPath.mono hPath ?_
    have hk₁:Real.log (F.k:ℝ)≤L₀:=(Real.log_le_log (by linarith) (by linarith)).trans hL₀
    have hk₂:Real.log (2*F.k)≤L₀:=(Real.log_le_log (by linarith) (by linarith)).trans hL₀
    let A:=L₀+Real.sqrt K
    have hA1:1≤A:=by dsimp [A];linarith [Real.sqrt_nonneg K]
    have hL2:L₀≤A:=by dsimp [A];linarith [Real.sqrt_nonneg K]
    have hK2:Real.sqrt K≤A:=by dsimp [A];linarith
    have hτA:(τ:ℝ)≤(4*B+1)*A:=by
      have hh:Real.log (2*K)+Real.log L₀≤4*A:=by
        dsimp [A];linarith [log_twoK_le_three_sqrt hK,Real.log_le_sub_one_of_pos hL0]
      have hh':B*(Real.log (2*K)+Real.log L₀)≤B*(4*A):=mul_le_mul_of_nonneg_left hh hB0.le
      nlinarith
    dsimp only [R,C₁₄]
    change _≤((Real.log (Deg.d:ℝ)+C₁₁)*(4*B+1)+2+Ca+2*C₁₁+Cb)*A
    have hh:=mul_le_mul_of_nonneg_left hτA (show 0≤Real.log (Deg.d:ℝ)+C₁₁ by linarith)
    have h1:=mul_le_mul_of_nonneg_left (hk₂.trans hL2) hCa.le
    have h2:=mul_le_mul_of_nonneg_left (show 1+Real.sqrt K≤2*A by linarith) hC₁₁.le
    have h3:=mul_le_mul_of_nonneg_left hA1 (show 0≤Cb by linarith)
    nlinarith [hk₁.trans hL2]

end GeneralMultibrot.UnboundedActualProp95
