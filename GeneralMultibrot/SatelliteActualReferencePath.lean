/- Exact physical radial/ray reference path in every genuine
normalized universal cover of an actual center. The ray parameter
is the literal positive height h*t used in the center passage. -/
module
public import GeneralMultibrot.SatelliteActualPairLift
public import GeneralMultibrot.ActualNonfixedCenterRayData
public import GeneralMultibrot.ActualRootRayLogHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualAdmissiblePull GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.SatelliteActualPairLift
namespace GeneralMultibrot.SatelliteActualReferencePath
set_option maxHeartbeats 3200000

lemma actual_phase_jordan {d p:ℕ} {c:ℂ} (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p):
    JordanChart (G.H j):=by
  obtain ⟨B,e⟩:=G.chart j hj.le
  rw [e];exact ⟨B.cont,B.bijClosed.injOn,B.holo⟩

lemma depth_height_mul {d:ℕ} (hd:2≤d) {t:ℝ} (ht:0<t) (s:ℝ):
    (d:ℝ)^(-(s-Real.log t/Real.log d))=(d:ℝ)^(-s)*t:=by
  have hd0:(0:ℝ)<d:=by positivity
  have hd1:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hd0 _) (mul_pos (Real.rpow_pos_of_pos hd0 _) ht)
  rw [Real.log_rpow hd0,Real.log_mul (Real.rpow_pos_of_pos hd0 _).ne' ht.ne',Real.log_rpow hd0]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one hd0 hd1.ne']
  <;> ring

lemma actual_logRay_depth_profile {d:ℕ} (hd:2≤d) (c:ℂ) (θ s:ℝ) {t:ℝ} (ht:0<t):
    dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d)=
      logRay d hd c (stripComplex ((d:ℝ)^(-s)*t,θ)):=by
  rw [dynamicalDepthPoint,depth_height_mul hd ht]

/-- The entire radial-plus-ray path, in the chosen relative homotopy
class, lifts with prescribed logarithmic and exterior endpoint. -/
theorem actual_reference_lift {d p:ℕ} (hd:2≤d) {c:ℂ}
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {Q A:ℂ→ℂ} (hAc:ContinuousOn A H) (hAm:∀v∈H,‖A v‖<1)
    (hAe:∀v∈H,Q (A v)=G.H j (exp (-v)))
    {α θ s:ℝ} {L:ℝ→ℂ} (hL:End d hd c Q A α θ L)
    (R:Path (G.H j (phaseAngle α)) (dynamicalDepthPoint d hd c θ s))
    (hR:∀t:I,0<t→R t=dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d)):
    ∃ η:Path (A ((Real.log 2:ℂ)+angleLog α)) (L s),
      (∀t,η t∈ball (0:ℂ) 1)∧
      (∀t,Q (η t)=(((actual_phase_jordan G hj).rad (q:=1/2) (by norm_num) (by norm_num)
        (norm_phaseAngle α)).trans R) t):=by
  let z:ℝ→ℂ:=fun t=>(-Real.log ((1:ℝ)/2+(1/2)*t):ℝ)+angleLog α
  have hz:∀t∈unitInterval,z t∈H:=by
    intro t ht
    change 0≤(z t).re
    simp [z,angleLog_re]
    exact Real.log_nonpos (by linarith [ht.1]) (by linarith [ht.2])
  have hz0:z 0=(Real.log 2:ℂ)+angleLog α:=by
    unfold z;rw [mul_zero,add_zero,one_div,Real.log_inv,neg_neg]
  have hz1:z 1=angleLog α:=by
    unfold z
    norm_num
  have hzC:ContinuousOn z unitInterval:=by
    unfold z
    have hh:∀t∈unitInterval,(1:ℝ)/2+(1/2)*t≠0:=fun t ht=>by linarith [ht.1]
    fun_prop (disch:=assumption)
  let η₁:Path (A ((Real.log 2:ℂ)+angleLog α)) (A (angleLog α)) :=
    ⟨⟨fun t=>A (z t),hAc.comp_continuous (hzC.comp_continuous continuous_subtype_val Subtype.property) (fun t=>hz _ t.2)⟩,
      by change A (z 0)=_;rw [hz0],by change A (z 1)=_;rw [hz1]⟩
  have hη₁:∀t,η₁ t∈ball (0:ℂ) 1:=fun t=>mem_ball1.2 (hAm _ (hz _ t.2))
  have hP₁:∀t,Q (η₁ t)=((actual_phase_jordan G hj).rad (q:=1/2) (by norm_num) (by norm_num) (norm_phaseAngle α)) t:=by
    intro t
    change Q (A (z t))=G.H j (rd (1/2) (phaseAngle α) t)
    rw [hAe _ (hz _ t.2)];congr 1
    dsimp [z]
    rw [neg_add,Complex.exp_add,exp_angleLog,←Complex.ofReal_neg,neg_neg,←Complex.ofReal_exp,Real.exp_log (by linarith [t.2.1])]
    congr 2 <;> ring
  let f:ℝ→ℂ:=fun t=>L (s-Real.log t/Real.log d)
  have hdc:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hfc:ContinuousOn f (Ioi 0):=by
    refine hL.cont.comp_continuousOn ?_
    have hh:∀t∈Ioi (0:ℝ),t≠0:=fun t ht=>ne_of_gt ht
    fun_prop (disch:=assumption)
  have hfl:Tendsto f (𝓝[>]0) (𝓝 (A (angleLog α))):=by
    apply hL.lim.comp
    have hh:=Real.tendsto_log_nhdsGT_zero.atBot_div_const (Real.log_pos hdc)
    have hh' := tendsto_atTop_add_const_left _ s (tendsto_neg_atBot_atTop.comp hh)
    exact hh'.congr (fun t=>by simp only [Function.comp_apply];ring)
  let f₀:=Function.update f 0 (A (angleLog α))
  have hf₀:ContinuousOn f₀ unitInterval:=by
    rw [show f₀=Function.update f 0 (A (angleLog α)) from rfl,continuousOn_update_iff]
    have hsub:unitInterval\{0}⊆Ioi (0:ℝ):=fun x hx=>lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    refine ⟨hfc.mono hsub,fun _=>hfl.mono_left (nhdsWithin_mono _ hsub)⟩
  have hf₀1:f₀ 1=L s:=by simp [f₀,f]
  let η₂:Path (A (angleLog α)) (L s):=⟨⟨fun t=>f₀ t,hf₀.comp_continuous continuous_subtype_val Subtype.property⟩,
    by change f₀ 0=_;simp [f₀],by change f₀ 1=_;exact hf₀1⟩
  have hη₂:∀t,η₂ t∈ball (0:ℂ) 1:=by
    intro t
    rcases eq_or_lt_of_le t.2.1 with ht|ht
    · have et:t=0:=Subtype.ext ht.symm
      rw [et,η₂.source];exact mem_ball1.2 (hAm _ (angleLog_H α))
    · change f₀ t∈_
      unfold f₀
      rw [Function.update_of_ne ht.ne']
      exact (hL.lift _).1
  have hP₂:∀t,Q (η₂ t)=R t:=by
    intro t
    rcases eq_or_lt_of_le t.2.1 with ht|ht
    · have et:t=0:=Subtype.ext ht.symm
      rw [et,η₂.source,R.source,hAe _ (angleLog_H α),exp_angleLog]
    · change Q (f₀ t)=R t
      unfold f₀
      rw [Function.update_of_ne ht.ne']
      dsimp [f]
      rw [(hL.lift _).2,hR t (show 0<t from ht)]
  refine ⟨η₁.trans η₂,fun t=>?_ ,fun t=>?_⟩
  · rw [Path.trans_apply];split_ifs <;> first | exact hη₁ _ | exact hη₂ _
  · rw [Path.trans_apply,Path.trans_apply];split_ifs <;> first | exact hP₁ _ | exact hP₂ _

/-- The literal radius-plus-positive-height ray used in Stage B--E is
admissible at all nonnegative depths. -/
theorem actual_reference_admissible {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) {α θ s:ℝ} (hs:0≤s)
    (R:Path (G.H j (phaseAngle α)) (dynamicalDepthPoint d hd c θ s))
    (hR:∀t:I,0<t→R t=dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d)):
    ∀t,PhysicalAdmissible d p c G ((((actual_phase_jordan G hj).rad (q:=1/2)
      (by norm_num) (by norm_num) (norm_phaseAngle α)).trans R) t):=by
  have hbound:∀v:ℂ,‖v‖=1→PhysicalAdmissible d p c G (G.H j v):=by
    intro v hv
    have hF:=(actual_center_phase_unit_boundary hd hc G hj hv).2
    have hK:G.H j v∈filledJuliaSet d c:=by
      have:=frontier_subset_closure hF
      rwa [(isClosed_filledJuliaSet hd c).closure_eq] at this
    refine ⟨by rw [greenPotential_zero_of_mem_filled hd hK];norm_num,?_⟩
    intro i hi b hb he
    obtain ⟨B,e⟩:=G.chart i hi.le
    have hmem:G.H i b∈interior (filledJuliaSet d c):=connectedComponentIn_subset _ _
      (e.symm ▸ B.bijInner.mapsTo (mem_ball1.2 hb))
    rw [he] at hmem
    exact (hF.2 hmem).elim
  have hRAdm:∀t:I,PhysicalAdmissible d p c G (R t):=by
    intro t
    rcases eq_or_lt_of_le t.2.1 with ht|ht
    · have e:t=0:=Subtype.ext ht.symm
      rw [e,R.source];exact hbound _ (norm_phaseAngle α)
    · have e:=hR t (show 0<t from ht)
      have hg:=depthPoint_green hd (c:=c) (θ:=θ) (τ:=s-Real.log t/Real.log d)
        (by rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];positivity)
      have hpow:(d:ℝ)^(-s)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤d by omega)) (by linarith)
      have hPos:0<(d:ℝ)^(-s)*t:=mul_pos (by positivity) ht
      refine ⟨?_,?_⟩
      · rw [e,hg,depth_height_mul hd ht];nlinarith [t.2.2]
      · intro i hi b hb he
        have hh:=GeneralMultibrot.SatelliteActualAdmissibleRetraction.actual_phase_green_zero hd G hi hb
        rw [he,e,hg,depth_height_mul hd ht] at hh
        exact (hPos.ne' hh).elim
  intro t
  rw [Path.trans_apply]
  split_ifs
  · change PhysicalAdmissible d p c G (G.H j (rd (1/2) (phaseAngle α) _))
    obtain ⟨h1,h2⟩:=rd_norm (q:=1/2) (by norm_num) (by norm_num) (norm_phaseAngle α)
      (show (2*(t:ℝ))∈Icc 0 1 from ⟨by linarith [t.2.1],by linarith⟩)
    rcases h2.eq_or_lt with he|he
    · exact hbound _ he
    · exact actual_adm_radius hd hc G hj he h1
  · exact hRAdm _

/-- Final Stage F for the literal physical reference path and arbitrary
genuine closed logarithmic arm and based exterior lift. -/
theorem actual_stage_F_reference {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀v∈H,‖A v‖<1)
    (hAe:∀v∈H,Q (A v)=G.H j (exp (-v)))
    {α θ s:ℝ} (hs:0≤s) {L:ℝ→ℂ} (hL:End d hd c Q A α θ L)
    (R:Path (G.H j (phaseAngle α)) (dynamicalDepthPoint d hd c θ s))
    (hR:∀t:I,0<t→R t=dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d))
    {ℓ:ℝ} (hS:Short (centerMarks d c)ᶜ (ed (centerMarks d c))
      (((actual_phase_jordan G hj).rad (q:=1/2) (by norm_num) (by norm_num)
        (norm_phaseAngle α)).trans R) ℓ):
    PairLen d p c G Q A α L s ((4*(4000*(512/(1/2:ℝ)^4)))*ℓ):=by
  obtain ⟨η,hη,hP⟩:=actual_reference_lift hd G hj hAc hAm hAe hL R hR
  exact actual_stage_F hd hc G hQ η hη hP (actual_reference_admissible hd hc G hj hs R hR) hS

end GeneralMultibrot.SatelliteActualReferencePath
