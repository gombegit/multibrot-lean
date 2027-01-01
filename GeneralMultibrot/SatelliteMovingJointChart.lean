/- SPDX-License-Identifier: Apache-2.0
Joint continuity of the actual normalized half-plane return for all
interior parameters, and of the actual moving conformal Fatou charts
by two-mark normal-family uniqueness. No root boundary chart is used. -/
module
public import GeneralMultibrot.SatelliteMovingNormalizedReturn
public import GeneralMultibrot.SatelliteTwoMarkRootLimit

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteBoundaryReturn
open GeneralMultibrot.SatelliteFarReturnQuantitative GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteTwoMarkRootLimit
open GeneralMultibrot.SatelliteMovingRealInverse GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteMovingJointChart
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

lemma fromHP_joint_cont {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) :
    ContinuousAt (fun p : ℝ × ℂ=>fromHalfPlane p.1 p.2) (t,z) := by
  have hQ : ContinuousAt (fun p:ℝ × ℂ=>(scaleWidth p.1:ℂ)) (t,z) := by
    unfold scaleWidth
    fun_prop (disch := change 1+t≠0;linarith)
  have hA : ContinuousAt (fun p:ℝ × ℂ=>(scaleWidth p.1:ℂ)*p.2) (t,z) := hQ.mul continuousAt_snd
  have hz' : (scaleWidth t:ℂ)*z∈Hp := by
    change 0<((scaleWidth t:ℂ)*z).im
    simpa [mul_im] using mul_pos (scaleWidth_pos ht ht') hz
  unfold fromHalfPlane chi
  exact ((hA.sub continuousAt_const).div (hA.add continuousAt_const) (add_I_ne hz')).neg

lemma toHP_joint_cont {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    ContinuousAt (fun p : ℝ × ℂ=>toHalfPlane p.1 p.2) (t,w) := by
  have hQ : ContinuousAt (fun p:ℝ × ℂ=>(scaleWidth p.1:ℂ)) (t,w) := by
    unfold scaleWidth
    fun_prop (disch := change 1+t≠0;linarith)
  have hw' : -w∈ball (0:ℂ) 1:=by simpa [mem_ball_zero_iff] using hw
  have hDen : 1-(-w)≠0:=one_sub_ne hw'
  have hCont : ContinuousAt (fun p:ℝ × ℂ=>cay (-p.2)) (t,w) := by
    unfold cay
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_snd.neg)).div
      (continuousAt_const.sub continuousAt_snd.neg) hDen
  unfold toHalfPlane
  exact hCont.div hQ (by exact_mod_cast (scaleWidth_pos ht ht').ne')

lemma diskPhase_joint_cont {d : ℕ} (hd : 0<d) (ξ : ℂ) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    ContinuousAt (fun p : ℝ × ℂ=>diskPhase d ξ p.1 p.2) (t,w) := by
  have hT : ‖(t:ℂ)‖<1:=by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hM := norm_ne_prod_one hT (mem_ball_zero_iff.mp hw).le
  have hR : ContinuousAt (fun p:ℝ × ℂ=>ratio (p.1:ℂ) p.2) (t,w):=by
    unfold ratio
    have hCast : ContinuousAt (fun p:ℝ × ℂ=>(p.1:ℂ)) (t,w):=continuous_ofReal.continuousAt.comp continuousAt_fst
    exact (hCast.sub continuousAt_snd).div (continuousAt_const.sub (hCast.mul continuousAt_snd)) hM
  have hRP : ‖(ratio (t:ℂ) w)^d‖≤1:=by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ratio_norm_le_one ht ht'.le (mem_ball_zero_iff.mp hw).le)
  have hTP : ‖(t:ℂ)^d‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hT hd.ne'
  have hDen := norm_ne_prod_one hTP hRP
  have hCast : ContinuousAt (fun p:ℝ × ℂ=>(p.1:ℂ)) (t,w):=continuous_ofReal.continuousAt.comp continuousAt_fst
  exact continuousAt_const.mul (((hCast.pow _).sub (hR.pow _)).div
    (continuousAt_const.sub ((hCast.pow _).mul (hR.pow _))) hDen)

lemma normalizedReturn_joint_cont {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1)
    {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) :
    ContinuousAt (fun p : ℝ × ℂ=>normalizedReturn d ξ p.1 p.2) (t,z) := by
  have hW := width_from_half_maps ht ht' hz
  have hB := diskPhase_maps hd hξ ht ht' hW
  have hWc := fromHP_joint_cont ht ht' hz
  have hBc := diskPhase_joint_cont hd ξ ht ht' hW
  have hP : ContinuousAt (fun p:ℝ × ℂ=>diskPhase d ξ p.1 (fromHalfPlane p.1 p.2)) (t,z) :=
    ContinuousAt.comp (g:=fun p:ℝ × ℂ=>diskPhase d ξ p.1 p.2) (f:=fun p:ℝ × ℂ=>(p.1,fromHalfPlane p.1 p.2)) hBc (continuousAt_fst.prodMk hWc)
  exact ContinuousAt.comp (g:=fun p:ℝ × ℂ=>toHalfPlane p.1 p.2) (f:=fun p:ℝ × ℂ=>(p.1,diskPhase d ξ p.1 (fromHalfPlane p.1 p.2)))
    (toHP_joint_cont ht ht' hB) (continuousAt_fst.prodMk hP)

lemma normalizedIter_joint_cont {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1)
    {t : ℝ} (ht : 0≤t) (ht' : t<1) {z : ℂ} (hz : z∈Hp) (j : ℕ) :
    ContinuousAt (fun p:ℝ × ℂ=>(normalizedReturn d ξ p.1)^[j] p.2) (t,z) := by
  induction j with
  | zero=>exact continuousAt_snd
  | succ j ih=>
    have hm := (normalizedReturn_maps hd hξ ht ht').iterate j hz
    have h := normalizedReturn_joint_cont hd hξ ht ht' hm
    have hC : ContinuousAt (fun p:ℝ × ℂ=>normalizedReturn d ξ p.1 ((normalizedReturn d ξ p.1)^[j] p.2)) (t,z) :=
      ContinuousAt.comp (g:=fun p:ℝ × ℂ=>normalizedReturn d ξ p.1 p.2)
        (f:=fun p:ℝ × ℂ=>(p.1,(normalizedReturn d ξ p.1)^[j] p.2)) h (continuousAt_fst.prodMk ih)
    simpa only [Function.iterate_succ_apply'] using hC

theorem moving_joint_Hp {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) :
    ContinuousOn (fun p:ℝ × ℂ=>moving d k ξ p.1 p.2) (Ioo (-1:ℝ) 1×ˢHp) := by
  intro p hp
  rcases lt_trichotomy p.1 0 with h|h|h
  · have ht := widthParam_in (by rw [abs_of_neg h];linarith [hp.1.1]) h.ne
    have hN:=normalizedIter_joint_cont hd (hξ.norm'_eq_one (by omega)) ht.1.le ht.2 hp.2 k
    have hP : ContinuousAt (fun q:ℝ × ℂ=>(widthParam q.1,q.2)) p :=
      ((widthParam_continuousAt p.1).comp continuousAt_fst).prodMk continuousAt_snd
    have hCont : ContinuousAt (fun q:ℝ × ℂ=>(normalizedReturn d ξ (widthParam q.1))^[k] q.2) p :=
      ContinuousAt.comp (g:=fun q:ℝ × ℂ=>(normalizedReturn d ξ q.1)^[k] q.2) (f:=fun q:ℝ × ℂ=>(widthParam q.1,q.2)) hN hP
    have hEv : ∀ᶠ q:ℝ × ℂ in 𝓝 p,moving d k ξ q.1 q.2=(normalizedReturn d ξ (widthParam q.1))^[k] q.2 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Hp).mem_nhds (show p∈Ioo (-1:ℝ) 0×ˢHp from ⟨⟨hp.1.1,h⟩,hp.2⟩)]
        with q hq
      exact moving_neg_actual hd hk hξ hq.1.2 hq.1.1 hq.2
    exact (hCont.congr_of_eventuallyEq hEv).continuousWithinAt
  · have hPole := modelDen_ne_on_Hp hd hp.2
    obtain ⟨ρ,hρ,δ,hδ,hc,_⟩:=moving_nice hd hk hξ hPole
    have hMem : p∈Ioo (-δ) δ×ˢball p.2 ρ:=by exact ⟨by rw [h];constructor <;> linarith,mem_ball_self hρ⟩
    exact (hc.continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hMem)).continuousWithinAt
  · have ht := widthParam_in (by rw [abs_of_pos h];exact hp.1.2) h.ne'
    have hN:=normalizedReturn_joint_cont hd norm_one ht.1.le ht.2 hp.2
    have hP : ContinuousAt (fun q:ℝ × ℂ=>(widthParam q.1,q.2)) p :=
      ((widthParam_continuousAt p.1).comp continuousAt_fst).prodMk continuousAt_snd
    have hCont : ContinuousAt (fun q:ℝ × ℂ=>normalizedReturn d 1 (widthParam q.1) q.2) p :=
      ContinuousAt.comp (g:=fun q:ℝ × ℂ=>normalizedReturn d 1 q.1 q.2) (f:=fun q:ℝ × ℂ=>(widthParam q.1,q.2)) hN hP
    have hEv : ∀ᶠ q:ℝ × ℂ in 𝓝 p,moving d k ξ q.1 q.2=normalizedReturn d 1 (widthParam q.1) q.2 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Hp).mem_nhds (show p∈Ioo (0:ℝ) 1×ˢHp from ⟨⟨h,hp.1.2⟩,hp.2⟩)]
        with q hq
      exact moving_pos_actual hd hq.1.1 hq.1.2 hq.2
    exact (hCont.congr_of_eventuallyEq hEv).continuousWithinAt

lemma diskPhase_holo {d : ℕ} (hd : 0<d) (ξ : ℂ) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    DifferentiableOn ℂ (diskPhase d ξ t) (ball 0 1) := by
  intro w hw
  have hT : ‖(t:ℂ)‖<1:=by simpa [norm_real,Real.norm_of_nonneg ht] using ht'
  have hM := norm_ne_prod_one hT (mem_ball_zero_iff.mp hw).le
  have hR : DifferentiableAt ℂ (ratio (t:ℂ)) w := by
    unfold ratio;fun_prop (disch := assumption)
  have hRP : ‖(ratio (t:ℂ) w)^d‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (ratio_norm_le_one ht ht'.le (mem_ball_zero_iff.mp hw).le)
  have hTP : ‖(t:ℂ)^d‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hT hd.ne'
  have hDen := norm_ne_prod_one hTP hRP
  exact ((differentiableAt_const ξ).mul ((((differentiableAt_const ((t:ℂ)^d)).sub (hR.pow _)).div
    ((differentiableAt_const (1:ℂ)).sub ((differentiableAt_const ((t:ℂ)^d)).mul (hR.pow _))) hDen))).differentiableWithinAt

lemma diskPhase_norm_contract {d : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : ‖ξ‖=1)
    {t : ℝ} (ht : 0≤t) (ht' : t<1) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    ‖diskPhase d ξ t w‖≤‖w‖ := by
  have h0 : diskPhase d ξ t 0=0:=by simp [diskPhase,complexDiskReturn]
  exact Complex.norm_le_norm_of_mapsTo_ball (diskPhase_holo hd ξ ht ht')
    ((diskPhase_maps hd hξ ht ht').mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.mp hw)

lemma diskPhase_iter_first_contract {d : ℕ} (hd : 2≤d) {ξ : ℂ} (hξ : ‖ξ‖=1)
    {t : ℝ} (ht : 0<t) (ht' : t<1) (j : ℕ) (hj : 0<j) :
    ‖(diskPhase d ξ t)^[j] (t:ℂ)‖<t := by
  have hF:=diskPhase_maps (by omega : 0<d) hξ ht.le ht'
  have hT : (t:ℂ)∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg ht.le];exact ht'
  have hFirst : diskPhase d ξ t (t:ℂ)=ξ*(t:ℂ)^d:=by
    have hZ : (0:ℂ)^d=0:=zero_pow (by omega : d≠0)
    simp [diskPhase,complexDiskReturn,hZ]
  have hStrict : t^d<t := by
    have h := pow_lt_one₀ ht.le ht' (show d-1≠0 by omega)
    have hh := mul_lt_mul_of_pos_left h ht
    rw [←pow_succ',show d-1+1=d by omega,mul_one] at hh
    exact hh
  induction j,hj using Nat.le_induction with
  | base=>rw [Function.iterate_one,hFirst,norm_mul,norm_pow,hξ,one_mul,norm_real,Real.norm_of_nonneg ht.le];exact hStrict
  | succ j hj ih=>rw [Function.iterate_succ_apply'];exact (diskPhase_norm_contract (by omega) hξ ht.le ht' (hF.iterate j hT)).trans_lt ih

lemma normalizedIter_I_nonfixed {d : ℕ} (hd : 2≤d) {ξ : ℂ} (hξ : ‖ξ‖=1)
    {t : ℝ} (ht : 0<t) (ht' : t<1) {j : ℕ} (hj : 0<j) :
    (normalizedReturn d ξ t)^[j] I≠I := by
  have hW : (t:ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg ht.le];exact ht'
  intro he
  rw [normalized_iter_disk (by omega) hξ ht.le ht' I_mem j,fromHalfPlane_I ht.le] at he
  have hB := (diskPhase_maps (by omega : 0<d) hξ ht.le ht').iterate j hW
  have h := congrArg (fromHalfPlane t) he
  rw [width_from_to ht.le ht' hB,fromHalfPlane_I ht.le] at h
  have hh:=diskPhase_iter_first_contract hd hξ ht ht' j hj
  rw [h,norm_real,Real.norm_of_nonneg ht.le] at hh
  exact (lt_irrefl _) hh

lemma moving_I_nonfixed {d k : ℕ} (hd : 2≤d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {s : ℝ} (hs : s∈Ioo (-1:ℝ) 1) : moving d k ξ s I≠I := by
  rcases lt_trichotomy s 0 with h|h|h
  · have ht := widthParam_in (by rw [abs_of_neg h];linarith [hs.1]) h.ne
    rw [moving_neg_actual (by omega) hk hξ h hs.1 I_mem]
    exact normalizedIter_I_nonfixed hd (hξ.norm'_eq_one (by omega)) ht.1 ht.2 hk
  · subst s
    rw [moving_zero (by omega)]
    have hGI : rootHalfPlaneModel d I=(d:ℂ)*I := by
      unfold rootHalfPlaneModel
      rw [sub_self,zero_pow (by omega : d≠0),add_zero,sub_zero]
      have hI : I+I≠0:=by intro he;have h:=congrArg im he;simp at h
      field_simp [pow_ne_zero d hI] <;> ring
    rw [hGI]
    intro he
    have h := congrArg im he
    simp [mul_im] at h
    exact (by omega : d≠1) (by exact_mod_cast h)
  · have ht := widthParam_in (by rw [abs_of_pos h];exact hs.2) h.ne'
    rw [moving_pos_actual (by omega) h hs.2 I_mem]
    simpa using (normalizedIter_I_nonfixed hd norm_one ht.1 ht.2 (j:=1) one_pos)

/-- Joint actual open chart family derived from its true moving
physical second marked orbit point. Every normalized model now comes
from its actual polynomial, not from a hypothetical limiting chart. -/
theorem actual_joint_chart {d n k : ℕ} (hd : 2≤d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {c : ℝ→ℂ} (hc : ContinuousOn c (Ioo (-1:ℝ) 1)) {Φ : ℝ→ℂ→ℂ}
    (hA : ∀ s∈Ioo (-1:ℝ) 1,Conf (Φ s) (fatouComponent d (c s) 0))
    (hBase : ∀ s∈Ioo (-1:ℝ) 1,Φ s I=0)
    (hConj : ∀ s∈Ioo (-1:ℝ) 1,∀ z∈Hp,(criticalIter d (c s))^[n] (Φ s z)=Φ s (moving d k ξ s z)) :
    ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Ioo (-1:ℝ) 1×ˢHp) := by
  let A:=Ioo (-1:ℝ) 1
  let v:=fun s:ℝ=>moving d k ξ s I
  have hV : ∀ s∈A,v s∈Hp:=fun s hs=>moving_maps (by omega) hk hξ hs I_mem
  have hVI : ∀ s∈A,v s≠I:=fun s hs=>moving_I_nonfixed hd hk hξ hs
  have hVc : ContinuousOn v A :=
    (moving_joint_Hp (by omega) hk hξ).comp (f:=fun s:ℝ=>(s,I)) (continuousOn_id.prodMk continuousOn_const) (fun _ hs=>⟨hs,I_mem⟩)
  have hMark : ∀ s∈A,Φ s (v s)=criticalOrbit d (c s) n:=by
    intro s hs
    have h:=hConj s hs I I_mem
    rw [hBase s hs] at h
    exact h.symm
  have hTLU (s : ℝ) (hs:s∈A) : TendstoLocallyUniformlyOn Φ (Φ s) (𝓝 s) Hp:=by
    have hN : A∈𝓝 s:=isOpen_Ioo.mem_nhds hs
    refine actual_two_mark_root_limit hd ((hc s hs).continuousAt hN).tendsto (hA s hs) (hBase s hs)
      (hV s hs) (hVI s hs) ((hVc s hs).continuousAt hN).tendsto (hMark s hs) ?_
    filter_upwards [hN] with q hq
    exact ⟨hA q hq,hBase q hq,hV q hq,hMark q hq⟩
  intro p hp
  have hTL:=hTLU p.1 hp.1
  have hP : Tendsto Prod.fst (𝓝 p) (𝓝 p.1):=continuousAt_fst.tendsto
  have hSnd : Tendsto Prod.snd (𝓝 p) (𝓝 p.2):=continuousAt_snd.tendsto
  have hQ : Tendsto Prod.snd (𝓝 p) (𝓝[Hp] p.2):=tendsto_nhdsWithin_iff.mpr
    ⟨hSnd,hSnd (isOpen_Hp.mem_nhds hp.2)⟩
  have hf := (hA p.1 hp.1).diff.continuousOn _ hp.2
  have hReindex : TendstoLocallyUniformlyOn (fun q:ℝ × ℂ=>Φ q.1) (Φ p.1) (𝓝 p) Hp := by
    intro u hu z hz
    obtain ⟨t,ht,hUni⟩:=hTL u hu z hz
    exact ⟨t,ht,hP.eventually hUni⟩
  have hC : ContinuousAt (fun q:ℝ × ℂ=>Φ q.1 q.2) p := hReindex.tendsto_comp hf hp.2 hQ
  exact hC.continuousWithinAt

end
end GeneralMultibrot.SatelliteMovingJointChart
