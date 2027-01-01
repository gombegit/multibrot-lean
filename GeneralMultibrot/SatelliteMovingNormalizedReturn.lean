/- SPDX-License-Identifier: Apache-2.0
The true two-sided normalized scalar return with the radial coordinate
q. At every finite nonpole root mark this is a genuinely jointly
continuous family of holomorphic maps. Real inputs outside that local
chart may be harmlessly projected to the real axis; no such extension
affects the physical upper half-plane or any locally analytic mark. -/
module
public import GeneralMultibrot.SatelliteNegativeMarkQuantitative
public import GeneralMultibrot.SatelliteMovingRealInverse
public import GeneralMultibrot.SatelliteRootRealExpansion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteRotatedReturnRegularization GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteBoundaryReturn GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteMovingRealInverse GeneralMultibrot.SatelliteRootRealExpansion
open GeneralMultibrot.SatelliteRealOrbitCompactness
namespace GeneralMultibrot.SatelliteMovingNormalizedReturn
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

def widthParam (s : ℝ) : ℝ := radius |s|

def pos (d : ℕ) (s : ℝ) (z : ℂ) : ℂ := positiveReg d (widthParam s:ℂ) z

def neg (d k : ℕ) (ξ : ℂ) (s : ℝ) (z : ℂ) : ℂ := parentReg d k ξ (widthParam s:ℂ) z

def moving (d k : ℕ) (ξ : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  if 0≤s then pos d s z else if z.im=0 then ((neg d k ξ s z).re:ℂ) else neg d k ξ s z

lemma widthParam_zero : widthParam 0=1 := by simp [widthParam,radius]

lemma widthParam_continuousAt (s : ℝ) : ContinuousAt widthParam s := by
  unfold widthParam radius
  exact (continuousAt_const.sub continuous_abs.continuousAt).div
    (continuousAt_const.add continuous_abs.continuousAt) (by positivity)

lemma moving_zero {d k : ℕ} (hd : 0<d) (ξ : ℂ) : moving d k ξ 0=rootHalfPlaneModel d := by
  funext z;rw [moving,if_pos le_rfl,pos,widthParam_zero,ofReal_one,positiveReg_one hd]

lemma moving_real (d k : ℕ) (ξ : ℂ) (s : ℝ) {z : ℂ} (hz : z.im=0) :
    (moving d k ξ s z).im=0 := by
  by_cases hs:0≤s
  · rw [moving,if_pos hs,pos,positiveReg_real]
    exact scaledRoot_real d _ hz
  · simp [moving,hs,hz]

lemma widthParam_in {s : ℝ} (hs : |s|<1) (hs0 : s≠0) : widthParam s∈Ioo (0:ℝ) 1 :=
  radius_in _ (abs_pos.mpr hs0) hs

lemma moving_pos_actual {d k : ℕ} (hd : 0<d) {ξ : ℂ} {s : ℝ} (hs : 0<s) (hs' : s<1)
    {z : ℂ} (hz : z∈Hp) : moving d k ξ s z=normalizedReturn d 1 (widthParam s) z := by
  have ht := widthParam_in (by rwa [abs_of_pos hs]) hs.ne'
  have htN : ‖(widthParam s:ℂ)‖<1 := by simpa [norm_real,Real.norm_of_nonneg ht.1.le] using ht.2
  have hTd : ‖(widthParam s:ℂ)^d‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) htN hd.ne'
  have hχd : ‖(chi z)^d‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (chi_mem hz)) hd.ne'
  have hz' : (scaleWidth (widthParam s):ℂ)*z∈Hp := by
    change 0<((scaleWidth (widthParam s):ℂ)*z).im
    simpa [mul_im] using mul_pos (scaleWidth_pos ht.1.le ht.2) hz
  rw [moving,if_pos hs.le,pos,positiveReg_real]
  exact (positive_normalized_model hd ht.1.le ht.2 (add_I_ne hz) (add_I_ne hz')
    (modelDen_ne_on_Hp hd hz) (norm_ne_prod_one hTd hχd.le)).symm

lemma moving_neg_actual {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {s : ℝ} (hs : s<0) (hs' : -1<s) {z : ℂ} (hz : z∈Hp) :
    moving d k ξ s z=(normalizedReturn d ξ (widthParam s))^[k] z := by
  have ht := widthParam_in (by rw [abs_of_neg hs];linarith) hs.ne
  have hReal : z.im≠0 := ne_of_gt hz
  rw [moving,if_neg (not_le.mpr hs),if_neg hReal,neg]
  exact (actual_parent_regularized hd hk hξ ht.1.le ht.2 hz).symm

lemma moving_maps {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {s : ℝ} (hs : s∈Ioo (-1:ℝ) 1) : MapsTo (moving d k ξ s) Hp Hp := by
  intro z hz
  rcases lt_trichotomy s 0 with h|h|h
  · rw [moving_neg_actual hd hk hξ h hs.1 hz]
    have ht := widthParam_in (by rw [abs_of_neg h];linarith [hs.1]) h.ne
    exact (normalizedReturn_maps hd (hξ.norm'_eq_one (by omega)) ht.1.le ht.2).iterate k hz
  · subst s
    rw [moving_zero hd]
    exact rootHalfPlaneModel_maps hd hz
  · rw [moving_pos_actual hd h hs.2 hz]
    have ht := widthParam_in (by rw [abs_of_pos h];exact hs.2) h.ne'
    exact normalizedReturn_maps hd norm_one ht.1.le ht.2 hz

lemma moving_iterate_real (d k : ℕ) (ξ : ℂ) (s : ℝ) {z : ℂ} (hz : z.im=0) (m : ℕ) :
    ((moving d k ξ s)^[m] z).im=0 := by
  induction m with
  | zero=>exact hz
  | succ m ih=>rw [Function.iterate_succ_apply'];exact moving_real d k ξ s ih


lemma walk_analytic {d k : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {v : ℂ} (hPole : (modelDen d).eval v≠0) (j : ℕ) (hj : j<k) :
    AnalyticAt ℂ (fun q:ℂ × ℂ=>rotWalk d ξ j q.1 q.2) (1,v) := by
  unfold rotWalk
  exact (analyticAt_const.mul (start_analytic hd hPole)).add
    (((analyticAt_const.sub analyticAt_fst).pow 2).mul (err_analytic hd hξ hPole j hj))

/-- Complete local analytic moving-family condition for the physical
two-sided return at every finite nonpole marked point. -/
theorem moving_nice {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {v : ℂ} (hPole : (modelDen d).eval v≠0) : Nice (moving d k ξ) v := by
  let A : ℝ × ℂ→ℂ × ℂ:=fun q=>(widthParam q.1,q.2)
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ((continuous_ofReal.continuousAt.comp ((widthParam_continuousAt q.1).comp continuousAt_fst))).prodMk continuousAt_snd
  have hA0 : A (0,v)=(1,v):=by simp [A,widthParam_zero]
  have hL : Tendsto A (𝓝 (0,v)) (𝓝 (1,v)):=hA0 ▸ hA.continuousAt.tendsto
  have hPos := (positiveReg_analytic hd hPole).eventually_analyticAt
  have hNeg := (parentReg_analytic hd hk hξ hPole).eventually_analyticAt
  have hWalk := walk_analytic hd hξ hPole (k-1) (by omega)
  have hWalk1 : rotWalk d ξ (k-1) 1 v=1 := by rw [rotWalk_one,show k-1+1=k by omega,hξ.pow_eq_one]
  have hFin : ∀ᶠ p:ℂ × ℂ in 𝓝 (1,v),rotWalk d ξ (k-1) p.1 p.2≠-1 :=
    hWalk.continuousAt.eventually (isOpen_ne.mem_nhds (by change rotWalk d ξ (k-1) 1 v≠-1;rw [hWalk1];norm_num))
  have hPoleN : ∀ᶠ q:ℝ × ℂ in 𝓝 (0,v),(modelDen d).eval q.2≠0 :=
    by
      have h : ContinuousAt (fun q:ℝ × ℂ=>(modelDen d).eval q.2) (0,v) :=
        (Polynomial.continuous (modelDen d)).continuousAt.comp continuousAt_snd
      exact h.eventually (isOpen_ne.mem_nhds hPole)
  have hGood := (hL.eventually (hPos.and (hNeg.and hFin))).and hPoleN
  obtain ⟨R,hR,hRgood⟩:=Metric.eventually_nhds_iff_ball.mp hGood
  let δ:=min R (1/2)
  have hδ : 0<δ:=lt_min hR (by norm_num)
  let S := Ioo (-δ) δ ×ˢ ball v R
  have hGood' (q : ℝ × ℂ) (hq : q∈S) :
      AnalyticAt ℂ (fun p:ℂ × ℂ=>positiveReg d p.1 p.2) (A q) ∧
      AnalyticAt ℂ (fun p:ℂ × ℂ=>parentReg d k ξ p.1 p.2) (A q) ∧
      rotWalk d ξ (k-1) (widthParam q.1:ℂ) q.2≠-1 ∧ (modelDen d).eval q.2≠0 := by
    have hqB : q∈ball (0,v) R:=by
      rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by constructor <;> linarith [hq.1.1,hq.1.2,min_le_left R (1/2:ℝ)],hq.2⟩
    have h := hRgood q hqB
    exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
  have hpatch (q : ℝ × ℂ) (hq : q∈S) :
      moving d k ξ q.1 q.2=if 0≤q.1 then pos d q.1 q.2 else neg d k ξ q.1 q.2 := by
    unfold moving
    split
    · rfl
    · rename_i hs
      split
      · rename_i hReal
        have hs' : q.1<0 := lt_of_not_ge hs
        have hs1 : |q.1|<1 := by rw [abs_of_neg hs'];linarith [hq.1.1,min_le_right R (1/2:ℝ)]
        have ht := widthParam_in hs1 hs'.ne
        have h := parent_regularized_real hd hk hξ ht.1.le ht.2 hReal (hGood' q hq).2.2.2 (hGood' q hq).2.2.1
        apply Complex.ext <;> simp [neg,h]
      · rfl
  have hPc : ContinuousOn (fun q:ℝ × ℂ=>pos d q.1 q.2) S := fun q hq=>
    ((hGood' q hq).1.continuousAt.comp hA.continuousAt).continuousWithinAt
  have hNc : ContinuousOn (fun q:ℝ × ℂ=>neg d k ξ q.1 q.2) S := fun q hq=>
    ((hGood' q hq).2.1.continuousAt.comp hA.continuousAt).continuousWithinAt
  have hJoin : ContinuousOn (fun q:ℝ × ℂ=>if 0≤q.1 then pos d q.1 q.2 else neg d k ξ q.1 q.2) S := by
    apply ContinuousOn.if
    · intro q hq
      have hC : IsClosed {p:ℝ × ℂ|0≤p.1}:=isClosed_le continuous_const continuous_fst
      have hs : 0≤q.1:=by have hh:=hq.2.1;rw [hC.closure_eq] at hh;exact hh
      have hs0 : q.1=0 := by
        by_contra hne
        have hpos : 0<q.1:=lt_of_le_of_ne hs (Ne.symm hne)
        have hO : IsOpen {p:ℝ × ℂ|0<p.1}:=isOpen_lt continuous_const continuous_fst
        have hi : q∈interior {p:ℝ × ℂ|0≤p.1}:=
          interior_maximal (fun p hp=>show (0:ℝ)≤p.1 from le_of_lt (show (0:ℝ)<p.1 from hp)) hO hpos
        exact hq.2.2 hi
      rw [pos,neg,hs0,widthParam_zero,ofReal_one,positiveReg_one hd,parentReg_one hd]
    · exact hPc.mono inter_subset_left
    · exact hNc.mono inter_subset_left
  refine ⟨R,hR,δ,hδ,hJoin.congr (fun q hq=>hpatch q hq),?_⟩
  intro s hs
  have hS : ∀ w∈ball v R,(s,w)∈S:=fun _ hw=>⟨hs,hw⟩
  by_cases hSign:0≤s
  · have hA' : DifferentiableOn ℂ (pos d s) (ball v R) := by
      intro w hw
      have h := (hGood' (s,w) (hS w hw)).1
      exact (h.comp (f:=fun z:ℂ=>((widthParam s:ℂ),z)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    apply hA'.congr
    intro w hw
    rw [hpatch (s,w) (hS w hw),if_pos hSign]
  · have hA' : DifferentiableOn ℂ (neg d k ξ s) (ball v R) := by
      intro w hw
      have h := (hGood' (s,w) (hS w hw)).2.1
      exact (h.comp (f:=fun z:ℂ=>((widthParam s:ℂ),z)) (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    apply hA'.congr
    intro w hw
    rw [hpatch (s,w) (hS w hw),if_neg hSign]

theorem moving_iterate_nice {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {m : ℕ} {v : ℂ} (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v)≠0) :
    Nice (fun s=>(moving d k ξ s)^[m]) v := by
  induction m with
  | zero => refine ⟨1,one_pos,1,one_pos,?_,?_⟩ <;> simp <;> fun_prop
  | succ m ih =>
    have hPrev := ih fun j hj=>hPole j (by omega)
    have hNext := moving_nice hd hk hξ (hPole m (by omega))
    rw [←moving_zero (k:=k) hd ξ] at hNext
    convert hNext.comp hPrev using 1
    funext s
    exact Function.iterate_succ' _ _

end
end GeneralMultibrot.SatelliteMovingNormalizedReturn
