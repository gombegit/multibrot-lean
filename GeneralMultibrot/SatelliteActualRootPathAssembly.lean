/- SPDX-License-Identifier: Apache-2.0
Complete actual root local access assembly for all unicritical degrees.
Given the actual physical parent/child conformal return charts and
positive-side continued periodic boundary mark, all analytic local
path hypotheses are derived from the exact disk returns, actual chart
normal-family convergence, finite-gap real model compactness and
simple-period persistence. No closed chart at the root is assumed. -/
module
public import GeneralMultibrot.SatelliteMovingJointChart
public import GeneralMultibrot.SatellitePositiveBoundaryCoordinates
public import GeneralMultibrot.SatelliteActualLocalPaths

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteMovingJointChart
open GeneralMultibrot.SatellitePositiveBoundaryCoordinates GeneralMultibrot.SatelliteActualLocalPaths
open GeneralMultibrot.SatelliteRotatedReturnRegularization
open GeneralMultibrot.SatelliteRealOrbitCompactness GeneralMultibrot.SatelliteRealOrbitLimit
open GeneralMultibrot.SatelliteRootRealExpansion GeneralMultibrot.SatelliteMovingRealInverse
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteActualRootPathAssembly
noncomputable section
open scoped Classical
set_option maxHeartbeats 3300000

lemma moving_iterate_conj {d n k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {c : ℂ} {s : ℝ} (hs : s∈Ioo (-1:ℝ) 1) {Φ : ℂ→ℂ}
    (hConj : ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (moving d k ξ s z)) (m : ℕ)
    {z : ℂ} (hz : z∈Hp) :
    (criticalIter d c)^[m*n] (Φ z)=Φ ((moving d k ξ s)^[m] z) := by
  rw [Nat.mul_comm m n,Function.iterate_mul]
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact hConj _ ((moving_maps hd hk hξ hs).iterate m hz)

/-- Actual finite marked root-periodicity cannot collapse to a fixed
point merely because d>2 has additional real fixed points. This proof
uses the physically normalized moving family and the simple limiting
iterate, not the quadratic arithmetic statement. -/
theorem actual_root_mark_nonfixed {d k m : ℕ} (hd : 2≤d) (hk : 0<k) (hm : 0<m)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) (U : Ultrafilter ℝ) (hU : (U:Filter ℝ)≤𝓝 0)
    {v : ℝ→ℂ} {v₀:ℂ} (hReal : v₀.im=0) (hLim : Tendsto v U (𝓝 v₀))
    (hShift : Tendsto (fun s=>moving d k ξ s (v s)) U (𝓝 (rootHalfPlaneModel d v₀)))
    (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v₀)≠0)
    (hFix : (rootHalfPlaneModel d)^[m] v₀=v₀)
    (hMark : ∀ᶠ s in (U:Filter ℝ),(moving d k ξ s)^[m] (v s)=v s ∧ moving d k ξ s (v s)≠v s) :
    rootHalfPlaneModel d v₀≠v₀ := by
  intro he
  let P : ℝ→ℂ→ℂ:=fun s=>(moving d k ξ s)^[m]
  have hP0 : P 0=(rootHalfPlaneModel d)^[m]:=by dsimp [P];rw [moving_zero (by omega)]
  obtain ⟨M,_,hM,hD⟩ := root_model_iterate_expansion hd hReal hPole
  have hDer : HasDerivAt (P 0) (M:ℂ) v₀:=by rwa [hP0]
  have hFix' : P 0 v₀=v₀:=by rwa [hP0]
  have hNice : Nice P v₀:=moving_iterate_nice (by omega) hk hξ hPole
  obtain ⟨h,r,δ,_,_,W⟩:=exists_Inv hNice hDer (hM hm) hFix' one_pos
  rw [he] at hShift
  have hT : ∀ᶠ s in (U:Filter ℝ),moving d k ξ s (v s)∈closedBall v₀ r :=
    hShift.eventually (closedBall_mem_nhds _ W.r_pos)
  have hV : ∀ᶠ s in (U:Filter ℝ),v s∈closedBall v₀ r :=
    hLim.eventually (closedBall_mem_nhds _ W.r_pos)
  have hS : ∀ᶠ s in (U:Filter ℝ),s∈Ioo (-δ) δ :=
    hU (Ioo_mem_nhds (by linarith [W.δ_pos]) W.δ_pos)
  obtain ⟨s,hs,hv,hw,hMark'⟩:=(hS.and (hV.and (hT.and hMark))).exists
  have hxFix : P s (v s)=v s:=hMark'.1
  have hShiftFix : P s (moving d k ξ s (v s))=moving d k ξ s (v s):=by
    change (moving d k ξ s)^[m] (moving d k ξ s (v s))=moving d k ξ s (v s)
    rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',hMark'.1]
  exact hMark'.2 (W.fix_unique hs hw hv hShiftFix hxFix)

/-- The actual root local paths, with the analytic hypotheses
hJoint, hNice, hReal and the marked ultrafilter sequence all supplied
by the derived true models. Only the actual physical charts and
continued positive-side boundary mark (from ray motion), together
with actual root cycle classification, enter. -/
theorem actual_root_local_paths {d n k m : ℕ} (hd : 2≤d) (hn : 0<n) (hk : 0<k) (hm : 0<m)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {c : ℝ→ℂ} (hc : ContinuousOn c (Icc (-1) 1)) {Φ : ℝ→ℂ→ℂ}
    (hA : ∀ s∈Ioo (-1:ℝ) 1,Conf (Φ s) (fatouComponent d (c s) 0))
    (hBase : ∀ s∈Ioo (-1:ℝ) 1,Φ s I=0)
    (hConj : ∀ s∈Ioo (-1:ℝ) 1,∀ z∈Hp,(criticalIter d (c s))^[n] (Φ s z)=Φ s (moving d k ξ s z))
    (hJ : ∀ s∈Ioo (0:ℝ) 1,TauCeti.IsJordanCurve (frontier (fatouComponent d (c s) 0)))
    (hcyc : ∀ y : ℂ,∀ l : ℕ,0<l→(criticalIter d (c 0))^[l] y=y→
      1<‖deriv ((criticalIter d (c 0))^[l]) y‖ ∨ (criticalIter d (c 0))^[n] y=y)
    {x : ℝ→ℂ} (hxC : ContinuousOn x (Icc (-1) 1))
    (hxF : ∀ s∈Icc (-1:ℝ) 1,(criticalIter d (c s))^[m*n] (x s)=x s)
    (hxNot : ∀ s∈Ioo (0:ℝ) 1,(criticalIter d (c s))^[n] (x s)≠x s)
    (hxBd : ∀ s∈Ioo (0:ℝ) 1,x s∈frontier (fatouComponent d (c s) 0)) :
    ∃ v₀:ℂ,v₀.im=0 ∧
      ∀ ε>0,∃ δ>0,δ<1 ∧ ∃ ϖ : ℝ→ℝ→ℂ,
        ContinuousOn (fun q:ℝ × ℝ => ϖ q.1 q.2) (Ioo (-δ) δ×ˢ Icc 0 1) ∧
        (∀ s∈Ioo (-δ) δ,(∀ t∈Icc (0:ℝ) 1,‖ϖ s t-v₀‖<ε) ∧
          (∀ t∈Ico (0:ℝ) 1,0<(ϖ s t).im) ∧ (ϖ s 1).im=0) ∧
        ϖ 0 1=v₀ ∧
        ContinuousOn (fun q : ℝ × ℝ => if q.2<1 then Φ q.1 (ϖ q.1 q.2) else x q.1) (Ioo (-δ) δ×ˢ Icc 0 1) := by
  let P : ℝ→ℂ→ℂ:=fun s=>(moving d k ξ s)^[m]
  let σ := fun s:ℝ=>positiveScale d (widthParam s)
  have h₀ : (0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have hA0 := hA 0 h₀
  have hRConj : ∀ z∈Hp,(criticalIter d (c 0))^[n] (Φ 0 z)=Φ 0 (rootHalfPlaneModel d z) := by
    intro z hz
    have h := hConj 0 h₀ z hz
    rwa [moving_zero (by omega)] at h
  have hP0 : P 0=(rootHalfPlaneModel d)^[m]:=by dsimp [P];rw [moving_zero (by omega)]
  have hJoint := actual_joint_chart hd hk hξ (hc.mono Ioo_subset_Icc_self) hA hBase hConj
  have hAll (s : ℝ) (hs : s∈Ioo (-1:ℝ) 1) (z : ℂ) (hz : z∈Hp) :
      (criticalIter d (c s))^[m*n] (Φ s z)=Φ s (P s z) :=
    moving_iterate_conj (by omega) hk hξ hs (hConj s hs) m hz
  have hSel (s : ℝ) : ∃ v:ℂ,s∈Ioo (0:ℝ) 1→v.im=0 ∧
      (∀ j:ℕ,(modelDen d).eval ((scaledRoot d (σ s))^[j] v)≠0) ∧
      (scaledRoot d (σ s))^[m] v=v ∧ scaledRoot d (σ s) v≠v ∧
      Tendsto (Φ s) (𝓝[Hp] v) (𝓝 (x s)) := by
    by_cases hs:s∈Ioo (0:ℝ) 1
    · have hs' : s∈Ioo (-1:ℝ) 1:=⟨by linarith [hs.1],hs.2⟩
      have hC (z : ℂ) (hz : z∈Hp) :
          (criticalIter d (c s))^[n] (Φ s z)=Φ s (normalizedReturn d 1 (widthParam s) z) := by
        rw [←moving_pos_actual (by omega) hs.1 hs.2 hz]
        exact hConj s hs' z hz
      have ht:=widthParam_in (by rw [abs_of_pos hs.1];exact hs.2) hs.1.ne'
      have hF := hxF s (Ioo_subset_Icc_self hs')
      rw [Nat.mul_comm m n,Function.iterate_mul] at hF
      obtain ⟨v,hv⟩:=actual_positive_boundary_coordinate hd hm ht.1 ht.2 (hA s hs') (hJ s hs) hC (hxBd s hs) hF (hxNot s hs)
      exact ⟨v,fun _=>hv⟩
    · exact ⟨0,fun h=>False.elim (hs h)⟩
  choose v hv using hSel
  let U:=Ultrafilter.of (𝓝[>] (0:ℝ))
  have hU : (U:Filter ℝ)≤𝓝[>] (0:ℝ):=Ultrafilter.of_le _
  have hU0 : (U:Filter ℝ)≤𝓝 0:=hU.trans nhdsWithin_le_nhds
  have hV : ∀ᶠ s in (U:Filter ℝ),s∈Ioo (0:ℝ) 1:=hU (Ioo_mem_nhdsGT one_pos)
  have hσT : Tendsto σ U (𝓝 1) := by
    have hT : Tendsto widthParam U (𝓝 (1:ℝ)) := by
      rw [←widthParam_zero]
      exact (widthParam_continuousAt 0).tendsto.mono_left hU0
    have h := (positiveScale_continuousAt_one (show 0<d by omega)).tendsto.comp hT
    simpa [σ,Function.comp_def,positiveScale_one (show 0<d by omega)] using h
  have hMarks : ∀ᶠ s in (U:Filter ℝ),(1/2:ℝ)≤σ s∧σ s≤1∧(v s).im=0∧
      (scaledRoot d (σ s))^[m] (v s)=v s∧∀ j:ℕ,(modelDen d).eval ((scaledRoot d (σ s))^[j] (v s))≠0 := by
    filter_upwards [hV,hσT.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)] with s hs hσ
    have ht:=widthParam_in (by rw [abs_of_pos hs.1];exact hs.2) hs.1.ne'
    have h:=hv s hs
    exact ⟨hσ.le,positiveScale_le_one (by omega) ht.1.le ht.2.le,h.1,h.2.2.1,h.2.1⟩
  obtain ⟨v₀,hReal,hVlim,hFix,hOrbit⟩:=actual_scaled_real_periodic_limit U hd hm hσT hMarks
  have hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v₀)≠0:=fun j _=>(hOrbit j).1
  have hPosEq (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : moving d k ξ s=scaledRoot d (σ s) := by
    funext z;rw [moving,if_pos hs.1.le,pos,positiveReg_real]
  have hShift : Tendsto (fun s=>moving d k ξ s (v s)) U (𝓝 (rootHalfPlaneModel d v₀)) := by
    have h := (hOrbit 1).2
    simp only [Function.iterate_one] at h
    exact h.congr' (hV.mono fun s hs=>by
      change scaledRoot d (σ s) (v s)=moving d k ξ s (v s)
      rw [hPosEq s hs])
  have hMarked : ∀ᶠ s in (U:Filter ℝ),P s (v s)=v s ∧ moving d k ξ s (v s)≠v s := by
    filter_upwards [hV] with s hs
    have h:=hv s hs
    dsimp [P];rw [hPosEq s hs]
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  have hNot := actual_root_mark_nonfixed hd hk hm hξ U hU0 hReal hVlim hShift hPole hFix hMarked
  have hMark : ∀ᶠ s in (U:Filter ℝ),P s (v s)=v s ∧ Tendsto (Φ s) (𝓝[Hp] (v s)) (𝓝 (x s)) := by
    filter_upwards [hV,hMarked] with s hs hm
    exact ⟨hm.1,(hv s hs).2.2.2.2⟩
  have hNice : Nice P v₀:=moving_iterate_nice (by omega) hk hξ hPole
  have hRealP (s : ℝ) (_ : s∈Ioo (-1:ℝ) 1) (w : ℂ) (hw : w.im=0) : (P s w).im=0:=
    moving_iterate_real d k ξ s hw m
  refine ⟨v₀,hReal,fun ε hε=>?_⟩
  exact actual_local_paths hd hn hm hc hA0 hRConj hJoint hAll hP0 hReal hPole hFix hNot hNice hRealP hcyc
    hxC hxF U hU hVlim hMark hε

end
end GeneralMultibrot.SatelliteActualRootPathAssembly
