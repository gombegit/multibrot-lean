/- SPDX-License-Identifier: Apache-2.0
Actual two-sided radial path of the true parent/child parameter charts
at a marked satellite attachment. The entire pointwise family of
normalized critical-basin charts is obtained from genuine attracting
cycles and the verified root Fatou model, with continuity through the
root from the actual closed parameter charts. -/
module
public import GeneralMultibrot.SatellitePrescribedAttractingModel
public import GeneralMultibrot.SatelliteActualRootPathAssembly
public import GeneralMultibrot.ActualHyperbolicPhaseGeometry

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteMovingNormalizedReturn GeneralMultibrot.SatelliteActualRootPathAssembly
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.BasinCriticalRadius GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
namespace GeneralMultibrot.SatelliteActualPairPathModels
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000

def pairPath (d : ℕ) (Fp Fc : ℂ→ℂ) (η : ℂ) (s : ℝ) : ℂ :=
  if 0≤s then Fc (chartRadius d s) else Fp (η*(chartRadius d s:ℂ))

lemma pairPath_zero {d : ℕ} (hd : 2≤d) (Fp Fc : ℂ→ℂ) (η : ℂ) :
    pairPath d Fp Fc η 0=Fc 1 := by simp [pairPath,chartRadius_zero hd]

theorem pairPath_continuous {d : ℕ} (hd : 2≤d) {η : ℂ} (hη : ‖η‖=1)
    {Fp Fc : ℂ→ℂ} (hFp : ContinuousOn Fp (closedBall 0 1)) (hFc : ContinuousOn Fc (closedBall 0 1))
    (hJoin : Fp η=Fc 1) : ContinuousOn (pairPath d Fp Fc η) (Icc (-1:ℝ) 1) := by
  let A := Icc (-1:ℝ) 1
  have hR : ContinuousOn (fun s:ℝ=>(chartRadius d s:ℂ)) A :=
    continuous_ofReal.comp_continuousOn (chartRadius_continuous_closed hd)
  have hRmap : MapsTo (fun s:ℝ=>(chartRadius d s:ℂ)) A (closedBall (0:ℂ) 1) := by
    intro s hs
    have h:=chartRadius_closed hd hs
    rw [mem_closedBall_zero_iff,norm_real,Real.norm_of_nonneg h.1]
    exact h.2
  have hPmap : MapsTo (fun s:ℝ=>η*(chartRadius d s:ℂ)) A (closedBall (0:ℂ) 1) := by
    intro s hs
    rw [mem_closedBall_zero_iff,norm_mul,hη,one_mul]
    exact mem_closedBall_zero_iff.mp (hRmap hs)
  have hc := hFc.comp hR hRmap
  have hp := hFp.comp (continuousOn_const.mul hR) hPmap
  apply ContinuousOn.if
  · intro s hs
    have hClosed : IsClosed {x:ℝ|0≤x}:=isClosed_le continuous_const continuous_id
    have hs0 : s=0 := by
      have hh:=hs.2.1
      rw [hClosed.closure_eq] at hh
      change 0≤s at hh
      by_contra hne
      have hpos : 0<s:=lt_of_le_of_ne hh (Ne.symm hne)
      have hO : IsOpen {x:ℝ|0<x}:=isOpen_lt continuous_const continuous_id
      have hI : s∈interior {x:ℝ|0≤x}:=interior_maximal
        (fun x hx=>show (0:ℝ)≤x from le_of_lt (show 0<x from hx)) hO hpos
      exact hs.2.2 hI
    rw [hs0,chartRadius_zero hd,ofReal_one,mul_one,hJoin]
  · exact hc.mono inter_subset_left
  · exact hp.mono inter_subset_left

/-- Every prescribed noncenter multiplier-radius coordinate in an
actual hyperbolic component gives the true normalized critical chart. -/
theorem actual_component_chart_prescribed {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {ζ ξ : ℂ} (hζ : ζ∈ball (0:ℂ) 1) (hξ : ‖ξ‖=1) {t : ℝ} (ht : 0<t) (ht' : t<1)
    (hζμ : ζ^(d-1)=ξ*(criticalMultiplier d t:ℂ)) :
    ∃ Φ : ℂ→ℂ,Conf Φ (fatouComponent d (A.ψ ζ) 0) ∧ Φ I=0 ∧
      ∀ z∈Hp,(criticalIter d (A.ψ ζ))^[p] (Φ z)=Φ (normalizedReturn d ξ t z) := by
  obtain ⟨b,hb,hm⟩:=hc
  have hcH : c∈hyperbolicLocus d:=⟨p,b,hb.periodic,hm⟩
  have hP : connectedComponentIn (hyperbolicLocus d) c⊆attractingPeriodLocus d p :=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) ⟨b,hb,hm⟩
  obtain ⟨a,ha,hμa⟩:=hP (A.ψ_maps hζ)
  have hMult : cycleMultiplier d (A.ψ ζ) a p=ξ*(criticalMultiplier d t:ℂ) :=
    ((attractingMultiplier_eq_of_exact_attracting hd ha hμa).symm.trans (A.normalize ζ hζ)).trans hζμ
  obtain ⟨a',ha',hExact,hMult',hInt,hPer,hMin⟩:=actual_attracting_criticalValue_period hd ha hμa
  have haI : a'∈interior (filledJuliaSet d (A.ψ ζ)):=connectedComponentIn_subset _ _ ha'
  obtain ⟨G⟩:=fatou_basin_disc hd (A.ψ ζ) a' haI
  have hComp : fatouComponent d (A.ψ ζ) (A.ψ ζ)=fatouComponent d (A.ψ ζ) a' := connectedComponentIn_eq ha'
  have G' : BasinDisc (fatouComponent d (A.ψ ζ) (A.ψ ζ)) a' := hComp.symm ▸ G
  exact actual_attracting_model_prescribed hd hExact.1 ht ht' hInt hPer hMin ha' hExact.periodic.2 hξ (hMult'.trans hMult) G' 

/-- At an actual common satellite root with its actual degree-d
parabolic return chart, the entire radial path admits the true moving
normalized family and actual positive Jordan basin boundaries.
The motion of an external marked ray is intentionally separate. -/
theorem actual_pair_path_models {d p k : ℕ} (hd : 2≤d) (hp : 0<p) (hk : 0<k)
    {cp cc : ℂ} (hcp : cp∈attractingPeriodLocus d p)
    (hcc : cc∈attractingPeriodLocus d (p*k))
    (Ap : HyperbolicMultiplierChart d p cp) (Ac : HyperbolicMultiplierChart d (p*k) cc)
    {Fp Fc : ℂ→ℂ} (hFp : ContinuousOn Fp (closedBall 0 1)) (hFc : ContinuousOn Fc (closedBall 0 1))
    (hEp : EqOn Fp Ap.ψ (ball 0 1)) (hEc : EqOn Fc Ac.ψ (ball 0 1))
    {η ξ : ℂ} (hη : ‖η‖=1) (hξη : η^(d-1)=ξ) (hξ : IsPrimitiveRoot ξ k)
    (hAttach : Fp η=Fc 1)
    {Φ₀ : ℂ→ℂ} (hRoot : Conf Φ₀ (fatouComponent d (Fc 1) 0)) (hRootI : Φ₀ I=0)
    (hRootConj : ∀ z∈Hp,(criticalIter d (Fc 1))^[p*k] (Φ₀ z)=Φ₀ (rootHalfPlaneModel d z)) :
    let c:=pairPath d Fp Fc η
    ContinuousOn c (Icc (-1:ℝ) 1) ∧
    ∃ Φ : ℝ→ℂ→ℂ,Φ 0=Φ₀ ∧
      (∀ s∈Ioo (-1:ℝ) 1,Conf (Φ s) (fatouComponent d (c s) 0)) ∧
      (∀ s∈Ioo (-1:ℝ) 1,Φ s I=0) ∧
      (∀ s∈Ioo (-1:ℝ) 1,∀ z∈Hp,(criticalIter d (c s))^[p*k] (Φ s z)=Φ s (moving d k ξ s z)) ∧
      ∀ s∈Ioo (0:ℝ) 1,TauCeti.IsJordanCurve (frontier (fatouComponent d (c s) 0)) := by
  let c:=pairPath d Fp Fc η
  have hC := pairPath_continuous hd hη hFp hFc hAttach
  have hξ1 : ‖ξ‖=1:=hξ.norm'_eq_one (by omega)
  have hC0 : c 0=Fc 1:=pairPath_zero hd Fp Fc η
  have hSel (s : ℝ) : ∃ Φ : ℂ→ℂ,(s=0→Φ=Φ₀) ∧ (s∈Ioo (-1:ℝ) 1→
      Conf Φ (fatouComponent d (c s) 0) ∧ Φ I=0 ∧
      ∀ z∈Hp,(criticalIter d (c s))^[p*k] (Φ z)=Φ (moving d k ξ s z)) := by
    by_cases hs:s∈Ioo (-1:ℝ) 1
    · rcases lt_trichotomy s 0 with h|h|h
      · let r:=chartRadius d s
        have hr:=chartRadius_nonzero hd (abs_lt.mpr hs) h.ne
        have ht:=widthParam_in (abs_lt.mpr hs) h.ne
        have hζ : η*(r:ℂ)∈ball (0:ℂ) 1:=by
          rw [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonneg hr.1.1.le]
          exact hr.1.2
        have hζpow : (η*(r:ℂ))^(d-1)=ξ*(criticalMultiplier d (widthParam s):ℂ) := by
          rw [mul_pow,hξη,←Complex.ofReal_pow,hr.2.1]
        have hPath : c s=Ap.ψ (η*(r:ℂ)):=by rw [show c s=Fp (η*(r:ℂ)) by simp [c,pairPath,h.not_ge,r],hEp hζ]
        obtain ⟨Φ,hΦ,hΦ0,hRet⟩:=actual_component_chart_prescribed hd hcp Ap hζ hξ1 ht.1 ht.2 hζpow
        rw [←hPath] at hΦ hRet
        refine ⟨Φ,fun he=>False.elim (h.ne he),fun _=>⟨hΦ,hΦ0,?_⟩⟩
        intro z hz
        let F:=(criticalIter d (c s))^[p]
        let B:=normalizedReturn d ξ (widthParam s)
        have hB:=normalizedReturn_maps (by omega : 0<d) hξ1 ht.1.le ht.2
        have hI (j:ℕ):F^[j] (Φ z)=Φ (B^[j] z) := by
          induction j with
          | zero=>rfl
          | succ j ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];exact hRet _ (hB.iterate j hz)
        rw [Function.iterate_mul,moving_neg_actual (by omega) hk hξ h hs.1 hz]
        exact hI k
      · subst s
        refine ⟨Φ₀,fun _=>rfl,fun _=>⟨hC0.symm ▸ hRoot,hRootI,?_⟩⟩
        intro z hz
        rw [hC0,moving_zero (by omega)]
        exact hRootConj z hz
      · let r:=chartRadius d s
        have hr:=chartRadius_nonzero hd (abs_lt.mpr hs) h.ne'
        have ht:=widthParam_in (abs_lt.mpr hs) h.ne'
        have hζ : (r:ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hr.1.1.le];exact hr.1.2
        have hζpow : (r:ℂ)^(d-1)=1*(criticalMultiplier d (widthParam s):ℂ):=by rw [←Complex.ofReal_pow,hr.2.1,one_mul]
        have hPath : c s=Ac.ψ (r:ℂ):=by rw [show c s=Fc (r:ℂ) by simp [c,pairPath,h.le,r],hEc hζ]
        obtain ⟨Φ,hΦ,hΦ0,hRet⟩:=actual_component_chart_prescribed hd hcc Ac hζ norm_one ht.1 ht.2 hζpow
        rw [←hPath] at hΦ hRet
        refine ⟨Φ,fun he=>False.elim (h.ne' he),fun _=>⟨hΦ,hΦ0,?_⟩⟩
        intro z hz
        rw [moving_pos_actual (by omega) h hs.2 hz]
        exact hRet z hz
    · exact ⟨0,fun he=>False.elim (hs (he ▸ (by norm_num : (0:ℝ)∈Ioo (-1) 1))),fun he=>False.elim (hs he)⟩
  choose Φ hΦ using hSel
  refine ⟨hC,Φ,(hΦ 0).1 rfl,fun s hs=>((hΦ s).2 hs).1,fun s hs=>((hΦ s).2 hs).2.1,
    fun s hs=>((hΦ s).2 hs).2.2,?_⟩
  intro s hs
  let r:=chartRadius d s
  have hr:=chartRadius_nonzero hd (by rw [abs_of_pos hs.1];exact hs.2) hs.1.ne'
  have hζ : (r:ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hr.1.1.le];exact hr.1.2
  have hPath : c s=Ac.ψ (r:ℂ):=by rw [show c s=Fc (r:ℂ) by simp [c,pairPath,hs.1.le,r],hEc hζ]
  obtain ⟨_,_,_,_,_,_,_,_,hJ⟩:=actual_hyperbolic_phase_geometry hd hcc Ac (r:ℂ) hζ
  have hzero : 0<p*k:=Nat.mul_pos hp hk
  have h := hJ 0 hzero
  change TauCeti.IsJordanCurve (frontier (fatouComponent d (c s) 0))
  rw [hPath]
  simpa [criticalPhase,orbitPoint] using h

end
end GeneralMultibrot.SatelliteActualPairPathModels
