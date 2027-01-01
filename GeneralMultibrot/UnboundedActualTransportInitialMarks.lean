/- Actual first radial motion marks are close to their physical
attracting phase centers, with uniform quantitative scale in d,n. -/
module
public import GeneralMultibrot.UnboundedActualTransportMarks
public import GeneralMultibrot.ActualMotionDiskCoarse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.UnboundedActualTransportMarks
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedActualTransportInitialMarks
set_option maxHeartbeats 1600000

theorem phaseChart_center {d p:ℕ}{H:Set ℂ}(F:Family d p H)(s:H)(i:ℕ):
    phaseChart F s i 0=orbitPoint d (s:ℂ) (F.a s) i:=by
  change (criticalIter d (s:ℂ))^[i] ((F.G s).ψ 0)=_
  rw [(F.G s).ψ0];rfl

theorem phaseChart_other_cycle_omitted {d p:ℕ}(hd:2≤d){H:Set ℂ}
    (F:Family d p H)(s:H){i j:ℕ}(hi:i<p)(hj:j<p)(hne:i≠j):
    ∀b∈ball (0:ℂ) 1,phaseChart F s i b≠orbitPoint d (s:ℂ) (F.a s) j:=by
  intro b hb he
  let a:=F.a s
  let f:=criticalIter d (s:ℂ)
  have ha:(F.a s)∈fatouComponent d s s:=(F.a_spec s).1
  obtain ⟨_,_,_,_,hcI,_,_⟩:=actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  have hComp:=iterate_image_fatouComponent hd hcI i
  have hA:orbitPoint d (s:ℂ) a i∈fatouComponent d s (f^[i] (s:ℂ)):=by
    rw [←hComp]
    exact mem_image_of_mem _ ha
  have hB:orbitPoint d (s:ℂ) a j∈fatouComponent d s (f^[i] (s:ℂ)):=by
    rw [←hComp,←he]
    exact mem_image_of_mem _ ((F.G s).ψbij.mapsTo hb)
  have hC:orbitPoint d (s:ℂ) a j∈fatouComponent d s (orbitPoint d (s:ℂ) a i):=by
    change orbitPoint d (s:ℂ) a j∈connectedComponentIn (interior (filledJuliaSet d (s:ℂ))) (orbitPoint d (s:ℂ) a i)
    rw [←connectedComponentIn_eq hA]
    exact hB
  have haP:(ExactPeriodicPoint d (s:ℂ) a p):=(F.a_spec s).2.1
  have hPi:=haP.periodic.iterate i
  have hPj:=haP.periodic.iterate j
  have hM:‖cycleMultiplier d (s:ℂ) (orbitPoint d (s:ℂ) a i) p‖<1:=
    (cycleMultiplier_periodic_shift haP.periodic i).symm ▸ (F.a_spec s).2.2
  have heq:=actual_attracting_return_fixed_unique hd hPi.1 hPi.2 hM hC hPj.2
  have hInj:=Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=a)
  rw [haP.2] at hInj
  exact hne (hInj hj hi heq).symm

/-- Source near_center in true degree d and marked radial multiplier.
The center and omitted point are actual phase-cycle points. -/
theorem actual_mark_near_phase_center {d p:ℕ}(hd:2≤d){H:Set ℂ}
    (F:Family d p H)(s:H){μ:ℂ}(hμ:‖μ‖<1)
    (hM:cycleMultiplier d (s:ℂ) (F.a s) p=μ^(d-1))
    {j:ℕ}(hj:0<j){l:ℕ}(hl:l<p)(hne:l≠(j-1)%p):
    ‖orbitPoint d (s:ℂ) 0 j-orbitPoint d (s:ℂ) (F.a s) ((j-1)%p)‖≤
      4*‖μ‖/(1-‖μ‖)^2 *
        ‖orbitPoint d (s:ℂ) (F.a s) l-orbitPoint d (s:ℂ) (F.a s) ((j-1)%p)‖:=by
  let i:ℕ:=(j-1)%p
  have hi:i<p:=Nat.mod_lt _ (F.a_spec s).2.1.1
  let Φ:=phaseChart F s i
  have hΦd:DifferentiableOn ℂ Φ (ball 0 1):=phaseChart_holo F s i
  have hΦi:InjOn Φ (ball 0 1):=phaseChart_inj hd F s hi
  let e:=orbitPoint d (s:ℂ) (F.a s) l
  have hOm:∀b∈ball (0:ℂ) 1,Φ b≠e:=phaseChart_other_cycle_omitted hd F s hi hl hne.symm
  obtain ⟨b,hb,hbr,hEq⟩:=actual_mark_modulus hd F s hj
  have hNorm:‖b‖≤‖μ‖:=hbr.trans (actual_critical_radius_le_marked_coordinate hd F s hM)
  have hQuarter:‖deriv Φ 0‖≤4*‖e-Φ 0‖:=by
    by_contra! h
    obtain ⟨z,hz,hze⟩:=KoebeQuarter.quarter hΦd hΦi
      (show e∈ball (Φ 0) (‖deriv Φ 0‖/4) by rw [mem_ball,dist_eq_norm];linarith)
    exact hOm z hz hze
  rw [hEq,←phaseChart_center F s i]
  change ‖Φ b-Φ 0‖≤4*‖μ‖/(1-‖μ‖)^2*‖e-Φ 0‖
  calc _≤‖deriv Φ 0‖*‖b‖/(1-‖b‖)^2:=
      UnboundedKoebeGrowth.growth hΦd hΦi (mem_ball_zero_iff.1 hb)
    _≤(4*‖e-Φ 0‖)*‖μ‖/(1-‖μ‖)^2:=by gcongr
    _=_:=by ring

/-- The actual half-time motion can be inverted without assuming any
extra quasiconformal theorem: recentering gives a genuine holomorphic
motion and the already verified relative-ratio modulus. -/
theorem actual_initial_inverse_mark_small (ε:ℝ)(hε:0<ε):
    ∃ ρ>0,ρ≤1/2∧∀ (M:Motion) (s a b z:ℂ),‖s‖≤ρ→
      ‖z-M.H s a‖≤4*‖s‖/(1-‖s‖)^2*‖M.H s b-M.H s a‖ →
      ‖(M.H s).symm z-a‖≤ε*‖b-a‖:=by
  obtain ⟨δ,hδ,hδ1,hQ⟩:=actual_motion_arbitrarily_small_time_ratio ε hε
  let ρ:=min (1/2:ℝ) (δ/16)
  refine ⟨ρ,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  intro M s a b z hs hz
  have hs2:‖s‖≤1/2:=hs.trans (min_le_left _ _)
  have hs1:‖s‖<1:=hs2.trans_lt (by norm_num)
  have hSmall:4*‖s‖/(1-‖s‖)^2≤δ:=by
    have h1:(1/4:ℝ)≤(1-‖s‖)^2:=by nlinarith [norm_nonneg s]
    have h2:‖s‖≤δ/16:=hs.trans (min_le_right _ _)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  let N:=diskRecentering M s hs1
  have hN:N.H (-s)=(M.H s).symm:=diskRecentering_back M s hs1
  have he:=hQ N (M.H s a) (M.H s b) z
    (hz.trans (mul_le_mul_of_nonneg_right hSmall (norm_nonneg _))) (-s) (by simpa using hs2)
  simpa only [hN,Homeomorph.symm_apply_apply] using he

end GeneralMultibrot.UnboundedActualTransportInitialMarks
