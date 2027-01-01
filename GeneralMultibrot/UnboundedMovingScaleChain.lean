/- Actual all-puncture moving scale induction. The state is an exact
physical marked orbit germ, not a hypothesized global labelled cycle
across all exterior conformal phases. -/
module
public import GeneralMultibrot.UnboundedMovingScalePhysicalStep
public import GeneralMultibrot.UnboundedMovingOrbitTrack
public import GeneralMultibrot.UnboundedMovingNavigation
public import GeneralMultibrot.UnboundedMovingGoodMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingScalePhysicalStep GeneralMultibrot.UnboundedMovingOrbitTrack
open GeneralMultibrot.UnboundedMovingNavigation GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMovingStepData
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.UnboundedMovingScaleChain
set_option maxHeartbeats 2000000

def cycleSet (d n:ℕ)(c z:ℂ):Set ℂ:=range fun i:ℤ=>orbitPoint d c z (idx n i)

def contactLabels (d p:ℕ)(c b:ℂ):ℤ→ℂ:=fun i=>orbitPoint d c b (idx p i)

lemma good_of_interior {d n:ℕ}{Ψ Z:ℂ→ℂ}(hZ:AnalyticOnNhd ℂ Z (ball 0 1))
    (hM:∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ w) (Z w) n∧cycleMultiplier d (Ψ w) (Z w) n=w^(d-1))
    {w:ℂ}(hw:w∈ball (0:ℂ) 1):GoodMark d n Ψ w (Z w):=
  ⟨Z,hZ w hw,rfl,(isOpen_ball.eventually_mem hw).mono hM⟩

/-- The true physical initial and ordinary Step constructors now
propagate the scale over every verified finite navigation chain. -/
theorem actual_uniform_scale_chain {Cξ:ℝ}(hCξ:1≤Cξ):
    ∃ r B₀ C C':ℝ,0<r∧r≤1/2∧1≤B₀∧1≤C∧32≤C'∧
    ∀{d p k:ℕ}(hd:2≤d)(hp:0<p)(hk:2≤k){e:ℝ}(he:0<e)
    {Ψ B Z0:ℂ→ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hB:AnalyticOnNhd ℂ B (ball 0 (1+e)))
    (hBP:∀w∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ w) (B w) p)
    (hZ0:AnalyticOnNhd ℂ Z0 (ball 0 1))(hZ00:Z0 0=0)
    (hZ:∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ w) (Z0 w) (p*k)∧cycleMultiplier d (Ψ w) (Z0 w) (p*k)=w^(d-1))
    {U:Set ℂ}(hU1:(1:ℂ)∉U)
    (hCrit:∀v∈exactMarkedLocus d (p*k) U,∀γ:ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1→
      (∀ᶠ t in 𝓝 v.1,orbitPoint d t (γ t) (p*k)=γ t)→deriv (fun t=>cycleMultiplier d t (γ t) (p*k)) v.1≠0)
    (hMap:MapsTo (fun w:ℂ=>w^(d-1)) (Om (d-1) e) U)
    (hNo:∀w∈ball (0:ℂ) (1+e),w≠0→InjOn (fun l:ℕ=>criticalOrbit d (Ψ w) l) (Iic (2*(p*k))))
    (ζ:ℂ)(hζ:IsPrimitiveRoot ζ k)
    (hOld:∀w∈ball (0:ℂ) (1+e),‖(cycleMultiplier d (Ψ w) (B w) p)⁻¹-ζ‖≤Cξ/k^2)
    (A L:ℝ),1≤A→1≤L→Real.log (10*k)≤L→
    ScaleAt d k p (Ψ 0) (cycleSet d (p*k) (Ψ 0) 0) (contactLabels d p (Ψ 0) (B 0)) (A/B₀)→
    ∀ N:ℕ,∀w:ℂ,Steps (d-1) e r N w→C'*(L*((C*L)^N*A))≤k→
      ∃ z:ℂ,GoodMark d (p*k) Ψ w z∧
        ScaleAt d k p (Ψ w) (cycleSet d (p*k) (Ψ w) z) (contactLabels d p (Ψ w) (B w)) ((C*L)^N*A):=by
  obtain ⟨C₁,C₁',Q₁,R₁,hC₁,hC₁',_,_,hOrd⟩:=actual_uniform_ordinary_scale_step hCξ
  obtain ⟨r,B₀,C₂,C₂',Q₂,R₂,hr,hr1,hB₀,hC₂,hC₂',_,_,hInit⟩:=actual_uniform_initial_scale_step hCξ
  let C:=max C₁ C₂
  let C':=max C₁' C₂'
  have hC:1≤C:=hC₁.trans (le_max_left _ _)
  have hC':32≤C':=hC₁'.trans (le_max_left _ _)
  refine ⟨r,B₀,C,C',hr,hr1,hB₀,hC,hC',?_⟩
  intro d p k hd hp hk e he Ψ B Z0 hΨ hB hBP hZ0 hZ00 hZ U hU1 hCrit hMap hNo ζ hζ hOld A L hA hL1 hL hBase N w hSteps
  have hn:0<p*k:=Nat.mul_pos hp (by omega)
  have hn2:2≤p*k:=by nlinarith
  have hm:0<d-1:=by omega
  have hCL:1≤C*L:=by nlinarith
  have hDsub:ball (0:ℂ) 1⊆ball 0 (1+e):=ball_subset_ball (by linarith)
  have hOm:Om (d-1) e⊆ball (0:ℂ) (1+e):=fun w hw=>mem_ball_zero_iff.2 hw.1
  have hzD:(0:ℂ)∈ball 0 1:=mem_ball_self one_pos
  let w0:=cycMark d (p*k) Ψ Z0
  let a0:=cycMark d p Ψ B
  have hW0:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ t) (Z0 t) (p*k):=fun t ht=>(hZ t ht).1
  have hB0P:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ t) (B t) p:=fun t ht=>hBP t (hDsub ht)
  have T0:Track d k p Ψ w0 a0:=actual_orbit_track hd hp hk (hΨ.differentiableOn.mono hDsub) hZ0.differentiableOn (hB.differentiableOn.mono hDsub) hW0 hB0P
  obtain ⟨W0,hFin0,hCard0⟩:=cycMark_finset (hW0 0 hzD)
  have hFin00:(W0:Set ℂ)=cycleSet d (p*k) (Ψ 0) 0:=by simpa [w0,cycMark,cycleSet,hZ00] using hFin0
  have hMark0:∀l∈Icc 1 (k*p),criticalOrbit d (Ψ 0) l∈(W0:Set ℂ):=by
    intro l hl
    rw [hFin00]
    let j:=l%(p*k)
    have hj:j<p*k:=Nat.mod_lt _ hn
    refine ⟨(j:ℤ),?_⟩
    have hjidx:idx (p*k) (j:ℤ)=j:=by unfold idx;rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),Int.toNat_natCast]
    change orbitPoint d (Ψ 0) 0 (idx (p*k) (j:ℤ))=criticalOrbit d (Ψ 0) l
    rw [hjidx,show criticalOrbit d (Ψ 0) l=orbitPoint d (Ψ 0) 0 l from rfl,orbitPoint_mod_period (hZ00 ▸ (hW0 0 hzD).periodic) l]
  have hAvoid0:∀t∈ball (0:ℂ) 1,t≠0→∀l∈Icc 1 (k*p),∀i,criticalOrbit d (Ψ t) l≠w0 i t:=by
    intro t ht ht0 l hl i
    exact critical_prefix_avoids_periodic hn hn le_rfl (cycMark_exact (hW0 t ht) i).periodic (hNo t (hDsub ht) ht0)
      (by simpa [mul_comm p k] using hl.2) hl.1
  have hOld0:∀i,‖(deriv (criticalIter d (Ψ 0))^[p] (a0 i 0))⁻¹-ζ‖≤Cξ/k^2:=by
    intro i;rw [deriv_iterate_eq_cycleMultiplier,cycMark_normMult (hB0P 0 hzD)];exact hOld 0 (hDsub hzD)
  induction hSteps with
  |zero=>
    intro _
    refine ⟨0,?_,?_⟩
    · have hGood0:=good_of_interior hZ0 hZ hzD
      rw [hZ00] at hGood0
      exact hGood0
    · simpa using scale_mono hBase (div_le_self (by linarith:A≥0) hB₀)
  |@succ N φ s hPrev hStep ih=>
    intro hBudget
    let aN:ℝ:=(C*L)^N*A
    let aN1:ℝ:=(C*L)^(N+1)*A
    have haN:1≤aN:=by unfold aN;have hh:=one_le_pow₀ (n:=N) hCL;nlinarith
    have haNA:A≤aN:=by unfold aN;exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hCL)
    have hNle:aN≤aN1:=by unfold aN aN1;exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCL (Nat.le_succ N)) (by linarith)
    have hBudget':C'*(L*aN)≤k:=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNle (by linarith)) (by linarith)).trans hBudget
    have hEndBudget₁:C₁'*(L*aN)≤k:=(mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hBudget'
    have hEndBudget₂:C₂'*(L*aN)≤k:=(mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hBudget'
    have hNext₁:C₁*(L*aN)≤aN1:=by
      calc _≤C*(L*aN):=mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
           _=_:=by unfold aN aN1;rw [pow_succ];ring
    have hNext₂:C₂*(L*aN)≤aN1:=by
      calc _≤C*(L*aN):=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
           _=_:=by unfold aN aN1;rw [pow_succ];ring
    rcases hStep.2 with hOrdinary|hInitial
    · have hφ:=hOrdinary.1.analyticOnNhd isOpen_ball
      have hφD:=hOrdinary.2
      obtain ⟨z,hGood,hScale⟩:=ih hBudget'
      have hs:s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith [hStep.1])
      obtain ⟨Y,hY,hY0,hYP,hGood'⟩:=actual_step_good_mark hd hn hU1 hCrit (isOpen_Om hm e) (hΨ.mono hOm) hφ hφD hMap hs hGood
      let c':ℂ→ℂ:=Ψ∘φ
      let b':ℂ→ℂ:=B∘φ
      let w':ℤ→ℂ→ℂ:=cycMark d (p*k) c' Y
      let a':ℤ→ℂ→ℂ:=cycMark d p c' b'
      have hWP:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c' t) (Y t) (p*k):=fun t ht=>(hYP t ht).1
      have hAP:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c' t) (b' t) p:=fun t ht=>hBP _ (hOm (hφD ht))
      have T:Track d k p c' w' a':=actual_orbit_track hd hp hk
        (hΨ.differentiableOn.comp hOrdinary.1 (hφD.mono_right hOm)) hY.differentiableOn
        (hB.differentiableOn.comp hOrdinary.1 (hφD.mono_right hOm)) hWP hAP
      have Free:FreePrefix d k p c' w' a':=actual_orbit_free_prefix hp hk hWP hAP
        (fun t ht=>hNo _ (hOm (hφD ht)) (hφD ht).2.1)
      obtain ⟨W,hFin,hCard⟩:=cycMark_finset (hWP 0 hzD)
      have hWSet:(W:Set ℂ)=cycleSet d (p*k) (Ψ (φ 0)) z:=by simpa [c',cycMark,cycleSet,hY0] using hFin
      have hScale':ScaleAt d k p (c' 0) (W:Set ℂ) (fun i=>a' i 0) aN:=by
        rw [hWSet];exact hScale
      have hOld':∀i,‖(deriv (criticalIter d (c' 0))^[p] (a' i 0))⁻¹-ζ‖≤Cξ/k^2:=by
        intro i;rw [deriv_iterate_eq_cycleMultiplier,cycMark_normMult (hAP 0 hzD)];exact hOld _ (hOm (hφD hzD))
      obtain ⟨hResult,_⟩:=hOrd T Free (by rwa [hCard]) hFin (cycMark_period hp c' b') s hStep.1 aN L haN hL ζ hζ hOld' hEndBudget₁ hScale'
      exact ⟨Y s,hGood',scale_mono hResult hNext₁⟩
    · subst φ
      have hScale0:ScaleAt d k p (Ψ 0) (W0:Set ℂ) (fun i=>a0 i 0) (aN/B₀):=by
        rw [hFin00]
        exact scale_mono hBase (div_le_div_of_nonneg_right haNA (by linarith))
      have hs:(r:ℂ)*s∈ball (0:ℂ) 1:=by
        rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hr.le]
        nlinarith [hStep.1,norm_nonneg s]
      have hResult:=hInit T0 (by rwa [hCard0]) hFin0 (cycMark_period hp Ψ B) hMark0 hAvoid0 s hStep.1
        aN L haN hL ζ hζ hOld0 hEndBudget₂ hScale0
      exact ⟨Z0 ((r:ℂ)*s),good_of_interior hZ0 hZ hs,scale_mono hResult hNext₂⟩

end GeneralMultibrot.UnboundedMovingScaleChain
