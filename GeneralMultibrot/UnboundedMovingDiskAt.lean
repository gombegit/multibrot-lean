/- Actual source Lem7.3(a): a physical buffered disk with analytic
inverse return, selected from the verified scale. The selected inverse
is based at an actual marked old periodic point. -/
module
public import GeneralMultibrot.UnboundedActualBasedCaptureDomain
public import GeneralMultibrot.UnboundedMovingPhysicalContraction
public import GeneralMultibrot.UnboundedMovingScaleChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedMovingPhysicalContraction
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingStepData GeneralMultibrot.UnboundedMovingOrbitTrack
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedCenterIntegerIndex
namespace GeneralMultibrot.UnboundedMovingDiskAt
set_option maxHeartbeats 1600000

/-- All fields of DiskAt follow at every actual parameter with an
established scale. Importantly the inverse is formed for the same
arbitrarily chosen family of true based coverings. -/
theorem actual_uniform_diskAt {Cξ c₈:ℝ}(hCξ:1≤Cξ)(hc₈:0<c₈)(m:ℕ):
    ∃CE:ℕ,1≤CE∧∀CE':ℕ,CE≤CE' →
    ∀{d p k:ℕ}(hd:2≤d)(hp:0<p)(hk:2≤k){c z b:ℂ}
    (hz:ExactPeriodicPoint d c z (p*k))(hb:ExactPeriodicPoint d c b p)
    {Bδ δ A₀ L a₀:ℝ},2≤Bδ → 0<δ → 1/δ≤Bδ → 1≤A₀ → 1≤L → Real.log (10*k)≤L →
    A₀*L≤Bδ^m → Bδ^CE'≤(k:ℝ) → Bδ^CE'≤a₀ →
    ∀ζ:ℂ,IsPrimitiveRoot ζ k → ‖(cycleMultiplier d c b p)⁻¹-ζ‖≤Cξ/k^2 →
    ScaleAt d k p c (cycleSet d (p*k) c z) (contactLabels d p c b) A₀ →
    c₈*δ^2/k≤1-(‖cycleMultiplier d c b p‖^k)⁻¹ →
    ∀P:ℤ→ℂ→ℂ,(∀i,P (i+p)=P i) →
      (∀i,Based (cycleSet d (p*k) c z)ᶜ (contactLabels d p c b i) (P i)) →
      ∀i,∃I,DiskAt d (p*k) k c (contactLabels d p c b i) (P i) I a₀ (1-c₈*δ^2/(2*k)):=by
  obtain ⟨CE,hCE,hContract⟩:=actual_uniform_physical_buffered_contraction hCξ hc₈ m
  refine ⟨max CE m,hCE.trans (le_max_left _ _),?_⟩
  intro CE' hCE' d p k hd hp hk c z b hz hb Bδ δ A₀ L a₀ hBδ hδ hδB hA₀ hL hlog hAL hkB haB ζ hζ hOld hScale hDef P hPer hBased i
  let c':ℂ→ℂ:=fun _=>c
  let z':ℂ→ℂ:=fun _=>z
  let b':ℂ→ℂ:=fun _=>b
  let w:=cycMark d (p*k) c' z'
  let α:=cycMark d p c' b'
  have hW:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c' t) (z' t) (p*k):=fun _ _=>hz
  have hA:∀t∈ball (0:ℂ) 1,ExactPeriodicPoint d (c' t) (b' t) p:=fun _ _=>hb
  have T:Track d k p c' w α:=actual_orbit_track hd hp hk (differentiableOn_const c) (differentiableOn_const z) (differentiableOn_const b) hW hA
  obtain ⟨W,hWFin,hWCard⟩:=cycMark_finset (hW 0 (mem_ball_self one_pos))
  have hWSet:(W:Set ℂ)=cycleSet d (p*k) c z:=hWFin
  have hSc:ScaleAt d k p (c' 0) (W:Set ℂ) (fun i=>α i 0) A₀:=by rw [hWSet];exact hScale
  have hBP:∀i,Based (W:Set ℂ)ᶜ (α i 0) (P i):=by rw [hWSet];exact hBased
  have hOld':∀i,‖(deriv (criticalIter d (c' 0))^[p] (α i 0))⁻¹-ζ‖≤Cξ/k^2:=by
    intro i
    rw [deriv_iterate_eq_cycleMultiplier,cycMark_normMult (hA 0 (mem_ball_self one_pos))]
    exact hOld
  have hDef':∀i,c₈*δ^2/k≤1-(‖deriv (criticalIter d (c' 0))^[p] (α i 0)‖^k)⁻¹:=by
    intro i
    rw [deriv_iterate_eq_cycleMultiplier,cycMark_normMult (hA 0 (mem_ball_self one_pos))]
    exact hDef
  have hBudget:Bδ^CE≤Bδ^CE':=pow_le_pow_right₀ (by linarith) ((le_max_left CE m).trans hCE')
  obtain ⟨I,hI,hContr⟩:=hContract T hWFin Bδ δ A₀ L a₀ hBδ hδ hδB hA₀ hL hlog hAL (hBudget.trans hkB) (hBudget.trans haB)
    ζ hζ hOld' hSc hDef' P hPer hBP i
  have hAa:A₀≤a₀:=(le_mul_of_one_le_right (by linarith:A₀≥0) hL).trans
    (hAL.trans ((pow_le_pow_right₀ (by linarith) ((le_max_right CE m).trans hCE')).trans haB))
  refine ⟨I,(hBased i).diff,(hBased i).zero,(hScale P hPer hBased).1 i |>.mono (DiskAt.sub hAa),
    ?_,?_,?_⟩
  · intro u hu l hl hln
    exact (hScale P hPer hBased).2.2.1 i u (DiskAt.sub hAa hu) l hl (by rwa [Nat.mul_comm])
  · simpa only [Nat.mul_comm k p] using hI
  · exact hContr

end GeneralMultibrot.UnboundedMovingDiskAt
