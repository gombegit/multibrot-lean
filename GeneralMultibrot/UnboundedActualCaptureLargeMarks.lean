/- Actual all-positive-critical-mark exclusion at the last interior
anchor, directly from the verified source Lem12.2 and actual ScaleAt. -/
module
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.UnboundedActualTransport122Scale
public import GeneralMultibrot.UnboundedMovingScaleChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualTransport122Scale
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingCycleMatching
open GeneralMultibrot.UnboundedMovingActualMoved GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCaptureLargeMarks
set_option maxHeartbeats 1700000

/-- Finite orbit set in the true based covering equals the literal
attracting basin's periodic marks. -/
lemma center_cycle_set_Iio {d n:ℕ}{c z:ℂ}(hP:PeriodicPointOfPeriod d c z n):
    orbitPoint d c z '' Iio n=cycleSet d n c z:=by
  rw [cycleSet_range hP]
  ext a;constructor
  · rintro ⟨j,hj,rfl⟩;exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j%n,Nat.mod_lt _ hP.1,(orbitPoint_mod_period hP j).symm⟩

/-- Physical mark exclusion for every j>0, with scale depending only
on the already proved buffered A₀ and actual normalized coordinate. -/
theorem actual_large_marks_from_scale {d p k N:ℕ}{D:Set ℂ}{Ψ Z B:ℂ → ℂ}
    (A:Basic d p k N D Ψ Z B){μ:ℂ}(hμ:μ∈ball (0:ℂ) 1)
    {A₀ aL:ℝ}(hA₀:0<A₀)(hA₀k:A₀/k≤1/32)
    (hScale:ScaleAt d k p (Ψ μ) (cycleSet d (p*k) (Ψ μ) (Z μ)) (contactLabels d p (Ψ μ) (B μ)) A₀)
    (P:ℤ → ℂ → ℂ)(hPer:∀i,P (i+p)=P i)
    (hBased:∀i,Based (cycleSet d (p*k) (Ψ μ) (Z μ))ᶜ (contactLabels d p (Ψ μ) (B μ) i) (P i))
    (hAL:200000000*A₀≤aL)(hLog:(448*Real.log (1/(1-‖μ‖)))^2≤aL):
    ∀i v,v∈ball (0:ℂ) (1-aL/k) → ∀j:ℕ,0<j → P i v≠criticalOrbit d (Ψ μ) j:=by
  have hμD:=A.dom0 hμ
  have hZM:‖cycleMultiplier d (Ψ μ) (Z μ) (p*k)‖<1:=by
    rw [(A.ZP μ hμD).2,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hμ) (by have:=A.hd;omega)
  let H:=attractingPeriodLocus d (k*p)
  let s:H:=⟨Ψ μ,⟨Z μ,by simpa [Nat.mul_comm] using (A.ZP μ hμD).1,by simpa only [Nat.mul_comm k p] using hZM⟩⟩
  obtain ⟨F⟩:=exists_family (d:=d) (p:=k*p) A.hd (H:=H) Subset.rfl
  have hZF:ExactPeriodicPoint d (Ψ μ) (F.a s) (p*k):=by simpa only [Nat.mul_comm k p] using (F.a_spec s).2.1
  have hFM:‖cycleMultiplier d (Ψ μ) (F.a s) (p*k)‖<1:=by simpa only [Nat.mul_comm k p] using (F.a_spec s).2.2
  have hMult:cycleMultiplier d (s:ℂ) (F.a s) (k*p)=μ^(d-1):=by
    calc cycleMultiplier d (s:ℂ) (F.a s) (k*p)=cycleMultiplier d (s:ℂ) (F.a s) (p*k):=congrArg (cycleMultiplier d (s:ℂ) (F.a s)) (Nat.mul_comm k p)
      _=_:=(exact_attracting_multiplier_unique A.hd hZF (A.ZP μ hμD).1 hFM hZM).trans (A.ZP μ hμD).2
  have hW:orbitPoint d (s:ℂ) (F.a s) '' Iio (k*p)=cycleSet d (p*k) (Ψ μ) (Z μ):=by
    rw [center_cycle_set_Iio (F.a_spec s).2.1.periodic]
    calc cycleSet d (k*p) (s:ℂ) (F.a s)=cycleSet d (p*k) (s:ℂ) (F.a s):=congrArg (fun n=>cycleSet d n (s:ℂ) (F.a s)) (Nat.mul_comm k p)
      _=_:=attracting_cycleSet_eq A.hd hZF (A.ZP μ hμD).1 hFM hZM
  intro i v hv j hj
  have hSc:=hScale P hPer hBased
  obtain ⟨I,hInv,hNear⟩:=hSc.2.2.2 i
  have hU:UnboundedCuspTheory.Univ (orbitPoint d (s:ℂ) (F.a s) '' Iio (k*p))ᶜ (P i):=by rw [hW];exact (hBased i).univ
  have hFix:(criticalIter d (s:ℂ))^[p] (P i 0)=P i 0:=by
    rw [(hBased i).zero]
    exact (exact_periodic_shift (A.BP μ hμD) (idx p i)).periodic.2
  have hAvoid:∀u∈ball (0:ℂ) (1-A₀/k),P i u∉criticalValueSet d (s:ℂ) (k*p):=by
    intro u hu
    exact not_mem_criticalValueSet_iff.2 (fun l hl hln=>hSc.2.2.1 i u hu l hl hln)
  exact actual_lemma_12_2_at_buffered_scale A.hd A.hk A.hp F s (mem_ball_zero_iff.1 hμ) hMult
    hU hFix hA₀ hA₀k (hSc.1 i) hAvoid hInv.diff hInv.maps hInv.zero hInv.eq hNear hAL hLog v hv j hj

end GeneralMultibrot.UnboundedActualCaptureLargeMarks
