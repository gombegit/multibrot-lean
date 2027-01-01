/-
Calibrate the physical old beta mark to angle zero in the genuine
straightened unicritical model by an actual (d−1)-root symmetry.
No assumption that the original arbitrary hybrid chart already
selected the preferred fixed model ray.
-/
module
public import GeneralMultibrot.ActualAKLSRotateHybridChart
public import GeneralMultibrot.ActualHybridPeriodicAccess
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualAKLSRotateHybridChart GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualHybridPeriodicAccess GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualDLNormalizeModelBeta
set_option maxHeartbeats 1450000

/-- Actual global normalized model chart preserving the return and
exact filled-set image, with the old physical beta mapped to the
unique chosen angle-zero fixed access. -/
theorem actual_normalize_beta_model {d n:ℕ}(hd:2≤d)(hn:0<n){c a β:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈RepellingInfinite d)(L:LittleReturn d c n)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J ''littleFill L=filledJuliaSet d a)
    (hβ:β∈littleFill L){A:ℝ}(hA:A∈landingAngles d hd c β)(hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    ∃a':ℂ,∃J':ℂ≃ₜℂ,a'∈RepellingInfinite d∧J' 0=0∧
      (∀z∈L.U,J' ((criticalIter d c)^[n] z)=criticalIter d a' (J' z))∧
      J' ''littleFill L=filledJuliaSet d a'∧(0:ℝ)∈landingAngles d hd a' (J' β)∧
      ∃ω:ℂ,ω^(d-1)=1∧a'=ω*a∧∀z,J' z=ω*J z:=by
  obtain ⟨v,hv,hvP,_,hvL⟩:=hybrid_periodic_ray_transfer (m:=1) hd hn one_pos hc ha.1 L
    J.continuous.continuousOn J.injective.injOn L.Uopen (littleFill_subset_U L) (subset_refl _) hConj hImg hβ
    (norm_phaseAngle A) (by simpa only[Nat.mul_one] using hAP) hA
  have hV:v^d=v:=by simpa only[pow_one] using hvP
  have hv0:v≠0:=norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)
  have hvE:v^(d-1)=1:=by
    apply mul_right_cancel₀ hv0
    rw[←pow_succ,show d-1+1=d by omega,hV,one_mul]
  let ω:=v⁻¹
  have hω:ω^(d-1)=1:=by dsimp[ω];rw[inv_pow,hvE,inv_one]
  have hω0:ω≠0:=inv_ne_zero hv0
  let a':ℂ:=ω*a
  let J':ℂ≃ₜℂ:=J.trans (Homeomorph.mulLeft₀ ω hω0)
  have hEq:∀z:ℂ,J' z=ω*J z:=fun z=>rfl
  have ha':a'∈RepellingInfinite d:=actual_repellingInfinite_rotation hd hω ha
  have hJ'0:J' 0=0:=by rw[hEq,hJ0,mul_zero]
  have hConj':∀z∈L.U,J' ((criticalIter d c)^[n] z)=criticalIter d a' (J' z):=by
    intro z hz;rw[hEq,hConj z hz,hEq]
    exact (rotation_step (by omega:0<d) hω a (J z)).symm
  have hImg':J' ''littleFill L=filledJuliaSet d a':=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      rw[hEq];exact (actual_filled_rotation_iff hd hω a (J w)).2 (hImg ▸ mem_image_of_mem _ hw)
    · intro hz
      let w:=ω⁻¹*z
      have hEq':ω*w=z:=by dsimp[w];rw[←mul_assoc,mul_inv_cancel₀ hω0,one_mul]
      have hw:w∈filledJuliaSet d a:=(actual_filled_rotation_iff hd hω a w).1 (hEq'.symm ▸ hz)
      obtain ⟨u,hu,hJu⟩:=(hImg.symm ▸ hw : w∈J ''littleFill L)
      exact ⟨u,hu,by rw[hEq,hJu,hEq']⟩
  have hLand:v∈actualLandedPhases d hd a (J β):=⟨hv,hvL⟩
  have hL':ω*v∈actualLandedPhases d hd a' (J' β):=by
    rw[hEq]
    exact (actual_landed_phase_rotate_iff hd hω ha.1 hv).2 hLand
  have hωv:ω*v=phaseAngle 0:=by dsimp[ω];rw[inv_mul_cancel₀ hv0];simp[phaseAngle]
  have hBeta:(0:ℝ)∈landingAngles d hd a' (J' β):=by rw[hωv] at hL';exact hL'.2
  exact ⟨a',J',ha',hJ'0,hConj',hImg',hBeta,ω,hω,rfl,hEq⟩

end GeneralMultibrot.ActualDLNormalizeModelBeta
