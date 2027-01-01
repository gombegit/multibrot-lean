/-
True fixed portrait sector dynamics in every degree:
unique large critical gap, actual complementary inverse sheet, and
all remaining consecutive gaps map exactly bijectively onto their
successor gaps. No presumed cyclic labels or marked branch maps.
-/
module
public import GeneralMultibrot.ActualFixedCriticalSector
public import GeneralMultibrot.ActualExactPreimageRayPhase
public import GeneralMultibrot.ActualSatelliteTwoSidedChild
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualInverseSectorEveryVertex GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedCriticalSector
open GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualFixedNoncriticalGaps
set_option maxHeartbeats 2200000

/-- The angular order lift at a true noncritical fixed point is onto on
actual co-landing angles. The exact physical preimage ray gives a
preimage modulo a turn, adjusted by the actual lift deck equation. -/
theorem actual_fixed_order_lift_onto {d:ℕ} (hd:2≤d) {c b:ℂ} (hc:c∈multibrotSet d)
    (hFix:criticalIter d c b=b) (hμ:cycleMultiplier d c b 1≠0):
    ∃ H:ℝ→ℝ,
      (∀s∈landingAngles d hd c b,H s∈landingAngles d hd c b ∧ ∃ k:ℤ,H s=(d:ℝ)*s+k) ∧
      StrictMonoOn H (landingAngles d hd c b) ∧
      (∀s∈landingAngles d hd c b,∀ k:ℤ,H (s+k)=H s+k) ∧
      SurjOn H (landingAngles d hd c b) (landingAngles d hd c b) := by
  let Θ:=landingAngles d hd c b
  obtain ⟨H,hH,hMono,hAdd⟩:=exists_actual_order_lift hd hc (p:=1)
    (show orbitPoint d c b 1=b from hFix) hμ
  have hCong (s:ℝ) (hs:s∈Θ):∃ k:ℤ,H s=(d:ℝ)*s+k := by simpa only [pow_one] using (hH s hs).2
  refine ⟨H,fun s hs=>⟨(hH s hs).1,hCong s hs⟩,hMono,hAdd,?_⟩
  intro s hs
  obtain ⟨θ,hθ,hθpow⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hs
    (show orbitPoint d c b 1=b from hFix)
  rw [pow_one] at hθpow
  obtain ⟨j,hj⟩:=hCong θ hθ
  have hP:phaseAngle (H θ)=phaseAngle s := by rw [hj,phaseAngle_add_int,phaseAngle_pow,hθpow]
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hP
  refine ⟨θ+(-k:ℤ),landingAngles_add_int hθ (-k),?_⟩
  rw [hAdd θ hθ,hk]
  push_cast
  ring

/-- Once the actual characteristic gap and its genuine inverse
complement are known, every other actual consecutive gap is small
and maps bijectively onto its own successor. -/
theorem actual_noncritical_consecutive_gap_map {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B C D:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B)
    (hCrit:NextGap (landingAngles d hd c b) C D)
    (hBig:1/(d:ℝ)<D-C) (hCimg:(phaseAngle C)^d=phaseAngle A)
    {x y:ℝ} (hXY:NextGap (landingAngles d hd c b) x y) (hy1:y<x+1)
    (hxC:phaseAngle x≠phaseAngle C) :
    y-x<1/(d:ℝ) ∧ ∃ X Y:ℝ,NextGap (landingAngles d hd c b) X Y ∧ Y<X+1 ∧
      Y-X=(d:ℝ)*(y-x) ∧ (phaseAngle x)^d=phaseAngle X ∧ (phaseAngle y)^d=phaseAngle Y ∧
      c∉gapSector hd c b X Y ∧
      BijOn (criticalIter d c) (gapSector hd c b x y) (gapSector hd c b X Y) := by
  let Θ:=landingAngles d hd c b
  have hμ:cycleMultiplier d c b 1≠0 := norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hb0:b≠0 := by
    intro he
    exact hμ (by rw [cycleMultiplier_one,he,zero_pow (by omega),mul_zero])
  have hbc:b≠c := by
    intro he
    have he' : b^d=0 := by change b^d+c=b at hFix;rw [←he] at hFix;linear_combination hFix
    exact pow_ne_zero d hb0 he'
  have hs:y-x<1/(d:ℝ) := by
    by_contra! hge
    obtain ⟨k,hk⟩:=actual_big_gap_unique hd hc hb0 hμ hCrit hXY hBig.le hge
    exact hxC (by rw [hk,phaseAngle_add_int])
  obtain ⟨H,hH,hMono,hAdd,hSurj⟩:=actual_fixed_order_lift_onto hd hc hFix hμ
  have hMap:MapsTo H Θ Θ := fun z hz=>(hH z hz).1
  have hCong:∀z∈Θ,∃k:ℤ,H z=(d:ℝ)*z+k := fun z hz=>(hH z hz).2
  have hShift:∀z∈Θ,∀k:ℤ,z+k∈Θ := fun _ hz k=>landingAngles_add_int hz k
  have hGTarget:=nextGap_map hMap hMono hShift hAdd (fun z hz=>hSurj hz) hXY
  let X:=H x
  let Y:=H y
  have hY1:Y<X+1 := by
    have hX1:x+1∈Θ := by simpa only [Int.cast_one] using hShift x hXY.1 (1:ℤ)
    have hh:=hMono hXY.2.1 hX1 hy1
    have hEq:H (x+1)=H x+1 := by simpa only [Int.cast_one] using hAdd x hXY.1 (1:ℤ)
    rwa [hEq] at hh
  have hLen:Y-X=(d:ℝ)*(y-x) := nextGap_small_expands hd hCong hXY hGTarget hs
  have hPhase(z:ℝ) (hz:z∈Θ):phaseAngle (H z)=(phaseAngle z)^d := by
    obtain ⟨k,hk⟩:=hCong z hz
    rw [hk,phaseAngle_add_int,phaseAngle_pow]
  have hPX:(phaseAngle x)^d=phaseAngle X := (hPhase x hXY.1).symm
  have hPY:(phaseAngle y)^d=phaseAngle Y := (hPhase y hXY.2.1).symm
  have hN:phaseAngle A≠phaseAngle X := by
    intro he
    have hPower:(phaseAngle x)^d=(phaseAngle C)^d := hPX.trans (he.symm.trans hCimg.symm)
    exact hxC (landing_power_injective hd (globalChart d hd) hc hμ
      (norm_phaseAngle x) (norm_phaseAngle C) hXY.1 hCrit.1 (by simpa only [pow_one] using hPower))
  have hSub:=other_adjacent_gap_in_opposite_side hd hc hG hB1 hGTarget hY1 hN
  have hcOther:c∉gapSector hd c b X Y := by
    intro he
    have hh:=hSub he
    rw [←opposite_sector_eq hd c b A B,opposite_sector_compl_closure hd hc hG.2.2.1 hB1 hG.1 hG.2.1] at hh
    exact hh (subset_closure hcS)
  obtain ⟨j,g,hgc,hInv,hα,hβ,hIm,hBij⟩:=actual_inverse_sector_every_vertex hd hc hGTarget.2.2.1 hY1
    hGTarget.1 hGTarget.2.1 hbc hFix hcOther
  let α:ℝ:=(X+(j:ℝ))/d
  let β:ℝ:=(Y+(j:ℝ))/d
  have hd0:0<(d:ℝ) := by positivity
  have hPA:(phaseAngle α)^d=phaseAngle X := by
    rw [←phaseAngle_pow,show (d:ℝ)*α=X+j from by dsimp [α];field_simp,phaseAngle_add_int]
  have hEq:phaseAngle α=phaseAngle x := landing_power_injective hd (globalChart d hd) hc hμ
      (norm_phaseAngle α) (norm_phaseAngle x) hα hXY.1 (by simpa only [pow_one] using hPA.trans hPX.symm)
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hEq
  have hShiftβ:β=y+(k:ℝ) := by
    have hh:β-α=(Y-X)/(d:ℝ) := by dsimp [α,β];ring
    rw [hLen,mul_div_cancel_left₀ _ hd0.ne'] at hh
    linarith
  have hS:gapSector hd c b α β=gapSector hd c b x y := by rw [hk,hShiftβ,gapSector_int_shift]
  rw [show connectedComponentIn (actualClosedRay hd c α b∪actualClosedRay hd c β b)ᶜ
    (physicalStrip hd c (1,(α+β)/2))=gapSector hd c b α β from rfl,hS] at hBij
  exact ⟨hs,X,Y,hGTarget,hY1,hLen,hPX,hPY,hcOther,hBij⟩

end GeneralMultibrot.ActualFixedNoncriticalGaps
