/-
Lift the actual next satellite model return through the old genuine
hybrid chart, choosing an arbitrarily small Green cap so every needed
finite model intermediate image is in the chart. Retain the model
child's exact physical survivor criterion together with the original
actual nested return of period product.
-/
module
public import GeneralMultibrot.ActualHybridLiftLittleReturn
public import GeneralMultibrot.ActualSatelliteSurvivorsCap
public import GeneralMultibrot.ExternalRaySegmentShrink

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualHybridLiftLittleReturn GeneralMultibrot.ActualSatelliteSurvivorsCap
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ExternalRaySegmentShrink
namespace GeneralMultibrot.ActualLiftSatelliteModelSurvivors
set_option maxHeartbeats 2500000

/-- Arbitrarily low model Green cap puts every finite intermediate
model iterate of the actual new return into the prescribed old
open chart image, without assuming any model Julia LC. -/
theorem actual_small_model_cap_all_images {d m:ℕ} (hd:2≤d) {a:ℂ}
    {W:Set ℂ} (hWo:IsOpen W) (hK:filledJuliaSet d a⊆W):
    ∃ H>0,∀V:Set ℂ,V⊆{z:ℂ|greenPotential d a z<H/(d:ℝ)}→
      ∀j≤m,((criticalIter d a)^[j]) '' V⊆W:=by
  obtain ⟨δ,hδ,hδW⟩:=low_green_inside hd a hWo hK
  let H:=δ/(d:ℝ)^m
  have hD:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hD0:0<(d:ℝ):=zero_lt_one.trans_le hD
  have hPow0:0<(d:ℝ)^m:=pow_pos hD0 _
  have hH:0<H:=div_pos hδ hPow0
  refine ⟨H,hH,fun V hV j hj=>?_⟩
  rintro z ⟨w,hw,rfl⟩
  apply hδW
  change greenPotential d a ((criticalIter d a)^[j] w)≤δ
  rw [greenPotential_iterate d hd a w j]
  have hwG:greenPotential d a w≤H:=(show greenPotential d a w<H/(d:ℝ) from hV hw).le.trans (div_le_self hH.le hD)
  have hP:(d:ℝ)^j≤(d:ℝ)^m:=pow_le_pow_right₀ hD hj
  have hBound:=mul_le_mul hP hwG (greenPotential_nonneg d hd a w) hPow0.le
  have he:(d:ℝ)^m*H=δ:=by dsimp [H];field_simp
  exact hBound.trans_eq he

/-- A true connected old polynomial-like return with its actual open
hybrid straightening and a genuine characteristic-value recurrent
satellite divider in the model produces the true nested global return
of absolute period n*q, retaining the model survivor certificate. -/
theorem actual_lift_satellite_model_with_survivors {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:2≤q)
    {c a b:ℂ} (ha:a∈RepellingInfinite d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hOld0:(0:ℂ)∈littleFill L) (hJ0:J 0=0)
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hOldSkip:∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hb:ExactPeriodicPoint d a b 1)
    {A B:ℝ} (hG:NextGap (landingAngles d hd a b) A B) (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→q≤j)
    (hOrb:∀j:ℕ,((criticalIter d a)^[q])^[j] a∈gapSector hd a b A B):
    ∃N:LittleReturn d a q,∃Lnew:LittleReturn d c (n*q),
      N.U=connectedComponentIn (((criticalIter d a)^[q]) ⁻¹' N.V) 0∧
      IsPreconnected N.V∧Bornology.IsBounded N.V∧IsPreconnected N.Vᶜ∧
      (∀z∈N.U,∀i:ℕ,0 < i → i < q → (criticalIter d a)^[i] z≠0)∧
      (0:ℂ)∈littleFill N∧
      b∈criticalIter d a '' littleFill N∧a∈criticalIter d a '' littleFill N∧
      (criticalIter d a '' littleFill N)⊆closure (gapSector hd a b A B)∧
      littleFill N=(criticalIter d a)⁻¹' (criticalIter d a '' littleFill N)∧
      (∀z∈filledJuliaSet d a, (∀j:ℕ,((criticalIter d a)^[q])^[j] z∈gapSector hd a b A B)→
        z∈criticalIter d a '' littleFill N)∧
      Lnew.U⊆V0∧Lnew.V⊆V0∧J '' Lnew.U=N.U∧J '' Lnew.V=N.V∧
      Lnew.U=connectedComponentIn (((criticalIter d c)^[n*q]) ⁻¹' Lnew.V) 0∧
      IsPreconnected Lnew.V∧Bornology.IsBounded Lnew.V∧IsPreconnected Lnew.Vᶜ∧
      (∀z∈Lnew.U,∀i:ℕ,0 < i → i < n*q → (criticalIter d c)^[i] z≠0)∧
      (0:ℂ)∈littleFill Lnew∧littleFill Lnew⊆littleFill L∧J '' littleFill Lnew=littleFill N:=by
  have hVoL:V0⊆L.V:=hVU.trans (subset_closure.trans L.closureIn)
  have hChart:IsOpen (J '' V0):=hOpen _ hVo hVoL
  have hContain:filledJuliaSet d a⊆J '' V0:=hImg ▸ image_mono hKV
  obtain ⟨H,hH,hCap⟩:=actual_small_model_cap_all_images (m:=q) hd hChart hContain
  obtain ⟨N,hNU,hNVc,hNVb,hNVf,hSkip,h0,hbK,haK,_,_,hInc,hExact,hSurv,hGreen⟩:=
    actual_fixed_satellite_return_with_value_survivors_cap hd hq ha.1 hb.periodic.2 (ha.2.1 b 1 hb.periodic)
      hH hG hB1 hAP hAM hOrb
  have hInter:=hCap N.V hGreen
  obtain ⟨Lnew,hU0,hV0,hImgU,hImgV,hNewU,hNewVc,hNewVb,hNewVf,hNewSkip,hNew0,hNest,hNewImg⟩:=
    actual_lift_model_little_return hd hn (by omega) L N hVo hVU (hKV hOld0) hJc hJi hJ0 hOpen hConj
      hOldSkip hNU h0 hNVc hNVb hNVf hSkip hInter
  exact ⟨N,Lnew,hNU,hNVc,hNVb,hNVf,hSkip,h0,hbK,haK,hInc,hExact,hSurv,
    hU0,hV0,hImgU,hImgV,hNewU,hNewVc,hNewVb,hNewVf,hNewSkip,hNew0,hNest,hNewImg⟩

end GeneralMultibrot.ActualLiftSatelliteModelSurvivors
