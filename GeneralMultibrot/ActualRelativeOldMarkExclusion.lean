/-
Private general-degree Multibrot. Exact exclusion of the full old
adjacent-center fiber from ALL new actual child phases, using the
correct normalized phase shift ℓ+1 (with true return invariance at
wrap). No hidden replacement of the old physical marker by an
intrinsic fixed point label.
-/
module
public import GeneralMultibrot.ActualRelativeCriticalInverse
public import GeneralMultibrot.ActualSatelliteOlderMarkExclusion
public import GeneralMultibrot.ActualNestedCharacteristicFromHybrid

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeChildChartImages GeneralMultibrot.ActualSatelliteOlderMarkExclusion
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualCFreeGapPullback
noncomputable section
namespace GeneralMultibrot.ActualRelativeOldMarkExclusion
set_option maxHeartbeats 1800000

theorem actual_relative_old_mark_and_fiber_avoid_all_children {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
    {c a b β:ℂ} (ha:a∈multibrotSet d)
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q)) (Lc:LittleReturn d a q)
    {J:ℂ→ℂ} {V0:Set ℂ} (hKV:littleFill Lold⊆V0)
    (hConj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (hImg:J '' littleFill Lnew=littleFill Lc)
    (hFix:(criticalIter d c)^[p] b=b) (hβFix:(criticalIter d c)^[p] β=β)
    (hβ:b∈(criticalIter d c)^[i+1] '' littleFill Lold∧β∈(criticalIter d c)^[i+1] '' littleFill Lold)
    (hGK:((criticalIter d c)^[p-i-1]) '' ((criticalIter d c)^[i+1] '' littleFill Lold)=littleFill Lold)
    (hβNe:J ((criticalIter d c)^[p-i-1] β)≠J ((criticalIter d c)^[p-i-1] b))
    (hRep:1<‖cycleMultiplier d a (J ((criticalIter d c)^[p-i-1] b)) 1‖)
    {P Q:ℝ} (hG:NextGap (landingAngles d hd a (J ((criticalIter d c)^[p-i-1] b))) P Q)
    (hQ1:Q<P+1) (haS:a∈gapSector hd a (J ((criticalIter d c)^[p-i-1] b)) P Q)
    (hAP:(phaseAngle P)^(d^q)=phaseAngle P)
    (hAM:∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k)
    (hClosed:criticalIter d a '' littleFill Lc⊆closure (gapSector hd a (J ((criticalIter d c)^[p-i-1] b)) P Q)) :
    let C:=fun j:Fin q=>(criticalIter d c)^[j.val*p+i+1] '' littleFill Lnew
    J ((criticalIter d c)^[p-i-1] β)∉closure (gapSector hd a (J ((criticalIter d c)^[p-i-1] b)) P Q)∧
    (∀j,β∉C j)∧(∀x:ℂ,(criticalIter d c)^[p] x=β→∀j,x∉C j) := by
  dsimp only
  let f:=criticalIter d c
  let F:=f^[p]
  let G:=f^[p-i-1]
  let g:=criticalIter d a
  let C:=fun j:Fin q=>f^[j.val*p+i+1] '' littleFill Lnew
  let K:=f^[i+1] '' littleFill Lold
  let J':=J∘G
  have hComm(z:ℂ):F (G z)=G (F z):=by dsimp [F,G];rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  have hModelFix(z:ℂ) (hz:z∈K) (hF:F z=z):g (J' z)=J' z:=by
    have hGz:G z∈littleFill Lold:=hGK ▸ mem_image_of_mem G hz
    change g (J (G z))=J (G z)
    have he:J (F (G z))=g (J (G z)):=hConj _ (hKV hGz)
    rw [←he,hComm,hF]
  have hB:=hModelFix b hβ.1 hFix
  have hBβ:=hModelFix β hβ.2 hβFix
  have hEx:=actual_other_fixed_point_avoids_satellite_child hd hq ha hB hRep hBβ hβNe hG hQ1 haS hAP hAM Lc hClosed
  have hβC:∀j,β∉C j:=by
    intro j hz
    have him:J' '' C j=g^[j.val+1] '' littleFill Lc:=
      actual_relative_child_model_image hi Lold Lnew Lc hKV hConj hSub hImg j.val
    have he:J' β∈g^[j.val+1] '' littleFill Lc:=him ▸ mem_image_of_mem J' hz
    by_cases hh:j.val+1<q
    · exact hEx.2 _ hh he
    · have e:j.val+1=q:=by have hj:=j.isLt;omega
      rw [e] at he
      obtain ⟨w,hw,hw'⟩:=he
      exact hEx.2 0 (by omega) (by simpa only [iterate_zero,image_id] using
        (hw' ▸ littleFill_return_invariant Lc hw : J' β∈littleFill Lc))
  refine ⟨hEx.1,hβC,?_⟩
  intro x hx j hz
  have he:F x∈⋃k,C k:=actual_relative_child_phase_cycle (i:=i) (by omega:0<q) Lnew j hz
  change F x=β at hx
  rw [hx] at he
  obtain ⟨k,hk⟩:=mem_iUnion.1 he
  exact hβC k hk

end GeneralMultibrot.ActualRelativeOldMarkExclusion
