/-
Private general-degree Multibrot.
The old marked beta, fixed under the parent return, is outside the
actual local characteristic-value child. Hence it and all its old
return preimages miss the entire next satellite bush, while the
normalized beta lies in the true complementary characteristic sector.
-/
module
public import GeneralMultibrot.ActualFixedPointsCriticalGap
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualOldAttachmentTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualFixedPointsCriticalGap GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualOldBushExclusion
set_option maxHeartbeats 1800000

/-- A fixed point excluded from one cyclic child is excluded from
every forward phase of that genuine invariant child cycle. Every
preimage of it under the old return is likewise excluded. -/
theorem fixed_point_excluded_true_child_cycle {F:ℂ→ℂ} {w:ℂ} {C:Set ℂ} {q:ℕ}
    (hq:0<q) (hFix:F w=w) (hInv:MapsTo (F^[q]) C C) (hOut:w∉C) :
    w∉⋃j:ℕ,F^[j] '' C∧
      ∀y:ℂ,F y=w→y∉⋃j:ℕ,F^[j] '' C := by
  have hAll(j:ℕ):F^[j] w=w:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [iterate_succ_apply',ih,hFix]
  have hSingle(j:ℕ):w∉F^[j] '' C:=by
    rintro ⟨z,hz,hFz⟩
    have hLe:j≤q*(j+1):=by
      have h:=Nat.mul_le_mul_right (j+1) (show 1≤q by omega)
      simp only [one_mul] at h
      omega
    have hMulti:F^[q*(j+1)] z∈C:=by rw [iterate_mul];exact (hInv.iterate (j+1)) hz
    have he:F^[q*(j+1)] z=w:=by
      rw [show q*(j+1)=q*(j+1)-j+j by omega,iterate_add_apply,hFz,hAll]
    exact hOut (he ▸ hMulti)
  refine ⟨fun h=>let ⟨j,hj⟩:=mem_iUnion.1 h;hSingle j hj,?_⟩
  intro y hy h
  obtain ⟨j,z,hz,he⟩:=mem_iUnion.1 h
  apply hSingle (j+1)
  refine ⟨z,hz,?_⟩
  rw [iterate_succ_apply',he,hy]

/-- Exact normalized old-beta placement, and true child-bush
exclusion for the corresponding actual physical center and all its
old-return preimages. -/
theorem actual_old_mark_excludes_new_bush {d n q:ℕ} (hd:2≤d) (hq:2≤q)
    {c a b β:ℂ} (ha:a∈multibrotSet d)
    {K V C:Set ℂ} {J:ℂ→ℂ} (hKV:K⊆V) (hJi:InjOn J V)
    (hConj:∀w∈K,J ((criticalIter d c)^[n] w)=criticalIter d a (J w))
    (hImg:J '' K=filledJuliaSet d a)
    (hbK:b∈K) (hβK:β∈K) (hβb:β≠b)
    (hbF:(criticalIter d c)^[n] b=b) (hβF:(criticalIter d c)^[n] β=β)
    (hRep:1<‖cycleMultiplier d a (J b) 1‖)
    {A B P Q:ℝ}
    (hG:NextGap (landingAngles d hd a (J b)) P Q) (hQ1:Q<P+1)
    (haS:a∈inside hd a (J b) P Q)
    (hAP:(phaseAngle P)^(d^q)=phaseAngle P)
    (hAM:∀k:ℕ,0<k→(phaseAngle P)^(d^k)=phaseAngle P→q≤k)
    (hChart:J '' (K∩inside hd c b A B)=filledJuliaSet d a∩inside hd a (J b) P Q)
    (hCK:C⊆K) (hCside:C\{b}⊆inside hd c b A B)
    (hCInv:MapsTo (((criticalIter d c)^[n])^[q]) C C) :
    J β∈outside hd a (J b) P Q∧
      β∉⋃j:ℕ,((criticalIter d c)^[n])^[j] '' C∧
      ∀y:ℂ,(criticalIter d c)^[n] y=β→y∉⋃j:ℕ,((criticalIter d c)^[n])^[j] '' C := by
  have hbFix:criticalIter d a (J b)=J b:=(hConj b hbK).symm.trans (congrArg J hbF)
  have hβFix:criticalIter d a (J β)=J β:=(hConj β hβK).symm.trans (congrArg J hβF)
  have hNe:J β≠J b:=fun h=>hβb (hJi (hKV hβK) (hKV hbK) h)
  obtain ⟨U,W,hCrit,hCrit1,hUW,hBig,hLen,hCimg,hAimg,h0,hComp,hBij,hNoncrit⟩:=
    actual_fixed_portrait_sector_diagram hd ha hbFix hRep hG hQ1 haS
  have hβPos:=actual_other_fixed_point_in_critical_gap hd hq ha hbFix hRep hβFix hNe hG hQ1 haS
    hAP hAM hCrit (by linarith [hUW]) hBig hCimg
  have hβNot:J β∉inside hd a (J b) P Q:=hβPos.2
  have hβGlob:J β∈filledJuliaSet d a:=by rw [←hImg];exact mem_image_of_mem _ hβK
  have hPL:Tendsto (fun t=>physicalStrip hd a (t,P)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hQL:Tendsto (fun t=>physicalStrip hd a (t,Q)) (𝓝[>] 0) (𝓝 (J b)):=by simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hLine:=actual_closed_pair_line hd ha hPL hQL
  have hβCut:J β∉cut hd a (J b) P Q:=by
    intro h
    have e:J β∈filledJuliaSet d a∩cut hd a (J b) P Q:=⟨hβGlob,h⟩
    change J β∈filledJuliaSet d a∩(actualClosedRay hd a P (J b)∪actualClosedRay hd a Q (J b)) at e
    rw [hLine.2] at e
    exact hNe e
  obtain ⟨_,_,_,hCover,_,_⟩:=dynamical_ray_pair_two_components hd ha hG.2.2.1 hQ1 hPL hQL
  have hβSides:J β∈inside hd a (J b) P Q∪outside hd a (J b) P Q:=by
    change inside hd a (J b) P Q∪outside hd a (J b) P Q=(cut hd a (J b) P Q)ᶜ at hCover
    rw [hCover];exact hβCut
  have hβOut:J β∈outside hd a (J b) P Q:=hβSides.resolve_left hβNot
  have hβC:β∉C:=by
    intro h
    have e:J β∈J '' (K∩inside hd c b A B):=mem_image_of_mem _ ⟨hβK,hCside ⟨h,hβb⟩⟩
    rw [hChart] at e
    exact hβNot e.2
  exact ⟨hβOut,fixed_point_excluded_true_child_cycle (by omega:q>0) hβF hCInv hβC⟩

end GeneralMultibrot.ActualOldBushExclusion
