/- AL6.5 true partial-preimage gate access lift. The actual
complete inverse-old interval inside a host gate maps ONTO one
translate of the target consecutive angular gap. Thus every
actual terminal cap point has a true inverse cap point in the
chosen partial gate. Its prescribed polynomial backward access
stays in that actual preimage component, by the physical exterior
strip and connectedness, not a schematic gate label. -/
module
public import GeneralMultibrot.ActualALAccessLiftFromCap
public import GeneralMultibrot.ActualPartialGateInterval

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualALAccessLiftFromCap
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualPartialGateInterval GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualGlobalGateExhaustion GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualTubeSheetSelection
noncomputable section
namespace GeneralMultibrot.ActualALPartialGateLift
set_option maxHeartbeats 2800000

theorem actual_partial_gate_target_angle_onto {d m:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {H A B P Q:ℝ}(hH:0<H){X W:Set ℂ}
    (hTarget:NextGap (oldAngles hd c X) A B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hPull:NextGap {s:ℝ|(d:ℝ)^m*s∈oldAngles hd c X} P Q)
    (hW:MapsTo ((criticalIter d c)^[m]) W (sectorBelow hd c A B H y))
    (hR:physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢIoo P Q)⊆W):
    ∃k:ℤ,(d:ℝ)^m*P=A+k∧(d:ℝ)^m*Q=B+k:=by
  let D:ℝ:=(d:ℝ)^m
  have hD:0<D:=by dsimp[D];positivity
  have hPQ:=hPull.2.2.1
  let t:=H/(2*D)
  let θ:ℝ:=(P+Q)/2
  have ht:0<t:=by dsimp[t];positivity
  have htH:t<H/D:=by dsimp[t];apply (lt_div_iff₀ hD).2;field_simp;linarith
  have hθ:θ∈Ioo P Q:=by dsimp[θ];constructor <;> linarith
  have hz:=hW (hR ⟨(t,θ),⟨⟨ht,htH⟩,hθ⟩,rfl⟩)
  rw [physicalStrip_iterate hd hc ht] at hz
  obtain ⟨k,hk⟩:=actual_inside_positive_angle_normalization hd hc hTarget.2.2.1 hB1 hA hB
    (mul_pos hD ht) hz.1
  have hLo:D*P<D*θ:=mul_lt_mul_of_pos_left hθ.1 hD
  have hHi:D*θ<D*Q:=mul_lt_mul_of_pos_left hθ.2 hD
  have hA':A+k∈oldAngles hd c X:=old_angles_shift hd c X hTarget.1 k
  have hB':B+k∈oldAngles hd c X:=old_angles_shift hd c X hTarget.2.1 k
  have hNo:∀s∈Ioo (D*P) (D*Q),s∉oldAngles hd c X:=by
    intro s hs hm
    have hI:s/D∈Ioo P Q:=⟨(lt_div_iff₀ hD).2 (by linarith [hs.1]),(div_lt_iff₀ hD).2 (by linarith [hs.2])⟩
    have he:D*(s/D)=s:=by field_simp
    exact hPull.2.2.2.2 _ (by change D*(s/D)∈oldAngles hd c X;rw [he];exact hm) hI
  have hTar:=nextGap_shift (fun s hs j=>old_angles_shift hd c X hs j) hTarget k
  refine ⟨k,?_,?_⟩
  · apply le_antisymm
    · by_contra! h
      exact hTar.2.2.2.2 _ hPull.1 ⟨h,hLo.trans hk.2⟩
    · by_contra! h
      exact hNo _ ⟨h,hk.1.trans hHi⟩ hA'
  · apply le_antisymm
    · by_contra! h
      exact hNo _ ⟨hLo.trans hk.2,h⟩ hB'
    · by_contra! h
      exact hTar.2.2.2.2 _ hPull.2.1 ⟨hk.1.trans hHi,h⟩

/-- Literal selected partial-source lift of the given target
vertical from any specified target cap angle. Actual source
height and angle locate its terminal interval; the whole lifted
interior then remains in the chosen preimage component. -/
theorem actual_AL_lift_partial_gate_access {d m:ℕ}(hd:2≤d){c y a:ℂ}(hc:c∈multibrotSet d)
    {H A B P Q:ℝ}(hH:0<H){X W:Set ℂ}
    (hTarget:NextGap (oldAngles hd c X) A B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hPull:NextGap {s:ℝ|(d:ℝ)^m*s∈oldAngles hd c X} P Q)
    (hW:W=connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H y) a)
    (hR:physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢIoo P Q)⊆W)
    {p:ℂ}{θ:ℝ}(hθ:θ∈Ioo A B)(γ:Path p (physicalStrip hd c (H,θ)))
    (hγ:∀t∈Ioo (0:I) 1,γ t∈sectorBelow hd c A B H y)
    (hAvoid:∀t:I,0<t→γ t∉criticalValueSet d c m):
    ∃θ'∈Ioo P Q,∃p':ℂ,∃β:Path p' (physicalStrip hd c (H/(d:ℝ)^m,θ')),
      (∀t:I,(criticalIter d c)^[m] (β t)=γ t)∧p'∈closure W∧
      (∀t∈Ioo (0:I) 1,β t∈W)∧(Injective γ→Injective β):=by
  let D:ℝ:=(d:ℝ)^m
  have hD:0<D:=by dsimp[D];positivity
  have hCap:0<H/D:=div_pos hH hD
  have hMap:MapsTo ((criticalIter d c)^[m]) W (sectorBelow hd c A B H y):=by rw [hW];exact connectedComponentIn_subset _ _
  obtain ⟨k,hl,hr⟩:=actual_partial_gate_target_angle_onto hd hc hH hTarget hB1 hA hB hPull hMap hR
  let θ':ℝ:=(θ+k)/D
  have hθ':θ'∈Ioo P Q:=by
    refine ⟨(lt_div_iff₀ hD).2 ?_,(div_lt_iff₀ hD).2 ?_⟩
    · linarith [hθ.1]
    · linarith [hθ.2]
  let z:=physicalStrip hd c (H/D,θ')
  have hz:(criticalIter d c)^[m] z=physicalStrip hd c (H,θ):=by
    dsimp[z]
    rw [physicalStrip_iterate hd hc hCap]
    have he:D*(H/D)=H:=by field_simp
    have he':D*θ'=θ+k:=by dsimp[θ'];field_simp
    change physicalStrip hd c (D*(H/D),D*θ')=_
    rw [he,he']
    exact physical_turn hd c H θ k
  obtain ⟨p',β,hF,hInj⟩:=actual_iterate_access_lift_from_cap hd c γ hAvoid hz
  let V:=physicalStrip hd c '' (Ioo (H/(2*D)) (2*H/D)×ˢIoo P Q)
  have hVo:IsOpen V:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo)
    (fun _ hz=>((show 0<H/(2*D) by positivity)).trans hz.1.1)
  have hzV:z∈V:=⟨(H/D,θ'),⟨⟨by field_simp;linarith,by field_simp;linarith⟩,hθ'⟩,rfl⟩
  have hβV:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),β.extend t∈V:=by
    have h:β.extend 1=z:=by simp[z,β.target]
    exact ((β.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hVo.mem_nhds (h.symm ▸ hzV))
  obtain ⟨t,ht,htV⟩:=((show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT one_pos).and hβV).exists
  let s:I:=⟨t,ht.1.le,ht.2.le⟩
  have hs:s∈Ioo (0:I) 1:=ht
  rw [Path.extend_apply _ s.2] at htV
  have hsW:β s∈W:=by
    obtain ⟨⟨u,ϑ⟩,⟨hu,hϑ⟩,he⟩:=htV
    have hu0:0<u:=((show 0<H/(2*D) by positivity)).trans hu.1
    have hγG:(D*u)<H:=by
      have h:= (hγ s hs).2
      change greenPotential d c (γ s)<H at h
      rw [←hF s,←he,physicalStrip_iterate hd hc hu0] at h
      change greenPotential d c (physicalStrip hd c (D*u,D*ϑ))<H at h
      rwa [physicalStrip_green hd hc (mul_pos hD hu0)] at h
    have huH:u<H/D:=(lt_div_iff₀ hD).2 (by linarith)
    exact hR ⟨(u,ϑ),⟨⟨hu0,huH⟩,hϑ⟩,he⟩
  let T:=β '' Ioo (0:I) 1
  have hTc:IsPreconnected T:=isPreconnected_Ioo.image β β.continuous.continuousOn
  have hTS:T⊆((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H y:=by
    rintro _ ⟨v,hv,rfl⟩
    exact Set.mem_preimage.mpr ((hF v).symm ▸ hγ v hv)
  have hTW:T⊆W:=by
    have he:W=connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c A B H y) (β s):=by
      rw [hW];exact connectedComponentIn_eq (hW ▸ hsW)
    rw [he]
    exact hTc.subset_connectedComponentIn ⟨s,hs,rfl⟩ hTS
  have hB0:p'∈closure W:=by
    have hz0:(0:I)∈closure (Ioo (0:I) 1):=by
      rw [closure_Ioo (by norm_num:(0:I)≠1)]
      exact ⟨le_rfl,zero_le_one⟩
    rw [←β.source]
    exact closure_mono hTW (image_closure_subset_closure_image β.continuous ⟨0,hz0,rfl⟩)
  exact ⟨θ',hθ',p',β,hF,hB0,fun t ht=>hTW ⟨t,ht,rfl⟩,hInj⟩

end GeneralMultibrot.ActualALPartialGateLift
