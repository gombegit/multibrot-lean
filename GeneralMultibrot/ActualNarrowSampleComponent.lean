/-
Private degree-general Multibrot. Actual narrow preimage component:
fixed characteristic endpoint A selects one unique true component by
the exterior angular interval immediately to its right of width
(B-A)/d^n. Membership of this canonical sample is equivalent to the
closure of the physical preimage component containing the actual
marked periodic vertex. No quadratic-only four-ray description.
-/
module
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualTubeSheetSelection
public import GeneralMultibrot.ActualShiftedRayModel
public import GeneralMultibrot.ActualCommonMarkedSectorTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRawBoundaryPairs GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.ActualNarrowSampleComponent
set_option maxHeartbeats 1800000

/-- Canonical sample angle of the physical narrow return. -/
def narrowAngle (d n:ℕ) (A B:ℝ):ℝ:=A+(B-A)/(2*(d:ℝ)^n)

theorem actual_narrow_sample_iff_mark_contact {d n:ℕ}(hd:2≤d)
    {c q a:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hFix:(criticalIter d c)^[n] q=q)(hReg:q∉criticalValueSet d c n):
    let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a
    physicalStrip hd c (H/(2*(d:ℝ)^n),narrowAngle d n A B)∈W ↔ q∈closure W := by
  dsimp only
  let F:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  let R:=Ioo (0:ℝ) (H/D)×ˢ Ioo A (A+(B-A)/D)
  let E:=physicalStrip hd c '' R
  let t:=H/(2*D)
  let s:=narrowAngle d n A B
  have hD:0<D:=by dsimp [D];positivity
  have hδ:0<(B-A)/D:=div_pos (sub_pos.mpr hAB) hD
  have ht:0<t:=by dsimp [t];positivity
  have htD:t<H/D:=by dsimp [t];rw [div_lt_div_iff₀ (by positivity) hD];nlinarith
  have hs:A<s∧s<A+(B-A)/D:=by
    dsimp [s,narrowAngle]
    change A<A+(B-A)/(2*D) ∧ A+(B-A)/(2*D)<A+(B-A)/D
    have he:(B-A)/(2*D)=(B-A)/D/2:=by field_simp
    rw [he]
    constructor <;> linarith
  have hAL:Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hDA:phaseAngle (D*A)=phaseAngle A:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow]
    exact hAP
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDA
  have hJ:D*A=A+(j:ℝ):=hj
  have hShift (v:ℝ):D*v-(j:ℝ)=A+D*(v-A):=by linarith
  have hMap (u v:ℝ)(hu:0<u):
      F (physicalStrip hd c (u,v))=physicalStrip hd c (D*u,A+D*(v-A)):=by
    rw [show F=(criticalIter d c)^[n] from rfl,physicalStrip_iterate hd hc hu n]
    change physicalStrip hd c (D*u,D*v)=_
    have hTurn:=physical_turn hd c (D*u) (A+D*(v-A)) j
    rw [show A+D*(v-A)+(j:ℝ)=D*v by linarith] at hTurn
    exact hTurn
  have hEc:IsPreconnected E:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h=>h.1.1))
  have hER:E⊆F⁻¹' V:=by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    change u∈Ioo 0 (H/D) at hu
    change v∈Ioo A (A+(B-A)/D) at hv
    change F (physicalStrip hd c (u,v))∈V
    rw [hMap u v hu.1]
    refine ⟨hLeft ⟨(D*u,A+D*(v-A)),⟨mul_pos hD hu.1,?_⟩,rfl⟩,?_⟩
    · constructor
      · linarith [mul_pos hD (sub_pos.mpr hv.1)]
      · have he:= (lt_div_iff₀ hD).1 (show v-A<(B-A)/D by linarith [hv.2])
        linarith
    · change greenPotential d c (physicalStrip hd c (D*u,A+D*(v-A)))<H
      rw [physicalStrip_green hd hc (mul_pos hD hu.1)]
      exact (mul_comm u D) ▸ ((lt_div_iff₀ hD).1 hu.2)
  have hsE:physicalStrip hd c (t,s)∈E:=⟨(t,s),⟨⟨ht,htD⟩,hs⟩,rfl⟩
  have hEcl (u:ℝ)(hu:0<u)(huD:u<H/D):physicalStrip hd c (u,A)∈closure E:=by
    apply mem_closure_image ((continuousOn_physicalStrip hd hc).continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hu))
    rw [show R=Ioo (0:ℝ) (H/D)×ˢ Ioo A (A+(B-A)/D) from rfl,closure_prod_eq,
      closure_Ioo (ne_of_lt (by positivity : (0:ℝ)<H/D)),closure_Ioo (by linarith)]
    exact ⟨⟨hu.le,huD.le⟩,by simp [hδ.le]⟩
  constructor
  · intro h
    have hEW:E⊆W:=by
      have he:=hEc.subset_connectedComponentIn hsE hER
      rw [← connectedComponentIn_eq h] at he
      exact he
    apply isClosed_closure.mem_of_tendsto hAL
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by positivity:0<H/D)),self_mem_nhdsWithin] with u hu hpos
    exact closure_mono hEW (hEcl u hpos hu)
  · intro hq
    let T:=t
    have hTD:D*T≤H:=by dsimp [T,t];field_simp;linarith
    have hLand:Tendsto (rayPt (χ d hd) c (phaseAngle A)) (𝓝[>] 0) (𝓝 q):=hA
    have hphase:stripExp (0,A)=phaseAngle A:=by
      unfold stripExp stripComplex phaseAngle
      congr 1
      apply Complex.ext <;> simp
    have hLift:=capture_completed_ray_lift hd hc hH hAB hB1 hAL hBL hReg
      (u:=phaseAngle A) (v:=phaseAngle A) (a:=a) (x:=q)
      (norm_phaseAngle A) hAP (Or.inl hphase.symm) hFix hLand ht.le hTD
      ⟨q,⟨0,⟨le_rfl,ht.le⟩,by simp [extendLanding]⟩,hq⟩
    have hAt:physicalStrip hd c (t,A)∈closure W:=by
      have he:=hLift ⟨T,⟨ht.le,le_rfl⟩,rfl⟩
      simpa [T,extendLanding,ht,physicalStrip_eq_angle_ray] using he
    let δ:=min ((B-A)/(2*D)) ((1-(B-A))/(2*D))
    have hδ0:0<δ:=lt_min (by positivity) (div_pos (by linarith) (by positivity))
    have hδ₁:δ≤(B-A)/(2*D):=min_le_left ..
    have hδ₂:δ≤(1-(B-A))/(2*D):=min_le_right ..
    let P:=physicalStrip hd c '' (Ioo (0:ℝ) (H/D) ×ˢ Ioo (A-δ) (A+δ))
    have hPo:IsOpen P:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) (fun _ h=>h.1.1)
    have hAPh:physicalStrip hd c (t,A)∈P:=⟨(t,A),⟨⟨ht,htD⟩,by constructor <;> linarith⟩,rfl⟩
    obtain ⟨z,hzP,hzW⟩:=mem_closure_iff.1 hAt P hPo hAPh
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩:=hzP
    change u∈Ioo 0 (H/D) at hu
    change v∈Ioo (A-δ) (A+δ) at hv
    have hPre:physicalStrip hd c (u,v)∈F⁻¹' V:=connectedComponentIn_subset _ _ hzW
    have hFz:F (physicalStrip hd c (u,v))∈V:=hPre
    rw [hMap u v hu.1] at hFz
    have hvA:A<v:=by
      by_contra! h
      rcases h.lt_or_eq with hlt|he
      · have hSmall:D*δ≤(1-(B-A))/2:=by
          have e:=mul_le_mul_of_nonneg_left hδ₂ hD.le
          convert e using 1 <;> field_simp
        have hθ:A+D*(v-A)+1∈Ioo B (A+1):=by
          have hMin:=mul_lt_mul_of_pos_left (show -δ<v-A by linarith [hv.1]) hD
          have hMax:=mul_neg_of_pos_of_neg hD (sub_neg.mpr hlt)
          constructor <;> linarith
        have hOpp:=hRight ⟨(D*u,A+D*(v-A)+1),⟨mul_pos hD hu.1,hθ⟩,rfl⟩
        have hTurn:=physical_turn hd c (D*u) (A+D*(v-A)) 1
        simp only [Int.cast_one] at hTurn
        exact Set.disjoint_left.1 hDis hFz.1 (hTurn ▸ hOpp)
      · rw [he,sub_self,mul_zero,add_zero] at hFz
        have hRay:physicalStrip hd c (D*u,A)∈actualClosedRay hd c A q :=
          ⟨D*u,(mul_pos hD hu.1).le,by simp [completedRay,extendLanding,mul_pos hD hu.1]⟩
        exact connectedComponentIn_subset _ _ hFz.1 (Or.inl hRay)
    have hvB:v<A+(B-A)/D:=by
      have he:(B-A)/(2*D)=(B-A)/D/2:=by field_simp
      rw [he] at hδ₁
      linarith [hv.2]
    have hzE:physicalStrip hd c (u,v)∈E:=⟨(u,v),⟨hu,⟨hvA,hvB⟩⟩,rfl⟩
    have he:=hEc.subset_connectedComponentIn hzE hER
    rw [←connectedComponentIn_eq hzW] at he
    exact he hsE

/-- The sample-to-contact direction requires no global postcritical
regularity. This is useful at actual Misiurewicz parameters. -/
theorem actual_narrow_sample_contacts_mark {d n:ℕ}(hd:2≤d)
    {c q a:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:A∈landingAngles d hd c q)(hB:B∈landingAngles d hd c q)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    :
    let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a
    physicalStrip hd c (H/(2*(d:ℝ)^n),narrowAngle d n A B)∈W → q∈closure W := by
  dsimp only
  let F:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  let R:=Ioo (0:ℝ) (H/D)×ˢ Ioo A (A+(B-A)/D)
  let E:=physicalStrip hd c '' R
  let t:=H/(2*D)
  let s:=narrowAngle d n A B
  have hD:0<D:=by dsimp [D];positivity
  have hδ:0<(B-A)/D:=div_pos (sub_pos.mpr hAB) hD
  have ht:0<t:=by dsimp [t];positivity
  have htD:t<H/D:=by dsimp [t];rw [div_lt_div_iff₀ (by positivity) hD];nlinarith
  have hs:A<s∧s<A+(B-A)/D:=by
    dsimp [s,narrowAngle]
    change A<A+(B-A)/(2*D) ∧ A+(B-A)/(2*D)<A+(B-A)/D
    have he:(B-A)/(2*D)=(B-A)/D/2:=by field_simp
    rw [he]
    constructor <;> linarith
  have hAL:Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,hDis,_,hLeft,hRight⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hDA:phaseAngle (D*A)=phaseAngle A:=by
    rw [show D=(d^n:ℕ) by simp [D],phaseAngle_pow]
    exact hAP
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hDA
  have hJ:D*A=A+(j:ℝ):=hj
  have hShift (v:ℝ):D*v-(j:ℝ)=A+D*(v-A):=by linarith
  have hMap (u v:ℝ)(hu:0<u):
      F (physicalStrip hd c (u,v))=physicalStrip hd c (D*u,A+D*(v-A)):=by
    rw [show F=(criticalIter d c)^[n] from rfl,physicalStrip_iterate hd hc hu n]
    change physicalStrip hd c (D*u,D*v)=_
    have hTurn:=physical_turn hd c (D*u) (A+D*(v-A)) j
    rw [show A+D*(v-A)+(j:ℝ)=D*v by linarith] at hTurn
    exact hTurn
  have hEc:IsPreconnected E:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h=>h.1.1))
  have hER:E⊆F⁻¹' V:=by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    change u∈Ioo 0 (H/D) at hu
    change v∈Ioo A (A+(B-A)/D) at hv
    change F (physicalStrip hd c (u,v))∈V
    rw [hMap u v hu.1]
    refine ⟨hLeft ⟨(D*u,A+D*(v-A)),⟨mul_pos hD hu.1,?_⟩,rfl⟩,?_⟩
    · constructor
      · linarith [mul_pos hD (sub_pos.mpr hv.1)]
      · have he:= (lt_div_iff₀ hD).1 (show v-A<(B-A)/D by linarith [hv.2])
        linarith
    · change greenPotential d c (physicalStrip hd c (D*u,A+D*(v-A)))<H
      rw [physicalStrip_green hd hc (mul_pos hD hu.1)]
      exact (mul_comm u D) ▸ ((lt_div_iff₀ hD).1 hu.2)
  have hsE:physicalStrip hd c (t,s)∈E:=⟨(t,s),⟨⟨ht,htD⟩,hs⟩,rfl⟩
  have hEcl (u:ℝ)(hu:0<u)(huD:u<H/D):physicalStrip hd c (u,A)∈closure E:=by
    apply mem_closure_image ((continuousOn_physicalStrip hd hc).continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds hu))
    rw [show R=Ioo (0:ℝ) (H/D)×ˢ Ioo A (A+(B-A)/D) from rfl,closure_prod_eq,
      closure_Ioo (ne_of_lt (by positivity : (0:ℝ)<H/D)),closure_Ioo (by linarith)]
    exact ⟨⟨hu.le,huD.le⟩,by simp [hδ.le]⟩
  intro h
  have hEW:E⊆W:=by
    have he:=hEc.subset_connectedComponentIn hsE hER
    rw [← connectedComponentIn_eq h] at he
    exact he
  apply isClosed_closure.mem_of_tendsto hAL
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by positivity:0<H/D)),self_mem_nhdsWithin] with u hu hpos
  exact closure_mono hEW (hEcl u hpos hu)

end GeneralMultibrot.ActualNarrowSampleComponent
