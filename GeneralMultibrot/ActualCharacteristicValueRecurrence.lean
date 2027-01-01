/-
Private general-degree Multibrot. A fixed dividing portrait admits a
genuine characteristic-to-critical chain of q−1 univalent sector
maps. If every q-return of the critical VALUE is in the characteristic
sector, the orbit belongs to one actual marked narrow return component.
The weaker zero-gap itinerary alone is deliberately not claimed.
-/
module
public import GeneralMultibrot.ActualCharacteristicOrbitReturn
public import GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
public import GeneralMultibrot.ActualRawStripNesting
public import GeneralMultibrot.CyclicContiguousFiberInjectivity

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicOrbitReturn
open GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.CyclicContiguousFiberInjectivity
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualOldCriticalGate
noncomputable section

namespace GeneralMultibrot.ActualCharacteristicValueRecurrence
set_option maxHeartbeats 2200000

/-- The first q−1 iterates on the true characteristic-value gap are
exactly bijective onto the true critical gap. The index q is the
minimal period of the actual landed ray, not a chosen iteration length. -/
theorem actual_characteristic_to_critical_bijective {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k) :
    ∃ C D:ℝ,NextGap (landingAngles d hd c b) C D ∧ D<C+1 ∧
      (0:ℂ)∈gapSector hd c b C D ∧
      (phaseAngle C)^d=phaseAngle A ∧ (phaseAngle D)^d=phaseAngle B ∧
      BijOn ((criticalIter d c)^[q-1]) (gapSector hd c b A B) (gapSector hd c b C D) := by
  let f:=criticalIter d c
  let S:=gapSector hd c b A B
  obtain ⟨α,β,hCrit,hLarge,hαβ,hBig,hLen,hβ,hα,h0,hComp,hBijC,hMap⟩:=
    actual_fixed_portrait_sector_diagram hd hc hFix hRep hG hB1 hcS
  have hD1:α+1<β+1:=by linarith
  have hInd : ∀i<q,∃ X Y:ℝ,NextGap (landingAngles d hd c b) X Y ∧ Y<X+1 ∧
      phaseAngle X=(phaseAngle A)^(d^i) ∧ BijOn (f^[i]) S (gapSector hd c b X Y) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨A,B,hG,hB1,by simp,?_⟩
      simpa only [iterate_zero] using (bijOn_id S)
    | succ i ih =>
      obtain ⟨X,Y,hXY,hY1,hX,hBij⟩:=ih (by omega)
      have hXne:phaseAngle X≠phaseAngle β:=by
        intro he
        have hP:(phaseAngle A)^(d^(i+1))=phaseAngle A:=by
          rw [pow_succ,pow_mul,←hX,he,hβ]
        exact (not_le_of_gt hi) (hAM (i+1) (by omega) hP)
      obtain ⟨_,P,Q,hPQ,hQ1,_,hP,_,_,hStep⟩:=hMap X Y hXY hY1 hXne
      have hPhase:phaseAngle P=(phaseAngle A)^(d^(i+1)):=by
        rw [pow_succ,pow_mul,←hX,hP]
      have hEq:f^[i+1]=f ∘ f^[i]:=by rw [iterate_succ']
      exact ⟨P,Q,hPQ,hQ1,hPhase,hEq.symm ▸ (hStep.comp hBij)⟩
  obtain ⟨X,Y,hXY,hY1,hX,hGbij⟩:=hInd (q-1) (by omega)
  have hXpow:(phaseAngle X)^d=phaseAngle A:=by
    rw [hX,←pow_mul,←pow_succ,show q-1+1=q by omega,hAP]
  have hμ:cycleMultiplier d c b 1≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hXβ := landing_power_injective hd (globalChart d hd) hc hμ
    (norm_phaseAngle X) (norm_phaseAngle β) hXY.1 hCrit.1
    (by simpa only [pow_one] using hXpow.trans hβ.symm)
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hXβ
  have hC':NextGap (landingAngles d hd c b) X ((α+1)+k):=by
    rw [hk]
    exact nextGap_shift (fun x hx j=>landingAngles_add_int hx j) hCrit k
  have hY:Y=α+1+k:=nextGap_unique hXY hC'
  rw [hk,hY,gapSector_int_shift] at hGbij
  exact ⟨β,α+1,hCrit,hD1,h0,hβ,hα,hGbij⟩

/-- The full degree-d inverse image of the narrow characteristic-value
sector is connected and lies in the true critical sector. Both features
follow from the actual critical value and actual completed boundary
rays, not a heuristic branch selection. -/
theorem actual_narrow_value_preimage_in_critical {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    {A B C D H:ℝ} (hH:0<H) (hG:NextGap (landingAngles d hd c b) A B)
    (hB1:B<A+1) (hcS:c∈gapSector hd c b A B)
    (hCrit:NextGap (landingAngles d hd c b) C D) (hD1:D<C+1)
    (h0:(0:ℂ)∈gapSector hd c b C D)
    (hCP:(phaseAngle C)^d=phaseAngle A) (hDP:(phaseAngle D)^d=phaseAngle B) :
    let R:=sectorBelow hd c A B H b
    let T:=(criticalIter d c) ⁻¹' R
    IsPreconnected T ∧ T⊆gapSector hd c b C D := by
  let f:=criticalIter d c
  let R:=sectorBelow hd c A B H b
  let T:=f ⁻¹' R
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  obtain ⟨hSo,_,_,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL
  have hGreenC:Continuous (fun z=>greenPotential d c z):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hRo:IsOpen R:=hSo.inter (isOpen_lt hGreenC continuous_const)
  have hRc:IsPreconnected R:=actual_truncated_left_sector_preconnected hd hc hG.2.2.1 hB1 hH hAL hBL
  have h0c:f 0=c:=PolynomialCovering.criticalIter_zero (by omega:0<d) c
  have hcR:c∈R:=⟨hcS,by
    change greenPotential d c c<H
    have e:=greenPotential_step d hd c 0
    rw [PolynomialCovering.criticalIter_zero (by omega:0<d),greenPotential_zero_of_mem hd hc,mul_zero] at e
    rw [e];exact hH⟩
  have hTc:IsPreconnected T:=critical_preimage_connected hd c hRo hRc hcR
  have h0T:(0:ℂ)∈T:=by change f 0∈R; rwa [h0c]
  have hMap {P Q:ℝ} (hP:(phaseAngle P)^d=phaseAngle Q):
      MapsTo f (actualClosedRay hd c P b) (actualClosedRay hd c Q b):=by
    have e:=actual_completed_ray_maps (k:=1) hd (c:=c) (b:=b) hc P
    rw [iterate_one,pow_one,hFix] at e
    have he:actualClosedRay hd c ((d:ℝ)*P) b=actualClosedRay hd c Q b:=by
      rw [closedRay_phase_eq,closedRay_phase_eq,phaseAngle_pow,hP]
    rwa [he] at e
  let L:=actualClosedRay hd c C b∪actualClosedRay hd c D b
  have hSub:T⊆Lᶜ:=by
    intro z hz hL
    have hzR:f z∈R:=hz
    have hNo:f z∉actualClosedRay hd c A b∪actualClosedRay hd c B b:=
      connectedComponentIn_subset _ _ hzR.1
    exact hNo (hL.elim (fun h=>Or.inl (hMap hCP h)) (fun h=>Or.inr (hMap hDP h)))
  have hComp:gapSector hd c b C D=connectedComponentIn Lᶜ 0:=connectedComponentIn_eq h0
  exact ⟨hTc,hComp.symm ▸ (hTc.subset_connectedComponentIn h0T hSub)⟩

/-- Actual recurrence in the characteristic VALUE sector places every
q-return of c in the very same narrow return component, and that
component accumulates at the correct dividing vertex. -/
theorem actual_value_recurrence_in_marked_narrow_component {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B H:ℝ} (hH:0<H) (hG:NextGap (landingAngles d hd c b) A B)
    (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B) :
    let W:=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' sectorBelow hd c A B H b) c
    b∈closure W ∧ ∀j:ℕ,((criticalIter d c)^[q])^[j] c∈W := by
  let f:=criticalIter d c
  let F:=f^[q]
  let G:=f^[q-1]
  let S:=gapSector hd c b A B
  let R:=sectorBelow hd c A B H b
  let T:=f ⁻¹' R
  let W0:=S∩F ⁻¹' R
  let W:=connectedComponentIn (F ⁻¹' R) c
  have hcS:c∈S:=by simpa using hOrb 0
  obtain ⟨C,D,hCrit,hD1,h0,hCP,hDP,hGbij⟩:=
    actual_characteristic_to_critical_bijective hd hq hc hFix hRep hG hB1 hcS hAP hAM
  obtain ⟨hTc,hTsub⟩:=actual_narrow_value_preimage_in_critical hd hc hFix hH hG hB1 hcS hCrit hD1 h0 hCP hDP
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  obtain ⟨hSo,_,_,_,hES,_⟩:=dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL
  let g:S→ℂ:=G ∘ Subtype.val
  have hgi:Injective g:=fun x y h=>Subtype.ext (hGbij.injOn x.2 y.2 h)
  have hgo:IsOpenMap g:=(iterate_isOpenMap hd c (q-1)).comp hSo.isOpenMap_subtype_val
  have hRg:T⊆range g:=by
    intro y hy
    obtain ⟨x,hx,he⟩:=hGbij.surjOn (hTsub hy)
    exact ⟨⟨x,hx⟩,he⟩
  have hComp (z:ℂ):f (G z)=F z:=by
    change f (f^[q-1] z)=f^[q] z
    rw [←iterate_succ_apply' f (q-1) z,show (q-1).succ=q by omega]
  have hIm:(Subtype.val : S→ℂ) '' (g ⁻¹' T)=W0:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.2,?_⟩
      change F x∈R
      rw [←hComp]
      exact hx
    · rintro ⟨hz,hzF⟩
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      change f (G z)∈R
      rw [hComp]
      exact hzF
  have hWc:IsPreconnected W0:=hIm ▸ ((hTc.preimage_of_isOpenMap hgi hgo hRg).image _ continuous_subtype_val.continuousOn)
  have hKmap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    rw [←preimage_filledJuliaSet hd c] at hz
    exact hz
  have hK0:(0:ℂ)∈filledJuliaSet d c:=(mem_multibrotSet_iff_zero_mem_filled d c).mp hc
  have hcK:c∈filledJuliaSet d c:=by
    have e:=hKmap hK0
    change criticalIter d c 0∈filledJuliaSet d c at e
    rwa [PolynomialCovering.criticalIter_zero (by omega:0<d)] at e
  have hK:∀j:ℕ,F^[j] c∈filledJuliaSet d c:=fun j=>((hKmap.iterate q).iterate j) hcK
  have hOrbW0:∀j:ℕ,F^[j] c∈W0:=by
    intro j
    refine ⟨hOrb j,?_⟩
    change F (F^[j] c)∈R
    rw [←iterate_succ_apply' F j c]
    exact ⟨hOrb (j+1),by change greenPotential d c (F^[j+1] c)<H;rw [greenPotential_zero_of_mem_filled hd (hK (j+1))];exact hH⟩
  have hcW0:c∈W0:=by simpa using hOrbW0 0
  have hW:W0⊆W:=hWc.subset_connectedComponentIn hcW0 inter_subset_right
  let P:ℝ:=(d:ℝ)^q
  have hP:1<P:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega:q≠0)
  have hP0:0<P:=zero_lt_one.trans hP
  have hPhase:phaseAngle (P*A)=phaseAngle A:=by
    rw [show P=((d^q:ℕ):ℝ) by simp [P],phaseAngle_pow,hAP]
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hPhase
  let I:=Ioo A (A+(B-A)/P)
  have hInt:A<A+(B-A)/P:=lt_add_of_pos_right _ (div_pos (sub_pos.mpr hG.2.2.1) hP0)
  have hIcl:A∈closure I:=by
    rw [show I=Ioo A (A+(B-A)/P) from rfl,closure_Ioo hInt.ne]
    exact ⟨le_rfl,hInt.le⟩
  have hEdge(t:ℝ) (ht:0<t) (htH:t<H/P):physicalStrip hd c (t,A)∈closure W0:=by
    let φ:=fun a:ℝ=>physicalStrip hd c (t,a)
    have hφ:Continuous φ:=(continuousOn_physicalStrip hd hc).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>ht)
    have hΦ:φ '' I⊆W0:=by
      rintro _ ⟨a,ha,rfl⟩
      have hAB:a∈Ioo A B:=⟨ha.1,by
        have hDiv:(B-A)/P<B-A:=div_lt_self (sub_pos.mpr hG.2.2.1) hP
        linarith [ha.2]⟩
      refine ⟨hES ⟨(t,a),⟨ht,hAB⟩,rfl⟩,?_⟩
      change F (physicalStrip hd c (t,a))∈R
      have hImage:F (physicalStrip hd c (t,a))=physicalStrip hd c (P*t,P*a):=
        physicalStrip_iterate hd hc (q:=(t,a)) ht q
      rw [hImage]
      let a':ℝ:=P*a-k
      have ha':a'∈Ioo A B:=by
        have hLeft:=mul_lt_mul_of_pos_left ha.1 hP0
        have hRight:=mul_lt_mul_of_pos_left ha.2 hP0
        have hEq:P*(A+(B-A)/P)=P*A+(B-A):=by field_simp
        rw [hEq] at hRight
        dsimp [a']
        constructor <;> linarith
      have hDeck:physicalStrip hd c (P*t,P*a)=physicalStrip hd c (P*t,a'):=by
        have hE:P*a=a'+(k:ℝ):=by dsimp [a'];ring
        rw [hE,physical_turn]
      rw [hDeck]
      have hPt:0<P*t:=mul_pos hP0 ht
      refine ⟨hES ⟨(P*t,a'),⟨hPt,ha'⟩,rfl⟩,?_⟩
      change greenPotential d c (physicalStrip hd c (P*t,a'))<H
      rw [physicalStrip_green hd hc hPt,mul_comm]
      exact (lt_div_iff₀ hP0).mp htH
    exact closure_mono hΦ (image_closure_subset_closure_image hφ ⟨A,hIcl,rfl⟩)
  have hSmall:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 (H/P):=Ioo_mem_nhdsGT (div_pos hH hP0)
  have hEvent:∀ᶠ t in 𝓝[>] (0:ℝ),physicalStrip hd c (t,A)∈closure W0:=
    hSmall.mono (fun t ht=>hEdge t ht.1 ht.2)
  have hbW0:b∈closure W0:=isClosed_closure.mem_of_tendsto hAL hEvent
  exact ⟨closure_mono hW hbW0,fun j=>hW (hOrbW0 j)⟩

end GeneralMultibrot.ActualCharacteristicValueRecurrence
