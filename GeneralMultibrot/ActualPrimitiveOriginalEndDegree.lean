/- Actual unsmoothed source peripheral covering degree equals the
exact local polynomial degree of its original smoothed physical disk.
Use compact separation of the marked whole inverse core from the rest
of the actual closed disk. Every preimage of a sufficiently low regular
target lies in its genuine source low collar precisely when it lies
in that actual disk. The annular deck counting theorem then yields
its exact degree, not the global iterate count. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
public import GeneralMultibrot.ActualPrimitiveSourceContours
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.PrimitivePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualDiskFibers
open GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveSourceContours
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.PrimitivePeripheralWidth
namespace GeneralMultibrot.ActualPrimitiveOriginalEndDegree
set_option maxHeartbeats 4500000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
local notation "N₀"=>τ*p
local notation "F"=>(criticalIter d c)^[N₀]

/-- The true covering lift at the selected unsmoothed inverse core,
including its exact integer deck degree and both low end limits. -/
theorem actual_original_peripheral_degree (R:RefiningMarks M)(hd:2≤d)
    (Y:(M 0).level N₀){V:Set ℂ}(hV:IsOpen V)(hReg:V⊆(criticalValueSet d c N₀)ᶜ)
    {P Q θ:ℂ→ℂ}{h k:ℝ}
    (A:AF (F ⁻¹' V) (𝓝ˢ (originalCore Y)) P h)
    (B:UniversalEnd V (𝓝ˢ ((M 0).K (ov Y))) θ Q k)
    (Aonto:∀s>0,∃O∈𝓝ˢ (originalCore Y),O∩(F ⁻¹' V)⊆P '' S (min s h)):
    ∃T G:ℂ→ℂ,∃e:ℤ,0<e∧e.toNat=((M 0).actualTower hd).deg d N₀ Y∧
      DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ G (S k)∧
      MapsTo T (S h) (S k)∧MapsTo G (S k) (S h)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S k,F (P (G z))=Q z)∧
      (∀z∈S h,G (T z)=z)∧(∀z∈S k,T (G z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧
      (∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)∧
      (∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(G z).im<ε):=by
  let X:=F ⁻¹' V
  let K:=originalCore Y
  let i:=ov Y
  have hF:Continuous F:=(Marked.iterate_proper (c:=c) hd N₀).continuous
  have hX:IsOpen X:=hV.preimage hF
  have hFd:Differentiable ℂ F:=iterate_holo d c N₀
  have hFn:∀z∈X,deriv F z≠0:=fun z hz=>iterate_deriv_ne_zero hd c N₀ (hReg hz)
  have hCov:IsCoveringMap (show MapsTo F X V from fun _ hz=>hz).restrict:=
    ((iterate_isCoveringMapOn hd c N₀).mono hReg).isCoveringMap_restrictPreimage
  have hKmap:MapsTo F K ((M 0).K i):=fun z hz=>hz.2
  have hEnd:=actual_physical_cover_end_approach A hF hKmap
  obtain ⟨T,G,e,he,Td,Gd,Tm,Gm,hTe,hGe,hGT,hTG,hTp,hLow⟩:=
    actual_cover_low_peripheral_equiv A B hX hFd.differentiableOn hFn (show MapsTo F X V from fun _ hz=>hz) hCov hEnd
  have hGlo:=cover_inverse_low A.h_pos he Td Tm Gm hGT hTG hTp hLow
  have hKc:IsCompact K:=(actual_original_inverse_core R hd Y).1
  have ⟨hYo,hYb,hYf,hYc⟩:=(M 0).level_geometry hd N₀ Y
  have hKY:K⊆Y.val:=inter_subset_left
  obtain ⟨τ₀,hτ₀,hIn⟩:=A.low Y.val (hYo.mem_nhdsSet.2 hKY)
  obtain ⟨s,hs,hsh,hss,δ,hδ,hCount⟩:=actual_peripheral_deck_eq_physical_fiber he A B.af Tm Gm hGT hTG hTe hGe hTp hLow hGlo τ₀ hτ₀
  obtain ⟨W,hW,hWlow⟩:=Aonto s hs
  obtain ⟨O,hOo,hKO,hOW⟩:=mem_nhdsSet_iff_exists.1 hW
  let C:=closure Y.val\O
  have hCc:IsCompact C:=hYb.isCompact_closure.diff hOo
  have hBad:Disjoint ((M 0).K i) (F '' C):=by
    apply disjoint_left.2
    rintro y hy ⟨z,hz,rfl⟩
    have hzY:z∈Y.val:=by
      by_contra hn
      have hFr:z∈frontier Y.val:=by rw [frontier,hYo.interior_eq];exact ⟨hz.1,hn⟩
      have hE:=actual_level_frontier_image hd Y z hFr
      exact hE.2 (((M 0).Bopen i).interior_eq.symm ▸ (M 0).Ksub i hy)
    exact hz.2 (hKO ⟨hzY,hy⟩)
  have hBadN:(F '' C)ᶜ∈𝓝ˢ ((M 0).K i):=(hCc.image hF).isClosed.isOpen_compl.mem_nhdsSet.2 (fun y hy hy'=>disjoint_left.1 hBad hy hy')
  obtain ⟨ε,hε,hAvoid⟩:=B.af.low _ hBadN
  obtain ⟨b,hb,hBin⟩:=B.af.low ((M 0).B i) (((M 0).Bopen i).mem_nhdsSet.2 ((M 0).Ksub i))
  let u:=min (min δ ε) (min b k)/2
  have hu:0<u:=half_pos (lt_min (lt_min hδ hε) (lt_min hb B.af.h_pos))
  have hum:u<min (min δ ε) (min b k):=half_lt_self (lt_min (lt_min hδ hε) (lt_min hb B.af.h_pos))
  let w:ℂ:=(u:ℂ)*I
  have hw:w∈S k:=by simp [w,S,hu,hum.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hwδ:w.im<δ:=by simpa [w] using hum.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hwε:w.im<ε:=by simpa [w] using hum.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hwb:w.im<b:=by simpa [w] using hum.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let y:=Q w
  have hyB:y∈(M 0).B i:=hBin w hw hwb
  have hyV:y∈V:=B.af.maps hw
  have hyNC:y∉criticalValueSet d c N₀:=hReg hyV
  have hCountEq:{z:ℂ|z∈P '' S s∧F z=y}={z:ℂ|z∈Y.val∧F z=y}:=by
    ext z;constructor
    · rintro ⟨⟨v,hv,rfl⟩,hvy⟩
      exact ⟨hIn v (S_mono hsh.le hv) (hv.2.trans hss),hvy⟩
    · intro hz
      have hzO:z∈O:=by
        by_contra hn
        have hyC:y∈F '' C:=⟨z,⟨subset_closure hz.1,hn⟩,hz.2⟩
        exact hAvoid w hw hwε hyC
      have hzX:z∈X:=by change F z∈V;rw [hz.2];exact hyV
      have hLowz:z∈P '' S (min s h):=hWlow ⟨hOW hzO,hzX⟩
      exact ⟨(image_mono (S_mono (min_le_left _ _))) hLowz,hz.2⟩
  obtain ⟨j,x,hx,hY⟩:=Y.property
  have hij:i=j:=(over_iff hd Y j).2 (by rw [hY];exact actual_marked_iterate_component_onto (M 0) hd N₀ j x hx)
  have hyB':y∈(M 0).B j:=hij ▸ hyB
  have hDeg:=actual_marked_regular_component_fiber (M 0) hd N₀ j x hx hyB' hyNC
  have hDegEq:{z:ℂ|z∈Y.val∧F z=y}.ncard=((M 0).actualTower hd).deg d N₀ Y:=by
    rw [←Nat.card_coe_set_eq]
    have hD:((⟨connectedComponentIn ((M 0).pre N₀ j) x,⟨j,x,hx,rfl⟩⟩:(M 0).level N₀))=Y:=Subtype.ext hY.symm
    rw [hD] at hDeg
    change Nat.card {z:ℂ // z∈Y.val∧F z=y}=((M 0).actualTower hd).deg d N₀ Y
    rw [hY]
    exact hDeg
  have heq:e.toNat=((M 0).actualTower hd).deg d N₀ Y:=(hCount w hw hwδ).symm.trans (by rw [hCountEq];exact hDegEq)
  exact ⟨T,G,e,he,heq,Td,Gd,Tm,Gm,hTe,hGe,hGT,hTG,hTp,hLow,hGlo⟩

end GeneralMultibrot.ActualPrimitiveOriginalEndDegree
