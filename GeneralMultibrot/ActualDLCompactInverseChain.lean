/- Degree-neutral exact compact inverse branch and nonintersecting
petal-chain core. The branch is built on the physical filled part of
a ray sector and extends across its singleton landing; no boundary
local connectivity or continuous global external map is assumed. -/
module
public import GeneralMultibrot.ActualDLBetaInverseSector
public import GeneralMultibrot.ActualInverseFanSectorIncidence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLBetaInverseSector GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualInverseFanSectorIncidence GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.CutTopology GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLCompactInverseChain
set_option maxHeartbeats 2000000

/-- A full filled-sector slice has exactly one boundary vertex;
the closed slice is its open filled part plus that vertex. -/
theorem actual_closed_filled_sector {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x):
    closure (inside hd c x A B)∩filledJuliaSet d c=(inside hd c x A B∩filledJuliaSet d c)∪{x}:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hxC:=pair_landing_in_sector_closure hd hc hAB hB1 hA hB
  have hxF:x∈filledJuliaSet d c:=by
    have h:x∈filledJuliaSet d c∩cut hd c x A B:=hLine.2.symm ▸ mem_singleton _
    exact h.1
  apply subset_antisymm
  · rintro z ⟨hz,hzK⟩
    rcases closure_comp hLine.1 _ hz with h|h
    · exact Or.inl ⟨h,hzK⟩
    · exact Or.inr (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c x A B from ⟨hzK,h⟩))
  · rintro z (⟨hz,hzK⟩|hz)
    · exact ⟨subset_closure hz,hzK⟩
    · rcases mem_singleton_iff.1 hz with rfl
      exact ⟨hxC,hxF⟩

/-- The actual inverse univalent ray cell induces a homeomorphism on
its entire closed filled slice, including the landing point. -/
theorem actual_closed_filled_inverse_branch {d:ℕ}(hd:2≤d){c a x:ℂ}(hc:c∈multibrotSet d)
    {C D P Q:ℝ}(hCD:C<D)(hD1:D<C+1)
    (hC:C∈landingAngles d hd c a)(hD:D∈landingAngles d hd c a)
    (hPQ:P<Q)(hQ1:Q<P+1)(hP:P∈landingAngles d hd c x)(hQ:Q∈landingAngles d hd c x)
    (hx:criticalIter d c x=a)
    (hBij:BijOn (criticalIter d c) (inside hd c x P Q) (inside hd c a C D)):
    let T:=closure (inside hd c a C D)∩filledJuliaSet d c
    let U:=closure (inside hd c x P Q)∩filledJuliaSet d c
    ∃H:ℂ→ℂ,ContinuousOn H T∧BijOn H T U∧H a=x∧
      (∀z∈T,criticalIter d c (H z)=z)∧
      (∀z∈U,H (criticalIter d c z)=z):=by
  classical
  dsimp only
  let f:=criticalIter d c
  let T:=closure (inside hd c a C D)∩filledJuliaSet d c
  let U:=closure (inside hd c x P Q)∩filledJuliaSet d c
  have hT:T=(inside hd c a C D∩filledJuliaSet d c)∪{a}:=actual_closed_filled_sector hd hc hCD hD1 hC hD
  have hU:U=(inside hd c x P Q∩filledJuliaSet d c)∪{x}:=actual_closed_filled_sector hd hc hPQ hQ1 hP hQ
  have haT:a∈T:=hT.symm ▸ Or.inr (mem_singleton _)
  have hxU:x∈U:=hU.symm ▸ Or.inr (mem_singleton _)
  have hTc:IsCompact T:=(isCompact_filledJuliaSet hd c).inter_left isClosed_closure
  have hUc:IsCompact U:=(isCompact_filledJuliaSet hd c).inter_left isClosed_closure
  have haNot:a∉inside hd c a C D:=fun h=>connectedComponentIn_subset _ _ h
    (show a∈cut hd c a C D from Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  have hxNot:x∉inside hd c x P Q:=fun h=>connectedComponentIn_subset _ _ h
    (show x∈cut hd c x P Q from Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  have hfFill:∀z:ℂ,f z∈filledJuliaSet d c↔z∈filledJuliaSet d c:=fun z=>by
    change z∈f⁻¹' filledJuliaSet d c ↔ _
    rw[preimage_filledJuliaSet hd]
  change f x=a at hx
  have hF:BijOn f U T:=by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rw[hU] at hz
      rcases hz with ⟨hz,hzK⟩|hz
      · exact hT.symm ▸ Or.inl ⟨hBij.mapsTo hz,(hfFill _).2 hzK⟩
      · rw[mem_singleton_iff.1 hz,hx];exact haT
    · intro z hz w hw he
      rw[hU] at hz hw
      rcases hz with ⟨hz,hzK⟩|hz <;> rcases hw with ⟨hw,hwK⟩|hw
      · exact hBij.injOn hz hw he
      · exfalso
        have e:f z=a:=he.trans ((congrArg f (mem_singleton_iff.1 hw)).trans hx)
        have hzI:f z∈inside hd c a C D:=hBij.mapsTo hz
        rw[e] at hzI
        exact haNot hzI
      · exfalso
        have e:f w=a:=he.symm.trans ((congrArg f (mem_singleton_iff.1 hz)).trans hx)
        have hwI:f w∈inside hd c a C D:=hBij.mapsTo hw
        rw[e] at hwI
        exact haNot hwI
      · exact (mem_singleton_iff.1 hz).trans (mem_singleton_iff.1 hw).symm
    · intro z hz
      rw[hT] at hz
      rcases hz with ⟨hz,hzK⟩|hz
      · obtain ⟨w,hw,he⟩:=hBij.surjOn hz
        have hfw:f w∈filledJuliaSet d c:=by change criticalIter d c w∈_;rw[he];exact hzK
        exact ⟨w,hU.symm ▸ Or.inl ⟨hw,(hfFill _).1 hfw⟩,he⟩
      · exact ⟨x,hxU,hx.trans (mem_singleton_iff.1 hz).symm⟩
  let g:U→T:=fun z=>⟨f z,hF.mapsTo z.2⟩
  have hg:Continuous g:=(show Continuous f from by unfold f criticalIter;fun_prop).continuousOn.restrict.subtype_mk _
  have hgI:Injective g:=fun z w he=>Subtype.ext (hF.injOn z.2 w.2 (congrArg Subtype.val he))
  have hgS:Surjective g:=by
    intro z
    obtain ⟨w,hw,he⟩:=hF.surjOn z.2
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  letI:CompactSpace U:=isCompact_iff_compactSpace.1 hUc
  let e₀:=Equiv.ofBijective g ⟨hgI,hgS⟩
  let e:U≃ₜT:=Continuous.homeoOfEquivCompactToT2 (f:=e₀) hg
  let H:ℂ→ℂ:=fun z=>if hz:z∈T then (e.symm ⟨z,hz⟩).val else z
  have hEval(z:T):H z=(e.symm z).val:=by simp[H,z.2]
  have hInv(z:ℂ)(hz:z∈T):f (H z)=z:=by
    rw[hEval ⟨z,hz⟩]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  have hMap:MapsTo H T U:=fun z hz=>by rw[hEval ⟨z,hz⟩];exact (e.symm ⟨z,hz⟩).2
  have hBack(z:ℂ)(hz:z∈U):H (f z)=z:=by
    rw[hEval ⟨f z,hF.mapsTo hz⟩]
    change (e.symm (e ⟨z,hz⟩)).val=z
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)
  refine ⟨H,?_,⟨hMap,?_,?_⟩,?_,hInv,hBack⟩
  · apply continuousOn_iff_continuous_restrict.2
    exact (continuous_subtype_val.comp e.symm.continuous).congr (fun z=>(hEval z).symm)
  · intro z hz w hw he
    rw[←hInv z hz,←hInv w hw,he]
  · intro z hz
    exact ⟨f z,hF.mapsTo hz,hBack z hz⟩
  · exact hF.injOn (hMap haT) hxU ((hInv a haT).trans hx.symm)

/-- Exact finite obstacle chain from its genuine normalized compact
inverse branch. The first two contacts are different; no nonconsecutive
petal can intersect. The hypotheses are expressed as actual compact
sets and inverse branch, not graph data. -/
theorem actual_nested_inverse_petal_chain {T U Q:Set ℂ}{H:ℂ→ℂ}{a x:ℂ}
    (hQ:IsCompact Q)(hQc:IsConnected Q)(hQT:Q⊆T)
    (hUT:U⊆T)(hH:ContinuousOn H T)(hBij:BijOn H T U)
    (ha:a∈Q)(hx:x∈Q)(hax:a≠x)(haU:a∉U)(hHa:H a=x)
    (hQU:Q∩U={x}):
    let P:ℕ→Set ℂ:=fun t=>H^[t] '' Q
    (∀t,IsCompact (P t)∧IsConnected (P t))∧
      (∀t,P t∩P (t+1)={H^[t] x})∧
      (∀ t u : ℕ, (u ≥ t+2) → Disjoint (P t) (P u)):=by
  dsimp only
  let P:ℕ→Set ℂ:=fun t=>H^[t] '' Q
  have hMap:MapsTo H T T:=hBij.mapsTo.mono_right hUT
  have hM(t:ℕ):MapsTo (H^[t]) T T:=hMap.iterate t
  have hI(t:ℕ):InjOn (H^[t]) T:=by
    induction t with
    | zero=>simp
    | succ t ih=>rw[iterate_succ'];exact hBij.injOn.comp ih (hM t)
  have hSub(t:ℕ):P t⊆T:=image_subset_iff.2 ((hM t).comp hQT)
  have hPt(t:ℕ):P (t+1)=H '' P t:=by
    change H^[t+1] ''Q=H ''(H^[t] ''Q)
    rw[iterate_succ',image_comp]
  have hU1(t:ℕ):P (t+1)⊆U:=by
    rw[hPt]
    exact image_subset_iff.2 (hBij.mapsTo.comp (hSub t))
  have hFirst:Q∩P 1={x}:=by
    apply subset_antisymm
    · exact (inter_subset_inter_right _ (hU1 0)).trans hQU.le
    · rintro z hz
      rcases mem_singleton_iff.1 hz with rfl
      exact ⟨hx,⟨a,ha,by simpa using hHa⟩⟩
  have hDis0(u:ℕ)(hu:2≤u):Disjoint Q (P u):=by
    have hS:u=(u-1)+1:=by omega
    have hS':u-1=(u-2)+1:=by omega
    refine disjoint_left.2 ?_
    intro z hz hzP
    rw[hS,hPt] at hzP
    obtain ⟨v,hv,he⟩:=hzP
    have hvT:=hSub _ hv
    have hzU: z∈U:=he ▸ hBij.mapsTo hvT
    have hzx:z=x:=mem_singleton_iff.1 (hQU ▸ (show z∈Q∩U from ⟨hz,hzU⟩))
    have hva:v=a:=hBij.injOn hvT (hQT ha) (he.trans (hzx.trans hHa.symm))
    exact haU (hva ▸ (show v∈U from by rw[hS'] at hv;exact hU1 _ hv))
  have hShift(t u:ℕ):P (t+u)=H^[t] ''P u:=by
    change H^[t+u] ''Q=H^[t] '' (H^[u] ''Q)
    rw[iterate_add,image_comp]
  change (∀t:ℕ,IsCompact (P t)∧IsConnected (P t))∧
    (∀t:ℕ,P t∩P (t+1)={H^[t] x})∧(∀ t u:ℕ,(u≥t+2)→Disjoint (P t) (P u))
  refine ⟨?_,?_,?_⟩
  · intro t
    induction t with
    | zero=>simpa[P] using And.intro hQ hQc
    | succ t ih=>rw[hPt];exact ⟨ih.1.image_of_continuousOn (hH.mono (hSub t)),ih.2.image _ (hH.mono (hSub t))⟩
  · intro t
    rw[hShift t 1]
    change H^[t] ''Q∩H^[t] '' P 1=_
    have he:H^[t] '' (Q∩P 1)=H^[t] ''Q∩H^[t] ''P 1:=by
      apply subset_antisymm
      · exact image_inter_subset _ _ _
      · rintro z ⟨⟨v,hv,rfl⟩,w,hw,he⟩
        have e:w=v:=(hI t) (hSub 1 hw) (hQT hv) he
        exact ⟨v,⟨hv,e ▸ hw⟩,rfl⟩
    rw[←he,hFirst,image_singleton]
  · intro t u hu
    rw[show u=t+(u-t) by omega,hShift]
    refine disjoint_left.2 ?_
    rintro z ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
    have e:w=v:=(hI t) (hSub (u-t) hw) (hQT hv) he
    exact disjoint_left.1 (hDis0 (u-t) (by omega)) hv (e ▸ hw)

end GeneralMultibrot.ActualDLCompactInverseChain
