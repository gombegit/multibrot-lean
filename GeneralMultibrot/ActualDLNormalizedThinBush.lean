/-
The actual normalized thin obstacle is the WHOLE backward bush of
the next true satellite cycle. All rays in its attaching sectors
are genuine eventual divider marks. Distinct preimages of the old
fixed beta are separated by distinct attachment vertices; no
degree-two extreme-ray coincidence is assumed.
-/
module
public import GeneralMultibrot.ActualDLLittleCycleAttachments
public import GeneralMultibrot.ActualDLFiniteMarkedUnion
public import GeneralMultibrot.ActualDLThinObstacles
public import GeneralMultibrot.ActualFixedPointsCriticalGap
public import GeneralMultibrot.ActualDLFatThinEndpointGeometry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.ActualDLLittleCycleAttachments GeneralMultibrot.ActualDLFiniteMarkedUnion
open GeneralMultibrot.ActualDLThinObstacles GeneralMultibrot.ActualDLFatThinEndpointGeometry
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLIteratedAttachment
open GeneralMultibrot.ActualFixedPointsCriticalGap GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualDLNormalizedThinBush
set_option maxHeartbeats 2100000

/-- An actual filled subset admitting complete outside ray sectors
disjoint from it is full: each deleted sector joins the true global
exterior. This does not require local connectivity of either set. -/
theorem actual_attached_filled_full {d:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d){E:Set ℂ}(hEG:E⊆filledJuliaSet d c)(hAtt:AttachedMarked hd c a E):
    IsPreconnected Eᶜ:=by
  let K:=filledJuliaSet d c
  let I:Type:= {R:RaySector hd c // Disjoint E R.reg}
  let S:I→Set ℂ:=fun R=>Kᶜ∪R.1.reg
  have hEq:Eᶜ=Kᶜ∪⋃R:I,S R:=by
    ext z;constructor
    · intro hz
      by_cases h:z∈K
      · obtain ⟨R,_,_,hzR,hDis,_⟩:=hAtt z ⟨h,hz⟩
        exact Or.inr (mem_iUnion.2 ⟨⟨R,hDis⟩,Or.inr hzR⟩)
      · exact Or.inl h
    · rintro (h|h) hz
      · exact h (hEG hz)
      · obtain ⟨R,hR⟩:=mem_iUnion.1 h
        rcases hR with h|h
        · exact h (hEG hz)
        · exact disjoint_left.1 R.2 hz h
  have hKpre:IsPreconnected Kᶜ:=(filledJuliaSet_compl_connected hd c).isPreconnected
  obtain ⟨w,hw⟩:Kᶜ.Nonempty:=by
    by_contra h;rw[not_nonempty_iff_eq_empty,compl_empty_iff] at h
    exact noncompact_univ ℂ (h ▸ isCompact_filledJuliaSet hd c)
  rw[hEq]
  rcases isEmpty_or_nonempty I with h|h
  · simpa using hKpre
  have hS:∀R:I,IsPreconnected (S R):=by
    intro R
    let U:=R.1
    let z:=physicalStrip hd c (1,(U.A+U.B)/2)
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,U.A)) (𝓝[>] 0) (𝓝 U.x):=by simp only[physicalStrip_eq_angle_ray];exact U.Al
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,U.B)) (𝓝[>] 0) (𝓝 U.x):=by simp only[physicalStrip_eq_angle_ray];exact U.Bl
    obtain ⟨_,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc U.AB U.B1 hAL hBL
    have hz:z∈U.reg:=hLeft ⟨(1,(U.A+U.B)/2),⟨one_pos,⟨by linarith[U.AB],by linarith[U.AB]⟩⟩,rfl⟩
    have hzK:z∈Kᶜ:=by
      intro h
      have hG:=greenPotential_zero_of_mem_filled hd h
      change greenPotential d c (physicalStrip hd c (1,(U.A+U.B)/2))=0 at hG
      rw[physicalStrip_green hd hc one_pos] at hG
      norm_num at hG
    exact hKpre.union z hzK hz isPreconnected_connectedComponentIn
  have hUnion:IsPreconnected (⋃R:I,S R):=isPreconnected_iUnion ⟨w,mem_iInter.2 fun _=>Or.inl hw⟩ hS
  exact hKpre.union w hw (mem_iUnion.2 ⟨Classical.arbitrary I,Or.inl hw⟩) hUnion

/-- Complete actual normalized q-petal satellite bush, including all
marked attachments and exclusion of every other fixed point. -/
theorem actual_normalized_complete_satellite_bush {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c a:ℂ}(hc:c∈multibrotSet d)(hper:ExactPeriodicPoint d c a 1)
    (hRep:1<‖cycleMultiplier d c a 1‖)
    (L:LittleReturn d c q)(hU:L.U=connectedComponentIn (((criticalIter d c)^[q])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0<k→k<q→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    {A B:ℝ}(G:Level (n:=q) hd c a A B (criticalIter d c ''littleFill L))
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k):
    let E:=⋃i:Fin q,(criticalIter d c)^[i.val] ''littleFill L
    IsCompact E∧IsConnected E∧IsPreconnected Eᶜ∧E.Nontrivial∧E⊆filledJuliaSet d c∧
    MapsTo (criticalIter d c) E E∧c∈E∧AttachedMarked hd c a E∧
    ∀w:ℂ,criticalIter d c w=w→w≠a→w∉E:=by
  let f:=criticalIter d c
  let K0:=littleFill L
  let K:=f ''K0
  let C:Fin q→Set ℂ:=fun i=>f^[i.val] ''K0
  let E:=⋃i,C i
  have hq0:0<q:=by omega
  have hFix:f a=a:=by simpa only[orbitPoint,iterate_one] using hper.periodic.2
  have hMu:cycleMultiplier d c a 1≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hFull:=actual_first_phase_fill_full_preimage hd hq0 L hU h0
  have haK:a∈K0:=by
    change a∈littleFill L
    rw[←hFull]
    change f a∈K;rw[hFix];exact G.oldPoint
  obtain ⟨hGeo,hNC⟩:=actual_little_cycle_attach_and_noncut hc L hU hVc hVb hVf hSkip h0 G hper hMu hAP
  have haC:∀i:Fin q,a∈C i:=fun i=>(Function.iterate_fixed hFix i.val) ▸ mem_image_of_mem _ haK
  have hEp:IsPreconnected E:=isPreconnected_iUnion ⟨a,mem_iInter.2 haC⟩ (fun i=>(hGeo i).2.1.isPreconnected)
  have hEC:IsCompact E:=isCompact_iUnion (fun i=>(hGeo i).1)
  have hEG:E⊆filledJuliaSet d c:=by intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact (hGeo i).2.2.2.2.1 hi
  letI:Nonempty (Fin q):=⟨⟨0,hq0⟩⟩
  have hAtt:AttachedMarked hd c a E:=actual_finite_petal_union_attached_marked hc C
    (fun i=>(hGeo i).1) (fun i=>(hGeo i).2.1.isPreconnected) (fun i=>(hGeo i).2.2.2.2.1)
    (fun i=>actual_refine_marked_adjacent hd hq0 hc hper hMu G.gap.1 hAP (hGeo i).2.2.2.2.2.1) hEp hNC
  have hEf:=actual_attached_filled_full hc hEG hAtt
  let i0:Fin q:=⟨0,hq0⟩
  let i1:Fin q:=⟨1,by omega⟩
  have hNe:E.Nontrivial:=(hGeo i0).2.2.2.1.mono (subset_iUnion C i0)
  have hcE:c∈E:=mem_iUnion.2 ⟨i1,by change c∈f^[1] ''K0;rw[iterate_one];exact G.critical⟩
  have hRet:=actual_return_image_little_fill hd L hU hVc hVb h0
  have hEM:MapsTo f E E:=by
    intro z hz
    obtain ⟨i,⟨w,hw,rfl⟩⟩:=mem_iUnion.1 hz
    by_cases h:i.val+1<q
    · exact mem_iUnion.2 ⟨⟨i.val+1,h⟩,w,hw,by rw[iterate_succ_apply']⟩
    · have hi:i.val+1=q:=by have he:=i.isLt;omega
      have hW:f (f^[i.val] w)∈K0:=by rw[←iterate_succ_apply' f i.val w,show i.val.succ=q by omega];exact littleFill_return_invariant L hw
      exact mem_iUnion.2 ⟨i0,by simpa[i0,C] using hW⟩
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 a):=by simp only[physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hPart:K\{a}⊆inside hd c a A B:=by
    intro z hz
    rcases closure_comp hLine.1 _ (G.closed_capture hz.1) with h|h
    · exact h
    · exact False.elim (hz.2 (mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c a A B from ⟨G.global hz.1,h⟩))))
  have hcS:c∈inside hd c a A B:=hPart ⟨G.critical,G.avoidOrbit 0⟩
  obtain ⟨α,β,hCrit,hD1,hAB,hBig,_,hCimg,_,_,_,_,_⟩:=actual_fixed_portrait_sector_diagram hd hc hFix hRep G.gap G.short hcS
  refine ⟨hEC,⟨hNe.nonempty,hEp⟩,hEf,hNe,hEG,hEM,hcE,hAtt,?_⟩
  intro w hwFix hwNe hwE
  have hwOut: w∉inside hd c a A B:=(actual_other_fixed_point_in_critical_gap hd hq hc hFix hRep hwFix hwNe
      G.gap G.short hcS hAP hAM hCrit (by linarith[hAB]) hBig hCimg).2
  obtain ⟨i,⟨u,hu,he⟩⟩:=mem_iUnion.1 hwE
  have hν:f^[q-i.val+1] w=w:=Function.iterate_fixed hwFix _
  have hwK:w∈K:=by
    rw[←hν,←he,←iterate_add_apply,show q-i.val+1+i.val=1+q by have hi:=i.isLt;omega,iterate_add_apply,iterate_one]
    exact mem_image_of_mem _ (littleFill_return_invariant L hu)
  exact hwOut (hPart ⟨hwK,hwNe⟩)

/-- Any disjoint genuine ray sector at a marked point of a filled
obstacle has precisely the single physical contact in its closure. -/
theorem actual_disjoint_sector_sole_contact {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d){E:Set ℂ}(hEG:E⊆filledJuliaSet d c)
    (R:RaySector hd c)(hx:R.x∈E)(hDis:Disjoint E R.reg):
    closure R.reg∩E={R.x}:=by
  ext z;constructor
  · rintro ⟨hz,hE⟩
    have h:z∈closure R.reg∩filledJuliaSet d c:=⟨hz,hEG hE⟩
    rw[R.closed_filled hc] at h
    exact h.elim (fun he=>False.elim (disjoint_left.1 hDis hE he.1)) id
  · intro hz
    have he:z=R.x:=mem_singleton_iff.1 hz;subst z
    have h:R.x∈closure R.reg∩filledJuliaSet d c:=(R.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
    exact ⟨h.1,hx⟩

/-- The full k-backward normalized bush has two distinct actual
marked attachment vertices separating the old β and ANY different
one-step preimage of β. No arbitrary extreme d-ary ends are equated. -/
theorem actual_thin_bush_distinct_beta_contacts {d q:ℕ}{hd:2≤d}{c a β x:ℂ}
    (hc:c∈multibrotSet d)(hReg:∀j:ℕ,(criticalIter d c)^[j] c≠a)
    (hq:0<q)(hper:ExactPeriodicPoint d c a 1)(hMu:cycleMultiplier d c a 1≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    {E:Set ℂ}(hE:IsCompact E)(hEc:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hEG:E⊆filledJuliaSet d c)(hEM:MapsTo (criticalIter d c) E E)(hcE:c∈E)
    (hAtt:AttachedMarked hd c a E)
    (hβG:β∈filledJuliaSet d c)(hβFix:criticalIter d c β=β)(hβE:β∉E)
    (hx:criticalIter d c x=β)(hβx:β≠x)(k:ℕ)(hk:0<k):
    let K:=((criticalIter d c)^[k])⁻¹'E
    IsCompact K∧IsConnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧K⊆filledJuliaSet d c∧AttachedMarked hd c a K∧
    ∃R S:RaySector hd c,R.x≠S.x∧β∈R.reg∧x∈S.reg∧R.x∈K∧S.x∈K∧
      Disjoint K R.reg∧Disjoint K S.reg∧closure R.reg∩K={R.x}∧closure S.reg∩K={S.x}:=by
  let f:=criticalIter d c
  let K:=f^[k] ⁻¹'E
  let P:=f^[k-1] ⁻¹'E
  have hAll:=actual_whole_backward_bush_attached hc hReg hq hper hMu hA hAP hE hEc hEf hEn hEG hEM hcE hAtt
  obtain ⟨hKc,hKp,hKf,hKn,hKG,_,hKA⟩:=hAll k
  obtain ⟨_,_,_,_,hPG,hPc,hPA⟩:=hAll (k-1)
  have hβP:β∉P:=fun h=>hβE ((Function.iterate_fixed hβFix (k-1)) ▸ h)
  have hEq:K=f⁻¹'P:=by change f^[k] ⁻¹'E=f⁻¹'(f^[k-1] ⁻¹'E);rw[←preimage_comp,←iterate_succ,show (k-1).succ=k by omega]
  obtain ⟨R,S,hNe,hR,hS,hβR,hxS,_,hRD,hSD⟩:=actual_two_inverse_outside_attachments hc hReg hPc hPG hPA
    ⟨hβG,hβP⟩ hβFix hx hβx
  have hRK:R.x∈K:=hEq.symm ▸ hR
  have hSK:S.x∈K:=hEq.symm ▸ hS
  have hRD':Disjoint K R.reg:=hEq.symm ▸ hRD
  have hSD':Disjoint K S.reg:=hEq.symm ▸ hSD
  exact ⟨hKc,hKp,hKf,hKn,hKG,hKA,R,S,hNe,hβR,hxS,hRK,hSK,hRD',hSD',
    actual_disjoint_sector_sole_contact hc hKG R hRK hRD',actual_disjoint_sector_sole_contact hc hKG S hSK hSD'⟩

end GeneralMultibrot.ActualDLNormalizedThinBush
