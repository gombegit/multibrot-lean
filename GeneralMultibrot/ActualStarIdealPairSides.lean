/-
Private general-degree Multibrot. Exact calibration of the two
ordinary boundary arcs of a genuine Δ_x disk crosscut against the
two physical old-ray sectors. The calibration uses a real local
Böttcher rectangle across an actual arm, not a presumed orientation.
-/
module
public import GeneralMultibrot.ActualStarPairCrosscut
public import GeneralMultibrot.CanonicalDiskMarkedCrosscut

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualStarPairCrosscut
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualStarIdealPairSides
set_option maxHeartbeats 2600000

/-- The actual simple old-star pair cut determines its two genuine
ideal circle arcs. All normalized approach limits from each true
physical ray sector lie on its corresponding arc. -/
theorem actual_old_pair_ideal_sides {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) {H A B:ℝ} (hH:0<H)
    (hAB:A<B) (hB1:B<A+1) (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    {D:Set ℂ} (hD:IsOpen D) {ψ:ℂ→ℂ} (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (hStar:star d hd c x∩{z|greenPotential d c z<H}⊆D)
    {q q':ℂ} (hq:‖q‖=1) (hq':‖q'‖=1) (hqq:q≠q')
    (γ:Path q q') (hγ:Injective γ) (hγB:∀t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1)
    (hγR:range γ∩ball (0:ℂ) 1=ψ '' (D∩(actualClosedRay hd c A x∪actualClosedRay hd c B x))) :
    ∃ α:Path q q',∃ β:Path q' q,
      Injective α∧Injective β∧range α∪range β=sphere (0:ℂ) 1∧range α∩range β={q,q'}∧
      closure (ψ '' (D∩inside hd c x A B))∩sphere (0:ℂ) 1⊆range α∧
      closure (ψ '' (D∩outside hd c x A B))∩sphere (0:ℂ) 1⊆range β := by
  classical
  let U:=inside hd c x A B
  let W:=outside hd c x A B
  let Q:=actualClosedRay hd c A x∪actualClosedRay hd c B x
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hU,hW,hUW,hCov,hAngU,hAngW⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hCov':U∪W=Qᶜ:=hCov
  have hUo:IsOpen U:=hU
  have hWo:IsOpen W:=hW
  obtain ⟨α,β,C,E,hα,hβ,hArcs,hArcInter,hCo,hEo,hCne,hEne,hCconn,hEconn,hCE,hCB,hEB,hCcomp,hEcomp,hCF,hEF,hAn,hBn⟩:=
    actual_disk_marked_crosscut_cells (mem_sphere_zero_iff_norm.2 hq) (mem_sphere_zero_iff_norm.2 hq') hqq γ hγ hγB
  let inv:=invFunOn ψ D
  obtain ⟨hInv,hInvd⟩:=CanonicalQuadCore.inv_holo hD hψ.differentiableOn hψ.bijOn.injOn
  have hψI:ψ '' D=ball (0:ℂ) 1:=hψ.bijOn.image_eq
  have hInvD(z:ℂ)(hz:z∈ball (0:ℂ) 1):inv z∈D∧ψ (inv z)=z:=hInv z (hψI.symm ▸ hz)
  have hSide {T:Set ℂ} (hT:T⊆ball (0:ℂ) 1\range γ) : inv '' T⊆U∪W:=by
    rintro z ⟨w,hw,rfl⟩
    have hIw:=hInvD w (hT hw).1
    rw [hCov']
    intro he
    have hγw:ψ (inv w)∈range γ:=(hγR.symm ▸ (show ψ (inv w)∈ψ '' (D∩Q) from ⟨inv w,⟨hIw.1,he⟩,rfl⟩)).1
    exact (hT hw).2 (hIw.2 ▸ hγw)
  have hSideChoice {T:Set ℂ}(hT:T⊆ball (0:ℂ) 1\range γ)(hTc:IsPreconnected T):inv '' T⊆U∨inv '' T⊆W:=
    (hTc.image inv (hInvd.continuousOn.mono fun _ hz=>hψI.symm ▸ (hT hz).1)).subset_or_subset hUo hWo hUW (hSide hT)
  -- A true local Böttcher rectangle meets both global sectors inside D.
  let t0:=H/2
  have ht0:0<t0:=half_pos hH
  let z0:=physicalStrip hd c (t0,A)
  have hz0R:z0∈actualClosedRay hd c A x:=⟨t0,ht0.le,by simp [z0,completedRay,extendLanding,ht0]⟩
  have hz0D:z0∈D:=hStar ⟨ray_sub_star hd hA hz0R,by
    change greenPotential d c z0<H
    rw [show greenPotential d c z0=t0 from physicalStrip_green hd hc ht0]
    exact half_lt_self hH⟩
  have hCont:ContinuousAt (physicalStrip hd c) (t0,A):=
    (continuousOn_physicalStrip hd hc).continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds ht0)
  obtain ⟨ε,hε,hεD⟩:=Metric.mem_nhds_iff.1 (hCont.tendsto (hD.mem_nhds hz0D))
  let δ:=min (ε/2) (min (t0/2) (min ((B-A)/2) ((A+1-B)/2)))
  have hδ:0<δ:=lt_min (half_pos hε) (lt_min (half_pos ht0) (lt_min (half_pos (sub_pos.2 hAB))
    (half_pos (sub_pos.2 hB1))))
  have hδε:δ<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hδt:δ<t0:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht0)
  have hδAB:A+δ<B:=by
    have e:δ≤(B-A)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hδBA:B<A-δ+1:=by
    have e:δ≤(A+1-B)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let T:=Ioo (t0-δ) (t0+δ) ×ˢ Ioo (A-δ) (A+δ)
  let P:=physicalStrip hd c '' T
  let Pplus:=physicalStrip hd c '' (Ioo (t0-δ) (t0+δ)×ˢIoo A (A+δ))
  let Pminus:=physicalStrip hd c '' (Ioo (t0-δ) (t0+δ)×ˢIoo (A-δ) A)
  have hTpos:∀v∈T,0<v.1:=fun _ hv=>(sub_pos.2 hδt).trans hv.1.1
  have hPD:P⊆D:=by
    rintro z ⟨⟨t,s⟩,hts,rfl⟩
    apply hεD
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨(abs_lt.2 ⟨by linarith [hts.1.1],by linarith [hts.1.2]⟩).trans hδε,
      (abs_lt.2 ⟨by linarith [hts.2.1],by linarith [hts.2.2]⟩).trans hδε⟩
  have hPopen:IsOpen P:=physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) hTpos
  have hP0:z0∈P:=⟨(t0,A),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hPlusP:Pplus⊆P:=by
    apply image_mono
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    exact ⟨ht,⟨by linarith [hs.1],hs.2⟩⟩
  have hMinusP:Pminus⊆P:=by
    apply image_mono
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    exact ⟨ht,⟨hs.1,by linarith [hs.2]⟩⟩
  have hPlusU:Pplus⊆U:=by
    rintro z ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩
    exact hAngU ⟨(t,s),⟨(sub_pos.2 hδt).trans ht.1,⟨hs.1,hs.2.trans hδAB⟩⟩,rfl⟩
  have hMinusW:Pminus⊆W:=by
    rintro z ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩
    have htp:0<t:=(sub_pos.2 hδt).trans ht.1
    have he:physicalStrip hd c (t,s)=physicalStrip hd c (t,s+1):=(physicalStrip_fibers hd hc htp htp).2 ⟨rfl,1,by simp⟩
    exact he.symm ▸ hAngW ⟨(t,s+1),⟨htp,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩,rfl⟩
  have hPlusConn:IsPreconnected Pplus:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ hz=>(sub_pos.2 hδt).trans hz.1.1)
  have hMinusConn:IsPreconnected Pminus:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ hz=>(sub_pos.2 hδt).trans hz.1.1)
  have hRectClass:{z|z∈P∧z∉Q}⊆Pplus∪Pminus:=by
    rintro z ⟨⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩,hNo⟩
    rcases lt_trichotomy s A with he|he|he
    · exact Or.inr ⟨(t,s),⟨ht,⟨hs.1,he⟩⟩,rfl⟩
    · subst s
      exact (hNo (Or.inl ⟨t,((sub_pos.2 hδt).trans ht.1).le,by simp [completedRay,extendLanding,(sub_pos.2 hδt).trans ht.1]⟩)).elim
    · exact Or.inl ⟨(t,s),⟨ht,⟨he,hs.2⟩⟩,rfl⟩
  have hψPopen:IsOpen (ψ '' P):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hPopen
    (hψ.differentiableOn.mono hPD) (hψ.bijOn.injOn.mono hPD)
  have hψz0:ψ z0∈range γ:=((hγR.symm ▸ (show ψ z0∈ψ '' (D∩Q) from ⟨z0,⟨hz0D,Or.inl hz0R⟩,rfl⟩))).1
  have hCz0:ψ z0∈frontier C:=hCF.symm ▸ (show ψ z0∈range γ∪range α from Or.inl hψz0)
  have hEz0:ψ z0∈frontier E:=hEF.symm ▸ (show ψ z0∈range γ∪range β from Or.inl hψz0)
  obtain ⟨zC,hzCP,hzC⟩:=mem_closure_iff_nhds.1 (frontier_subset_closure hCz0) _
    (hψPopen.mem_nhds ⟨z0,hP0,rfl⟩)
  obtain ⟨zE,hzEP,hzE⟩:=mem_closure_iff_nhds.1 (frontier_subset_closure hEz0) _
    (hψPopen.mem_nhds ⟨z0,hP0,rfl⟩)
  have hClass (T':Set ℂ) (hT':T'⊆ball (0:ℂ) 1\range γ) {z:ℂ}(hz:z∈T')(hzP:z∈ψ '' P):
      z∈ψ '' Pplus∨z∈ψ '' Pminus:=by
    obtain ⟨v,hv,he⟩:=hzP
    have hvNo:v∉Q:=fun hvQ=>(hT' hz).2 (he ▸ ((hγR.symm ▸ (show ψ v∈ψ '' (D∩Q) from ⟨v,⟨hPD hv,hvQ⟩,rfl⟩))).1)
    exact (hRectClass ⟨hv,hvNo⟩).elim (fun h=>Or.inl ⟨v,h,he⟩) (fun h=>Or.inr ⟨v,h,he⟩)
  have hInvPlus:∀z∈ψ '' Pplus,inv z∈U:=by
    rintro z ⟨w,hw,rfl⟩
    change invFunOn ψ D (ψ w)∈U
    rw [hψ.bijOn.injOn.leftInvOn_invFunOn (hPD (hPlusP hw))]
    exact hPlusU hw
  have hInvMinus:∀z∈ψ '' Pminus,inv z∈W:=by
    rintro z ⟨w,hw,rfl⟩
    change invFunOn ψ D (ψ w)∈W
    rw [hψ.bijOn.injOn.leftInvOn_invFunOn (hPD (hMinusP hw))]
    exact hMinusW hw
  have hPlusSafe:ψ '' Pplus⊆ball (0:ℂ) 1\range γ:=by
    rintro z ⟨v,hv,rfl⟩
    have hvD:=hPD (hPlusP hv)
    refine ⟨hψ.mapsTo hvD,?_⟩
    intro hγv
    obtain ⟨w,hw,he⟩:=hγR ▸ (show ψ v∈range γ∩ball (0:ℂ) 1 from ⟨hγv,hψ.mapsTo hvD⟩)
    have hEq:=hψ.bijOn.injOn hw.1 hvD he
    exact (show v∈Qᶜ from hCov' ▸ (show v∈U∪W from Or.inl (hPlusU hv))) (hEq ▸ hw.2)
  have hMinusSafe:ψ '' Pminus⊆ball (0:ℂ) 1\range γ:=by
    rintro z ⟨v,hv,rfl⟩
    have hvD:=hPD (hMinusP hv)
    refine ⟨hψ.mapsTo hvD,?_⟩
    intro hγv
    obtain ⟨w,hw,he⟩:=hγR ▸ (show ψ v∈range γ∩ball (0:ℂ) 1 from ⟨hγv,hψ.mapsTo hvD⟩)
    have hEq:=hψ.bijOn.injOn hw.1 hvD he
    exact (show v∈Qᶜ from hCov' ▸ (show v∈U∪W from Or.inr (hMinusW hv))) (hEq ▸ hw.2)
  have hForbiddenU:(inv '' C⊆U)→(inv '' E⊆U)→False:=by
    intro hC hE
    have hzCU:zC∈ψ '' Pplus:=(hClass C hCB hzC hzCP).resolve_right fun h=>disjoint_left.1 hUW (hC ⟨zC,hzC,rfl⟩) (hInvMinus _ h)
    have hzEU:zE∈ψ '' Pplus:=(hClass E hEB hzE hzEP).resolve_right fun h=>disjoint_left.1 hUW (hE ⟨zE,hzE,rfl⟩) (hInvMinus _ h)
    have hconn: IsPreconnected (ψ '' Pplus):=hPlusConn.image _ (hψ.differentiableOn.continuousOn.mono (hPlusP.trans hPD))
    have hsub:ψ '' Pplus⊆C:=(hCcomp zC hzC).symm ▸ hconn.subset_connectedComponentIn hzCU hPlusSafe
    exact disjoint_left.1 hCE (hsub hzEU) hzE
  have hForbiddenW:(inv '' C⊆W)→(inv '' E⊆W)→False:=by
    intro hC hE
    have hzCW:zC∈ψ '' Pminus:=(hClass C hCB hzC hzCP).resolve_left fun h=>disjoint_left.1 hUW (hInvPlus _ h) (hC ⟨zC,hzC,rfl⟩)
    have hzEW:zE∈ψ '' Pminus:=(hClass E hEB hzE hzEP).resolve_left fun h=>disjoint_left.1 hUW (hInvPlus _ h) (hE ⟨zE,hzE,rfl⟩)
    have hconn: IsPreconnected (ψ '' Pminus):=hMinusConn.image _ (hψ.differentiableOn.continuousOn.mono (hMinusP.trans hPD))
    have hsub:ψ '' Pminus⊆C:=(hCcomp zC hzC).symm ▸ hconn.subset_connectedComponentIn hzCW hMinusSafe
    exact disjoint_left.1 hCE (hsub hzEW) hzE
  have hOpp:(inv '' C⊆U∧inv '' E⊆W)∨(inv '' C⊆W∧inv '' E⊆U):=by
    rcases hSideChoice hCB hCconn with h|h <;> rcases hSideChoice hEB hEconn with h'|h'
    · exact (hForbiddenU h h').elim
    · exact Or.inl ⟨h,h'⟩
    · exact Or.inr ⟨h,h'⟩
    · exact (hForbiddenW h h').elim
  have hEndsA:({q,q'}:Set ℂ)⊆range α:=by
    rintro z (rfl|he)
    · exact ⟨0,α.source⟩
    · have e:z=q':=he;exact ⟨1,e.symm ▸ α.target⟩
  have hEndsB:({q,q'}:Set ℂ)⊆range β:=by
    rintro z (rfl|he)
    · exact ⟨1,β.target⟩
    · have e:z=q':=he;exact ⟨0,e.symm ▸ β.source⟩
  have hClosure {M L T F F':Set ℂ} (hM:Disjoint M L) (hInvT:inv '' T⊆L)
      (hUnion:F∪F'=sphere (0:ℂ) 1) (hEnd:({q,q'}:Set ℂ)⊆F)
      (hNear:∀z∈F'\{q,q'},∃ε>0,ball z ε∩ball (0:ℂ) 1⊆T):
      closure (ψ '' (D∩M))∩sphere (0:ℂ) 1⊆F:=by
    rintro z ⟨hz,hzS⟩
    by_contra hno
    have hzF':z∈F':=(hUnion.symm ▸ hzS : z∈F∪F').resolve_left hno
    obtain ⟨e,he,hN⟩:=hNear z ⟨hzF',fun h=>hno (hEnd h)⟩
    obtain ⟨w,hw,hwImg⟩:=mem_closure_iff_nhds.1 hz _ (ball_mem_nhds z he)
    obtain ⟨v,hv,heq⟩:=hwImg
    have hwB:w∈ball (0:ℂ) 1:=heq ▸ hψ.mapsTo hv.1
    have hL:inv w∈L:=hInvT ⟨w,hN ⟨hw,hwB⟩,rfl⟩
    have hV:inv w=v:=by rw [←heq];exact hψ.bijOn.injOn.leftInvOn_invFunOn hv.1
    exact disjoint_left.1 hM hv.2 (hV ▸ hL)
  rcases hOpp with ⟨hCU,hEW⟩|⟨hCW,hEU⟩
  · exact ⟨α,β,hα,hβ,hArcs,hArcInter,hClosure hUW hEW hArcs hEndsA hBn,
      hClosure hUW.symm hCU (union_comm _ _ ▸ hArcs) hEndsB hAn⟩
  · refine ⟨β.symm,α.symm,hβ.comp unitInterval.symm_bijective.injective,hα.comp unitInterval.symm_bijective.injective,?_,?_,?_,?_⟩
    · rw [Path.symm_range,Path.symm_range,union_comm,hArcs]
    · rw [Path.symm_range,Path.symm_range,inter_comm,hArcInter]
    · rw [Path.symm_range]
      exact hClosure hUW hCW (union_comm _ _ ▸ hArcs) hEndsB hAn
    · rw [Path.symm_range]
      exact hClosure hUW.symm hEU hArcs hEndsA hBn

end GeneralMultibrot.ActualStarIdealPairSides
