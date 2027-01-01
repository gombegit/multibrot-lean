/-
Exact actual attaching-sector property under one polynomial inverse
component. The critical and noncritical cases are separated; in
the latter a whole true inverse branch of the c-free complementary
sector is chosen at the actual component's prevertex.
All output vertices retain the actual eventual divider identity.
-/
module
public import GeneralMultibrot.ActualDLFinitePetalUnion
public import GeneralMultibrot.ActualDLAttachedPetalSectors
public import GeneralMultibrot.ActualInverseSectorEveryVertex
public import GeneralMultibrot.ActualFineIslandLocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFinitePetalUnion
open GeneralMultibrot.ActualDLDisjointAttachmentSectors GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualDLSectorPullbacks GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.ActualInverseSectorExact GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualAdjacentStarCellRefinement
namespace GeneralMultibrot.ActualDLPreimageAttachment
set_option maxHeartbeats 2100000

def AttachedMarked {d:ℕ}(hd:2≤d)(c a:ℂ)(E:Set ℂ):Prop:=
  ∀z∈filledJuliaSet d c\E,∃R:RaySector hd c,R.x∈E∧
    (∃m:ℕ,(criticalIter d c)^[m] R.x=a)∧
    z∈R.reg∧Disjoint E R.reg∧closure R.reg∩E={R.x}

def AttachedMarkedAdjacent {d:ℕ}(hd:2≤d)(c a:ℂ)(E:Set ℂ):Prop:=
  ∀z∈filledJuliaSet d c\E,∃R:RaySector hd c,R.x∈E∧
    (∃m:ℕ,(criticalIter d c)^[m] R.x=a)∧
    NextGap (landingAngles d hd c R.x) R.A R.B∧z∈R.reg∧Disjoint E R.reg

/-- The actual base little value petal has an attaching sector at
a genuine eventual divider, not merely an unspecified boundary point. -/
theorem actual_base_marked_attachment {d n:ℕ}{hd:2≤d}{c a:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:ActualDLStageGeometry.Level (n:=n) hd c a A B K):
    AttachedMarked hd c a K:=by
  intro z hz
  obtain ⟨x,hx,hm,P,Q,hPQ,hQ1,hP,hQ,hzS,hDis,hClose⟩:=
    ActualDLAttachedPetalSectors.actual_value_petal_attaching_sectors hc G z hz
  exact ⟨⟨x,P,Q,hPQ,hQ1,hP,hQ⟩,hx,hm,hzS,hDis,hClose⟩

/-- Exact one-step physical inverse components preserve eventual-
marked attaching sectors, once the target sectors are chosen
consecutive. No assumption of all inverse branches being one
component is made in the noncritical case. -/
theorem actual_one_step_component_marked_attachment {d:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d)(hReg:∀r:ℕ,(criticalIter d c)^[r] c≠a)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsConnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKG:K⊆filledJuliaSet d c)(hAtt:AttachedMarkedAdjacent hd c a K)
    {v:ℂ}(hv:criticalIter d c v∈K):
    AttachedMarked hd c a (connectedComponentIn ((criticalIter d c)⁻¹'K) v):=by
  let f:=criticalIter d c
  let E:=connectedComponentIn (f⁻¹'K) v
  change ∀r:ℕ,f^[r] c≠a at hReg
  have hEF:MapsTo f E K:=fun z hz=>(show z∈f⁻¹'K from connectedComponentIn_subset _ _ hz)
  have hEG:E⊆filledJuliaSet d c:=by
    intro z hz
    have hh:f z∈filledJuliaSet d c:=hKG (hEF hz)
    change z∈f⁻¹'filledJuliaSet d c at hh
    rwa[preimage_filledJuliaSet hd] at hh
  have hFinish(R:RaySector hd c)(hx:R.x∈E)(hDis:Disjoint E R.reg):
      closure R.reg∩E={R.x}:=by
    ext w;constructor
    · rintro ⟨hw,hwE⟩
      have he:w∈closure R.reg∩filledJuliaSet d c:=⟨hw,hEG hwE⟩
      rw[R.closed_filled hc] at he
      exact he.elim (fun h=>(disjoint_left.1 hDis hwE h.1).elim) id
    · intro h;have he:w=R.x:=mem_singleton_iff.1 h;subst w
      have hcl:R.x∈closure R.reg∩filledJuliaSet d c:=(R.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
      exact ⟨hcl.1,hx⟩
  have hShape:=actual_one_step_fine_island_shape hd c hK hKc hKf hKn hv
  intro z hz
  change z∈filledJuliaSet d c\E at hz
  have hzF:f z∈filledJuliaSet d c:=by
    have hh:=hz.1
    rwa[←preimage_filledJuliaSet hd] at hh
  by_cases hcK:c∈K
  · have hE:E=f⁻¹'K:=hShape.1 hcK
    have hzNo:f z∉K:=fun h=>hz.2 (hE.symm ▸ (show z∈f⁻¹'K from h))
    obtain ⟨R,hx,⟨m,hm⟩,hGap,hzR,hDis⟩:=hAtt (f z) ⟨hzF,hzNo⟩
    have hcR:c∉R.reg:=fun h=>disjoint_left.1 hDis hcK h
    have hxc:R.x≠c:=fun h=>hReg m ((congrArg (f^[m]) h.symm).trans hm)
    obtain ⟨w,j,hw,hL,hR,hzU,hBij⟩:=actual_sector_pullback_at_point hd hc R.AB R.B1 R.Al R.Bl hxc hcR hzR
    change f w=R.x at hw
    let P:ℝ:=(R.A+(j:ℝ))/d
    let Q:ℝ:=(R.B+(j:ℝ))/d
    have hdR:0<(d:ℝ):=by positivity
    have hPQ:P<Q:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith[R.AB])
    have hQ1:Q<P+1:=by
      have he:Q-P=(R.B-R.A)/(d:ℝ):=by dsimp[P,Q];ring
      have h1:(R.B-R.A)/(d:ℝ)<1:=(div_lt_one hdR).2 (by
        have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
        linarith[R.B1])
      linarith
    let S:RaySector hd c:=⟨w,P,Q,hPQ,hQ1,hL,hR⟩
    have hxE:w∈E:=by rw[hE]; change f w∈K; rw[hw];exact hx
    have hSD:Disjoint E S.reg:=disjoint_left.2 (fun u hu huS=>disjoint_left.1 hDis (hEF hu) (hBij.mapsTo huS))
    have hMark:f^[m+1] w=a:=by rw[iterate_succ_apply,hw];exact hm
    exact ⟨S,hxE,⟨m+1,hMark⟩,hzU,hSD,hFinish S hxE hSD⟩
  · have hBijE:BijOn f E K:=hShape.2 hcK
    have hcF:c∈filledJuliaSet d c:=by
      have h0:(0:ℂ)∈filledJuliaSet d c:=(mem_multibrotSet_iff_zero_mem_filled d c).1 hc
      have hf0:f 0∈filledJuliaSet d c:=by
        change (0:ℂ)∈f⁻¹'filledJuliaSet d c
        rw[preimage_filledJuliaSet hd];exact h0
      rwa[show f 0=c from PolynomialCovering.criticalIter_zero (by omega:0<d) c] at hf0
    obtain ⟨R,hx,⟨m,hm⟩,hGap,hcR,hDis⟩:=hAtt c ⟨hcF,hcK⟩
    let V:=R.opp
    have hKV:K⊆closure V.reg:=by
      intro z hz
      by_contra h
      have hInv:R.reg=(closure V.reg)ᶜ:=by
        change inside hd c R.x R.A R.B=(closure (inside hd c R.x R.B (R.A+1)))ᶜ
        exact (show inside hd c R.x (R.A+1) (R.B+1)=inside hd c R.x R.A R.B from
          by
            change ActualCFreeGapPullback.gapSector hd c R.x (R.A+1) (R.B+1)=ActualCFreeGapPullback.gapSector hd c R.x R.A R.B
            simpa only[Int.cast_one] using ActualFixedSectorComplements.gapSector_int_shift hd c R.x R.A R.B 1).symm.trans
          (opposite_sector_compl_closure hd hc V.AB V.B1 V.Al V.Bl)
      exact disjoint_left.1 hDis hz (hInv.symm ▸ h)
    have hcV:c∉V.reg:=fun h=>(V.opp_eq hc ▸ (show c∈V.opp.reg from by
      change c∈inside hd c R.x (R.A+1) (R.B+1)
      rw[show inside hd c R.x (R.A+1) (R.B+1)=R.reg from
        by
            change ActualCFreeGapPullback.gapSector hd c R.x (R.A+1) (R.B+1)=ActualCFreeGapPullback.gapSector hd c R.x R.A R.B
            simpa only[Int.cast_one] using ActualFixedSectorComplements.gapSector_int_shift hd c R.x R.A R.B 1]
      exact hcR)) (subset_closure h)
    have hxc:R.x≠c:=fun h=>hReg m ((congrArg (f^[m]) h.symm).trans hm)
    obtain ⟨x,hxE,hfx⟩:=hBijE.surjOn hx
    change f x=R.x at hfx
    obtain ⟨j,g,hg,hgInv,hL,hR,hImg,hBij⟩:=actual_inverse_sector_every_vertex hd hc V.AB V.B1 V.Al V.Bl hxc hfx hcV
    let P:ℝ:=(V.A+(j:ℝ))/d
    let Q:ℝ:=(V.B+(j:ℝ))/d
    have hdR:0<(d:ℝ):=by positivity
    have hPQ:P<Q:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith[V.AB])
    have hQ1:Q<P+1:=by
      have he:Q-P=(V.B-V.A)/(d:ℝ):=by dsimp[P,Q];ring
      have h1:(V.B-V.A)/(d:ℝ)<1:=(div_lt_one hdR).2 (by
        have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
        linarith[V.B1])
      linarith
    let W:RaySector hd c:=⟨x,P,Q,hPQ,hQ1,hL,hR⟩
    let T:=closure V.reg∩filledJuliaSet d c
    let U:=closure W.reg∩filledJuliaSet d c
    have hKT:K⊆T:=fun z hz=>⟨hKV hz,hKG hz⟩
    obtain ⟨H,hH,hHU,hHx,hInv,hBack⟩:=actual_closed_filled_inverse_branch hd hc V.AB V.B1 V.Al V.Bl
      hPQ hQ1 hL hR hfx hBij
    change ∀z∈T,f (H z)=z at hInv
    change ∀z∈U,H (f z)=z at hBack
    have hS1:H ''K⊆E:=by
      have hSet:IsPreconnected (H ''K):=hKc.isPreconnected.image _ (hH.mono hKT)
      have hxH:x∈H ''K:=⟨R.x,hx,hHx⟩
      have hVx:H ''K⊆f⁻¹'K:=by rintro _ ⟨w,hw,rfl⟩;change f (H w)∈K;rw[hInv _ (hKT hw)];exact hw
      have hEq:E=connectedComponentIn (f⁻¹'K) x:=connectedComponentIn_eq hxE
      rw[hEq];exact hSet.subset_connectedComponentIn hxH hVx
    have hEeq:E=H ''K:=subset_antisymm (fun z hz=>by
      have hzK:f z∈K:=hEF hz
      have hHz:H (f z)∈E:=hS1 (mem_image_of_mem _ hzK)
      have he:f (H (f z))=f z:=hInv _ (hKT hzK)
      exact (hBijE.injOn hHz hz he) ▸ mem_image_of_mem _ hzK) hS1
    have hEU:E⊆U:=by rw[hEeq];exact image_subset_iff.2 (hHU.mapsTo.comp hKT)
    have hxMark:f^[m+1] x=a:=by rw[iterate_succ_apply,hfx];exact hm
    by_cases hzU:z∈U
    · have hzW:z∈W.reg:=by
        have he:U=(W.reg∩filledJuliaSet d c)∪{x}:=W.closed_filled hc
        exact (he ▸ hzU).elim (fun h=>h.1) (fun h=>(hz.2 ((mem_singleton_iff.1 h).symm ▸ hxE)).elim)
      have hzNo:f z∉K:=by
        intro hzK
        have hH:H (f z)∈H ''K:=mem_image_of_mem _ hzK
        have hzH:z∈H ''K:=(hBack z hzU) ▸ hH
        exact hz.2 (hEeq.symm ▸ hzH)
      obtain ⟨S,hy,⟨l,hl⟩,hGapS,hzS,hDS⟩:=hAtt (f z) ⟨hzF,hzNo⟩
      have hzV:f z∈V.reg:=hBij.mapsTo hzW
      have hSV:S.reg⊆V.reg:=by
        by_cases he:S.x=R.x
        · have hG:NextGap (landingAngles d hd c R.x) S.A S.B:=he ▸ hGapS
          have hphase:phaseAngle R.A≠phaseAngle S.A:=by
            intro h
            have hEq:=actual_adjacent_sector_eq_of_left_phase_eq hd hGap hG h
            have h':f z∈R.reg:=by
              change f z∈connectedComponentIn (actualClosedRay hd c R.A R.x∪actualClosedRay hd c R.B R.x)ᶜ (physicalStrip hd c (1,(R.A+R.B)/2))
              rw[hEq]
              change f z∈connectedComponentIn (actualClosedRay hd c S.A S.x∪actualClosedRay hd c S.B S.x)ᶜ (physicalStrip hd c (1,(S.A+S.B)/2)) at hzS
              rwa[he] at hzS
            exact (R.opp_eq hc ▸ hzV) (subset_closure h')
          have hSub:=other_adjacent_gap_in_opposite_side hd hc hGap R.B1 hG S.B1 hphase
          have hVE:V.reg=outside hd c R.x R.A R.B:=opposite_sector_eq hd c R.x R.A R.B
          rw[hVE]
          change inside hd c S.x S.A S.B⊆outside hd c R.x R.A R.B
          rw[he];exact hSub
        · have hYV:S.x∈V.reg:=by
            have hCl: S.x∈closure V.reg∩filledJuliaSet d c:=⟨hKV hy,hKG hy⟩
            exact (V.closed_filled hc ▸ hCl).elim (fun h=>h.1) (fun h=>(he (mem_singleton_iff.1 h)).elim)
          exact actual_nested_characteristic_sectors hd hc V.AB V.B1 S.AB S.B1 V.Al V.Bl S.Al S.Bl
            hYV (fun h=>disjoint_left.1 hDS hx h)
      have hcS:c∉S.reg:=fun h=>hcV (hSV h)
      have hyc:S.x≠c:=fun h=>hReg l ((congrArg (f^[l]) h.symm).trans hl)
      obtain ⟨u,k,hu,hA,hB,hImgU,hBijU⟩:=actual_inverse_sector_of_branch hd hc S.AB S.B1 S.Al S.Bl hyc
        (g:=g) hcS (hg.mono hSV) (fun z hz=>hgInv _ (hSV hz))
      change f u=S.x at hu
      let A:ℝ:=(S.A+(k:ℝ))/d
      let B:ℝ:=(S.B+(k:ℝ))/d
      have hAB:A<B:=(div_lt_div_iff_of_pos_right hdR).2 (by linarith[S.AB])
      have hB1:B<A+1:=by
        have he:B-A=(S.B-S.A)/(d:ℝ):=by dsimp[A,B];ring
        have h1:(S.B-S.A)/(d:ℝ)<1:=(div_lt_one hdR).2 (by
          have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
          linarith[S.B1])
        linarith
      let Y:RaySector hd c:=⟨u,A,B,hAB,hB1,hA,hB⟩
      have hYW:Y.reg⊆W.reg:=by rw[show Y.reg=g ''S.reg from hImgU,show W.reg=g ''V.reg from hImg];exact image_mono hSV
      have hzY:z∈Y.reg:=by
        rw[show Y.reg=g ''S.reg from hImgU]
        have hG:g (f z)∈W.reg:=by rw[show W.reg=g ''V.reg from hImg];exact mem_image_of_mem _ hzV
        exact ⟨f z,hzS,hBij.injOn hG hzW (hgInv _ hzV)⟩
      have huW:u∈U:=by
        have hCl:u∈closure Y.reg∩filledJuliaSet d c:=(Y.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
        exact ⟨closure_mono hYW hCl.1,hCl.2⟩
      have huE:u∈E:=by
        rw[hEeq]
        exact ⟨S.x,hy,by rw[←hu,hBack u huW]⟩
      have hD:Disjoint E Y.reg:=disjoint_left.2 (fun w hw hwY=>disjoint_left.1 hDS (hEF hw) (hBijU.mapsTo hwY))
      have hM:f^[l+1] u=a:=by rw[iterate_succ_apply,hu,hl]
      exact ⟨Y,huE,⟨l+1,hM⟩,hzY,hD,hFinish Y huE hD⟩
    · have hzO:z∈W.opp.reg:=W.opp_eq hc |>.symm ▸ (fun h=>hzU ⟨h,hz.1⟩)
      have hO:Disjoint E W.opp.reg:=disjoint_left.2 (fun w hw hwO=>(W.opp_eq hc ▸ hwO) (hEU hw).1)
      exact ⟨W.opp,hxE,⟨m+1,hxMark⟩,hzO,hO,hFinish W.opp hxE hO⟩

end GeneralMultibrot.ActualDLPreimageAttachment
