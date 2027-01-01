/- Initial actual physical rank/geometric pair, before any
periodic return descent. Choose a true outer Green cap mark
off the finite old rays and use the complete actual fixed
horizontal family to obtain an avoiding vertical. Replace
its middle in the literal open avoiding domain by a finite
old-cut path and remove loops. The rank and geometric
representatives are initially the same actual simple path.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALFixedFirstVertical
public import GeneralMultibrot.ActualALInitialFinitePointDetour
public import GeneralMultibrot.ActualALPeriodicPairState
public import GeneralMultibrot.CanonicalActualIntrinsicEndIndices

@[expose] public section
open Set Filter Topology Function Complex unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
noncomputable section
open GeneralMultibrot.ActualCharacteristicGapWidth (phaseAngle_ne_of_strict_turn)
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization (identityEndLift)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4800000

/-- Actual physical completed HP geodesic lower access to a
named inner end proves actual compact membership via its
true inverse ordinary coordinates. -/
theorem actual_AL_HP_end_completed_mem {ι:Type*}{Y K:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)
    {base:ι}{a b:ℝ}(m:HPOrdinaryPoint H base b)
    (hK:IsCompact K)(hN:N m.e=𝓝ˢ K)
    (ω:Path (a:ℂ) (b:ℂ))(hω:∀t∈Ioo (0:I) 1,ω t∈hpGeodesic a b)
    {p:ℂ}(hp:Tendsto (physicalHP (P base) (h base))
      (𝓝[hpGeodesic a b] (b:ℂ)) (𝓝 p)):
    p∈K:=by
  obtain ⟨_,h1⟩:=actual_AL_HP_path_end_filters ω hω
  have h1':Tendsto ω.extend (𝓝[<] (1:ℝ)) (𝓝[upperHP] (b:ℂ)):=
    h1.mono_right (nhdsWithin_mono _ fun _ hz=>hz.1)
  let ζ:=m.T'∘sl (h base)∘ω.extend
  have hζ:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝[S (h m.e)] (m.mark:ℂ)):=m.inverse_limit.comp h1'
  have hPhys:Tendsto (P m.e∘ζ) (𝓝[<] (1:ℝ)) (𝓝 p):=by
    refine (hp.comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change physicalHP (P base) (h base) (ω.extend t)=P m.e (m.T' (sl (h base) (ω.extend t)))
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (m.L.symm.c _ (sl_maps (H.pos _) (hω _ ht).1)).symm
  exact actual_completed_low_limit_mem_island hK (hN ▸ H.af m.e) (by simp) hζ hPhys

theorem actual_AL_initial_periodic_pair {d p q:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (hp:0<p)(hq:0<q){H:ℝ}(hH:0<H){L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hNum:∀i,0<G.targetNum i)
    (OB:OuterGreenMark hd c H (B.P none) (B.h none))
    {X:Set ℂ}(hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    (hXfill:X⊆filledJuliaSet d c)(hKX:∀i,Disjoint (actualFlower L i) X)
    (hCut:∀i,Disjoint (actualFlower L i) (oldCuts d hd c X))
    {bt:ℕ}(F:Finset (IntrinsicClass B.P B.h bt))
    (hEss:∀x∈F,InnerEssentialClass (optionMarkNum G.targetNum) (optionMarkList G.targetR) x)
    {Bad:Set ℂ}
    (Fix:FixedHorizontalFamily B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR)
      (option_marks_strict G.targetLt) (option_marks_turn G.targetPer) none F Bad):
    ∃j≤p*q,Nonempty (PeriodicPairState St B X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) j):=by
  classical
  let Y:=stageY L H
  have hY:IsOpen Y:=St.oldHoles.openDomain
  have hYB:IsBounded Y:=St.oldBound.subset diff_subset
  have hYH:Y⊆{z:ℂ|greenPotential d c z<H}:=diff_subset
  have hOldFin: (oldPhaseUnion hd c X).Finite:=oldPhaseUnion_finite hd hc hX hOld
  have hθ:∃θ∈Ioo (0:ℝ) 1,phaseAngle θ∉oldPhaseUnion hd c X:=by
    by_contra! hn
    have hF:=hOldFin.of_injOn (f:=phaseAngle) hn (by
      intro x hx y hy he
      rcases lt_trichotomy x y with h|h|h
      · exact False.elim (phaseAngle_ne_of_strict_turn h (by linarith[hx.1,hy.2]) he)
      · exact h
      · exact False.elim (phaseAngle_ne_of_strict_turn h (by linarith[hy.1,hx.2]) he.symm))
    exact (Set.Ioo_infinite (show (0:ℝ)<1 from zero_lt_one)) hF
  obtain ⟨θ,_,hθ⟩:=hθ
  let z:=physicalStrip hd c (H,θ)
  have hz:greenPotential d c z=H:=physicalStrip_green hd hc hH
  have hzCut:z∉oldCuts d hd c X:=fun he=>hθ ((actual_old_cut_phase_iff hd hc hH).1 he)
  obtain ⟨w,hw,hwLim⟩:=actual_AL_outer_physical_cap_mark hd hc hH OB hz
  let M:=hpEndOrdinaryPoint B.S (identityEndLift (B.P none) (B.h none)) w
  have hOuter:Tendsto (fun t:ℝ=>B.P M.e ((M.mark:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 z):=
    hw ▸ actual_AL_outer_mark_radial_landing hd hc hH OB w
  let i:Fin p:=⟨0,hp⟩
  let s:Fin (G.targetNum i):=⟨0,hNum i⟩
  obtain ⟨U,U',T⟩:=actual_AL_common_base_lift B.S none (some i)
  let V:LiftedHPSide B.S (actualIncreasingSidePartition (optionMarkNum G.targetNum)
      (optionMarkList G.targetR) (option_marks_strict G.targetLt) (option_marks_turn G.targetPer)) none:=
    ⟨some i,s,0,U,U',T⟩
  obtain ⟨p₀,hp₀,hpRad⟩:=V.picked_radial_landing_safe Fix.Q Fix.land
  have hInner:∀x:↥F,(Fix.J x).first.e≠none∧(Fix.J x).last.e≠none:=fun x=>
    actual_AL_intrinsic_pair_inner_names B.S (optionMarkNum G.targetNum) (optionMarkList G.targetR)
      (option_marks_strict G.targetLt) (option_marks_turn G.targetPer) none (Fix.J x) (hEss x.val x.property).1
  obtain ⟨u,v,x,hv,hNe,hxBad,hDis,hL,hR⟩:=actual_AL_fixed_first_vertical B.S
    (optionMarkNum G.targetNum) (optionMarkList G.targetR) (option_marks_strict G.targetLt) (option_marks_turn G.targetPer)
    none Fix hYB hInner St.oldHoles.end_point_disjoint M rfl (V.pickedPoint Fix.Q)
    (by change some i≠none; simp) hOuter hpRad hp₀
  obtain ⟨i',hi'⟩:=Option.ne_none_iff_exists'.mp hv
  obtain ⟨ω,hωI,hω,hωFull⟩:=actual_AL_oriented_HP_geodesic hNe
  obtain ⟨hω0,hω1⟩:=actual_AL_HP_path_end_filters ω hω
  have hxK:x∈actualFlower L i':=actual_AL_HP_end_completed_mem B.S v (St.oldCompact i') (by rw[hi'];rfl)
    ω hω hR
  let f:=physicalHP (B.P none) (B.h none)
  let ψ:=f∘ω.extend
  have hHP:MapsTo ω.extend (Ioo (0:ℝ) 1) upperHP:=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact (hω _ ht).1
  have hψ:ContinuousOn ψ (Ioo 0 1):=(physicalHP_cont B.S none).comp ω.continuous_extend.continuousOn hHP
  let γ₀:Path z x:=Path.ofContinuousOnIoo one_pos hψ (hL.comp hω0) (hR.comp hω1)
  have hγ₀:∀t∈Ioo (0:I) 1,γ₀ t=f (ω t):=by
    intro t ht
    simpa [γ₀,ψ,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.2] using
      Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos hψ (hL.comp hω0) (hR.comp hω1) ht
  have hγY:∀t∈Ioo (0:I) 1,γ₀ t∈Y:=fun t ht=>by
    rw [hγ₀ t ht];exact (B.S.af none).maps (sl_maps (B.S.pos _) (hω t ht).1)
  have hγD:∀t∈Ioo (0:I) 1,∀k:↥F,γ₀ t∉(Fix.C k).γ '' Ioo (0:I) 1:=by
    intro t ht k he
    exact disjoint_left.1 hDis (by rw [hγ₀ t ht];exact mem_image_of_mem _ (hω t ht))
      (mem_iUnion.2 ⟨k,(Fix.C k).fullPhys ▸ he⟩)
  have hEndOut:∀k:↥F,(Fix.C k).γ 0∉Y∧(Fix.C k).γ 1∉Y:=by
    intro k
    let C:=Fix.C k
    obtain ⟨i₀,hi₀⟩:=Option.ne_none_iff_exists'.mp (hInner k).1
    obtain ⟨i₁,hi₁⟩:=Option.ne_none_iff_exists'.mp (hInner k).2
    -- The actual fixed family was built by genuine radial landings:
    -- read compact membership directly from the stored inverse
    -- ordinary filters and the literal physical projected completion.
    have hLow:Fix.a k∈actualFlower L i₀:=by
      let ζ:=((Fix.J k).first.pickedPoint Fix.Q).T'∘sl (B.h none)∘C.ω.extend
      have hζ:=C.low₀
      have hP:Tendsto (B.P ((Fix.J k).first.pickedPoint Fix.Q).e∘ζ) (𝓝[>] (0:ℝ)) (𝓝 (Fix.a k)):=by
        refine (show Tendsto C.γ.extend (𝓝[>] (0:ℝ)) (𝓝 (Fix.a k)) from by
          simpa [Path.extend_zero] using C.γ.continuous_extend.continuousAt.tendsto.mono_left
            (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,C.literal _ ht]
        change f (C.ω ⟨t,ht.1.le,ht.2.le⟩)=_ 
        dsimp[ζ]
        rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
        exact (((Fix.J k).first.pickedPoint Fix.Q).L.symm.c _ (sl_maps (B.S.pos _) (C.inHP _ ht).1)).symm
      exact actual_completed_low_limit_mem_island (St.oldCompact i₀) (show AF Y (𝓝ˢ (actualFlower L i₀)) (B.P (Fix.J k).first.e) (B.h (Fix.J k).first.e) from by rw[hi₀]; exact B.S.af (some i₀)) (by simp) hζ hP
    have hHigh:Fix.c k∈actualFlower L i₁:=by
      let ζ:=((Fix.J k).last.pickedPoint Fix.Q).T'∘sl (B.h none)∘C.ω.extend
      have hζ:=C.low₁
      have hP:Tendsto (B.P ((Fix.J k).last.pickedPoint Fix.Q).e∘ζ) (𝓝[<] (1:ℝ)) (𝓝 (Fix.c k)):=by
        refine (show Tendsto C.γ.extend (𝓝[<] (1:ℝ)) (𝓝 (Fix.c k)) from by
          simpa [Path.extend_one] using C.γ.continuous_extend.continuousAt.tendsto.mono_left
            (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
        rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,C.literal _ ht]
        change f (C.ω ⟨t,ht.1.le,ht.2.le⟩)=_
        dsimp[ζ]
        rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
        exact (((Fix.J k).last.pickedPoint Fix.Q).L.symm.c _ (sl_maps (B.S.pos _) (C.inHP _ ht).1)).symm
      exact actual_completed_low_limit_mem_island (St.oldCompact i₁) (show AF Y (𝓝ˢ (actualFlower L i₁)) (B.P (Fix.J k).last.e) (B.h (Fix.J k).last.e) from by rw[hi₁]; exact B.S.af (some i₁)) (by simp) hζ hP
    exact ⟨fun he=>he.2 (mem_iUnion.2 ⟨i₀,C.γ.source.symm ▸ hLow⟩),
      fun he=>he.2 (mem_iUnion.2 ⟨i₁,C.γ.target.symm ▸ hHigh⟩)⟩
  let D:=Y \ ⋃k:↥F,range (Fix.C k).γ
  have hDo:IsOpen D:=hY.sdiff (isCompact_iUnion (fun k:↥F=>isCompact_range (Fix.C k).γ.continuous)).isClosed
  have hγDo:∀t∈Ioo (0:I) 1,γ₀.symm t∈D:=by
    intro t ht
    let s:=unitInterval.symm t
    have hs:s∈Ioo (0:I) 1:=by change 0<1-(t:ℝ)∧1-(t:ℝ)<1;exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    refine ⟨hγY s hs,?_⟩
    intro he
    obtain ⟨k,t',heq⟩:=mem_iUnion.mp he
    by_cases h:t'=0
    · exact (hEndOut k).1 (by rw [←h,heq];exact hγY s hs)
    · by_cases h':t'=1
      · exact (hEndOut k).2 (by rw [←h',heq];exact hγY s hs)
      · exact hγD s hs k ⟨t',⟨lt_of_le_of_ne t'.2.1 (Ne.symm h),lt_of_le_of_ne t'.2.2 h'⟩,heq⟩
  have hxCut:x∉oldCuts d hd c X:=fun he=>disjoint_left.1 (hCut i') hxK he
  have hxz:x≠z:=fun he=>hH.ne' (hz.symm.trans (he ▸ greenPotential_zero_of_mem_filled hd (St.oldGlobal i' hxK)))
  have hxX:x∉X:=fun h=>disjoint_left.1 (hKX i') hxK h
  have hzX:z∉X:=fun h=>hH.ne' (hz.symm.trans (greenPotential_zero_of_mem_filled hd (hXfill h)))
  obtain ⟨γ₁,_,hγ₁⟩:=actual_AL_finite_point_detour hDo hX γ₀.symm hxz hxX hzX hγDo
  obtain ⟨γ,hγI,hγD',C,hC⟩:=actual_AL_simple_finite_cut_path hd hc hX hOld
    (hDo.sdiff hX.isClosed) disjoint_sdiff_left γ₁ hxz hγ₁ hxCut hzCut
  have hγD:∀t∈Ioo (0:I) 1,γ t∈D:=fun t ht=>(hγD' t ht).1
  obtain ⟨_,_,_,_,_,α,hα0,hαP,_,_⟩:=actual_AL_completed_physical_vertical hd hc hH hY
    (fun t ht he=>ht.2 (mem_iUnion.2 ⟨i',he⟩)) hYH (St.oldCompact i') B.S (by simp:some i'≠none)
    (B.ext i') (B.refl i') OB γ hxK hz (fun t ht=>(hγD t ht).1)
  obtain ⟨j,hj⟩:=mem_iUnion.mp hxK
  let n:=j.val*p+i'.val+1
  have hn:n≤p*q:=by dsimp[n];have hj:=j.isLt;have hi:=i'.isLt;nlinarith
  let P:PeriodicPairState St B X Bad (fun k:↥F=>(Fix.C k).γ.toContinuousMap) n:=
    ⟨i',x,z,γ,γ,α,α,rfl,rfl,fun t ht=>(hαP t ht).symm,fun t ht=>(hαP t ht).symm,
      hj,hxK,hxBad,hxCut,hz,hzCut,hγI,fun k=>disjoint_left.2 (by
        rintro v ⟨t,ht,rfl⟩ ⟨r,hr,he⟩
        exact (hγD t ht).2 (mem_iUnion.2 ⟨k,r,he⟩)),C,hC⟩
  exact ⟨n,hn,⟨P⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
