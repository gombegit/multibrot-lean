/-
Actual free ordinary petal sides in the pruned physical full tree.
Only the d true strip boundary marks can receive other tree material;
each has a unique ordinary limiting direction from its own excluded
sector. No continuous exterior map on the whole petal is assumed.
-/
module
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.CanonicalAccessZeroSide
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.ActualCharacteristicPath
public import GeneralMultibrot.ActualSectorJordanApproach
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualInverseSectorEveryVertex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualInverseSectorEveryVertex
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualCharacteristicPath GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualDLFreeSideCollar
set_option maxHeartbeats 2000000

/-- The d genuine excluded sectors of a true marked strip have
exactly one ordinary circular attachment each, and they exhaust
all other material of a pruned tree. Compact ordinary arcs off
these d marks have positive-width collars entirely free of the
tree, not only a selected representative ray. -/
theorem actual_tree_free_ordinary_sides {d m:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}{K W T:Set ℂ}
    (M:MarkedStrip hd c m y A B 1 K W)
    (hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    (hTG:T⊆filledJuliaSet d c)(hTW:T∩W⊆K)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ):
    ∃ p:Fin d→ℂ,Injective p∧(∀j:Fin d,‖p j‖=1)∧
      (∀j:Fin d,Tendsto (θ∘completedRay hd c (M.L j) (M.x j)) (𝓝[>] 0) (𝓝 (p j))∧
        Tendsto (θ∘completedRay hd c (M.R j) (M.x j)) (𝓝[>] 0) (𝓝 (p j)))∧
      (∀w∈closure (θ '' (T\K)),‖w‖=1→w∈range p)∧
      (∀D:Set ℂ,IsCompact D→D⊆{w | ‖w‖=1}→Disjoint D (range p)→
        ∃ε>0,thickening ε D⊆(closure (θ '' (T\K)))ᶜ):=by
  classical
  let G:Fin d→Set ℂ:=fun j=>outside hd c (M.x j) (M.L j) (M.R j)
  let O:Fin d→Set ℂ:=fun j=>inside hd c (M.x j) (M.L j) (M.R j)
  let C:Fin d→Set ℂ:=fun j=>cut hd c (M.x j) (M.L j) (M.R j)
  let Cap: Set ℂ:={z|greenPotential d c z<1}
  let Bads:Fin d→Set ℂ:=fun j=>G j∩Cap
  have hCapOpen:IsOpen Cap:=isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hCapK:filledJuliaSet d c⊆Cap:=by
    intro z hz
    change greenPotential d c z<1
    rw[greenPotential_zero_of_mem_filled hd hz]
    norm_num
  have hCapBound:Bornology.IsBounded Cap:=(isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc).isBounded.subset
    (fun z hz=>⟨greenPotential_nonneg d hd c z,(show greenPotential d c z<1 from hz).le⟩)
  have hxK(j:Fin d):M.x j∈K:=by
    have h:M.x j∈range M.x:=mem_range_self j
    rw[M.filled_fiber] at h
    exact h.1
  have hL(j:Fin d):Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
  have hR(j:Fin d):Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
  have hLines(j:Fin d):=actual_closed_pair_line hd hc (hL j) (hR j)
  have hTwo(j:Fin d):=dynamical_ray_pair_two_components hd hc (M.pair_gap j).1.2.2.1 (M.pair_gap j).2 (hL j) (hR j)
  have hxC(j:Fin d):M.x j∈C j:=Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩
  have hBK(j:Fin d):Bads j⊆Kᶜ:=by
    intro z hz hzK
    by_cases he:z=M.x j
    · exact connectedComponentIn_subset _ _ hz.1 (he.symm ▸ hxC j)
    · exact disjoint_left.1 (hTwo j).2.2.1 (M.puncture_inward j ⟨hzK,he⟩) hz.1
  have hContact(j:Fin d):∀z∈closure (Bads j),z∈K→z=M.x j:=by
    intro z hz hzK
    by_contra he
    have hzO:=M.puncture_inward j ⟨hzK,he⟩
    have hcl:=closure_mono (inter_subset_left:G j∩Cap⊆G j) hz
    obtain ⟨w,hw,hw'⟩:=mem_closure_iff.1 hcl _ (hTwo j).1 hzO
    exact disjoint_left.1 (hTwo j).2.2.1 hw hw'
  have hA1(j:Fin d):M.L j+1∈landingAngles d hd c (M.x j):=by simpa using landingAngles_add_int (M.pair_gap j).1.1 1
  have hA1L(j:Fin d):Tendsto (fun t=>physicalStrip hd c (t,M.L j+1)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact hA1 j
  have hOpp(j:Fin d):G j=inside hd c (M.x j) (M.R j) (M.L j+1):=
    (opposite_sector_eq hd c _ _ _).symm
  have hxCl(j:Fin d):M.x j∈closure (Bads j):=by
    have hh:M.x j∈closure (G j):=by
      rw[hOpp]
      exact pair_landing_in_sector_closure hd hc (M.pair_gap j).2
        (by linarith[(M.pair_gap j).1.2.2.1]) (M.pair_gap j).1.2.1 (hA1 j)
    apply _root_.mem_closure_iff.2
    intro U hU hUx
    obtain ⟨z,hz,hz'⟩:=_root_.mem_closure_iff.1 hh (U∩Cap) (hU.inter hCapOpen) ⟨hUx,hCapK (hKG (hxK j))⟩
    exact ⟨z,hz.1,⟨hz',hz.2⟩⟩
  have hApproach(j:Fin d):TauCeti.IsPreconnectedApproachAt (Bads j) (M.x j):=by
    have hh:TauCeti.IsPreconnectedApproachAt (G j) (M.x j):=by
      rw[hOpp]
      exact actual_sector_isPreconnectedApproachAt hd hc (M.pair_gap j).2
        (by linarith[(M.pair_gap j).1.2.2.1]) (hR j) (hA1L j)
    rw[TauCeti.isPreconnectedApproachAt_def] at hh ⊢
    intro s hs
    have hCapN:Cap∈𝓝 (M.x j):=hCapOpen.mem_nhds (hCapK (hKG (hxK j)))
    obtain ⟨u,hu,hus,huPre⟩:=hh _ (inter_mem hs hCapN)
    refine ⟨u,hu,hus.trans inter_subset_left,?_⟩
    have he:Bads j∩u=G j∩u:=by
      ext z;constructor
      · rintro ⟨hz,hu'⟩;exact ⟨hz.1,hu'⟩
      · rintro ⟨hz,hu'⟩;exact ⟨⟨hz,(hus hu').2⟩,hu'⟩
    rw[he];exact huPre
  have hMark:∀j:Fin d,∃p:ℂ,‖p‖=1∧∀w∈closure (θ '' Bads j),‖w‖=1→w=p:=by
    intro j
    obtain ⟨p,hp,_,hAll⟩:=actual_bounded_sector_one_circular_attachment E hK (hxK j)
      (hCapBound.subset inter_subset_right) (hBK j) (hxCl j) (hContact j) (hApproach j)
    exact ⟨p,hp,hAll⟩
  choose p hp hMark using hMark
  have hRayOut(j:Fin d)(s:ℝ)(hs:Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 (M.x j))):
      ∀t∈Ioc (0:ℝ) 1,completedRay hd c s (M.x j) t∈Kᶜ:=by
    intro t ht he
    have hG:=greenPotential_zero_of_mem_filled hd (hKG he)
    rw[completedRay_green hd hc hs t ht.1.le] at hG
    exact ht.1.ne' hG
  have hBdry(j:Fin d):∀t∈Ioo (0:ℝ) 1,
      physicalStrip hd c (t,M.L j)∈closure (Bads j)∧physicalStrip hd c (t,M.R j)∈closure (Bads j):=by
    intro t ht
    have h:=actual_raw_sector_boundary_closure hd hc (M.pair_gap j).2
      (by linarith[(M.pair_gap j).1.2.2.1]) one_pos (hR j) (hA1L j)
    have he:Bads j=sectorBelow hd c (M.R j) (M.L j+1) 1 (M.x j):=by
      change G j∩Cap=inside hd c (M.x j) (M.R j) (M.L j+1)∩Cap
      rw[hOpp j]
    have hTurn:physicalStrip hd c (t,M.L j+1)=physicalStrip hd c (t,M.L j):=by
      simpa only [Int.cast_one] using physical_turn hd c t (M.L j) (1:ℤ)
    rw[he]
    exact ⟨hTurn ▸ h.2.2 t ht,h.2.1 t ht⟩
  have hRayLimit(j:Fin d)(s:ℝ)(hs:Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 (M.x j)))
      (hBound:∀ t∈Ioo (0:ℝ) 1,physicalStrip hd c (t,s)∈closure (Bads j)):
      Tendsto (θ∘completedRay hd c s (M.x j)) (𝓝[>] 0) (𝓝 (p j)):=by
    obtain ⟨q,hq,hLim,_⟩:=actual_landed_arc_direction E hK (completedRay_continuous hd hc hs)
      (by simpa[completedRay,extendLanding] using hxK j) (hRayOut j s hs)
    have hEv:∀ᶠ t in 𝓝[>] (0:ℝ), (θ∘completedRay hd c s (M.x j)) t∈closure (θ '' Bads j):=by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num:0<(1:ℝ))] with t ht
      have hz:completedRay hd c s (M.x j) t∈Kᶜ:=hRayOut j s hs t ⟨ht.1,ht.2.le⟩
      have hCl:completedRay hd c s (M.x j) t∈closure (Bads j):=by
        rw[completedRay,extendLanding,if_pos ht.1]
        exact hBound t ht
      exact mem_closure_image (E.theta_diff.continuousOn.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hz)) hCl
    have hqCl:q∈closure (θ '' Bads j):=isClosed_closure.mem_of_tendsto hLim hEv
    rwa[hMark j q hqCl hq] at hLim
  have hAllRay(j:Fin d):Tendsto (θ∘completedRay hd c (M.L j) (M.x j)) (𝓝[>] 0) (𝓝 (p j))∧
      Tendsto (θ∘completedRay hd c (M.R j) (M.x j)) (𝓝[>] 0) (𝓝 (p j)):=
    ⟨hRayLimit j _ (hL j) (fun t ht=>(hBdry j t ht).1),hRayLimit j _ (hR j) (fun t ht=>(hBdry j t ht).2)⟩
  have hInj:Injective p:=by
    intro i j he
    by_contra hne
    have h:=actual_landed_arcs_distinct_direction E (completedRay_continuous hd hc (hL i)) (completedRay_continuous hd hc (hL j))
      (hRayOut i _ (hL i)) (hRayOut j _ (hL j)) (hp i) (hp j) (hAllRay i).1 (hAllRay j).1
      (show completedRay hd c (M.L i) (M.x i) 0≠completedRay hd c (M.L j) (M.x j) 0 from
        by simpa[completedRay,extendLanding] using (fun e=>hne (M.injective_x e))) hK
    exact h he
  have hCover:T\K⊆⋃j:Fin d,Bads j:=by
    intro z hz
    have hCap:=hCapK (hTG hz.1)
    have hSome:∃j:Fin d,z∉O j:=by
      by_contra! h
      apply hz.2
      apply hTW
      refine ⟨hz.1,?_⟩
      rw[M.exact_source]
      refine ⟨?_,mem_iInter.2 h⟩
      change greenPotential d c z<1/(d:ℝ)^m
      rw[greenPotential_zero_of_mem_filled hd (hTG hz.1)]
      positivity
    obtain ⟨j,hj⟩:=hSome
    have hzC:z∉C j:=by
      intro h
      have he:z∈filledJuliaSet d c∩C j:=⟨hTG hz.1,h⟩
      have hzX:z=M.x j:=mem_singleton_iff.1 ((hLines j).2 ▸ he)
      exact hz.2 (hzX.symm ▸ hxK j)
    have hCov:= (hTwo j).2.2.2.1
    change O j∪G j=(C j)ᶜ at hCov
    have hzO:z∈O j∪G j:=by rw[hCov];exact hzC
    exact mem_iUnion.2 ⟨j,hzO.resolve_left hj,hCap⟩
  have hImage:θ '' (T\K)⊆⋃j:Fin d,θ '' Bads j:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hCover hz)
    exact mem_iUnion.2 ⟨j,mem_image_of_mem _ hj⟩
  have hCl:=closure_mono hImage
  have hClEq:closure (⋃j:Fin d,θ '' Bads j)=⋃j:Fin d,closure (θ '' Bads j):=closure_iUnion_of_finite _
  rw[hClEq] at hCl
  have hCircle:∀w∈closure (θ '' (T\K)),‖w‖=1→w∈range p:=by
    intro w hw hN
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hCl hw)
    exact ⟨j,(hMark j w hj hN).symm⟩
  refine ⟨p,hInj,hp,hAllRay,hCircle,?_⟩
  intro D hD hDN hDis
  have hDsub:D⊆(closure (θ '' (T\K)))ᶜ:=fun w hw h=>disjoint_left.1 hDis hw (hCircle w h (hDN hw))
  exact hD.exists_thickening_subset_open isClosed_closure.isOpen_compl hDsub

end GeneralMultibrot.ActualDLFreeSideCollar
