/-
Private general-degree Multibrot. Exact marked simple old-ray paths
inside the common genuine star disk chart. Distinct actual cap points
have distinct genuine ideal endpoints by localized analytic germs.
-/
module
public import GeneralMultibrot.ActualStarArmCapGerm
public import GeneralMultibrot.TauCeti.Topology.Path.Extend.Ioo
public import GeneralMultibrot.TauCeti.Order.Interval.Set.Injective

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualStarArmCapGerm
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualStarDiskIdealArcs
noncomputable section
namespace GeneralMultibrot.ActualStarArmPaths
set_option maxHeartbeats 2100000

/-- The genuine normalized simple old-ray arm, exactly parameterized
by physical Green height in the interior. -/
theorem actual_disk_old_arm_path {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) {H A:ℝ} (hH:0<H)
    (hA:A∈landingAngles d hd c x) {D:Set ℂ} (hD:IsOpen D) {ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (hStar:star d hd c x∩{z|greenPotential d c z<H}⊆D)
    {q:ℂ} (hq:‖q‖=1)
    (hqLim:Tendsto (fun t:ℝ=>ψ (physicalStrip hd c (t,A))) (𝓝[<] H) (𝓝 q)) :
    ∃γ:Path 0 q,Injective γ∧
      (∀t∈Ioo (0:I) 1,γ t=ψ (physicalStrip hd c (H*(t:ℝ),A)))∧
      (∀t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1\{0})∧
      range γ∩ball (0:ℂ) 1=ψ '' (completedRay hd c A x '' Ico 0 H) := by
  let g:=fun t:ℝ=>ψ (physicalStrip hd c (t,A))
  have hRay(t:ℝ)(ht:t∈Ioo 0 H):physicalStrip hd c (t,A)∈D:=by
    apply hStar
    exact ⟨ray_sub_star hd hA ⟨t,ht.1.le,by simp [completedRay,extendLanding,ht.1]⟩,
      by change greenPotential d c (physicalStrip hd c (t,A))<H;rw [physicalStrip_green hd hc ht.1];exact ht.2⟩
  have hxK:x∈filledJuliaSet d c:=by
    have he:x∈filledJuliaSet d c∩star d hd c x:=by
      rw [star_filled_inter hd hc ⟨phaseAngle A,norm_phaseAngle A,hA⟩]
      exact rfl
    exact he.1
  have hgC:ContinuousOn g (Ioo 0 H):=hψ.differentiableOn.continuousOn.comp
    ((continuousOn_physicalStrip hd hc).comp (by fun_prop) (fun t ht=>ht.1)) hRay
  have hAt:ContinuousAt ψ x:=(hψ.differentiableOn.differentiableAt (hD.mem_nhds hψ.base_mem)).continuousAt
  have hL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hL0:Tendsto g (𝓝[>] 0) (𝓝 0):=by rw [←hψ.map_base];exact hAt.tendsto.comp hL
  let γ:=Path.ofContinuousOnIoo hH hgC hL0 hqLim
  have hParam(t:I)(ht:t∈Ioo (0:I) 1):H*(t:ℝ)∈Ioo 0 H:=by
    exact ⟨mul_pos hH ht.1,mul_lt_of_lt_one_right hH ht.2⟩
  have hFormula(t:I)(ht:t∈Ioo (0:I) 1):γ t=g (H*(t:ℝ)):=by
    rw [Path.ofContinuousOnIoo_apply_of_mem_Ioo hH hgC hL0 hqLim ht]
    simp [AffineMap.lineMap_apply_ring,g,mul_comm]
  have hγB(t:I)(ht:t∈Ioo (0:I) 1):γ t∈ball (0:ℂ) 1\{0}:=by
    rw [hFormula t ht]
    have hD':physicalStrip hd c (H*(t:ℝ),A)∈D:=hRay _ (hParam t ht)
    refine ⟨hψ.mapsTo hD',?_⟩
    intro he
    have heq:physicalStrip hd c (H*(t:ℝ),A)=x:=hψ.bijOn.injOn hD' hψ.base_mem (he.trans hψ.map_base.symm)
    have hG:=congrArg (greenPotential d c) heq
    rw [physicalStrip_green hd hc (hParam t ht).1,greenPotential_zero_of_mem_filled hd hxK] at hG
    exact (hParam t ht).1.ne' hG
  have hInt:InjOn γ (Ioo (0:I) 1):=by
    intro s hs t ht he
    rw [hFormula s hs,hFormula t ht] at he
    have hEq:=hψ.bijOn.injOn (hRay _ (hParam s hs)) (hRay _ (hParam t ht)) he
    have hG:=congrArg (greenPotential d c) hEq
    rw [physicalStrip_green hd hc (hParam s hs).1,physicalStrip_green hd hc (hParam t ht).1] at hG
    exact Subtype.ext (mul_left_cancel₀ hH.ne' hG)
  have hγ0:γ 0∉ball (0:ℂ) 1\{0}:=by simp [γ.source]
  have hγ1:γ 1∉ball (0:ℂ) 1\{0}:=by rw [γ.target];exact fun h=>(not_lt_of_ge hq.ge) (mem_ball_zero_iff.1 h.1)
  have hInj:Injective γ:=by
    intro s t he
    rcases TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo hγ0 hγ1 hγB hInt
      (show s∈Icc (0:I) 1 from ⟨unitInterval.nonneg _,unitInterval.le_one _⟩)
      (show t∈Icc (0:I) 1 from ⟨unitInterval.nonneg _,unitInterval.le_one _⟩) he with h|⟨hs,ht⟩|⟨hs,ht⟩
    · exact h
    · subst s;subst t
      rw [γ.source,γ.target] at he
      norm_num [←he] at hq
    · subst s;subst t
      rw [γ.source,γ.target] at he
      norm_num [he] at hq
  refine ⟨γ,hInj,hFormula,hγB,?_⟩
  ext z;constructor
  · rintro ⟨⟨t,rfl⟩,hz⟩
    by_cases ht0:t=0
    · subst t
      exact ⟨x,⟨0,⟨le_rfl,hH⟩,by simp [completedRay,extendLanding]⟩,hψ.map_base.trans γ.source.symm⟩
    have ht1:t≠1:=by
      intro he
      have hqB:q∈ball (0:ℂ) 1:=by rw [he,γ.target] at hz;exact hz
      exact (not_lt_of_ge hq.ge) (mem_ball_zero_iff.1 hqB)
    have ht:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm ht0),lt_of_le_of_ne (unitInterval.le_one _) ht1⟩
    refine ⟨physicalStrip hd c (H*(t:ℝ),A),⟨H*(t:ℝ),⟨(hParam t ht).1.le,(hParam t ht).2⟩,?_⟩,?_⟩
    · simp [completedRay,extendLanding,(hParam t ht).1]
    · exact (hFormula t ht).symm
  · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
    rcases ht.1.eq_or_lt with he|he
    · subst t
      have h0:completedRay hd c A x 0=x:=by simp [completedRay,extendLanding]
      rw [h0,hψ.map_base]
      exact ⟨⟨0,γ.source⟩,mem_ball_self one_pos⟩
    · let s:I:=⟨t/H,⟨div_nonneg he.le hH.le,(div_le_one hH).2 ht.2.le⟩⟩
      have hs:s∈Ioo (0:I) 1:=⟨div_pos he hH,(div_lt_one hH).2 ht.2⟩
      have hEq:H*(s:ℝ)=t:=by dsimp [s];field_simp
      have hF:γ s=ψ (completedRay hd c A x t):=by rw [hFormula s hs,hEq];simp [g,completedRay,extendLanding,he]
      exact ⟨⟨s,hF⟩,hF ▸ (hγB s hs).1⟩

/-- Distinct actual old cap rays have distinct true ideal marks in
the same normalized disk. Their localized analytic reflected
germs have physically disjoint images. -/
theorem actual_distinct_cap_marks {d:ℕ} {hd:2≤d} {c x:ℂ} {D:Set ℂ} {ψ:ℂ→ℂ}
    (hc:c∈multibrotSet d) (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    {A B H:ℝ} (hH:0<H) (hAB:phaseAngle A≠phaseAngle B)
    {r r':ℝ} (G:SideGerm (ψ∘capMap hd c H A) r (-r/2) (r/2) 0)
    (G':SideGerm (ψ∘capMap hd c H B) r' (-r'/2) (r'/2) 0)
    (hG:capMap hd c H A '' cutSector r (-r/2) (r/2)⊆D∩ball (physicalStrip hd c (H,A)) (dist (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B))/3))
    (hG':capMap hd c H B '' cutSector r' (-r'/2) (r'/2)⊆D∩ball (physicalStrip hd c (H,B)) (dist (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B))/3)) :
    G.F 0≠G'.F 0 := by
  have hne:physicalStrip hd c (H,A)≠physicalStrip hd c (H,B):=fun he=>by
    obtain ⟨_,n,hn⟩:=(physicalStrip_fibers hd hc hH hH).1 he
    exact hAB (phaseAngle_eq_iff.2 ⟨n,hn⟩).symm
  have hε:0<dist (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B)):=dist_pos.2 hne
  have hDis:Disjoint (ball (physicalStrip hd c (H,A)) (dist (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B))/3))
      (ball (physicalStrip hd c (H,B)) (dist (physicalStrip hd c (H,A)) (physicalStrip hd c (H,B))/3)):=by
    refine disjoint_left.2 ?_
    intro z hz hw
    have h1:=mem_ball.1 hz
    have h2:=mem_ball.1 hw
    have hT:=dist_triangle (physicalStrip hd c (H,A)) z (physicalStrip hd c (H,B))
    rw [dist_comm (physicalStrip hd c (H,A)) z] at hT
    linarith
  simpa using actual_disjoint_sector_ideal_limits G G' hG hG' inter_subset_left inter_subset_left
    (disjoint_left.2 fun z hz hw=>disjoint_left.1 hDis hz.2 hw.2) hψ.bijOn.injOn

end GeneralMultibrot.ActualStarArmPaths
