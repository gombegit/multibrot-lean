/-
Private general-degree Multibrot. Genuine first preimage separator
at an outer old center of an actual old cell. The earlier ray return
fixes the adjacent exact gap (all rays, not only chosen accesses).
-/
module
public import GeneralMultibrot.ActualOuterCellSeparators
public import GeneralMultibrot.ActualRegularGapImage
public import GeneralMultibrot.PullbackTailPersistence

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.ActualOuterCellSeparators
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualStarCellRefinement GeneralMultibrot.ActualSingleCellRefinement
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRegularGapImage GeneralMultibrot.ActualHybridAttachmentInjection GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.PowerCovering GeneralMultibrot.PullbackTailPersistence
noncomputable section
namespace GeneralMultibrot.ActualOuterFirstSeparator
set_option maxHeartbeats 2500000

/-- Full incident phases at a preimage of a finite repelling old
vertex are finite, by the actual ray power law. -/
theorem actual_preimage_star_phases_finite {d n:ℕ} (hd:2≤d) {c v:ℂ}
    (hc:c∈multibrotSet d) (hF:(phases d hd c ((criticalIter d c)^[n] v)).Finite) :
    (phases d hd c v).Finite := by
  have hD:0<d^n:=by positivity
  refine (hF.biUnion (t:=fun w:ℂ=>{u:ℂ|u^(d^n)=w}) (fun w hw=>powerFiber_finite (d^n) hD _ (norm_ne_zero_iff.1 (hw.1.trans_ne one_ne_zero)))).subset ?_
  intro u hu
  exact mem_iUnion₂.2 ⟨u^(d^n),⟨by rw [norm_pow,hu.1,one_pow],image_ray_lands hd (globalChart d hd) hc hu.1 n hu.2⟩,rfl⟩

/-- A true old center has a small physical disk avoiding ALL
other full stars of its finite n-th old preimage graph. -/
theorem actual_preimage_stars_local_isolation {d n:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀v∈X,∃p,ExactPeriodicPoint d c v p∧1<‖cycleMultiplier d c v p‖)
    (hx:(phases d hd c x).Nonempty) :
    ∃r>0,∀v:ℂ,(criticalIter d c)^[n] v∈X→v≠x→Disjoint (ball x r) (star d hd c v) := by
  let Y:={v:ℂ|(criticalIter d c)^[n] v∈X}\{x}
  have hYf:Y.Finite:=by
    refine (hX.biUnion (t:=fun w:ℂ=>{v:ℂ|orbitPoint d c v n=w}) (fun w _=>finite_actual_iterate_fiber hd c w n)).subset ?_
    intro v hv
    exact mem_iUnion₂.2 ⟨(criticalIter d c)^[n] v,hv.1,rfl⟩
  let G:=oldCuts d hd c Y
  have hGc:IsClosed G:=hYf.isClosed_biUnion fun v hv=>by
    obtain ⟨p,hp,hμ⟩:=hOld _ hv.1
    exact star_isClosed hd hc (actual_preimage_star_phases_finite hd hc (full_phases_finite_nonempty hd hc hp hμ).1)
  have hxG:x∉G:=by
    intro he
    obtain ⟨v,hv,hxv⟩:=mem_iUnion₂.1 he
    exact disjoint_left.1 (star_disjoint hd hc (show x≠v from fun he=>hv.2 (mem_singleton_iff.2 he.symm))) (star_center_mem hx) hxv
  obtain ⟨r,hr,hrS⟩:=Metric.mem_nhds_iff.1 (hGc.isOpen_compl.mem_nhds hxG)
  exact ⟨r,hr,fun v hv hne=>disjoint_left.2 fun z hz hzV=>hrS hz (mem_iUnion₂.2 ⟨v,⟨hv,fun he=>hne (mem_singleton_iff.1 he)⟩,hzV⟩)⟩

theorem actual_fixed_landing_gap_local_invariant {d n:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) (hx:(criticalIter d c)^[n] x=x)
    (hReg:deriv ((criticalIter d c)^[n]) x≠0) {A B:ℝ}
    (hAB:NextGap (landingAngles d hd c x) A B) (hB1:B<A+1)
    (hPA:(phaseAngle A)^(d^n)=phaseAngle A) (hPB:(phaseAngle B)^(d^n)=phaseAngle B) :
    ∃r>0,MapsTo ((criticalIter d c)^[n]) (inside hd c x A B∩ball x r) (inside hd c x A B) := by
  let D:ℝ:=(d:ℝ)^n
  have hP:phaseAngle (D*A)=phaseAngle A:=by rw [show D=↑(d^n:ℕ) by simp [D],phaseAngle_pow,hPA]
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hP
  have hk':D*A=A+(k:ℝ):=hk
  let R:=B+(k:ℝ)
  have hR:D*A<R:=by rw [hk'];dsimp [R];linarith [hAB.2.2.1]
  have hR1:R<D*A+1:=by rw [hk'];dsimp [R];linarith
  have hPhase:phaseAngle (D*B)=phaseAngle R:=by rw [show D=↑(d^n:ℕ) by simp [D],phaseAngle_pow,hPB];exact (phaseAngle_add_int B k).symm
  have hA':D*A∈landingAngles d hd c x:=by rw [hk'];exact landingAngles_add_int hAB.1 k
  have hB':R∈landingAngles d hd c x:=landingAngles_add_int hAB.2.1 k
  obtain ⟨r,s,hr,_,hrS,_⟩:=actual_regular_pair_forward_both_sides hd hc hAB.2.2.1 hB1 hR hR1 hPhase hAB.1 hAB.2.1 hA' hB' hx hReg
  change MapsTo ((criticalIter d c)^[n]) (inside hd c x A B∩ball x r) (inside hd c x (D*A) R) at hrS
  rw [hk',show R=B+k from rfl,inside_shift] at hrS
  exact ⟨r,hr,hrS⟩

/-- The first genuinely new preimage separator appears by the earlier
total ray-return n of the adjacent outer center. A nearby physical
point in the original cell returns to that SAME cell by the local
sector invariance; the marked inner point returns to another cell. -/
theorem actual_first_outer_separator {d n:ℕ} (hd:2≤d) {c x z a:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀v∈X,∃p,ExactPeriodicPoint d c v p∧1<‖cycleMultiplier d c v p‖)
    (hDiv:∀v∈X,DividingMark hd c v) (hInv:MapsTo ((criticalIter d c)^[n]) X X)
    (hxX:x∈X) (hxK:x∈filledJuliaSet d c)
    (hFix:(criticalIter d c)^[n] x=x) (hReg:deriv ((criticalIter d c)^[n]) x≠0)
    (hPh:∀A∈landingAngles d hd c x,(phaseAngle A)^(d^n)=phaseAngle A)
    (hxCl:x∈closure (cell d hd c X H a)) (hz:z∈cell d hd c X H a)
    (hzF:(criticalIter d c)^[n] z∉truncatedCuts d hd c X H)
    (hzDiff:(criticalIter d c)^[n] z∉cell d hd c X H a) :
    ∃v:ℂ,v∉X∧v∈cell d hd c X H a∧(criticalIter d c)^[n] v∈X∧RaySeparates hd c v x z := by
  classical
  let Ω:=cell d hd c X H a
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  have hΩsub:Ω⊆(truncatedCuts d hd c X H)ᶜ:=connectedComponentIn_subset _ _
  obtain ⟨p,hp,hμ⟩:=hOld x hxX
  obtain ⟨m,hm,A0,B0,hA0,hB0,hNe,hP0⟩:=hDiv x hxX
  have hzNo:z∉star d hd c x:=fun he=>hΩsub hz (Or.inl (mem_iUnion₂.2 ⟨x,hxX,he⟩))
  obtain ⟨A,B,hGap,hB1,hzU⟩:=actual_point_inside_adjacent_star_sector hd hm hc.1 hp hμ hA0 hB0 hNe hP0 hzNo
  let U:=inside hd c x A B
  have hΩU:Ω⊆U:=by
    change Ω⊆connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ _
    rw [connectedComponentIn_eq hzU]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz fun w hw he=>hΩsub hw
      (Or.inl (mem_iUnion₂.2 ⟨x,hxX,union_subset (ray_sub_star hd hGap.1) (ray_sub_star hd hGap.2.1) he⟩))
  obtain ⟨r,hr,hIso⟩:=actual_preimage_stars_local_isolation (n:=n) hd hc.1 hX hOld (full_phases_finite_nonempty hd hc.1 hp hμ).2
  have hG:Continuous (fun w=>greenPotential d c w):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨s,hs,hsG⟩:=Metric.mem_nhds_iff.mp (hG.continuousAt (Iio_mem_nhds (show greenPotential d c x<H by rw [greenPotential_zero_of_mem_filled hd hxK];exact hH)))
  have hRS:0<min r s:=lt_min hr hs
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  obtain ⟨δ,hδ,P,hP,hPc,hCover⟩:=actual_sector_local_approach hd hc.1 hGap.2.2.1 hB1 hAL hBL hRS
  change P⊆U∩ball x (min r s) at hP
  change U∩ball x δ⊆P at hCover
  obtain ⟨u,hu,huM⟩:=actual_fixed_landing_gap_local_invariant hd hc.1 hFix hReg hGap hB1 (hPh A hGap.1) (hPh B hGap.2.1)
  have hF:Continuous F:=(continuous_orbitPoint_joint d n).comp (continuous_const.prodMk continuous_id)
  have hFn:F ⁻¹' ball x δ∈𝓝 x:=by
    apply hF.continuousAt
    change ball x δ∈𝓝 (F x)
    rw [show F x=x from hFix]
    exact ball_mem_nhds x hδ
  obtain ⟨w,hwN,hwΩ⟩:=mem_closure_iff_nhds.1 hxCl _ (inter_mem (ball_mem_nhds x (lt_min hδ (lt_min hu hr))) hFn)
  have hwU:w∈U:=hΩU hwΩ
  have hwδ:w∈ball x δ:=ball_subset_ball (min_le_left _ _) hwN.1
  have hwP:w∈P:=hCover ⟨hwU,hwδ⟩
  have hFwP:F w∈P:=hCover ⟨huM ⟨hwU,ball_subset_ball ((min_le_right δ (min u r)).trans (min_le_left _ _)) hwN.1⟩,hwN.2⟩
  have hPS:P⊆(truncatedCuts d hd c X H)ᶜ:=by
    intro w hw he
    rcases he with he|he
    · obtain ⟨v,hv,hwV⟩:=mem_iUnion₂.1 he
      by_cases hvx:v=x
      · subst v
        exact disjoint_left.1 (complete_star_avoids_adjacent_sector hd hc.1 hGap hB1) hwV (hP hw).1
      · exact disjoint_left.1 (hIso v (hInv hv) hvx) (ball_subset_ball (min_le_left _ _) (hP hw).2) hwV
    · exact not_le_of_gt (hsG (ball_subset_ball (min_le_right _ _) (hP hw).2)) he
  have hFwΩ:F w∈Ω:=by
    change F w∈connectedComponentIn (truncatedCuts d hd c X H)ᶜ a
    rw [connectedComponentIn_eq hwΩ]
    exact hPc.subset_connectedComponentIn hwP hPS hFwP
  have hzOther:F z∉cell d hd c X H (F w):=by
    change F z∉connectedComponentIn (truncatedCuts d hd c X H)ᶜ (F w)
    rw [←connectedComponentIn_eq hFwΩ];exact hzDiff
  obtain ⟨v,hvX,hSep⟩:=actual_old_distinct_cells_ray_separator hd hc.1 hH hX hOld hDiv (hΩsub hFwΩ) hzF hzOther
  have hOldP:∀v∈X,∃k,PeriodicPointOfPeriod d c v k:=by
    intro v hv
    obtain ⟨k,hk,_⟩:=hOld v hv
    exact ⟨k,hk.periodic⟩
  obtain ⟨y,hy,hySep⟩:=actual_separator_pullback_iterate hd hc hOldP n 0 v w z (by simpa using hvX) hSep
  have hyX:y∉X:=by
    intro he
    exact raySeparates_not_preconnected hd hc.1 hySep isPreconnected_connectedComponentIn
      (disjoint_left.2 fun w hw hY=>hΩsub hw (Or.inl (mem_iUnion₂.2 ⟨y,he,hY⟩))) hwΩ hz
  have hyx:y≠x:=fun he=>hyX (he.symm ▸ hxX)
  have hwR:w∈ball x r:=ball_subset_ball ((min_le_right δ (min u r)).trans (min_le_right _ _)) hwN.1
  have hNo:=hIso y (hy.symm ▸ hvX) hyx
  obtain ⟨C,D,hCD,hD1,hC,hD,hwI,hzO⟩:=hySep
  have hBall:ball x r⊆(cut hd c y C D)ᶜ:=fun w hw hwC=>disjoint_left.1 hNo hw (union_subset (ray_sub_star hd hC) (ray_sub_star hd hD) hwC)
  have hxI:x∈inside hd c y C D:=by
    change x∈connectedComponentIn (cut hd c y C D)ᶜ _
    rw [connectedComponentIn_eq hwI]
    exact (convex_ball x r).isPreconnected.subset_connectedComponentIn hwR hBall (mem_ball_self hr)
  have hSep':RaySeparates hd c y x z:=⟨C,D,hCD,hD1,hC,hD,hxI,hzO⟩
  exact ⟨y,hyX,(actual_separator_vertex_in_own_host hd hc.1 hH hxK hxCl hz hSep').2,hy.symm ▸ hvX,hSep'⟩

end GeneralMultibrot.ActualOuterFirstSeparator
