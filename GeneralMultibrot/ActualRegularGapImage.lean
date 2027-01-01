/-
Private general-degree Multibrot.
Exact adjacent phase-pair transport under arbitrary regular global
iterate, not only a fixed return.
-/
module
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualExactPreimageRayPhase
public import GeneralMultibrot.ActualLocalSectorForward
public import GeneralMultibrot.ActualOldAttachmentTransport
public import GeneralMultibrot.ActualAdjacentStarCellRefinement

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualLocalSectorForward
open GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualSatelliteChildGapAssignment GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.LittleCycleDynamics
noncomputable section
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualRegularAttachmentSides
namespace GeneralMultibrot.ActualRegularGapImage
set_option maxHeartbeats 2100000

theorem actual_regular_pair_forward_both_sides {d n:ℕ} (hd:2≤d) {c b b':ℂ}
    (hc:c∈multibrotSet d) {A B R:ℝ}
    (hAB:A<B) (hB1:B<A+1)
    (hR:(d:ℝ)^n*A<R) (hR1:R<(d:ℝ)^n*A+1)
    (hPhase:phaseAngle ((d:ℝ)^n*B)=phaseAngle R)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hA':(d:ℝ)^n*A∈landingAngles d hd c b') (hB':R∈landingAngles d hd c b')
    (hb:(criticalIter d c)^[n] b=b')
    (hReg:deriv ((criticalIter d c)^[n]) b≠0) :
    ∃ r s:ℝ,0<r∧0<s∧
      MapsTo ((criticalIter d c)^[n]) (inside hd c b A B∩ball b r)
        (inside hd c b' ((d:ℝ)^n*A) R)∧
      MapsTo ((criticalIter d c)^[n]) (outside hd c b A B∩ball b s)
        (outside hd c b' ((d:ℝ)^n*A) R) := by
  classical
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let D:ℝ:=(d:ℝ)^n
  let U:=inside hd c b A B
  let W:=outside hd c b A B
  let S:=inside hd c b' (D*A) R
  let T:=outside hd c b' (D*A) R
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,D*A)) (𝓝[>] 0) (𝓝 b'):=by simp only [physicalStrip_eq_angle_ray];exact hA'
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,R)) (𝓝[>] 0) (𝓝 b'):=by simp only [physicalStrip_eq_angle_ray];exact hB'
  obtain ⟨r,hr,hFUS⟩:=local_periodic_sector_forward hd hc hAB hB1 hR hR1 hPhase hAL hBL hPL hQL hb hReg
  -- Rotate both endpoints to apply the same orientation-preserving germ
  -- to the complementary sector.
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp hPhase
  have hk':D*B=R+(k:ℝ):=hk
  let R':ℝ:=D*A+1+k
  have hR' : D*B<R':=by dsimp [R'];linarith
  have hR'1 : R'<D*B+1:=by dsimp [R'];linarith
  have hDnat: D=↑(d^n):=by simp [D]
  have hPhase':phaseAngle (D*(A+1))=phaseAngle R':=by
    apply phaseAngle_eq_iff.mpr
    refine ⟨(↑(d^n:ℕ):ℤ)-1-k,?_⟩
    dsimp [R',D];push_cast
    ring
  have hB1':A+1<B+1:=by linarith
  have hA1:A+1∈landingAngles d hd c b:=by simpa using landingAngles_add_int hA 1
  have hPL':D*B∈landingAngles d hd c b':=by rw [hk'];exact landingAngles_add_int hB' k
  have hQL':R'∈landingAngles d hd c b':=by
    have e:=landingAngles_add_int hA' (1+k)
    simpa [R',D,Int.cast_add,add_assoc] using e
  obtain ⟨s,hs,hFWT⟩:=local_periodic_sector_forward hd hc hB1 hB1' hR' hR'1 hPhase'
    hBL (by simp only [physicalStrip_eq_angle_ray];exact hA1)
    (by simp only [physicalStrip_eq_angle_ray];exact hPL')
    (by simp only [physicalStrip_eq_angle_ray];exact hQL') hb hReg
  have hSourceEq:inside hd c b B (A+1)=W:=by
    change connectedComponentIn (actualClosedRay hd c B b∪actualClosedRay hd c (A+1) b)ᶜ _=_
    rw [show actualClosedRay hd c (A+1) b=actualClosedRay hd c A b by
      rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (A+1)=phaseAngle A by simpa using phaseAngle_add_int A 1],union_comm,
      show (B+(A+1))/2=(B+A+1)/2 by ring]
    try rfl
  have hTargetEq:inside hd c b' (D*B) R'=T:=by
    change connectedComponentIn (actualClosedRay hd c (D*B) b'∪actualClosedRay hd c R' b')ᶜ _=_
    have e1:actualClosedRay hd c (D*B) b'=actualClosedRay hd c R b':=by rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (D*B)=phaseAngle R from hPhase]
    have e2:actualClosedRay hd c R' b'=actualClosedRay hd c (D*A) b':=by
      rw [closedRay_phase_eq,closedRay_phase_eq,show R'=D*A+((1+k:ℤ):ℝ) by dsimp [R'];push_cast;ring,phaseAngle_add_int]
    rw [e1,e2,union_comm,hk',show (R+(k:ℝ)+R')/2=(R+D*A+1)/2+k by dsimp [R'];ring,physical_turn]
    try rfl
  change MapsTo F (U∩ball b r) S at hFUS
  change MapsTo F (inside hd c b B (A+1)∩ball b s) (inside hd c b' (D*B) R') at hFWT
  rw [hSourceEq,hTargetEq] at hFWT
  exact ⟨r,s,hr,hs,hFUS,hFWT⟩

/-- Every actual complete consecutive gap at a regular physical
divider maps locally to a genuine complete consecutive gap at its
image. A hypothetical intervening target ray pulls back to an
actual source ray on the opposite side, contradicting the checked
two-sided local sector map. -/
theorem actual_regular_image_adjacent_gap {d n:ℕ} (hd:2≤d) {c b y:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hb:(criticalIter d c)^[n] b=y) (hReg:deriv ((criticalIter d c)^[n]) b≠0) :
    ∃ R:ℝ,NextGap (landingAngles d hd c y) ((d:ℝ)^n*A) R ∧ R<(d:ℝ)^n*A+1∧
      phaseAngle ((d:ℝ)^n*B)=phaseAngle R ∧
      ∃ r>0,MapsTo ((criticalIter d c)^[n]) (inside hd c b A B∩ball b r)
        (inside hd c y ((d:ℝ)^n*A) R) := by
  let D:ℝ:=(d:ℝ)^n
  have hD:0<D:=by dsimp [D];positivity
  have hP:phaseAngle (D*A)=(phaseAngle A)^(d^n):=by rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow]
  have hQ:phaseAngle (D*B)=(phaseAngle B)^(d^n):=by rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow]
  have hμ:cycleMultiplier d c b n≠0:=by rw [←deriv_iterate_eq_cycleMultiplier];exact hReg
  have hImageNe:phaseAngle (D*A)≠phaseAngle (D*B):=by
    intro he
    have hPow:(phaseAngle A)^(d^n)=(phaseAngle B)^(d^n):=hP.symm.trans (he.trans hQ)
    exact phaseAngle_ne_of_strict_turn hAB.2.2.1 hB1 (landing_power_injective hd (globalChart d hd) hc
      hμ (norm_phaseAngle A) (norm_phaseAngle B) hAB.1 hAB.2.1 hPow)
  let j:ℤ:=-⌊D*B-D*A⌋
  let R:=D*B+(j:ℝ)
  have hRa:D*A≤R:=by dsimp [R,j];push_cast;linarith [Int.floor_le (D*B-D*A)]
  have hR1:R<D*A+1:=by dsimp [R,j];push_cast;linarith [Int.lt_floor_add_one (D*B-D*A)]
  have hPhase:phaseAngle (D*B)=phaseAngle R:=by dsimp [R];rw [phaseAngle_add_int]
  have hR:D*A<R:=lt_of_le_of_ne hRa (fun he=>hImageNe ((congrArg phaseAngle he).trans hPhase.symm))
  have hDA:D*A∈landingAngles d hd c y:=by
    have e:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) n hAB.1
    change Tendsto (rayPt _ c ((phaseAngle A)^(d^n))) _ (𝓝 ((criticalIter d c)^[n] b)) at e
    rw [hb,←hP] at e
    exact e
  have hDB:D*B∈landingAngles d hd c y:=by
    have e:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle B) n hAB.2.1
    change Tendsto (rayPt _ c ((phaseAngle B)^(d^n))) _ (𝓝 ((criticalIter d c)^[n] b)) at e
    rw [hb,←hQ] at e
    exact e
  have hRL:R∈landingAngles d hd c y:=landingAngles_add_int hDB j
  obtain ⟨r,s,hr,hs,hFU,hFW⟩:=actual_regular_pair_forward_both_sides hd hc hAB.2.2.1 hB1 hR hR1 hPhase hAB.1 hAB.2.1 hDA hRL hb hReg
  have hNext : NextGap (landingAngles d hd c y) (D*A) R :=by
    refine ⟨hDA,hRL,hR,hR1.le,?_⟩
    intro θ hθ hθI
    obtain ⟨u,hu,hPow⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc hθ (n:=n) hb
    have huNeA:phaseAngle u≠phaseAngle A:=by
      intro e
      have e':phaseAngle θ=phaseAngle (D*A):=hPow.symm.trans ((congrArg (fun v:ℂ=>v^(d^n)) e).trans hP.symm)
      exact phaseAngle_ne_of_strict_turn hθI.1 (hθI.2.trans hR1) e'.symm
    have huNeB:phaseAngle u≠phaseAngle B:=by
      intro e
      have e':phaseAngle θ=phaseAngle R:=hPow.symm.trans ((congrArg (fun v:ℂ=>v^(d^n)) e).trans (hQ.symm.trans hPhase))
      exact phaseAngle_ne_of_strict_turn hθI.2 (by linarith [hθI.1,hR1]:R<θ+1) e'
    let j':ℤ:=-⌊u-A⌋
    let u':ℝ:=u+(j':ℝ)
    have huA:A≤u':=by dsimp [u',j'];push_cast;linarith [Int.floor_le (u-A)]
    have hu1:u'<A+1:=by dsimp [u',j'];push_cast;linarith [Int.lt_floor_add_one (u-A)]
    have huPhase:phaseAngle u'=phaseAngle u:=phaseAngle_add_int u j'
    have huA':A<u':=lt_of_le_of_ne huA (fun he=>huNeA (huPhase.symm.trans (congrArg phaseAngle he).symm))
    have huL:u'∈landingAngles d hd c b:=landingAngles_add_int hu j'
    have huB:B<u':=by
      by_contra! h
      have he:u'≠B:=fun eq=>huNeB (huPhase.symm.trans (congrArg phaseAngle eq))
      exact hAB.2.2.2.2 _ huL ⟨huA',lt_of_le_of_ne h he⟩
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.1
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hAB.2.1
    have hUL:Tendsto (fun t=>physicalStrip hd c (t,u')) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact huL
    have hDAl:Tendsto (fun t=>physicalStrip hd c (t,D*A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hDA
    have hRL':Tendsto (fun t=>physicalStrip hd c (t,R)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hRL
    obtain ⟨_,_,_,_,_,hRight⟩:=dynamical_ray_pair_two_components hd hc hAB.2.2.1 hB1 hAL hBL
    obtain ⟨_,_,hDis,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hR hR1 hDAl hRL'
    obtain ⟨t,ht,hball⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
      (hUL.eventually (ball_mem_nhds b hs))).exists
    have hSource:physicalStrip hd c (t,u')∈outside hd c b A B:=hRight ⟨(t,u'),⟨ht,⟨huB,hu1⟩⟩,rfl⟩
    have hTo:=hFW ⟨hSource,hball⟩
    have hEq:phaseAngle (D*u')=phaseAngle θ:=by
      rw [show D=((d^n:ℕ):ℝ) by simp [D],phaseAngle_pow,huPhase,hPow]
    have hTarget:(criticalIter d c)^[n] (physicalStrip hd c (t,u'))=physicalStrip hd c (D*t,θ):=by
      rw [physicalStrip_iterate hd hc (q:=(t,u')) ht n]
      simp only [physicalStrip_eq_angle_ray]
      rw [hEq]
    rw [hTarget] at hTo
    have hTargetIn:physicalStrip hd c (D*t,θ)∈inside hd c y (D*A) R:=
      hLeft ⟨(D*t,θ),⟨mul_pos hD ht,hθI⟩,rfl⟩
    exact disjoint_left.1 hDis hTargetIn hTo
  exact ⟨R,hNext,hR1,hPhase,r,hr,hFU⟩

/-- Source touching child material and its target phase select the
same genuine marked gap under a regular iterate. The target punctured
child remains in the exact target sector, rather than merely some
angular image interval. -/
theorem actual_regular_gap_carries_touching_child {d n:ℕ} (hd:2≤d) {c b y:ℂ}
    (hc:c∈multibrotSet d) {A B R:ℝ}
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hP:(d:ℝ)^n*A∈landingAngles d hd c y) (hQ:R∈landingAngles d hd c y)
    (hb:(criticalIter d c)^[n] b=y) (hReg:deriv ((criticalIter d c)^[n]) b≠0)
    {C:Set ℂ} (hC:IsPreconnected C) (hbC:b∈C) (hCne:(C\{b}).Nonempty)
    (hCIn:C\{b}⊆inside hd c b A B) (hCG:C⊆filledJuliaSet d c)
    (hNextC:IsPreconnected (((criticalIter d c)^[n] '' C)\{y}))
    {r:ℝ} (hr:0<r)
    (hFU:MapsTo ((criticalIter d c)^[n]) (inside hd c b A B∩ball b r)
       (inside hd c y ((d:ℝ)^n*A) R)) :
    ((criticalIter d c)^[n] '' C)\{y}⊆inside hd c y ((d:ℝ)^n*A) R := by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let C':=F '' C
  let D:ℝ:=(d:ℝ)^n
  let G:=cut hd c y (D*A) R
  let U:=inside hd c y (D*A) R
  have hsD:=((iterate_holo d c n).analyticAt b).hasStrictDerivAt.hasStrictFDerivAt_equiv hReg
  let e:=hsD.toOpenPartialHomeomorph F
  have hbE:b∈e.source:=hsD.mem_toOpenPartialHomeomorph_source
  have hNb: e.source∩ball b r∈𝓝 b:=inter_mem (e.open_source.mem_nhds hbE) (ball_mem_nhds b hr)
  have hbCl:=closure_puncture_of_connected_nontrivial hC hbC hCne
  obtain ⟨w,hwN,hw⟩:=mem_closure_iff_nhds.mp hbCl _ hNb
  have hwFne:F w≠y:=fun he=>hw.2 (e.injOn hwN.1 hbE (he.trans hb.symm))
  have hwS:F w∈U:=hFU ⟨hCIn hw,hwN.2⟩
  have hwC:F w∈C'\{y}:=⟨mem_image_of_mem F hw.1,hwFne⟩
  have hGlobal:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    have e:z∈(criticalIter d c)⁻¹' filledJuliaSet d c:=by rw [preimage_filledJuliaSet hd];exact hz
    exact e
  have hC'glob:C'⊆filledJuliaSet d c:=image_subset_iff.mpr ((hGlobal.iterate n).comp hCG)
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,D*A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,R)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  have hLine:=actual_closed_pair_line hd hc hPL hQL
  have hSub:C'\{y}⊆Gᶜ:=by
    intro z hz h
    have e:z∈filledJuliaSet d c∩G:=⟨hC'glob hz.1,h⟩
    change z∈filledJuliaSet d c∩(actualClosedRay hd c (D*A) y∪actualClosedRay hd c R y) at e
    rw [hLine.2] at e
    exact hz.2 e
  have he:U=connectedComponentIn Gᶜ (F w):=connectedComponentIn_eq hwS
  exact Eq.mpr (congrArg (fun S:Set ℂ=>C'\{y}⊆S) he) (hNextC.subset_connectedComponentIn hwC hSub)

end GeneralMultibrot.ActualRegularGapImage
