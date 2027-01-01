/-
Private general-degree Multibrot.
Two-sided little-fill material at regular dividing preimages follows
from actual locally invertible return maps, not from local
connectivity or assumptions about extra rays.
-/
module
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
namespace GeneralMultibrot.ActualRegularAttachmentSides
set_option maxHeartbeats 1800000

theorem closure_puncture_of_connected_nontrivial {C:Set ℂ} {b:ℂ}
    (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty) : b∈closure (C\{b}) := by
  by_contra h
  let U:=(closure (C\{b}))ᶜ
  let V:=({b}:Set ℂ)ᶜ
  have hSub:C⊆U∪V:=by
    intro z hz
    by_cases e:z=b
    · exact Or.inl (e.symm ▸ h)
    · exact Or.inr e
  obtain ⟨a,ha⟩:=hne
  obtain ⟨w,hw,hUV⟩:=hC U V isClosed_closure.isOpen_compl isClosed_singleton.isOpen_compl
    hSub ⟨b,hb,h⟩ ⟨a,ha.1,ha.2⟩
  exact hUV.1 (subset_closure ⟨hw,hUV.2⟩)

/-- Genuine two-sided material is pulled back by the regular local
branch of a physical return, provided the parent fill is locally
backward invariant. The source and image sectors can have different
angular openings, and no global continuation of the inverse is used. -/
theorem actual_regular_pair_two_sided_pullback {d n:ℕ} (hd:2≤d) {c b b':ℂ}
    (hc:c∈multibrotSet d) {A B R:ℝ}
    (hAB:A<B) (hB1:B<A+1)
    (hR:(d:ℝ)^n*A<R) (hR1:R<(d:ℝ)^n*A+1)
    (hPhase:phaseAngle ((d:ℝ)^n*B)=phaseAngle R)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hA':(d:ℝ)^n*A∈landingAngles d hd c b') (hB':R∈landingAngles d hd c b')
    (hb:(criticalIter d c)^[n] b=b')
    (hReg:deriv ((criticalIter d c)^[n]) b≠0)
    {K:Set ℂ} (hKG:K⊆filledJuliaSet d c)
    (hBack:∀ᶠ z in 𝓝 b, (criticalIter d c)^[n] z∈K→z∈K)
    (hU:b'∈closure (K∩inside hd c b' ((d:ℝ)^n*A) R))
    (hW:b'∈closure (K∩outside hd c b' ((d:ℝ)^n*A) R)) :
    b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B) := by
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
  obtain ⟨_,_,hUW,hCover,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  obtain ⟨_,_,hST,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hR hR1 hPL hQL
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hCut:∀ z∈K,z≠b→z∈U∪W:=by
    intro z hz hzb
    change U∪W=(cut hd c b A B)ᶜ at hCover
    rw [hCover]
    intro h
    have he:z∈filledJuliaSet d c∩cut hd c b A B:=⟨hKG hz,h⟩
    change z∈filledJuliaSet d c∩(actualClosedRay hd c A b∪actualClosedRay hd c B b) at he
    rw [hLine.2] at he
    exact hzb he
  have hBack':{z|F z∈K→z∈K}∈𝓝 b:=hBack
  obtain ⟨r0,hr0,hr0sub⟩:=Metric.mem_nhds_iff.mp hBack'
  have hsD:=((iterate_holo d c n).analyticAt b).hasStrictDerivAt.hasStrictFDerivAt_equiv hReg
  let e:=hsD.toOpenPartialHomeomorph F
  have hbE:b∈e.source:=hsD.mem_toOpenPartialHomeomorph_source
  -- The open local inverse neighborhood supplies every sufficiently
  -- small image value with a source point satisfying all radius bounds.
  have hSmall (ε:ℝ) (hε:0<ε): ∃ δ>0,∀ z∈ball b' δ,∃ w:ℂ,
      F w=z∧w∈ball b ε∧w∈ball b r∧w∈ball b s∧w∈ball b r0 := by
    let O:=ball b ε∩ball b r∩ball b s∩ball b r0
    let N:=e.source∩O
    have hOo:IsOpen O:=((isOpen_ball.inter isOpen_ball).inter isOpen_ball).inter isOpen_ball
    have hbO:b∈O:=by simp [O,hε,hr,hs,hr0]
    have hNo:IsOpen N:=e.open_source.inter hOo
    have hIo:IsOpen (F '' N):=by
      change IsOpen (e '' N)
      exact e.isOpen_image_of_subset_source hNo inter_subset_left
    have hbI:b'∈F '' N:=⟨b,⟨hbE,hbO⟩,hb⟩
    obtain ⟨δ,hδ,hδsub⟩:=Metric.mem_nhds_iff.mp (hIo.mem_nhds hbI)
    refine ⟨δ,hδ,?_⟩
    intro z hz
    obtain ⟨w,hw,hFz⟩:=hδsub hz
    exact ⟨w,hFz,hw.2.1.1.1,hw.2.1.1.2,hw.2.1.2,hw.2.2⟩
  -- Use the two genuinely approaching sides separately.
  have hOne (H:Set ℂ) (hH:b'∈closure (K∩H)) (hHS:H=S∨H=T) :
      b∈closure (K∩(if H=S then U else W)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδsub⟩:=hSmall ε hε
    obtain ⟨z,hz,hDist⟩:=Metric.mem_closure_iff.mp hH δ hδ
    have hzB:z∈ball b' δ:=by rwa [mem_ball,dist_comm]
    obtain ⟨w,hwF,hεe,hre,hse,hr0e⟩:=hδsub z hzB
    have hwK:w∈K:=hr0sub hr0e (hwF.symm ▸ hz.1)
    have hzNe:z≠b':=by
      rcases hHS with rfl|rfl
      all_goals
        intro e'
        have hq:b'∈cut hd c b' (D*A) R:=Or.inl ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
        exact connectedComponentIn_subset _ _ hz.2 (e'.symm ▸ hq)
    have hwNe:w≠b:=fun h=>hzNe (hwF.symm.trans (h.symm ▸ hb))
    refine ⟨w,⟨hwK,?_⟩,by simpa [mem_ball,dist_comm] using hεe⟩
    have hwUW:=hCut w hwK hwNe
    rcases hHS with rfl|rfl
    · simp only [if_pos rfl]
      exact hwUW.resolve_right fun hwW=>disjoint_left.1 hST hz.2 (hwF ▸ hFWT ⟨hwW,hse⟩)
    · have hTS:T≠S:=by
        intro e'
        have hzS:z∈S:=by rw [←e'];exact hz.2
        exact disjoint_left.1 hST hzS hz.2
      simp only [if_neg hTS]
      exact hwUW.resolve_left fun hwU=>disjoint_left.1 hST (hwF ▸ hFUS ⟨hwU,hre⟩) hz.2
  exact ⟨by simpa using hOne S hU (Or.inl rfl),
    by
      have hTS:T≠S:=by
        intro h
        have hT: (K∩T).Nonempty:=by
          obtain ⟨z,hz,_⟩:=Metric.mem_closure_iff.mp hW 1 zero_lt_one
          exact ⟨z,hz⟩
        obtain ⟨z,hz⟩:=hT
        have hzS:z∈S:=by rw [←h];exact hz.2
        exact disjoint_left.1 hST hzS hz.2
      simpa [hTS] using hOne T hW (Or.inr rfl)⟩

/-- Actual little fill is backward invariant in its own open
polynomial-like domain, giving the exact local premise automatically. -/
theorem actual_little_fill_backward_neighborhood {d n:ℕ} {c b:ℂ}
    (L:LittleReturn d c n) (hb:b∈littleFill L) :
    ∀ᶠ z in 𝓝 b, (criticalIter d c)^[n] z∈littleFill L→z∈littleFill L := by
  filter_upwards [L.Uopen.mem_nhds (littleFill_subset_U L hb)] with z hz hF
  intro j
  cases j with
  | zero=>simpa using hz
  | succ j=>rw [iterate_succ_apply];exact hF j

theorem actual_little_fill_regular_pair_two_sided {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c b b':ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n) (hbK:b∈littleFill L)
    {A B R:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hR:(d:ℝ)^n*A<R) (hR1:R<(d:ℝ)^n*A+1)
    (hPhase:phaseAngle ((d:ℝ)^n*B)=phaseAngle R)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b)
    (hA':(d:ℝ)^n*A∈landingAngles d hd c b') (hB':R∈landingAngles d hd c b')
    (hb:(criticalIter d c)^[n] b=b') (hReg:deriv ((criticalIter d c)^[n]) b≠0)
    (hU:b'∈closure (littleFill L∩inside hd c b' ((d:ℝ)^n*A) R))
    (hW:b'∈closure (littleFill L∩outside hd c b' ((d:ℝ)^n*A) R)) :
    b∈closure (littleFill L∩inside hd c b A B)∧
      b∈closure (littleFill L∩outside hd c b A B) := by
  have hKG:littleFill L⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  exact actual_regular_pair_two_sided_pullback hd hc hAB hB1 hR hR1 hPhase hA hB hA' hB' hb hReg
    hKG (actual_little_fill_backward_neighborhood L hbK) hU hW

/-- At the true satellite divider, both sides of every actual
consecutive pair contain old little-fill material accumulating at
the divider. This supplies the target approach in the regular inverse
two-sided lemma, not just isolated nonempty side pieces. -/
theorem actual_every_adjacent_gap_two_sided_approach {d p q:ℕ}
    (hd:2≤d) (hq:2≤q) {c b:ℂ} (hc:c∈multibrotSet d)
    (hp:ExactPeriodicPoint d c b p) (hμ:1<‖cycleMultiplier d c b p‖)
    {a0:ℝ} (ha0:a0∈landingAngles d hd c b)
    (hAP:(phaseAngle a0)^(d^(p*q))=phaseAngle a0)
    (hAM:∀ k,0<k→(phaseAngle a0)^(d^k)=phaseAngle a0→p*q≤k)
    {K C:Set ℂ} (hKG:K⊆filledJuliaSet d c) (hFK:MapsTo ((criticalIter d c)^[p]) K K)
    (hC:IsPreconnected C) (hb:b∈C) (hne:(C\{b}).Nonempty) (hCK:C⊆K)
    (hNC:∀ i<q,IsPreconnected (((criticalIter d c)^[p*i] '' C)\{b})) {A B:ℝ}
    (hAB:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1) :
    b∈closure (K∩inside hd c b A B)∧b∈closure (K∩outside hd c b A B) := by
  obtain ⟨L,R,hGap,hInj,hMat,hCov⟩:=actual_assign_satellite_children_to_distinct_gaps hd hq hc hp hμ
    ha0 hAP hAM hKG hFK hC hb hne hCK hNC
  let Ci:=fun i:Fin q=>((criticalIter d c)^[p*i.val] '' C)\{b}
  have hC_sub(i:Fin q):Ci i⊆K:=by
    have hF:MapsTo ((criticalIter d c)^[p*i.val]) K K:=by rw [iterate_mul];exact hFK.iterate i.val
    exact sdiff_subset.trans (image_subset_iff.mpr (hF.comp hCK))
  have hBC(i:Fin q):b∈closure (Ci i):=by
    have hConn:IsPreconnected ((criticalIter d c)^[p*i.val] '' C):=hC.image _
      (return_continuous d c (p*i.val)).continuousOn
    have hFix:((criticalIter d c)^[p*i.val]) b=b:=(show IsPeriodicPt (criticalIter d c) p b from hp.periodic.2).mul_const i.val
    have hbC:b∈((criticalIter d c)^[p*i.val] '' C):=⟨b,hb,hFix⟩
    exact closure_puncture_of_connected_nontrivial hConn hbC (hMat i).1
  obtain ⟨i,hi⟩:=hCov A hAB.1
  have e:=actual_adjacent_sector_eq_of_left_phase_eq hd hAB (hGap i).1 hi
  have hCi:Ci i⊆K∩inside hd c b A B:=by
    intro z hz
    refine ⟨hC_sub i hz,?_⟩
    change z∈connectedComponentIn (actualClosedRay hd c A b∪actualClosedRay hd c B b)ᶜ (physicalStrip hd c (1,(A+B)/2))
    rw [e];exact (hMat i).2 hz
  let j:Fin q:=if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hij:i≠j:=by
    intro e
    have e':i.val=j.val:=congrArg Fin.val e
    by_cases h:i.val=0
    · have h1:j.val=1:=by simp [j,h]
      have h01:(0:ℕ)=1:=h.symm.trans (e'.trans h1)
      omega
    · have h0:j.val=0:=by simp [j,h]
      exact h (e'.trans h0)
  have hNe:phaseAngle A≠phaseAngle (L j):=fun he=>hij (hInj (hi.symm.trans he))
  have hOther:=other_adjacent_gap_in_opposite_side hd hc hAB hB1 (hGap j).1 (hGap j).2 hNe
  have hCj:Ci j⊆K∩outside hd c b A B:=fun z hz=>⟨hC_sub j hz,hOther ((hMat j).2 hz)⟩
  exact ⟨closure_mono hCi (hBC i),closure_mono hCj (hBC j)⟩

end GeneralMultibrot.ActualRegularAttachmentSides
