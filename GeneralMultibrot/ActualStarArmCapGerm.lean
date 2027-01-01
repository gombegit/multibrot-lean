/-
Private general-degree Multibrot. Genuine analytic outer-cap
ideal marks of the actual old dividing star inside a true Δ_x.
The full old star is disjoint from all compact flowers and standard
cuts; each arm reaches an actual regular equipotential patch.
-/
module
public import GeneralMultibrot.ActualPhaseAStarIdealArcs
public import GeneralMultibrot.ActualAnalyticBoundaryGerm
public import GeneralMultibrot.RigidityExteriorNormalization

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.ActualAnalyticBoundaryGerm
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualOldCriticalGate
noncomputable section
namespace GeneralMultibrot.ActualStarArmCapGerm
set_option maxHeartbeats 2300000

/-- Actual compact obstacle below the outer cap, including complete
radial cuts and their lower/upper endpoints. -/
def bodies {d p q:ℕ} {hd:2≤d} {c:ℂ} {H:ℝ} {X:Set ℂ}
    {Lold:LittleReturn d c p} {Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H) : Set ℂ:=
  (⋃i:Fin p,actualFlower Lnew i)∪⋃i:Fin p,⋃j:Fin (B i).m,(B i).cut j

/-- The entire old global cut system misses the actual compact
obstacles, even the upper cap cut endpoints (they were selected
strictly inside true gates). -/
theorem actual_old_stars_miss_bodies {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H) :
    IsClosed (bodies (Lnew:=Lnew) S B)∧Disjoint (oldCuts d hd c X) (bodies (Lnew:=Lnew) S B) := by
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub
  have hK(i:Fin p):actualFlower Lnew i⊆cell d hd c X H (S.sample i):=(hGeo i).2.2.2.2.2.2
  refine ⟨(isClosed_iUnion_of_finite fun i=>(hGeo i).1.isClosed).union
    (isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun j=>(B i).cutCompact j |>.isClosed),?_⟩
  refine disjoint_left.2 ?_
  intro z hz hB
  rcases hB with hKz|hCut
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hKz
    exact connectedComponentIn_subset _ _ (hK i hi) (Or.inl hz)
  · obtain ⟨i,j,hij⟩:=mem_iUnion₂.1 hCut
    change z∈closure ((B i).R '' cutStrip (B i).h ((B i).r j)) at hij
    rw [(B i).cutExact j] at hij
    rcases hij with hr|hr
    · obtain ⟨w,hw,he⟩:=hr
      have hNO:z∉truncatedCuts d hd c X H:=connectedComponentIn_subset _ _ (he ▸ ((B i).ann.maps hw.1).1)
      exact hNO (Or.inl hz)
    · rcases hr with he|he
      · have hNO:z∉truncatedCuts d hd c X H:=connectedComponentIn_subset _ _ (he.symm ▸ hK i ((B i).lowerMem j))
        exact hNO (Or.inl hz)
      · have hQ:(B i).Q ((B i).r j)∈oldCuts d hd c X:=(mem_singleton_iff.1 he) ▸ hz
        rw [(B i).gateUpper] at hQ
        exact ((B i).gate j).2.2.1.2.2.2.2 _ ((actual_old_cut_phase_iff hd hc.1 hH).1 hQ) ((B i).gateInterior ((B i).gate j))

/-- Explicit genuine holomorphic cap coordinate with right side
pointing inward in Green height. -/
def capMap {d:ℕ} (hd:2≤d) (c:ℂ) (H A:ℝ) (w:ℂ):ℂ:=
  globalChi d hd c (exp ((H:ℂ)+((2*Real.pi*A:ℝ):ℂ)*I-w))

theorem capMap_eq {d:ℕ} (hd:2≤d) (c:ℂ) (H A:ℝ) (w:ℂ) :
    capMap hd c H A w=physicalStrip hd c (H-w.re,A-w.im/(2*Real.pi)) := by
  unfold capMap physicalStrip stripExp
  congr 2
  apply Complex.ext
  · simp [stripComplex]
  · simp [stripComplex]
    have hπ:Real.pi≠0:=Real.pi_ne_zero
    field_simp [hπ]

theorem capMap_holo {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) (H A:ℝ) :
    DifferentiableOn ℂ (capMap hd c H A) {w:ℂ|w.re<H}:=by
  unfold capMap
  apply (globalChi_holomorphic d hd hc).comp (by fun_prop)
  intro w hw
  change 1<‖exp ((H:ℂ)+((2*Real.pi*A:ℝ):ℂ)*I-w)‖
  rw [norm_exp,Real.one_lt_exp_iff]
  simp
  exact hw

/-- The actual old-star arm up to height H lies in its own true
star disk. All compact obstacles are genuinely avoided. -/
theorem actual_old_star_below_disk {d p q:ℕ} {hd:2≤d} {c:ℂ} {H:ℝ} {X:Set ℂ}
    {Lold:LittleReturn d c p} {Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (hMiss:Disjoint (oldCuts d hd c X) (bodies (Lnew:=Lnew) S B))
    (x:↥X)
    (hDisk:((obstacle (Lnew:=Lnew) S B)ᶜ∩star d hd c x.1)∪
      ⋃i:Fin p,⋃j:Fin (B i).m,⋃(_ : ((B i).b j:ℂ)=x.1),(B i).sector j=
      connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1) :
    star d hd c x.1∩{z|greenPotential d c z<H}⊆connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1 := by
  rintro z ⟨hz,hg⟩
  have hNo:z∉bodies (Lnew:=Lnew) S B:=fun he=>disjoint_left.1 hMiss (mem_iUnion₂.2 ⟨x.1,x.2,hz⟩) he
  have hY:z∈(obstacle (Lnew:=Lnew) S B)ᶜ:=by
    rintro ((he|he)|he)
    · exact (not_le_of_gt (show greenPotential d c z<H from hg)) he
    · exact hNo (Or.inl he)
    · exact hNo (Or.inr he)
  rw [←hDisk]
  exact Or.inl ⟨hY,hz⟩

/-- Actual distinct physical cap endpoints admit arbitrarily localized
analytic patches, all inside the correct common star disk on the
positive side. This gives a genuine ideal endpoint of each old ray
from below, with a local reflected germ available for injectivity. -/
theorem actual_star_arm_cap_germ {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X) {ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1) x.1)
    {A:ℝ} (hA:A∈landingAngles d hd c x.1)
    {δ:ℝ} (hδ:0<δ) :
    ∃r>0,∃ R:SideGerm (ψ∘capMap hd c H A) r (-r/2) (r/2) 0,
      capMap hd c H A '' cutSector r (-r/2) (r/2)⊆
        connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1∩ball (physicalStrip hd c (H,A)) δ ∧
      Tendsto (fun t:ℝ=>ψ (physicalStrip hd c (t,A))) (𝓝[<] H) (𝓝 (R.F 0)) := by
  let E:=obstacle (Lnew:=Lnew) S B
  let D:=connectedComponentIn Eᶜ x.1
  let K:=bodies (Lnew:=Lnew) S B
  let P:=capMap hd c H A
  let z0:=physicalStrip hd c (H,A)
  obtain ⟨hK,hMiss⟩:=actual_old_stars_miss_bodies hd hq hc hy hH Lold Lnew O G S N hSub B
  obtain ⟨hE,_,hDisk,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  have hDopen:IsOpen D:=hE.isOpen_compl.connectedComponentIn
  have hStarIn:=actual_old_star_below_disk S B hMiss x (hDisk x).1
  have hRay(t:ℝ)(ht:0<t):physicalStrip hd c (t,A)∈star d hd c x.1:=
    ray_sub_star hd hA ⟨t,ht.le,by simp [completedRay,extendLanding,ht]⟩
  have h0No:z0∉K:=fun hk=>disjoint_left.1 hMiss (mem_iUnion₂.2 ⟨x.1,x.2,hRay H hH⟩) hk
  have hP0:P 0=z0:=by rw [show P 0=physicalStrip hd c (H-0,A-0/(2*Real.pi)) by simpa using capMap_eq hd c H A 0];simp [z0]
  have hPd:=capMap_holo hd hc.1 H A
  have hAt:ContinuousAt P 0:=(hPd.differentiableAt ((isOpen_lt continuous_re continuous_const).mem_nhds (by simpa using hH))).continuousAt
  have hBall:ball z0 δ∩Kᶜ∈𝓝 (P 0):=by rw [hP0];exact (isOpen_ball.inter hK.isOpen_compl).mem_nhds ⟨mem_ball_self hδ,h0No⟩
  obtain ⟨ε,hε,hεM⟩:=Metric.mem_nhds_iff.1 (hAt.tendsto hBall)
  let r:=min (ε/4) (H/4)
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrH:r<H:=by dsimp [r];linarith [min_le_right (ε/4) (H/4)]
  have hrε:2*r<ε:=by dsimp [r];linarith [min_le_left (ε/4) (H/4)]
  have hPBall(w:ℂ)(hw:w∈Ioo (-r) r ×ℂ Ioo (-r) r):P w∈ball z0 δ∩Kᶜ:=by
    obtain ⟨hx,hwY⟩:=mem_reProdIm.1 hw
    have hnorm:‖w‖<ε:=(norm_le_abs_re_add_abs_im w).trans_lt (by
      have hx':|w.re|<r:=abs_lt.2 hx
      have hi':|w.im|<r:=abs_lt.2 hwY
      linarith)
    exact hεM (mem_ball_zero_iff.2 hnorm)
  let V:=cutSector r (-r) r
  have hPdV:DifferentiableOn ℂ P (Ioo (-r) r ×ℂ Ioo (-r) r):=hPd.mono (fun _ hz=>(mem_reProdIm.1 hz).1.2.trans hrH)
  have hPV:MapsTo P V Eᶜ:=by
    intro w hw
    have hwB:=hPBall w (mem_reProdIm.2 ⟨⟨(neg_lt_zero.2 hr).trans hw.1.1,hw.1.2⟩,hw.2⟩)
    have hG:greenPotential d c (P w)=H-w.re:=by
      rw [show P w=physicalStrip hd c (H-w.re,A-w.im/(2*Real.pi)) from capMap_eq hd c H A w,
        physicalStrip_green hd hc.1 (sub_pos.2 (hw.1.2.trans hrH))]
    rintro ((he|he)|he)
    · have h:=show H≤greenPotential d c (P w) from he
      rw [hG] at h
      linarith [hw.1.1]
    · exact hwB.2 (Or.inl he)
    · exact hwB.2 (Or.inr he)
  have hPconn:IsPreconnected (P '' V):=(cutSector_convex _ _ _).isPreconnected.image _
    (hPdV.continuousOn.mono fun _ hw=>mem_reProdIm.2 ⟨⟨(neg_lt_zero.2 hr).trans hw.1.1,hw.1.2⟩,hw.2⟩)
  let w0:ℂ:=(r/2:ℝ)
  have hw0:w0∈V:=by simp [V,w0,cutSector,verticalStrip,hr]
  have hw0D:P w0∈D:=by
    rw [show P w0=physicalStrip hd c (H-r/2,A) by
      rw [show P w0=physicalStrip hd c (H-w0.re,A-w0.im/(2*Real.pi)) from capMap_eq hd c H A w0];simp [w0]]
    apply hStarIn
    have ht:0<H-r/2:=by linarith
    refine ⟨hRay _ ht,?_⟩
    change greenPotential d c (physicalStrip hd c (H-r/2,A))<H
    rw [physicalStrip_green hd hc.1 ht]
    linarith
  have hPVD:MapsTo P V D:=by
    intro w hw
    change P w∈connectedComponentIn Eᶜ x.1
    rw [connectedComponentIn_eq hw0D]
    exact hPconn.subset_connectedComponentIn (show P w0∈P '' V from ⟨w0,hw0,rfl⟩)
      (fun _ ⟨u,hu,he⟩=>he ▸ hPV hu) ⟨w,hw,rfl⟩
  have hxK:x.1∈filledJuliaSet d c:=by
    have he:x.1∈filledJuliaSet d c∩star d hd c x.1:=by
      rw [star_filled_inter hd hc.1 ⟨phaseAngle A,norm_phaseAngle A,hA⟩]
      exact rfl
    exact he.1
  have hPne(w:ℂ)(hw:w∈V):P w≠x.1:=by
    intro he
    have hG:greenPotential d c (P w)=H-w.re:=by
      rw [show P w=physicalStrip hd c (H-w.re,A-w.im/(2*Real.pi)) from capMap_eq hd c H A w,
        physicalStrip_green hd hc.1 (sub_pos.2 (hw.1.2.trans hrH))]
    rw [he,greenPotential_zero_of_mem_filled hd hxK] at hG
    linarith [hw.1.2]
  have hAxis(s:ℝ)(hs:s∈Ioo (-r) r):P ((s:ℂ)*I)∉D:=by
    intro hz
    have hG:greenPotential d c (P ((s:ℂ)*I))=H:=by
      rw [show P ((s:ℂ)*I)=physicalStrip hd c (H-((s:ℂ)*I).re,A-((s:ℂ)*I).im/(2*Real.pi)) from capMap_eq hd c H A _]
      simpa using physicalStrip_green hd hc.1 (c:=c) (q:=(H,A-s/(2*Real.pi))) hH
    have hzY:=connectedComponentIn_subset Eᶜ x.1 hz
    exact hzY (Or.inl (Or.inl (show H≤greenPotential d c (P ((s:ℂ)*I)) by rw [hG])))
  obtain ⟨J⟩:=actual_analytic_boundary_patch_germ (h:=r) (a:= -r) (b:=r) (c:= -r/2) (d:=r/2)
    hDopen hψ hr (by linarith) (by linarith) (by linarith) hPdV hPVD hPne hAxis (s:=0) (by constructor <;> linarith)
  refine ⟨r,hr,J,?_,?_⟩
  · rintro z ⟨w,hw,he⟩
    have hwV:w∈V:=⟨hw.1,⟨by linarith [hw.2.1],by linarith [hw.2.2]⟩⟩
    exact ⟨he ▸ hPVD hwV,he ▸ (hPBall w (mem_reProdIm.2 ⟨⟨(neg_lt_zero.2 hr).trans hw.1.1,hw.1.2⟩,hwV.2⟩)).1⟩
  · let F:=fun t:ℝ=>((H-t:ℝ):ℂ)
    have hFc:Continuous F:=by dsimp [F];fun_prop
    have hF0:F H=(0:ℂ)*I:=by simp [F]
    have hFT:Tendsto F (𝓝[<] H) (𝓝[cutSector r (-r/2) (r/2)] ((0:ℂ)*I)):=by
      refine tendsto_nhdsWithin_iff.2 ⟨by rw [←hF0];exact hFc.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show H-r<H by linarith)] with t ht
      refine ⟨?_,?_⟩
      · change 0<(F t).re∧(F t).re<r
        simp only [F,ofReal_re]
        constructor <;> linarith [ht.1,ht.2]
      · change -r/2<(F t).im∧(F t).im<r/2
        simp only [F,ofReal_im]
        constructor <;> linarith
    have hL:=J.limit.comp hFT
    have hFinal:Tendsto ((ψ∘P)∘F) (𝓝[<] H) (𝓝 (J.F 0)):=by simpa [P,zero_mul] using hL
    refine hFinal.congr' ?_
    filter_upwards with t
    change ψ (P (F t))=ψ (physicalStrip hd c (t,A))
    congr 1
    rw [show P (F t)=physicalStrip hd c (H-(F t).re,A-(F t).im/(2*Real.pi)) from capMap_eq hd c H A _]
    simp [F]

end GeneralMultibrot.ActualStarArmCapGerm
