/-
Private general-degree Multibrot. Exact S5 alternation: genuine old
adjacent cells determine true consecutive physical sectors; four
attached full ideal flower arcs in alternating physical positions
alternate on the ideal circle of the actual common star disk.
-/
module
public import GeneralMultibrot.ActualCircleAlternation
public import GeneralMultibrot.ActualArbitraryPairTwoSided
public import GeneralMultibrot.ActualPhaseAStarVisits

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarIdealArcs GeneralMultibrot.ActualPhaseAStarIdealCalibration
open GeneralMultibrot.ActualCircleAlternation
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualArbitraryPairTwoSided GeneralMultibrot.ActualAdjacentStarCellRefinement
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualHybridAttachmentInjection GeneralMultibrot.ActualCharacteristicSectorCore
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarAlternation
set_option maxHeartbeats 3000000

/-- Every true adjacent host is located in a genuine full consecutive
gap of the old star, not an auxiliary cyclic label. -/
theorem actual_state_cell_has_physical_gap {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} {X:Set ℂ}
    {Lold:LittleReturn d c p} (S:CellSystem hd c H Lold X)
    (x:↥X) (i:Fin p) :
    ∃ A B:ℝ,NextGap (landingAngles d hd c x.1) A B∧B<A+1∧
      cell d hd c X H (S.sample i)⊆inside hd c x.1 A B := by
  obtain ⟨n,hn,hp⟩:=S.oldPeriods x.1 x.2
  have hμ:=hc.2.1 x.1 n hp.periodic
  obtain ⟨a,b,ha,hb,hne⟩:=S.oldDividing x.1 x.2
  have hs:S.sample i∉star d hd c x.1:=fun hz=>S.sampleFree i (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hz⟩))
  obtain ⟨A,B,hGap,hB1,hS⟩:=actual_point_inside_adjacent_star_sector hd (show 0<p by omega)
    hc.1 hp hμ ha hb hne ((S.oldFullReturn x.1 x.2).2 a ha) hs
  have hpair:cut hd c x.1 A B⊆star d hd c x.1:=union_subset (ray_sub_star hd hGap.1) (ray_sub_star hd hGap.2.1)
  refine ⟨A,B,hGap,hB1,?_⟩
  change cell d hd c X H (S.sample i)⊆connectedComponentIn (cut hd c x.1 A B)ᶜ _
  change S.sample i∈connectedComponentIn (cut hd c x.1 A B)ᶜ _ at hS
  rw [connectedComponentIn_eq hS]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (S.sampleFree i))
    (fun z hz he=>connectedComponentIn_subset _ _ hz (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hpair he⟩)))

/-- The actual ideal circle points from four distinct ordered physical
flower sectors alternate. All four points are arbitrary interior
points of their full lower ordinary arcs, as required for S5. -/
theorem actual_state_four_flower_sides_alternate {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X) :
    let E:=obstacle (Lnew:=Lnew) S B
    let D:=connectedComponentIn Eᶜ x.1
    let I:={a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1}
    let A:=fun a:I=>Ioo ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))
    let V:=fun a:I=>(B a.1.1).sector a.1.2
    ∃(ψ:ℂ→ℂ)(J:I→ℝ→ℂ),
      TauCeti.IsNormalizedRiemannMapOn ψ D x.1∧
      (∀a:I,ContinuousOn (J a) (A a)∧InjOn (J a) (A a)∧
        (∀s∈A a,‖J a s‖=1∧Tendsto (ψ∘(B a.1.1).R)
          (𝓝[cutSector (B a.1.1).h ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))] ((s:ℂ)*Complex.I)) (𝓝 (J a s)))∧
        (∀s∈A a,∃W:Set ℂ,IsOpen W∧J a s∈W∧W∩{z:ℂ|‖z‖=1}⊆J a '' A a))∧
      Pairwise (fun a b:I=>Disjoint (J a '' A a) (J b '' A b))∧
      (∀a:I,∃ P Q:ℝ,NextGap (landingAngles d hd c x.1) P Q∧Q<P+1∧V a⊆inside hd c x.1 P Q)∧
      (∀ (a b e f:I),a≠b→a≠e→a≠f→b≠e→b≠f→e≠f→
        ∀P Q:Fin 4→ℝ,
        (∀i:Fin 4,NextGap (landingAngles d hd c x.1) (P i) (Q i)∧Q i<P i+1)→
        P 0<P 1→P 1<P 2→P 2<P 3→P 3<P 0+1→
        V a⊆inside hd c x.1 (P 0) (Q 0)→V b⊆inside hd c x.1 (P 1) (Q 1)→
        V e⊆inside hd c x.1 (P 2) (Q 2)→V f⊆inside hd c x.1 (P 3) (Q 3)→
        ∀s∈A a,∀t∈A b,∀u∈A e,∀v∈A f,
        ∃ α β γ δ:ℝ,phaseAngle α=J a s∧phaseAngle β=J b t∧
          phaseAngle γ=J e u∧phaseAngle δ=J f v∧
          α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧
          ((β<γ∧γ<δ)∨(δ<γ∧γ<β))) := by
  classical
  dsimp only
  let D:=connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
  let I:={a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1}
  let A:=fun a:I=>Ioo ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))
  let V:=fun a:I=>(B a.1.1).sector a.1.2
  obtain ⟨ψ,J,hψ,hJ,hDis⟩:=actual_state_star_ideal_arcs hd hq hc hy hH Lold Lnew O G S N hSub B x
  obtain ⟨_,_,hDisk,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  have hVD(a:I):V a⊆D:=by
    intro z hz
    change z∈connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
    rw [←(hDisk x).1]
    exact Or.inr (mem_iUnion₂.2 ⟨a.1.1,a.1.2,mem_iUnion.2 ⟨a.2,hz⟩⟩)
  have hGap(a:I):∃P Q:ℝ,NextGap (landingAngles d hd c x.1) P Q∧Q<P+1∧V a⊆inside hd c x.1 P Q:=by
    obtain ⟨P,Q,hG,hQ,hΩ⟩:=actual_state_cell_has_physical_gap hd hc S x a.1.1
    refine ⟨P,Q,hG,hQ,?_⟩
    rintro z ⟨w,hw,rfl⟩
    exact hΩ (((B a.1.1).ann.maps hw.1).1)
  refine ⟨ψ,J,hψ,hJ,hDis,hGap,?_⟩
  intro a b e f hab hae haf hbe hbf hef P Q hPQ h01 h12 h23 h30 ha hb he hf s hs t ht u hu v hv
  have hEndLe {i:Fin 4}{R:ℝ}(hR:R∈landingAngles d hd c x.1)(hPR:P i<R):Q i≤R:=by
    by_contra! hn
    exact (hPQ i).1.2.2.2.2 R hR ⟨hPR,hn⟩
  have hQ01:=hEndLe (i:=0) (hPQ 1).1.1 h01
  have hQ12:=hEndLe (i:=1) (hPQ 2).1.1 h12
  have hQ23:=hEndLe (i:=2) (hPQ 3).1.1 h23
  have hP0sh:P 0+1∈landingAngles d hd c x.1:=by simpa only [Int.cast_one] using landingAngles_add_int (hPQ 0).1.1 (1:ℤ)
  have hQ30:=hEndLe (i:=3) hP0sh h30
  have hOut (M L:ℝ):inside hd c x.1 L (M+1)=outside hd c x.1 M L:=opposite_sector_eq hd c x.1 M L
  have hNest {i:Fin 4}{M L:ℝ}(hML:M<L)(hL1:L<M+1)
      (hM:M∈landingAngles d hd c x.1)(hL:L∈landingAngles d hd c x.1)
      (hMa:M≤P i)(hQL:Q i≤L):inside hd c x.1 (P i) (Q i)⊆inside hd c x.1 M L:=
    actual_adjacent_gap_inside_arbitrary_pair hd hc.1 hML hL1 hM hL (hPQ i).1 (hPQ i).2 hMa hQL
  have ha1:V a⊆inside hd c x.1 (P 0) (P 2):=ha.trans (hNest (h01.trans h12) (by linarith) (hPQ 0).1.1 (hPQ 2).1.1 le_rfl (hQ01.trans h12.le))
  have hb1:V b⊆inside hd c x.1 (P 0) (P 2):=hb.trans (hNest (h01.trans h12) (by linarith) (hPQ 0).1.1 (hPQ 2).1.1 h01.le hQ12)
  have he1:V e⊆outside hd c x.1 (P 0) (P 2):=by
    rw [←hOut]
    exact he.trans (hNest (by linarith) (by linarith) (hPQ 2).1.1 hP0sh le_rfl (hQ23.trans h30.le))
  have hf1:V f⊆outside hd c x.1 (P 0) (P 2):=by
    rw [←hOut]
    exact hf.trans (hNest (by linarith) (by linarith) (hPQ 2).1.1 hP0sh h23.le hQ30)
  have hb2:V b⊆inside hd c x.1 (P 1) (P 3):=hb.trans (hNest (h12.trans h23) (by linarith) (hPQ 1).1.1 (hPQ 3).1.1 le_rfl (hQ12.trans h23.le))
  have he2:V e⊆inside hd c x.1 (P 1) (P 3):=he.trans (hNest (h12.trans h23) (by linarith) (hPQ 1).1.1 (hPQ 3).1.1 h12.le hQ23)
  have hP1sh:P 1+1∈landingAngles d hd c x.1:=by simpa only [Int.cast_one] using landingAngles_add_int (hPQ 1).1.1 (1:ℤ)
  have hf2:V f⊆outside hd c x.1 (P 1) (P 3):=by
    rw [←hOut]
    exact hf.trans (hNest (by linarith) (by linarith) (hPQ 3).1.1 hP1sh le_rfl (hQ30.trans (by linarith)))
  have hGapSh:NextGap (landingAngles d hd c x.1) (P 0+1) (Q 0+1):=by
    simpa only [Int.cast_one] using nextGap_shift (fun _ hz k=>landingAngles_add_int hz k) (hPQ 0).1 (1:ℤ)
  have hshift:inside hd c x.1 (P 0+1) (Q 0+1)=inside hd c x.1 (P 0) (Q 0):=by
    simpa only [Int.cast_one] using inside_shift hd c x.1 (P 0) (Q 0) (1:ℤ)
  have ha2:V a⊆outside hd c x.1 (P 1) (P 3):=by
    rw [←hOut]
    apply ha.trans
    rw [←hshift]
    exact actual_adjacent_gap_inside_arbitrary_pair hd hc.1 (by linarith) (by linarith) (hPQ 3).1.1 hP1sh
      hGapSh (by linarith [(hPQ 0).2]) h30.le (by linarith)
  have hSide {U F:Set ℂ}(hF:closure (ψ '' (D∩U))∩sphere (0:ℂ) 1⊆F)(g:I)(hg:V g⊆U):J g '' A g⊆F:=
    actual_ideal_arc_in_calibrated_side (J:=0) (B g.1.1).ann.pos
      (fun _ hz=>⟨hVD g hz,hg hz⟩) hF (hJ g).2.2.1
  have hOpen(g:I):∀z∈J g '' A g,∃W:Set ℂ,IsOpen W∧z∈W∧W∩{z:ℂ|‖z‖=1}⊆J g '' A g:=by
    rintro z ⟨r,hr,rfl⟩
    exact (hJ g).2.2.2 r hr
  have hCal {l r:ℝ}(hlr:l<r)(hr1:r<l+1)(hl:l∈landingAngles d hd c x.1)(hr:r∈landingAngles d hd c x.1):
      ∃ L R:Set ℂ,IsPreconnected L∧IsPreconnected R∧L⊆sphere (0:ℂ) 1∧R⊆sphere (0:ℂ) 1∧
        (∀g:I,V g⊆inside hd c x.1 l r→J g '' A g⊆L∧Disjoint (J g '' A g) R)∧
        (∀g:I,V g⊆outside hd c x.1 l r→J g '' A g⊆R∧Disjoint (J g '' A g) L):=by
    obtain ⟨m,n,hmn,hm,hn,α,β,hα,hβ,hCov,hInter,hU,hW⟩:=
      actual_state_ideal_pair_calibration hd hq hc hy hH Lold Lnew O G S N hSub B x hψ hlr hr1 hl hr
    refine ⟨range α,range β,isPreconnected_range α.continuous,isPreconnected_range β.continuous,
      hCov ▸ subset_union_left,hCov ▸ subset_union_right,?_,?_⟩
    · intro g hg
      have hL:=hSide hU g hg
      refine ⟨hL,disjoint_left.2 ?_⟩
      have hNo:=open_circle_side_avoids_ends hm hn hmn α β hβ hCov hInter hL (hOpen g)
      intro z hz hw
      exact disjoint_left.1 hNo hz (hInter ▸ (show z∈range α∩range β from ⟨hL hz,hw⟩))
    · intro g hg
      have hR:=hSide hW g hg
      refine ⟨hR,disjoint_left.2 ?_⟩
      have hNo:=open_circle_side_avoids_ends hn hm hmn.symm β α hα
        (by rw [union_comm];exact hCov) (by rw [inter_comm,hInter];ext z;simp [or_comm]) hR (hOpen g)
      intro z hz hw
      have hzE:z∈({m,n}:Set ℂ):=hInter ▸ (show z∈range α∩range β from ⟨hw,hR hz⟩)
      exact disjoint_left.1 hNo hz (by simpa [or_comm] using hzE)
  obtain ⟨L,R,hL,hR,hLn,hRn,hU,hW⟩:=hCal (h01.trans h12) (by linarith) (hPQ 0).1.1 (hPQ 2).1.1
  obtain ⟨L',R',hL',hR',hLn',hRn',hU',hW'⟩:=hCal (h12.trans h23) (by linarith) (hPQ 1).1.1 (hPQ 3).1.1
  have hsJ:J a s∈J a '' A a:=⟨s,hs,rfl⟩
  have htJ:J b t∈J b '' A b:=⟨t,ht,rfl⟩
  have huJ:J e u∈J e '' A e:=⟨u,hu,rfl⟩
  have hvJ:J f v∈J f '' A f:=⟨v,hv,rfl⟩
  have hNe {i j:I}(hij:i≠j){r w:ℝ}(hr:r∈A i)(hw:w∈A j):J i r≠J j w:=fun h=>
    disjoint_left.1 (hDis hij) ⟨r,hr,rfl⟩ ⟨w,hw,h.symm⟩
  exact actual_alternating_from_two_separations ((hJ a).2.2.1 s hs).1 ((hJ b).2.2.1 t ht).1
    ((hJ e).2.2.1 u hu).1 ((hJ f).2.2.1 v hv).1
    (hNe hab hs ht) (hNe hae hs hu) (hNe haf hs hv) (hNe hbe ht hu) (hNe hbf ht hv) (hNe hef hu hv)
    hL hR' hLn hRn'
    ((hU a ha1).1 hsJ) ((hU b hb1).1 htJ)
    (fun h=>disjoint_left.1 (hW e he1).2 huJ h) (fun h=>disjoint_left.1 (hW f hf1).2 hvJ h)
    ((hW' a ha2).1 hsJ) ((hW' f hf2).1 hvJ)
    (fun h=>disjoint_left.1 (hU' b hb2).2 htJ h) (fun h=>disjoint_left.1 (hU' e he2).2 huJ h)

end GeneralMultibrot.ActualPhaseAStarAlternation
