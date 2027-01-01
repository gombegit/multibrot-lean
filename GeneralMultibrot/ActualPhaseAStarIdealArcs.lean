/-
Private general-degree Multibrot. The actual bounded-satellite
star disk now carries one common normalized Riemann chart, with
the FULL true ideal arc of every attached true flower sector.
Distinct arcs are physically calibrated and disjoint.
-/
module
public import GeneralMultibrot.ActualPhaseAStarDiskSetup
public import GeneralMultibrot.ActualStarDiskIdealArcs

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarIdealArcs
set_option maxHeartbeats 2200000

/-- Consecutive real cut phases cover at most one exact full turn. -/
theorem CutCell.side_width_le_one {d:ℕ} {hd:2≤d} {c:ℂ} {X Ω K:Set ℂ} {H:ℝ}
    (B:CutCell hd c X Ω K H) (j:Fin B.m) : B.r (j+1)≤B.r j+1 := by
  have hm:∀ i k : ℕ, i ≤ k → k ≤ B.m → B.r i ≤ B.r k:=by
    intro i k
    induction k with
    | zero=>
      intro h _
      have he:i=0:=by omega
      rw [he]
    | succ k ih=>
      intro hik hk
      by_cases he:i=k+1
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (B.inc k (by omega)).le
  have h0:=hm 0 j (Nat.zero_le _) j.isLt.le
  have h1:=hm (j.val+1) B.m (by omega) le_rfl
  rw [B.period] at h1
  linarith

/-- Actual common star disk ideal side charts without choosing
any schematic interval, any point representative of a side, or an
unproved local-connectivity extension. -/
theorem actual_state_star_ideal_arcs {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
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
    ∃(ψ:ℂ→ℂ)(J:I→ℝ→ℂ),
      TauCeti.IsNormalizedRiemannMapOn ψ D x.1∧
      (∀a:I,ContinuousOn (J a) (A a)∧InjOn (J a) (A a)∧
        (∀s∈A a,‖J a s‖=1∧Tendsto (ψ∘(B a.1.1).R)
          (𝓝[cutSector (B a.1.1).h ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))] ((s:ℂ)*Complex.I)) (𝓝 (J a s)))∧
        (∀s∈A a,∃W:Set ℂ,IsOpen W∧J a s∈W∧W∩{z:ℂ|‖z‖=1}⊆J a '' A a))∧
      Pairwise (fun a b:I=>Disjoint (J a '' A a) (J b '' A b)) := by
  classical
  dsimp only
  let E:=obstacle (Lnew:=Lnew) S B
  let D:=connectedComponentIn Eᶜ x.1
  let I:={a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1}
  let A:=fun a:I=>Ioo ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))
  let V:=fun a:I=>(B a.1.1).sector a.1.2
  obtain ⟨hE,hEc,hD,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  have hDsc:IsSimplyConnected D:=by
    change IsSimplyConnected (connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1)
    rw [←(hD x).1]
    exact (hD x).2
  have hDopen:IsOpen D:=hE.isOpen_compl.connectedComponentIn
  have hxD:x.1∈D:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hDsc.isPathConnected.nonempty)
  have hDne:D≠univ:=by
    intro he
    obtain ⟨z,hz⟩:=hEc.nonempty
    have hzD:z∈D:=he.symm ▸ (show z∈(univ:Set ℂ) from mem_univ z)
    have hNot:z∉E:=connectedComponentIn_subset Eᶜ x.1 hzD
    exact hNot hz
  obtain ⟨ψ,hψ,_⟩:=TauCeti.riemannMapping_normalized hDopen hDsc hDne hxD
  have hVD(a:I):V a⊆D:=by
    intro z hz
    change z∈connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
    rw [←(hD x).1]
    exact Or.inr (mem_iUnion₂.2 ⟨a.1.1,a.1.2,mem_iUnion.2 ⟨a.2,hz⟩⟩)
  have hxV(a:I):x.1∉V a:=by
    rintro ⟨w,hw,he⟩
    have hxΩ:x.1∈cell d hd c X H (S.sample a.1.1):=
      Eq.mp (congrArg (fun z:ℂ=>z∈cell d hd c X H (S.sample a.1.1)) he) ((B a.1.1).ann.maps hw.1).1
    obtain ⟨n,_,hp⟩:=S.oldPeriods x.1 x.2
    have hμ:=hc.2.1 _ _ hp.periodic
    have hself:=star_center_mem (full_phases_finite_nonempty hd hc.1 hp hμ).2
    exact connectedComponentIn_subset _ _ hxΩ (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hself⟩))
  have hKD(i:Fin p):Disjoint (actualFlower Lnew i) D:=by
    refine disjoint_left.2 ?_
    intro z hz hDz
    exact connectedComponentIn_subset _ _ hDz (Or.inl (Or.inr (mem_iUnion.2 ⟨i,hz⟩)))
  have hK(i:Fin p):IsCompact (actualFlower Lnew i):=(actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub i).1
  have hG(a:I)(s:ℝ)(hs:s∈A a):Nonempty (SideGerm (ψ∘(B a.1.1).R) (B a.1.1).h
      ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1)) s):=
    actual_sector_side_germ hDopen hψ (B a.1.1).ann ((B a.1.1).inc _ a.1.2.isLt)
      (hK a.1.1) (hKD a.1.1) (B a.1.1).low (hVD a) (hxV a) hs
  have hInj(a:I):InjOn (ψ∘(B a.1.1).R)
      (cutSector (B a.1.1).h ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))):=
    hψ.bijOn.injOn.comp
      (actual_univalent_cut_sector (B a.1.1).ann ((B a.1.1).inc _ a.1.2.isLt)
        (CutCell.side_width_le_one (B a.1.1) a.1.2) (B a.1.1).fibers).1
      (fun _ hz=>hVD a ⟨_,hz,rfl⟩)
  have hEach(a:I):=actual_ideal_side_arc (B a.1.1).ann.pos (hInj a) (hG a)
  choose J hJ using hEach
  have hVdis:Pairwise (fun a b:I=>Disjoint (V a) (V b)):=by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,l⟩,hk⟩ hne
    by_cases he:i=k
    · subst k
      exact (B i).sectorDisjoint (fun e=>hne (Subtype.ext (by change j=l at e;subst l;rfl)))
    · exact disjoint_left.2 (fun z hz hw=>by
        obtain ⟨u,hu,he'⟩:=hz
        obtain ⟨v,hv,hv'⟩:=hw
        exact disjoint_left.1 (S.disjoint he) (he' ▸ ((B i).ann.maps hu.1).1) (hv' ▸ ((B k).ann.maps hv.1).1))
  refine ⟨ψ,J,hψ,hJ,?_⟩
  intro a b hne
  refine disjoint_left.2 ?_
  rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  obtain ⟨Ga⟩:=hG a s hs
  obtain ⟨Gb⟩:=hG b t ht
  have haEq:J a s=Ga.F ((s:ℂ)*Complex.I):=by
    haveI : NeBot (𝓝[cutSector (B a.1.1).h ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))] ((s:ℂ)*Complex.I)):=
      mem_closure_iff_nhdsWithin_neBot.1 (sector_side_mem_closure (B a.1.1).ann.pos hs)
    exact tendsto_nhds_unique ((hJ a).2.2.1 s hs).2 Ga.limit
  have hbEq:J b t=Gb.F ((t:ℂ)*Complex.I):=by
    haveI : NeBot (𝓝[cutSector (B b.1.1).h ((B b.1.1).r b.1.2) ((B b.1.1).r (b.1.2+1))] ((t:ℂ)*Complex.I)):=
      mem_closure_iff_nhdsWithin_neBot.1 (sector_side_mem_closure (B b.1.1).ann.pos ht)
    exact tendsto_nhds_unique ((hJ b).2.2.1 t ht).2 Gb.limit
  exact actual_disjoint_sector_ideal_limits Ga Gb (show (B a.1.1).R '' _⊆V a from Subset.rfl)
    (show (B b.1.1).R '' _⊆V b from Subset.rfl) (hVD a) (hVD b) (hVdis hne) hψ.bijOn.injOn
    (haEq.symm.trans (he.symm.trans hbEq))

end GeneralMultibrot.ActualPhaseAStarIdealArcs
