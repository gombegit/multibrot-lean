/-
Private general-degree Multibrot AL6.6. The actual Phase A old
hosts and their chosen canonical gate cuts give a finite family
of genuinely proper embedded lines in the original next-flower
complement. Exact disjointness comes from true old-host separation
and the complete annular integer-deck fibers. Its range union is
EXACTLY the part of the physical obstacle lying in that surface.
-/
module
public import GeneralMultibrot.ActualStandardRadialEmbedding
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualStandardRadialEmbedding
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStandardCutLines
set_option maxHeartbeats 2000000

/-- Genuine radial standard cuts: two different gates of one
physical host give disjoint open cuts by the actual one-turn
order and exact deck fibers. -/
theorem actual_cutcell_open_cuts_disjoint {d:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X Ω K:Set ℂ}
    (B:CutCell hd c X Ω K H):Pairwise fun i j:Fin B.m=>Disjoint
      (B.R '' cutStrip B.h (B.r i)) (B.R '' cutStrip B.h (B.r j)):=by
  have hmono:∀i j:ℕ,i≤j→j≤B.m→B.r i≤B.r j:=by
    intro i j
    induction j with
    | zero =>
      intro hij _
      have he:i=0:=by omega
      rw [he]
    | succ j ih =>
      intro hij hjm
      rcases hij.eq_or_lt with he|hlt
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (B.inc j (by omega)).le
  have hlo(i:Fin B.m):B.r 0≤B.r i:=hmono 0 i (Nat.zero_le _) i.isLt.le
  have hhi(i:Fin B.m):B.r i<B.r 0+1:=by
    rw [←B.period]
    exact (B.inc i i.isLt).trans_le (hmono _ _ (by omega) le_rfl)
  have hstrict(i j:Fin B.m)(hij:i<j):B.r i<B.r j:=(B.inc i i.isLt).trans_le (hmono _ _ (by omega) j.isLt.le)
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  obtain ⟨n,hn⟩:=B.fibers _ hz.1 _ hw.1 he.symm
  have hN:=congrArg Complex.im hn
  simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,mul_one,mul_zero,add_zero,hz.2,hw.2] at hN
  have hBounds:(-1:ℝ)<n∧(n:ℝ)<1:=⟨by linarith [hlo i,hlo j,hhi i,hhi j],by linarith [hlo i,hlo j,hhi i,hhi j]⟩
  have hn0:n=0:=by
    have hl : (-1:ℤ)<n:=by exact_mod_cast hBounds.1
    have hu : n<(1:ℤ):=by exact_mod_cast hBounds.2
    omega
  rw [hn0,Int.cast_zero,add_zero] at hN
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact (hstrict i j hlt).ne hN.symm
  · exact (hstrict j i hlt).ne hN

/-- The actual finite complete standard line family for Phase A,
inside the genuine global complement before cutting. -/
theorem actual_state_complete_standard_lines {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H):
    let Y:=flowerComplement Lnew H
    let J:=Σi:Fin p,Fin (B i).m
    ∃ℓ:J→ℝ→Y,(∀a,IsClosedEmbedding (ℓ a))∧
      (∀a,Subtype.val '' range (ℓ a)=(B a.1).R '' cutStrip (B a.1).h ((B a.1).r a.2))∧
      (∀a b,a≠b→Disjoint (range (ℓ a)) (range (ℓ b)))∧
      (⋃a,range (ℓ a))=(Subtype.val:Y→ℂ) ⁻¹' (obstacle (Lnew:=Lnew) S B):=by
  classical
  dsimp only
  let Y:=flowerComplement Lnew H
  let J:=Σi:Fin p,Fin (B i).m
  let Ω:=fun i:Fin p=>cell d hd c X H (S.sample i)
  let K:=fun i:Fin p=>actualFlower Lnew i
  let C:=fun a:J=>(B a.1).R '' cutStrip (B a.1).h ((B a.1).r a.2)
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub
  have hKO(i:Fin p):K i⊆Ω i:=(hGeo i).2.2.2.2.2.2
  have hΩfree(i:Fin p):Ω i⊆(truncatedCuts d hd c X H)ᶜ:=connectedComponentIn_subset _ _
  have hCSub(a:J):C a⊆Ω a.1\K a.1:=by
    rintro _ ⟨z,hz,rfl⟩;exact (B a.1).ann.maps hz.1
  have hCY(a:J):C a⊆Y:=by
    intro z hz
    obtain ⟨hzO,hzK⟩:=hCSub a hz
    refine ⟨fun he=>hΩfree a.1 hzO (Or.inr he),?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    by_cases he:j=a.1
    · exact hzK (he ▸ hj)
    · exact disjoint_left.1 (S.disjoint he) (hKO j hj) hzO
  have hUp(a:J):(B a.1).Q ((B a.1).r a.2)∈outer d c H:=by
    rw [(B a.1).gateUpper a.2]
    change H≤greenPotential d c (physicalStrip hd c (H,(B a.1).gatePoint ((B a.1).gate a.2)))
    rw [physicalStrip_green hd hc.1 hH]
  have hEach(a:J):∃ℓ:ℝ→Y,IsClosedEmbedding ℓ∧(Subtype.val:Y→ℂ) '' range ℓ=C a:=by
    let T:=B a.1
    have hLo:T.lower a.2∉Y:=fun h=>h.2 (mem_iUnion.mpr ⟨a.1,T.lowerMem a.2⟩)
    have hHi:T.Q (T.r a.2)∉Y:=fun h=>h.1 (hUp a)
    have hne:T.lower a.2≠T.Q (T.r a.2):=fun he=>hΩfree a.1 (hKO a.1 (T.lowerMem a.2)) (Or.inr (he.symm ▸ hUp a))
    exact actual_standard_radial_closedEmbedding T.ann (S.jordan a.1).isBounded T.fibers hne hLo hHi (hCY a) (T.lowerLimit a.2) (T.Qlimit _)
  choose ℓ hℓ hRange using hEach
  have hDis(a b:J)(hne:a≠b):Disjoint (C a) (C b):=by
    by_cases he:a.1=b.1
    · cases a with
      | mk i j=>
        cases b with
        | mk k l=>
          change i=k at he
          subst k
          exact actual_cutcell_open_cuts_disjoint (B i) (fun e=>hne (by change j=l at e;subst l;rfl))
    · exact (S.disjoint he).mono ((hCSub a).trans diff_subset) ((hCSub b).trans diff_subset)
  refine ⟨ℓ,hℓ,hRange,?_,?_⟩
  · intro a b hne
    refine disjoint_left.2 fun v hv hw=>?_ 
    have hVa:(v:ℂ)∈C a:=hRange a ▸ mem_image_of_mem _ hv
    have hVb:(v:ℂ)∈C b:=hRange b ▸ mem_image_of_mem _ hw
    exact disjoint_left.1 (hDis a b hne) hVa hVb
  · ext v
    constructor
    · intro hv
      obtain ⟨a,ha⟩:=mem_iUnion.1 hv
      have hVa:(v:ℂ)∈C a:=hRange a ▸ mem_image_of_mem _ ha
      exact Or.inr (mem_iUnion₂.2 ⟨a.1,a.2,subset_closure hVa⟩)
    · intro hv
      rcases hv with h|h
      · rcases h with h|h
        · exact (v.2.1 h).elim
        · exact (v.2.2 h).elim
      · obtain ⟨i,j,hij⟩:=mem_iUnion₂.1 h
        change (v:ℂ)∈closure ((B i).R '' cutStrip (B i).h ((B i).r j)) at hij
        rw [(B i).cutExact j] at hij
        rcases hij with hi|hi
        · have ha:(v:ℂ)∈C ⟨i,j⟩:=hi
          obtain ⟨w,hw,he⟩:=(hRange ⟨i,j⟩).symm ▸ ha
          exact mem_iUnion.2 ⟨⟨i,j⟩,(Subtype.ext he) ▸ hw⟩
        · rcases hi with hi|hi
          · exact (v.2.2 (mem_iUnion.2 ⟨i,hi.symm ▸ (B i).lowerMem j⟩)).elim
          · exact (v.2.1 ((mem_singleton_iff.mp hi).symm ▸ hUp ⟨i,j⟩)).elim

end GeneralMultibrot.ActualPhaseAStandardCutLines
