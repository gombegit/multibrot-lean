/-
Private general-degree Multibrot. Actual bounded-satellite Phase A
star disk, actual global complement of flower obstacles, actual
lower CutCell sector, and genuine global marked end data satisfy
the S5 full canonical flower-width inequality in one common cover.
-/
module
public import GeneralMultibrot.ActualStarFourGlobalWidths

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarIdealArcs GeneralMultibrot.ActualPhaseAStarAlternation
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.ActualStarFourGlobalWidths
open GeneralMultibrot.ActualGlobalFlowerWidth GeneralMultibrot.ActualGlobalFlowerLineOrder
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.SatelliteTwoCoords (chi)
noncomputable section
namespace GeneralMultibrot.ActualPhaseAGlobalStarWidths
set_option maxHeartbeats 2600000

/-- The full physical marked domain used in AL after removing true
next-level flowers, before the standard radial cuts. -/
def flowerComplement {d p:ℕ}{c:ℂ}{q:ℕ}(Lnew:LittleReturn d c (p*q))(H:ℝ):Set ℂ:=
  (outer d c H)ᶜ \ ⋃i:Fin p,actualFlower Lnew i

/-- The genuine selected star disk lies in the actual full global
flower complement, not a separate abstract model. -/
theorem star_disk_in_flowerComplement {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}{Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X):
    connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1⊆flowerComplement Lnew H:=by
  intro z hz
  have hNo:z∉obstacle (Lnew:=Lnew) S B:=connectedComponentIn_subset _ _ hz
  exact ⟨fun h=>hNo (Or.inl (Or.inl h)),fun h=>hNo (Or.inl (Or.inr h))⟩

/-- A true sector assigned to a fixed old star has an underlying
flower index unique among all sectors of that same star: its marked
owner bijection excludes a repeated same-flower side. -/
theorem actual_star_flower_index_injective {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}{Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X):
    Injective (fun a:{a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1}=>a.1.1) := by
  rintro ⟨⟨i,j⟩,hj⟩ ⟨⟨k,l⟩,hl⟩ he
  change i=k at he
  subst k
  change ((B i).b j:ℂ)=x.1 at hj
  change ((B i).b l:ℂ)=x.1 at hl
  have hEq:j=l:=(B i).b.injective (Subtype.ext (hj.trans hl.symm))
  subst l
  rfl

/-- Construct each actual AttachedSide needed by the exact global
lift theorem from the real Phase A CutCell and the previously
constructed common ideal arc. Its mark equals the same true J value. -/
theorem actual_state_selected_attached_side {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X) {ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1) x.1)
    (a:{a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1})
    {P θ φ:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair (actualFlower Lnew a.1.1) φ θ)
    (U:ReflectedOrdinaryEnd θ P h)
    {s:ℝ}(hs:s∈Ioo ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))) {j:ℂ}
    (hJ:Tendsto (ψ ∘ (B a.1.1).R)
      (𝓝[cutSector (B a.1.1).h ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))] ((s:ℂ)*Complex.I)) (𝓝 j)) :
    ∃ M:AttachedSide (flowerComplement Lnew H) (connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1) ψ P h,
      M.mark=j := by
  let D:=connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
  let V:=(B a.1.1).sector a.1.2
  let K:=actualFlower Lnew a.1.1
  obtain ⟨hE,_,hDisk,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  have hDopen:IsOpen D:=hE.isOpen_compl.connectedComponentIn
  have hVD:V⊆D:=by
    intro z hz
    change z∈connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
    rw [←(hDisk x).1]
    exact Or.inr (mem_iUnion₂.2 ⟨a.1.1,a.1.2,mem_iUnion.2 ⟨a.2,hz⟩⟩)
  have hxV:x.1∉V:=by
    rintro ⟨w,hw,he⟩
    have hxΩ:x.1∈cell d hd c X H (S.sample a.1.1):=
      Eq.mp (congrArg (fun z:ℂ=>z∈cell d hd c X H (S.sample a.1.1)) he) ((B a.1.1).ann.maps hw.1).1
    obtain ⟨n,_,hp⟩:=S.oldPeriods x.1 x.2
    have hμ:=hc.2.1 _ _ hp.periodic
    have hself:=star_center_mem (full_phases_finite_nonempty hd hc.1 hp hμ).2
    exact connectedComponentIn_subset _ _ hxΩ (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hself⟩))
  have hKD:Disjoint K D:=by
    refine disjoint_left.2 ?_
    intro z hz hDz
    exact connectedComponentIn_subset _ _ hDz (Or.inl (Or.inr (mem_iUnion.2 ⟨a.1.1,hz⟩)))
  have hK:IsCompact K:=(actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub a.1.1).1
  obtain ⟨SG⟩:=actual_sector_side_germ hDopen hψ (B a.1.1).ann ((B a.1.1).inc _ a.1.2.isLt)
    hK hKD (B a.1.1).low hVD hxV hs
  have hMiss:flowerComplement Lnew H⊆Kᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨a.1.1,he⟩)
  let M:AttachedSide (flowerComplement Lnew H) D ψ P h:={
    K:=K,Ω:=cell d hd c X H (S.sample a.1.1)
    φ:=φ,θ:=θ,R:=(B a.1.1).R
    r:=(B a.1.1).h,a:=(B a.1.1).r a.1.2,b:=(B a.1.1).r (a.1.2+1),s:=s
    exterior:=E,missed:=hMiss,reflected:=U,ann:=(B a.1.1).ann,low:=(B a.1.1).low,inside:=hVD,side:=hs,germ:=SG
  }
  haveI:NeBot (𝓝[cutSector (B a.1.1).h ((B a.1.1).r a.1.2) ((B a.1.1).r (a.1.2+1))] ((s:ℂ)*Complex.I)):=
    mem_closure_iff_nhdsWithin_neBot.1 (sector_side_mem_closure (B a.1.1).ann.pos hs)
  exact ⟨M,tendsto_nhds_unique SG.limit hJ⟩

/-- Fully actual S5 global whole-rectangle product from one Phase A
star state and the actual previously constructed global marked Sys.
The four chosen local ideal points and their circle order are exactly
the ones supplied by actual_state_four_flower_sides_alternate. -/
theorem actual_state_four_global_rectangles_width {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X) {ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1) x.1)
    {P θ φ:Fin p→ℂ→ℂ}{hP:Fin p→ℝ}
    (HSys:Sys (flowerComplement Lnew H) (fun i:Fin p=>𝓝ˢ (actualFlower Lnew i)) P hP)
    (E:∀i:Fin p,ExteriorPair (actualFlower Lnew i) (φ i) (θ i))
    (U:∀i:Fin p,ReflectedOrdinaryEnd (θ i) (P i) (hP i))
    (base:Fin p)
    (i:Fin 4→{a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1})(hi:Injective i)
    (s:Fin 4→ℝ)
    (hs:∀k:Fin 4,s k∈Ioo ((B (i k).1.1).r (i k).1.2) ((B (i k).1.1).r ((i k).1.2+1)))
    (j:Fin 4→ℂ)
    (hJ:∀k:Fin 4,Tendsto (ψ ∘ (B (i k).1.1).R)
      (𝓝[cutSector (B (i k).1.1).h ((B (i k).1.1).r (i k).1.2) ((B (i k).1.1).r ((i k).1.2+1))] ((s k:ℂ)*Complex.I)) (𝓝 (j k)))
    (hOrder:∃a b c d:ℝ,phaseAngle a=j 0∧phaseAngle b=j 1∧phaseAngle c=j 2∧phaseAngle d=j 3∧
      a<b∧a<c∧a<d∧b<a+1∧c<a+1∧d<a+1∧((b<c∧c<d)∨(d<c∧c<b))) :
    let e:=fun k:Fin 4=>(i k).1.1
    ∃ L:ℂ→ℂ,∃T T':Fin 4→ℂ→ℂ,
      ∃W:∀k:Fin 4,Lift (P (e k)) (P base) (hP (e k)) (hP base) (T k) (T' k),
      ∃v:Fin 4→ℝ,
      DifferentiableOn ℂ L disk∧MapsTo L disk (CanonicalQuadCore.S (hP base))∧
      (∀z∈connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1,P base (L (ψ z))=z)∧
      (∀k:Fin 4,Tendsto (chi ∘ se (hP base) ∘ L) (𝓝[disk] (j k))
        (𝓝 (chi ((hpEndMark HSys (W k) (v k):ℝ):ℂ))))∧
      RealLinked (hpEndMark HSys (W 0) (v 0)) (hpEndMark HSys (W 2) (v 2))
        (hpEndMark HSys (W 1) (v 1)) (hpEndMark HSys (W 3) (v 3))∧
      ∀ (C:Rec (global_pair_arc HSys (W 0) (W 2)
            ((actual_star_flower_index_injective S B x).comp hi |>.ne (by decide : (0:Fin 4)≠2))))
        (D:Rec (global_pair_arc HSys (W 1) (W 3)
            ((actual_star_flower_index_injective S B x).comp hi |>.ne (by decide : (1:Fin 4)≠3)))),
        C.W*D.W≤1 := by
  let D:=connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
  let e:=fun k:Fin 4=>(i k).1.1
  have he:Injective e:=(actual_star_flower_index_injective S B x).comp hi
  obtain ⟨hE,_,_,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  have hD:IsOpen D:=hE.isOpen_compl.connectedComponentIn
  have hDY:D⊆flowerComplement Lnew H:=star_disk_in_flowerComplement S B x
  have hEach(k:Fin 4):∃M:AttachedSide (flowerComplement Lnew H) D ψ (P (e k)) (hP (e k)),M.mark=j k:=
    actual_state_selected_attached_side hd hq hc hy hH Lold Lnew O G S N hSub B x hψ (i k)
      (E (e k)) (U (e k)) (hs k) (hJ k)
  choose M hM using hEach
  have hO:∃a b c d:ℝ,phaseAngle a=(M 0).mark∧phaseAngle b=(M 1).mark∧
      phaseAngle c=(M 2).mark∧phaseAngle d=(M 3).mark∧a<b∧a<c∧a<d∧
      b<a+1∧c<a+1∧d<a+1∧((b<c∧c<d)∨(d<c∧c<b)):=by
    simpa only [hM 0,hM 1,hM 2,hM 3] using hOrder
  obtain ⟨L,T,T',W,v,hLd,hLm,hLz,hLim,hReal,hWidth⟩:=
    actual_four_attached_sides_global_widths HSys base hD hDY hψ e he M hO
  refine ⟨L,T,T',W,v,hLd,hLm,hLz,?_,hReal,hWidth⟩
  intro k
  rw [←hM k]
  exact hLim k

end GeneralMultibrot.ActualPhaseAGlobalStarWidths
