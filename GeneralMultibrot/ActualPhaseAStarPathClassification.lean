/-
Private general-degree Multibrot AL6.6/S1. Any actual landed
path avoiding the entire true standard-cut system has its
interior in exactly ONE actual star disk. Both true endpoint
flowers are adjacent to that same physical star, because each
annular cut sector lies in its own old host; no schematic
class-to-star assignment or global Julia LC is assumed.
-/
module
public import GeneralMultibrot.ActualPhaseAStarDiskSetup

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarPathClassification
set_option maxHeartbeats 1800000

/-- Explicit star disk in terms of actual physical sectors and
old ray-star portions, retaining all true marks. -/
def actualStarDisk {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}{Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)(x:↥X):Set ℂ:=
  ((obstacle (Lnew:=Lnew) S B)ᶜ∩star d hd c x.1)∪⋃i:Fin p,⋃j:Fin (B i).m,⋃(_ : ((B i).b j:ℂ)=x.1),(B i).sector j

/-- A true cut-avoiding point of one physical host belongs to the
unique annular cut sector owned by its actual star. -/
theorem actual_star_point_host_sector {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {Lold:LittleReturn d c p}{Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    {x:↥X}{i:Fin p}{z:ℂ}(hz:z∈actualStarDisk S B x)
    (hi:z∈cell d hd c X H (S.sample i)):
    ∃j:Fin (B i).m,((B i).b j:ℂ)=x.1∧z∈(B i).sector j:=by
  rcases hz with hz|hz
  · have hfree: z∉truncatedCuts d hd c X H:=connectedComponentIn_subset _ _ hi
    exact (hfree (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hz.2⟩))).elim
  · obtain ⟨k,j,hz⟩:=mem_iUnion₂.1 hz
    obtain ⟨howner,hz⟩:=mem_iUnion.1 hz
    have hzK:z∈cell d hd c X H (S.sample k):=by
      obtain ⟨w,hw,rfl⟩:=hz
      exact ((B k).ann.maps hw.1).1
    have he:k=i:=by
      by_contra hn;exact disjoint_left.1 (S.disjoint hn) hzK hi
    subst k
    exact ⟨j,howner,hz⟩

/-- Genuine curve in the physical complement of all standard
cuts belongs to a single actual star disk, with both endpoint
flowers actually adjacent in the old host boundary census. -/
theorem actual_cut_avoiding_path_one_star {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (γ:C(I,ℂ)){i j:Fin p}(h0:γ 0∈actualFlower Lnew i)(h1:γ 1∈actualFlower Lnew j)
    (hAvoid:∀t∈Ioo (0:I) 1,γ t∉obstacle (Lnew:=Lnew) S B):
    ∃!x:↥X,(∀t∈Ioo (0:I) 1,γ t∈actualStarDisk S B x)∧
      (∃k:Fin (B i).m,((B i).b k:ℂ)=x.1)∧(∃k:Fin (B j).m,((B j).b k:ℂ)=x.1):=by
  have h:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  let E:=obstacle (Lnew:=Lnew) S B
  let D:=actualStarDisk S B
  have hD:∀x,D x=connectedComponentIn Eᶜ x.1∧IsSimplyConnected (D x):=h.2.2.1
  have hDis:Pairwise (fun x y=>Disjoint (D x) (D y)):=h.2.2.2.1
  have hCov:(⋃x,D x)=Eᶜ:=h.2.2.2.2
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by change (0:ℝ)<1/2∧(1/2:ℝ)<1;norm_num
  have htY:γ t₀∈Eᶜ:=hAvoid t₀ ht₀
  obtain ⟨x,hx⟩:=mem_iUnion.1 (hCov.symm ▸ htY)
  have hImg:γ '' Ioo (0:I) 1 ⊆Eᶜ:=by rintro _ ⟨t,ht,rfl⟩;exact hAvoid t ht
  have hCon:IsPreconnected (γ '' Ioo (0:I) 1):=isPreconnected_Ioo.image γ γ.continuous.continuousOn
  have hAll:γ '' Ioo (0:I) 1⊆D x:=by
    rw [(hD x).1,connectedComponentIn_eq (show γ t₀∈connectedComponentIn Eᶜ x.1 from (hD x).1 ▸ hx)]
    exact hCon.subset_connectedComponentIn (mem_image_of_mem _ ht₀) hImg
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub
  have hOpen(i:Fin p):IsOpen (cell d hd c X H (S.sample i)):=(S.jordan i).isOpen
  have hNear(k:Fin p)(e:I)(he:e=0∨e=1)(heK:γ e∈actualFlower Lnew k):
      ∃t∈Ioo (0:I) 1,γ t∈cell d hd c X H (S.sample k):=by
    have hIn:γ e∈cell d hd c X H (S.sample k):=(hGeo k).2.2.2.2.2.2 heK
    have hCl:e∈closure (Ioo (0:I) 1):=by
      rw [closure_Ioo (by norm_num : (0:I)≠1)]
      rcases he with rfl|rfl <;> norm_num
    exact mem_closure_iff_nhds.mp hCl (γ⁻¹'cell d hd c X H (S.sample k))
      (γ.continuous.continuousAt ((hOpen k).mem_nhds hIn)) |>.imp (fun t ht=>⟨ht.2,ht.1⟩)
  obtain ⟨u,hu,huK⟩:=hNear i 0 (Or.inl rfl) h0
  obtain ⟨v,hv,hvK⟩:=hNear j 1 (Or.inr rfl) h1
  obtain ⟨k,hk,_⟩:=actual_star_point_host_sector S B (hAll (mem_image_of_mem _ hu)) huK
  obtain ⟨l,hl,_⟩:=actual_star_point_host_sector S B (hAll (mem_image_of_mem _ hv)) hvK
  refine ⟨x,⟨fun t ht=>hAll (mem_image_of_mem _ ht),⟨k,hk⟩,⟨l,hl⟩⟩,?_⟩
  intro z hz
  by_contra hn
  exact disjoint_left.1 (hDis hn) (hz.1 t₀ ht₀) hx

end GeneralMultibrot.ActualPhaseAStarPathClassification
