/-
Private general-degree Multibrot.
The d genuine old beta-preimage attachments occupy the d genuine
inverse complementary sectors of the new critical child, one per
sector; old neighboring centers inherit these labels and are
separated by actual rays landing in the new bush.
-/
module
public import GeneralMultibrot.ActualOldAttachmentRefine
public import GeneralMultibrot.ActualChildInwardWitness
public import GeneralMultibrot.ActualRawChildStrip

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldAttachmentRefine
open GeneralMultibrot.ActualHybridAttachmentInjection GeneralMultibrot.ActualChildInwardWitness
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualAttachmentBijection
set_option maxHeartbeats 1800000

/-- All d old actual attachment vertices occur, once each, in the d
actual disjoint marked new excluded sides. Every new side has the
true unique old target-fiber point, not merely at most one. -/
theorem actual_old_attachments_bijection {d n:ℕ} {c β:ℂ} {K:Set ℂ}
    {y:Fin d→ℂ} {E:Fin d→Set ℂ}
    (hy:Injective y) (hyRange:range y={z|z∈K∧(criticalIter d c)^[n] z=β})
    (hDis:Pairwise (fun i j=>Disjoint (E i) (E j)))
    (hFiber:∀j,∃! z:ℂ,z∈K∩E j∧(criticalIter d c)^[n] z=β) :
    ∃ e:Fin d≃Fin d,∀i,y i∈E (e i)∧∀j,y i∈E j→j=e i := by
  classical
  choose v hv hvUniq using hFiber
  have hvRange(j:Fin d):v j∈range y:=by rw [hyRange];exact ⟨(hv j).1.1,(hv j).2⟩
  choose g hg using hvRange
  have hgInj:Injective g:=by
    intro i j he
    by_contra hn
    have ev:v i=v j:=(hg i).symm.trans ((congrArg y he).trans (hg j))
    have hjI:v i∈E j:=by rw [ev];exact (hv j).1.2
    exact disjoint_left.1 (hDis hn) (hv i).1.2 hjI
  have hgSurj:Surjective g:=Finite.injective_iff_surjective.mp hgInj
  let e₀:Fin d≃Fin d:=Equiv.ofBijective g ⟨hgInj,hgSurj⟩
  let e:=e₀.symm
  refine ⟨e,?_⟩
  intro i
  have he:g (e i)=i:=e₀.apply_symm_apply i
  have hyE:y i∈E (e i):=by
    have e':y i=v (e i):=(congrArg y he).symm.trans (hg (e i))
    rw [e'];exact (hv (e i)).1.2
  refine ⟨hyE,?_⟩
  intro j hj
  by_contra hn
  exact disjoint_left.1 (hDis hn) hj hyE

/-- Strong pair separation for any two distinct old adjacent centers.
The old attachment-to-new-excluded-side bijection is physical, and
each selected boundary vertex belongs to the actual new bush. -/
theorem actual_old_adjacent_centers_different_bush_components {d n:ℕ}
    (hd:2≤d) {c β:ℂ} (hc:c∈multibrotSet d) {K C:Set ℂ}
    {y z:Fin d→ℂ} {A B P Q:Fin d→ℝ}
    (hy:Injective y) (hyRange:range y={w|w∈K∧(criticalIter d c)^[n] w=β})
    (hOld:∀i,A i<B i∧B i<A i+1∧A i∈landingAngles d hd c (y i)∧B i∈landingAngles d hd c (y i))
    (hNew:∀j,P j<Q j∧Q j<P j+1∧P j∈landingAngles d hd c (z j)∧Q j∈landingAngles d hd c (z j))
    (hB:z '' univ⊆C)
    (hIn:∀i j,z j∈inside hd c (y i) (A i) (B i))
    (hDis:Pairwise (fun i j=>Disjoint (outside hd c (z i) (P i) (Q i)) (outside hd c (z j) (P j) (Q j))))
    (hFiber:∀j,∃! w:ℂ,w∈K∩outside hd c (z j) (P j) (Q j)∧(criticalIter d c)^[n] w=β)
    {ι:Type*} {τ:ι→Fin d} (hτ:Injective τ) {u:ι→ℂ}
    (hu:∀i,u i=y (τ i)∨u i∈outside hd c (y (τ i)) (A (τ i)) (B (τ i))) :
    ∀ i j:ι,i≠j→∃r:Fin d,
      u i∈outside hd c (z r) (P r) (Q r)∧u j∉outside hd c (z r) (P r) (Q r)∧
      ∀ D:Set ℂ,IsPreconnected D→D⊆filledJuliaSet d c\C→u i∈D→u j∉D := by
  obtain ⟨e,he⟩:=actual_old_attachments_bijection hy hyRange hDis hFiber
  intro i j hij
  let r:=e (τ i)
  have hYi:y (τ i)∈outside hd c (z r) (P r) (Q r):=(he (τ i)).1
  have hYj:y (τ j)∉outside hd c (z r) (P r) (Q r):=by
    intro h
    have eqr:r=e (τ j):=(he (τ j)).2 r h
    exact hij (hτ (e.injective eqr))
  obtain ⟨hPQ,hQ1,hP,hQ⟩:=hNew r
  have hLabel(k:ι):u k∈outside hd c (z r) (P r) (Q r)↔
      y (τ k)∈outside hd c (z r) (P r) (Q r):=by
    obtain ⟨hAB,hB1,hA,hB'⟩:=hOld (τ k)
    exact (actual_old_center_new_sector_label hd hc hAB hB1 hPQ hQ1 hA hB' hP hQ
      (hIn (τ k) r) (hu k)).2
  have hUi: u i∈outside hd c (z r) (P r) (Q r):=(hLabel i).2 hYi
  have hUj:u j∉outside hd c (z r) (P r) (Q r):=fun h=>hYj ((hLabel j).1 h)
  refine ⟨r,hUi,hUj,?_⟩
  intro D hD hDK hiD
  have hP1:P r+1∈landingAngles d hd c (z r):=by simpa using landingAngles_add_int hP 1
  have hZC:z r∈C:=hB (mem_image_of_mem z trivial)
  have huS:u i∈inside hd c (z r) (Q r) (P r+1):=by rwa [inside_swap]
  have hvS:u j∉inside hd c (z r) (Q r) (P r+1):=by rwa [inside_swap]
  exact actual_old_centers_bush_separation hd hc hQ hP1 huS hvS hZC hD hDK hiD

end GeneralMultibrot.ActualAttachmentBijection
