/-
Private general-degree Multibrot.
Inductive attachment injection is an exact incidence theorem.
Old adjacent centers inherit the new-sector label of their old
marked attachment. Return injectivity in genuine normalized sectors
then preserves distinct labels, including at the critical child.
-/
module
public import GeneralMultibrot.ActualOldAttachmentTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualOldAttachmentRefine
set_option maxHeartbeats 1500000

/-- A designated old adjacent center can itself be the old marked
attachment (β), or belong to the old marked excluded side. In either
case the same new-cut label is inherited. -/
theorem actual_old_center_new_sector_label {d:ℕ} (hd:2≤d) {c x y z:ℂ}
    (hc:c∈multibrotSet d) {A B P Q:ℝ}
    (hAB:A<B) (hB1:B<A+1) (hPQ:P<Q) (hQ1:Q<P+1)
    (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hP:P∈landingAngles d hd c y) (hQ:Q∈landingAngles d hd c y)
    (hy:y∈inside hd c x A B) (hz:z=x∨z∈outside hd c x A B) :
    (z∈inside hd c y P Q ↔ x∈inside hd c y P Q)∧
      (z∈outside hd c y P Q ↔ x∈outside hd c y P Q) := by
  rcases hz with rfl|hz
  · exact ⟨Iff.rfl,Iff.rfl⟩
  · exact old_excluded_point_new_side_iff hd hc hAB hB1 hPQ hQ1 hA hB hP hQ hy hz

/-- Distinct old attachments cannot enter the same new excluded side
of a true child strip if the actual return is one-to-one there on
the old little filled set. The only input for the final injection is
this genuine local return injectivity (not an assumed degree count). -/
theorem actual_critical_child_attachment_injection {d n k:ℕ}
    (hd:2≤d) {c β:ℂ} (hc:c∈multibrotSet d)
    {ι:Type*} {u y:ι→ℂ} {A B:ι→ℝ}
    (hy:Injective y)
    (hOld:∀ i,A i<B i∧B i<A i+1∧A i∈landingAngles d hd c (y i)∧B i∈landingAngles d hd c (y i))
    (hU:∀ i,u i=y i∨u i∈outside hd c (y i) (A i) (B i))
    {K:Set ℂ} (hYK:∀i,y i∈K)
    (hYF:∀i,(criticalIter d c)^[n] (y i)=β)
    {z:Fin k→ℂ} {P Q:Fin k→ℝ}
    (hNew:∀j,P j<Q j∧Q j<P j+1∧P j∈landingAngles d hd c (z j)∧Q j∈landingAngles d hd c (z j))
    (hInside:∀i j,z j∈inside hd c (y i) (A i) (B i))
    (hNewInj:∀j,InjOn ((criticalIter d c)^[n]) (K∩outside hd c (z j) (P j) (Q j)))
    {σ:ι→Fin k} (hσ:∀i,u i∈outside hd c (z (σ i)) (P (σ i)) (Q (σ i))) :
    Injective σ := by
  intro i j he
  have hLabel (i:ι):y i∈outside hd c (z (σ i)) (P (σ i)) (Q (σ i)):=by
    obtain ⟨hAB,hB1,hA,hB⟩:=hOld i
    obtain ⟨hPQ,hQ1,hP,hQ⟩:=hNew (σ i)
    exact (actual_old_center_new_sector_label hd hc hAB hB1 hPQ hQ1 hA hB hP hQ
      (hInside i (σ i)) (hU i)).2.mp (hσ i)
  have hJ:y j∈outside hd c (z (σ i)) (P (σ i)) (Q (σ i)):=he.symm ▸ hLabel j
  exact hy (hNewInj (σ i) ⟨hYK i,hLabel i⟩ ⟨hYK j,hJ⟩ ((hYF i).trans (hYF j).symm))

/-- In a noncritical child sector, at most one old adjacent center
survives if the return is one-to-one there on parent material. This
is the noncritical alternative in the exact d-sector induction. -/
theorem actual_noncritical_child_at_most_one_old_neighbor {d n:ℕ}
    (hd:2≤d) {c β b:ℂ} (hc:c∈multibrotSet d)
    {ι:Type*} {u y:ι→ℂ} {A B:ι→ℝ}
    (hy:Injective y)
    (hOld:∀i,A i<B i∧B i<A i+1∧A i∈landingAngles d hd c (y i)∧B i∈landingAngles d hd c (y i))
    (hU:∀i,u i=y i∨u i∈outside hd c (y i) (A i) (B i))
    {K:Set ℂ} (hYK:∀i,y i∈K) (hYF:∀i,(criticalIter d c)^[n] (y i)=β)
    {P Q:ℝ} (hPQ:P<Q) (hQ1:Q<P+1)
    (hP:P∈landingAngles d hd c b) (hQ:Q∈landingAngles d hd c b)
    (hb:∀i,b∈inside hd c (y i) (A i) (B i))
    (hSurvive:∀i,u i∈inside hd c b P Q)
    (hInj:InjOn ((criticalIter d c)^[n]) (K∩inside hd c b P Q)) :
    Subsingleton ι := by
  refine ⟨fun i j=>?_⟩
  have hLabel (i:ι):y i∈inside hd c b P Q:=by
    obtain ⟨hAB,hB1,hA,hB⟩:=hOld i
    exact (actual_old_center_new_sector_label hd hc hAB hB1 hPQ hQ1 hA hB hP hQ
      (hb i) (hU i)).1.mp (hSurvive i)
  exact hy (hInj ⟨hYK i,hLabel i⟩ ⟨hYK j,hLabel j⟩ ((hYF i).trans (hYF j).symm))

/-- The new divider takes its own distinguished attachment index;
all surviving old centers have distinct indices and avoid that one.
The resulting actual cell therefore has at most k adjacent centers. -/
theorem card_new_adjacent_centers_le_degree {ι:Type*} [Finite ι] {k:ℕ}
    {σ:ι→Fin k} (hσ:Injective σ) {j:Fin k} (hAvoid:∀i,σ i≠j) :
    Nat.card (Option ι)≤k := by
  let f:Option ι→Fin k:=fun x=>match x with |none=>j|some i=>σ i
  have hf:Injective f:=by
    intro x y he
    cases x with
    | none=>
      cases y with
      | none=>rfl
      | some i=>exact (hAvoid i he.symm).elim
    | some i=>
      cases y with
      | none=>exact (hAvoid i he).elim
      | some j=>exact congrArg some (hσ he)
  simpa using Nat.card_le_card_of_injective f hf

/-- A true ray pair separating the attachment vertices at a point of
the new bush also separates the old adjacent centers in the
complement of that bush in the actual global filled Julia set. -/
theorem actual_old_centers_bush_separation {d:ℕ} (hd:2≤d) {c b u v:ℂ}
    (hc:c∈multibrotSet d) {P Q:ℝ} (hP:P∈landingAngles d hd c b) (hQ:Q∈landingAngles d hd c b)
    (hu:u∈inside hd c b P Q) (hv:v∉inside hd c b P Q)
    {C D:Set ℂ} (hb:b∈C) (hD:IsPreconnected D) (hDK:D⊆filledJuliaSet d c\C) (huD:u∈D) :
    v∉D := by
  have hPL:Tendsto (fun t=>physicalStrip hd c (t,P)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hP
  have hQL:Tendsto (fun t=>physicalStrip hd c (t,Q)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hQ
  have hLine:=actual_closed_pair_line hd hc hPL hQL
  have hSub:D⊆(cut hd c b P Q)ᶜ:=by
    intro z hz h
    have e:z∈filledJuliaSet d c∩cut hd c b P Q:=⟨(hDK hz).1,h⟩
    change z∈filledJuliaSet d c∩(actualClosedRay hd c P b∪actualClosedRay hd c Q b) at e
    rw [hLine.2] at e
    have he:z=b:=e
    exact (hDK hz).2 (he.symm ▸ hb)
  intro hvD
  have hEq:inside hd c b P Q=connectedComponentIn (cut hd c b P Q)ᶜ u:=connectedComponentIn_eq hu
  apply hv
  rw [hEq]
  exact hD.subset_connectedComponentIn huD hSub hvD

end GeneralMultibrot.ActualOldAttachmentRefine
