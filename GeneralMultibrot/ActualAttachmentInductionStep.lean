/-
Private general-degree Multibrot. The exact marked-neighbor induction:
new cell boundary sets are true global vertices; labels are the actual
excluded sides of the new raw strip, including its distinguished
contact. Critical and noncritical children are treated by their actual
return inverse sectors, not by assuming a bound on their labels.
-/
module
public import GeneralMultibrot.ActualCriticalChildGapMark
public import GeneralMultibrot.ActualNewCellAdjacency

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldAttachmentRefine
open GeneralMultibrot.ActualCriticalChildGapMark GeneralMultibrot.ActualNewCellAdjacency
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
noncomputable section
namespace GeneralMultibrot.ActualAttachmentInductionStep
set_option maxHeartbeats 2000000

/-- Genuine child-sector neighbor label, including the divider's
reserved attachment, remains injective across one refinement. The
critical child uses all its real inverse excluded sides; every other
child uses the single excluded side at the critical divider. -/
theorem actual_advance_neighbor_labels {d n:ℕ} (hd:2≤d) {c β b:ℂ}
    (hc:c∈multibrotSet d) {X Y Ω P W K:Set ℂ} (hX:X.Finite)
    (hAllK:X⊆filledJuliaSet d c) (hbX:b∉X)
    (hAdj:Y∩frontier P=insert b (X∩frontier P))
    (hOldAdj:X∩frontier P⊆X∩frontier Ω)
    {y z:Fin d→ℂ} {A B L R:Fin d→ℝ}
    (hy:Injective y)
    (hOld:∀i,A i<B i∧B i<A i+1∧A i∈landingAngles d hd c (y i)∧B i∈landingAngles d hd c (y i))
    (hyK:∀i,y i∈K) (hyF:∀i,(criticalIter d c)^[n] (y i)=β)
    {τ:↥(X∩frontier Ω)→Fin d} (hτ:Injective τ)
    (hτLab:∀u:↥(X∩frontier Ω),u.1=y (τ u)∨u.1∈outside hd c (y (τ u)) (A (τ u)) (B (τ u)))
    (hNew:∀j,L j<R j∧R j<L j+1∧L j∈landingAngles d hd c (z j)∧R j∈landingAngles d hd c (z j))
    (hzOld:∀i j,z j∈inside hd c (y i) (A i) (B i))
    {H:ℝ} (hH:0<H)
    (hYW:Y∩closure W={b}) (hz:∀j,z j∈closure W)
    (hW:W={w|greenPotential d c w<H}∩⋂ j,inside hd c (z j) (L j) (R j))
    (hDis:Pairwise (fun i j=>Disjoint (outside hd c (z i) (L i) (R i)) (outside hd c (z j) (L j) (R j))))
    (hXY:X⊆Y) {j:Fin d} (hb:z j=b)
    (hP:P⊆inside hd c b (L j) (R j))
    (hRe: (∀r,InjOn ((criticalIter d c)^[n]) (K∩outside hd c (z r) (L r) (R r)))∨
      ∃ C D:ℝ,NextGap (landingAngles d hd c b) C D∧D<C+1∧
        NextGap (landingAngles d hd c b) (L j) (R j)∧phaseAngle C≠phaseAngle (L j)∧
        InjOn ((criticalIter d c)^[n]) (K∩outside hd c b C D)) :
    ∃ σ:↥(Y∩frontier P)→Fin d,Injective σ∧
      (∀u:↥(Y∩frontier P),u.1=z (σ u)∨u.1∈outside hd c (z (σ u)) (L (σ u)) (R (σ u)))∧
      ∀u:↥(Y∩frontier P),u.1=b→σ u=j := by
  classical
  let S:=X∩frontier P
  let old:↥S→Fin d:=fun u=>τ ⟨u.1,hOldAdj u.2⟩
  have hOldInj:Injective old:=fun u v e=>Subtype.ext (congrArg (fun w:↥(X∩frontier Ω)=>(w:ℂ)) (hτ e))
  have hOldU(u:↥S):u.1=y (old u)∨u.1∈outside hd c (y (old u)) (A (old u)) (B (old u)):=hτLab ⟨u.1,hOldAdj u.2⟩
  have hXS:X∪{b}⊆Y:=by
    rintro w (hw|hw)
    · exact hXY hw
    · have e:w=b:=hw
      subst w
      have h:b∈Y∩frontier P:=by rw [hAdj];exact mem_insert _ _
      exact h.1
  have hbK:b∈filledJuliaSet d c:=by
    have hL:Tendsto (fun t=>physicalStrip hd c (t,L j)) (𝓝[>] 0) (𝓝 b):=by
      rw [←hb];simp only [physicalStrip_eq_angle_ray];exact (hNew j).2.2.1
    have hR:Tendsto (fun t=>physicalStrip hd c (t,R j)) (𝓝[>] 0) (𝓝 b):=by
      rw [←hb];simp only [physicalStrip_eq_angle_ray];exact (hNew j).2.2.2
    have e:b∈({b}:Set ℂ):=mem_singleton _
    rw [←(actual_closed_pair_line hd hc hL hR).2] at e
    exact e.1
  have hYK:X∪{b}⊆filledJuliaSet d c:=by
    rintro w (hw|hw)
    · exact hAllK hw
    · have e:w=b:=hw
      exact e.symm ▸ hbK
  have hUnionContact:(X∪{b})∩closure W={b}:=by
    apply subset_antisymm
    · exact fun w hw=>by have e:w∈Y∩closure W:=⟨hXS hw.1,hw.2⟩;simpa [hYW] using e
    · intro w hw
      have e:w=b:=hw
      subst w
      exact ⟨Or.inr (mem_singleton _),hb ▸ hz j⟩
  have hPj:P⊆inside hd c (z j) (L j) (R j):=by rw [hb];exact hP
  have hLab(u:↥S):∃! r:Fin d,r≠j∧u.1∈outside hd c (z r) (L r) (R r):=
    old_adjacent_vertex_unique_excluded_side (a:=b) hd hc hH hYK hUnionContact hNew hz hW hDis hb hPj
      ⟨Or.inl u.2.1,u.2.2.1⟩ (fun e=>hbX (e ▸ u.2.1))
  choose t ht htUniq using hLab
  have htInj:Injective t:=by
    rcases hRe with hCrit|⟨C,D,hCD,hD1,hLR,hNe,hNI⟩
    · exact actual_critical_child_attachment_injection hd hc (hy.comp hOldInj)
        (fun u=>hOld (old u)) hOldU (fun u=>hyK (old u)) (fun u=>hyF (old u)) hNew
        (fun u r=>hzOld (old u) r) hCrit (fun u=>(ht u).2)
    · have hNewj:=hNew j
      have hLL:Tendsto (fun t=>physicalStrip hd c (t,L j)) (𝓝[>] 0) (𝓝 b):=by
        rw [←hb];simp only [physicalStrip_eq_angle_ray];exact hNewj.2.2.1
      have hRL:Tendsto (fun t=>physicalStrip hd c (t,R j)) (𝓝[>] 0) (𝓝 b):=by
        rw [←hb];simp only [physicalStrip_eq_angle_ray];exact hNewj.2.2.2
      have hCut:=actual_closed_pair_line hd hc hLL hRL
      have hSurvive(u:↥S):u.1∈inside hd c b (L j) (R j):=by
        have hcl: u.1∈closure (inside hd c b (L j) (R j)):=closure_mono hP u.2.2.1
        apply (CutTopology.closure_comp hCut.1 _ hcl).resolve_right
        intro h
        have e:u.1∈filledJuliaSet d c∩(actualClosedRay hd c (L j) b∪actualClosedRay hd c (R j) b):=⟨hAllK u.2.1,h⟩
        rw [hCut.2] at e
        have he:u.1=b:=e
        exact hbX (he ▸ u.2.1)
      have hs:Subsingleton S:=actual_other_child_at_most_one_old_neighbor hd hc (hy.comp hOldInj)
        (fun u=>hOld (old u)) hOldU (fun u=>hyK (old u)) (fun u=>hyF (old u))
        hCD hD1 hLR hNewj.2.1 hNe (fun u=>hb ▸ hzOld (old u) j) hSurvive hNI
      exact fun _ _ _=>hs.elim _ _
  have hMem(u:↥(Y∩frontier P)) (h:u.1≠b):u.1∈S:=by
    have e:u.1∈insert b S:=hAdj ▸ u.2
    exact (mem_insert_iff.1 e).resolve_left h
  let σ:↥(Y∩frontier P)→Fin d:=fun u=>if h:u.1=b then j else t ⟨u.1,hMem u h⟩
  have hσ:Injective σ:=by
    intro u v e
    by_cases hu:u.1=b <;> by_cases hv:v.1=b
    · exact Subtype.ext (hu.trans hv.symm)
    · simp only [σ,dif_pos hu,dif_neg hv] at e
      exact ((ht ⟨v.1,hMem v hv⟩).1 e.symm).elim
    · simp only [σ,dif_neg hu,dif_pos hv] at e
      exact ((ht ⟨u.1,hMem u hu⟩).1 e).elim
    · simp only [σ,dif_neg hu,dif_neg hv] at e
      exact Subtype.ext (congrArg (fun w:↥S=>(w:ℂ)) (htInj e))
  refine ⟨σ,hσ,?_,?_⟩
  · intro u
    by_cases h:u.1=b
    · left;simpa only [σ,dif_pos h,hb] using h
    · right;simp only [σ,dif_neg h];exact (ht ⟨u.1,hMem u h⟩).2
  · intro u h;simp only [σ,dif_pos h]

end GeneralMultibrot.ActualAttachmentInductionStep
