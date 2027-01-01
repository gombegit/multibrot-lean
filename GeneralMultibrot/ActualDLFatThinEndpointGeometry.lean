/-
Actual preceding-chain continuum and thin-neighbor material.
The fat chain joins the whole initial bush to the preceding mark;
for thin obstacles the two complete adjacent fat petals lie in the
respective genuine distinct outside attaching sectors.
-/
module
public import GeneralMultibrot.ActualDLObstacleContacts
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.ActualDLObstacleContacts GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualDLFatThinEndpointGeometry
set_option maxHeartbeats 1350000

/-- The true finite chain union up to a given fat obstruction is a
compact connected continuum through its one preceding contact. -/
theorem actual_fat_preceding_chain {B:Set ℂ}(P:ℕ→Set ℂ)(w:ℕ→ℂ)
    (hB:IsCompact B)(hBc:IsPreconnected B)(hP0:P 0⊆B)
    (hP:∀t,IsCompact (P t)∧IsPreconnected (P t))
    (hTouch:∀t,P t∩P (t+1)={w t})
    (hDis:∀s t,s+2≤t→Disjoint (P s) (P t))
    (hBP:∀t,0<t→B∩P t⊆{w (t-1)}):
    ∃C:ℕ→Set ℂ,∀t,IsCompact (C t)∧IsPreconnected (C t)∧B⊆C t∧
      (∀s<t,P s⊆C t)∧C t=B∪⋃s<t,P s∧(0<t→C t∩P t={w (t-1)}):=by
  let C:ℕ→Set ℂ:=Nat.rec B (fun t v=>v∪P t)
  have hC0:C 0=B:=rfl
  have hCS(t:ℕ):C (t+1)=C t∪P t:=rfl
  have hCB:∀t,B⊆C t:=by intro t;induction t with | zero=>exact subset_rfl | succ t ih=>rw[hCS];exact ih.trans subset_union_left
  have hCR:∀t s,s<t→P s⊆C t:=by
    intro t;induction t with
    | zero=>omega
    | succ t ih=>
      intro s hs
      by_cases he:s=t
      · rw[he,hCS];exact subset_union_right
      · rw[hCS];exact (ih _ (by omega)).trans subset_union_left
  have hEq(t:ℕ):C t=B∪⋃s<t,P s:=by
    induction t with
    | zero=>simp[hC0]
    | succ t ih=>
      rw[hCS,ih]
      ext z;constructor
      · rintro ((hz|hz)|hz)
        · exact Or.inl hz
        · obtain ⟨s,hs,hzP⟩:=mem_iUnion₂.1 hz
          exact Or.inr (mem_iUnion₂.2 ⟨s,by omega,hzP⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨t,by omega,hz⟩)
      · rintro (hz|hz)
        · exact Or.inl (Or.inl hz)
        · obtain ⟨s,hs,hzP⟩:=mem_iUnion₂.1 hz
          by_cases he:s=t
          · exact Or.inr (he ▸ hzP)
          · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨s,by omega,hzP⟩))
  have hGeom:∀t,IsCompact (C t)∧IsPreconnected (C t):=by
    intro t;induction t with
    | zero=>exact ⟨hB,hBc⟩
    | succ t ih=>
      rw[hCS]
      refine ⟨ih.1.union (hP t).1,?_⟩
      by_cases ht:t=0
      · subst t;simp only[hC0];rwa[union_eq_self_of_subset_right hP0]
      have htPos:0<t:=Nat.pos_of_ne_zero ht
      have he:t=(t-1)+1:=by omega
      have hw:w (t-1)∈P (t-1)∩P t:=by
        have hw':w (t-1)∈P (t-1)∩P ((t-1)+1):=(hTouch (t-1)).symm ▸ mem_singleton _
        rw[←he] at hw';exact hw'
      exact ih.2.union _ (hCR t _ (by omega) hw.1) hw.2 (hP t).2
  refine ⟨C,fun t=>⟨(hGeom t).1,(hGeom t).2,hCB t,hCR t,hEq t,?_⟩⟩
  intro ht
  refine subset_antisymm ?_ ?_
  · intro z hz
    rcases hEq t ▸ hz.1 with hzB|hzP
    · exact hBP t ht ⟨hzB,hz.2⟩
    · obtain ⟨s,hs,hzS⟩:=mem_iUnion₂.1 hzP
      by_cases he:s=t-1
      · have hp:t=s+1:=by omega
        have hZ:z∈P s∩P (s+1):=⟨hzS,hp ▸ hz.2⟩
        exact he ▸ (hTouch s ▸ hZ)
      · exact (disjoint_left.1 (hDis s t (by omega)) hzS hz.2).elim
  · intro z hz
    have he:z=w (t-1):=mem_singleton_iff.1 hz;subst z
    have ht':t=(t-1)+1:=by omega
    have hw:w (t-1)∈P (t-1)∩P ((t-1)+1):=(hTouch (t-1)).symm ▸ mem_singleton _
    exact ⟨hCR t _ (by omega) hw.1,ht'.symm ▸ hw.2⟩

/-- A connected physical piece avoiding the sole cut vertex and
meeting the marked actual sector lies wholly in that sector. -/
theorem actual_connected_material_in_sector {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (R:RaySector hd c){C:Set ℂ}(hC:IsPreconnected C)(hCG:C⊆filledJuliaSet d c)
    (hRx:R.x∉C){z:ℂ}(hz:z∈C)(hzR:z∈R.reg):C⊆R.reg:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hNo:C⊆(cut hd c R.x R.A R.B)ᶜ:=by
    intro z hz h
    have he:z=R.x:=mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c R.x R.A R.B from ⟨hCG hz,h⟩))
    exact hRx (he ▸ hz)
  rw[show R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ z from connectedComponentIn_eq hzR]
  exact hC.subset_connectedComponentIn hz hNo

/-- A thin island in the middle fat petal is flanked by two full
connected neighboring petals, each wholly in the prescribed genuine
outside sector. Their attachment vertices are not identified. -/
theorem actual_thin_neighbor_petals_in_attachments {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {E P Q R:Set ℂ}(hEQ:E⊆Q)(hPc:IsPreconnected P)(hRc:IsPreconnected R)
    (hPG:P⊆filledJuliaSet d c)(hRG:R⊆filledJuliaSet d c)
    {u v:ℂ}(hPQ:P∩Q={u})(hRQ:R∩Q={v})
    (S T:RaySector hd c)(hS:S.x∈E)(hT:T.x∈E)(hST:S.x≠T.x)
    (hUS:u∈S.reg)(hVT:v∈T.reg)(hES:Disjoint E S.reg)(hET:Disjoint E T.reg):
    P⊆S.reg∧R⊆T.reg∧Disjoint P E∧Disjoint R E:=by
  have hP:Disjoint P E:=by
    refine disjoint_left.2 ?_
    intro z hz hE
    have he:z=u:=mem_singleton_iff.1 (hPQ ▸ (show z∈P∩Q from ⟨hz,hEQ hE⟩))
    exact disjoint_left.1 hES (he ▸ hE) hUS
  have hR:Disjoint R E:=by
    refine disjoint_left.2 ?_
    intro z hz hE
    have he:z=v:=mem_singleton_iff.1 (hRQ ▸ (show z∈R∩Q from ⟨hz,hEQ hE⟩))
    exact disjoint_left.1 hET (he ▸ hE) hVT
  have huP:u∈P:=(hPQ.symm ▸ (show u∈({u}:Set ℂ) from mem_singleton _)).1
  have hvR:v∈R:=(hRQ.symm ▸ (show v∈({v}:Set ℂ) from mem_singleton _)).1
  exact ⟨actual_connected_material_in_sector hc S hPc hPG (fun h=>disjoint_left.1 hP h hS) huP hUS,
    actual_connected_material_in_sector hc T hRc hRG (fun h=>disjoint_left.1 hR h hT) hvR hVT,hP,hR⟩

end GeneralMultibrot.ActualDLFatThinEndpointGeometry
