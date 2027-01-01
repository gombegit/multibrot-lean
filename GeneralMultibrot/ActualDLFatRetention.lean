/-
Actual ordinary model strip exclusion of the positive beta-chain
and exact retention of the whole chain in the true pruned tree.
This avoids an extra infinite-chain connectedness or noncut
hypothesis: return images either lie in a positive backward petal
away from every actual strip or in a genuine periodic phase.
-/
module
public import GeneralMultibrot.ActualDLActualTree
public import GeneralMultibrot.ActualFixedNoncriticalGaps
public import GeneralMultibrot.ActualFixedSectorComplements
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLActualTree GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLStripFirstExit GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualFixedNoncriticalGaps GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLFatRetention
set_option maxHeartbeats 1900000

/-- Every positive beta-side closed inverse slice of the actual
critical gap is disjoint from all true child strips. For the last
residue use the true one-step image in characteristic sector; for
earlier residues use the exact consecutive gap successor, not a
symbolic cylinder approximation. -/
theorem actual_positive_beta_slice_avoids_strips {d q:ℕ}{hd:2≤d}{c a:ℂ}{A B:ℝ}{K U:Set ℂ}
    (hc:c∈multibrotSet d)(hq:2≤q)(G:Level (n:=q) hd c a A B K)
    (hFix:criticalIter d c a=a)(hRep:1<‖cycleMultiplier d c a 1‖)
    (hcS:c∈inside hd c a A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    {C D:ℝ}(hCrit:NextGap (landingAngles d hd c a) C D)(hD1:D<C+1)
    (hBig:1/(d:ℝ)<D-C)(hCimg:(phaseAngle C)^d=phaseAngle A)
    (hU:U⊆closure (inside hd c a C D))
    (hMapU:MapsTo (criticalIter d c) U (closure (inside hd c a C D))):
    ∀i:Fin q,Disjoint U (G.W i):=by
  let f:=criticalIter d c
  let S:=inside hd c a A B
  let Dcrit:=inside hd c a C D
  have hInd:∀i<q,∃X Y:ℝ,NextGap (landingAngles d hd c a) X Y∧Y<X+1∧
      phaseAngle X=(phaseAngle A)^(d^i)∧BijOn (f^[i]) S (inside hd c a X Y):=by
    intro i hi
    induction i with
    | zero=>
      refine ⟨A,B,G.gap,G.short,by simp,?_⟩
      simpa only [iterate_zero] using (bijOn_id S)
    | succ i ih=>
      obtain ⟨X,Y,hXY,hY1,hX,hBij⟩:=ih (by omega)
      have hXC:phaseAngle X≠phaseAngle C:=by
        intro he
        have hP:(phaseAngle A)^(d^(i+1))=phaseAngle A:=by
          rw[pow_succ,pow_mul,←hX,he,hCimg]
        exact (not_le_of_gt hi) (hAM (i+1) (by omega) hP)
      obtain ⟨_,P,Q,hPQ,hQ1,_,hP,_,_,hStep⟩:=
        actual_noncritical_consecutive_gap_map hd hc hFix hRep G.gap G.short hcS hCrit hBig hCimg hXY hY1 hXC
      have hPhase:phaseAngle P=(phaseAngle A)^(d^(i+1)):=by rw[pow_succ,pow_mul,←hX,hP]
      have hEq:f^[i+1]=f ∘ f^[i]:=by rw[iterate_succ']
      exact ⟨P,Q,hPQ,hQ1,hPhase,hEq.symm ▸ (hStep.comp hBij)⟩
  have hCN:phaseAngle C≠phaseAngle A:=by
    intro he
    have hP:(phaseAngle A)^(d^1)=phaseAngle A:=by rw[pow_one,←he];exact hCimg.trans he.symm
    exact (not_le_of_gt (by omega:1<q)) (hAM 1 one_pos hP)
  have hScomp:S⊆(closure Dcrit)ᶜ:=by
    have h:=other_adjacent_gap_in_opposite_side hd hc hCrit hD1 G.gap G.short hCN
    change S⊆outside hd c a C D at h
    have he:outside hd c a C D=(closure Dcrit)ᶜ:=by
      exact (show inside hd c a D (C+1)=outside hd c a C D from opposite_sector_eq hd c a C D).symm.trans
        (opposite_sector_compl_closure hd hc hCrit.2.2.1 hD1 hCrit.1 hCrit.2.1)
    rwa[he] at h
  obtain ⟨j₀,hj₀,hE0,_⟩:=actual_forbidden_base_sectors hc G
  have hW0:G.W (base G)⊆S:=fun z hz=>by
    have h:= (G.M (base G)).exact_source ▸ hz
    have he:=mem_iInter.1 h.2 j₀
    rwa[hE0] at he
  intro i
  by_cases hi:i.val=q-1
  · refine disjoint_left.2 ?_
    intro z hzU hzW
    have hh:=Level.maps_sector G i hzW
    rw[hi,show q-(q-1)=1 by omega,iterate_one] at hh
    exact hScomp hh (hMapU hzU)
  · obtain ⟨X,Y,hXY,hY1,hX,hBij⟩:=hInd i.val i.isLt
    have hXC:phaseAngle C≠phaseAngle X:=by
      intro he
      have hP:(phaseAngle A)^(d^(i.val+1))=phaseAngle A:=by
        rw[pow_succ,pow_mul,←hX,←he,hCimg]
      exact (not_le_of_gt (by omega:i.val+1<q)) (hAM _ (by omega) hP)
    have hOpp:=other_adjacent_gap_in_opposite_side hd hc hCrit hD1 hXY hY1 hXC
    have he:outside hd c a C D=(closure Dcrit)ᶜ:=by
      exact (show inside hd c a D (C+1)=outside hd c a C D from opposite_sector_eq hd c a C D).symm.trans
        (opposite_sector_compl_closure hd hc hCrit.2.2.1 hD1 hCrit.1 hCrit.2.1)
    change inside hd c a X Y⊆outside hd c a C D at hOpp
    rw[he] at hOpp
    refine disjoint_left.2 ?_
    intro z hzU hzW
    rw[←G.image i] at hzW
    obtain ⟨w,hw,rfl⟩:=hzW
    exact hOpp (hBij.mapsTo (hW0 hw)) (hU hzU)

/-- Every actual image of a backward petal is another backward
petal until its first periodic petal entry, after which it is
literally the corresponding iterate of the initial petal. -/
theorem actual_chain_image_before {d:ℕ}{c:ℂ}{R:ℕ→Set ℂ}
    (hF:∀t:ℕ,criticalIter d c '' R (t+1)=R t):
    ∀ k t:ℕ,k≤t→((criticalIter d c)^[k]) ''R t=R (t-k):=by
  let f:=criticalIter d c
  intro k
  induction k with
  | zero=>intro t _;simp
  | succ k ih=>
    intro t ht
    have ht':k≤t:=by omega
    rw[iterate_succ',image_comp,ih t ht',show t-k=(t-(k+1))+1 by omega,hF]

theorem actual_chain_image_after {d:ℕ}{c:ℂ}{R:ℕ→Set ℂ}
    (hF:∀t:ℕ,criticalIter d c '' R (t+1)=R t):
    ∀k t:ℕ,t≤k→((criticalIter d c)^[k]) ''R t=((criticalIter d c)^[k-t]) ''R 0:=by
  intro k t ht
  calc
    (criticalIter d c)^[k] ''R t=(criticalIter d c)^[(k-t)+t] ''R t:=by congr 2;omega
    _=(criticalIter d c)^[k-t] '' ((criticalIter d c)^[t] ''R t):=by rw[iterate_add,image_comp]
    _=(criticalIter d c)^[k-t] ''R 0:=by rw[actual_chain_image_before hF t t le_rfl,Nat.sub_self]

/-- The genuine backward chain cannot be deleted by any selected
strip pruning: the only two possibilities for its forward iterates
are a positive inverse petal outside all strips, or actual periodic
phase material protected by the exact phase membership theorem. -/
theorem actual_beta_chain_survives_selected_tree {d q:ℕ}{hd:2≤d}{c a:ℂ}{A B:ℝ}{K E:Set ℂ}
    (G:Level (n:=q) hd c a A B K){R:ℕ→Set ℂ}
    (hR0:R 0=((criticalIter d c)^[q-1]) '' K)
    (hF:∀t:ℕ,criticalIter d c '' R (t+1)=R t)
    (hPos:∀t:ℕ,0<t→∀i:Fin q,Disjoint (R t) (G.W i))
    (m i₀:ℕ):
    ∀t:ℕ,R t∩E⊆Tree G m i₀ E:=by
  let f:=criticalIter d c
  intro t z hz
  refine ⟨hz.2,?_⟩
  intro k i hi hBad
  have hImage:f^[k*m] z∈f^[k*m] ''R t:=mem_image_of_mem _ hz.1
  by_cases hkt:k*m<t
  · rw[actual_chain_image_before hF _ _ hkt.le] at hImage
    exact disjoint_left.1 (hPos _ (by omega) i) hImage hBad.1
  · rw[actual_chain_image_after hF _ _ (by omega),hR0,image_image] at hImage
    have he:f^[k*m-t] ∘ f^[q-1]=f^[k*m-t+(q-1)]:=(iterate_add _ _ _).symm
    change f^[k*m] z∈(f^[k*m-t] ∘ f^[q-1]) '' K at hImage
    rw[he] at hImage
    obtain ⟨w,hw,hew⟩:=hImage
    have h:=hBad.1
    rw[←hew] at h
    have hIn:=actual_phase_strip_membership G i _ hw h
    exact hBad.2 (hew ▸ hIn)

end GeneralMultibrot.ActualDLFatRetention
