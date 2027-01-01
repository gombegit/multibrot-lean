/- The already-selected actual based petal marks give the whole
degree-e strip transitions, including one critical step. -/
module
public import GeneralMultibrot.ActualPhaseAFullAccessAxesCycle
public import GeneralMultibrot.ActualDeckFollowPinnedMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_petal_cycle_transitions {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {Y:Set ℂ}{Q Z:Fin q→Set ℂ}
    {p G:ℂ→ℂ}{P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    (hp:Univ Y p){F:Option (Fin q)→Filter ℂ}(A:Sys Y F P h)
    (M:∀i,BasedPetalMark Y (Q i) (Z i) p (P (some i)) (h (some i)))
    (hCycle:ActualPetalCycleWitness (d:=d) (G:=G) hq M)
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
    {i₀:Fin q}(h0:(0:ℂ)∈Q i₀):
    ∃e:Fin q→ℕ,(∀i,0<e i∧e i≤d)∧(∃i,2≤e i)∧
      ∀i,∃Φ:ℂ→ℂ,DifferentiableOn ℂ Φ (S (h (some (childSuccessor hq i))))∧
        MapsTo Φ (S (h (some (childSuccessor hq i)))) (S (h (some i)))∧
        (∀z∈S (h (some (childSuccessor hq i))),Φ (z+(e i:ℂ))=Φ z+1)∧
        ∀z∈S (h (some (childSuccessor hq i))),
          (M i).L.T' (Φ z)=G ((M (childSuccessor hq i)).L.T' z):=by
  obtain ⟨e,hExact,heD,hPer,hPin⟩:=hCycle
  have hE:∀i,0<e i∧e i≤d:=by
    intro i
    refine ⟨?_,heD i⟩
    rw[hExact i]
    split_ifs <;> omega
  obtain ⟨j,hj⟩:∃j,childSuccessor hq j=i₀:=
    (Finite.injective_iff_surjective.1 (childSuccessor_injective hq)) i₀
  have hCrit:2≤e j:=by rw[hExact j,hj,if_pos h0];exact hd
  refine ⟨e,hE,⟨j,hCrit⟩,?_⟩
  intro i
  let L:=(M i).L
  let T:=(M (childSuccessor hq i)).L
  let Φ:=L.T∘G∘T.T'
  have hΦd:DifferentiableOn ℂ Φ (S (h (some (childSuccessor hq i)))):=
    L.diff.comp (hGd.comp T.diff' T.maps') (hGm.comp T.maps')
  have hΦm:MapsTo Φ (S (h (some (childSuccessor hq i)))) (S (h (some i))):=
    L.maps.comp (hGm.comp T.maps')
  obtain ⟨z₀,hz₀,hPinned⟩:=hPin i
  have hFollow:=actual_deck_follow_from_pinned_mark hp (A.af (some i))
    (A.pos (some (childSuccessor hq i))) L T hGd hGm (hPer i) hz₀ hPinned
  refine ⟨Φ,hΦd,hΦm,?_,?_⟩
  · intro z hz
    change L.T (G (T.T' (z+(e i:ℂ))))=L.T (G (T.T' z))+1
    rw[hFollow _ hz,L.right _ (by simpa only[Int.cast_one] using add_mem (L.maps (hGm (T.maps' hz))) (1:ℤ))]
  · intro z hz
    exact L.left _ (hGm (T.maps' hz))

end GeneralMultibrot.ActualNormalizedFilledEnd
