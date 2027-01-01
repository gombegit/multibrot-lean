/-
Private general-degree Multibrot. AL3.5(a) geometric growth:
one physical separator at depth ≤p generates h distinct separating
preimage vertices by total depth hp, using the true map p-fold.
-/
module
public import GeneralMultibrot.ActualOuterFirstSeparator

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.ActualOuterCellSeparators
open GeneralMultibrot.ActualOuterFirstSeparator GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
noncomputable section
namespace GeneralMultibrot.ActualOuterSeparatorGrowth
set_option maxHeartbeats 2000000

theorem actual_outer_separator_growth {d p:ℕ} (hd:2≤d) {c x z a v:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (hOld:∀w∈X,∃n,PeriodicPointOfPeriod d c w n)
    (hInv:MapsTo (criticalIter d c) X X)
    (hxK:x∈filledJuliaSet d c) (hxCl:x∈closure (cell d hd c X H a))
    (hz:z∈cell d hd c X H a)
    (hxP:(criticalIter d c)^[p] x=x) (hzP:(criticalIter d c)^[p] z=z)
    (hv:(criticalIter d c)^[p] v∈X) (hSep:RaySeparates hd c v x z) :
    ∀h:ℕ,∃Y:Finset ℂ,Y.card=h∧
      (∀w∈Y,w∈cell d hd c X H a∧(criticalIter d c)^[h*p] w∈X∧RaySeparates hd c w x z) := by
  classical
  let f:=criticalIter d c
  have hV:∀k:ℕ,(f^[p+k]) v∈X:=by
    intro k
    rw [Nat.add_comm,iterate_add_apply]
    exact (hInv.iterate k) hv
  intro h
  induction h with
  | zero=>exact ⟨∅,rfl,by simp⟩
  | succ h ih=>
    obtain ⟨Y,hCard,hY⟩:=ih
    have hLift(w:↥Y):∃u:ℂ,f^[p] u=w.1∧RaySeparates hd c u x z:=by
      apply actual_separator_pullback_iterate hd hc hOld p (h*p) w.1 x z (hY _ w.2).2.1
      rw [hxP,hzP]
      exact (hY _ w.2).2.2
    choose L hIm hS using hLift
    have hInj:Injective L:=by
      intro s t he
      apply Subtype.ext
      exact (hIm s).symm.trans ((congrArg (f^[p]) he).trans (hIm t))
    let Z:=Y.attach.map ⟨L,hInj⟩
    have hvZ:v∉Z:=by
      intro he
      obtain ⟨w,hw,e⟩:=Finset.mem_map.1 he
      have hE:f^[p] v=w.1:=by rw [←e];exact hIm w
      have hwNot:= (actual_separator_vertex_in_own_host hd hc.1 hH hxK hxCl hz (hY _ w.2).2.2).1
      exact hwNot (hE ▸ hv)
    refine ⟨insert v Z,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hvZ]
      simpa [Z,hCard]
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl|hu
      · have hEq:(h+1)*p=p+h*p:=by rw [Nat.add_mul,one_mul,Nat.add_comm]
        exact ⟨(actual_separator_vertex_in_own_host hd hc.1 hH hxK hxCl hz hSep).2,
          by rw [hEq];exact hV _,hSep⟩
      · obtain ⟨w,hw,rfl⟩:=Finset.mem_map.1 hu
        have hSep':RaySeparates hd c (L w) x z:=hS w
        refine ⟨(actual_separator_vertex_in_own_host hd hc.1 hH hxK hxCl hz hSep').2,?_,hSep'⟩
        change f^[(h+1)*p] (L w)∈X
        rw [show (h+1)*p=h*p+p by rw [Nat.add_mul,one_mul],iterate_add_apply,hIm]
        exact (hY _ w.2).2.1

end GeneralMultibrot.ActualOuterSeparatorGrowth
