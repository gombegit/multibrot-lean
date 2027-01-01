/-  Transfer a varying actual outer access to ONE common access
for the same physical parent piece. The exact registered w loop
is kept until its inverse arm cancels. No commutative winding
classification occurs. -/
module
public import GeneralMultibrot.ActualB13VariableStartFamilyUpgrade
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3000000

theorem actual_PieceQc_extract_landed_tail_from_registered_arm {O:Set ℂ}
    {p x y:ℂ}{r s g h:ℝ→ℂ}
    (R:FullPath O p x r)(S:FullPath O p x s)
    (G:LandedPath O x y g)(H:LandedPath O x y h)
    (hA:Lnd O r s)(hWhole:Lnd O (join r g) (join s h)):
    Lnd O g h:=by
  have hC:=S.reverse.refl_class.cat (hWhole.symm.trans
    (hA.cat (Lnd.refl G.1 G.2.1) (R.2.2.2.trans G.2.2.1.symm)))
    (S.reverse.2.2.2.trans ((join_zero _ _).trans S.2.2.1).symm)
  have hi:reversePath (reversePath s)=s:=by funext t; simp[reversePath]
  have hG:=actual_reference_arm_cancel S.reverse G
  have hH:=actual_reference_arm_cancel S.reverse H
  rw[hi] at hG hH
  exact hG.symm.trans (hC.symm.trans hH)

theorem actual_change_outer_arm_word {O:Set ℂ}{p q y x:ℂ}{r s g:ℝ→ℂ}
    (R:FullPath O p y r)(S:FullPath O q y s)(G:LandedPath O y x g):
    Lnd O (join (join r (reversePath s)) (join s g)) (join r g):=by
  have h:=actual_landed_concat_assoc R S.reverse (actual_prefix_landed_path S G)
  have hcancel:=actual_reference_arm_cancel S.reverse G
  have he:reversePath (reversePath s)=s:=by funext t;simp[reversePath]
  rw[he] at hcancel
  exact h.trans (R.refl_class.cat hcancel (by rw[join_zero];exact R.2.2.2.trans S.reverse.2.2.1.symm))

theorem actual_change_outer_arm_same_F {O V:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hMap:MapsTo F O V)
    {p q y x p' q' y' x':ℂ}{r s g r' s' g':ℝ→ℂ}
    (R:FullPath O p y r)(S:FullPath O q y s)(G:LandedPath O y x g)
    (R':FullPath V p' y' r')(S':FullPath V q' y' s')(G':LandedPath V y' x' g')
    (hw:Lnd V (F∘join r (reversePath s)) (join r' (reversePath s')))
    (hf:Lnd V (F∘join s g) (join s' g')):
    Lnd V (F∘join r g) (join r' g'):=by
  have hWord:=hw.cat hf (by rw[Function.comp_apply,join_one,Function.comp_apply,join_zero];exact congrArg F (S.reverse.2.2.2.trans S.2.2.1.symm))
  have hWord':Lnd V (F∘join (join r (reversePath s)) (join s g))
      (join (join r' (reversePath s')) (join s' g')):=by simpa only[comp_join_eq] using hWord
  exact ((actual_change_outer_arm_word R S G).comp hF hMap).symm.trans
    (hWord'.trans (actual_change_outer_arm_word R' S' G'))

/-- The SAME exterior prefix, mapped pointwise, may be removed
from paired proper path classes. No endpoint lift is changed. -/
theorem actual_drop_calibrated_high_prefix {O V:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hMap:MapsTo F O V)
    {p q x p' q' x':ℂ}{h g h' g':ℝ→ℂ}
    (H:FullPath O p q h)(G:LandedPath O q x g)(H':FullPath V p' q' h')(G':LandedPath V q' x' g')
    (hHigh:EqOn (F∘h) h' (Icc 0 1))
    (hWhole:Lnd V (F∘join h g) (join h' g')):
    Lnd V (F∘g) g':=by
  have hp:F p=p':=by simpa only[Function.comp_apply,H.2.2.1,H'.2.2.1] using hHigh zI
  have hq:F q=q':=by simpa only[Function.comp_apply,H.2.2.2,H'.2.2.2] using hHigh oI
  have hx:F x=x':=by simpa only[Function.comp_apply,join_one,G.2.2.2,G'.2.2.2] using hWhole.ends.2
  have FG:LandedPath V q' x' (F∘g):=by
    refine ⟨hF.continuousOn.comp G.1 (mapsTo_univ _ _),hMap.comp G.2.1,?_,?_⟩
    · simpa only[Function.comp_apply,G.2.2.1] using hq
    · simpa only[Function.comp_apply,G.2.2.2] using hx
  have hEq:EqOn (F∘join h g) (join h' (F∘g)) (Icc 0 1):=by
    intro t ht
    simp only[comp_join_eq,join]
    split_ifs with hh
    · exact hHigh ⟨by linarith[ht.1],by linarith⟩
    · rfl
  exact actual_cancel_shared_prefix H' FG G' (hWhole.congr hEq (fun t _=>rfl))

end GeneralMultibrot.ActualB14PieceQc
