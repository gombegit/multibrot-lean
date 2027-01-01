/-  The exact PcEx input from Side.step and Side.tail. The
actual high-class prefix, parent omega, radial bridge, metric
τ and literal child radius remain in their original order. -/
module
public import GeneralMultibrot.ActualB14PieceQcCommonOuterArmClass
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3000000

theorem actual_metric_step_and_tail_class {O:Set ℂ}{p q x y z a:ℂ}
    {h ω r τ v ωnext E:ℝ→ℂ}
    (H:FullPath O p q h)(W:FullPath O q x ω)(R:FullPath O x y r)(T:FullPath O y z τ)
    (V:LandedPath O z a v)(N:FullPath O p z ωnext)
    (hStep:Lnd O ωnext (join h (join ω (join r τ))))
    (hTail:Lnd O (join ωnext v) E):
    Lnd O (join h (join ω (join r (join τ v)))) E:=by
  have hC:=hStep.cat (Lnd.refl V.1 V.2.1) (N.2.2.2.trans V.2.2.1.symm)
  have h1:=actual_landed_concat_assoc H (W.cat (R.cat T)) V
  have h2:=actual_landed_concat_assoc W (R.cat T) V
  have h3:=actual_landed_concat_assoc R T V
  have h23:=h2.trans (W.refl_class.cat h3 (by rw[join_zero,join_zero];exact W.2.2.2.trans R.2.2.1.symm))
  have hAll:=h1.trans (H.refl_class.cat h23 (by rw[join_zero,join_zero];exact H.2.2.2.trans W.2.2.1.symm))
  exact hAll.symm.trans (hC.symm.trans hTail)

/-- Paired actual comparison of the metric terminal chain without
requiring F to map the full physical low paths pointwise. -/
theorem actual_metric_step_cmp_drop_high {O V:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hMap:MapsTo F O V)
    {p q x y z a p' q' x' y' z' a':ℂ}
    {h ω r τ v ωnext E h' ω' r' τ' v' ωnext' E':ℝ→ℂ}
    (H:FullPath O p q h)(W:FullPath O q x ω)(R:FullPath O x y r)(T:FullPath O y z τ)
    (Z:LandedPath O z a v)(N:FullPath O p z ωnext)
    (H':FullPath V p' q' h')(W':FullPath V q' x' ω')(R':FullPath V x' y' r')(T':FullPath V y' z' τ')
    (Z':LandedPath V z' a' v')(N':FullPath V p' z' ωnext')
    (hStep:Lnd O ωnext (join h (join ω (join r τ))))(hStep':Lnd V ωnext' (join h' (join ω' (join r' τ'))))
    (hTail:Lnd O (join ωnext v) E)(hTail':Lnd V (join ωnext' v') E')
    (hHigh:EqOn (F∘h) h' (Icc 0 1))(hE:Lnd V (F∘E) E'):
    Lnd V (F∘join ω (join r (join τ v))) (join ω' (join r' (join τ' v'))):=by
  have hFull:=(actual_metric_step_and_tail_class H W R T Z N hStep hTail).comp hF hMap
  have hFull':=actual_metric_step_and_tail_class H' W' R' T' Z' N' hStep' hTail'
  let G:=actual_prefix_landed_path W (actual_prefix_landed_path R (actual_prefix_landed_path T Z))
  let G':=actual_prefix_landed_path W' (actual_prefix_landed_path R' (actual_prefix_landed_path T' Z'))
  exact actual_drop_calibrated_high_prefix hF hMap H G H' G' hHigh (hFull.trans (hE.trans hFull'.symm))

end GeneralMultibrot.ActualB14PieceQc
