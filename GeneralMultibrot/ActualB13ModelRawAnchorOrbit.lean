/- The literal normalized finite old mark orbit is the image of
the ORIGINAL paired raw satellite phase-zero divider under one
fixed old chart. Its model value shift is the true N-iterate,
not the original one-iterate. -/
module
public import GeneralMultibrot.ActualB13StageUniqueLowerAnchor
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_model_chart_iterate_on_littleFill {d N:ℕ}{hd:2≤d}{c:ℂ}
    (T:TrackedReturn d hd c N)(Ca:ModelChart T){z:ℂ}(hz:z∈littleFill T.L):
    ∀k:ℕ,Ca.J (((criticalIter d c)^[N])^[k] z)=(criticalIter d Ca.a)^[k] (Ca.J z):=by
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>
    have hk:((criticalIter d c)^[N])^[k] z∈littleFill T.L:=
      (show MapsTo ((criticalIter d c)^[N]) (littleFill T.L) (littleFill T.L) from
        fun _ hz=>littleFill_return_invariant T.L hz).iterate k hz
    rw[iterate_succ_apply',iterate_succ_apply',Ca.Conj _ (Ca.KV hk),ih]

theorem actual_raw_anchor_orbit_equals_chosen_model_cell {d N p q:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(T:TrackedReturn d hd c N)(Ca:ModelChart T)
    (Child:TrackedReturn d hd c (N*(p*q)))
    (hChild:littleFill Child.L⊆littleFill T.L)
    {z:ℂ}(hz:z∈littleFill Child.L)(hPer:PeriodicPointOfPeriod d c z (N*p))
    (hp:0<p)(hq:2≤q)
    (S:Stage hd E Ca.a p q)(L:LittleReturn d Ca.a (p*q))
    (hFill:littleFill L=stageZeroSurvivor S Ca.a)
    (hImg:Ca.J '' littleFill Child.L=littleFill L)
    {H:ℝ}{X:Set ℂ}(C:CellSystem hd Ca.a H L X):
    (∀k:ℕ,Ca.J (((criticalIter d c)^[N])^[k+1] z)=(criticalIter d Ca.a)^[k] C.y)∧
      (range (fun i:Fin p=>Ca.J (((criticalIter d c)^[N])^[i.val+1] z)))=
        range (fun i:Fin p=>(criticalIter d Ca.a)^[i.val] C.y):=by
  have hzM:Ca.J z∈littleFill L:=hImg ▸ mem_image_of_mem Ca.J hz
  have hIter:=actual_model_chart_iterate_on_littleFill T Ca (hChild hz)
  have hP:orbitPoint d Ca.a (Ca.J z) p=Ca.J z:=by
    change (criticalIter d Ca.a)^[p] (Ca.J z)=Ca.J z
    rw[←hIter p,←Function.iterate_mul,show (criticalIter d c)^[N*p] z=z from hPer.2]
  have hpLt:p<p*q:=by
    simpa only[Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp
  have hVal:=actual_zero_anchor_maps_to_same_cell hd E hE S L hFill C hzM hp hpLt hP
  have hAll(k:ℕ):Ca.J (((criticalIter d c)^[N])^[k+1] z)=(criticalIter d Ca.a)^[k] C.y:=by
    rw[hIter,iterate_succ_apply,hVal]
  exact ⟨hAll,by congr 1;funext i;exact hAll i.val⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
