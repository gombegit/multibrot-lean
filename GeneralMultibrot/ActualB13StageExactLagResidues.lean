/-  Actual arbitrary-lag physical flower parent is the literal
arithmetic residue (not an abstract chosen parent). The zero orbit
marker in each later flower identifies its actual earlier phase.
Consequently an old flower meets exactly those later flowers at
its congruence residue; their entire union is retained. -/
module
public import GeneralMultibrot.ActualDLStageEarlierPhaseReservoir
public import GeneralMultibrot.ActualALStageSiblingExclusion
@[expose] public section
noncomputable section
open scoped Fin.NatCast
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualALStageSiblingExclusion
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_stage_flower_parent_exact_residue {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}(hE:∀w,E.chart w=parameterPhi d hd w)
    {j l:ℕ}(G:StageCyclicData T j)(F:StageCyclicData T l)(hjl:j≤l)
    (k:Fin (towerPeriod base T.q (l+1))):
    actualFlower F.R.L k⊆actualFlower G.R.L
      ⟨k.val%towerPeriod base T.q (j+1),Nat.mod_lt _ G.per.1⟩:=by
  let n:=towerPeriod base T.q (j+1)
  let r:Fin n:=⟨k.val%n,Nat.mod_lt _ G.per.1⟩
  haveI:NeZero n:=⟨G.per.1.ne'⟩
  let f:=criticalIter d c
  have hIter:∀t:ℕ,∀h:Fin n,((finRotate n:Fin n→Fin n)^[t]) h=h+(t:Fin n):=by
    intro t
    induction t with
    | zero=>intro h;simp
    | succ t ih=>intro h;rw[iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  have hRot:((finRotate n:Fin n→Fin n)^[k.val+1]) G.center=r:=by
    rw[hIter]
    apply Fin.ext
    change (G.center+((k.val+1:ℕ):Fin n)).val=k.val%n
    rw[Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    have h:G.center.val+1=n:=G.centerLast
    rw[show G.center.val+(k.val+1)=n+k.val by omega,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod]
  have hMarker:f^[k.val+1] 0∈actualFlower G.R.L r:=by
    simpa only[hRot] using actual_cycle_iterate_maps (finRotate n) (actualFlower G.R.L) G.maps (k.val+1) G.center G.centerZero
  have hq:0<T.q (l+1):=by have:2≤T.q (l+1):=(T.stage (l+1)).S.q_ge;omega
  have hMarker':f^[k.val+1] 0∈actualFlower F.R.L k:=by
    apply mem_iUnion.2
    refine ⟨⟨0,hq⟩,?_⟩
    simpa only[Nat.zero_mul,Nat.zero_add] using mem_image_of_mem (f^[k.val+1]) F.R.zero
  obtain ⟨a,ha,_⟩:=actual_stage_phase_flower_parent hE G F hjl k
  have haR:a=r:=by
    by_contra hne
    exact disjoint_left.1 (G.disjoint a r hne) (ha hMarker') hMarker
  rw[haR] at ha
  exact ha

theorem actual_stage_lag_center_residue_union {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}(hE:∀w,E.chart w=parameterPhi d hd w)
    {j l p:ℕ}(G:StageCyclicData T j)(F:StageCyclicData T l)(hjl:j≤l)
    (hP:towerPeriod base T.q (l+1)=towerPeriod base T.q (j+1)*p)
    (r:Fin p→Fin (towerPeriod base T.q (l+1)))
    (hr:∀k,(r k).val+1=towerPeriod base T.q (j+1)*(k.val+1)):
    (⋃k:Fin p,actualFlower F.R.L (r k))=actualFlower G.R.L G.center∩⋃k,actualFlower F.R.L k:=by
  let n:=towerPeriod base T.q (j+1)
  have hn:0<n:=G.per.1
  have hParent(k:Fin (towerPeriod base T.q (l+1))):
      actualFlower F.R.L k⊆actualFlower G.R.L ⟨k.val%n,Nat.mod_lt _ hn⟩:=
    actual_stage_flower_parent_exact_residue hE G F hjl k
  have hCenterMod(k:Fin p):⟨(r k).val%n,Nat.mod_lt _ hn⟩=G.center:=by
    apply Fin.ext
    have hM:(r k).val%n+1=n:=by
      have hD:n∣((r k).val+1):=⟨k.val+1,hr k⟩
      have h0:=Nat.mod_eq_zero_of_dvd hD
      have hlt:=Nat.mod_lt (r k).val hn
      rw[Nat.add_mod] at h0
      by_cases h:n=1
      · rw[h,Nat.mod_one]
      · have h1:1%n=1:=Nat.mod_eq_of_lt (by omega)
        rw[h1] at h0
        by_contra hne
        have hlt':(r k).val%n+1<n:=by omega
        rw[Nat.mod_eq_of_lt hlt'] at h0
        omega
    change (r k).val%n=G.center.val
    exact Nat.add_right_cancel (hM.trans G.centerLast.symm)
  ext z
  constructor
  · intro hz
    obtain ⟨k,hk⟩:=mem_iUnion.1 hz
    exact ⟨hCenterMod k ▸ hParent (r k) hk,mem_iUnion.2 ⟨r k,hk⟩⟩
  · rintro ⟨hOld,hNew⟩
    obtain ⟨k,hk⟩:=mem_iUnion.1 hNew
    have hEq:⟨k.val%n,Nat.mod_lt _ hn⟩=G.center:=by
      by_contra hne
      exact disjoint_left.1 (G.disjoint _ _ hne) (hParent k hk) hOld
    have hMod:k.val%n+1=n:=by
      have he:=congrArg Fin.val hEq
      exact (congrArg (·+1) he).trans G.centerLast
    have hE:k.val+1=n*(k.val/n+1):=by
      have h:=Nat.mod_add_div k.val n
      rw[Nat.mul_add,mul_one]
      omega
    have hLt:k.val/n<p:=(Nat.div_lt_iff_lt_mul hn).2 (by simpa only[hP,Nat.mul_comm] using k.isLt)
    let t:Fin p:=⟨k.val/n,hLt⟩
    have he:r t=k:=Fin.ext (Nat.add_right_cancel ((hr t).trans hE.symm))
    exact mem_iUnion.2 ⟨t,he.symm ▸ hk⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
