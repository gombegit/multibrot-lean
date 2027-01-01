/-  Literal lag packet → global same physical selected stage. The
central comparison uses the ACTUAL A.time.A 0 chart and ACTUAL
M.marked.B.S on its sewn disk. Exact fill and period identities
are established by the original relative packet, never by claiming
its hybrid chart is conformal. -/
module
public import GeneralMultibrot.ActualB13LiteralLagMarkedWidthComparison
public import GeneralMultibrot.ActualB13StageExactLagResidues
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALStageSiblingExclusion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_literal_lag_marked_width_comparison_relabel {p r m:ℕ}{V Y B:Set ℂ}
    {K:Fin p→Set ℂ}{L:Fin r→Set ℂ}{L':Fin m→Set ℂ}(i:Fin p)(j:Fin m→Fin r)
    (hVo:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hK:∀k,IsCompact (K k))(hKc:∀k,IsPreconnected (K k))
    (hKf:∀k,IsPreconnected (K k)ᶜ)(hKn:∀k,(K k).Nontrivial)
    (hKV:∀k,K k⊆V)(hKDis:Pairwise (fun k l=>Disjoint (K k) (K l)))
    (hL:∀k,IsCompact (L k))(hLc:∀k,IsPreconnected (L k))
    (hLf:∀k,IsPreconnected (L k)ᶜ)(hLn:∀k,(L k).Nontrivial)
    (hLK:(⋃k,L k)⊆⋃k,K k)(hMeet:∀k,(K k∩⋃l,L l).Nonempty)
    (hExact:⋃k:Fin m,L (j k)=K i∩⋃l,L l)
    (hY:Y=physicalDomain V K)(hB:B=K i)(hL':∀k,L' k=L (j k))
    (A:FilledEnd Y B)(G:MarkedSystem V L)(M:MarkedSystem A.D (fun k:Fin m=>A.H '' L' k)):
    ((∀k:Fin m,(G.h (some (j k)))⁻¹≤(M.h (some k))⁻¹)∧
      ∀k:Fin m,(M.h (some k))⁻¹≤(G.h (some (j k)))⁻¹+A.h⁻¹)∧
      (M.h none)⁻¹≤A.h⁻¹:=by
  subst Y
  subst B
  have hFun:L'=fun k=>L (j k):=funext hL'
  subst L'
  exact actual_literal_lag_marked_width_comparison i j hVo hVs hVb hK hKc hKf hKn hKV hKDis
    hL hLc hLf hLn hLK hMeet hExact A G M

theorem actual_exact_relative_lag_packet_widths {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}
    {V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (hED:∀w,E.chart w=parameterPhi d hd w)
    (hVo:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hKV:∀k,actualFlower G.R.L k⊆V)
    (F:StageCyclicData T (j+i+1))
    (Global:MarkedSystem V (actualFlower F.R.L)):
    ∃r:Fin (towerPeriod 1 T'.relative (i+1))→Fin (towerPeriod base T.q (j+i+2)),
      (∀k,(r k).val=(M.packet.r k).val)∧
      (∀k,((Global.h (some (r k)))⁻¹≤((M.marked.B.S).h (some k))⁻¹))∧
      (∀k,((M.marked.B.S).h (some k))⁻¹≤((Global.h (some (r k)))⁻¹+(A.time.A 0).h⁻¹))∧
      ((M.marked.B.S).h none)⁻¹≤(A.time.A 0).h⁻¹:=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod 1 T'.relative (i+1)
  let K:=actualFlower G.R.L
  let L:=actualFlower F.R.L
  have hPer:towerPeriod base T.q (j+i+2)=n*p:=actual_DL_relative_absolute_period A M
  choose r hr hrEq using fun k:Fin p=>actual_DL_relative_selected_stage_flower A M F k
  have hr':∀k,(r k).val+1=n*(k.val+1):=by intro k;rw[hr];exact M.packet.r_formula k
  have hExact:⋃k:Fin p,L (r k)=K G.center∩⋃k,L k:=
    actual_stage_lag_center_residue_union hED G F (by omega) hPer r hr'
  have hLK:(⋃k,L k)⊆⋃k,K k:=actual_stage_cyclic_union_nested hED G F (by omega)
  have hMeet(k:Fin n):(K k∩⋃l,L l).Nonempty:=by
    have hp:0<p:=by have:=M.pPos;omega
    have hnle:n≤towerPeriod base T.q (j+i+2):=by rw[hPer];exact Nat.le_mul_of_pos_right _ hp
    let t:Fin (towerPeriod base T.q (j+i+2)):=⟨k.val,k.isLt.trans_le hnle⟩
    have hParent:=actual_stage_flower_parent_exact_residue hED G F (by omega) t
    have he:⟨t.val%n,Nat.mod_lt _ G.per.1⟩=k:=Fin.ext (by dsimp[t];exact Nat.mod_eq_of_lt k.isLt)
    obtain ⟨w,hw⟩:=(F.nontrivial t).nonempty
    exact ⟨w,he ▸ hParent hw,mem_iUnion.2 ⟨t,hw⟩⟩
  have hY:G.Y V 0=physicalDomain V K:=by
    simp[StageCyclicData.Y,depthDomain,physicalDomain,K]
  have hB:G.K 0=K G.center:=G.baseCap
  have h:=actual_literal_lag_marked_width_comparison_relabel G.center r hVo hVs hVb
    G.compact G.conn G.full G.nontrivial hKV (fun _ _ he=>G.disjoint _ _ he)
    F.compact F.conn F.full F.nontrivial hLK hMeet hExact hY hB hrEq (A.time.A 0) Global M.marked.B.S
  exact ⟨r,hr,h.1.1,h.1.2,h.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
