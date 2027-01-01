/-
Identify the selected normalized-lag physical flower with its
literal actual stage phase. The earlier original chart is
therefore chosen from the real predecessor phase family, not
an independently chosen model. The periodic inflated fine
island is uniquely identified in the SAME actual palette U.
Source-only reconstruction, fresh kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLSelectedLagEarlierContext
public import GeneralMultibrot.ActualALRelativeFineComponents
public import GeneralMultibrot.ActualALRelativeLagModel
public import GeneralMultibrot.ActualALRelativeLagFineTime
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualALFixedTailModelTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}
    {V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
    (A:PhysicalLagContext G V A₀ N){T':BoundedTower hd E A.support.a b}
    (M:RelativeLagModel A i T')

include M in
/-- Physical absolute period of the actual relative normalized
stage. Exact multiplication, including the fixed primitive
prefix and the preceding satellite factors. -/
theorem actual_DL_relative_absolute_period :
    towerPeriod base T.q (j+i+2)=towerPeriod base T.q (j+1)*towerPeriod 1 T'.relative (i+1):=by
  rw [M.relative]
  rw [show j+i+2=(j+1)+(i+1) by omega]
  rw [towerPeriod_factor]
  exact (actual_tower_period_shift base T.q (j+1) (i+1)).symm

theorem actual_DL_relative_child_fill (Gn:StageCyclicData T (j+i+1)):
    littleFill M.packet.Child.L=littleFill Gn.R.L:=by
  apply A.support.J.injective.image_injective
  rw [M.packet.childFill,(M.S (i+1)).fill,M.fill (i+1),Gn.fill]
  rw [show j+1+(i+1)=j+i+1+1 by omega]

/-- The exact phase in the original current actual physical
stage is the one named by the chosen relative packet. -/
theorem actual_DL_relative_selected_stage_flower (Gn:StageCyclicData T (j+i+1))
    (k:Fin (towerPeriod 1 T'.relative (i+1))):
    ∃k':Fin (towerPeriod base T.q (j+i+2)),
      k'.val=(M.packet.r k).val∧
      actualFlower M.packet.Child.L (M.packet.r k)=actualFlower Gn.R.L k':=by
  let p:=towerPeriod base T.q (j+1)
  let r:=towerPeriod 1 T'.relative (i+1)
  have hP:towerPeriod base T.q (j+i+2)=p*r:=actual_DL_relative_absolute_period A M
  have hQ:T.q (j+i+2)=T'.relative (i+1):=by
    rw [M.relative]
    congr 1
    omega
  have hFill:=actual_DL_relative_child_fill A M Gn
  let k':Fin (towerPeriod base T.q (j+i+2)):=Fin.cast hP.symm (M.packet.r k)
  refine ⟨k',rfl,?_⟩
  -- the finite child-phase index is transported using the actual q equality
  ext z;constructor
  · intro hz
    obtain ⟨a,w,hw,rfl⟩:=mem_iUnion.1 hz
    let a':Fin (T.q (j+i+2)):=Fin.cast hQ.symm a
    refine mem_iUnion.2 ⟨a',w,hFill ▸ hw,?_⟩
    change ((criticalIter d c)^[a'.val*towerPeriod base T.q (j+i+2)+k'.val+1]) w=
      ((criticalIter d c)^[a.val*(p*r)+(M.packet.r k).val+1]) w
    have ha:a'.val=a.val:=rfl
    have hk:k'.val=(M.packet.r k).val:=rfl
    rw [ha,hk,hP]
  · intro hz
    obtain ⟨a,w,hw,rfl⟩:=mem_iUnion.1 hz
    let a':Fin (T'.relative (i+1)):=Fin.cast hQ a
    refine mem_iUnion.2 ⟨a',w,hFill.symm ▸ hw,?_⟩
    change ((criticalIter d c)^[a'.val*(p*r)+(M.packet.r k).val+1]) w=
      ((criticalIter d c)^[a.val*towerPeriod base T.q (j+i+2)+k'.val+1]) w
    have ha:a'.val=a.val:=rfl
    have hk:k'.val=(M.packet.r k).val:=rfl
    rw [ha,hk,hP]

/-- Unique actual periodic inflated fine island in the supplied
same literal U palette, containing the chosen base physical
flower. Its fine target equals the chosen coarse label.
No arbitrary branch choice. -/
theorem actual_DL_relative_selected_periodic_fine
    (Gn:StageCyclicData T (j+i+1))
    (s:ℕ)(U:RelativeFineTimeData A M (s*towerPeriod 1 T'.relative (i+1)))
    (k:Fin (towerPeriod 1 T'.relative (i+1))):
    ∃!l:Fin U.P.m,actualFlower M.packet.Child.L (M.packet.r k)⊆U.P.D l∧U.P.index l=k:=by
  let p:=towerPeriod base T.q (j+1)
  let r:=towerPeriod 1 T'.relative (i+1)
  let t:=s*r
  let F:=((criticalIter d c)^[p*t])
  let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
  let B:=C k
  obtain ⟨k',_,hK⟩:=actual_DL_relative_selected_stage_flower A M Gn k
  have hPer:towerPeriod base T.q (j+i+2)=p*r:=actual_DL_relative_absolute_period A M
  have hTime:p*t=s*towerPeriod base T.q (j+i+2):=by rw [hPer];dsimp[t];ring
  have hCycle:((finRotate (towerPeriod base T.q (j+i+2)):Fin (towerPeriod base T.q (j+i+2))→Fin (towerPeriod base T.q (j+i+2)))^[p*t]) k'=k':=by
    rw [hTime]
    exact actual_full_cycle_iterate_return (finRotate _) (actual_finRotate_full_cycle Gn.per.1) s k'
  have hInv:MapsTo F B B:=by
    rw [show B=actualFlower Gn.R.L k' from hK]
    simpa only [hCycle] using actual_cycle_iterate_maps (finRotate _) (actualFlower Gn.R.L) Gn.maps (p*t) k'
  have hQphase:((finRotate p:Fin p→Fin p)^[p*t]) G.center=G.center:=by
    rw [Nat.mul_comm p t]
    exact actual_full_cycle_iterate_return (finRotate p) (actual_finRotate_full_cycle G.per.1) t G.center
  have hQinv:MapsTo F (actualFlower G.R.L G.center) (actualFlower G.R.L G.center):=by
    simpa only [hQphase] using actual_cycle_iterate_maps (finRotate p) (actualFlower G.R.L) G.maps (p*t) G.center
  have hQcap:G.K 0⊆G.K t:=by
    rw [G.baseCap,G.K_eq]
    exact (G.conn G.center).subset_connectedComponentIn G.centerZero hQinv
  have hSub:B⊆⋃l,U.P.D l:=by
    rw [U.P.physicalUnion]
    intro z hz
    exact ⟨hQcap (M.marked.coarseSub _ hz),mem_iUnion.2 ⟨k,hInv hz⟩⟩
  obtain ⟨z,hz⟩:=(M.marked.coarse.nontrivial k).nonempty
  obtain ⟨l,hl⟩:=mem_iUnion.1 (hSub hz)
  have hE:B⊆U.P.D l:=actual_finite_closed_partition_member U.P.compact U.P.disjoint
    (M.marked.coarse.conn k) hSub (show (B∩U.P.D l).Nonempty from ⟨z,hz,hl⟩)
  have hIdx:U.P.index l=k:=by
    by_contra hne
    exact disjoint_left.1 (M.marked.coarse.disjoint hne) (U.P.maps l hl) (hInv hz)
  exact ⟨l,⟨hE,hIdx⟩,fun l' h=>by
    by_contra hne
    exact disjoint_left.1 (U.P.disjoint hne) (h.1 hz) (hE hz)⟩

/-- Periodic inflated fine island belongs to the actual earlier
original inverse cap selected by its base, since its full return
lands in that base and it meets the earlier cap at a genuine
point of the base. This also proves all complete selected H4
contact points are inside the earlier original cap. -/
theorem actual_DL_relative_periodic_fine_in_earlier
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (s:ℕ)(U:RelativeFineTimeData A M (s*towerPeriod 1 T'.relative (i+1)))
    (k:Fin (towerPeriod 1 T'.relative (i+1)))
    (l:Fin U.P.m)(hE:actualFlower M.packet.Child.L (M.packet.r k)⊆U.P.D l)
    (hIdx:U.P.index l=k)
    (r:Fin (towerPeriod base T.q (j+i+1)))
    (hParent:actualFlower M.packet.Child.L (M.packet.r k)⊆actualFlower Gp.R.L r):
    let n:=towerPeriod base T.q (j+i+1)
    let t:=s*T.q (j+i+1)*n
    let F:=((criticalIter d c)^[t])
    let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
    U.P.D l⊆B:=by
  dsimp only
  let n:=towerPeriod base T.q (j+i+1)
  let m:=s*T.q (j+i+1)
  let t:=m*n
  let f:=criticalIter d c
  let F:=f^[t]
  let P:=actualFlower Gp.R.L
  let B:=connectedComponentIn (F⁻¹'P r) (f^[r.val] Gp.y)
  let C:=actualFlower M.packet.Child.L (M.packet.r k)
  have hTime:towerPeriod base T.q (j+1)*(s*towerPeriod 1 T'.relative (i+1))=t:=by
    rw [show t=s*towerPeriod base T.q (j+i+2) by change s*T.q (j+i+1)*n=s*(n*T.q (j+i+1));ring]
    rw [actual_DL_relative_absolute_period A M]
    ring
  have hRet:=actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle Gp.per.1) m r
  have hInv:MapsTo F (P r) (P r):=by
    change ((finRotate n : Fin n→Fin n)^[t]) r=r at hRet
    have hMap:=actual_cycle_iterate_maps (finRotate n) P Gp.maps t r
    rw [hRet] at hMap
    exact hMap
  have hPB:P r⊆B:=(Gp.conn r).subset_connectedComponentIn (Gp.anchor r) hInv
  obtain ⟨z,hz⟩:=(M.marked.coarse.nontrivial k).nonempty
  have hzB:z∈B:=hPB (hParent hz)
  have hMaps:U.P.D l⊆F⁻¹'P r:=by
    intro w hw
    have H:=U.P.maps l hw
    rw [hIdx,hTime] at H
    exact hParent H
  have hBz:B=connectedComponentIn (F⁻¹'P r) z:=connectedComponentIn_eq hzB
  change U.P.D l⊆B
  rw [hBz]
  exact (U.P.conn l).subset_connectedComponentIn (hE hz) hMaps


/-- Direct specialization to the SAME real relative AL palette,
lagged source cap and selected base index. No independently
reselected earlier physical point or compact phase. All earlier
geometry and degree budgets are established before choosing a
measurable retained subfamily. -/
theorem actual_DL_relative_selected_earlier_context
    (hV:V={z:ℂ|greenPotential d c z<1})
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈multibrotSet d)
    (s:ℕ)(hs:s≤10*b)(hq:∀n,T.q n≤b)
    (U:RelativeFineTimeData A M (s*towerPeriod 1 T'.relative (i+1)))
    (k:Fin (towerPeriod 1 T'.relative (i+1)))
    (Prev:∀r:Fin (towerPeriod base T.q (j+i+1)),FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L r))
    {W:ℝ}(hW:0≤W)(hWidth:(Prev Gp.center).h⁻¹≤W):
    let t:=s*T.q (j+i+1)*towerPeriod base T.q (j+i+1)
    let F:=((criticalIter d c)^[t])
    let Bbase:=actualFlower M.packet.Child.L (M.packet.r k)
    let oldV:=F⁻¹'{z:ℂ|greenPotential d c z<1}
    let L:=F⁻¹'(⋃r,actualFlower Gp.R.L r)
    ∃k':Fin (towerPeriod base T.q (j+i+2)),Bbase=actualFlower Gn.R.L k'∧
      ∃r:Fin (towerPeriod base T.q (j+i+1)),Bbase⊆actualFlower Gp.R.L r∧
      let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
      ∃Aprev:FilledEnd (F⁻¹'flowerComplement Gp.R.L 1) B,
        Nonempty (MarkedReturn Aprev (Prev r) F (d^(s*T.q (j+i+1))))∧
        Bbase⊆B∧
        (∃l:Fin U.P.m,U.P.index l=k∧Bbase⊆U.P.D l∧U.P.D l⊆B)∧
        ∃Ring:RingCoordinates Aprev.D (Aprev.H ''Bbase),
          Ring.h⁻¹≤(d:ℝ)^(10*b*b)*W∧
          Nonempty (CoherentDoubleSewnPalette (A.time.A (s*towerPeriod 1 T'.relative (i+1))) Aprev oldV L):=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+i+1)
  let lagTime:=s*towerPeriod 1 T'.relative (i+1)
  let t:=s*T.q (j+i+1)*n
  let F:=((criticalIter d c)^[t])
  let R:=A.time.A lagTime
  let Bbase:=actualFlower M.packet.Child.L (M.packet.r k)
  obtain ⟨k',_,hEq⟩:=actual_DL_relative_selected_stage_flower A M Gn k
  have hBase:actualFlower Gn.R.L k'⊆G.K 0:=hEq ▸ M.marked.coarseSub k
  have hTime:towerPeriod base T.q (j+1)*lagTime=t:=by
    have ht:t=s*towerPeriod base T.q (j+i+2):=by
      change s*T.q (j+i+1)*n=s*(n*T.q (j+i+1))
      ring
    rw [ht,actual_DL_relative_absolute_period A M]
    dsimp[lagTime]
    ring
  -- Keep the literal physical chart R when substituting the
  -- common original Green cap.
  have hRY:G.Y V lagTime=G.Y {z:ℂ|greenPotential d c z<1} lagTime:=congrArg (fun V=>G.Y V lagTime) hV
  let R':=reindexFilled hRY rfl R
  obtain ⟨r,hParent,Aprev,Ret,hBbase,Ring,hRing,hPal⟩:=actual_selected_lag_earlier_context G Gp Gn
    (by omega) hE hc k' hBase s b lagTime hs (hq _) hTime R' Prev hW hWidth
  change Bbase=actualFlower Gn.R.L k' at hEq
  have hParent':Bbase⊆actualFlower Gp.R.L r:=hEq.symm ▸ hParent
  obtain ⟨l,hl,_⟩:=actual_DL_relative_selected_periodic_fine A M Gn s U k
  have hFine:=actual_DL_relative_periodic_fine_in_earlier A M Gp Gn s U k l hl.1 hl.2 r hParent'
  -- The exact physical palette from the same R' has identical
  -- D,H,Q and compact data to R; transport its defining type,
  -- not a new Riemann chart.
  have hPalR:Nonempty (CoherentDoubleSewnPalette R Aprev
      (F⁻¹'{z:ℂ|greenPotential d c z<1}) (F⁻¹'(⋃r,actualFlower Gp.R.L r))):=by
    let H:=fun (X:Set ℂ) (he:X=G.Y {z:ℂ|greenPotential d c z<1} lagTime)
      (B:FilledEnd X (G.K lagTime))=>
      Nonempty (CoherentDoubleSewnPalette (reindexFilled he rfl B) Aprev
        (F⁻¹'{z:ℂ|greenPotential d c z<1}) (F⁻¹'(⋃r,actualFlower Gp.R.L r)))→
      Nonempty (CoherentDoubleSewnPalette B Aprev
        (F⁻¹'{z:ℂ|greenPotential d c z<1}) (F⁻¹'(⋃r,actualFlower Gp.R.L r)))
    have hTransport:∀ X he B,H X he B:=by
      intro X he B
      cases he
      exact id
    exact hTransport _ hRY R hPal
  have hBaseEarlier:Bbase⊆connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y):=
    hEq.symm ▸ hBbase
  refine ⟨k',hEq,r,hParent',Aprev,Ret,hBaseEarlier,⟨l,hl.2,hl.1,hFine⟩,?_⟩
  let hRing' : RingCoordinates Aprev.D (Aprev.H ''Bbase):=hEq.symm ▸ Ring
  have hH:hRing'.h=Ring.h:=by
    -- Natural transport of a ring along an equal physical compact
    -- argument leaves the actual height unchanged.
    let C:=fun (P Q:Set ℂ) (he:P=Q) (Z:RingCoordinates Aprev.D (Aprev.H ''Q))=>
      ((he.symm ▸ Z):RingCoordinates Aprev.D (Aprev.H ''P)).h=Z.h
    have hNat:∀ P Q he Z,C P Q he Z:=by intro P Q he Z;cases he;rfl
    exact hNat _ _ hEq Ring
  exact ⟨hRing',hH.symm ▸ hRing,hPalR⟩

end GeneralMultibrot.ActualALMeasuredSelection
