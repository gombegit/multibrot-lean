/- Exact physical latest-divider transport from the SAME relative
AL newest-star phase to the SAME original absolute Fat context.
The relative hybrid J is used only on its true filled support.
The absolute Level is only a uniqueness proof comparator for
the old physical phase, and never replaces F or a measured chart. -/
module
public import GeneralMultibrot.ActualDLH4AbsoluteShortPhaseRoot
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualALGlobalOuterRoute
public import GeneralMultibrot.ActualDLStageMarkedReturn
@[expose] public section
open Set Function Filter Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualALFixedTailModelTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLStageMarkedReturn GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}
    {V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
    (A:PhysicalLagContext G V A₀ N){T':BoundedTower hd E A.support.a b}
    (M:RelativeLagModel A i T')
    [NeZero (towerPeriod 1 T'.relative (i+1))]

theorem actual_H4_relative_root_absolute_fat (hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d)
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    {x:↥(M.Z i).X}(hx:x∈modelInnerCenters A M)
    (k:Fin (towerPeriod 1 T'.relative (i+1)))
    (hRoot:x.val=(criticalIter d A.support.a)^[k.val] (M.Z i).cell.y)
    (k':Fin (towerPeriod base T.q (j+i+2)))(hk':k'.val=(M.packet.r k).val):
    A.support.J.symm x.val=(F.C k').H.symm F.β:=by
  let f:=criticalIter d c
  let g:=criticalIter d A.support.a
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod base T.q (j+i+2)
  let r:=towerPeriod 1 T'.relative i
  let m:=towerPeriod 1 T'.relative (i+1)
  let J:=A.support.J
  let L:=A.support.P.L
  let S₀:=(T.stage (j+i+1)).S
  have hn:0<n:=G.per.1
  have hr:0<r:=(M.Z i).per.1
  have hrm:r<m:=by
    change r<r*T'.relative i
    have hq:= (T'.bound i).1
    nlinarith
  have hp:p=n*m:=actual_DL_relative_absolute_period A M
  have hnr:n*r<p:=by rw [hp];exact mul_lt_mul_of_pos_left hrm hn
  have hImage:J ''littleFill Gp.R.L=littleFill (M.S i).P.L:=by
    rw [(M.S i).fill,M.fill i,Gp.fill]
    rw [show j+1+i=j+i+1 by omega]
  have hInv:MapsTo (f^[n]) (littleFill L) (littleFill L):=fun _ hz=>littleFill_return_invariant L hz
  have hCon:∀t:ℕ,∀z∈littleFill L,J (f^[n*t] z)=g^[t] (J z):=by
    intro t z hz
    rw [iterate_mul]
    induction t with
    | zero=>rfl
    | succ t ih=>
      rw [iterate_succ_apply',iterate_succ_apply']
      rw [A.support.conjugacy _ (littleFill_subset_U L (hInv.iterate t hz)),ih]
  obtain ⟨r₀,_,hr₀⟩:=Finset.mem_image.1 hx
  have hxImage:x.val=g^[r₀.val] (M.Z i).y:= (congrArg Subtype.val hr₀).symm
  have hxFix:g^[r] x.val=x.val:=by
    rw [hxImage,←iterate_add_apply,Nat.add_comm,iterate_add_apply,show g^[r] (M.Z i).y=(M.Z i).y from (M.Z i).per.periodic.2]
  have hxK:x.val∈filledJuliaSet d A.support.a:=periodicPoint_bounded_orbit ⟨hr,hxFix⟩
  have hxPhysical:J.symm x.val∈littleFill L:=by
    obtain ⟨z,hz,he⟩:=(A.support.image.symm ▸ hxK : x.val∈J ''littleFill L)
    rw [←he,J.symm_apply_apply]
    exact hz
  have hPhysicalFix:f^[n*r] (J.symm x.val)=J.symm x.val:=by
    apply J.injective
    rw [hCon r _ hxPhysical]
    simpa only [J.apply_symm_apply] using hxFix
  have hxPhase:x.val∈g^[k.val+1] ''littleFill (M.S i).P.L:=by
    have he:x.val∈(M.Z i).X∩(g^[k.val+1] ''littleFill (M.S i).P.L):=
      ((M.Z i).cell.contact k).symm ▸ (mem_singleton_iff.2 hRoot)
    exact he.2
  obtain ⟨u,hu,hux⟩:=hxPhase
  obtain ⟨z,hz,he⟩:=(hImage.symm ▸ hu : u∈J ''littleFill Gp.R.L)
  have huK:u∈filledJuliaSet d A.support.a:=littleCycle_subset_filled (Nat.zero_lt_of_lt k.isLt)
    (M.S i).P.L (mem_littleCycle.2 ⟨0,by omega,u,hu,by simp⟩)
  have hzL:z∈littleFill L:=by
    have hJz:J z∈filledJuliaSet d A.support.a:=he.symm ▸ huK
    obtain ⟨v,hv,hvEq⟩:=(A.support.image.symm ▸ hJz : J z∈J ''littleFill L)
    exact (J.injective hvEq) ▸ hv
  have hPhaseEq:k'.val+1=n*(k.val+1):=by rw [hk'];exact M.packet.r_formula k
  have hPhysicalPhase:J.symm x.val∈(F.C k').K:=by
    erw [F.material k',hPhaseEq]
    refine ⟨z,hz,?_⟩
    apply J.injective
    rw [hCon _ _ hzL,he,hux,J.apply_symm_apply]
  obtain ⟨O,y,hO,hy,hyRep,⟨Q⟩⟩:=actual_DL_stage_marked_return S₀ hE S₀.aInCopy hc S₀.a_ne_root
  have hFill:littleFill O.L=littleFill Gp.R.L:=hO.trans Gp.fill.symm
  let Q':Level (n:=p) hd c y S₀.A S₀.B (f ''littleFill Gp.R.L):=by rw [←hFill];exact Q
  exact actual_H4_absolute_short_phase_root F Q' hc.1 k' (Nat.mul_pos hn hr) hnr hPhysicalPhase hPhysicalFix

end GeneralMultibrot.ActualALMeasuredSelection
