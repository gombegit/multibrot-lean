/- All d ranked physical tips remain distinct at every genuine
absolute parent residue. Every non-base rank belongs to exactly one
actual compact petal, is noncut in the whole flower, and lies outside
ALL next child bushes. This is the degree-general source of the
finite raw cap auxiliary accesses. Reconstructed draft. -/
module
public import GeneralMultibrot.ActualB13StageRawRankCensus
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualB13AuxiliaryNoncutBridge
public import GeneralMultibrot.ActualALPhaseAExtraContacts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualRawStripRelativeFiber
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_tower_rank_every_child_physical_geometry {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)
    {RawW:Set ℂ}
    (R:RawRankCensus hd c (T.p (n+1)) (T.cell (n+1)).y
      (T.cell (n+1)).A (T.cell (n+1)).B 1 (criticalIter d c '' littleFill (T.L (n+1))) RawW)
    (i:Fin (T.p n))(j₀:Fin (T.q n)):
    let f:=criticalIter d c
    let k:=(T.child n i j₀).val
    let a:=f^[i.val] (T.cell (n+1)).y
    let x:=fun j:Fin d=>f^[k] (R.v j)
    Injective x∧x ⟨0,by omega⟩=a∧
      (∀j,x j∈T.K n i∧∀l:Fin (T.q n),x j∉T.K (n+1) (T.child n i l))∧
      (∀j,x j≠a→IsPreconnected (T.K n i\{x j})):=by
  intro f k a x
  let N:=T.cell (n+1)
  let L:=T.L (n+1)
  let G:=T.G (n+1)
  let p:=T.p n
  let q:=T.q n
  let C:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill L
  let P:=T.L n
  let O:=T.G n
  have hp:0 < p:=T.p_pos n
  have hpn:0 < T.p (n+1):=T.p_pos (n+1)
  have hk:k=j₀.val*p+i.val:=rfl
  have hi:k < T.p (n+1):=(T.child n i j₀).isLt
  obtain ⟨hPer,hy⟩:=actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n) P L (T.cell n) N
  have hR:∀j:Fin d,R.v j∈f ''littleFill L∧f^[T.p (n+1)] (R.v j)=N.y:=fun j=>
    show R.v j∈{z|z∈f ''littleFill L∧f^[T.p (n+1)] z=N.y} from R.vFiber ▸ mem_range_self j
  have hInj:InjOn (f^[k]) (f '' littleFill L):=actual_value_phase_shift_inj hd hpn hi L G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero
  have hxI:Injective x:=fun j k h=>R.vInj (hInj (hR j).1 (hR k).1 h)
  have hPerK:f^[k] N.y=f^[i.val] N.y:=by
    rw[hk,Nat.mul_comm j₀.val p,Nat.add_comm,iterate_add_apply]
    exact congrArg (f^[i.val]) ((show IsPeriodicPt f p N.y from hPer.periodic.2).mul_const j₀.val)
  have hx0:x ⟨0,by omega⟩=a:=(congrArg (f^[k]) R.v0).trans hPerK
  have hxP:∀j:Fin d,x j∈C j₀:=by
    intro j
    obtain ⟨w,hw,hEq⟩:R.v j∈f ''littleFill L:=(hR j).1
    refine ⟨w,hw,?_⟩
    change f^[j₀.val*p+i.val+1] w=f^[k] (R.v j)
    rw[←hEq,←hk,iterate_succ_apply]
  have hxK:∀j:Fin d,x j∈T.K n i:=fun j=>mem_iUnion.2 ⟨_,hxP j⟩
  have hxRet:∀j:Fin d,f^[T.p (n+1)] (x j)=a:=by
    intro j
    change f^[T.p (n+1)] (f^[k] (R.v j))=f^[i.val] N.y
    rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply,(hR j).2,hPerK]
  have hGeo:=actual_relative_marked_children_geometry hd (T.qBound n).1 i.isLt hc hPer P L
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero
    (T.nest n) hy N.gap.1 N.phaseFixed N.phaseMinimal
  obtain ⟨U,V,hGap,hUI,hCov,hSide⟩:=hGeo.2.1
  have hTouch:∀j k:Fin q,j≠k→C j∩C k⊆{a}:=by
    intro j k hjk z hz
    by_contra h
    have hNe:z≠a:=fun e=>h (by simpa[e])
    have hJ:=hSide j (show z∈C j\{a} from ⟨hz.1,hNe⟩)
    have hK:=hSide k (show z∈C k\{a} from ⟨hz.2,hNe⟩)
    exact hjk (hUI ((actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j).1 (hGap j).2
      (hGap k).1 (hGap k).2 ⟨z,hJ,hK⟩).1))
  have haC:∀j:Fin q,a∈C j:=fun j=>(hGeo.1 j).2.1
  have hCcompact:∀j:Fin q,IsCompact (C j):=fun j=>(hGeo.1 j).2.2.1
  have hCconn:∀j:Fin q,IsPreconnected (C j):=fun j=>(hGeo.1 j).2.2.2.1
  have hCnon:∀j:Fin q,(C j).Nontrivial:=by
    intro j
    obtain ⟨z,hz⟩:=(hGeo.1 j).2.2.2.2
    exact ⟨a,haC j,z,hz.1,fun e=>hz.2 e.symm⟩
  have haMark:a∈marks d c T.p₀ T.q T.y T.X₀ (n+1):=by
    let i':Fin (T.p (n+1)):=T.child n i j₀
    have h:(x ⟨0,by omega⟩)∈marks d c T.p₀ T.q T.y T.X₀ (n+1)∩
          (f^[i'.val+1] '' littleFill L):=by
      rw[N.contact i']
      simp[x,N,f,i',k,R.v0,hPerK] 
    exact hx0 ▸ h.1
  have hChild:=actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1)) (show (0:ℝ) < 1 by norm_num)
    (T.L (n+1)) (T.L (n+2)) (T.G (n+1)) (T.G (n+2)) N (T.cell (n+2)) (T.nest (n+1))
  have hxAvoid:∀j:Fin d,∀l:Fin q,x j∉T.K (n+1) (T.child n i l):=by
    intro j l h
    have H:MapsTo (f^[T.p (n+1)]) (T.K (n+1) (T.child n i l)) (T.K (n+1) (T.child n i l)):=
      (hChild (T.child n i l)).2.2.2.2.2.1
    have hA:a∈T.K (n+1) (T.child n i l):=hxRet j ▸ H h
    exact disjoint_left.1 (hChild (T.child n i l)).2.2.2.2.1 hA haMark
  refine ⟨hxI,hx0,fun j=>⟨hxK j,hxAvoid j⟩,?_⟩
  intro j hj
  let Pmid:MarkedReturnData d (T.p (n+1)) c:=⟨L,G.Ueq,G.Vconn,G.Vbounded,G.Vfull,G.skip,G.zero⟩
  let θ:ℝ:=(d:ℝ)^k*N.A
  have hAL:θ∈landingAngles d hd c a:=by
    change θ∈landingAngles d hd c (f^[i.val] N.y)
    rw[←hPerK];exact GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=k) hd hc.1 N.gap.1
  have hCast:(d:ℝ)^k=(d^k:ℕ):=by norm_cast
  have hAP:(phaseAngle θ)^(d^(T.p (n+1)))=phaseAngle θ:=by
    rw[show θ=(d^k:ℕ)*N.A from by dsimp[θ];rw[hCast],phaseAngle_pow,←pow_mul,
      Nat.mul_comm (d^k) (d^(T.p (n+1))),pow_mul,N.phaseFixed]
  have haF:f^[T.p (n+1)] a=a:=by
    change f^[T.p (n+1)] (f^[i.val] N.y)=f^[i.val] N.y
    rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply,N.returnFix]
  have hNC:IsPreconnected (C j₀\{x j}):=by
    apply actual_arbitrary_phase_fixed_access_preimage_noncut (j:=k+1) hd hpn hc Pmid
    · simpa[C,Pmid,hk] using haC j₀
    · simpa[C,Pmid,hk] using hxP j
    · exact haF
    · exact hxRet j
    · exact hAL
    · exact hAP
  exact actual_bush_noncut_from_single_petal C hCcompact hCconn hCnon (T.flower_geometry hc n i).2.1
    (i:=j₀) (hxP j) hj hTouch hNC

end GeneralMultibrot.ActualNormalizedFilledEnd
