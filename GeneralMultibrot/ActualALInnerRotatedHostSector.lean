/- Exact S5 rotation of the real physical old host. The proof uses
the closed actual periodic petal and local true ray-gap forward map.
It does not assert an iterate sends the entire open puzzle host into
its rotated counterpart (the Green equipotential changes). Source-only. -/
module
public import GeneralMultibrot.ActualPhaseAInnerRotation
public import GeneralMultibrot.ActualPhaseAStarAlternation
public import GeneralMultibrot.ActualDLStateHostMaterial
public import GeneralMultibrot.ActualLittleFillProperties

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualSatelliteTwoSidedChild
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualPhaseAStarAlternation
open GeneralMultibrot.ActualPhaseAInnerRotation GeneralMultibrot.ActualDLStateHostMaterial
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALInnerRotatedHostSector
set_option maxHeartbeats 3000000

/-- A genuine inner-star x incident to an actual old host is exactly
that petal's divider; an outer incident mark has strictly smaller
absolute ray period. -/
theorem actual_AL_inner_host_center {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}{X:Set ℂ}
    {L:LittleReturn d c p}(S:CellSystem hd c H L X)
    (i k:Fin p){x:ℂ}(hx:x=(criticalIter d c)^[i.val] S.y)
    (hX:x∈X)(hFr:x∈frontier (cell d hd c X H (S.sample k))):
    x=(criticalIter d c)^[k.val] S.y:=by
  by_contra hne
  obtain ⟨n,hn,hnp,_,_,hRet⟩:=S.outerFullReturn k x ⟨hX,hFr⟩ hne
  obtain ⟨a,_,ha,_,_⟩:=S.oldDividing x hX
  have hμ:=hc.2.1 S.y S.oldPeriod S.per.periodic
  have ha':a∈landingAngles d hd c (orbitPoint d c S.y i.val):=by
    change a∈landingAngles d hd c ((criticalIter d c)^[i.val] S.y)
    simpa only [←hx] using ha
  have hP:=actual_orbit_angle_exact_period hd hc.1 S.per
    (norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')) i.pos
    S.gap.1 S.phaseFixed S.phaseMinimal i.val ha'
  exact (not_le_of_gt hnp) (hP.2 n hn (hRet a ha))

/-- Continuum points in a nontrivial actual petal approach each point,
using an explicit open-set separation rather than local connectivity. -/
private theorem petal_near_point {K:Set ℂ}(hC:IsPreconnected K)
    (hN:K.Nontrivial){x:ℂ}(hx:x∈K){ε:ℝ}(hε:0<ε):
    ∃z∈K,z≠x∧z∈ball x ε:=by
  obtain ⟨u,hu,v,hv,huv⟩:=hN
  obtain ⟨w,hw,hwx⟩:∃w∈K,w≠x:=by
    by_cases h:u=x
    · exact ⟨v,hv,fun h' =>huv (h.trans h'.symm)⟩
    · exact ⟨u,hu,h⟩
  have hSub:K⊆ball x ε∪({x}ᶜ:Set ℂ):=by
    intro z hz
    by_cases h:z=x
    · exact Or.inl (h.symm ▸ mem_ball_self hε)
    · exact Or.inr h
  obtain ⟨z,hz,hB,hNot⟩:=hC (ball x ε) {x}ᶜ isOpen_ball isClosed_singleton.isOpen_compl hSub
    ⟨x,hx,mem_ball_self hε⟩ ⟨w,hw,hwx⟩
  exact ⟨z,hz,hNot,hB⟩

/-- Exact physical old petal material rotates by the actual finite
phase remainder; all complete turns use return-invariance of L. -/
theorem actual_AL_old_petal_iterate_maps {d p:ℕ}{c:ℂ}
    (L:LittleReturn d c p)(k:Fin p)(t:ℕ):
    MapsTo ((criticalIter d c)^[t])
      ((criticalIter d c)^[k.val+1] '' littleFill L)
      ((criticalIter d c)^[(k.val+t)%p+1] '' littleFill L):=by
  let f:=criticalIter d c
  let q:ℕ:=(k.val+t)/p
  let r:ℕ:=(k.val+t)%p
  have hsum:k.val+t=r+p*q:=(Nat.mod_add_div (k.val+t) p).symm
  have hInv:MapsTo (f^[p]) (littleFill L) (littleFill L):=fun _ hz=>littleFill_return_invariant L hz
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(f^[p])^[q] z,hInv.iterate q hz,?_⟩
  change f^[r+1] ((f^[p])^[q] z)=f^[t] (f^[k.val+1] z)
  rw [←iterate_mul,←iterate_add_apply,←iterate_add_apply]
  congr 1
  omega

/-- Exact center moves with the same finite remainder. -/
theorem actual_AL_old_center_iterate {d p:ℕ}{c y:ℂ}
    (hRet:(criticalIter d c)^[p] y=y)(k:Fin p)(t:ℕ):
    (criticalIter d c)^[t] ((criticalIter d c)^[k.val] y)=
      (criticalIter d c)^[(k.val+t)%p] y:=by
  rw [←iterate_add_apply,Nat.add_comm t k.val]
  exact ((show IsPeriodicPt (criticalIter d c) p y from hRet).iterate_mod_apply _).symm

/-- Two actual adjacent sectors which meet are literally identical,
and unequal initial phases give physically disjoint open sectors. -/
theorem actual_AL_adjacent_sectors_disjoint {d:ℕ}(hd:2≤d){c x:ℂ}
    (hc:c∈multibrotSet d){a b u v:ℝ}
    (hab:NextGap (landingAngles d hd c x) a b)(hb:b<a+1)
    (huv:NextGap (landingAngles d hd c x) u v)(hv:v<u+1)
    (hne:phaseAngle a≠phaseAngle u):
    Disjoint (inside hd c x a b) (inside hd c x u v):=by
  have hOpp:inside hd c x u v⊆outside hd c x a b:=
    other_adjacent_gap_in_opposite_side hd hc hab hb huv hv hne
  have hEq:outside hd c x a b=(closure (inside hd c x a b))ᶜ:=by
    unfold outside
    unfold cut
    rw [←opposite_sector_eq hd c x a b]
    exact opposite_sector_compl_closure hd hc hab.2.2.1 hb hab.1 hab.2.1
  refine disjoint_left.2 ?_
  intro w hz hw
  have hOut:=hOpp hw
  rw[hEq] at hOut
  exact hOut (subset_closure hz)

/-- The specified genuine successor iterate carries each actual old
host's incident sector to the next actual host, indexed by k+t mod p.
Only the local true ray map and closed petal material are used. -/
theorem actual_AL_inner_rotated_host_sector {d p:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈RepellingInfinite d){H:ℝ}(hH:0<H){X:Set ℂ}
    {L:LittleReturn d c p}(O:ReturnGeom L)(S:CellSystem hd c H L X)
    (i k:Fin p)(x:↥X)(hx:x.1=(criticalIter d c)^[i.val] S.y)
    (hFr:x.1∈frontier (cell d hd c X H (S.sample k)))
    {a b e ε:ℝ}
    (ha:NextGap (landingAngles d hd c x.1) a b)(hb:b<a+1)
    (he:NextGap (landingAngles d hd c x.1) b e)(he':e<b+1)
    (hK:cell d hd c X H (S.sample k)⊆inside hd c x.1 a b)
    (t:ℕ)(hFix:(criticalIter d c)^[t] x.1=x.1)(hε:0<ε)
    (hTurn:MapsTo ((criticalIter d c)^[t]) (inside hd c x.1 a b∩ball x.1 ε)
      (inside hd c x.1 b e)):
    let k':Fin p:=⟨(k.val+t)%p,Nat.mod_lt _ k.pos⟩
    x.1∈frontier (cell d hd c X H (S.sample k'))∧
      cell d hd c X H (S.sample k')⊆inside hd c x.1 b e:=by
  classical
  dsimp only
  let f:=criticalIter d c
  let k':Fin p:=⟨(k.val+t)%p,Nat.mod_lt _ k.pos⟩
  let K:=fun j:Fin p=>f^[j.val+1] '' littleFill L
  let Ω:=fun j:Fin p=>cell d hd c X H (S.sample j)
  have hxk:x.1=f^[k.val] S.y:=actual_AL_inner_host_center hd hc S i k hx x.2 hFr
  have hxk':x.1=f^[k'.val] S.y:=by
    rw [←actual_AL_old_center_iterate S.returnFix k t,←hxk,hFix]
  have hxI:x.1∈X∩K k:=by
    change x.1∈X∩((criticalIter d c)^[k.val+1] ''littleFill L)
    rw [S.contact k]
    exact mem_singleton_iff.2 hxk
  have hxI':x.1∈X∩K k':=by
    change x.1∈X∩((criticalIter d c)^[k'.val+1] ''littleFill L)
    rw [S.contact k']
    exact mem_singleton_iff.2 hxk'
  have hxK:x.1∈K k:=hxI.2
  have hxK':x.1∈K k':=hxI'.2
  have hf:Continuous f:=by dsimp[f];unfold criticalIter;fun_prop
  have hConn:IsPreconnected (K k):=
    (actual_little_fill_geometry hd k.pos L O.Ueq O.Vbounded O.Vfull O.skip O.zero).2.1.image _ ((hf.iterate _).continuousOn)
  let M:Fin d→ℂ:=(S.marks k).x
  have hM(j:Fin d):M j∈K k:=by
    have hh:M j∈range (S.marks k).x:=⟨j,rfl⟩
    rw [S.fullFiber k] at hh
    exact hh.1
  have hN:(K k).Nontrivial:=⟨M ⟨0,by omega⟩,hM _,M ⟨1,by omega⟩,hM _,
    fun h=>(show (0:ℕ)≠1 by decide) (congrArg Fin.val ((S.marks k).injective_x h))⟩
  obtain ⟨z,hz,hzx,hzB⟩:=petal_near_point hConn hN hxK hε
  have hzΩ:z∈Ω k:=actual_state_punctured_phase_in_host hd hc hH L S k ⟨hz,by
    change z∉{f^[k.val] S.y}
    rw [mem_singleton_iff,←hxk]
    exact hzx⟩
  have hzTurn:f^[t] z∈inside hd c x.1 b e:=hTurn ⟨hK hzΩ,hzB⟩
  have hzK:f^[t] z∈K k':=actual_AL_old_petal_iterate_maps L k t hz
  have hxRay:x.1∈actualClosedRay hd c b x.1:=by
    rw [completed_closedRay_eq]
    exact Or.inl rfl
  have hzx':f^[t] z≠x.1:=by
    intro h
    rw [h] at hzTurn
    exact connectedComponentIn_subset _ _ hzTurn (Or.inl hxRay)
  have hzΩ':f^[t] z∈Ω k':=actual_state_punctured_phase_in_host hd hc hH L S k'
    ⟨hzK,by
      change f^[t] z∉{f^[k'.val] S.y}
      rw [mem_singleton_iff,←hxk']
      exact hzx'⟩
  have hxCut:x.1∈truncatedCuts d hd c X H:=by
    refine Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,star_center_mem ?_⟩)
    exact ⟨phaseAngle a,norm_phaseAngle _,ha.1⟩
  have hxFr:x.1∈frontier (Ω k'):=by
    rw [frontier]
    exact ⟨S.capture k' hxK',fun h=>connectedComponentIn_subset _ _ (interior_subset h) hxCut⟩
  obtain ⟨u,v,huv,hv,hSub⟩:=actual_state_cell_has_physical_gap hd hc S x k'
  have hEq:phaseAngle b=phaseAngle u:=by
    by_contra hne
    exact (disjoint_left.1 (actual_AL_adjacent_sectors_disjoint hd hc.1 he he' huv hv hne)) hzTurn (hSub hzΩ')
  have hEq':inside hd c x.1 b e=inside hd c x.1 u v:=
    actual_adjacent_sector_eq_of_left_phase_eq hd he huv hEq
  exact ⟨hxFr,by rwa [hEq']⟩

end GeneralMultibrot.ActualALInnerRotatedHostSector
