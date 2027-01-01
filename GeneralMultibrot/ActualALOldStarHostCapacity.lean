/- True all-stage old-star fan capacity for the AL metric
tests. The ray count is the actual bounded relative period
of its insertion stage. An arbitrary chosen CellStateAt.y
is not identified with CellSystem.y by definition; exact
minimal phase period forces the latter onto the actual newly
inserted orbit. Each actual incident host has a unique
physical consecutive angular gap, hence at most b hosts.
Source-only, fresh kernel check pending. -/
module
public import GeneralMultibrot.ActualALLagEmbeddedDisks
public import GeneralMultibrot.ActualALRelativeLagModel
public import GeneralMultibrot.ActualPhaseAStarVisits
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
public import GeneralMultibrot.ActualHybridAttachmentInjection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualSeparatorPullback
open GeneralMultibrot.ActualAdjacentStarCellRefinement GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldAttachmentTransport (inside)
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualCharacteristicGapWidth (phaseAngle_ne_of_strict_turn)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles landingAngles_add_int)
open GeneralMultibrot.CyclicContiguousFiberInjectivity (nextGap_unique)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3400000

/-- All incident hosts at an actual inner old star share the
same actual inner center. Otherwise the CellSystem's OUTER
return datum would force a strictly shorter ray phase period. -/
theorem actual_AL_inner_star_all_incident {d p:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {L:LittleReturn d c p}(S:CellSystem hd c H L X)(hc:c∈RepellingInfinite d)
    (i j:Fin p){x:ℂ}(hx:x=(criticalIter d c)^[i.val] S.y)
    (hj:x∈X∩frontier (cell d hd c X H (S.sample j))):
    x=(criticalIter d c)^[j.val] S.y:=by
  by_contra hn
  obtain ⟨n,hn,hNp,_,_,hReturn⟩:=S.outerFullReturn j x hj hn
  let A:ℝ:=(d:ℝ)^i.val*S.A
  have ha:A∈landingAngles d hd c x:=hx.symm ▸ GeneralMultibrot.ActualPositivePhaseAttachment.actual_shifted_angle_lands hd hc.1 S.gap.1
  have hμ:1<‖cycleMultiplier d c S.y S.oldPeriod‖:=hc.2.1 _ _ S.per.periodic
  have hp:0<p:=by have:=i.isLt;omega
  have hMin:∀k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p≤k:=
    (actual_orbit_angle_exact_period hd hc.1 S.per
      (norm_ne_zero_iff.1 ((zero_lt_one.trans hμ).ne')) hp
      S.gap.1 S.phaseFixed S.phaseMinimal i.val (by unfold orbitPoint; rw [←hx]; exact ha)).2
  exact not_le_of_gt hNp (hMin n hn (hReturn A ha))

/-- Inject actual incident hosts into the full actual landed
phase set of their common center. The chosen label is the left
endpoint of the genuine consecutive physical gap containing the
host's actual sample. Distinct incident hosts cannot have the
same gap even modulo a full turn. -/
theorem actual_AL_incident_host_gap_injection {d p:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{X:Set ℂ}
    {L:LittleReturn d c p}(S:CellSystem hd c H L X)(hc:c∈RepellingInfinite d)(hH:0<H)
    (x:↥X):
    let I:={i:Fin p|x.val∈frontier (cell d hd c X H (S.sample i))}
    ∃A B:I→ℝ,
      (∀i,NextGap (landingAngles d hd c x.val) (A i) (B i)∧B i<A i+1∧
        S.sample i.val∈inside hd c x.val (A i) (B i))∧
      Injective (fun i=>phaseAngle (A i))∧
      Nat.card I≤Nat.card (phases d hd c x.val):=by
  intro I
  have hOld(z:ℂ)(hz:z∈X):∃n,ExactPeriodicPoint d c z n∧1<‖cycleMultiplier d c z n‖:=by
    obtain ⟨n,hn,hP⟩:=S.oldPeriods z hz
    exact ⟨n,hP,hc.2.1 _ _ hP.periodic⟩
  obtain ⟨r,hr,hP⟩:=S.oldPeriods x.val x.property
  obtain ⟨A₀,B₀,hA,hB,hNe⟩:=S.oldDividing x.val x.property
  have hp:0<p:=Nat.zero_lt_of_lt hr
  have hμ:=hc.2.1 _ _ hP.periodic
  have hxK:x.val∈filledJuliaSet d c:= (actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  have hDiv:DividingMark hd c x.val:=⟨p,hp,A₀,B₀,hA,hB,hNe,(S.oldFullReturn _ x.property).2 A₀ hA⟩
  have hG(i:I):∃A B:ℝ,NextGap (landingAngles d hd c x.val) A B∧B<A+1∧
      S.sample i.val∈inside hd c x.val A B:=by
    exact actual_point_inside_adjacent_star_sector hd hp hc.1 hP hμ hA hB hNe
      ((S.oldFullReturn _ x.property).2 A₀ hA)
      (fun he=>S.sampleFree i.val (Or.inl (mem_iUnion₂.2 ⟨x.val,x.property,he⟩)))
  choose A B hAB using hG
  have hinj:Injective (fun i=>phaseAngle (A i)):=by
    intro i j he
    by_contra hneq
    have hij:i.val≠j.val:=fun e=>hneq (Subtype.ext e)
    obtain ⟨n,hn⟩:=phaseAngle_eq_iff.1 he
    have hGap':NextGap (landingAngles d hd c x.val) (A i) (B j+n):=by
      rw [hn]
      exact nextGap_shift (fun a ha n=>landingAngles_add_int ha n) (hAB j).1 n
    have hBn:B i=B j+n:=nextGap_unique (hAB i).1 hGap'
    have hJ:S.sample j.val∈inside hd c x.val (A i) (B i):=by
      rw [hn,hBn,inside_shift]
      exact (hAB j).2.2
    obtain ⟨u,v,hu,hv,huL,hvL,hLeft,hRight⟩:=actual_adjacent_cells_separated_at_common_center hd hc.1 hH
      S.oldFinite hOld hDiv x.property hxK (mem_connectedComponentIn (S.sampleFree i.val))
      (mem_connectedComponentIn (S.sampleFree j.val)) (S.disjoint hij)
      (frontier_subset_closure i.property) (frontier_subset_closure j.property)
    have hSep:RaySeparates hd c x.val (S.sample i.val) (S.sample j.val):=
      ⟨u,v,hu,hv,huL,hvL,hLeft (mem_connectedComponentIn (S.sampleFree i.val)),
        hRight (mem_connectedComponentIn (S.sampleFree j.val))⟩
    exact raySeparates_not_preconnected hd hc.1 hSep isPreconnected_connectedComponentIn
      (complete_star_avoids_adjacent_sector hd hc.1 (hAB i).1 (hAB i).2.1).symm (hAB i).2.2 hJ
  let e:I→phases d hd c x.val:=fun i=>⟨phaseAngle (A i),norm_phaseAngle _,(hAB i).1.1⟩
  letI:Finite (phases d hd c x.val):=(full_phases_finite_nonempty hd hc.1 hP hμ).1.to_subtype
  exact ⟨A,B,hAB,hinj,Nat.card_le_card_of_injective e (fun i j he=>hinj (congrArg Subtype.val he))⟩

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
local notation "f" => criticalIter d A.support.a
local notation "Pnum" => towerPeriod 1 T'.relative

/-- Exact new orbit membership of the actual CellSystem divider.
No definitional identification with CellStateAt.y is assumed. -/
theorem actual_AL_cell_divider_new_orbit (n:ℕ):
    (M.Z n).cell.y∈range (fun k:Fin (Pnum n)=>f^[k.val] (M.Z n).y):=by
  have hp:0<Pnum n:=(M.Z n).per.1
  have hp':0<Pnum (n+1):=Nat.mul_pos hp (by have:2≤T'.relative n:=(T'.bound n).1;omega)
  let z:Fin (Pnum (n+1)):=⟨0,hp'⟩
  have hY:(M.Z n).cell.y∈(M.Z n).X:=by
    have hContact:f^[z.val] (M.Z n).cell.y∈(M.Z n).X∩(f^[z.val+1] ''littleFill (M.S n).P.L):=
      ((M.Z n).cell.contact z).symm ▸ mem_singleton _
    simpa [z] using hContact.1
  cases n with
  | zero=>
    have hY := mem_singleton_iff.mp (M.X0.le hY)
    exact ⟨⟨0,by simp [towerPeriod]⟩,by simpa only [iterate_zero,id_eq] using hY.symm⟩
  | succ n=>
    have hY := (M.Xstep n).le hY
    rcases hY with hOld|hNew
    · have hPeriod:=((M.Z n).cell.oldFullReturn _ hOld).2 (M.Z (n+1)).cell.A (M.Z (n+1)).cell.gap.1
      have hMin: Pnum (n+2)≤Pnum (n+1):=(M.Z (n+1)).cell.phaseMinimal _ hp hPeriod
      have hGt:Pnum (n+1)<Pnum (n+2):=by
        change Pnum (n+1) < Pnum (n+1) * T'.relative (n+1)
        have hq:2≤T'.relative (n+1):=(T'.bound (n+1)).1
        exact lt_mul_of_one_lt_right hp hq
      exact (not_le_of_gt hGt hMin).elim
    · exact hNew

/-- Every true old star has <= b full actual landed phases.
Each new orbit has its actual exact period at insertion and
ray period p*q. The old stars inherit the previous count. -/
theorem actual_AL_old_star_phase_capacity (n:ℕ):
    ∀x∈(M.Z n).X,Nat.card (phases d hd A.support.a x)≤b:=by
  have hNew(n:ℕ):∀x∈range (fun k:Fin (Pnum n)=>f^[k.val] (M.Z n).y),
      Nat.card (phases d hd A.support.a x)≤b:=by
    intro x hx
    obtain ⟨k,rfl⟩:=hx
    obtain ⟨r,hr⟩:=actual_AL_cell_divider_new_orbit A M n
    let St:=(M.Z n).cell
    have hp:ExactPeriodicPoint d A.support.a St.y (Pnum n):=hr ▸ exact_periodic_shift (M.Z n).per r.val
    let a:=Pnum n-r.val+k.val
    have hX:f^[a] St.y=f^[k.val] (M.Z n).y:=by
      rw [show St.y=f^[r.val] (M.Z n).y from hr.symm,←iterate_add_apply]
      have he:a+r.val=Pnum n+k.val:=by dsimp [a];have:=r.isLt;omega
      rw [he,show Pnum n+k.val=k.val+Pnum n by omega,iterate_add_apply]
      exact congrArg (f^[k.val]) (M.Z n).per.periodic.2
    have hRep:=A.support.ha.2.1 _ _ hp.periodic
    have hQ:=actual_satellite_orbit_phase_count hd (T'.bound n).1 A.support.ha.1 hp hRep St.gap.1 St.gap.2.1
      (phaseAngle_ne_of_strict_turn St.gap.2.2.1 St.gapWidth) St.phaseFixed St.phaseMinimal a
    change Nat.card (phases d hd A.support.a (f^[k.val] (M.Z n).y))≤b
    rw [←hX]
    exact hQ.trans_le (T'.bound n).2
  induction n with
  | zero=>
    intro x hx
    rw [M.X0,mem_singleton_iff] at hx
    exact hNew 0 x ⟨⟨0,by simp [towerPeriod]⟩,by simpa only [iterate_zero,id_eq] using hx.symm⟩
  | succ n ih=>
    intro x hx
    rw [M.Xstep n] at hx
    exact hx.elim (ih x) (hNew (n+1) x)

/-- Actual bounded period fan size, in terms of the original
finite physical incident host set. -/
theorem actual_AL_old_star_incident_capacity (x:↥(M.Z i).X):
    Nat.card {k:Fin (Pnum (i+1))|x.val∈frontier
      (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))}≤b:=by
  obtain ⟨_,_,_,_,hC⟩:=actual_AL_incident_host_gap_injection (M.Z i).cell A.support.ha (GeneralMultibrot.ActualALMeasuredSelection.lagModelHeight_pos A) x
  exact hC.trans (actual_AL_old_star_phase_capacity A M i x.val x.property)

end GeneralMultibrot.ActualALMeasuredSelection
