/-
Actual periodic landing marks retain their exact global dynamical
period and all genuine physical ancestor-side incidences across a
finite-cut equivalent pair. Consequently membership in a nested chain
of actual survivor sets transfers, by the verified physical side
criteria, without any symbolic tuning or inner parameter rotation.
-/
module
public import GeneralMultibrot.ActualCommonMarkedSectorTransfer
public import GeneralMultibrot.ActualCharacteristicSectorCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer
set_option maxHeartbeats 2800000

/-- Genuine dynamical return period of a common actual periodic phase
is read from its co-landing with its image phase. Thus all actual
return periods agree across a finite-cut equivalent repelling pair. -/
theorem actual_common_periodic_landing_return_equiv {d r:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d 0 r)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w)) (k:ℕ):
    orbitPoint d a z k=z↔orbitPoint d b w k=w:=by
  have hV:=eventualPhaseSet_pow_forward hu k
  have hIa:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza
  have hIb:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb
  have he:=actual_eventual_lamination_of_indistinguishable hd hr hu hV ha hb hCut
  constructor
  · intro hz
    rw [hz] at hIa
    obtain ⟨y,h1,h2⟩:=he.1 ⟨z,hza,hIa⟩
    exact (tendsto_nhds_unique hIb h2).trans (tendsto_nhds_unique h1 hwb)
  · intro hw
    rw [hw] at hIb
    obtain ⟨y,h1,h2⟩:=he.2 ⟨w,hwb,hIb⟩
    exact (tendsto_nhds_unique hIa h2).trans (tendsto_nhds_unique h1 hza)

/-- Exact actual minimal orbit period is the same, not just one
possibly nonminimal return period. -/
theorem actual_common_periodic_landing_exact_period {d r p:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d 0 r)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w))
    (hz:ExactPeriodicPoint d a z p):ExactPeriodicPoint d b w p:=by
  have hEq(k:ℕ):orbitPoint d a z k=z↔orbitPoint d b w k=w:=actual_common_periodic_landing_return_equiv hd hr ha hb hCut hu hza hwb k
  have hwP:IsPeriodicPt (criticalIter d b) p w:=(hEq p).1 hz.periodic.2
  let q:=minimalPeriod (criticalIter d b) w
  have hq:0<q:=hwP.minimalPeriod_pos hz.1
  have hzq:IsPeriodicPt (criticalIter d a) q z:=(hEq q).2 (iterate_minimalPeriod (f:=criticalIter d b) (x:=w))
  have hle:p≤q:=by rw [←hz.2];exact hzq.minimalPeriod_le hq
  have hge:q≤p:=hwP.minimalPeriod_le hz.1
  exact ⟨hz.1,le_antisymm hge hle⟩

/-- An actual marked periodic landing of higher exact dynamical
period cannot meet a lower-period ancestor mark, even after any
true iterate. Its complete open side incidence relative to the
ancestor pair therefore transfers at every actual orbit index. -/
theorem actual_periodic_higher_mark_ancestor_side_equiv {d r s p t:ℕ} (hd:2≤d) (hr:0<r) (hs:0<s)
    {a b z w u x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d 0 r)
    (hz:ExactPeriodicPoint d a z p) (hx:ExactPeriodicPoint d a x t) (hpt:t<p)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 s) (hB:phaseAngle B∈eventualPhaseSet d 0 s) (k:ℕ):
    orbitPoint d a z k∈gapSector hd a x A B↔orbitPoint d b w k∈gapSector hd b y A B:=by
  let v:=u^(d^k)
  let N:=r*s
  have hN:0<N:=Nat.mul_pos hr hs
  have hV:v∈eventualPhaseSet d 0 N:=eventualPhaseSet_period_mul (eventualPhaseSet_pow_forward hu k) s
  have hA':phaseAngle A∈eventualPhaseSet d 0 N:=by dsimp [N];rw [Nat.mul_comm];exact eventualPhaseSet_period_mul hA r
  have hB':phaseAngle B∈eventualPhaseSet d 0 N:=by dsimp [N];rw [Nat.mul_comm];exact eventualPhaseSet_period_mul hB r
  have hvA:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 k hza
  have hvB:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 k hwb
  have hzShift:ExactPeriodicPoint d a (orbitPoint d a z k) p:=exact_periodic_shift hz k
  have hNe:orbitPoint d a z k≠x:=by
    intro he
    rw [he] at hzShift
    exact hpt.ne (hx.2.symm.trans hzShift.2)
  have hAvoidA:¬ActualColand d hd a (phaseAngle A) v:=by
    rintro ⟨v',h1,h2⟩
    exact hNe ((tendsto_nhds_unique hvA h2).trans (tendsto_nhds_unique h1 hAa))
  have hAvoidB:¬ActualColand d hd a (phaseAngle B) v:=by
    rintro ⟨v',h1,h2⟩
    exact hNe ((tendsto_nhds_unique hvA h2).trans (tendsto_nhds_unique h1 hBa))
  have he:=actual_shared_ray_pair_marked_endpoint_side hd hN ha hb hCut hAB hB1 hAa hBa hAb hBb hA' hB' hV hAvoidA hAvoidB
  rwa [landingPoint_eq hvA,landingPoint_eq hvB] at he

/-- A filled point in the closure of a marked genuine left sector is
in its open side unless it equals the unique actual pair landing. -/
theorem filled_in_closed_gap_mem_open_or_mark {d:ℕ} (hd:2≤d) {c x z:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} (hA:A∈landingAngles d hd c x) (hB:B∈landingAngles d hd c x)
    (hz:z∈filledJuliaSet d c) (hCl:z∈closure (gapSector hd c x A B)):
    z∈gapSector hd c x A B∨z=x:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  rcases CutTopology.closure_comp hLine.1 _ hCl with h|h
  · exact Or.inl h
  · exact Or.inr (show z∈({x}:Set ℂ) from hLine.2 ▸ (⟨hz,h⟩ : z∈filledJuliaSet d c ∩ (actualClosedRay hd c A x∪actualClosedRay hd c B x)))

/-- Exact physical ancestor-survivor transfer at one level. The source
closed-side property and target open-side survivor criterion are
actual geometric conditions produced by a true tracked return.
Time indices are the real global old and new return periods. -/
theorem actual_transfer_periodic_membership_one_survivor_level {d r s p t:ℕ} (hd:2≤d) (hr:0<r) (hs:0<s)
    {a b z w u x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d 0 r)
    (hz:ExactPeriodicPoint d a z p) (hx:ExactPeriodicPoint d a x t) (hpt:t<p)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w))
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hAa:A∈landingAngles d hd a x) (hBa:B∈landingAngles d hd a x)
    (hAb:A∈landingAngles d hd b y) (hBb:B∈landingAngles d hd b y)
    (hA:phaseAngle A∈eventualPhaseSet d 0 s) (hB:phaseAngle B∈eventualPhaseSet d 0 s)
    {Ka Kb ParentB:Set ℂ} {old new:ℕ}
    (hKa:Ka⊆filledJuliaSet d a) (hInv:MapsTo ((criticalIter d a)^[new]) Ka Ka)
    (hClosed:∀v∈Ka,orbitPoint d a v old∈closure (gapSector hd a x A B))
    (hSurv:∀v∈ParentB,(∀j:ℕ,orbitPoint d b v (old+new*j)∈gapSector hd b y A B)→v∈Kb)
    (hzKa:z∈Ka) (hwB:w∈ParentB):w∈Kb:=by
  apply hSurv w hwB
  intro j
  have hZa:orbitPoint d a z (new*j)∈Ka:=by
    change (criticalIter d a)^[new*j] z∈Ka
    rw [iterate_mul]
    exact hInv.iterate j hzKa
  have hK:orbitPoint d a z (old+new*j)∈filledJuliaSet d a:=by
    have hMap:MapsTo (criticalIter d a) (filledJuliaSet d a) (filledJuliaSet d a):=by
      intro v hv
      rw [←preimage_filledJuliaSet hd a] at hv
      exact hv
    have he:=hMap.iterate old (hKa hZa)
    change orbitPoint d a (orbitPoint d a z (new*j)) old∈filledJuliaSet d a at he
    rwa [←orbitPoint_add] at he
  have hM:orbitPoint d a z (old+new*j)≠x:=by
    intro h
    have he:=exact_periodic_shift hz (old+new*j)
    rw [h] at he
    exact hpt.ne (hx.2.symm.trans he.2)
  have hCl:orbitPoint d a z (old+new*j)∈closure (gapSector hd a x A B):=by
    have he:=hClosed _ hZa
    rwa [←orbitPoint_add] at he
  rcases filled_in_closed_gap_mem_open_or_mark hd ha.1 hAa hBa hK hCl with h|h
  · exact (actual_periodic_higher_mark_ancestor_side_equiv hd hr hs ha hb hCut hu hz hx hpt hza hwb hAB hB1 hAa hBa hAb hBb hA hB (old+new*j)).1 h
  · exact False.elim (hM h)

/-- Inductive membership of a genuine higher-period marked point in
every corresponding actual ancestor survivor set. The data of each
level are actual physical angle pair, old/new return periods, source
closed-side inclusion and target survivor criterion. No common
intrinsic parameter rotation or matching of model angle labels enters. -/
theorem actual_transfer_periodic_membership_through_survivor_chain {d r p N:ℕ} (hd:2≤d) (hr:0<r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (hu:u∈eventualPhaseSet d 0 r) (hz:ExactPeriodicPoint d a z p)
    (hza:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>] 0) (𝓝 w))
    (Ka Kb:ℕ→Set ℂ) (hNest:Antitone Ka) (hzTop:z∈Ka N) (hwBase:w∈Kb 0)
    (X Y:ℕ→ℂ) (A B:ℕ→ℝ) (s t old new:ℕ→ℕ)
    (hPeriod:∀i<N,0<s i∧ExactPeriodicPoint d a (X i) (t i)∧t i<p)
    (hGap:∀i<N,A i<B i∧B i<A i+1∧
      A i∈landingAngles d hd a (X i)∧B i∈landingAngles d hd a (X i)∧
      A i∈landingAngles d hd b (Y i)∧B i∈landingAngles d hd b (Y i)∧
      phaseAngle (A i)∈eventualPhaseSet d 0 (s i)∧phaseAngle (B i)∈eventualPhaseSet d 0 (s i))
    (hFill:∀i<N,Ka (i+1)⊆filledJuliaSet d a)
    (hInvariant:∀i<N,MapsTo ((criticalIter d a)^[new i]) (Ka (i+1)) (Ka (i+1)))
    (hClosed:∀i<N,∀v∈Ka (i+1),orbitPoint d a v (old i)∈closure (gapSector hd a (X i) (A i) (B i)))
    (hSurv:∀i<N,∀v∈Kb i,(∀j:ℕ,orbitPoint d b v (old i+new i*j)∈gapSector hd b (Y i) (A i) (B i))→v∈Kb (i+1)):
    w∈Kb N:=by
  have hAux(i:ℕ)(hi:i≤N):w∈Kb i:=by
    induction i with
    | zero=>exact hwBase
    | succ i ih=>
      have hiN:i<N:=by omega
      obtain ⟨hs,hx,hpt⟩:=hPeriod i hiN
      obtain ⟨hAB,hB1,hAa,hBa,hAb,hBb,hA,hB⟩:=hGap i hiN
      exact actual_transfer_periodic_membership_one_survivor_level hd hr hs ha hb hCut hu hz hx hpt hza hwb
        hAB hB1 hAa hBa hAb hBb hA hB (hFill i hiN) (hInvariant i hiN)
        (hClosed i hiN) (hSurv i hiN) (hNest hi hzTop) (ih (by omega))
  exact hAux N le_rfl

end GeneralMultibrot.ActualPeriodicLandingSurvivorTransfer
