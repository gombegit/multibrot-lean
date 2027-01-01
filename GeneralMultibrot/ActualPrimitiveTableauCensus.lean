/-
The genuine nontrapping infinite primitive principal nest is
recurrent and NONPERIODIC in the full actual critical tableau.
Conversely a trapped genuine primitive child forces full-period
critical tableau membership, because its complete little cycle
cannot hit the old marked fixed divider. Degree branching alone
cannot generate multiple distinct times of one injective orbit.
-/
module
public import GeneralMultibrot.ActualGlobalMixedCensus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
namespace GeneralMultibrot.ActualPrimitiveTableauCensus
set_option maxHeartbeats 4000000

/-- Distinct regular inverse sheets do not yield multiple times of
one critical orbit: every iterate fiber meets an injective critical
orbit in at most one point. -/
theorem actual_critical_orbit_iterate_fiber_subsingleton {d:ℕ} {c:ℂ}
    (hc:Function.Injective (criticalOrbit d c)) (k:ℕ) (w:ℂ):
    ({z∈range (criticalOrbit d c)| (criticalIter d c)^[k] z=w}:Set ℂ).Subsingleton:=by
  rintro z ⟨⟨i,rfl⟩,hi⟩ z' ⟨⟨j,rfl⟩,hj⟩
  have he:criticalOrbit d c (k+i)=criticalOrbit d c (k+j):=by
    simpa only [criticalOrbit,iterate_add_apply] using hi.trans hj.symm
  have h:=hc he
  exact congrArg (criticalOrbit d c) (by omega:i=j)

/-- Exact genuine critical tableau copy rule, from physical
pullbacks and connected components, independently of degree. -/
theorem actual_critical_tableau_copy {d i j m:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (h:criticalOrbit d c i∈centralPiece hd c b R (m+j)):
    criticalOrbit d c (i+j)∈centralPiece hd c b R m↔criticalOrbit d c j∈centralPiece hd c b R m:=by
  let B:=puzzleRegion hd c (pulledPhases d m (actualLandedPhases d hd c b)) (R/(d:ℝ)^m)
  have hJ:criticalOrbit d c j∈B:=actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR j m
  have hp:=actual_depth_component_iterate_preimage hd hc.1 (A:=actualLandedPhases d hd c b)
    (fun u hu=>hu.1) R m j (z:=0) hJ
  have hEq:centralPiece hd c b R (m+j)=connectedComponentIn (((criticalIter d c)^[j]) ⁻¹'
      connectedComponentIn B (criticalOrbit d c j)) 0:=hp.symm
  rw [hEq] at h
  have hIm:criticalOrbit d c (i+j)∈connectedComponentIn B (criticalOrbit d c j):=by
    have hz:((criticalIter d c)^[j]) (criticalOrbit d c i)∈connectedComponentIn B (criticalOrbit d c j):=
      (connectedComponentIn_subset _ _ : connectedComponentIn (((criticalIter d c)^[j]) ⁻¹' connectedComponentIn B (criticalOrbit d c j)) 0⊆_ ) h
    simpa only [criticalOrbit,Nat.add_comm i j,iterate_add_apply] using hz
  change criticalOrbit d c (i+j)∈connectedComponentIn B 0↔criticalOrbit d c j∈connectedComponentIn B 0
  constructor
  · intro h0
    have e:=connectedComponentIn_eq h0
    have e':=connectedComponentIn_eq hIm
    exact (e.trans e'.symm) ▸ mem_connectedComponentIn hJ
  · intro h0
    have e:=connectedComponentIn_eq h0
    exact e.symm ▸ hIm

/-- If a fixed positive time is present at every critical depth,
so is every multiple. -/
theorem actual_full_tableau_period_multiples {d r:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1) {R:ℝ} (hR:0 < R)
    (hPer:∀m:ℕ,criticalOrbit d c r∈centralPiece hd c b R m):
    ∀j m:ℕ,criticalOrbit d c (r*j)∈centralPiece hd c b R m:=by
  intro j
  induction j with
  | zero=>
    intro m
    rw [mul_zero,criticalOrbit_zero]
    exact mem_connectedComponentIn (by simpa only [criticalOrbit_zero] using
      actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 m)
  | succ j ih=>
    intro m
    have e:=actual_critical_tableau_copy hd hc hb hR (i:=r) (j:=r*j) (m:=m) (hPer (m+r*j))
    rw [Nat.mul_succ,Nat.add_comm]
    exact e.2 (ih m)

/-- A trapped true primitive return of relative period >1 has its
entire actual compact central fill avoiding all old marked fixed
divider cuts, and hence inside every old central puzzle piece.
All multiples of its period occur in the full old tableau. -/
theorem actual_trapped_primitive_full_tableau {d r:ℕ} (hd:2≤d) (hr:2≤r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    (L:LittleReturn d c r)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[r]) ⁻¹' L.V) 0)
    (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i→i < r→(criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hPrim:∀i < r,∀j < r,i≠j→Disjoint ((criticalIter d c)^[i] '' littleFill L)
      ((criticalIter d c)^[j] '' littleFill L)) {R:ℝ} (hR:0 < R):
    (∀m:ℕ,littleFill L⊆centralPiece hd c b R m)∧
      ∀j m:ℕ,criticalOrbit d c (r*j)∈centralPiece hd c b R m:=by
  let K:=littleFill L
  let f:=criticalIter d c
  have hr0:0 < r:=by omega
  have hKc: IsPreconnected K:=(actual_little_fill_geometry hd hr0 L hU hVb hVf hSkip h0).2.1
  have hKG:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hr0 L (mem_littleCycle.2 ⟨0,hr0,z,hz,by simp⟩)
  have hBi:∀i < r,b∉f^[i] '' K:=by
    intro i hi hB
    have hFix:f b=b:=hb.periodic.2
    have hB':b∈f^[i+1] '' K:=by
      obtain ⟨v,hv,he⟩:=hB
      exact ⟨v,hv,by rw [iterate_succ_apply',he,hFix]⟩
    by_cases he:i+1=r
    · have hz0:b∈f^[0] '' K:=by
        rw [he] at hB'
        obtain ⟨v,hv,he'⟩:=hB'
        simpa only [iterate_zero,image_id] using he' ▸ littleFill_return_invariant L hv
      exact disjoint_left.1 (hPrim i hi 0 hr0 (by omega)) hB hz0
    · exact disjoint_left.1 (hPrim i hi (i+1) (by omega) (by omega)) hB hB'
  have hBC:b∉littleCycle L:=by
    intro h
    obtain ⟨i,hi,v,hv,he⟩:=mem_littleCycle.1 h
    exact hBi i hi ⟨v,hv,he⟩
  have hNoHit:∀z∈K,∀m:ℕ,f^[m] z≠b:=by
    intro z hz m hm
    have hC:z∈littleCycle L:=mem_littleCycle.2 ⟨0,hr0,z,hz,by simp⟩
    exact hBC (hm ▸ littleCycle_forward hr0 L hC m)
  have hCentral(m:ℕ):K⊆centralPiece hd c b R m:=by
    apply hKc.subset_connectedComponentIn h0
    intro z hz
    have h0G:=greenPotential_zero_of_mem_filled hd (hKG hz)
    refine ⟨by change greenPotential d c z<R/(d:ℝ)^m;rw [h0G];positivity,?_⟩
    rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
    · have e:=ray_green hd (globalChart d hd) hc.1 hu.1 ht
      rw [he,h0G] at e
      linarith
    · have e:=tendsto_nhds_unique (image_ray_lands hd (globalChart d hd) hc.1 hu.1 m hLand) hu.2.2
      exact hNoHit z hz m e
  refine ⟨hCentral,fun j m=>hCentral m ?_⟩
  have hIter(j:ℕ):((criticalIter d c)^[r])^[j] (0:ℂ)∈K:=by
    induction j with
    | zero=>exact h0
    | succ j ih=>rw [iterate_succ_apply'];exact littleFill_return_invariant L ih
  simpa only [←iterate_mul,criticalOrbit] using hIter j

/-- An infinite true nontrapping principal nest gives a full
recurrent tableau with no positive period (both models). -/
theorem actual_infinite_principal_tableau_recurrent_nonperiodic {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    (V:ℕ→PrincipalState C R R') (hNext:∀i:ℕ,PrincipalNext (V i) (V (i+1)))
    (hDepth:∀i:ℕ,(V 0).1+2*i≤(V i).1):
    (∀m:ℕ,∃r:ℕ,0 < r∧criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m∧
      criticalOrbit d C.Cb.a r∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m)∧
      (∀r:ℕ,0 < r→∃m:ℕ,criticalOrbit d C.Ca.a r∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m∧
        criticalOrbit d C.Cb.a r∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' m):=by
  classical
  have hR:0 < R:=(V 0).2.hR
  have hR':0 < R':=(V 0).2.hS
  have hAntiA:=actual_fixed_central_piece_antitone hd C.Ca.ha.1 C.hxMod hR
  have hAntiB:=actual_fixed_central_piece_antitone hd C.Cb.ha.1 C.hyMod hR'
  have hTab(m j:ℕ):
      criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
        criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using (V 0).2.tableau m 0 j
  refine ⟨?_,?_⟩
  · intro m
    obtain ⟨r,hr,_,hMin,_⟩:=hNext m
    have h:=hDepth m
    have hm:m≤(V m).1+1:=by omega
    exact ⟨r,by omega,hAntiA hm hMin.1,hAntiB hm hMin.2.1⟩
  · have hNoPer:¬∃r:ℕ,0 < r∧∀m:ℕ,criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m:=by
      intro hex
      let p:=Nat.find hex
      have hp0:0 < p:=(Nat.find_spec hex).1
      have hp:∀m:ℕ,criticalOrbit d C.Ca.a p∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m:=(Nat.find_spec hex).2
      have hF(i:ℕ)(hi:i∈{i:ℕ|i < p}):∀ᶠ m in atTop,
          0 < i→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R m:=by
        by_cases h0:0 < i
        · have hnot:¬∀m:ℕ,criticalOrbit d C.Ca.a i∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m:=
            fun e=>(not_le_of_gt hi) (Nat.find_min' hex ⟨h0,e⟩)
          obtain ⟨m,hm⟩:=not_forall.mp hnot
          filter_upwards [eventually_ge_atTop m] with d' hd' hpos
          exact fun e=>hm (hAntiA hd' e)
        · exact Eventually.of_forall (fun _ h=>False.elim (h0 h))
      have he:= (eventually_all_finite (finite_lt_nat p)).2 hF
      obtain ⟨M,hM⟩:=eventually_atTop.1 he
      obtain ⟨r,hr,_,hMin,hNot⟩:=hNext M
      have hDep:=hDepth M
      have hG:=hM ((V M).1+1) (by omega)
      have hpr:p≤r:=by
        by_contra! hlt
        exact hG r hlt (by omega) hMin.1
      have hrp:r≤p:=by
        by_contra! hlt
        exact (hMin.2.2 p hp0 hlt).1 (hp ((V M).1+1))
      have hEq:r=p:=le_antisymm hrp hpr
      have hAll:=actual_full_tableau_period_multiples hd C.Ca.ha C.hxMod hR hp
      apply hNot
      refine ⟨fun j=>?_,fun j=>?_⟩
      · rw [hEq];exact hAll j _
      · apply (hTab ((V M).1+1+r) (r*j)).1
        rw [hEq];exact hAll j _
    intro r hr
    have hN:¬∀m:ℕ,criticalOrbit d C.Ca.a r∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m:=
      fun h=>hNoPer ⟨r,hr,h⟩
    obtain ⟨m,hm⟩:=not_forall.mp hN
    exact ⟨m,hm,fun h=>hm ((hTab m r).2 h)⟩

end GeneralMultibrot.ActualPrimitiveTableauCensus
