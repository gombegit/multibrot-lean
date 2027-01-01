/- True converse diagonal membership on the frontier of a physical
parameter puzzle piece, as long as the base graph motion is defined.
No assumed local connectivity: escaping cuts use exact Böttcher
conjugacy, finite landing endpoints inside the base have strictly
preperiodic phases and hence actual PCF same-phase correspondence. -/
module
public import GeneralMultibrot.ActualParameterGraphFrontier
public import GeneralMultibrot.ActualMultiStarGraphAvoidance
public import GeneralMultibrot.ActualParameterPulledGraphAvoidance
public import GeneralMultibrot.ActualNarrowPhysicalChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterPulledGraphAvoidance
open GeneralMultibrot.ParabolicPhasePeriod GeneralMultibrot.ActualStrictEventualParameter
open GeneralMultibrot.PostcriticalPhaseCorrespondence GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualParameterGraphFrontier GeneralMultibrot.ActualMultiStarGraph GeneralMultibrot.ActualParameterPulledGraphAvoidance
namespace GeneralMultibrot.ActualMultiStarGraphFrontier
set_option maxHeartbeats 2600000

theorem actual_multistar_graph_frontier {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun z:ℂ=>z^d) A A){a:ℂ}{R:ℝ}(hR:0<R){Y:ℂ→ℂ→ℂ}
    (hLand:∀u∈A,∀c∈parameterPiece E A (R/(d:ℝ)) a 0,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y u c)))
    {n:ℕ}{c:ℂ}(hc₀:c∈parameterPiece E A (R/(d:ℝ)) a 0)
    (hc:c∈frontier (parameterPiece E A (R/(d:ℝ)) a n)):
    c∈multiPulledGraph hd A q R Y c n:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let C:=globalChart d hd
  let z:=orbitPoint d c c n
  let r:ℝ:=(R/(d:ℝ))/(d:ℝ)^n
  let U:=parameterPuzzleRegion E (pulledPhases d n A) r
  have hr:0<r:=by dsimp [r];positivity
  have hU:IsOpen U:=(parameterPuzzleRegion_properties hd hq E hE (pulledPhases_eventual hA) hr).1
  have hcU:c∉U:=TauCeti.frontier_connectedComponentIn_subset_compl hU a hc
  have hCut0:c∉paramCuts E (pulledPhases d 0 A):=(connectedComponentIn_subset _ _ hc₀).2
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hd0:0<(d:ℝ):=by linarith
  have hPow:0<(d:ℝ)^n:=by positivity
  have hDiag:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
  have hzG:greenPotential d c z=(d:ℝ)^n*greenPotential d c c:=
    greenPotential_iterate d hd c c n
  change z∈multiInitialGraph hd A q R Y c
  by_cases hHigh:r≤greenPotential d c 0
  · left
    change R≤greenPotential d c z
    rw [hzG,hDiag]
    calc
      R=(d:ℝ)^n*((d:ℝ)*r):=by dsimp [r];field_simp [hd0.ne',hPow.ne']
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHigh hd0.le) hPow.le
  have hcCut:c∈paramCuts E (pulledPhases d n A):=by
    by_contra h
    exact hcU ⟨lt_of_not_ge hHigh,h⟩
  obtain ⟨u,hu,hCut⟩:=mem_iUnion₂.1 hcCut
  let v:=u^(d^n)
  have hv:v∈A:=hu.2
  have hvN:‖v‖=1:=(hA hv).1
  have hvPer:v^(d^q)=v:=by simpa using (hA hv).2
  rcases hCut with hEnd|⟨t,ht,he⟩
  · have hStrict:∀k:ℕ,0<k→u^(d^k)≠u:=by
      intro k hk hper
      have huA:=periodic_pulled_phase_mem hF hu hk hper
      exact hCut0 (mem_iUnion₂.2 ⟨u,⟨hu.1,by simpa using huA⟩,Or.inl hEnd⟩)
    obtain ⟨b,hb,_,hPar,hDyn,_⟩:=actual_strict_eventual_landing_pcf hd hq hu.1 hvPer hStrict
    have hParE:Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 b):=by
      apply hPar.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact actual_parameter_rayPt_eq_canonical hd E hE hu.1 hs
    have hEq:b=c:=(paramLanding_eq hParE).symm.trans (mem_singleton_iff.1 hEnd).symm
    subst b
    have hDyn' := image_ray_lands hd C hb hu.1 n hDyn
    have hL:=hLand v hv c hc₀
    change Tendsto (actualPeriodicRay d χ c v q) (𝓝[>]0) (𝓝 (Y v c)) at hL
    have hAt:actualPeriodicRay d χ c v q=DynamicalRays.rayPt χ c v:=by
      funext s
      unfold actualPeriodicRay
      rw [dif_pos hb]
    rw [hAt] at hL
    have hZ:z=Y v c:=tendsto_nhds_unique hDyn' hL
    exact Or.inr (Or.inl ⟨v,hv,hZ.symm⟩)
  · have hPhase:c∈phaseParameters d φ u:=by
      have h:=actual_parameter_ray_in_phase hd E hE hu.1 ht
      rwa [he] at h
    have hG0:=greenPotential_pos_of_not_mem hd hPhase.1
    have hT:greenPotential d c 0<(d:ℝ)*greenPotential d c 0:=by nlinarith
    have hRay:=phase_parameter_on_ray hd C hu.1 hPhase
    let s:ℝ:=(d:ℝ)^n*((d:ℝ)*greenPotential d c 0)
    have hs0:0<s:=by dsimp [s];positivity
    have hsG:greenPotential d c 0<s:=by
      apply hT.trans_le
      dsimp [s]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hdR.le)
    have hIter:=map_iterate_ray_any hd C hu.1 hT n
    rw [←hRay] at hIter
    have hAllow:PhaseAllowed d φ c v:=
      actual_parameter_piece_phase_allowed hd E hE hF hc₀ ⟨hvN,by simpa using hv⟩
    have hH:=actualPeriodicRay_eq_high hd C hvN hq hvPer hAllow hsG
    change actualPeriodicRay d χ c v q s=DynamicalRays.rayPt χ c v s at hH
    exact Or.inr (Or.inr ⟨v,hv,s,hs0,hH.trans hIter.symm⟩)

theorem actual_multistar_graph_frontier_inside {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun z:ℂ=>z^d) A A){a:ℂ}{R:ℝ}(hR:0<R){Y:ℂ→ℂ→ℂ}
    (hLand:∀u∈A,∀c∈parameterPiece E A (R/(d:ℝ)) a 0,
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y u c)))
    {m n:ℕ}{c:ℂ}(hc₀:c∈parameterPiece E A (R/(d:ℝ)) a m)
    (hc:c∈frontier (parameterPiece E A (R/(d:ℝ)) a n)):
    c∈multiPulledGraph hd A q R Y c n:=
  actual_multistar_graph_frontier hd hq E hE hA hF hR hLand
    (actual_parameterPiece_antitone hd E hF (by positivity:0<R/(d:ℝ)) a (Nat.zero_le m) hc₀) hc

end GeneralMultibrot.ActualMultiStarGraphFrontier
