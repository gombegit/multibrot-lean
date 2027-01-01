/- Actual parameter-plane puzzle components cut by finitely many
genuine landing parameter rays, at a fixed Green height. The chart,
landing points, and fullness are literal, not symbolic puzzle data. -/
module
public import GeneralMultibrot.PreperiodicParameterLanding
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualEventualPhaseForbidden
public import GeneralMultibrot.CanonicalFanComponent
public import GeneralMultibrot.RepellingLandingMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualParameterPuzzleGeometry
set_option maxHeartbeats 1800000

noncomputable def paramLanding {d:ℕ}(E:ExteriorData d)(u:ℂ):ℂ:=by
  classical
  exact if h:∃c:ℂ,Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 c)
    then Classical.choose h else 0

theorem paramLanding_spec {d:ℕ}{E:ExteriorData d}{u z:ℂ}
    (h:Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 z)):
    Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 (paramLanding E u)):=by
  classical
  have hE:∃c:ℂ,Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 c):=⟨z,h⟩
  unfold paramLanding
  rw [dif_pos hE]
  exact Classical.choose_spec hE

theorem paramLanding_eq {d:ℕ}{E:ExteriorData d}{u z:ℂ}
    (h:Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 z)):
    paramLanding E u=z:=tendsto_nhds_unique (paramLanding_spec h) h

def paramCuts {d:ℕ}(E:ExteriorData d)(A:Set ℂ):Set ℂ:=
  ⋃u∈A,ParameterRaysCore.closedRay E u (paramLanding E u)

def parameterPuzzleRegion {d:ℕ}(E:ExteriorData d)(A:Set ℂ)(R:ℝ):Set ℂ:=
  {c|greenPotential d c 0<R}\paramCuts E A

lemma actual_parameter_superlevel_connected {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {R:ℝ}(hR:0<R):IsConnected {c:ℂ|R≤greenPotential d c 0}:=by
  let a:=Real.exp ((d:ℝ)*R)
  let S: Set ℂ:={w|‖w‖∈Ici a}
  have ha:1<a:=Real.one_lt_exp_iff.mpr (by positivity)
  have hS:IsConnected S:=connected_norm_preimage isConnected_Ici (fun r hr=>zero_lt_one.trans (ha.trans_le hr))
  have hST:S⊆E.chart.target:=by
    intro w hw
    rw [E.target_eq]
    exact ha.trans_le hw
  have he:{c:ℂ|R≤greenPotential d c 0}=E.chart.symm '' S:=by
    ext c
    constructor
    · intro hc
      have hOut:c∉multibrotSet d:=by
        intro h
        have hG:=greenPotential_zero_of_mem hd h
        change R≤greenPotential d c 0 at hc
        linarith
      have hcsrc:c∈E.chart.source:=by rw [E.source_eq];exact hOut
      refine ⟨E.chart c,?_,E.chart.left_inv hcsrc⟩
      change a≤‖E.chart c‖
      rw [E.modulus_eq _ hOut]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    · rintro ⟨w,hw,rfl⟩
      have hSource:E.chart.symm w∈E.chart.source:=E.chart.map_target (hST hw)
      have hOut:E.chart.symm w∉multibrotSet d:=by rwa [E.source_eq] at hSource
      have hG:=E.modulus_eq _ hOut
      rw [E.chart.right_inv (hST hw)] at hG
      change a≤‖w‖ at hw
      rw [hG] at hw
      have hMul:=Real.exp_le_exp.mp hw
      exact le_of_mul_le_mul_left hMul (by positivity:(0:ℝ)<(d:ℝ))
  rw [he]
  exact hS.image _ (E.chart.symm.continuousOn.mono hST)

theorem parameterPuzzleRegion_properties {d m n:ℕ}(hd:2≤d)(hn:0<n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d m n){R:ℝ}(hR:0<R):
    IsOpen (parameterPuzzleRegion E A R)∧Bornology.IsBounded (parameterPuzzleRegion E A R)∧
      IsConnected (parameterPuzzleRegion E A R)ᶜ:=by
  have hFin:A.Finite:=(eventualPhaseSet_finite hd hn).subset hA
  have hNorm:∀u∈A,‖u‖=1:=fun u hu=>(hA hu).1
  have hL:∀u∈A,Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 (paramLanding E u)):=by
    intro u hu
    obtain ⟨z,_,_,hz⟩:=eventual_parameter_ray_lands hd E hE (hNorm u hu) hn (hA hu).2
    exact paramLanding_spec hz
  have hCuts:IsClosed (paramCuts E A):=hFin.isClosed_biUnion fun u hu=>
    ParameterRaysCore.isClosed_closedRay hd E (hNorm u hu) (hL u hu)
  have hO:IsOpen {c:ℂ|greenPotential d c 0<R}:=isOpen_lt (continuous_parameterPotential d hd) continuous_const
  let H:Set ℂ:={c|R≤greenPotential d c 0}
  let D:Set ℂ:=H∪paramCuts E A
  have hH:IsConnected H:=actual_parameter_superlevel_connected hd E hR
  have hEq:(parameterPuzzleRegion E A R)ᶜ=D:=by
    ext c
    change ¬(greenPotential d c 0<R∧c∉paramCuts E A)↔R≤greenPotential d c 0∨c∈paramCuts E A
    push_neg
    exact ⟨fun h=>by by_cases hc:greenPotential d c 0<R;exact Or.inr (h hc);exact Or.inl (le_of_not_gt hc),
      fun h hlt=>h.resolve_left (not_le_of_gt hlt)⟩
  obtain ⟨w,hw⟩:=hH.nonempty
  have hDp:IsPreconnected D:=by
    refine isPreconnected_of_forall w ?_
    intro z hz
    rcases hz with hz|hz
    · exact ⟨H,subset_union_left,hw,hz,hH.isPreconnected⟩
    · obtain ⟨u,hu,hz⟩:=mem_iUnion₂.mp hz
      let Q:=ParameterRaysCore.closedRay E u (paramLanding E u)
      have hQsub:Q⊆paramCuts E A:=subset_iUnion₂_of_subset u hu subset_rfl
      have hRz:ParameterRaysCore.rayPt E u R∈H∩Q:=by
        refine ⟨?_,Or.inr ⟨R,hR,rfl⟩⟩
        change R≤greenPotential d (ParameterRaysCore.rayPt E u R) 0
        rw [ParameterRaysCore.rayPt_green hd E (hNorm u hu) hR]
      exact ⟨H∪Q,union_subset_union_right _ hQsub,Or.inl hw,Or.inr hz,
        hH.isPreconnected.union _ hRz.1 hRz.2 (ParameterRaysCore.connected_closedRay hd E (hNorm u hu) (hL u hu)).isPreconnected⟩
  refine ⟨hO.sdiff hCuts,(isBounded_parameterPotential_sublevel hd R).subset (fun c hc=>by change greenPotential d c 0 ≤ R; exact (show greenPotential d c 0 < R from hc.1).le),?_⟩
  rw [hEq]
  exact ⟨⟨w,Or.inl hw⟩,hDp⟩

theorem actual_repellingInfinite_parameter_puzzle_mem {d m n:ℕ}(hd:2≤d)(hn:0<n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d m n){R:ℝ}(hR:0<R)
    {c:ℂ}(hc:c∈RepellingInfinite d):c∈parameterPuzzleRegion E A R:=by
  refine ⟨by change greenPotential d c 0<R;rw [greenPotential_zero_of_mem hd hc.1];exact hR,?_⟩
  intro h
  obtain ⟨u,hu,hcU⟩:=mem_iUnion₂.mp h
  obtain ⟨z,hz,hal,hL⟩:=eventual_parameter_ray_lands hd E hE (hA hu).1 hn (hA hu).2
  have he: paramLanding E u=z:=paramLanding_eq hL
  have hEq:c=z:=by
    have hh:c∈multibrotSet d∩ParameterRaysCore.closedRay E u z:=⟨hc.1,he ▸ hcU⟩
    rwa [ParameterRaysCore.closedRay_inter_multibrot hd E (hA hu).1 hL,mem_singleton_iff] at hh
  rw [←hEq] at hal
  rcases hal with ⟨w,hw,hM⟩|hRep
  · have hh:=hc.2.1 w n hw
    rw [hM,norm_one] at hh
    exact lt_irrefl _ hh
  · have hh:=hc.2.2 hRep
    omega

theorem actual_parameter_puzzle_component_simplyConnected {d m n:ℕ}(hd:2≤d)(hn:0<n)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d m n){R:ℝ}(hR:0<R){c:ℂ}
    (hc:c∈parameterPuzzleRegion E A R):
    IsSimplyConnected (connectedComponentIn (parameterPuzzleRegion E A R) c):=by
  obtain ⟨hO,hB,hFull⟩:=parameterPuzzleRegion_properties hd hn E hE hA hR
  exact simply_connected_component_full_complement hO hB hFull.isPreconnected hc

theorem parameterPuzzleRegion_mono {d:ℕ}(E:ExteriorData d)
    {A B:Set ℂ}(hAB:A⊆B){R S:ℝ}(hRS:R≤S):
    parameterPuzzleRegion E B R⊆parameterPuzzleRegion E A S:=by
  intro c hc
  refine ⟨hc.1.trans_le hRS,?_⟩
  intro h
  obtain ⟨u,hu,hcU⟩:=mem_iUnion₂.mp h
  exact hc.2 (mem_iUnion₂.mpr ⟨u,hAB hu,hcU⟩)

end GeneralMultibrot.ActualParameterPuzzleGeometry
