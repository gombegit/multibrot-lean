/- True nested parameter domains cut by pulled rational phases of a
fixed portrait, containing any physically finite-cut-indistinguishable
repelling-infinite pair. Compact/nondegenerate limit is an actual
parameter continuum; no local-connectivity or parameter transfer claim. -/
module
public import GeneralMultibrot.ActualParameterPuzzleGeometry
public import GeneralMultibrot.ActualCommonInitialPortrait
public import GeneralMultibrot.ActualPrimitiveNestCutAvoidance
public import GeneralMultibrot.TauCeti.Topology.Continuum
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualCommonInitialPortrait
namespace GeneralMultibrot.ActualParameterPuzzleNest
set_option maxHeartbeats 1800000

theorem actual_parameter_puzzle_cut_finite {d m q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d m q){R:ℝ}(hR:0<R):
    (multibrotSet d∩(parameterPuzzleRegion E A R)ᶜ).Finite:=by
  have hFin:A.Finite:=(eventualPhaseSet_finite hd hq).subset hA
  apply (hFin.image (paramLanding E)).subset
  rintro c ⟨hcM,hcOut⟩
  have hG:greenPotential d c 0=0:=greenPotential_zero_of_mem hd hcM
  have hcCut:c∈paramCuts E A:=by
    by_contra h
    exact hcOut ⟨by change greenPotential d c 0<R;rw [hG];exact hR,h⟩
  obtain ⟨u,hu,hcR⟩:=mem_iUnion₂.mp hcCut
  obtain ⟨z,_,_,hz⟩:=eventual_parameter_ray_lands hd E hE (hA hu).1 hq (hA hu).2
  have hL:=paramLanding_spec hz
  have hI:c∈multibrotSet d∩ParameterRaysCore.closedRay E u (paramLanding E u):=⟨hcM,hcR⟩
  rw [ParameterRaysCore.closedRay_inter_multibrot hd E (hA hu).1 hL,mem_singleton_iff] at hI
  exact ⟨u,hu,hI.symm⟩

theorem actual_indistinguishable_parameter_piece_mem {d m q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d m q){R:ℝ}(hR:0<R)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b):
    b∈connectedComponentIn (parameterPuzzleRegion E A R) a:=by
  let U:=parameterPuzzleRegion E A R
  have hUo:IsOpen U:=(parameterPuzzleRegion_properties hd hq E hE hA hR).1
  have hFin:(multibrotSet d∩Uᶜ).Finite:=actual_parameter_puzzle_cut_finite hd hq E hE hA hR
  have haU:a∈U:=actual_repellingInfinite_parameter_puzzle_mem hd hq E hE hA hR ha
  have hbU:b∈U:=actual_repellingInfinite_parameter_puzzle_mem hd hq E hE hA hR hb
  have h:=hCut Uᶜ hUo.isClosed_compl hFin (by simpa using haU) (by simpa using hbU)
  rwa [compl_compl] at h

def parameterPiece {d:ℕ}(E:ExteriorData d)(A:Set ℂ)(R:ℝ)(a:ℂ)(n:ℕ):Set ℂ:=
  connectedComponentIn (parameterPuzzleRegion E (pulledPhases d n A) (R/(d:ℝ)^n)) a

theorem actual_parameterPiece_antitone {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {A:Set ℂ}(hF:MapsTo (fun z:ℂ=>z^d) A A){R:ℝ}(hR:0<R)(a:ℂ):
    Antitone (parameterPiece E A R a):=by
  apply antitone_nat_of_succ_le
  intro n
  apply connectedComponentIn_mono
  apply parameterPuzzleRegion_mono E (pulledPhases_forward_nested hF)
  apply div_le_div_of_nonneg_left hR.le (by positivity)
  rw [pow_succ]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1≤d by omega))

theorem actual_parameterPiece_geometry {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q){R:ℝ}(hR:0<R)
    {a:ℂ}(ha:a∈RepellingInfinite d)(n:ℕ):
    a∈parameterPiece E A R a n∧IsOpen (parameterPiece E A R a n)∧
      IsSimplyConnected (parameterPiece E A R a n)∧IsCompact (closure (parameterPiece E A R a n))∧
      closure (parameterPiece E A R a n)⊆{c|greenPotential d c 0≤R/(d:ℝ)^n}:=by
  have hA':pulledPhases d n A⊆eventualPhaseSet d n q:=pulledPhases_eventual hA
  have hR':0<R/(d:ℝ)^n:=by positivity
  let U:=parameterPuzzleRegion E (pulledPhases d n A) (R/(d:ℝ)^n)
  have haU:a∈U:=actual_repellingInfinite_parameter_puzzle_mem hd hq E hE hA' hR' ha
  obtain ⟨hUo,hUb,_⟩:=parameterPuzzleRegion_properties hd hq E hE hA' hR'
  let Q:=parameterPiece E A R a n
  have hQU:Q⊆U:=connectedComponentIn_subset _ _
  refine ⟨mem_connectedComponentIn haU,hUo.connectedComponentIn,
    actual_parameter_puzzle_component_simplyConnected hd hq E hE hA' hR' haU,
    (hUb.subset hQU).isCompact_closure,?_⟩
  apply closure_minimal (fun c hc=>by change greenPotential d c 0≤R/(d:ℝ)^n;exact (show greenPotential d c 0<R/(d:ℝ)^n from (hQU hc).1).le)
  exact isClosed_le (continuous_parameterPotential d hd) continuous_const

theorem actual_parameter_nest_continuum {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)(hF:MapsTo (fun z:ℂ=>z^d) A A)
    {R:ℝ}(hR:0<R){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b):
    let K:=⋂n:ℕ,closure (parameterPiece E A R a n)
    IsCompact K∧IsConnected K∧K⊆multibrotSet d∧a∈K∧b∈K:=by
  let T:ℕ → Set ℂ:=fun n=>closure (parameterPiece E A R a n)
  let K:=⋂n:ℕ,T n
  have hT:Antitone T:=fun i j hij=>closure_mono (actual_parameterPiece_antitone hd E hF hR a hij)
  have hTc(n:ℕ):IsCompact (T n):=(actual_parameterPiece_geometry hd hq E hE hA hR ha n).2.2.2.1
  have haT(n:ℕ):a∈T n:=subset_closure (actual_parameterPiece_geometry hd hq E hE hA hR ha n).1
  have hbT(n:ℕ):b∈T n:=subset_closure (actual_indistinguishable_parameter_piece_mem hd hq E hE
    (pulledPhases_eventual hA) (by positivity:0<R/(d:ℝ)^n) ha hb hCut)
  have hC:IsCompact K:=(hTc 0).of_isClosed_subset (isClosed_iInter fun n=>(hTc n).isClosed) (iInter_subset T 0)
  have hConn:IsConnected K:=TauCeti.isConnected_iInter_of_directed hT.directed_ge
    (fun n=>⟨a,haT n⟩) hTc (fun n=>isPreconnected_connectedComponentIn.closure)
  have hKM:K⊆multibrotSet d:=by
    intro c hc
    by_contra hOut
    have hG:0<greenPotential d c 0:=greenPotential_pos_of_not_mem hd hOut
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (R/greenPotential d c 0) hdR
    have hBound:greenPotential d c 0≤R/(d:ℝ)^n:=
      (actual_parameterPiece_geometry hd hq E hE hA hR ha n).2.2.2.2 (mem_iInter.1 hc n)
    have h1:greenPotential d c 0*(d:ℝ)^n≤R:=(le_div_iff₀ (by positivity)).1 hBound
    have h2:R<(d:ℝ)^n*greenPotential d c 0:=(div_lt_iff₀ hG).1 hn
    nlinarith
  exact ⟨hC,hConn,hKM,mem_iInter.2 haT,mem_iInter.2 hbT⟩

/-- A fixed finite parameter puzzle stage contains all sufficiently
deep closures whenever its compact limit actually lies inside it.
The separate actual exhaustion/endpoint-exclusion proof supplies hK. -/
theorem actual_parameter_nest_eventually_closure_inside {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)(hF:MapsTo (fun z:ℂ=>z^d) A A)
    {R:ℝ}(hR:0<R){a:ℂ}(ha:a∈RepellingInfinite d)(n:ℕ)
    (hK:(⋂i:ℕ,closure (parameterPiece E A R a i))⊆parameterPiece E A R a n):
    ∃ N:ℕ,∀ i≥N,closure (parameterPiece E A R a i)⊆parameterPiece E A R a n:=by
  let T:ℕ → Set ℂ:=fun i=>closure (parameterPiece E A R a i)
  let U:=parameterPiece E A R a n
  have hT:Antitone T:=fun i j hij=>closure_mono (actual_parameterPiece_antitone hd E hF hR a hij)
  have hTc(i:ℕ):IsCompact (T i):=(actual_parameterPiece_geometry hd hq E hE hA hR ha i).2.2.2.1
  have hUo:IsOpen U:=(actual_parameterPiece_geometry hd hq E hE hA hR ha n).2.1
  have hDis:Disjoint (T 0\U) (⋂ i,T i):=disjoint_left.2 (fun x hx hy=>hx.2 (hK hy))
  obtain ⟨N,hN⟩:=((hTc 0).diff hUo).elim_directed_family_closed T
    (fun i=>(hTc i).isClosed) hDis hT.directed_ge
  refine ⟨N,?_⟩
  intro i hi x hx
  by_contra hxu
  exact disjoint_left.1 hN ⟨hT (Nat.zero_le i) hx,hxu⟩ (hT hi hx)

end GeneralMultibrot.ActualParameterPuzzleNest
