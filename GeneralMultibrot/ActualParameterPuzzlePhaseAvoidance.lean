/- True parameter cut membership excludes every forward marked phase
of the corresponding finite physical dynamical portrait. In particular
escaping parameters in these domains cannot obstruct marked rays. -/
module
public import GeneralMultibrot.ActualParameterPuzzleNest
public import GeneralMultibrot.PeriodicLandingMonodromy
public import GeneralMultibrot.UnbrokenPeriodicRay
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
namespace GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
set_option maxHeartbeats 1000000

lemma phase_forward_powers_mem {d:ℕ}{A:Set ℂ}(hF:MapsTo (fun z:ℂ=>z^d) A A)
    {u:ℂ}(hu:u∈A)(j:ℕ):u^(d^j)∈A:=by
  induction j with
  | zero=>simpa using hu
  | succ j ih=>rw [pow_succ,pow_mul];exact hF ih

theorem pulledPhases_forward_powers_mem {d n:ℕ}{A:Set ℂ}
    (hF:MapsTo (fun z:ℂ=>z^d) A A)
    {u:ℂ}(hu:u∈pulledPhases d n A)(j:ℕ):u^(d^j)∈pulledPhases d n A:=by
  refine ⟨by rw [norm_pow,hu.1,one_pow],?_⟩
  change (u^(d^j))^(d^n)∈A
  rw [←pow_mul,mul_comm, pow_mul]
  exact phase_forward_powers_mem hF hu.2 j

theorem actual_parameter_puzzle_phase_allowed {d n:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hF:MapsTo (fun z:ℂ=>z^d) A A){R:ℝ}{c u:ℂ}
    (hc:c∈parameterPuzzleRegion E (pulledPhases d n A) R)
    (hu:u∈pulledPhases d n A):
    PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u:=by
  intro j hj
  have hU:=pulledPhases_forward_powers_mem hF hu j
  rw [phaseParameters_eq_ray hd E hE hU.1] at hj
  exact hc.2 (mem_iUnion₂.2 ⟨u^(d^j),hU,Or.inr hj⟩)

theorem actual_parameter_piece_phase_allowed {d n:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {A:Set ℂ}(hF:MapsTo (fun z:ℂ=>z^d) A A){R:ℝ}{a c u:ℂ}
    (hc:c∈parameterPiece E A R a n)(hu:u∈pulledPhases d n A):
    PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u:=
  actual_parameter_puzzle_phase_allowed hd E hE hF (connectedComponentIn_subset _ _ hc) hu

theorem actual_parameter_piece_critical_height {d n:ℕ}(hd:2≤d)
    (E:ExteriorData d){A:Set ℂ}{R:ℝ}(hR:0<R){a c:ℂ}
    (hc:c∈parameterPiece E A (R/(d:ℝ)) a n):
    greenPotential d c c<R/(d:ℝ)^n:=by
  have hc':c∈parameterPuzzleRegion E (pulledPhases d n A) ((R/(d:ℝ))/(d:ℝ)^n):=
    connectedComponentIn_subset _ _ hc
  have h0:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
  rw [h0]
  have h:=mul_lt_mul_of_pos_left (show greenPotential d c 0<(R/(d:ℝ))/(d:ℝ)^n from hc'.1)
    (show 0<(d:ℝ) by exact_mod_cast (show 0<d by omega))
  convert h using 1
  field_simp [show (d:ℝ)≠0 by exact_mod_cast (show d≠0 by omega)]

end GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
