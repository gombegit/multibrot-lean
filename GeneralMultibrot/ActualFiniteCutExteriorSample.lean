/- Every real complementary component of a finite physical forbidden
parameter cut meets the exterior. No local connectivity of M is used. -/
module
public import GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
public import GeneralMultibrot.ActualEventualPhaseForbidden
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualFiniteCutExteriorSample

theorem finite_cut_component_meets_exterior {K G:Set ℂ}
    (hK:IsCompact K)(hG:IsClosed G)(hFin:(K∩G).Finite)
    {a:ℂ}(ha:a∉G):
    ∃ b∈connectedComponentIn Gᶜ a,b∉K:=by
  by_contra! h
  let U:=connectedComponentIn Gᶜ a
  have hUo:IsOpen U:=hG.isOpen_compl.connectedComponentIn
  have haU:a∈U:=mem_connectedComponentIn ha
  have hUK:U⊆K:=h
  have hUb:Bornology.IsBounded U:=hK.isBounded.subset hUK
  have hFrontG:frontier U⊆G:=by
    intro x hx
    rcases CutTopology.closure_comp hG a (frontier_subset_closure hx) with hxU|hxG
    · rw [hUo.frontier_eq] at hx
      exact (hx.2 hxU).elim
    · exact hxG
  have hFrontK:frontier U⊆K:=frontier_subset_closure.trans (closure_minimal hUK hK.isClosed)
  exact nonempty_bounded_open_frontier_not_finite hUo hUb ⟨a,haU⟩
    (hFin.subset (subset_inter hFrontK hFrontG))

theorem actual_forbidden_component_meets_exterior {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {a:ℂ}(ha:a∉eventualForbidden d hd m n):
    ∃b∈connectedComponentIn (eventualForbidden d hd m n)ᶜ a,b∉multibrotSet d:=
  finite_cut_component_meets_exterior (isCompact_multibrotSet_of_two_le hd)
    (eventualForbidden_closed hd hn) (eventualForbidden_finite_on_M hd hn) ha

/-- Canonical actual parameter phase of the exterior sample, with
the true critical-value coordinate (not an arbitrary witness phase). -/
theorem actual_forbidden_component_meets_phase_parameter {d m n:ℕ}(hd:2≤d)(hn:0<n)
    {a:ℂ}(ha:a∉eventualForbidden d hd m n):
    ∃b v:ℂ,b∈connectedComponentIn (eventualForbidden d hd m n)ᶜ a ∧
      ‖v‖=1 ∧ b∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) v:=by
  obtain ⟨b,hb,hbM⟩:=actual_forbidden_component_meets_exterior hd hn ha
  let v:ℂ:=globalPhi d hd b b/((Real.exp ((d:ℝ)*greenPotential d b 0):ℝ):ℂ)
  have hExp:((Real.exp ((d:ℝ)*greenPotential d b 0):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hvEq:globalPhi d hd b b=((Real.exp ((d:ℝ)*greenPotential d b 0):ℝ):ℂ)*v:=by
    dsimp [v];field_simp
  have hCG:greenPotential d b b=(d:ℝ)*greenPotential d b 0:=by
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd b 0
  have hCrit:=greenPotential_pos_of_not_mem hd hbM
  have hbHigh:greenPotential d b 0<greenPotential d b b:=by
    rw [hCG]
    exact lt_mul_of_one_lt_left hCrit (by exact_mod_cast (show 1<d by omega))
  have hv:‖v‖=1:=by
    have hN:=(globalChart d hd).phi_norm (b,b) hbHigh
    change ‖globalPhi d hd b b‖=Real.exp (greenPotential d b b) at hN
    rw [hCG] at hN
    dsimp [v]
    rw [norm_div,hN,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_self (Real.exp_pos _).ne']
  exact ⟨b,v,hb,hv,hbM,hvEq⟩
end GeneralMultibrot.ActualFiniteCutExteriorSample
