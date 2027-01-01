module

public import GeneralMultibrot.BoettcherUniformFamily

noncomputable section

@[expose] public section

/-! # Actual global dynamical Böttcher charts

The actual holomorphic near-infinity germ and the proved uniform high
family chart are fed into the radial continuation construction. Thus no
outer-chart existence hypothesis remains in the statement of the actual
global chart above the critical potential.
-/

open Set Filter Topology Metric Function
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.BoettcherNearInfinity
open GeneralMultibrot.BoettcherUniformFamily
open GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.ActualDynamicalBoettcher

/-- The actual near-infinity series supplies the uniform high-chart
availability for every parameter, on an open bounded neighborhood. -/
theorem uniformOuterCharts_actual (d : ℕ) (hd : 2 ≤ d) :
    UniformOuterCharts d (fun p => boettcherPhi d p.1 p.2) := by
  intro c
  let P : Set ℂ := ball c 1
  let B : ℝ := ‖c‖ + 1
  let R : ℝ := max 100 B
  let S₀ : ℝ := max 0 (Real.log (2*R) + Real.log (1+B) + 1)
  refine ⟨P,isOpen_ball,mem_ball_self one_pos,S₀,le_max_left _ _,?_⟩
  intro S hS
  apply familyChart_of_large_height d hd P (B := B) (R := R)
  · intro c' hc'
    have hdist : dist c' c < 1 := hc'
    have hnorm : ‖c'‖ ≤ ‖c‖ + dist c' c := by
      calc
        ‖c'‖ = ‖c' - c + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖c' - c‖ + ‖c‖ := norm_add_le _ _
        _ = _ := by rw [dist_eq_norm, add_comm]
    dsimp [B]; linarith
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact (lt_add_of_pos_right _ one_pos).trans_le
      ((le_max_right 0 (Real.log (2*R) + Real.log (1+B) + 1)).trans hS)

/-- The actual global chart (and its local compatibility witnesses)
above the critical-point Green potential, without MLC, connectivity of M,
or connectivity of Julia sets assumed. -/
theorem exists_actual_globalChart (d : ℕ) (hd : 2 ≤ d) :
    ∃ φ χ : ℂ × ℂ → ℂ,
      GlobalChart d φ χ ∧
      (∀ L : LocalChart d (fun p => boettcherPhi d p.1 p.2),
        EqOn φ L.φ (greenDomain d L.P L.s)) ∧
      (∀ L : LocalChart d (fun p => boettcherPhi d p.1 p.2),
        EqOn χ L.χ (roundDomain L.P L.s)) :=
  exists_globalChart hd (uniformOuterCharts_actual d hd)

/-- Canonical normalized actual dynamical Böttcher chart. Its values
outside the chart domain are immaterial. The choice is uniquely
normalized by compatibility with the actual near-infinity germ. -/
def globalPhi (d : ℕ) (hd : 2 ≤ d) (c z : ℂ) : ℂ :=
  (Classical.choose (exists_actual_globalChart d hd)) (c,z)

def globalChi (d : ℕ) (hd : 2 ≤ d) (c w : ℂ) : ℂ :=
  (Classical.choose (Classical.choose_spec (exists_actual_globalChart d hd))) (c,w)

theorem globalChart (d : ℕ) (hd : 2 ≤ d) :
    GlobalChart d (fun p => globalPhi d hd p.1 p.2)
      (fun p => globalChi d hd p.1 p.2) := by
  have h := (Classical.choose_spec (Classical.choose_spec (exists_actual_globalChart d hd))).1
  simpa only [globalPhi,globalChi,Prod.eta] using h

theorem globalPhi_agrees_localChart (d : ℕ) (hd : 2 ≤ d)
    (L : LocalChart d (fun p => boettcherPhi d p.1 p.2)) :
    EqOn (fun p => globalPhi d hd p.1 p.2) L.φ (greenDomain d L.P L.s) := by
  have h := (Classical.choose_spec (Classical.choose_spec (exists_actual_globalChart d hd))).2.1 L
  simpa only [globalPhi,Prod.eta] using h

theorem globalChi_agrees_localChart (d : ℕ) (hd : 2 ≤ d)
    (L : LocalChart d (fun p => boettcherPhi d p.1 p.2)) :
    EqOn (fun p => globalChi d hd p.1 p.2) L.χ (roundDomain L.P L.s) := by
  have h := (Classical.choose_spec (Classical.choose_spec (exists_actual_globalChart d hd))).2.2 L
  simpa only [globalChi,Prod.eta] using h

/-- On each fixed parameter, the actual chart is a continuous bijection
onto the round exterior of radius exp G_c(0) with a continuous inverse. -/
def globalDynamicalHomeomorph (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    {z : ℂ // greenPotential d c 0 < greenPotential d c z} ≃ₜ
      {w : ℂ // Real.exp (greenPotential d c 0) < ‖w‖} where
  toFun z := ⟨globalPhi d hd c z, by
    rw [(globalChart d hd).phi_norm (c,z) z.2]
    exact Real.exp_lt_exp.mpr z.2⟩
  invFun w := ⟨globalChi d hd c w, (globalChart d hd).chi_maps (c,w) w.2⟩
  left_inv z := Subtype.ext ((globalChart d hd).chi_phi (c,z) z.2)
  right_inv w := Subtype.ext ((globalChart d hd).phi_chi (c,w) w.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (globalChart d hd).phi_cont.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun z => z.2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (globalChart d hd).chi_cont.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun w => w.2)

/-- For c∈M the actual global dynamical chart domain is the entire
filled-Julia exterior. -/
theorem actual_domain_eq_basin (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) :
    {z : ℂ | greenPotential d c 0 < greenPotential d c z} = (filledJuliaSet d c)ᶜ := by
  rw [greenPotential_zero_of_mem hd hc, filledJuliaSet_compl_eq_greenSuperlevel hd c]
  rfl

/-- Holomorphy in the dynamical point on the full actual chart domain. -/
theorem differentiableOn_globalPhi (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    DifferentiableOn ℂ (globalPhi d hd c)
      {z : ℂ | greenPotential d c 0 < greenPotential d c z} := by
  have hp : Continuous (fun z : ℂ => (c,z)) := continuous_const.prodMk continuous_id
  have hcont : Continuous (fun z : ℂ => greenPotential d c z) := by
    change Continuous ((fun p : ℂ × ℂ => greenPotential d p.1 p.2) ∘ (fun z : ℂ => (c,z)))
    exact (continuous_greenPotential d hd).comp hp
  exact (globalChart d hd).holo (isOpen_lt continuous_const hcont)
    (c := fun _ => c) (z := id) (differentiableOn_const c) differentiableOn_id (fun z hz => hz)

/-- The actual exterior parameter coordinate is the diagonal dynamical
coordinate at the critical value, c ↦ Φ_c(c). -/
def parameterPhi (d : ℕ) (hd : 2 ≤ d) (c : ℂ) : ℂ :=
  globalPhi d hd c c

theorem diagonal_mem_dynamicalDomain {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∉ multibrotSet d) : (c,c) ∈ dynamicalDomain d := by
  have hpos := greenPotential_pos_of_not_mem hd hc
  have h := greenPotential_step d hd c 0
  rw [PolynomialCovering.criticalIter_zero (by omega : 0 < d)] at h
  change greenPotential d c 0 < greenPotential d c c
  rw [h]
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  simpa only [one_mul] using mul_lt_mul_of_pos_right hd1 hpos

/-- This exterior parameter coordinate is holomorphic on the entire
actual complement of M, with no assumed connectedness/MLC. -/
theorem differentiableOn_parameterPhi (d : ℕ) (hd : 2 ≤ d) :
    DifferentiableOn ℂ (parameterPhi d hd) (multibrotSet d)ᶜ :=
  (globalChart d hd).holo (isClosed_multibrotSet d).isOpen_compl
    (c := id) (z := id) differentiableOn_id differentiableOn_id
    (fun _ hc => diagonal_mem_dynamicalDomain hd hc)

theorem norm_parameterPhi (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∉ multibrotSet d) :
    ‖parameterPhi d hd c‖ = Real.exp ((d : ℝ)*greenPotential d c 0) := by
  change ‖globalPhi d hd c c‖ = _
  rw [(globalChart d hd).phi_norm _ (diagonal_mem_dynamicalDomain hd hc)]
  have h := greenPotential_step d hd c 0
  rw [PolynomialCovering.criticalIter_zero (by omega : 0 < d)] at h
  rw [h]

end GeneralMultibrot.ActualDynamicalBoettcher
