/- Exact two periodic parameter rays at every true satellite root,
in every unicritical degree. -/
module
public import GeneralMultibrot.ActualCenterRayWitness
public import GeneralMultibrot.ParabolicParameterPhaseExact

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCenterRayWitness GeneralMultibrot.ParabolicParameterPhaseExact
namespace GeneralMultibrot.ActualSatelliteExactTwo
set_option maxHeartbeats 750000

theorem actual_satellite_exactly_two_parameter_rays {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c)
    {c b:ℂ} (hb:ExactPeriodicPoint d c b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d c b p) q) :
    ∃ u v:ℂ,u≠v ∧ ‖u‖=1 ∧ ‖v‖=1 ∧
      u^(d^(p*q))=u ∧ v^(d^(p*q))=v ∧
      (∀ j:ℕ,0<j→u^(d^j)=u→p*q∣j) ∧
      (∀ j:ℕ,0<j→v^(d^j)=v→p*q∣j) ∧
      Tendsto (rayPt E u) (𝓝[>] 0) (𝓝 c) ∧ Tendsto (rayPt E v) (𝓝[>] 0) (𝓝 c) ∧
      (∀ w:ℂ,PeriodicLanded E c w ↔ w=u∨w=v) := by
  have hpq : 0<p*q := Nat.mul_pos hb.1 (by omega)
  have hbP : PeriodicPointOfPeriod d c b (p*q) := ⟨hpq,
    (show IsPeriodicPt (criticalIter d c) p b from hb.periodic.2).mul_const q⟩
  have hbM : cycleMultiplier d c b (p*q)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨x,y,hUpper⟩ := actual_periodic_ray_fibers_at_most_two hd hpq E hE c ⟨b,hbP,hbM⟩
  obtain ⟨u,v,huv,hu,hv,hup,hvp,huMin,hvMin,hul,hvl⟩ :=
    satellite_parabolic_has_two_exact_parameter_rays hd hq E hE hb hPrim
  have huL : PeriodicLanded E c u := ⟨hu,⟨p*q,hpq,hup⟩,hul⟩
  have hvL : PeriodicLanded E c v := ⟨hv,⟨p*q,hpq,hvp⟩,hvl⟩
  refine ⟨u,v,huv,hu,hv,hup,hvp,huMin,hvMin,hul,hvl,?_⟩
  intro w
  constructor
  · intro hw
    have hx := hUpper u huL
    have hy := hUpper v hvL
    have hw' := hUpper w hw
    rcases hx with h|h <;> rcases hy with h'|h'
    · exact (huv (h.trans h'.symm)).elim
    · simpa only [←h,←h'] using hw'
    · rcases hw' with hw'|hw'
      · exact Or.inr (hw'.trans h'.symm)
      · exact Or.inl (hw'.trans h.symm)
    · exact (huv (h.trans h'.symm)).elim
  · rintro (rfl|rfl)
    · exact huL
    · exact hvL

end GeneralMultibrot.ActualSatelliteExactTwo
