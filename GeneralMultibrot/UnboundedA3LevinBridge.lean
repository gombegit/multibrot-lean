/-
Private GeneralMultibrot research development.
Canonical named-cycle simple/double pole data for Proposition A.3.
The invariant differential comes from independently checked actual
degree-d Levin formulas and mass transport, not quadratic
stationarity or a postulated mass identity.
-/
module
public import GeneralMultibrot.UnboundedA2FirstCase
public import GeneralMultibrot.UnboundedNearNeutralChain
public import GeneralMultibrot.UnboundedNearNeutralCoefficients

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.Levin GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 2000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
variable {c : ℂ} {p : ℕ} [NeZero p]
namespace Cycle
variable (B : Cycle c p)

theorem exact_at_zero : ExactPeriodicPoint Deg.d c (B.b 0) p := by
  have hp : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hper : IsPeriodicPt (f c) p (B.b 0) := B.iterate_period 0
  refine ⟨hp,le_antisymm (hper.minimalPeriod_le hp) ?_⟩
  by_contra! hsmall
  change minimalPeriod (f c) (B.b 0)<p at hsmall
  have hm0 := hper.minimalPeriod_pos hp
  have heq : pt B (minimalPeriod (f c) (B.b 0))=pt B 0 := by
    have h := Function.iterate_minimalPeriod (f:=f c) (x:=B.b 0)
    have hh := iter_pt B 0 (minimalPeriod (f c) (B.b 0))
    rw [zero_add,show pt B 0=B.b 0 by simp [pt],h] at hh
    simpa [pt] using hh.symm
  exact hm0.ne' (pt_inj B hsmall hp heq)

theorem actual_orbit (i : ℕ) : orbitPoint Deg.d c (B.b 0) i=B.b (i:ZMod p) := by
  change (f c)^[i] (B.b 0)=_
  rw [B.iterate_b,zero_add]

theorem actual_mult : cycleMultiplier Deg.d c (B.b 0) p=B.mult := by
  exact (hasDerivAt_orbitPoint Deg.d c (B.b 0) p).unique (B.hasDerivAt_return 0)

noncomputable def a (i : ZMod p) : ℂ :=
  deriv (deriv (f c)^[p]) (B.b i) / deriv (f c)^[p] (B.b i) / (1-B.mult)

noncomputable def Q (w : ℂ) : ℂ := ∑ i, (1/(w-B.b i)^2+B.a i/(w-B.b i))

def Stationary : Prop := Nonempty (InvariantCycleData Deg.d p c (B.b 0))

theorem actual_coeff (h0 : B.mult≠0) (h1 : B.mult≠1)
    (A : InvariantCycleData Deg.d p c (B.b 0)) (i : ℕ) :
    poleCoeff Deg.d c (B.b 0) A.initialCoeff i=B.a (i:ZMod p) := by
  have hM0 : cycleMultiplier Deg.d c (B.b 0) p≠0 := by rwa [B.actual_mult]
  have hM1 : cycleMultiplier Deg.d c (B.b 0) p≠1 := by rwa [B.actual_mult]
  have hh := UnboundedNearNeutralCoefficients.actual_poleCoeff_return_second_derivative Deg.hd
    B.exact_at_zero.periodic hM0 hM1 A.periodicCoeff i
  have hder : (fun z : ℂ=>cycleMultiplier Deg.d c z p)=deriv (f c)^[p] :=
    funext fun z=>(hasDerivAt_orbitPoint Deg.d c z p).deriv.symm
  rw [hder,B.actual_orbit,B.actual_mult] at hh
  unfold a
  rw [(B.hasDerivAt_return (i:ZMod p)).deriv,eq_div_iff (sub_ne_zero.2 (Ne.symm h1)),mul_comm]
  exact hh

theorem actual_Q (h0 : B.mult≠0) (h1 : B.mult≠1)
    (A : InvariantCycleData Deg.d p c (B.b 0)) :
    (A.fluxData B.exact_at_zero).Q=B.Q := by
  rw [A.flux_Q_eq B.exact_at_zero]
  funext w
  unfold cycleQ Q
  have he : (∑ i∈Finset.range p,(1/(w-orbitPoint Deg.d c (B.b 0) i)^2+
    poleCoeff Deg.d c (B.b 0) A.initialCoeff i*(1/(w-orbitPoint Deg.d c (B.b 0) i)))) =
      ∑ i∈Finset.range p,(1/(w-B.b (i:ZMod p))^2+B.a (i:ZMod p)/(w-B.b (i:ZMod p))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [B.actual_orbit,B.actual_coeff h0 h1 A]
    ring
  rw [he,Finset.sum_range]
  refine Fintype.sum_bijective (fun i : Fin p=>((i:ℕ):ZMod p)) ?_ _ _ (fun _=>rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y he=>?_,by simp [ZMod.card]⟩
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt x.2,Nat.mod_eq_of_lt y.2] at he
  exact Fin.ext he
end Cycle

noncomputable def AA (B : Cycle c p) (Φ : ℂ→ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  B.Q ((f c)^[j] (Φ x))*deriv ((f c)^[j]∘Φ) x ^2

theorem chain_defect (B : Cycle c p) (h0 : B.mult≠0) (h1 : B.mult≠1)
    (hd : B.Stationary) {m : ℕ} {V : Set ℂ} (hV : IsOpen V)
    {Φ : ℂ→ℂ} (hΦ : DifferentiableOn ℂ Φ V) (hinj : InjOn ((f c)^[m]∘Φ) V)
    (hpole : ∀ x∈V,(f c)^[m] (Φ x)∉range B.b) {ν : ℕ}
    (hν : ∀ z,∑ j∈Finset.Icc 1 m,(((f c)^[j]∘Φ) '' V).indicator (fun _=>(1:ℝ)) z≤ν) :
    ∃ G : ℂ→ℝ,IntegrableOn G V ∧ ∫ x in V,G x≤ν*(2*π*Real.log ‖B.mult‖) ∧
      ∀ x∈V,0≤G x ∧ ∀ i k,i≤k→k≤m→
      ‖AA B Φ k x-AA B Φ i x‖+‖AA B Φ i x‖-‖AA B Φ k x‖≤G x := by
  obtain ⟨A⟩ := hd
  have hm0 : cycleMultiplier Deg.d c (B.b 0) p≠0 := by rwa [B.actual_mult]
  have hpole' : ∀ x∈V,orbitPoint Deg.d c (Φ x) m∉range (A.fluxData B.exact_at_zero).b := by
    intro x hx he
    obtain ⟨i,hi⟩ := he
    apply hpole x hx
    exact ⟨((i:ℕ):ZMod p),by rw [←B.actual_orbit];exact hi⟩
  obtain ⟨G,g1,g2,g3⟩ := UnboundedNearNeutralChain.actual_cycle_chain_defect Deg.hd
    B.exact_at_zero hm0 A hV hΦ hinj hpole' hν
  have he : ∀ j x,UnboundedNearNeutralChain.pulledCycle B.exact_at_zero A Φ j x=AA B Φ j x := by
    intro j x
    unfold UnboundedNearNeutralChain.pulledCycle AA
    rw [B.actual_Q h0 h1 A]
    rfl
  simp_rw [he] at g3
  rw [B.actual_mult] at g2
  exact ⟨G,g1,g2,g3⟩

end GeneralMultibrot.UnboundedA2
