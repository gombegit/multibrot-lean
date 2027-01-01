/-
Exact invariant Beltrami coefficient for a once-nonholomorphic return:
holomorphic on the trapped source, and every point outside the source
maps directly into a holomorphic exterior. The bounded first-exit
coefficient gives the actual pullback equation a.e.
-/
module
public import GeneralMultibrot.FirstExitBeltrami
public import GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
public import GeneralMultibrot.QCPowerInvariantHolomorphy

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.FirstExitBeltrami
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveMovingExitInvariantFull
set_option maxHeartbeats 3500000

def exitRotation (Q:ℂ→ℂ)(z:ℂ):ℂ:=conj (dz Q z)/dz Q z

def exitInitial (Q:ℂ→ℂ)(O:Set ℂ)(k:ℝ)(z:ℂ):ℂ:=by
  classical
  exact if z∈O then 0 else if ‖dzbar Q z/dz Q z‖≤k then dzbar Q z/dz Q z else 0

/-- First-exit coefficient is exactly invariant for an actual map with
one possible nonconformal transition. No extra orbit entry or
differentiability condition is assumed on the trapped set. -/
theorem actual_exit_invariant_full {Q:ℂ→ℂ} {A O:Set ℂ}
    (hQ:Measurable Q) (hA:MeasurableSet A) (hO:MeasurableSet O)
    (hAO:O⊆Aᶜ) (hExit:∀z∉A,Q z∈O)
    (hAhol:∀z∈A,DifferentiableAt ℂ Q z)
    (hOhol:∀ᵐ z∂volume,z∈O→dzbar Q z=0)
    {k:ℝ} (hk:0≤k) (hk1:k<1)
    (hDiff:∀ᵐ z∂volume,dz Q z≠0 ∧ ‖dzbar Q z‖≤k*‖dz Q z‖) :
    ∃ b:NoWanderingDomains.BeltramiCoeff,
      Tower Q A (exitRotation Q) (exitInitial Q O k) b.μ∧
      (∀z,‖b.μ z‖≤k)∧
      (∀z∈O,b.μ z=0) ∧ (∀z:ℂ,(∀n,Q^[n] z∈A)→b.μ z=0) ∧
      ∀ᵐ z∂volume,
        dzbar Q z+b.μ (Q z)*conj (dz Q z)=
        b.μ z*(dz Q z+b.μ (Q z)*conj (dzbar Q z)) := by
  classical
  let ratio : ℂ→ℂ := fun z=>dzbar Q z/dz Q z
  have hratio : Measurable ratio := (measurable_dzbar Q).div (measurable_dz Q)
  let initial : ℂ→ℂ := fun z=>if z∈O then 0 else if ‖ratio z‖≤k then ratio z else 0
  let rotation : ℂ→ℂ := fun z=>conj (dz Q z)/dz Q z
  have hi : Measurable initial := Measurable.ite hO measurable_const
    (Measurable.ite (measurableSet_le hratio.norm measurable_const) hratio measurable_const)
  have hr : Measurable rotation := (Complex.continuous_conj.measurable.comp (measurable_dz Q)).div (measurable_dz Q)
  have hrb : ∀z:ℂ,‖rotation z‖≤1 := by
    intro z
    unfold rotation
    by_cases hn:dz Q z=0
    · simp [hn]
    · rw [norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hn)]
  have hib : ∀z:ℂ,‖initial z‖≤k := by
    intro z
    unfold initial
    split_ifs with hz hr
    · simpa using hk
    · exact hr
    · simpa using hk
  obtain ⟨μ,hμm,hμb,hμout,hμin,hμstay⟩ :=
    exists_firstExit_coefficient hQ hA hr hi hk hrb hib
  have hμO : ∀z∈O,μ z=0 := by
    intro z hz
    rw [hμout z (hAO hz)]
    simp [initial,hz]
  obtain ⟨b,hb⟩ := GeneralMultibrot.RigidityMRMT.exists_beltramiCoeff hμm hk1 (Filter.Eventually.of_forall hμb)
  have hTower:Tower Q A (exitRotation Q) (exitInitial Q O k) b.μ:=by
    rw[hb]
    exact ⟨hμout,hμin,hμstay⟩
  refine ⟨b,hTower,?_,?_,?_,?_⟩
  · rw[hb];exact hμb
  · rw [hb]
    exact hμO
  · rw [hb]
    exact hμstay
  filter_upwards [hOhol,hDiff] with z ho hd
  rw [hb]
  by_cases hzA:z∈A
  · have hbar := dzbar_eq_zero_of_differentiableAt_complex (hAhol z hzA)
    rw [hbar,hμin z hzA]
    change 0+μ (Q z)*conj (dz Q z)=
      (conj (dz Q z)/dz Q z*μ (Q z))*(dz Q z+μ (Q z)*conj 0)
    simp only [map_zero,mul_zero,add_zero,zero_add]
    field_simp [hd.1]
  · rw [hμO _ (hExit z hzA),hμout z hzA]
    simp only [zero_mul,add_zero]
    by_cases hzO:z∈O
    · rw [ho hzO]
      simp [initial,hzO]
    · have hrad : ‖ratio z‖≤k := by
        change ‖dzbar Q z/dz Q z‖≤k
        rw [norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr hd.1)).mpr hd.2
      simp only [initial,if_neg hzO,if_pos hrad,ratio]
      exact (div_mul_cancel₀ _ hd.1).symm

end GeneralMultibrot.ActualPrimitiveMovingExitInvariantFull
