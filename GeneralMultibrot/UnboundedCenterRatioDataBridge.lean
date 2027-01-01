/-
Private GeneralMultibrot research development.
Exact quantitative source center Data implies the smaller physical
three-path Schottky input of Prop. 15.2, with the correct monodromy shift.
-/
module
public import GeneralMultibrot.UnboundedCenterHeights
public import GeneralMultibrot.UnboundedCenterRatio

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedCenterRatioDataBridge
open UnboundedCenterGeometry UnboundedCenterGeometry.Data
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option maxHeartbeats 1000000

/-- At one common vertex the selected neighboring ends differ by at
most a uniform constant divided by k; combine with the two actual
half-modulus arm entry bounds. -/
theorem center_ratio_data_of {C : ℝ} (hC : 1≤C) :
    ∃ C' : ℝ,1≤C' ∧ ∀ (D : Data C) (A : CuspData D) (h : ℕ),
      (h:ℤ)=D.h→
      ∃ E : UnboundedCenterRatio.Data C',E.k=D.k ∧ E.n=D.n ∧ E.h=h ∧ E.x=D.x := by
  obtain ⟨C₃,hC₃,hgap⟩ := gap hC
  obtain ⟨C₉,hC₉,h69⟩ := lemma_6_9a hC
  let C' := 2*C₉+C₃
  refine ⟨C',by dsimp [C'];linarith,fun D A h hEq=>?_⟩
  have hk : 0<D.k := by have := D.two_le;omega
  have hN : 0<D.n := D.n_pos
  have hh : ¬ (D.n:ℤ)∣(h:ℤ) := by
    rw [hEq]
    intro hdiv
    have hnm : (D.nm:ℤ)≠0 := by exact_mod_cast D.nm_pos.ne'
    have h1 : (D.k:ℤ)∣D.ν' := by
      apply Int.dvd_of_mul_dvd_mul_right hnm
      convert hdiv using 1 <;> push_cast <;> ring
    have h2 := dvd_sub (h1.mul_left D.ν) D.inv
    have h3 : (D.k:ℤ)∣1 := by
      convert h2 using 1 <;> ring
    have := Int.le_of_dvd one_pos h3
    have hd : (2:ℤ)≤D.k := by exact_mod_cast D.two_le
    omega
  have hkR := D.k_pos
  have hHeight : ∀ i,‖D.x i‖≤1-1/(C'*D.k) := by
    intro i
    have h1 := (h69 D A i).1
    have h2 : 1/(C'*D.k)≤1/(C₉*D.k) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by dsimp [C'];linarith) hkR.le)
    linarith
  have hNeighbor : ∀ i,‖D.η i-D.η (i+h)‖≤C₃/D.k := by
    intro i
    rw [hEq]
    have hh := chord_le_arc (D.t i 0) (D.t i 1)
    rw [abs_of_nonneg (sub_nonneg.2 ((D.t_mono i).monotone (by omega)))] at hh
    have h1 : D.η i=Complex.exp (D.t i 0*Complex.I) := by simpa using D.t_eq i 0
    have h2 : D.η (i+D.h)=Complex.exp (D.t i 1*Complex.I) := by simpa [UnboundedCenterGeometry.Data.h] using D.t_eq i 1
    rw [h1,h2]
    exact hh.trans (by simpa using hgap D i 0)
  have hProx : ∀ i,‖D.x i-D.x (i+h)‖≤C'/D.k := by
    intro i
    have h1 := (h69 D A i).2.2.2
    have h2 := (h69 D A (i+h)).2.2.2
    have h3 := hNeighbor i
    calc ‖D.x i-D.x (i+h)‖
        = ‖(D.x i-D.η i)+(D.η i-D.η (i+h))+(D.η (i+h)-D.x (i+h))‖ := by congr 1;ring
      _ ≤ ‖D.x i-D.η i‖+‖D.η i-D.η (i+h)‖+‖D.η (i+h)-D.x (i+h)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C₉/D.k+C₃/D.k+C₉/D.k := by rw [norm_sub_rev (D.η (i+h))];linarith
      _ = C'/D.k := by unfold C';ring
  let E : UnboundedCenterRatio.Data C' :=
    { k:=D.k,n:=D.n,h:=h,k_pos:=hk,n_pos:=hN,h_nontrivial:=hh,x:=D.x,height:=hHeight,gap:=hProx }
  exact ⟨E,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.UnboundedCenterRatioDataBridge
