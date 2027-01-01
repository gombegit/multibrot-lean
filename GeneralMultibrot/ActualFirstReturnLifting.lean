/- Exact single-critical-value covering lifts of the first return
on the true critical-value immediate Fatou component. The
noncritical prefix is an actual component biholomorphism and
the last sheet is the actual unicritical power map. -/
module

public import GeneralMultibrot.ParabolicBasinPeriod
public import GeneralMultibrot.PrecriticalFreeProfiles

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.ParabolicCriticalBasin GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.PowerCovering GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.ActualFirstReturnLifting
set_option maxHeartbeats 750000

/-- The first return of the actual critical-value component has
a noncritical prefix into the critical component, then exactly
the degree-d power sheet. -/
theorem criticalValue_firstReturn_prefix {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c) :
    let U := fatouComponent d c c
    let C := fatouComponent d c 0
    let f := criticalIter d c
    let A := f^[p-1]
    (0:ℂ)∈interior (filledJuliaSet d c) ∧ BijOn A U C ∧
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G C ∧ MapsTo G C U ∧
      LeftInvOn G A U ∧ RightInvOn G A C := by
  intro U C f A
  have hAImg := iterate_image_fatouComponent hd hc (p-1)
  have hAc : c∈f '' (A '' U) := by
    rw [← image_comp,← Function.iterate_succ',show (p-1).succ=p by omega]
    rw [hper]
    exact mem_connectedComponentIn hc
  obtain ⟨x,hx,hx0⟩ := hAc
  have hxZ : x=0 := by
    have hh : x∈{z : ℂ | criticalIter d c z=c} := hx0
    rw [criticalIter_critical_fiber d (by omega) c] at hh
    exact hh
  have h0 : (0:ℂ)∈fatouComponent d c (f^[p-1] c) := by
    rw [← hxZ,← hAImg]
    exact hx
  have h0I : (0:ℂ)∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ h0
  have hAcmp : fatouComponent d c (f^[p-1] c)=C := connectedComponentIn_eq h0
  have havoid (i : ℕ) (hi : i<p-1) : (0:ℂ)∉fatouComponent d c (f^[i] c) := by
    intro ho
    apply hmin (i+1) (by omega) (by omega)
    rw [Function.iterate_succ',image_comp,iterate_image_fatouComponent hd hc i]
    have he : fatouComponent d c (f^[i] c)=C := connectedComponentIn_eq ho
    rw [he,image_fatouComponent hd h0I]
    simp [criticalIter,zero_pow (show d≠0 by omega)]
  have hB := noncritical_iterates_bijOn hd hc (p-1) havoid
  rw [hAcmp] at hB
  obtain ⟨G,hG,hm,hInv⟩ := exists_inverse_component_iterate hd hc (p-1) havoid
  rw [hAcmp] at hG hm
  refine ⟨h0I,hB,G,hG,hm,hInv,?_⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := hB.surjOn hy
  rw [hInv hw]

/-- Actual single-critical-value return lifts holomorphic maps on
simply connected open domains away from c, with any prescribed
normalized preimage in the true Fatou component. -/
theorem lift_firstReturn_holomorphic {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsSimplyConnected D)
    {H : ℂ→ℂ} (hH : DifferentiableOn ℂ H D)
    (hHm : MapsTo H D (fatouComponent d c c)) (hAvoid : ∀ w∈D,H w≠c)
    {w₀ z₀ : ℂ} (hw₀ : w₀∈D) (hz₀ : z₀∈fatouComponent d c c)
    (hbase : (criticalIter d c)^[p] z₀=H w₀) :
    ∃ Q : ℂ→ℂ,DifferentiableOn ℂ Q D ∧ MapsTo Q D (fatouComponent d c c) ∧
      Q w₀=z₀ ∧ (∀ w∈D,(criticalIter d c)^[p] (Q w)=H w) := by
  let U := fatouComponent d c c
  let C := fatouComponent d c 0
  let f := criticalIter d c
  let A := f^[p-1]
  have hEq : f^[p]=f ∘ A := by rw [show p=(p-1).succ by omega,Function.iterate_succ']
  obtain ⟨h0I,hB,G,hG,hGm,hGL,hGR⟩ := criticalValue_firstReturn_prefix hd hc hp hper hmin
  have hpow : (A z₀)^d=H w₀-c := by
    have h : f (A z₀)=H w₀ := by
      change f^[p] z₀=H w₀ at hbase
      rwa [hEq,Function.comp_apply] at hbase
    change (A z₀)^d+c=H w₀ at h
    linear_combination h
  obtain ⟨r,hr,hrPow,hr0⟩ := exists_holomorphic_root_normalized (by omega : 0<d) hDo hDc
    (hH.sub_const c) (fun w hw=>sub_ne_zero.mpr (hAvoid w hw)) hw₀ hpow
  have hrC : MapsTo r D C := by
    intro w hw
    change r w∈fatouComponent d c 0
    rw [← preimage_criticalValue_component hd h0I]
    have h : f (r w)=H w := by
      change (r w)^d+c=H w
      rw [hrPow _ hw,sub_add_cancel]
    change f (r w)∈fatouComponent d c c
    rw [h]
    exact hHm hw
  let Q := G ∘ r
  refine ⟨Q,hG.comp hr hrC,hGm.comp hrC,?_,?_⟩
  · dsimp [Q]
    rw [hr0,hGL hz₀]
  · intro w hw
    rw [hEq,Function.comp_apply,show Q w=G (r w) from rfl,show A (G (r w))=r w from hGR (hrC hw)]
    change (r w)^d+c=H w
    rw [hrPow _ hw,sub_add_cancel]

/-- Uniqueness of any two continuous marked lifts under the actual
first return, on a preconnected parameter domain. -/
theorem firstReturn_lift_unique {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {X : Type*} [TopologicalSpace X] {D : Set X} (hDc : IsPreconnected D)
    {H Q Q' : X→ℂ}
    (hQ : ContinuousOn Q D) (hQ' : ContinuousOn Q' D)
    (hQm : MapsTo Q D (fatouComponent d c c)) (hQm' : MapsTo Q' D (fatouComponent d c c))
    (hEq : ∀ w∈D,(criticalIter d c)^[p] (Q w)=H w)
    (hEq' : ∀ w∈D,(criticalIter d c)^[p] (Q' w)=H w)
    (hAvoid : ∀ w∈D,H w≠c)
    {w₀ : X} (hw₀ : w₀∈D) (hbase : Q w₀=Q' w₀) :
    EqOn Q Q' D := by
  let A := (criticalIter d c)^[p-1]
  have hAcont : Continuous A := (show Continuous (criticalIter d c) by unfold criticalIter;fun_prop).iterate _
  obtain ⟨_,hB,_,_⟩ := criticalValue_firstReturn_prefix hd hc hp hper hmin
  have hP : (criticalIter d c)^[p]=(criticalIter d c) ∘ A := by
    rw [show p=(p-1).succ by omega,Function.iterate_succ']
  have hpow (w : X) (hw : w∈D) : (A (Q w))^d=(A (Q' w))^d := by
    have h := (hEq w hw).trans (hEq' w hw).symm
    rw [hP,Function.comp_apply,Function.comp_apply] at h
    exact add_right_cancel h
  have hne (w : X) (hw : w∈D) : A (Q' w)≠0 := by
    intro h
    apply hAvoid w hw
    have he := hEq' w hw
    rw [hP,Function.comp_apply,h,criticalIter,zero_pow (show d≠0 by omega),zero_add] at he
    exact he.symm
  have h := eq_of_npow_eq (by omega : 0<d) hDc
    (hAcont.comp_continuousOn hQ) (hAcont.comp_continuousOn hQ') hpow hne hw₀
    (congrArg A hbase)
  exact fun w hw=>hB.injOn (hQm hw) (hQm' hw) (h hw)

end GeneralMultibrot.ActualFirstReturnLifting
