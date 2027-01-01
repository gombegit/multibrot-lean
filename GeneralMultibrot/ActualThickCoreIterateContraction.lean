/- The actual local strict inverse contraction on the true physical
thick core follows from an actual omitted source point and genuine
unramified proper polynomial pullback. -/
module
public import GeneralMultibrot.ActualThickCoreLift
public import GeneralMultibrot.ActualHyperbolicCoverArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.ActualHyperbolicCoverArea
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_thick_core_iterate_contraction {R μ:ℝ}(hR:0≤R)(hμ:0<μ):
    ∃k:ℝ,0<k∧k<1∧∀{d n:ℕ}(hd:2≤d)(c:ℂ)
      {S K:Set ℂ}(hS:IsOpen S)(hK:IsPreconnected K),
      let F:=((criticalIter d c)^[n])
      F⁻¹'S⊆S →
      (∀z∈S,deriv F z=0 → F z∉S) →
      ∀{P:ℂ→ℂ}(hP:Univ S P){p q:ℂ},p∈K → q∈K → P 0=p →
      F p∈S → F q∉S →
      ∀s:ℝ,0<s → K⊆closedBall p (R*s) →
      (∀z∈K,ball z (μ*s)⊆S) →
      lam S p≤k*‖deriv F p‖*lam S (F p):=by
  obtain ⟨k,hk0,hk1,H⟩:=actual_thick_core_omission_contraction hR hμ
  refine ⟨k,hk0,hk1,?_⟩
  intro d n hd c S K hS hK F hInv hCrit P hP p q hp hq hP0 hpF hqF s hs hKball hBall
  let U:=F⁻¹'S
  have hF:Continuous F:=return_continuous d c n
  have hU:IsOpen U:=hS.preimage hF
  have hM:=H hU hS hInv hP hK p q hp hq hpF hqF hP0 s hs hKball hBall
  have hPp:∀A:Set ℂ,IsCompact A→A⊆S→IsCompact (U∩F⁻¹'A):=by
    intro A hA hAS
    have he:U∩F⁻¹'A=F⁻¹'A:=inter_eq_right.2 (preimage_mono hAS)
    rw [he]
    exact isCompact_of_isClosed_isBounded (hA.isClosed.preimage hF)
      (iterate_preimage_bounded hd c n hA.isBounded)
  have hQ:∀z∈U,deriv F z=0→F z∈(∅:Finset ℂ):=by
    intro z hz h
    exact False.elim (hCrit z (hInv hz) h hz)
  have hQ':F p∈S\(↑(∅:Finset ℂ):Set ℂ):=by simp [hpF]
  have hReg:=actual_iterate_hyperbolic_upper hd c hU hS hPp (∅:Finset ℂ) hQ hpF hQ'
  simp only [Finset.coe_empty,sdiff_empty] at hReg
  change lam U p≤‖deriv F p‖*lam S (F p) at hReg
  exact hM.trans ((mul_le_mul_of_nonneg_left hReg hk0.le).trans_eq (by ring))

end GeneralMultibrot.ActualCircleEnergySeparation
