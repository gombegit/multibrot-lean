/- The genuine based disk and its normalized actual full-return inverse,
read in a fixed half-plane coordinate for the quantitative separation. -/
module
public import GeneralMultibrot.UnboundedActualCenterAreaStep
public import GeneralMultibrot.UnboundedCenterInjectivityMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane
namespace GeneralMultibrot.UnboundedActualBasedHalfplaneReturn
open UnboundedCuspTheory (Univ)
open UnboundedFiniteOrbitArea UnboundedCenterInjectivityMetric
open UnboundedCenterAreaSum (ii)
open UnboundedActualCenterArea
open UnboundedActualCenterAreaStep (cay_ycay_ii)
set_option maxHeartbeats 850000
variable [D : DynamicsDegree]

/-- Actual disk-to-half-plane chart of a true lifted inverse return. -/
theorem actual_based_halfplane_return {Y : Set ℂ} (hY : IsOpen Y) (hYc : IsPreconnected Y)
    {P R F : ℂ→ℂ} (hP : Univ Y P)
    (hR : DifferentiableOn ℂ R (ball 0 1))
    (hRm : MapsTo R (ball 0 1) (ball 0 1)) (hR0 : R 0=0)
    (hLift : ∀ u∈ball (0:ℂ) 1,F (P (R u))=P u) :
    let a : ℍ := ii 1
    ∃ q : ℍ→ℂ,∃ J : ℍ→ℍ,
      Cov Y q∧Hol (up J)∧q a=P 0∧J a=a ∧
      (∀ z,q z=P (ycay a z)) ∧ (∀ z,ycay a (J z)=R (ycay a z))∧
      ∀ z,F (q (J z))=q z := by
  let a : ℍ := ii 1
  let q : ℍ→ℂ := fun z=>P (ycay a z)
  have hEq : ∀ z : ℍ,UnboundedCenterGeometry.cay 1 1 z=ycay a z := by
    intro z
    rw [cay_ycay_ii (by norm_num) 1 z,one_mul]
  have hq : Cov Y q := by
    have h := actual_cusp_cov hY hYc hP (η:=1) (by simp) (y:=1) (by norm_num)
    have hff : (fun z : ℍ=>P (UnboundedCenterGeometry.cay 1 1 z))=q := funext fun z=>congrArg P (hEq z)
    rwa [hff] at h
  let J : ℍ→ℍ := fun z=>⟨cay a (R (ycay a z)),cay_im _ (mem_ball_zero_iff.1 (hRm (mem_ball_zero_iff.2 (norm_ycay_lt a z))))⟩
  have hJ : Hol (up J) := by
    apply hol_of (g:=fun w : ℂ=>cay a (R ((w-a)/(w-conj (a:ℂ)))))
    · intro z
      have h₁ := (hd_ycay a z).differentiableAt
      have h₂ := hR.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_ycay_lt a z)))
      have h₃ := diff_cay a (mem_ball_zero_iff.1 (hRm (mem_ball_zero_iff.2 (norm_ycay_lt a z))))
      exact h₃.comp (z:ℂ) (h₂.comp (z:ℂ) h₁)
    · intro z
      rfl
  have hJY : ∀ z,ycay a (J z)=R (ycay a z) := by
    intro z
    obtain ⟨w,hw⟩ := ycay_surj a (mem_ball_zero_iff.1 (hRm (mem_ball_zero_iff.2 (norm_ycay_lt a z))))
    have h : J z=w := UpperHalfPlane.ext (by change cay a (R (ycay a z))=w;rw [←hw,cay_ycay])
    rw [h,hw]
  have hJ0 : J a=a := UpperHalfPlane.ext (by change cay a (R (ycay a a))=a;rw [ycay_self,hR0,cay_zero])
  refine ⟨q,J,hq,hJ,by unfold q;rw [ycay_self],hJ0,fun z=>rfl,hJY,?_⟩
  intro z
  unfold q
  rw [hJY]
  exact hLift _ (mem_ball_zero_iff.2 (norm_ycay_lt a z))

end GeneralMultibrot.UnboundedActualBasedHalfplaneReturn
