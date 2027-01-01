/-
Private GeneralMultibrot research development.
Actual arm entry and one-step hyperbolic metric estimate for the
source Data model, with genuine degree-d return rescaling and true
half-plane distances (the quantities bounded by the actual area sum).
-/
module
public import GeneralMultibrot.UnboundedActualCenterArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane
namespace GeneralMultibrot.UnboundedActualCenterAreaStep
open UnboundedActualCenterArea UnboundedCenterAreaDegree UnboundedCenterAreaSum
open UnboundedActualArmCusp UnboundedActualCuspPeriod UnboundedActualCuspReturn
open UnboundedCenterGeometry (cay)
open UnboundedCenterPick (E)
open UnboundedFiniteOrbitArea hiding cay
set_option maxHeartbeats 1200000
local instance : DynamicsDegree := ⟨2,by decide⟩

lemma cay_ycay_ii {y : ℝ} (hy : 0<y) (η : ℂ) (z : ℍ) :
    cay η y z=η*ycay (ii y) z := by
  rw [cay,ycay,coe_ii hy]
  congr 1
  rw [show conj (Complex.I*(y:ℂ))= -(Complex.I*(y:ℂ)) by simp,sub_neg_eq_add]

lemma E_ycay (a z : ℍ) : E (ycay a z)=Real.exp (dist z a) := by
  rw [E, norm_ycay, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (dist z a / 2)
  have h1 : Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2) = Real.exp (-(dist z a / 2)) := Real.cosh_sub_sinh _
  have h2 : Real.cosh (dist z a / 2) + Real.sinh (dist z a / 2) = Real.exp (dist z a / 2) := Real.cosh_add_sinh _
  have h3 : (1 + Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2)) / (1 - Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2)) =
      (Real.cosh (dist z a / 2) + Real.sinh (dist z a / 2)) / (Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2)) := by
    have : Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2) ≠ 0 := by rw [h1]; exact (Real.exp_pos _).ne'
    have h4 : 1 - Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2) ≠ 0 := by
      rw [one_sub_div hc.ne']; exact div_ne_zero this hc.ne'
    field_simp
  rw [h3,h1,h2,←Real.exp_sub];congr 1;ring

def pt (η : ℂ) (y : ℝ) (τ : ℂ→ℂ) (s : ℝ) : ℂ :=
  cay η y (Complex.I*s+τ (tReal s))
lemma pt_eq_L {η : ℂ} {y : ℝ} {τ : ℂ→ℂ}
    (hτ : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im) {s : ℝ} (hs : 0<s) :
    pt η y τ s=cay η y (L τ hτ (ii s):ℂ) := by
  change cay η y (Complex.I*s+τ (tReal s))=cay η y (φ τ ((ii s):ℂ))
  rw [coe_ii hs,φ_imag]

lemma E_pt {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) {τ : ℂ→ℂ}
    (hτ : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im) {s : ℝ} (hs : 0<s) :
    E (pt η y τ s)=Real.exp (dist (L τ hτ (ii s)) (ii y)) := by
  rw [pt_eq_L hτ hs,cay_ycay_ii hy,←E_ycay (a:=ii y)]
  unfold E
  rw [norm_mul,hη,one_mul]

def ell {d : ℕ} (τ : ℂ→ℂ) (hτim : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im) (j : ℕ) : ℝ :=
  dist (L τ hτim (ii (s₀/(d:ℝ)^j))) (L τ hτim (ii (s₀/(d:ℝ)^(j+1))))

lemma tReal_s₀ : tReal s₀=1/2 := by
  have h : 2*Real.pi*s₀=Real.log 2 := by unfold s₀;field_simp
  unfold tReal
  rw [h,←Complex.ofReal_exp,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

/-- True full return on one lifted arm yields the exact source step
inequality with ℓ the distance of the actual half-plane lift at the
two prescribed d-adic internal times. -/
theorem actual_arm_step {d : ℕ} (hd : 2≤d) {R τ : ℂ→ℂ} {η : ℂ} {y : ℝ}
    (hη : ‖η‖=1) (hy : 0<y) (hτ : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im)
    (hR : ∀ s : ℝ,0<s→R (pt η y τ s)=pt η y τ (s/d)) :
    ‖pt η y τ s₀‖<1 ∧
    (∀ j : ℕ,E ((R^[j]) (pt η y τ s₀))≤
      E ((R^[j+1]) (pt η y τ s₀))*Real.exp (ell (d:=d) τ hτ j)) ∧
    pt η y τ s₀*(Complex.I*s₀+τ (1/2)+Complex.I*y)=
      η*(Complex.I*s₀+τ (1/2)-Complex.I*y) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have h₀ : 0<s₀ := s₀_pos
  have hIter : ∀ j : ℕ,(R^[j]) (pt η y τ s₀)=pt η y τ (s₀/(d:ℝ)^j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,hR _ (by positivity),pow_succ,div_div]
  have hPoint : ‖pt η y τ s₀‖<1 := by
    rw [pt_eq_L hτ h₀]
    exact mem_ball_zero_iff.1 (cay_mem hη hy (L τ hτ (ii s₀)).im_pos)
  refine ⟨hPoint,?_,?_⟩
  · intro j
    rw [hIter,hIter,E_pt hη hy hτ (by positivity),E_pt hη hy hτ (by positivity),ell,←Real.exp_add,Real.exp_le_exp]
    linarith [dist_triangle (L τ hτ (ii (s₀/(d:ℝ)^j))) (L τ hτ (ii (s₀/(d:ℝ)^(j+1)))) (ii y)]
  · unfold pt cay
    rw [tReal_s₀]
    have hden : Complex.I*(s₀:ℂ)+τ (1/2)+Complex.I*y≠0 := by
      intro he
      have hh := congrArg Complex.im he
      have hτ1 := hτ (1/2) (by norm_num [mem_ball_zero_iff])
      simp [Complex.mul_im,Complex.add_im] at hh
      linarith
    field_simp [hden]

end GeneralMultibrot.UnboundedActualCenterAreaStep
