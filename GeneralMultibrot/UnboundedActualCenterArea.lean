/-
Private GeneralMultibrot research development.
Actual physical center length-square sum transferred through genuine
universal half-plane covers. Different based cusp covers are compared
by their actual lifted deck isometries. The area estimate uses the
physical distinct basin images and the checked puncture Gauss–Bonnet.
-/
module
public import GeneralMultibrot.UnboundedCenterAreaDegree
public import GeneralMultibrot.UnboundedActualCuspReturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
namespace GeneralMultibrot.UnboundedActualCenterArea
open UnboundedCuspTheory (Univ)
open UnboundedActualCuspReturn UnboundedActualCuspPeriod
open UnboundedActualCuspCorrection UnboundedActualArmCusp
open UnboundedCenterGeometry (cay)
open UnboundedCenterAreaDegree UnboundedCenterAreaSum UnboundedCenterAreaPiece
open UnboundedFiniteOrbitArea hiding cay
open Function.Periodic (qParam)
set_option maxHeartbeats 1600000
local instance : DynamicsDegree := ⟨2,by decide⟩

/-- Genuine half-plane to based disk homeomorphism; its inverse is
the actual normalized cusp coordinate. -/
noncomputable def cuspHomeomorph {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) :
    ℍ ≃ₜ ball (0:ℂ) 1 where
  toFun z:=⟨cay η y z,cay_mem hη hy z.im_pos⟩
  invFun u:=⟨uncay η y u,uncay_mem hη hy u.2⟩
  left_inv z:=UpperHalfPlane.ext (uncay_cay hη hy z.im_pos)
  right_inv u:=Subtype.ext (cay_uncay hη hy u.2)
  continuous_toFun:=Continuous.subtype_mk
    ((cay_diff (η:=η) hy).continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z=>z.im_pos)) _
  continuous_invFun:=UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    ((uncay_diff (y:=y) hη).continuousOn.comp_continuous continuous_subtype_val (fun z=>z.2))

/-- An actual based universal disk cover, read in its actual selected
half-plane cusp coordinate, is a genuine universal half-plane cover. -/
theorem actual_cusp_cov {X : Set ℂ} (hX : IsOpen X) (hXc : IsPreconnected X)
    {P : ℂ→ℂ} (hP : Univ X P) {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) :
    Cov X (fun z : ℍ=>P (cay η y z)) := by
  have hDiff : DifferentiableOn ℂ (fun z=>P (cay η y z)) U :=
    hP.diff.comp (cay_diff hy) (cay_mem hη hy)
  refine ⟨hol_of (g := fun z=>P (cay η y z))
    (fun z=>hDiff.differentiableAt (U_open.mem_nhds z.im_pos)) (fun _=>rfl),?_,
    fun z=>hP.maps (cay_mem hη hy z.im_pos),?_⟩
  · exact (hP.toCov hX).cover.comp_homeomorph (cuspHomeomorph hη hy)
  · intro w hw
    obtain ⟨u,hu,he⟩ := hP.surj hX hXc w hw
    exact ⟨⟨uncay η y u,uncay_mem hη hy hu⟩,by
      change P (cay η y (uncay η y u))=w
      rwa [cay_uncay hη hy hu]⟩

/-- The lifted physical arm on the entire half-plane. -/
def L (τ : ℂ→ℂ) (hτim : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im) (z : ℍ) : ℍ :=
  ⟨φ τ z,φ_mem hτim z.im_pos⟩
lemma L_hol {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ (ball 0 1))
    (hτim : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im) : Hol (up (L τ hτim)) :=
  hol_of (g := φ τ) (fun z=>(φ_diff hτ).differentiableAt (U_open.mem_nhds z.im_pos)) (fun _=>rfl)

lemma actual_whole_arm_identity {P Q F τ : ℂ→ℂ} {η : ℂ} {y : ℝ}
    (hτim : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im)
    (hQ : ∀ z∈U,P (cay η y z)=Q (Complex.exp (K*z)))
    (hF : ∀ t∈ball (0:ℂ) 1,Q (t*Complex.exp (K*τ t))=F t) :
    ∀ z∈U,P (cay η y (φ τ z))=F (qParam 1 z) := by
  intro z hz
  rw [hQ _ (φ_mem hτim hz)]
  unfold φ
  rw [mul_add,Complex.exp_add,show Complex.exp (K*z)=qParam 1 z by unfold qParam;norm_num,
    hF _ (mem_ball_zero_iff.2 (Function.Periodic.norm_qParam_lt_one one_pos hz))]

/-- Actual finite physical arm-square sum, from actual based covers,
distinct physical basin embeddings and their lifted cusp charts. -/
theorem actual_based_center_area {d : ℕ} (hd : 2≤d) {S : Finset ℂ} {n : ℕ}
    (hS : S.card=n) (hn : 2≤n)
    (hX : IsOpen ((S:Set ℂ)ᶜ)) (hXc : IsPreconnected ((S:Set ℂ)ᶜ))
    {P F τ : ℕ→ℂ→ℂ} {η : ℕ→ℂ} {y : ℕ→ℝ}
    (hP : ∀ i,Univ ((S:Set ℂ)ᶜ) (P i))
    (hη : ∀ i,‖η i‖=1) (hy : ∀ i,0<y i)
    (hτ : ∀ i,DifferentiableOn ℂ (τ i) (ball 0 1))
    (hτim : ∀ i t,t∈ball (0:ℂ) 1→0≤(τ i t).im)
    (hWhole : ∀ i,∀ z∈U,P i (cay (η i) (y i) (φ (τ i) z))=F i (qParam 1 z))
    (hF : ∀ i,InjOn (F i) (ball 0 1))
    (hdis : ∀ i<n,∀ i'<n,i≠i'→Disjoint (F i '' ball 0 1) (F i' '' ball 0 1))
    (J : ℕ) :
    ∑ i∈Finset.range n,∑ j∈Finset.range J,
      dist (L (τ i) (hτim i) (ii (s₀/(d:ℝ)^j)))
        (L (τ i) (hτim i) (ii (s₀/(d:ℝ)^(j+1))))^2
      ≤ ((d-1:ℕ):ℝ)^2*(16*π*pieceConstant)*n := by
  let q := fun i (z : ℍ)=>P i (cay (η i) (y i) z)
  have hq : ∀ i,Cov ((S:Set ℂ)ᶜ) (q i) := fun i=>actual_cusp_cov hX hXc (hP i) (hη i) (hy i)
  have hh : ∀ i : ℕ,∃ g : ℍ→ℍ,Hol (up g) ∧ (∀ z,q 0 (g z)=q i z) ∧
      ∀ z w,dist (g z) (g w)=dist z w := by
    intro i
    let a := ii 1
    obtain ⟨b,hb⟩ := (hq 0).surj (q i a) ((hq i).maps a)
    obtain ⟨g,k,hg,hk,hgq,_,_,_,_,hgdist,_⟩ := (hq i).exists_iso (hq 0) hb
    exact ⟨g,hg,hgq,hgdist⟩
  choose g hg hgq hgd using hh
  let M := fun i=>g i ∘ L (τ i) (hτim i)
  have hM : ∀ i,Hol (up (M i)) := fun i=>(hg i).up_comp (L_hol (hτ i) (hτim i))
  have hEq : ∀ i,∀ z : ℍ,q 0 (M i z)=F i (ee z) := by
    intro i z
    change q 0 (g i (L (τ i) (hτim i) z))=F i (ee z)
    rw [hgq]
    change P i (cay (η i) (y i) (φ (τ i) z))=F i (ee z)
    rw [hWhole i z z.im_pos,ee_eq]
  have hArea := actual_center_area_sum hd S n hS hn (q 0) (hq 0) F M hM hEq hF hdis J
  simpa only [M,Function.comp_apply,hgd] using hArea

end GeneralMultibrot.UnboundedActualCenterArea
