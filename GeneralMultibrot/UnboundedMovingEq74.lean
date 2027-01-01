/- Physical Eq7.4: actual based-disk inclusions, from the verified true
circle displacement and the true motion QI. No arbitrary identification
of a based disk with its physical image. -/
module
public import GeneralMultibrot.UnboundedMovingPhysicalLiftInclusions
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.Slod
open GeneralMultibrot.UnboundedMovingPhysicalLiftInclusions
namespace GeneralMultibrot.UnboundedMovingEq74
set_option maxHeartbeats 1300000

/-- Same exponent on both lifts, hence actual image inclusions in the
physical punctured complex plane. -/
theorem actual_uniform_eq74 {B Q₀:ℝ}(hB:1≤B)(hQ:1≤Q₀)(m:ℕ):
    ∃ CE:ℕ,1≤CE∧∀CE':ℕ,CE≤CE' →
      ∀(M:Motion)(W:Finset ℂ)(s α α':ℂ)(P₀ P₁:ℂ→ℂ),
      ‖s‖≤1/2 → Based (W:Set ℂ)ᶜ α P₀ → Based (M.H s '' (W:Set ℂ))ᶜ α' P₁ →
      M.H s α=α' → ∀k Bδ L A₀ a:ℝ,0<k → 2≤Bδ → 1≤L*A₀ → L*A₀≤Bδ^m →
      1≤a → Q₀*L*A₀/k≤1/2 →
      (∀h,Lift P₀ P₁ (M.H s) h → ∀u:ℂ,‖u‖=1-Q₀*L*A₀/k →
        |dD (h u) 0-Real.log (1/(Q₀*L*A₀/k))|≤B) →
      MapsTo (M.H s) (P₀ '' ball 0 (1-(Bδ*a)^CE'/k)) (P₁ '' ball 0 (1-a/k))∧
      MapsTo (M.H s).symm (P₁ '' ball 0 (1-(Bδ*a)^CE'/k)) (P₀ '' ball 0 (1-a/k)):=by
  obtain ⟨K,q,hK,hq,hInc⟩:=actual_uniform_physical_lift_inclusions hB
  obtain ⟨CE,hCE,hLoss⟩:=actual_motion_loss_power hK hQ q m
  refine ⟨CE,hCE,?_⟩
  intro CE' hCE' M W s α α' P₀ P₁ hs hP₀ hP₁ hα k Bδ L A₀ a hk hBδ hLA hBudget ha hb hCirc
  have hαY:IsOpen (W:Set ℂ)ᶜ:=W.finite_toSet.isClosed.isOpen_compl
  have hβY:IsOpen (M.H s '' (W:Set ℂ))ᶜ:=((M.H s).isClosedMap _ W.finite_toSet.isClosed).isOpen_compl
  have hH:∀z,M.H s z∈(M.H s '' (W:Set ℂ))ᶜ↔z∈(W:Set ℂ)ᶜ:=by
    intro z
    constructor
    · intro hz hzW;exact hz (mem_image_of_mem _ hzW)
    · intro hz
      rintro ⟨v,hv,he⟩
      exact hz ((M.H s).injective he ▸ hv)
  obtain ⟨h,hLift⟩:=actual_based_motion_lift hP₀ hP₁ hβY (fun z hz=>(hH z).2 hz) hα
  obtain ⟨g,hG,hgh,hhg⟩:=hLift.inverse hP₀ hP₁ hαY hH hα
  obtain ⟨haP,hRaw⟩:=hLoss Bδ L A₀ a hBδ hLA hBudget ha
  have hPow:(Bδ*a)^CE≤(Bδ*a)^CE':=pow_le_pow_right₀ (by nlinarith:1≤Bδ*a) hCE'
  have hQL:1≤Q₀*L*A₀:=by rw [mul_assoc];exact le_trans hLA (le_mul_of_one_le_left (by linarith) hQ)
  obtain ⟨hf,hr⟩:=hInc M W s α α' P₀ P₁ h hs hP₀ hP₁ hα hLift k Q₀ L A₀ a ((Bδ*a)^CE') hk hQL ha (haP.trans hPow)
    (hRaw.trans hPow) hb (hCirc h hLift)
  have hsub:ball (0:ℂ) (1-(Bδ*a)^CE'/k)⊆ball 0 1:=ball_subset_ball (sub_le_self _ (by positivity))
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨h u,hf hu,hLift.eq u (hsub hu)⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hu1:=hsub hu
    have hgu:=hG.maps u hu1
    exact ⟨g u,hr _ hgu (by rw [hhg _ hu1];exact hu),hG.eq u hu1⟩

end GeneralMultibrot.UnboundedMovingEq74
