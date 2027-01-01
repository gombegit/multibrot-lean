/-
Private general-degree Multibrot. Actual finite proper-side splicing
for the AL periodic-lift avoidance argument. Proper tails and middle
lifted paths stay in one actual universal strip; joining them retains the
prescribed ideal endpoint intervals/deck class. A low rectangular sector
supplies a real new proper tail on an allowed side, not a hypothetical
choice of physical Julia-boundary access.
-/
module
public import GeneralMultibrot.CanonicalProperIdealSlides

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open CanonicalQuadCore (S)

/-- A proper left tail from the exact specified lower ideal point to an
actual interior strip point. The entire positive-time path stays in
the checked low rectangle, whose physical image misses the designated
obstacle (belongs to D). -/
theorem actual_low_proper_tail {h a b τ x : ℝ} {X : Type*} [TopologicalSpace X]
    {p : S h→X} {D : Set X} {z : S h}
    (hx : x∈Icc a b) (hz : (z:ℂ)∈lowRect a b τ)
    (hLow : ∀ w : S h,(w:ℂ)∈lowRect a b τ→p w∈D) :
    ∃ γ : Path (x:ℂ) (z:ℂ),∀ t : I,0<t→∃ ht : γ t∈S h,p ⟨γ t,ht⟩∈D := by
  let f : I→ℂ := fun t=>(1-(t:ℝ))•(x:ℂ)+(t:ℝ)•(z:ℂ)
  let γ : Path (x:ℂ) (z:ℂ) := ⟨⟨f,by dsimp [f];fun_prop⟩,by simp [f],by simp [f]⟩
  refine ⟨γ,fun t ht=>?_⟩
  have htR : 0<(t:ℝ) := ht
  have hIm : (γ t).im=(t:ℝ)*(z:ℂ).im := by simp [γ,f,Complex.real_smul]
  have hRe : (γ t).re=(1-(t:ℝ))*x+(t:ℝ)*(z:ℂ).re := by simp [γ,f,Complex.real_smul]
  have hS : γ t∈S h := by
    refine ⟨by rw [hIm]; exact mul_pos htR z.2.1,?_⟩
    rw [hIm]
    exact (mul_le_of_le_one_left z.2.1.le t.2.2).trans_lt z.2.2
  have hL : γ t∈lowRect a b τ := by
    refine ⟨?_,⟨hS.1,?_⟩⟩
    · rw [hRe]
      exact (convex_Icc a b) hx hz.1 (one_sub_nonneg t) (nonneg t) (sub_add_cancel _ _)
    · rw [hIm]
      exact (mul_le_of_le_one_left z.2.1.le t.2.2).trans_lt hz.2.2
  exact ⟨hS,hLow ⟨γ t,hS⟩ hL⟩

/-- A finite assembled proper arc: true positive-time left tail, actual
middle connector in the strip, and true negative-end right tail.
The entire interior remains in the physical chosen avoiding domain;
the actual two prescribed ideal endpoint coordinates are retained. -/
theorem actual_proper_avoiding_splice {h e f : ℝ} {J K : Set ℝ}
    {X : Type*} [TopologicalSpace X] {p : S h→X} {D : Set X}
    {x y : ℂ} {z w : S h}
    (hx : x.re∈J ∧ x.im=e) (hy : y.re∈K ∧ y.im=f)
    (α : Path x (z:ℂ)) (μ : Path z w) (β : Path (w:ℂ) y)
    (hα : ∀ t : I,0<t→∃ ht : α t∈S h,p ⟨α t,ht⟩∈D)
    (hμ : ∀ t,p (μ t)∈D)
    (hβ : ∀ t : I,t<1→∃ ht : β t∈S h,p ⟨β t,ht⟩∈D) :
    ∃ γ : ProperIdealPath h e f J K,γ.path 0=x ∧ γ.path 1=y ∧
      ∀ t (ht : t∈Ioo (0:I) 1),p ⟨γ.path t,γ.interior t ht⟩∈D := by
  let μ' : Path (z:ℂ) (w:ℂ) := μ.map continuous_subtype_val
  let γ₀ : Path x y := (α.trans μ').trans β
  let Good : ℂ→Prop := fun q=>∃ ht : q∈S h,p ⟨q,ht⟩∈D
  have hGood : ∀ t∈Ioo (0:I) 1,Good (γ₀ t) := by
    intro t ht
    have ht0 : 0<(t:ℝ) := ht.1
    have ht1 : (t:ℝ)<1 := ht.2
    change Good (((α.trans μ').trans β) t)
    rw [Path.trans_apply]
    split_ifs with h
    · rw [Path.trans_apply]
      split_ifs with h'
      · exact hα _ (by change 0<2*(2*(t:ℝ)); linarith)
      · exact ⟨(μ _).2,hμ _⟩
    · exact hβ _ (by change 2*(t:ℝ)-1<1;linarith)
  let γ : ProperIdealPath h e f J K := ⟨γ₀.toContinuousMap,fun t ht=>(hGood t ht).choose,
    (by simpa [γ₀] using hx),(by simpa [γ₀] using hy)⟩
  exact ⟨γ,γ₀.source,γ₀.target,fun t ht=>(hGood t ht).choose_spec⟩

/-- The new genuine avoiding path lies in the same actual ideal side
class as any original properly marked lift. Both marked intervals are
fixed in the same universal strip, so no deck ambiguity is left. -/
theorem actual_proper_avoiding_same_class {h e f : ℝ} {J K : Set ℝ}
    {X : Type*} [TopologicalSpace X] {p : S h→X} {D : Set X}
    (hJ : Convex ℝ J) (hK : Convex ℝ K) (original : ProperIdealPath h e f J K)
    {x y : ℂ} {z w : S h}
    (hx : x.re∈J ∧ x.im=e) (hy : y.re∈K ∧ y.im=f)
    (α : Path x (z:ℂ)) (μ : Path z w) (β : Path (w:ℂ) y)
    (hα : ∀ t : I,0<t→∃ ht : α t∈S h,p ⟨α t,ht⟩∈D)
    (hμ : ∀ t,p (μ t)∈D)
    (hβ : ∀ t : I,t<1→∃ ht : β t∈S h,p ⟨β t,ht⟩∈D) :
    ∃ γ : ProperIdealPath h e f J K,
      (∀ t (ht : t∈Ioo (0:I) 1),p ⟨γ.path t,γ.interior t ht⟩∈D) ∧
      ∃ H : C(I × I,ℂ),
        (∀ t,H (0,t)=original.path t) ∧ (∀ t,H (1,t)=γ.path t) ∧
        (∀ s,∀ t∈Ioo (0:I) 1,H (s,t)∈S h) ∧
        (∀ s,(H (s,0)).re∈J ∧ (H (s,0)).im=e) ∧
        ∀ s,(H (s,1)).re∈K ∧ (H (s,1)).im=f := by
  obtain ⟨γ,_,_,hγ⟩ := actual_proper_avoiding_splice hx hy α μ β hα hμ hβ
  exact ⟨γ,hγ,proper_ideal_slide_homotopy hJ hK original γ⟩

end GeneralMultibrot.CanonicalFullContinuum
