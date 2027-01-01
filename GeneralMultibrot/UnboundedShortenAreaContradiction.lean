/- Degree-neutral core of Lemma 9.4: the length of at least one
lifted path is controlled by the shared hyperbolic area budget.
The agreement and overlap hypotheses state the exact physical
phase-marking assertions, rather than hiding them as an area lemma. -/
module
public import GeneralMultibrot.UnboundedShortenPacking
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real UpperHalfPlane ENNReal
namespace GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.ElementarySchottkyConsequences
variable [D:DynamicsDegree]
set_option maxHeartbeats 1600000
set_option linter.concreteInstances false

/-- Uniform count from actual hyperbolic area and actual covers.
The only phase-specific conditions are equality of lifted points
and bounded multiplicity of their endpoint collars. -/
theorem area_shortening_core :
    ∃ C₁:ℝ,0<C₁ ∧ ∀ S:Finset ℂ,2≤S.card→
      ∀ P:ℕ→ℍ→ℂ,(∀ i,Cov ((S:Set ℂ)ᶜ) (P i))→
      ∀ J:ℕ→ℍ→ℍ,∀ c:ℕ→unitInterval→ℍ,∀ K:ℝ,1≤K→
      (∀ i<S.card,Hol (up (J i)))→
      (∀ i<S.card,∀ z,dh (up (J i)) z≠0)→
      (∀ i<S.card,Continuous (c i))→
      (∀ i<S.card,eVariationOn (c i) univ≤ENNReal.ofReal (2*K))→
      (∀ i<S.card,∀ z z',P i (J i z)=P i (J i z')→
        ∃ g:ℍ→ℍ,g z=z' ∧ (∀ w,P i (J i (g w))=P i (J i w)) ∧
          ∀ v w,dist (g v) (g w)=dist v w)→
      (∀ i<S.card,∀ j<S.card,∀ z z',
        (∃ t,dist z (c i t)<1)→(∃ t,dist z' (c j t)<1)→
        P i (J i z)=P j (J j z')→P i=P j ∧ J i z=J j z')→
      ∀ M:ℕ,
      (let L:=2+√(C₁*(M+1)*(2*π))*√K
       (∀ i<S.card,L≤dist (J i (c i 0)) (J i (c i 1)))→
       ∀ x:ℍ,∀ T⊆Finset.range S.card,
       (∀ i∈T,dist x (J i (c i 1))<L)→
       (∀ i∈T,∀ j∈T,P i=P j)→T.card≤M)→
      ∃ i<S.card,dist (J i (c i 0)) (J i (c i 1))<
        2+√(C₁*(M+1)*(2*π))*√K := by
  obtain ⟨C₁,hC₁,hOne⟩:=one_index schottky
  refine ⟨C₁,hC₁,?_⟩
  intro S hS P hP J c K hK hJ hJ' hc hv hDeck hAgree M hOverlap
  let n:=S.card
  let Q:ℝ:=C₁*(M+1)*(2*π)
  have hQ:0<Q:=by positivity
  let L:=2+√Q*√K
  have hL:2≤L:=by dsimp [L];linarith [mul_nonneg (Real.sqrt_nonneg Q) (Real.sqrt_nonneg K)]
  by_contra! hFar
  have hhFar:∀ i<n,L≤dist (J i (c i 0)) (J i (c i 1)):=hFar
  have hU:∀ i<n,∃ U:Set ℍ,MeasurableSet U∧U⊆ball (J i (c i 1)) L ∧
      (∀ x∈U,∃ z,J i z=x∧∃ t,dist z (c i t)<1)∧
      ENNReal.ofReal ((L-1)^2)≤ENNReal.ofReal (C₁*K)*volume U:=by
    intro i hi
    exact hOne (J i) (P i ∘ J i) (c i) K L (hJ i hi) (hJ' i hi) (hc i hi) hK (hv i hi)
      (fun z z' h=>congrArg (P i) h) (hDeck i hi)
      (fun z z' hz hz' h=>(hAgree i hi i hi z z' hz hz' h).2) (by linarith) (hhFar i hi)
  choose! U hUM hUsub hUimg hUvol using hU
  have hsum:=sum_areas GeneralMultibrot.UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hS
    (n:=n) P hP U hUM
    (fun i hi j hj x hx y hy hxy=>by
      obtain ⟨z,rfl,hz⟩:=hUimg i hi x hx
      obtain ⟨z',rfl,hz'⟩:=hUimg j hj y hy
      exact hAgree i hi j hj z z' hz hz' hxy)
    (M:=M) (fun x T hT hXT hEq=>hOverlap hhFar x T hT
      (fun i hi=>mem_ball.1 (hUsub i (Finset.mem_range.1 (hT hi)) (hXT i hi))) hEq)
  have h1:∑ i∈Finset.range n,ENNReal.ofReal ((L-1)^2)≤
      ENNReal.ofReal (C₁*K)*∑ i∈Finset.range n,volume (U i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi=>hUvol i (Finset.mem_range.1 hi)
  have hn1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have hn0:0<(n:ℝ):=by linarith
  have h2:=h1.trans (mul_le_mul_right hsum _)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3:(L-1)^2≤Q*K:=by
    have h4:C₁*K*(M*(2*π*((S.card:ℕ)-1)))≤(n:ℝ)*(Q*K):=by
      dsimp [n,Q]
      have h5:0≤C₁*K*(2*π):=by positivity
      have h6:(M:ℝ)*((S.card:ℕ)-1)≤(M+1)*(S.card:ℕ):=by nlinarith [Nat.cast_nonneg (α:=ℝ) M]
      nlinarith
    exact le_of_mul_le_mul_left (h2.trans h4) hn0
  have h4:Q*K<(L-1)^2:=by
    dsimp [L]
    rw [←Real.sqrt_mul hQ.le K]
    nlinarith [Real.sq_sqrt (show 0≤Q*K by positivity),Real.sqrt_nonneg (Q*K)]
  exact not_lt_of_ge h3 h4
end GeneralMultibrot.UnboundedShorten
