/- Actual positive finite orbit prefix and its simultaneous
finite-horizon inverse punctures. Generating E by true iterates
of one path avoiding precisely these inverse punctures gives the
literal forward equality; no erroneous forward invariance of the
whole orbit complement. -/
module
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
public import GeneralMultibrot.ActualB13LandedPathClassCore
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Function Topology Metric Polynomial
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

def finitePostcritical (d:ℕ)(c:ℂ)(N:ℕ):Set ℂ:=
  criticalOrbit d c '' Icc (1:ℕ) N

def horizonPunctures (d:ℕ)(c:ℂ)(N:ℕ):Set ℂ:=
  ⋃i:Fin N,((criticalIter d c)^[i.val]) ⁻¹' finitePostcritical d c N

theorem finitePostcritical_finite (d:ℕ)(c:ℂ)(N:ℕ):
    (finitePostcritical d c N).Finite:=(finite_Icc _ _).image _

theorem finitePostcritical_subset_positive (d:ℕ)(c:ℂ)(N:ℕ):
    finitePostcritical d c N⊆positivePostcritical d c:=by
  rintro _ ⟨k,hk,rfl⟩
  refine ⟨k-1,?_⟩
  have hk':1≤k:=hk.1
  simp only[criticalOrbit,show k-1+1=k by omega]

/-- Direct polynomial fiber finiteness, from the true f^m and
surjectivity. Avoids importing a later capture construction. -/
theorem actual_iterate_finite_fiber_for_paths {d:ℕ}(hd:2≤d)(c q:ℂ)(m:ℕ):
    (((criticalIter d c)^[m]) ⁻¹' {q}).Finite:=by
  let P:=iteratedPolynomial d c m-C q
  have hP:P≠0:=by
    obtain ⟨z,hz⟩:=((criticalIter_surjective d (by omega:0<d) c).iterate m) (q+1)
    intro he
    have he':P.eval z=1:=by simp[P,iteratedPolynomial_eval,hz]
    simp only[he,eval_zero] at he'
    norm_num at he'
  apply (Polynomial.finite_setOfPred_isRoot hP).subset
  intro z hz
  change P.eval z=0
  simp[P,iteratedPolynomial_eval,show (criticalIter d c)^[m] z=q from hz]

theorem horizonPunctures_finite {d:ℕ}(hd:2≤d)(c:ℂ)(N:ℕ):
    (horizonPunctures d c N).Finite:=by
  classical
  exact finite_iUnion fun i:Fin N=>
    (finitePostcritical_finite d c N).preimage' (fun b _=>actual_iterate_finite_fiber_for_paths hd c b i.val)

theorem horizonPunctures_iff {d N:ℕ}{c z:ℂ}:
    z∉horizonPunctures d c N↔∀i<N,(criticalIter d c)^[i] z∉finitePostcritical d c N:=by
  constructor
  · intro h i hi e
    exact h (mem_iUnion.2 ⟨⟨i,hi⟩,e⟩)
  · intro h e
    obtain ⟨i,hi⟩:=mem_iUnion.1 e
    exact h i.val i.isLt hi

theorem actual_preperiodic_avoids_finite_horizon {d N:ℕ}{c x:ℂ}
    (hc:c∈RepellingInfinite d){m n:ℕ}(hn:0<n)
    (hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=(criticalIter d c)^[m] x):
    x∉horizonPunctures d c N:=by
  refine horizonPunctures_iff.2 (fun i hi h=>?_)
  exact actual_preperiodic_forward_avoids_postcritical hc hn hper i (finitePostcritical_subset_positive d c N h)

theorem horizonPunctures_subset_filled {d N:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d):horizonPunctures d c N⊆filledJuliaSet d c:=by
  intro z hz
  obtain ⟨i,hi⟩:=mem_iUnion.1 hz
  have hK:(criticalIter d c)^[i.val] z∈filledJuliaSet d c:=
    actual_positive_postcritical_in_filled hd hc (finitePostcritical_subset_positive d c N hi)
  have hBack(m:ℕ):∀w:ℂ,(criticalIter d c)^[m] w∈filledJuliaSet d c→w∈filledJuliaSet d c:=by
    induction m with
    | zero=>intro w hw;exact hw
    | succ m ih=>
      intro w hw
      rw[iterate_succ_apply'] at hw
      have he:(criticalIter d c)^[m] w∈(criticalIter d c)⁻¹'filledJuliaSet d c:=hw
      rw[preimage_filledJuliaSet hd c] at he
      exact ih _ he
  exact hBack _ _ hK

/-- E numbered from one, with all genuine forward lands and
the exact same chosen base path. Its start is the true image of
the original high access point, not a newly chosen exterior ray. -/
def forwardAccess (d:ℕ)(c:ℂ)(γ:ℝ→ℂ)(k:ℕ):ℝ→ℂ:=
  (criticalIter d c)^[k-1]∘γ

theorem actual_forward_access_family {d N:ℕ}{c a:ℂ}{γ:ℝ→ℂ}
    (hγ:ContinuousOn γ I₁)(hAvoid:MapsTo γ I₀ (horizonPunctures d c N)ᶜ)
    (h0:γ 0=a)(h1:γ 1=criticalOrbit d c 1):
    (∀k∈Icc (1:ℕ) N,
      LandedPath (finitePostcritical d c N)ᶜ
        ((criticalIter d c)^[k-1] a) (criticalOrbit d c k) (forwardAccess d c γ k))∧
    (∀k,1≤k→k<N→
      forwardAccess d c γ (k+1)=criticalIter d c∘forwardAccess d c γ k)∧
    ∀k,1≤k→k<N→Lnd (finitePostcritical d c N)ᶜ
      (criticalIter d c∘forwardAccess d c γ k) (forwardAccess d c γ (k+1)):=by
  have hf:Continuous (criticalIter d c):=continuous_id.pow d |>.add continuous_const
  have hPath(k:ℕ)(hk:k∈Icc (1:ℕ) N):
      LandedPath (finitePostcritical d c N)ᶜ
        ((criticalIter d c)^[k-1] a) (criticalOrbit d c k) (forwardAccess d c γ k):=by
    have hk1:1≤k:=hk.1
    have hkN:k≤N:=hk.2
    refine ⟨(hf.iterate _).continuousOn.comp hγ (mapsTo_univ _ _),?_,?_,?_⟩
    · intro t ht
      exact horizonPunctures_iff.1 (hAvoid ht) (k-1) (by omega)
    · simp[forwardAccess,h0]
    · change (criticalIter d c)^[k-1] (γ 1)=criticalOrbit d c k
      rw[h1]
      simp only[criticalOrbit,←iterate_add_apply,show k-1+1=k by omega]
  have hStep(k:ℕ)(hk:1≤k)(hkN:k<N):
      forwardAccess d c γ (k+1)=criticalIter d c∘forwardAccess d c γ k:=by
    funext t
    simp only[forwardAccess,Function.comp_apply,Nat.add_sub_cancel]
    calc
      (criticalIter d c)^[k] (γ t)=(criticalIter d c)^[(k-1).succ] (γ t):=by rw[show (k-1).succ=k by omega]
      _=criticalIter d c ((criticalIter d c)^[k-1] (γ t)):=iterate_succ_apply' _ _ _
  refine ⟨hPath,hStep,?_⟩
  intro k hk hkN
  rw[←hStep k hk hkN]
  exact Lnd.refl (hPath (k+1) ⟨by omega,by omega⟩).1 (hPath (k+1) ⟨by omega,by omega⟩).2.1

end GeneralMultibrot.ActualNormalizedFilledEnd
