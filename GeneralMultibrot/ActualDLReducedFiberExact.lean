/- Exact degree of a genuine selected complete relative inverse
component. The source fiber is bijective to the whole model
regular fiber, not merely bounded by the absolute polynomial
degree. Thus the ordinary real return degree is literally d^s. -/
module
public import GeneralMultibrot.ActualDLReducedLocalDegree
public import GeneralMultibrot.ActualDLGlobalPositivePhaseChart
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualDLReducedLocalDegree
namespace GeneralMultibrot.ActualDLReducedFiberExact
set_option maxHeartbeats 1000000

/-- Exact selected compact fiber count under the true model
relative return, valid for any old physical residue. -/
theorem actual_reduced_full_inverse_fiber_eq {d p s:ℕ}(hd:2≤d)
    {c a:ℂ}{K P L:Set ℂ}{J:ℂ→ℂ}(hKP:K⊆P)(hJ:InjOn J P)
    (hInv:MapsTo ((criticalIter d c)^[p]) P P)
    (hConj:∀z∈P,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''K=((criticalIter d a)^[s])⁻¹'L)
    {w:ℂ}(hwP:w∈P)(hwL:J w∈L)(hwReg:J w∉criticalValueSet d a s):
    {z:ℂ|z∈K∧(criticalIter d c)^[p*s] z=w}.ncard=d^s:=by
  let F:=(criticalIter d c)^[p]
  let g:=criticalIter d a
  let C:Set ℂ:={z|z∈K∧(criticalIter d c)^[p*s] z=w}
  let D:Set ℂ:={z|g^[s] z=J w}
  have hF(j:ℕ)(z:ℂ)(hz:z∈P):J (F^[j] z)=g^[j] (J z):=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw[iterate_succ_apply',iterate_succ_apply',hConj _ ((hInv.iterate j) hz),ih]
  have hCP:C⊆P:=fun z hz=>hKP hz.1
  have hEq:J ''C=D:=by
    apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change g^[s] (J z)=J w
      rw[←hF s z (hCP hz),←iterate_mul]
      exact congrArg J hz.2
    · intro v hv
      have hvL:g^[s] v∈L:=by change g^[s] v=J w at hv;rw[hv];exact hwL
      obtain ⟨z,hzK,he⟩:=hImg.symm ▸ (show v∈g^[s] ⁻¹'L from hvL)
      have hzP:=hKP hzK
      have hret:F^[s] z=w:=hJ ((hInv.iterate s) hzP) hwP (by rw[hF s z hzP,he];exact hv)
      refine ⟨z,⟨hzK,?_⟩,he⟩
      rw[iterate_mul];exact hret
  calc
    C.ncard=(J ''C).ncard:=((hJ.mono hCP).ncard_image).symm
    _=D.ncard:=congrArg Set.ncard hEq
    _=d^s:=by change Nat.card {z:ℂ//g^[s] z=J w}=d^s;exact iterate_fiber_natCard (by omega) a s (J w) hwReg

end GeneralMultibrot.ActualDLReducedFiberExact
