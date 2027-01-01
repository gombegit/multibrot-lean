/- Reconstructed genuine finite pseudo-return covering from the actual
unicritical step and an ambient homeomorphism. Recheck required. -/
module
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.FatouComponentCover
public import NoWanderingDomains.QC.Defs.Analytic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Covering.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualPrimitivePseudoRegularCover
set_option maxHeartbeats 3200000

def actualPseudoValues (F:ℂ→ℂ)(n:ℕ):Set ℂ:= (fun i:ℕ=>F^[i] 0) '' Icc 1 n

theorem actual_pseudo_iterate_proper {d:ℕ}(hd:0<d)(c:ℂ)(φ:ℂ≃ₜℂ)(n:ℕ):
    IsProperMap ((criticalIter d c∘φ)^[n]) := by
  have hP:IsProperMap (criticalIter d c):=by
    have h:0<(X^d+C c:ℂ[X]).degree:=by
      rw[degree_X_pow_add_C hd c];exact_mod_cast hd
    have he:criticalIter d c=(X^d+C c:ℂ[X]).eval:=by funext z;simp[criticalIter]
    rw[he];exact Polynomial.isProperMap_eval _ h
  induction n with
  |zero=>simpa only[iterate_zero] using (isProperMap_id (X:=ℂ))
  |succ n ih=>rw[iterate_succ'];exact (hP.comp φ.isProperMap).comp ih

theorem actual_pseudo_proper_for_parts {d:ℕ}(hd:2≤d)(c:ℂ)(φ:ℂ≃ₜℂ):
    IsProperMap (criticalIter d c∘φ):=by
  simpa only[iterate_one] using actual_pseudo_iterate_proper (by omega:0<d) c φ 1

theorem actual_pseudo_open_for_parts {d:ℕ}(hd:2≤d)(c:ℂ)(φ:ℂ≃ₜℂ):
    IsOpenMap (criticalIter d c∘φ):=(criticalIter_isOpenMap hd c).comp φ.isOpenMap

theorem actual_pseudo_iterate_open_for_parts {d:ℕ}(hd:2≤d)(c:ℂ)(φ:ℂ≃ₜℂ)(n:ℕ):
    IsOpenMap ((criticalIter d c∘φ)^[n]):=by
  induction n with
  |zero=>
    rw[iterate_zero]
    intro U hU
    simpa using hU
  |succ n ih=>rw[iterate_succ'];exact (actual_pseudo_open_for_parts hd c φ).comp ih

theorem actual_pseudo_noncritical_fiber_card {d:ℕ}(hd:0<d)(c:ℂ)(φ:ℂ≃ₜℂ){w:ℂ}(hw:w≠c):
    Nat.card {z:ℂ//(criticalIter d c∘φ) z=w}=d:=by
  let e:{z:ℂ//(criticalIter d c∘φ) z=w}≃{z:ℂ//criticalIter d c z=w}:=
    {toFun:=fun z=>⟨φ z,z.2⟩
     invFun:=fun z=>⟨φ.symm z,by change criticalIter d c (φ (φ.symm z))=w;rw[φ.apply_symm_apply];exact z.2⟩
     left_inv:=fun z=>Subtype.ext (φ.symm_apply_apply _)
     right_inv:=fun z=>Subtype.ext (φ.apply_symm_apply _)}
  exact (Nat.card_congr e).trans (criticalIter_fiber_natCard d hd c w hw)

theorem actual_pseudo_step_local {d:ℕ}(hd:0<d)(c:ℂ)(φ:ℂ≃ₜℂ)(hφ0:φ 0=0):
    IsLocalHomeomorphOn (criticalIter d c∘φ) ({0}ᶜ:Set ℂ):=by
  refine (criticalIter_isCoveringMapOn d hd c).isLocalHomeomorphOn.comp
    φ.isLocalHomeomorph.isLocalHomeomorphOn ?_
  intro z hz
  change criticalIter d c (φ z)≠c
  intro he
  have hzero:φ z=0:=by
    change (φ z)^d+c=c at he
    have h:(φ z)^d=0:=by linear_combination he
    by_contra hn
    exact pow_ne_zero d hn h
  exact hz (φ.injective (hzero.trans hφ0.symm))

theorem actual_pseudo_local_injective_for_parts {d:ℕ}(hd:2≤d)(c:ℂ)(φ:ℂ≃ₜℂ)
    (hφ0:φ 0=0){z:ℂ}(hz:z≠0):
    ∃U:Set ℂ,IsOpen U∧z∈U∧InjOn (criticalIter d c∘φ) U:=by
  obtain ⟨e,he,heq⟩:=actual_pseudo_step_local (by omega:0<d) c φ hφ0 z hz
  exact ⟨e.source,e.open_source,he,heq.symm ▸ e.injOn⟩

theorem actual_pseudo_iterate_local {d:ℕ}(hd:0<d)(c:ℂ)(φ:ℂ≃ₜℂ)(hφ0:φ 0=0)(n:ℕ):
    let F:=criticalIter d c∘φ
    IsLocalHomeomorphOn (F^[n]) {z:ℂ|∀i<n,F^[i] z≠0}:=by
  let F:=criticalIter d c∘φ
  induction n with
  |zero=>simp only[iterate_zero];exact (Homeomorph.refl ℂ).isLocalHomeomorph.isLocalHomeomorphOn
  |succ n ih=>
    change IsLocalHomeomorphOn (F^[n+1]) {z:ℂ|∀i<n+1,F^[i] z≠0}
    change IsLocalHomeomorphOn (F^[n]) {z:ℂ|∀i<n,F^[i] z≠0} at ih
    rw[iterate_succ']
    refine (actual_pseudo_step_local hd c φ hφ0).comp (ih.mono ?_) ?_
    · exact fun z hz i hi=>hz i (by omega)
    · exact fun z hz=>hz n (by omega)

theorem actual_pseudo_regular_cover {d:ℕ}(hd:0<d){c:ℂ}{φ:ℂ≃ₜℂ}
    {β:NoWanderingDomains.BeltramiCoeff}(_hφQC:NoWanderingDomains.IsQCAnalytic φ β)
    (hφ0:φ 0=0)(n:ℕ):
    let F:=criticalIter d c∘φ
    IsCoveringMapOn (F^[n]) (actualPseudoValues F n)ᶜ:=by
  let F:=criticalIter d c∘φ
  have hProper:=actual_pseudo_iterate_proper hd c φ n
  have hLocal:IsLocalHomeomorphOn (F^[n]) ((F^[n])⁻¹'(actualPseudoValues F n)ᶜ):=
    (actual_pseudo_iterate_local hd c φ hφ0 n).mono (by
      intro z hz i hi he
      apply hz
      refine ⟨n-i,⟨by omega,by omega⟩,?_⟩
      change F^[i] z=0 at he
      change F^[n-i] 0=F^[n] z
      rw[←he,←iterate_add_apply,Nat.sub_add_cancel hi.le])
  refine hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ hLocal
  intro y hy
  have hc:=hProper.isCompact_preimage (isCompact_singleton (x:=y))
  refine hc.finite (IsDiscrete.of_openPartialHomeomorph (F^[n]) subset_rfl (fun z hz=>?_))
  obtain ⟨e,he,heq⟩:=hLocal z (by rwa[mem_preimage,show F^[n] z=y from hz])
  exact ⟨e,he,heq.symm⟩

end GeneralMultibrot.ActualPrimitivePseudoRegularCover
