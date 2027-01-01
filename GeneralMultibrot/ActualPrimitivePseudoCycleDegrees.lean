/- The actual critical-start and regular-suffix finite confined
degrees around a concrete primitive corrected cycle. -/
module
public import GeneralMultibrot.ActualPrimitiveConfinedDegrees
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveConfinedDegrees
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoCoreParts GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoCycleDegrees
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3800000

theorem actual_identity_confined_degree {K:Set ℂ}(hK:IsCompact K):
    Nonempty (LocalDegree id K K ∅ 1):=by
  obtain ⟨W,hWo,hKW,_,hWc⟩:=exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  refine ⟨⟨W,W,hWo,hWc.isBounded.subset subset_closure,hWo,hKW,hKW,inter_subset_right,?_⟩⟩
  intro y hy
  have he:{z:ℂ|z∈W∧id z=y}={y}:=by ext z;simp only[mem_setOf_eq,id_eq,mem_singleton_iff];exact ⟨And.right,fun he=>⟨he.symm▸hy.1,he⟩⟩
  rw[he,ncard_singleton]

theorem actual_pseudo_values_zero(F:ℂ→ℂ):actualPseudoValues F 0=∅:=by
  unfold actualPseudoValues
  have he:Icc (1:ℕ) 0=∅:=by
    ext n
    constructor
    · intro hn
      have hFalse:False:=by have h1:=hn.1;have h2:=hn.2;omega
      exact hFalse.elim
    · intro hn;simp at hn
  rw[he,image_empty]

theorem actual_pseudo_values_succ(F:ℂ→ℂ)(n:ℕ):
    actualPseudoValues F (n+1)={F 0}∪F ''actualPseudoValues F n:=by
  ext z;constructor
  · rintro ⟨i,hi,he⟩
    by_cases hi1:i=1
    · subst i;exact Or.inl (by simpa using he.symm)
    · right
      have hIn:i-1∈Icc (1:ℕ) n:=⟨by have:=hi.1;omega,by have:=hi.2;omega⟩
      refine ⟨F^[i-1] 0,⟨i-1,hIn,rfl⟩,?_⟩
      have hI : 1 ≤ i := hi.1
      have hEq:F^[i] 0=F (F^[i-1] 0):=by
        calc
          _=F^[i-1+1] 0:=congrArg (fun k:ℕ=>F^[k] 0) (Nat.sub_add_cancel hI).symm
          _=_:=iterate_succ_apply' F (i-1) 0
      exact hEq.symm.trans he
  · rintro (he|⟨w,⟨i,hi,rfl⟩,he⟩)
    · exact ⟨1,⟨le_rfl,by omega⟩,by simpa using he.symm⟩
    · exact ⟨i+1,⟨by omega,by have:=hi.2;omega⟩,by simpa[iterate_succ_apply'] using he⟩

variable {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{A:Set ℂ}
variable (C:CycleData d p c φ A)
local notation "F" => (criticalIter d c∘φ)
def periodPhase (p:ℕ)[NeZero p](j:ℕ):Fin p:=phase (j:ZMod p)
def cyclicCore (φ:ℂ≃ₜℂ)(d p:ℕ)[NeZero p](c:ℂ)(A:Set ℂ)(j:ℕ):Set ℂ:=(criticalIter d c∘φ)^[(periodPhase p j).val] '' A

lemma actual_periodPhase_next(j:ℕ):next (periodPhase p j)=periodPhase p (j+1):=by
  simp[periodPhase,Nat.cast_add]
lemma actual_periodPhase_zero:periodPhase p 0=phase (0:ZMod p):=by simp[periodPhase]
lemma actual_periodPhase_nonzero {j:ℕ}(hj:0<j)(hjp:j<p):periodPhase p j≠phase (0:ZMod p):=by
  intro he
  have hEq:(j:ZMod p)=0:=(ZMod.finEquiv p).symm.injective he
  have hV:=congrArg ZMod.val hEq
  rw[ZMod.val_natCast_of_lt hjp,ZMod.val_zero] at hV
  omega

include C in
theorem actual_pseudo_cyclic_core_step(j:ℕ):F ''cyclicCore φ d p c A j=cyclicCore φ d p c A (j+1):=by
  unfold cyclicCore
  rw[←actual_periodPhase_next j]
  exact C.map (periodPhase p j)

include C in
theorem actual_pseudo_cyclic_iterate_map(j r:ℕ):
    MapsTo (F^[r]) (cyclicCore φ d p c A j) (cyclicCore φ d p c A (j+r)):=by
  induction r with
  |zero=>intro z hz;simpa using hz
  |succ r ih=>
    intro z hz
    rw[iterate_succ_apply',show j+(r+1)=j+r+1 by omega,←actual_pseudo_cyclic_core_step C (j+r)]
    exact mem_image_of_mem _ (ih hz)

include C in
theorem actual_pseudo_regular_suffix_degree (hd:2≤d)(hφ0:φ 0=0)
    (j r:ℕ)(hj:0<j)(hr:j+r≤p):
    Nonempty (LocalDegree (F^[r]) (cyclicCore φ d p c A j) (cyclicCore φ d p c A (j+r)) (actualPseudoValues F r) 1):=by
  induction r with
  |zero=>
    rw[Nat.add_zero,iterate_zero,actual_pseudo_values_zero]
    exact actual_identity_confined_degree (C.compact (periodPhase p j))
  |succ r ih=>
    obtain ⟨D⟩:=ih (by omega)
    have hNr:periodPhase p (j+r)≠phase (0:ZMod p):=actual_periodPhase_nonzero (by omega) (by omega)
    obtain ⟨E⟩:=actual_pseudo_one_step_confined_degree hd C hφ0 (periodPhase p (j+r))
    have hE:Nonempty (LocalDegree F (cyclicCore φ d p c A (j+r))
        (cyclicCore φ d p c A (j+(r+1))) {c} 1):=by
      unfold cyclicCore
      rw[show j+(r+1)=j+r+1 by omega,←actual_periodPhase_next (j+r)]
      rw[if_neg hNr] at E
      exact ⟨E⟩
    obtain ⟨G⟩:=hE
    have hF:Continuous F:=(actual_pseudo_proper_for_parts hd c φ).continuous
    have hMap:=actual_pseudo_cyclic_iterate_map C j r
    have hFc:F 0=c:=by change criticalIter d c (φ 0)=c;rw[hφ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
    have hComp:=actual_compose_confined_degree (hF.iterate r) hF (m:=1) (n:=1) (by omega) (by omega) D G hMap
    have hFun:F∘F^[r]=F^[r+1]:=(iterate_succ' F r).symm
    have hBad:{c}∪F ''actualPseudoValues F r=actualPseudoValues F (r+1):=by
      rw[actual_pseudo_values_succ F r,hFc]
    rw[hBad,hFun,one_mul] at hComp
    exact hComp

include C in
theorem actual_pseudo_critical_start_degree (hd:2≤d)(hφ0:φ 0=0)
    (r:ℕ)(hr0:0<r)(hr:r≤p):
    Nonempty (LocalDegree (F^[r]) (cyclicCore φ d p c A 0)
      (cyclicCore φ d p c A r) (actualPseudoValues F r) d):=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr0.ne'
  induction r with
  |zero=>
    obtain ⟨E⟩:=actual_pseudo_one_step_confined_degree hd C hφ0 (phase (0:ZMod p))
    have hF0:F 0=c:=by change criticalIter d c (φ 0)=c;rw[hφ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
    have hEq:periodPhase p 1=next (phase (0:ZMod p)):=by simp[periodPhase]
    have hE0:actualPseudoValues F 1={c}:=by
      rw[show 1=0+1 by omega,actual_pseudo_values_succ,actual_pseudo_values_zero,image_empty,union_empty,hF0]
    unfold cyclicCore
    rw[actual_periodPhase_zero,hEq,iterate_one,hE0]
    rw[if_pos rfl] at E
    exact ⟨E⟩
  |succ r ih=>
    obtain ⟨D⟩:=ih (by omega) (by omega)
    have hNr:periodPhase p (r+1)≠phase (0:ZMod p):=actual_periodPhase_nonzero (by omega) (by omega)
    obtain ⟨E⟩:=actual_pseudo_one_step_confined_degree hd C hφ0 (periodPhase p (r+1))
    rw[if_neg hNr] at E
    have hE:LocalDegree F (cyclicCore φ d p c A (r+1))
        (cyclicCore φ d p c A (r+2)) {c} 1:=by
      unfold cyclicCore
      rw[←show next (periodPhase p (r+1))=periodPhase p (r+2) from actual_periodPhase_next (r+1)]
      exact E
    have hF:Continuous F:=(actual_pseudo_proper_for_parts hd c φ).continuous
    have hMap:MapsTo (F^[r+1]) (cyclicCore φ d p c A 0) (cyclicCore φ d p c A (r+1)):=by
      simpa only[Nat.zero_add] using actual_pseudo_cyclic_iterate_map C 0 (r+1)
    have hFc:F 0=c:=by change criticalIter d c (φ 0)=c;rw[hφ0,GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega)]
    have hComp:=actual_compose_confined_degree (hF.iterate _) hF (by omega:0<d) (by omega:0<1) D hE hMap
    have hFun:F∘F^[r+1]=F^[r+2]:=(iterate_succ' F (r+1)).symm
    have hBad:{c}∪F ''actualPseudoValues F (r+1)=actualPseudoValues F (r+2):=by
      rw[actual_pseudo_values_succ F (r+1),hFc]
    rw[hBad,hFun,mul_one] at hComp
    exact hComp
end GeneralMultibrot.ActualPrimitivePseudoCycleDegrees
