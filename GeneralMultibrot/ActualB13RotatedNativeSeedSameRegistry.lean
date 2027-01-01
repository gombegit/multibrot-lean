/-  The common seed and every rotated native access use the exact
same original residue dictionary. No extra original-grid ray is
inserted for a rotation: the registered absolute phase is
e+p*v, and periodicity preserves the required physical endpoint. -/
module
public import GeneralMultibrot.ActualB13CommonSeedAllNativeRotations
public import GeneralMultibrot.ActualB13PairedAllDepthAuxiliaryReference
@[expose] public section
noncomputable section
open Set Topology Filter Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_rotated_native_seed_same_original_registry
    {d p q:ℕ}{hd:2≤d}{a b x y:ℂ}
    (hp:0<p)
    (ha:(criticalIter d a)^[p] x=x)(hb:(criticalIter d b)^[p] y=y)
    (A:ℝ){ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hSeed:∀j<p*q,∃u:ι,X u=(criticalIter d a)^[j] x∧
      Y u=(criticalIter d b)^[j] y∧phaseAngle ((d:ℝ)^j*A)=phaseAngle (Θ u))
    (e:Fin p)(v:Fin q):
    ∃u:ι,X u=(criticalIter d a)^[e.val] x∧Y u=(criticalIter d b)^[e.val] y∧
      phaseAngle ((d:ℝ)^e.val*((d:ℝ)^(p*v.val)*A))=phaseAngle (Θ u):=by
  let j:=e.val+p*v.val
  have hj:j<p*q:=by
    have hk:p*(v.val+1)≤p*q:=Nat.mul_le_mul_left p (Nat.succ_le_of_lt v.isLt)
    have hlt:e.val+p*v.val<p*(v.val+1):=by rw[Nat.mul_succ];omega
    exact hlt.trans_le hk
  obtain ⟨u,hX,hY,hΘ⟩:=hSeed j hj
  have hXa:(criticalIter d a)^[p*v.val] x=x:=
    (show IsPeriodicPt (criticalIter d a) p x from ha).mul_const v.val
  have hYb:(criticalIter d b)^[p*v.val] y=y:=
    (show IsPeriodicPt (criticalIter d b) p y from hb).mul_const v.val
  refine ⟨u,?_,?_,?_⟩
  · rw[hX,show j=e.val+p*v.val from rfl,iterate_add_apply,hXa]
  · rw[hY,show j=e.val+p*v.val from rfl,iterate_add_apply,hYb]
  · rw[←mul_assoc,←pow_add]
    exact hΘ

theorem actual_common_rotated_phase_pair
    {d p q:ℕ}{hd:2≤d}{a b x y:ℂ}
    (hp:0<p)
    (ha:(criticalIter d a)^[p] x=x)(hb:(criticalIter d b)^[p] y=y)
    {A B:ℝ}(hAB:phaseAngle A=phaseAngle B)
    {ι:Type}(X Y:ι→ℂ)(Θ:ι→ℝ)
    (hSeed:∀j<p*q,∃u:ι,X u=(criticalIter d a)^[j] x∧
      Y u=(criticalIter d b)^[j] y∧phaseAngle ((d:ℝ)^j*A)=phaseAngle (Θ u))
    (e:Fin p)(v:Fin q):
    phaseAngle ((d:ℝ)^(p*v.val)*A)=phaseAngle ((d:ℝ)^(p*v.val)*B) ∧
    ∃u:ι,X u=(criticalIter d a)^[e.val] x∧Y u=(criticalIter d b)^[e.val] y∧
      phaseAngle ((d:ℝ)^e.val*((d:ℝ)^(p*v.val)*A))=phaseAngle (Θ u):=by
  constructor
  · rw[show ((d:ℝ)^(p*v.val))=((d^(p*v.val):ℕ):ℝ) by norm_cast,phaseAngle_pow,phaseAngle_pow,hAB]
  · exact actual_rotated_native_seed_same_original_registry (hd := hd) hp ha hb A X Y Θ hSeed e v

end GeneralMultibrot.ActualNormalizedFilledEnd
