/- One single true calibrated comparison, the literal same
chosen seed g/h, and its actual finite orbit cells determine
the ENTIRE forward E family. The original physical ray
dictionary provides the forward divider index, not a separately
assumed homotopy for each E. The exact forward seed is retained
pointwise, including the d^(j-1)-scaled high endpoint. -/
module
public import GeneralMultibrot.ActualB13CalibratedForwardECmp
public import GeneralMultibrot.ActualB13HighArmForwardFamily
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_joint_calibrated_forward_E {d M:ℕ}(hd:2≤d)(hM:0<M)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {ma na mb nb:ℕ}(hna:0<na)(hnb:0<nb)
    (hxa:(criticalIter d a)^[na] ((criticalIter d a)^[ma] x)=(criticalIter d a)^[ma] x)
    (hyb:(criticalIter d b)^[nb] ((criticalIter d b)^[mb] y)=(criticalIter d b)^[mb] y)
    {R H A₀ A:ℝ}(hR:0<R)(hH:R≤H)
    (hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (F F₀ J:ℂ≃ₜℂ)
    (hMk:∀j∈Icc (1:ℕ) M,F (criticalOrbit d a j)=criticalOrbit d b j)
    (hOuter:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    {ι:Type*}(xa yb:ι→ℂ)(U:ι→ℝ)
    (hUA:∀i,U i∈landingAngles d hd a (xa i))(hUB:∀i,U i∈landingAngles d hd b (yb i))
    (hArm:∀i,∀u:ℝ,phaseAngle u=phaseAngle (U i)→Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a (xa i) H A₀ u) (highPhysicalArm hd b (yb i) H A₀ u))
    (e:Fin M→ι)
    (hx:∀i,xa (e i)=(criticalIter d a)^[i.val] x)
    (hy:∀i,yb (e i)=(criticalIter d b)^[i.val] y)
    (hPhase:∀i,phaseAngle ((d:ℝ)^i.val*A)=phaseAngle (U (e i)))
    {g h:ℝ→ℂ}
    (G:LandedPath (horizonPunctures d a M)ᶜ x (criticalOrbit d a 1) g)
    (G':LandedPath (horizonPunctures d b M)ᶜ y (criticalOrbit d b 1) h)
    (C D:Fin M→Set ℂ)(z:Fin M→ℂ)(Dchart:∀i,DiskCoordinates (D i) (z i))
    (hz:∀i,z i∈D i)(hZ:∀i,J (z i)=criticalOrbit d b (i.val+1))
    (hCell:∀i,F₀ '' C i=J '' D i)
    (hG:∀i:Fin M,MapsTo ((criticalIter d a)^[i.val]∘g) I₁ (C i))
    (hG':∀i:Fin M,MapsTo ((criticalIter d b)^[i.val]∘h) I₁ (J '' D i))
    (hFix:∀i:Fin M,EqOn F F₀ (((criticalIter d a)^[i.val]∘g) '' I₁))
    (hSingle:∀i:Fin M,(J '' D i)∩finitePostcritical d b M⊆{J (z i)}):
    let Ea:=forwardAccess d a (cat (highPhysicalArm hd a x H A₀ A) g)
    let Eb:=forwardAccess d b (cat (highPhysicalArm hd b y H A₀ A) h)
    (∀j∈Icc (1:ℕ) M,LandedPath (finitePostcritical d a M)ᶜ
      (directPhysicalStrip hd a ((d:ℝ)^(j-1)*H,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d a j) (Ea j))∧
    (∀j∈Icc (1:ℕ) M,LandedPath (finitePostcritical d b M)ᶜ
      (directPhysicalStrip hd b ((d:ℝ)^(j-1)*H,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d b j) (Eb j))∧
    (∀j,1≤j→j<M→Ea (j+1)=criticalIter d a∘Ea j∧Eb (j+1)=criticalIter d b∘Eb j)∧
    (∀j,1≤j→j<M→Lnd (finitePostcritical d a M)ᶜ (criticalIter d a∘Ea j) (Ea (j+1))∧
      Lnd (finitePostcritical d b M)ᶜ (criticalIter d b∘Eb j) (Eb (j+1)))∧
    ∀j∈Icc (1:ℕ) M,Lnd (finitePostcritical d b M)ᶜ (F∘Ea j) (Eb j):=by
  intro Ea Eb
  obtain ⟨hPathA,hStepA,hStepCA⟩:=actual_high_arm_forward_family hd ha hna hxa (A₀:=A₀) (hR.trans_le hH) hA G
  obtain ⟨hPathB,hStepB,hStepCB⟩:=actual_high_arm_forward_family hd hb hnb hyb (A₀:=A₀) (hR.trans_le hH) hB G'
  have hMap:=actual_direct_finite_postcritical_complement_transport F hMk
  refine ⟨hPathA,hPathB,fun j hj hJ=>⟨hStepA j hj hJ,hStepB j hj hJ⟩,
    fun j hj hJ=>⟨hStepCA j hj hJ,hStepCB j hj hJ⟩,?_⟩
  intro j hj
  let i:Fin M:=⟨j-1,by have :=hj.1;have :=hj.2;omega⟩
  have hi:i.val+1=j:=by dsimp[i];have:=hj.1;omega
  have H₁:U (e i)∈landingAngles d hd a ((criticalIter d a)^[j-1] x):=by
    rw[←hx i];exact hUA _
  have H₂:U (e i)∈landingAngles d hd b ((criticalIter d b)^[j-1] y):=by
    rw[←hy i];exact hUB _
  have HC:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[j-1] x) H A₀ (U (e i)))
      (highPhysicalArm hd b ((criticalIter d b)^[j-1] y) H A₀ (U (e i))):=by
    rw[←hx i,←hy i]
    exact hArm (e i) _ rfl
  have hZ':J (z i)=criticalOrbit d b j:=by rw[←hi];exact hZ i
  have h:=actual_calibrated_forward_E_cmp hd ha.1 hb.1 hj hR hH H₁ H₂ (hPhase i) F hMap (hMk j hj)
    hOuter HC G G' (Dchart i) (hz i) J hZ' F₀ (hCell i) (hG i) (hG' i) (hFix i) (hSingle i)
  exact h

end GeneralMultibrot.ActualNormalizedFilledEnd
