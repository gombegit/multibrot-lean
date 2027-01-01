/- The E forward phase is matched by the SAME actual original
external ray and its exact transferred model phase limit.
Merely co-landing at the same model vertex would be insufficient
when several actual rays land there. This uses uniqueness of
the true phase limit to discharge the periodic-angle input of
the already checked literal joint E theorem. -/
module
public import GeneralMultibrot.ActualB13JointCalibratedForwardE
public import GeneralMultibrot.ActualB13HybridForwardRayDictionary
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1900000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

theorem actual_joint_E_from_true_phase_limits {d M:ℕ}(hd:2≤d)(hM:0<M)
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
    {c:ℂ}(Jorig:ℂ→ℂ)(phase:ι→ℂ)
    (hLimit:∀i,Tendsto (fun t=>globalPhi d hd a (Jorig
      (rayPt (fun p=>globalChi d hd p.1 p.2) c (phase i) t))) (𝓝[>]0) (𝓝 (phaseAngle (U i))))
    (hTrueForwardLimit:∀i:Fin M,Tendsto (fun t=>globalPhi d hd a (Jorig
      (rayPt (fun p=>globalChi d hd p.1 p.2) c (phase (e i)) t))) (𝓝[>]0)
      (𝓝 (phaseAngle ((d:ℝ)^i.val*A))))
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
    ∀j∈Icc (1:ℕ) M,Lnd (finitePostcritical d b M)ᶜ (F∘Ea j) (Eb j) :=by
  have hPhase(i:Fin M):phaseAngle ((d:ℝ)^i.val*A)=phaseAngle (U (e i)):=
    tendsto_nhds_unique (hTrueForwardLimit i) (hLimit (e i))
  exact actual_joint_calibrated_forward_E hd hM ha hb hna hnb hxa hyb hR hH hA hB
    F F₀ J hMk hOuter xa yb U hUA hUB hArm e hx hy hPhase G G' C D z Dchart hz hZ hCell hG hG' hFix hSingle

end GeneralMultibrot.ActualNormalizedFilledEnd
