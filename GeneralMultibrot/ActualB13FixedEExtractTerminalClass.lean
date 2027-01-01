/-  A single true fixed-E comparison and its registered high arm
already imply comparison of the actual terminal connectors.
This avoids a second geometric terminal choice for the auxiliary
metric reference. -/
module
public import GeneralMultibrot.ActualB13ReferenceArmTransport
public import GeneralMultibrot.ActualB13FixedEOneDictionaryAssemblyAnyStart
public import GeneralMultibrot.ActualB13BranchedLiteralReferenceCmp
@[expose] public section
noncomputable section
open Set Function Metric Topology
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁" => Icc (0:ℝ) 1
local notation "I₀" => Ico (0:ℝ) 1
set_option maxHeartbeats 2500000

theorem actual_extract_landed_tail_from_registered_arm {O:Set ℂ}
    {p x y:ℂ}{r s g h:ℝ→ℂ}
    (R:FullPath O p x r)(S:FullPath O p x s)
    (G:LandedPath O x y g)(H:LandedPath O x y h)
    (hA:Lnd O r s)(hWhole:Lnd O (join r g) (join s h)):
    Lnd O g h:=by
  have hC:=S.reverse.refl_class.cat (hWhole.symm.trans
    (hA.cat (Lnd.refl G.1 G.2.1) (R.2.2.2.trans G.2.2.1.symm)))
    (S.reverse.2.2.2.trans ((join_zero _ _).trans S.2.2.1).symm)
  have hi:reversePath (reversePath s)=s:=by funext t; simp[reversePath]
  have hG:=actual_reference_arm_cancel S.reverse G
  have hH:=actual_reference_arm_cancel S.reverse H
  rw[hi] at hG hH
  exact hG.symm.trans (hC.symm.trans hH)

/-- Retain the literal forward access decomposition, rather than
reselecting low connectors. The returned class compares exactly
the tails used by the fixed forward accesses. -/
theorem actual_extract_forward_terminal_from_same_fixed_E
    {d N:ℕ}{a b:ℂ}(F:ℂ≃ₜℂ)
    {x y:ℂ}{ra rb ga gb:ℝ→ℂ}(e:ℕ)
    (hRa:FullPath (finitePostcritical d a N)ᶜ ((criticalIter d a)^[e] (ra 0))
      ((criticalIter d a)^[e] x) ((criticalIter d a)^[e]∘ra))
    (hRb:FullPath (finitePostcritical d b N)ᶜ ((criticalIter d b)^[e] (rb 0))
      ((criticalIter d b)^[e] y) ((criticalIter d b)^[e]∘rb))
    (hGa:LandedPath (finitePostcritical d a N)ᶜ ((criticalIter d a)^[e] x)
      (criticalOrbit d a (e+1)) ((criticalIter d a)^[e]∘ga))
    (hGb:LandedPath (finitePostcritical d b N)ᶜ ((criticalIter d b)^[e] y)
      (criticalOrbit d b (e+1)) ((criticalIter d b)^[e]∘gb))
    (hF:MapsTo F (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ)
    (hArm:Lnd (finitePostcritical d b N)ᶜ
      (F∘(criticalIter d a)^[e]∘ra) ((criticalIter d b)^[e]∘rb))
    (hE:Lnd (finitePostcritical d b N)ᶜ
      (F∘forwardAccess d a (join ra ga) (e+1))
      (forwardAccess d b (join rb gb) (e+1))):
    Lnd (finitePostcritical d b N)ᶜ
      (F∘(criticalIter d a)^[e]∘ga) ((criticalIter d b)^[e]∘gb):=by
  let O:=(finitePostcritical d b N)ᶜ
  have hR0:=hRa.compOn F.continuous.continuousOn hF
  have hGa':LandedPath O (F ((criticalIter d a)^[e] x))
      (F (criticalOrbit d a (e+1))) (F∘(criticalIter d a)^[e]∘ga):=
    ⟨F.continuous.continuousOn.comp hGa.1 (mapsTo_univ _ _),
      hF.comp hGa.2.1,congrArg F hGa.2.2.1,congrArg F hGa.2.2.2⟩
  have hx:F ((criticalIter d a)^[e] x)=((criticalIter d b)^[e] y):=by
    exact hR0.2.2.2.symm.trans (hArm.ends.2.trans hRb.2.2.2)
  have hp:F ((criticalIter d a)^[e] (ra 0))=((criticalIter d b)^[e] (rb 0)):=by
    exact hR0.2.2.1.symm.trans (hArm.ends.1.trans hRb.2.2.1)
  have hy:F (criticalOrbit d a (e+1))=criticalOrbit d b (e+1):=by
    have he:=hE.ends.2
    simp only[forwardAccess,Nat.add_sub_cancel,Function.comp_apply,join_one] at he
    exact hGa'.2.2.2.symm.trans (he.trans hGb.2.2.2)
  have hWhole:Lnd O (join (F∘(criticalIter d a)^[e]∘ra)
      (F∘(criticalIter d a)^[e]∘ga))
      (join ((criticalIter d b)^[e]∘rb) ((criticalIter d b)^[e]∘gb)):=by
    simpa only[forwardAccess,Nat.add_sub_cancel,comp_join_eq] using hE
  rw[hp,hx] at hR0
  rw[hx,hy] at hGa'
  exact actual_extract_landed_tail_from_registered_arm hR0 hRb hGa' hGb hArm hWhole

end GeneralMultibrot.ActualNormalizedFilledEnd
