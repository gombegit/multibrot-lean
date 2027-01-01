/- Literal reversal and deck action on the actual pseudomodel upper
proper segment quotient. The reversal is identity at an outer terminal end.
Restored from the existing actual Rep / projection / end-label APIs.
This source is a candidate until all imported dependencies are checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
open GeneralMultibrot.ActualPrimitiveProperEndExhaustion
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection

namespace GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions
set_option maxHeartbeats 3800000
set_option Elab.async false

private theorem pseudo_phom_reverse {Y:Type} [TopologicalSpace Y]
    {a b:J→Y}(hh:PHom a b):PHom (a∘revH) (b∘revH):=by
  obtain ⟨F,hF,h0,h1⟩:=hh
  let T:unitInterval×J≃ₜunitInterval×J:=(Homeomorph.refl _).prodCongr revH
  exact ⟨F∘T,hF.comp T.isProperMap,fun t=>h0 (rev t),fun t=>h1 (rev t)⟩

theorem pseudo_ptriv_of_reverse {Y:Type} [TopologicalSpace Y]
    {a:J→Y}(h:PTriv (a∘revH)):PTriv a:=by
  intro K hK
  obtain ⟨b,hB,hAvoid⟩:=h K hK
  have he:((a∘revH)∘revH)=a:=funext fun t=>congrArg a (rev_rev t)
  exact ⟨b∘revH,he ▸ pseudo_phom_reverse hB,fun t=>hAvoid (rev t)⟩

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][T2Space S][FirstCountableTopology S]

/-- Reverse a genuine inner-ended representative. For the outer
terminal case retain the original representative, since it has no
admissible inner start upon reversal. -/
def reverseRep (G:S→X₀)(s:Rep Q G):Rep Q G := by
  classical
  by_cases hi:∃i:ZMod p,s.tgt=some (phase i)
  · let i:=hi.choose
    have hI:s.tgt=some (phase i):=hi.choose_spec
    refine ⟨s.path∘revH,s.proper.comp revH.isProperMap,
      fun ht=>s.nontriv (pseudo_ptriv_of_reverse ht),
      i,some (phase s.src),?_,?_⟩
    · obtain ⟨r,hr,hR⟩:=s.finish
      rw [hI] at hR
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩
    · obtain ⟨r,hr,hR⟩:=s.start
      exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-(t:ℝ)<r;linarith)⟩
  · exact s

theorem reverse_rep_path (G:S→X₀)(s:Rep Q G):
    (reverseRep Q G s).path=
      if (∃i:ZMod p,s.tgt=some (phase i)) then s.path∘revH else s.path := by
  classical
  unfold reverseRep
  split_ifs <;> rfl

/-- The reversal descends to the literal proper-homotopy quotient
because the target end is invariant under proper homotopies. -/
def reverseClass (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)
    (Ex:EndExhaustion (U:=U) (K:=K) P h):USeg Q G→USeg Q G :=
  Quotient.lift (fun s=>ActualPrimitivePseudoUpperSegmentCore.mk Q G (reverseRep Q G s))
    (fun s t hh=>Quotient.sound (by
      change PHom (reverseRep Q G s).path (reverseRep Q G t).path
      rw [reverse_rep_path,reverse_rep_path,(actual_upper_end_labels Q G hG hGp Ex hh).2]
      split_ifs
      · exact pseudo_phom_reverse hh
      · exact hh))

theorem deck_class_of_identity (G:S→X₀)(T:S≃ₜS)
    (hT:∀z,G (T z)=G z)(he:∀z,T z=z)(s:USeg Q G):
    deckClass Q G T hT s=s := by
  obtain ⟨a⟩:=s
  apply Quotient.sound
  change PHom ((restrictDeck Q G T hT)∘a.path) a.path
  have heq:((restrictDeck Q G T hT)∘a.path)=a.path:=by
    funext t
    exact Subtype.ext (he (a.path t).val)
  rw [heq]
  exact phom_refl a.proper

theorem deck_class_comp (G:S→X₀)(T V W:S≃ₜS)
    (hT:∀z,G (T z)=G z)(hV:∀z,G (V z)=G z)(hW:∀z,G (W z)=G z)
    (he:∀z,W z=T (V z))(s:USeg Q G):
    deckClass Q G W hW s=deckClass Q G T hT (deckClass Q G V hV s) := by
  obtain ⟨a⟩:=s
  apply Quotient.sound
  change PHom ((restrictDeck Q G W hW)∘a.path)
    ((restrictDeck Q G T hT)∘(restrictDeck Q G V hV)∘a.path)
  have heq:((restrictDeck Q G W hW)∘a.path)=
      ((restrictDeck Q G T hT)∘(restrictDeck Q G V hV)∘a.path):=by
    funext t
    exact Subtype.ext (he (a.path t).val)
  rw [heq]
  exact phom_refl ((restrictDeck Q G T hT).isProperMap.comp
    ((restrictDeck Q G V hV).isProperMap.comp a.proper))

theorem deck_reverse_commute (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)(T:S≃ₜS)
    (hT:∀z,G (T z)=G z)(s:USeg Q G):
    deckClass Q G T hT (reverseClass Q G hG hGp Ex s)=
      reverseClass Q G hG hGp Ex (deckClass Q G T hT s) := by
  obtain ⟨a⟩:=s
  apply Quotient.sound
  change PHom (deckRep Q G T hT (reverseRep Q G a)).path
    (reverseRep Q G (deckRep Q G T hT a)).path
  have htgt:(deckRep Q G T hT a).tgt=a.tgt:=rfl
  have hP:(deckRep Q G T hT (reverseRep Q G a)).path=
      (reverseRep Q G (deckRep Q G T hT a)).path:=by
    change (restrictDeck Q G T hT)∘(reverseRep Q G a).path=_
    rw [reverse_rep_path,reverse_rep_path,htgt]
    split_ifs <;> rfl
  rw [hP]
  exact phom_refl (reverseRep Q G (deckRep Q G T hT a)).proper

end GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions
