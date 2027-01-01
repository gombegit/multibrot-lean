/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Projection and deck maps of the genuine upper proper-segment
quotient. After a deck transformation the distinguished zeroth sheet
can change. The actual projected proper path and its complete
physical source end labels are therefore recovered again, never
reused by convention. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentChain
public import GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoThinEndProjection GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitivePseudoProjectedNontrivial
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses GeneralMultibrot.ActualPrimitiveProperEndExhaustion
namespace GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
set_option maxHeartbeats 3800000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S][T2Space S][FirstCountableTopology S]

theorem thin_factor_commutes (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (z:upperThin Q G):downProjection Q (factorThin Q G F hComp z)=projectionThin Q G z:=by
  apply Subtype.ext
  rw [down_projection_coordinate,actual_thin_factor_coordinate,actual_thin_projection_coordinate]
  exact congrArg Subtype.val (hComp z.val)

theorem actual_high_end_label (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:J→sourceExterior Q)(j:Option (Fin Q.q₀))(e:Option (Fin p))
    (hHigh:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈Q.Ps j '' GeneralMultibrot.CanonicalQuadCore.S ε)
    (hTarget:∃r>0,∀t:J,1-r<(t:ℝ)→downProjection Q (β t)∈endSet Q e):
    e=j.map (fun j=>phase (ov (Q.e j))):=by
  apply actual_low_end_label Q Ex (β ∘ revH) j e
  · intro ε hε
    obtain ⟨r,hr,hR⟩:=hHigh ε hε
    exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩
  · obtain ⟨r,hr,hR⟩:=hTarget
    exact ⟨r,hr,fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)⟩

/-- Actual upper proper representative projects to a genuine
nontrivial physical source segment. The projected path is literal,
the ends are re-derived via actual compact cutoff, and its initial
source end is proved inner. -/
def sourceRep (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hF:IsCoveringMap F)(hFp:IsProperMap F)(Ex:EndExhaustion (U:=U) (K:=K) P h)
    (s:Rep Q G):GenuineSegment Q.Hs Q.Ls:=by
  let β:J→sourceExterior Q:=factorThin Q G F hComp ∘ s.path
  have hFC:=actual_thin_factor_cover Q G F hComp hF hFp
  have hp:IsProperMap β:=hFC.2.comp s.proper
  let hEnds:=actual_physical_proper_path_ends Q.Cs Q.Hs Q.Es Q.Ls β hp
  let e:=hEnds.choose
  let f:=hEnds.choose_spec.choose
  have hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈Q.Ps e '' GeneralMultibrot.CanonicalQuadCore.S ε:=hEnds.choose_spec.choose_spec.1
  have hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈Q.Ps f '' GeneralMultibrot.CanonicalQuadCore.S ε:=hEnds.choose_spec.choose_spec.2
  have hUpper:∃r>0,∀t:J,(t:ℝ)<r→downProjection Q (β t)∈endSet Q (some (phase s.src)):=by
    obtain ⟨r,hr,h⟩:=s.start
    exact ⟨r,hr,fun t ht=>by change downProjection Q (factorThin Q G F hComp (s.path t))∈_;rw [thin_factor_commutes];exact h t ht⟩
  have hE:=actual_low_end_label Q Ex β e _ hStart hUpper
  have hSome:∃j:Fin Q.q₀,e=some j:=by
    cases he:e with
    | none=>rw [he] at hE;cases hE
    | some j=>exact ⟨j,rfl⟩
  let j:=hSome.choose
  have hj:e=some j:=hSome.choose_spec
  refine ⟨β,hp,?_,j,f,?_,hFinish⟩
  · intro hT
    exact s.nontriv (covering_reflects_ptriv hFC.1 s.proper.continuous hT)
  · rw [←hj]
    exact hStart

theorem source_rep_path (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hF:IsCoveringMap F)(hFp:IsProperMap F)(Ex:EndExhaustion (U:=U) (K:=K) P h)
    (s:Rep Q G):(sourceRep Q G F hComp hF hFp Ex s).path=factorThin Q G F hComp ∘ s.path:=rfl

/-- Proper homotopy of upper paths projects to actual downstairs
proper homotopy through the proper factor map. -/
def sdown (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hF:IsCoveringMap F)(hFp:IsProperMap F)(Ex:EndExhaustion (U:=U) (K:=K) P h):USeg Q G→Seg Q.Hs Q.Ls:=
  Quotient.lift (fun s=>ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls (sourceRep Q G F hComp hF hFp Ex s))
    (fun s t h=>Quotient.sound (by
      change PHom (sourceRep Q G F hComp hF hFp Ex s).path (sourceRep Q G F hComp hF hFp Ex t).path
      rw [source_rep_path,source_rep_path]
      exact proper_map_phom (actual_thin_factor_cover Q G F hComp hF hFp).2 h))

/-- Actual source disk phase of the upper representative agrees with
its true target phase at both ends, including literal outer end. -/
theorem actual_source_rep_phases (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (hF:IsCoveringMap F)(hFp:IsProperMap F)(Ex:EndExhaustion (U:=U) (K:=K) P h)(s:Rep Q G):
    ov (Q.e (sourceRep Q G F hComp hF hFp Ex s).src)=s.src∧
    (sourceRep Q G F hComp hF hFp Ex s).tgt.map (fun j=>phase (ov (Q.e j)))=s.tgt:=by
  let V:=sourceRep Q G F hComp hF hFp Ex s
  let β:=V.path
  have hPath:β=factorThin Q G F hComp ∘ s.path:=source_rep_path Q G F hComp hF hFp Ex s
  have hInit:∃r>0,∀t:J,(t:ℝ)<r→downProjection Q (β t)∈endSet Q (some (phase s.src)):=by
    obtain ⟨r,hr,hS⟩:=s.start
    exact ⟨r,hr,fun t ht=>by rw [hPath];change downProjection Q (factorThin Q G F hComp (s.path t))∈_;rw [thin_factor_commutes];exact hS t ht⟩
  have hFin:∃r>0,∀t:J,1-r<(t:ℝ)→downProjection Q (β t)∈endSet Q s.tgt:=by
    obtain ⟨r,hr,hS⟩:=s.finish
    exact ⟨r,hr,fun t ht=>by rw [hPath];change downProjection Q (factorThin Q G F hComp (s.path t))∈_;rw [thin_factor_commutes];exact hS t ht⟩
  have he:=actual_low_end_label Q Ex β (some V.src) (some (phase s.src)) V.start hInit
  have hf:=actual_high_end_label Q Ex β V.tgt s.tgt V.finish hFin
  exact ⟨((ZMod.finEquiv p).symm.injective (Option.some.inj he)).symm,hf.symm⟩

/-- Actual deck reordering acts on upper representatives via its
true restricted physical homeomorphism. It preserves actual target
end marks; the downstairs projection will be rebuilt using sourceRep. -/
def deckRep (G:S→X₀)(T:S≃ₜS)(hT:∀z,G (T z)=G z)(s:Rep Q G):Rep Q G:=by
  let E:=restrictDeck Q G T hT
  refine ⟨E ∘ s.path,E.isProperMap.comp s.proper,?_,s.src,s.tgt,?_,?_⟩
  · intro h;exact s.nontriv ((ptriv_homeomorph_iff E s.path).1 h)
  · obtain ⟨r,hr,hR⟩:=s.start
    exact ⟨r,hr,fun t ht=>by change projectionThin Q G (E (s.path t))∈_;rw [show projectionThin Q G (E (s.path t))=projectionThin Q G (s.path t) from actual_deck_thin_projection Q G T hT _];exact hR t ht⟩
  · obtain ⟨r,hr,hR⟩:=s.finish
    exact ⟨r,hr,fun t ht=>by change projectionThin Q G (E (s.path t))∈_;rw [show projectionThin Q G (E (s.path t))=projectionThin Q G (s.path t) from actual_deck_thin_projection Q G T hT _];exact hR t ht⟩

def deckClass (G:S→X₀)(T:S≃ₜS)(hT:∀z,G (T z)=G z):USeg Q G→USeg Q G:=
  Quotient.lift (fun s=>ActualPrimitivePseudoUpperSegmentCore.mk Q G (deckRep Q G T hT s))
    (fun s t h=>Quotient.sound (proper_map_phom (restrictDeck Q G T hT).isProperMap h))
end GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
