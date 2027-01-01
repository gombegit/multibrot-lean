/- Actual compact middle and physical low ends of literal corrected
trimmed target. Source-only integration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
public import GeneralMultibrot.ActualPrimitiveThinCoverEndsChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitiveProperEndExhaustion GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)

def R (e:Option (Fin p)):ℝ:=(Q.r e+Q.L.k e)/2
theorem radius_bounds (e:Option (Fin p)):0<R Q e∧Q.r e<R Q e∧R Q e<Q.L.k e:=by
  have hSmall:Q.r e<Q.L.k e:=(Q.hr e).2.trans (half_lt_self (Q.L.pos e))
  dsimp [R]
  refine ⟨by linarith [(Q.hr e).1,Q.L.pos e],by linarith,by linarith⟩

def endSet (e:Option (Fin p)):Set (trimmed H Q.L Q.r):=Subtype.val ⁻¹' (P e '' S (R Q e))
def middle : Set (trimmed H Q.L Q.r):=(⋃e,endSet Q e)ᶜ

theorem end_open (e:Option (Fin p)):IsOpen (endSet Q e):=
  (image_open (H.af e) (isOpen_S _) (S_mono (((radius_bounds Q e).2.2.le.trans (Q.L.half e)).trans (half_le_self (H.pos e).le)))).preimage continuous_subtype_val

theorem end_disjoint:Pairwise (Disjoint on endSet Q):=by
  intro e f hne
  apply disjoint_left.2
  intro z hz hw
  let x:physicalDomain U K:=⟨z.val,z.property.1⟩
  have hx:x∈O H Q.L e:=(image_mono (S_mono (radius_bounds Q e).2.2.le)) hz
  have hy:x∈O H Q.L f:=(image_mono (S_mono (radius_bounds Q f).2.2.le)) hw
  exact disjoint_left.1 (Odisj H Q.L hne) hx hy

/-- True compact complement of all marked larger low collars. The
new cut is positive at every end, and strictly above every fine
deleted contour; hence this is exactly the old physical compact
cutoff, not a potentially nonclosed subset of it. -/
theorem middle_compact (Ex:EndExhaustion (U:=U) (K:=K) P h):IsCompact (middle Q):=by
  let V:=trimmed H Q.L Q.r
  have hEq:Subtype.val '' middle Q=physicalDomain U K\⋃e,P e '' S (R Q e):=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨v.property.1,?_⟩
      intro hz
      obtain ⟨e,he⟩:=mem_iUnion.1 hz
      exact hv (mem_iUnion.2 ⟨e,he⟩)
    · intro hz
      have hV:z∈V:=by
        refine ⟨hz.1,?_⟩
        intro e x hx he
        by_contra! hNot
        exact hz.2 (mem_iUnion.2 ⟨e,x,⟨hx.1,hNot.trans_lt (radius_bounds Q e).2.1⟩,he⟩)
      refine ⟨⟨z,hV⟩,?_,rfl⟩
      intro h
      obtain ⟨e,he⟩:=mem_iUnion.1 h
      exact hz.2 (mem_iUnion.2 ⟨e,he⟩)
  rw [Subtype.isCompact_iff,hEq]
  exact actual_compact_individual C H Ex (R Q) (fun e=>(radius_bounds Q e).1) (fun e=>
    (((radius_bounds Q e).2.2.le.trans (Q.L.half e))).trans (half_le_self (H.pos e).le))

theorem end_cover:(middle Q)ᶜ⊆⋃e,endSet Q e:=by rw [middle,compl_compl]

/-- Any proper physical trimmed-target path has genuine initial
and final labels in this actual complete collar atlas. -/
theorem actual_trimmed_target_ends (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:J→trimmed H Q.L Q.r)(hp:IsProperMap β):
    ∃e f:Option (Fin p),(∃s>0,∀t:J,(t:ℝ)<s→β t∈endSet Q e)∧
      (∃s>0,∀t:J,1-s<(t:ℝ)→β t∈endSet Q f):=by
  obtain ⟨e,he⟩:=actual_proper_path_one_low_end (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) β hp
  obtain ⟨f,hf⟩:=actual_proper_path_one_high_end (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) β hp
  exact ⟨e,f,he,hf⟩

/-- Target inner end e=some phase belongs literally to the chosen
enlarged physical filled phase, never a detached marker. -/
theorem actual_inner_end_in_large (i:ZMod p)(z:trimmed H Q.L Q.r)(hz:z∈endSet Q (some (phase i))):
    (z:ℂ)∈fill (K:=K) (P:=P) (phase i) (R Q (some (phase i))):=
  Or.inr hz

/-- Homotopy of proper target arcs preserves the entire actual
eventual low-end labels, uniformly in the homotopy time. -/
theorem actual_target_uniform_low (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {B:unitInterval×J→trimmed H Q.L Q.r}(hp:IsProperMap B)(e:Option (Fin p))
    (hInit:∃r>0,∀t:J,(t:ℝ)<r→B (0,t)∈endSet Q e):
    ∃r>0,∀s:unitInterval,∀t:J,(t:ℝ)<r→B (s,t)∈endSet Q e:=
  proper_uniform_low (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) hp e hInit

theorem actual_target_uniform_high (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {B:unitInterval×J→trimmed H Q.L Q.r}(hp:IsProperMap B)(e:Option (Fin p))
    (hInit:∃r>0,∀t:J,1-r<(t:ℝ)→B (0,t)∈endSet Q e):
    ∃r>0,∀s:unitInterval,∀t:J,1-r<(t:ℝ)→B (s,t)∈endSet Q e:=
  proper_uniform_high (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) hp e hInit
end GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
