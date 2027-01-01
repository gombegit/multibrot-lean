/- The nontrivial raw source class yields a genuine canonical
marked Arc of the original physical domain, with its precise two
inner ends. Triviality, low neighborhoods, and compact exhaustion
are derived from the same actual trim/collar data. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
public import GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
public import GeneralMultibrot.ActualPrimitiveOriginalLowPreselection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitiveCanonicalRawMarking
set_option maxHeartbeats 3500000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)(L:LowSystem H)
variable {X:Set ℂ}(T:↥(physicalDomain U K)≃ₜX)
variable (a:J→physicalDomain U K)(ha:Continuous a)(raw:J→X)
variable (hClass:PHom (T∘a) raw)(hNon:¬PTriv raw)
variable (i j:Fin p)
variable (hLeft:∀O:Set ℂ,IsOpen O→K i⊆O→∃δ>0,∀t:J,(t:ℝ)<δ→(a t:ℂ)∈O)
variable (hRight:∀O:Set ℂ,IsOpen O→K j⊆O→∃δ>0,∀t:J,1-δ<(t:ℝ)→(a t:ℂ)∈O)
include D H Ex L ha hClass hNon hLeft hRight in
theorem actual_canonical_raw_marking:
    ∃b:Arc P h,∃B:MarkedPath (Y:=physicalDomain U K) b,
      b.e=some i∧b.f=some j∧B.path=a:=by
  apply actual_nontrivial_proper_path_marking H L D.openDomain (some i) (some j) a ha
  · intro ε hε
    obtain ⟨O,hO,hKO,hImg⟩:=Ex.inner i ε hε
    obtain ⟨δ,hδ,hNear⟩:=hLeft O hO hKO
    exact ⟨δ,hδ,fun t ht=>hImg ⟨hNear t ht,(a t).property⟩⟩
  · intro ε hε
    obtain ⟨O,hO,hKO,hImg⟩:=Ex.inner j ε hε
    obtain ⟨δ,hδ,hNear⟩:=hRight O hO hKO
    exact ⟨δ,hδ,fun t ht=>hImg ⟨hNear t ht,(a t).property⟩⟩
  · intro C hC e
    let Z:Set ℂ:=Subtype.val '' C
    have hZc:IsCompact Z:=hC.image continuous_subtype_val
    have hZ:Z⊆physicalDomain U K:=by rintro _ ⟨z,hz,rfl⟩;exact z.property
    rcases e with _|e
    · exact ⟨Z,fun z hz=>(hZ hz).1,hZc,subset_rfl⟩
    · exact hZc.isClosed.isOpen_compl.mem_nhdsSet.2
        (fun z hz he => (hZ he).2 (mem_iUnion.2 ⟨e,hz⟩))
  · intro ht
    exact hNon (ptriv_congr (phom_symm hClass) (ptriv_push T ht))
end GeneralMultibrot.ActualPrimitiveCanonicalRawMarking
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalRawMarking.actual_canonical_raw_marking
