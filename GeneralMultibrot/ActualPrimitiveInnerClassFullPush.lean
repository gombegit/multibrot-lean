/- Stronger actual bounded-to-full push for a genuinely marked
INNER-to-INNER proper homotopy. True uniform low lift heights retain
both actual compact-hole neighborhoods, so the full-plane proper
class follows without any outer radius at all. Genuine marked
covering homotopies only; inclusion itself is still NOT declared
proper. -/
module
public import GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (actual_uniform_proper)
namespace GeneralMultibrot.ActualPrimitiveInnerClassFullPush
set_option maxHeartbeats 3300000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
def innerFullIncl:↥(physicalDomain U K)→↥((⋃i,K i)ᶜ):=fun z=>⟨z,z.property.2⟩
variable (a:Arc P h)(A:MarkedPath (Y:=physicalDomain U K) a)
variable (i j:Fin p)(he:a.e=some i)(hf:a.f=some j)
variable (b:J→physicalDomain U K)(hB:PHom A.path b)
include D H Ex he hf hB in
theorem actual_inner_class_full_push:
    PHom (innerFullIncl (U:=U) (K:=K)∘A.path) (innerFullIncl (U:=U) (K:=K)∘b):=by
  obtain ⟨V,hV,h0,h1⟩:=hB
  let f:=innerFullIncl (U:=U) (K:=K)
  have hfC:Continuous f:=continuous_subtype_val.subtype_mk (fun z=>z.property.2)
  let W:=f∘V
  have hW:Continuous W:=hfC.comp hV.continuous
  have hp:IsProperMap W:=by
    apply actual_uniform_proper _ hW
    intro C hC
    let C₀:Set ℂ:=Subtype.val '' C
    have hCc:IsClosed C₀:=(hC.image continuous_subtype_val).isClosed
    have hAvoid(k:Fin p):K k⊆C₀ᶜ:=by
      intro z hz
      rintro ⟨x,hx,rfl⟩
      exact x.property (mem_iUnion.2 ⟨k,hz⟩)
    have hNi:C₀ᶜ∈physicalF U K a.e:=by
      rw [he];exact hCc.isOpen_compl.mem_nhdsSet.2 (hAvoid i)
    have hNj:C₀ᶜ∈physicalF U K a.f:=by
      rw [hf];exact hCc.isOpen_compl.mem_nhdsSet.2 (hAvoid j)
    obtain ⟨ε,hε,hLow⟩:=(H.af a.e).low C₀ᶜ hNi
    obtain ⟨δ,hδ,hHigh⟩:=(H.af a.f).low C₀ᶜ hNj
    obtain ⟨L,hL⟩:=actual_original_low_below D H Ex (fun _=>min ε δ) (fun _=>lt_min hε hδ)
    obtain ⟨G,hG,hGp,hG0,⟨r,hr,hR⟩,⟨s,hs,hS⟩⟩:=marked_homotopy_lift H L D.openDomain A hV h0
    let e:=min r s
    refine ⟨e,lt_min hr hs,fun u t ht hWc=>?_⟩
    have hCval:(V (u,t):ℂ)∈C₀:=⟨W (u,t),hWc,rfl⟩
    rcases ht with ht|ht
    · have hh: (G (u,t)).im<ε:=((hR u t (ht.trans_le (min_le_left _ _))).2.trans (hL _)).trans_le (min_le_left _ _)
      exact hLow _ (hG u t) hh ((hGp u t).symm ▸ hCval)
    · have ht':1-s<(t:ℝ):=lt_of_le_of_lt (sub_le_sub_left (min_le_right r s) 1) ht
      have hh:(a.T (G (u,t))).im<δ:=((hS u t ht').2.trans (hL _)).trans_le (min_le_right _ _)
      have hEq:P a.f (a.T (G (u,t)))=(V (u,t):ℂ):=(a.L.c _ (hG u t)).trans (hGp u t)
      exact hHigh _ (a.L.m (hG u t)) hh (hEq.symm ▸ hCval)
  exact ⟨W,hp,fun t=>congrArg f (h0 t),fun t=>congrArg f (h1 t)⟩
end GeneralMultibrot.ActualPrimitiveInnerClassFullPush
#print axioms GeneralMultibrot.ActualPrimitiveInnerClassFullPush.actual_inner_class_full_push
