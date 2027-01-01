/-
Private general-degree Multibrot. Properness of an open-in-time
parameter square projected into the physical complement is equivalent
to keeping every compact target subset away from the compactified
square's two end edges. A general compactness lemma for projected
marked proper homotopies; no physical Julia-boundary extension.
-/
module
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Set Filter Topology Function unitInterval
noncomputable section
namespace GeneralMultibrot.ActualOpenSquareProperCore
set_option maxHeartbeats 700000
abbrev J:=Ioo (0:ℝ) 1
abbrev E:Set (I×I):={q|q.2∈Ioo (0:I) 1}

/-- Actual compact-square restriction is proper if compact target
sets cannot accumulate at either parameter end. -/
theorem actual_open_square_compact_avoidance {Y:Set ℂ}{p:I×I→ℂ}
    (hc:ContinuousOn p E)(hm:MapsTo p E Y)
    (hAvoid:∀B:Set ℂ,IsCompact B→B⊆Y→∀q∉E,∀ᶠ w in 𝓝 q,w∈E→p w∉B):
    ∃F:I×J→Y,IsProperMap F∧∀s t,(F (s,t):ℂ)=p (s,⟨t.1,t.2.1.le,t.2.2.le⟩):=by
  let b:J→I:=fun t=>⟨t.1,t.2.1.le,t.2.2.le⟩
  let i:I×J→I×I:=Prod.map id b
  have hb:Topology.IsEmbedding b:=Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (show Topology.IsEmbedding ((Subtype.val:I→ℝ)∘b) from Topology.IsEmbedding.subtypeVal)
  have hi:Topology.IsEmbedding i:=Topology.IsEmbedding.id.prodMap hb
  have hbi(t:J):b t∈Ioo (0:I) 1:=t.2
  have hiE:∀q:I×J,i q∈E:=fun q=>hbi q.2
  let F:I×J→Y:=fun q=>⟨p (i q),hm (hiE q)⟩
  have hFc:Continuous F:=(hc.comp_continuous hi.continuous hiE).subtype_mk _
  refine ⟨F,isProperMap_iff_isCompact_preimage.mpr ⟨hFc,?_⟩,fun _ _=>rfl⟩
  intro Z hZ
  let B:Set ℂ:=(Subtype.val:Y→ℂ) '' Z
  have hBc:IsCompact B:=hZ.image continuous_subtype_val
  have hBY:B⊆Y:=by rintro z ⟨v,hv,rfl⟩;exact v.2
  let A:Set (I×I):={q|q∈E∧p q∈B}
  have hEq:i '' (F ⁻¹' Z)=A:=by
    ext q;constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hiE v,⟨F v,hv,rfl⟩⟩
    · rintro ⟨hq,hqB⟩
      let t:J:=⟨q.2.1,hq⟩
      let v:I×J:=(q.1,t)
      have hv:i v=q:=by apply Prod.ext; rfl;exact Subtype.ext rfl
      obtain ⟨w,hw,hew⟩:=hqB
      have he:F v=w:=Subtype.ext (by change p (i v)=w.1;rw [hv];exact hew.symm)
      exact ⟨v,by change F v∈Z;rw [he];exact hw,hv⟩
  have hE:IsOpen E:=isOpen_Ioo.preimage continuous_snd
  have hAc:IsClosed A:=by
    apply isClosed_of_closure_subset
    intro q hq
    by_cases hqE:q∈E
    · refine ⟨hqE,?_⟩
      by_contra hqB
      have hEvent:∀ᶠ w in 𝓝 q,p w∉B:=(hc.continuousAt (hE.mem_nhds hqE)).tendsto.eventually (hBc.isClosed.isOpen_compl.mem_nhds hqB)
      obtain ⟨w,hw,hwA⟩:=mem_closure_iff_nhds.mp hq _ hEvent
      exact hw hwA.2
    · exfalso
      have hEvent:=hAvoid B hBc hBY q hqE
      obtain ⟨w,hw,hwA⟩:=mem_closure_iff_nhds.mp hq _ hEvent
      exact hw hwA.1 hwA.2
  apply hi.isCompact_iff.mpr
  rw [hEq]
  exact hAc.isCompact

end GeneralMultibrot.ActualOpenSquareProperCore
