/- True upper proper-end labels, homotopy invariant actual
enlarged physical components. Source-only integration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
set_option maxHeartbeats 3200000
set_option Elab.async false

/-- Every two late/early points of a connected true proper-arc tail
have the same actual connected component within its physical open
island. -/
theorem low_tail_same_component {S:Type*}[TopologicalSpace S]
    {β:J→S}(hβ:Continuous β){V:Set S}{r:ℝ}
    (hR:∀t:J,(t:ℝ)<r→β t∈V){a b:J}(ha:(a:ℝ)<r)(hb:(b:ℝ)<r):
    β b∈connectedComponentIn V (β a):=by
  let T:Set J:={t|(t:ℝ)<r}
  have hTc:IsPreconnected T:=by
    rw [←IsInducing.subtypeVal.isPreconnected_image]
    have he:Subtype.val '' T=Ioo 0 (min 1 r):=by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨t.property.1,lt_min t.property.2 ht⟩
      · intro hz;exact ⟨⟨z,hz.1,hz.2.trans_le (min_le_left _ _)⟩,hz.2.trans_le (min_le_right _ _),rfl⟩
    rw [he];exact isPreconnected_Ioo
  exact (hTc.image _ hβ.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ ha)
    (by rintro _ ⟨t,ht,rfl⟩;exact hR t ht) (mem_image_of_mem _ hb)

theorem high_tail_same_component {S:Type*}[TopologicalSpace S]
    {β:J→S}(hβ:Continuous β){V:Set S}{r:ℝ}
    (hR:∀t:J,1-r<(t:ℝ)→β t∈V){a b:J}(ha:1-r<(a:ℝ))(hb:1-r<(b:ℝ)):
    β b∈connectedComponentIn V (β a):=by
  have h1:∀t:J,(t:ℝ)<r→(β∘revH) t∈V:=fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)
  have he:=low_tail_same_component (hβ.comp revH.continuous) h1
    (a:=rev a) (b:=rev b) (by change 1-(a:ℝ)<r;linarith) (by change 1-(b:ℝ)<r;linarith)
  change β (rev (rev b))∈connectedComponentIn V (β (rev (rev a))) at he
  rwa [rev_rev,rev_rev] at he

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type*}[TopologicalSpace S]

def islandRegion (g:S→X₀) (i:ZMod p):Set S:=g ⁻¹' (show Set X₀ from large Q i (R Q (some (phase i))))

/-- Islands indexed by their actual phase and actual enlarged
punctured inverse connected component. By the checked nested
collar theorem this is in bijection with fine punctured islands. -/
def Isl (g:S→X₀) := Σ i:ZMod p,{V:Set S|∃x∈islandRegion Q g i,V=connectedComponentIn (islandRegion Q g i) x}

def islAt (G:S→X₀)(i:ZMod p)(z:S)(hz:z∈islandRegion Q G i):Isl Q G:=
  ⟨i,⟨connectedComponentIn (islandRegion Q G i) z,⟨z,hz,rfl⟩⟩⟩


theorem islAt_eq (G:S→X₀) {i:ZMod p}{x y:S}(hx:x∈islandRegion Q G i)(hy:y∈islandRegion Q G i):
    islAt Q G i x hx=islAt Q G i y hy↔ y∈connectedComponentIn (islandRegion Q G i) x:=by
  constructor
  · intro hEq
    have he:=congrArg (fun v:Isl Q G=>v.2.val) hEq
    change connectedComponentIn (islandRegion Q G i) x=connectedComponentIn (islandRegion Q G i) y at he
    rw [he]
    exact mem_connectedComponentIn hy
  · intro hm
    let V:{V:Set S//∃z∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) z}:=(islAt Q G i x hx).2
    let W:{V:Set S//∃z∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) z}:=(islAt Q G i y hy).2
    have he:V=W:=Subtype.ext (connectedComponentIn_eq hm)
    exact congrArg (fun v:{V:Set S//∃z∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) z}=>(⟨i,v⟩:Isl Q G)) he

theorem true_target_low_inner (G:S→X₀) (i:ZMod p)(z:upperThin Q G)
    (hz:projectionThin Q G z∈endSet Q (some (phase i))):
    z.val∈islandRegion Q G i:=by
  change (G z.val).val∈fill (K:=K) (P:=P) (phase i) (R Q (some (phase i)))
  rw [←actual_thin_projection_coordinate Q G z]
  exact actual_inner_end_in_large Q i (projectionThin Q G z) hz

/-- First contact-label path in a genuine upper island: all low
physical representatives are equal as actual enlarged components. -/
theorem actual_upper_low_component (G:S→X₀) (i:ZMod p)(β:J→upperThin Q G)(hβ:Continuous β)
    {r:ℝ}(hR:∀t:J,(t:ℝ)<r→projectionThin Q G (β t)∈endSet Q (some (phase i)))
    {t₀ t₁:J}(ha:(t₀:ℝ)<r)(hb:(t₁:ℝ)<r):
    (β t₁).val∈connectedComponentIn (islandRegion Q G i) (β t₀).val:=
  low_tail_same_component (continuous_subtype_val.comp hβ)
    (fun t ht=>true_target_low_inner Q G i (β t) (hR t ht)) ha hb

theorem actual_upper_high_component (G:S→X₀) (i:ZMod p)(β:J→upperThin Q G)(hβ:Continuous β)
    {r:ℝ}(hR:∀t:J,1-r<(t:ℝ)→projectionThin Q G (β t)∈endSet Q (some (phase i)))
    {t₀ t₁:J}(ha:1-r<(t₀:ℝ))(hb:1-r<(t₁:ℝ)):
    (β t₁).val∈connectedComponentIn (islandRegion Q G i) (β t₀).val:=
  high_tail_same_component (continuous_subtype_val.comp hβ)
    (fun t ht=>true_target_low_inner Q G i (β t) (hR t ht)) ha hb

/-- Proper homotopies of actual upper paths preserve the true upper
initial component, not merely the phase label of the target. -/
theorem actual_upper_homotopy_low (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h) (B:unitInterval×J→upperThin Q G)(hB:IsProperMap B)
    (i:ZMod p)(hInit:∃r>0,∀t:J,(t:ℝ)<r→projectionThin Q G (B (0,t))∈endSet Q (some (phase i))):
    ∃r>0,∀t:J,(t:ℝ)<r→
      (B (1,t)).val∈connectedComponentIn (islandRegion Q G i) (B (0,t)).val:=by
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_low Q Ex ((actual_thin_projection_cover Q G hG hGp).2.comp hB) (some (phase i)) hInit
  refine ⟨r,hr,fun t ht=>?_⟩
  let α:unitInterval→S:=fun s=>(B (s,t)).val
  have ha:Continuous α:=continuous_subtype_val.comp (hB.continuous.comp (continuous_id.prodMk continuous_const))
  have hSub:range α⊆islandRegion Q G i:=by
    rintro _ ⟨s,rfl⟩
    exact true_target_low_inner Q G i (B (s,t)) (hR s t ht)
  exact (isPreconnected_range ha).subset_connectedComponentIn (mem_range_self 0) hSub (mem_range_self 1)

theorem actual_upper_homotopy_high (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h) (B:unitInterval×J→upperThin Q G)(hB:IsProperMap B)
    (i:ZMod p)(hInit:∃r>0,∀t:J,1-r<(t:ℝ)→projectionThin Q G (B (0,t))∈endSet Q (some (phase i))):
    ∃r>0,∀t:J,1-r<(t:ℝ)→
      (B (1,t)).val∈connectedComponentIn (islandRegion Q G i) (B (0,t)).val:=by
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_high Q Ex ((actual_thin_projection_cover Q G hG hGp).2.comp hB) (some (phase i)) hInit
  refine ⟨r,hr,fun t ht=>?_⟩
  let α:unitInterval→S:=fun s=>(B (s,t)).val
  have ha:Continuous α:=continuous_subtype_val.comp (hB.continuous.comp (continuous_id.prodMk continuous_const))
  have hSub:range α⊆islandRegion Q G i:=by
    rintro _ ⟨s,rfl⟩
    exact true_target_low_inner Q G i (B (s,t)) (hR s t ht)
  exact (isPreconnected_range ha).subset_connectedComponentIn (mem_range_self 0) hSub (mem_range_self 1)
end GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
