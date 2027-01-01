/- Actual original PartTower-level whole-Arc projection. The source
and base marked atlases are the literal untrimmed complements, with
the same real corrected/polynomial iterate F^[t]. A connected
original compact component maps into a unique actual base component,
so both marked end approaches are derived physically. No new radius
and no global invariant QC hypothesis is made. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
public import GeneralMultibrot.ActualPrimitiveHolomorphicArcProjection
public import GeneralMultibrot.ActualPrimitiveRealArcProjection
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.PrimitiveKahnSourcePaths
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveHolomorphicArcProjection GeneralMultibrot.ActualPrimitiveRealArcProjection
open GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.PrimitiveKahnSource (stay)
namespace GeneralMultibrot.ActualPrimitiveAtlasProjection
set_option maxHeartbeats 3500000
variable {F:ℂ→ℂ}{K:Set ℂ}(Q:PartTower F K)(hF:Continuous F)(t:ℕ)
include hF in
theorem actual_component_base_label_exists(i:Fin (Q.P t).n):
    ∃j:Fin (Q.P 0).n,MapsTo (F^[t]) ((Q.P t).E i) ((Q.P 0).E j):=by
  let C:=(F^[t]) '' (Q.P t).E i
  have hC:IsPreconnected C:=(Q.P t).connected i |>.image _ (hF.iterate t).continuousOn
  have hSub:C⊆⋃j,(Q.P 0).E j:=by
    rintro _ ⟨z,hz,rfl⟩
    have hz':(F^[t]) z∈K:=(Q.P t).sub i hz
    have he:ActualPrimitiveFiniteMarkedPartMap.core F K 0=K:=by simp [ActualPrimitiveFiniteMarkedPartMap.core]
    rw [←(Q.P 0).actual_whole_union,he]
    exact hz'
  obtain ⟨x,hx⟩:=(Q.P t).nonempty i
  obtain ⟨j,hj⟩:=mem_iUnion.1 (hSub (mem_image_of_mem (F^[t]) hx))
  let A:=(Q.P 0).E j
  let B:=⋃k:Fin (Q.P 0).n,⋃_:k≠j,(Q.P 0).E k
  have hAc:IsClosed A:=((Q.P 0).compact j).isClosed
  have hBc:IsClosed B:=isClosed_iUnion_of_finite fun k=>isClosed_iUnion_of_finite fun _=>((Q.P 0).compact k).isClosed
  have hD:Disjoint A B:=by
    apply disjoint_left.2
    intro z hz ht
    obtain ⟨k,hk⟩:=mem_iUnion.1 ht
    obtain ⟨hk',hz'⟩:=mem_iUnion.1 hk
    exact disjoint_left.1 ((Q.P 0).disj hk'.symm) hz hz'
  have hCB:C⊆A∪B:=by
    intro y hy
    obtain ⟨k,hk⟩:=mem_iUnion.1 (hSub hy)
    by_cases he:k=j
    · subst k
      exact Or.inl hk
    · exact Or.inr (mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨he,hk⟩⟩)
  have hCA:C⊆A:=stay hAc hBc hD hC hCB ⟨(F^[t]) x,mem_image_of_mem _ hx,hj⟩
  exact ⟨j,fun z hz=>hCA (mem_image_of_mem _ hz)⟩
def baseLabel(i:Fin (Q.P t).n):Fin (Q.P 0).n:=(actual_component_base_label_exists Q hF t i).choose
theorem actual_base_label_maps(i:Fin (Q.P t).n):
    MapsTo (F^[t]) ((Q.P t).E i) ((Q.P 0).E (baseLabel Q hF t i)):=
  (actual_component_base_label_exists Q hF t i).choose_spec

variable (V:Set ℂ)(A₀:Atlas Q 0 V)(At:Atlas Q t ((F^[t])⁻¹'V))
theorem actual_original_domain_preimage:
    (F^[t])⁻¹'physicalDomain V (Q.P 0).E=physicalDomain ((F^[t])⁻¹'V) (Q.P t).E:=by
  rw [physicalDomain,physicalDomain,preimage_diff,←(Q.P 0).actual_whole_union,←(Q.P t).actual_whole_union]
  simp [ActualPrimitiveFiniteMarkedPartMap.core]
def physicalMap:MapsTo (F^[t]) (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E) (physicalDomain V (Q.P 0).E):=
  fun z hz=>show z∈(F^[t])⁻¹'physicalDomain V (Q.P 0).E from
    (actual_original_domain_preimage Q t V).symm ▸ hz
theorem actual_base_compact_ends (C:Set (physicalDomain V (Q.P 0).E))(hC:IsCompact C)
    (e:Option (Fin (Q.P 0).n)):(Subtype.val '' C)ᶜ∈physicalF V (Q.P 0).E e:=by
  let Z:Set ℂ:=Subtype.val '' C
  have hZ:IsCompact Z:=hC.image continuous_subtype_val
  have hSub:Z⊆physicalDomain V (Q.P 0).E:=by rintro _ ⟨z,hz,rfl⟩;exact z.property
  rcases e with _|e
  · exact ⟨Z,fun z hz=>(hSub hz).1,hZ,subset_rfl⟩
  · exact hZ.isClosed.isOpen_compl.mem_nhdsSet.2 (fun z hz he=>(hSub he).2 (mem_iUnion.2 ⟨e,hz⟩))
variable (a:Arc At.P At.h)(A:MarkedPath (Y:=physicalDomain ((F^[t])⁻¹'V) (Q.P t).E) a)
variable (R:Rec a)(i j:Fin (Q.P t).n)(he:a.e=some i)(hf:a.f=some j)
variable (hCov:IsCoveringMap (physicalMap Q t V).restrict)(hNon:¬PTriv A.path)
include hF he hf hCov hNon R in
theorem actual_atlas_holomorphic_projection
    (hD:DifferentiableOn ℂ (F^[t]) (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E)):
    ∃b:Arc A₀.P A₀.h,∃B:MarkedPath (Y:=physicalDomain V (Q.P 0).E) b,
      b.e=some (baseLabel Q hF t i)∧b.f=some (baseLabel Q hF t j)∧
      B.path=(physicalMap Q t V).restrict∘A.path∧a.wid≤b.wid:=by
  have hE:∀O∈physicalF V (Q.P 0).E (some (baseLabel Q hF t i)),∃δ>0,∀z∈S (At.h a.e),z.im<δ→(F^[t]) (At.P a.e z)∈O:=by
    rw [he]
    exact actual_physical_cover_end_approach (At.global i).af (hF.iterate t) (actual_base_label_maps Q hF t i)
  have hG:∀O∈physicalF V (Q.P 0).E (some (baseLabel Q hF t j)),∃δ>0,∀z∈S (At.h a.f),z.im<δ→(F^[t]) (At.P a.f z)∈O:=by
    rw [hf]
    exact actual_physical_cover_end_approach (At.global j).af (hF.iterate t) (actual_base_label_maps Q hF t j)
  have hUE:UniversalEnd (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E) (physicalF ((F^[t])⁻¹'V) (Q.P t).E a.e) (At.θ i) (At.P a.e) (At.h a.e):=by
    rw [he]
    exact At.global i
  have hUF:UniversalEnd (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E) (physicalF ((F^[t])⁻¹'V) (Q.P t).E a.f) (At.θ j) (At.P a.f) (At.h a.f):=by
    rw [hf]
    exact At.global j
  exact actual_holomorphic_arc_projection At.H A₀.H a A R (F^[t]) (physicalMap Q t V) hCov hD
    (some (baseLabel Q hF t i)) (some (baseLabel Q hF t j))
    hUE hUF
    (A₀.global _) (A₀.global _) hE hG hNon (actual_base_compact_ends Q V)
include hF he hf hCov hNon R in
theorem actual_atlas_QR_projection {κ:ℝ}(hκ:0<κ)
    (hD:ContDiffOn ℝ 1 (F^[t]) (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E))
    (hQR:∀z∈physicalDomain ((F^[t])⁻¹'V) (Q.P t).E,∃E:ℂ≃L[ℝ]ℂ,
      HasFDerivAt (F^[t]) (E:ℂ→L[ℝ]ℂ) z∧QR κ (E:ℂ→L[ℝ]ℂ)):
    ∃b:Arc A₀.P A₀.h,∃B:MarkedPath (Y:=physicalDomain V (Q.P 0).E) b,
      b.e=some (baseLabel Q hF t i)∧b.f=some (baseLabel Q hF t j)∧
      B.path=(physicalMap Q t V).restrict∘A.path∧a.wid≤κ*b.wid:=by
  have hE:∀O∈physicalF V (Q.P 0).E (some (baseLabel Q hF t i)),∃δ>0,∀z∈S (At.h a.e),z.im<δ→(F^[t]) (At.P a.e z)∈O:=by
    rw [he]
    exact actual_physical_cover_end_approach (At.global i).af (hF.iterate t) (actual_base_label_maps Q hF t i)
  have hG:∀O∈physicalF V (Q.P 0).E (some (baseLabel Q hF t j)),∃δ>0,∀z∈S (At.h a.f),z.im<δ→(F^[t]) (At.P a.f z)∈O:=by
    rw [hf]
    exact actual_physical_cover_end_approach (At.global j).af (hF.iterate t) (actual_base_label_maps Q hF t j)
  have hUE:UniversalEnd (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E) (physicalF ((F^[t])⁻¹'V) (Q.P t).E a.e) (At.θ i) (At.P a.e) (At.h a.e):=by
    rw [he]
    exact At.global i
  have hUF:UniversalEnd (physicalDomain ((F^[t])⁻¹'V) (Q.P t).E) (physicalF ((F^[t])⁻¹'V) (Q.P t).E a.f) (At.θ j) (At.P a.f) (At.h a.f):=by
    rw [hf]
    exact At.global j
  exact actual_real_QR_arc_projection At.H A₀.H a A R (F^[t]) (physicalMap Q t V) hCov At.holes.openDomain
    A₀.holes.openDomain hD hκ hQR (some (baseLabel Q hF t i)) (some (baseLabel Q hF t j))
    hUE hUF
    (A₀.global _) (A₀.global _) hE hG hNon (actual_base_compact_ends Q V)
end GeneralMultibrot.ActualPrimitiveAtlasProjection
#print axioms GeneralMultibrot.ActualPrimitiveAtlasProjection.actual_atlas_holomorphic_projection
#print axioms GeneralMultibrot.ActualPrimitiveAtlasProjection.actual_atlas_QR_projection
