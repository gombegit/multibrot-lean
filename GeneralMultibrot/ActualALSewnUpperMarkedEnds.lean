/- Recovery reconstruction: actual marked upper end neighborhoods
from the complete canonical target collars, pulled back along the
same true radial upper map and split by actual enlarged components. -/
module
public import GeneralMultibrot.ActualALSewnThinFrameSurface
public import GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
public import GeneralMultibrot.PrimitiveActualLowSystem
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALUpperProperSegments
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnUpperMarkedEnds
set_option maxHeartbeats 2500000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S₀:Type}[TopologicalSpace S₀](G:S₀→target R)(hG:IsCoveringMap G)
variable {X:Type}[TopologicalSpace X](F:X→S₀)(hF:Continuous F)
variable {Z:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys Z N P h)(L:LowSystem H)(q:X→Z)(hq:IsProperMap q)
variable (hL:∀i x,q x∈O H L (some (phase i))→F x∈islandRegion Q G i)

def near : Option (Isl Q G)→Set X
  | none=>q⁻¹'O H L none
  | some J=>(q⁻¹'O H L (some (phase J.1)))∩F⁻¹'J.2.val

include hG hF hq in
theorem actual_near_open(e:Option (Isl Q G)):IsOpen (near Q G F H L q e):=by
  cases e with
  | none=>exact (Oopen H L _).preimage hq.continuous
  | some J=>
    exact ((Oopen H L _).preimage hq.continuous).inter
      ((actual_island_component_open Q G hG J).preimage hF)

theorem actual_near_disjoint:Pairwise (Disjoint on near Q G F H L q):=by
  intro i j hne
  apply disjoint_left.2
  intro x hi hj
  cases i with
  | none=>
    cases j with
    | none=>exact hne rfl
    | some J=>exact disjoint_left.1 (Odisj H L (by simp: (none:Option (Fin p))≠some (phase J.1))) hi hj.1
  | some I=>
    cases j with
    | none=>exact disjoint_left.1 (Odisj H L (by simp: some (phase I.1)≠(none:Option (Fin p)))) hi.1 hj
    | some J=>exact hne (congrArg some (actual_component_mark_unique Q G I J hi.2 hj.2))

include hL in
def markedEnds : MarkedEnds X (Isl Q G) where
  near:=near Q G F H L q
  openNear:=actual_near_open Q G hG F hF H L q hq
  disj:=actual_near_disjoint Q G F H L q
  core:=q⁻¹'PrimitiveActualLowSystem.K H L
  compact:=hq.isCompact_preimage (Kcompact H L)
  exhaust:=by
    intro x hx
    have hX:q x∉PrimitiveActualLowSystem.K H L:=hx
    have hCov:(PrimitiveActualLowSystem.K H L)ᶜ⊆⋃i,O H L i:=by
      rw[PrimitiveActualLowSystem.K,compl_compl]
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hCov hX)
    cases i with
    | none=>exact mem_iUnion.2 ⟨none,hi⟩
    | some j=>
      let i:=ZMod.finEquiv p j
      have he:phase i=j:=(ZMod.finEquiv p).symm_apply_apply j
      have hi':q x∈O H L (some (phase i)):=he.symm ▸ hi
      obtain ⟨J,hJ,hxJ⟩:=actual_island_component_at Q G i (F x) (hL i x hi')
      exact mem_iUnion.2 ⟨some J,⟨hJ.symm ▸ hi',hxJ⟩⟩

theorem actual_marked_end_inside(e:Isl Q G):
    MapsTo F (near Q G F H L q (some e)) e.2.val:=fun _ hz=>hz.2

theorem actual_near_deck(T:S₀≃ₜS₀)(hT:∀z,G (T z)=G z)
    (V:X≃ₜX)(hV:∀x,F (V x)=T (F x))(hP:∀x,q (V x)=q x)
    (f:Isl Q G→Isl Q G)(hf:∀J,(f J).1=J.1)
    (hf':∀J,(f J).2.val=T '' J.2.val):
    ∀i x,x∈near Q G F H L q i→V x∈near Q G F H L q (i.map f):=by
  rintro (_|J) x hx
  · change q (V x)∈O H L none
    rwa[hP]
  · change q (V x)∈O H L (some (phase (f J).1))∧F (V x)∈(f J).2.val
    rw[hP,hV,hf',hf]
    exact ⟨hx.1,mem_image_of_mem _ hx.2⟩

end GeneralMultibrot.ActualALSewnUpperMarkedEnds
