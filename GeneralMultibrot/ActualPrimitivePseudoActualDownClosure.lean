/- The original factor coordinate carries genuine fine closed
islands into their literal physical inverse closed disk. The
entire enlarged component likewise maps into the corresponding
actual large downstairs component, with its same chosen fine mark. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualArch
public import GeneralMultibrot.ActualPrimitivePseudoGenericComponentTransport
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoGenericComponentTransport
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
namespace GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option Elab.async true
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "D₀"=>C (τ:=τ) O
variable [LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]

theorem actual_fine_down_closed (I:Isl O u){z:S₀}(hz:z∈closure I.2.val):
    (f₀ z:ℂ)∈closure (down O hd u I).val:=by
  let Q:S₀→ℂ:=fun w=>(f₀ w:ℂ)
  have hC:Continuous Q:=continuous_subtype_val.comp (factor_cont u)
  have hSub:Q '' I.2.val⊆(down O hd u I).val:=by
    rintro _ ⟨w,hw,rfl⟩
    exact actual_fine_down_membership O hd u I w hw
  exact closure_mono hSub (image_closure_subset_closure_image hC (mem_image_of_mem _ hz))

variable (B:ZMod p→Set (GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O))
theorem actual_large_down_membership (hB:∀i,D₀ i⊆B i) (I:Isl O u){z:S₀}(hz:z∈bigIsland D₀ B I):
    f₀ z∈connectedComponentIn (π₀⁻¹'B I.1) (f₀ (point D₀ I)):=by
  exact actual_factor_component_image (π:=π₀) (G:=g₀) (F:=f₀)
    (factor_cont u) (fun z=>projection_factor u z)
    (hB I.1 (point_mem D₀ I)) hz


local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd

/-- The deck acts on the actual closed fine island, not merely on
its interior label or on an arbitrary abstract ring. -/
theorem actual_deck_fine_closed (σ:G₀)(I:Isl O u):
    deck hp₀ u σ '' closure I.2.val=closure (deckIsland O hd u σ I).2.val:=by
  rw[(deck hp₀ u σ).image_closure]
  rfl

theorem actual_deck_big_island (hB:∀i,D₀ i⊆B i) (σ:G₀)(I:Isl O u):
    deck hp₀ u σ '' bigIsland D₀ B I=bigIsland D₀ B (deckIsland O hd u σ I):=by
  exact actual_enlarged_image_from_fine_image (G:=g₀) D₀ B hB (deck hp₀ u σ)
    (fun z=>deck_projection (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u σ z)
    I (deckIsland O hd u σ I) rfl rfl

end GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
