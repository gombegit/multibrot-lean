/- Actual deck homeomorphism acts on true fine marked connected
components, with exactly the right-translation convention on their
physical monodromy labels. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
public import GeneralMultibrot.ActualPrimitiveGenericLocalFrameDeck
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoFrameDeck GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitiveGenericLocalFrameDeck
namespace GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1900000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
variable [lpc:LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]

theorem deck_region_image (σ:G₀)(i:ZMod p):deck hp₀ u σ '' region O u i=region O u i:=by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    change g₀ (deck hp₀ u σ v)∈C (τ:=τ) O i
    have he:g₀ (deck hp₀ u σ v)=g₀ v:=deck_projection (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u σ v
    rw[he]
    exact hv
  · intro hz
    obtain ⟨v,rfl⟩:∃v,deck hp₀ u σ v=z:=(deck hp₀ u σ).surjective z
    refine ⟨v,?_,rfl⟩
    change g₀ v∈C (τ:=τ) O i
    have he:g₀ (deck hp₀ u σ v)=g₀ v:=deck_projection (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u σ v
    rwa[←he]

def deckIsland (σ:G₀)(I:Isl O u):Isl O u:=by
  refine ⟨I.1,⟨deck hp₀ u σ '' I.2.val,?_⟩⟩
  obtain ⟨z,hz,hI⟩:=I.2.property
  have hZ:deck hp₀ u σ z∈region O u I.1:=by rw[←deck_region_image O hd u σ I.1];exact mem_image_of_mem _ hz
  refine ⟨deck hp₀ u σ z,hZ,?_⟩
  rw[hI,(deck hp₀ u σ).image_connectedComponentIn hz,deck_region_image O hd u]

theorem deck_island_one (I:Isl O u):deckIsland O hd u 1 I=I:=by
  cases I with
  | mk i V =>
    apply congrArg (fun a=>(⟨i,a⟩:Isl O u))
    apply Subtype.ext
    change deck hp₀ u 1 '' V.val=V.val
    rw[show (deck hp₀ u 1:S₀→S₀)=id from funext (deck_one hp₀ u),image_id]

theorem deck_island_mul (σ η:G₀)(I:Isl O u):
    deckIsland O hd u (σ*η) I=deckIsland O hd u σ (deckIsland O hd u η I):=by
  apply congrArg (fun a=>(⟨I.1,a⟩:Isl O u))
  apply Subtype.ext
  change deck hp₀ u (σ*η) '' I.2.val=deck hp₀ u σ '' (deck hp₀ u η '' I.2.val)
  rw[image_image]
  exact congrArg (fun f:S₀→S₀=>f '' I.2.val) (funext (deck_mul hp₀ u σ η))

def islandAction:MulAction G₀ (Isl O u) where
  smul:=deckIsland O hd u
  one_smul:=deck_island_one O hd u
  mul_smul:=deck_island_mul O hd u

theorem actual_fine_island_deck_label (i:ZMod p)(σ g:G₀):
    deckIsland O hd u σ (isl O hd u i g)=isl O hd u i (g*σ⁻¹):=by
  apply congrArg (fun a=>(⟨i,a⟩:Isl O u))
  apply Subtype.ext
  change deck hp₀ u σ '' connectedComponentIn (region O u i) (marked O hd u i g)=
    connectedComponentIn (region O u i) (marked O hd u i (g*σ⁻¹))
  rw[(deck hp₀ u σ).image_connectedComponentIn (marked_mem O hd u i g),deck_region_image O hd u]
  congr 1
  unfold marked
  exact actual_local_deck_marker (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i) σ g
end GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
