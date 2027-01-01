/-
Actual no-spiral fat/thin prefix registry with the literal smooth
source family fields, followed by the actual original-plane
bridge: complete marked source lifts are projected, failed lifts
are charged the earlier true peripheral annular width.
-/
module
public import GeneralMultibrot.ActualDLTruncatedOriginalRegistry
public import GeneralMultibrot.ActualDLThinRegistryContacts

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualDLWaveArcAssembly
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Strengthen the previous actual fat/thin registry by retaining
its literal smooth source domains for W3 projection. -/
theorem actual_fat_thin_prefix_registry_smooth {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}(hM:0≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:IslandLocalCover (U\⋃k,K k) (K (thin 0)) D M)
    (G₁:IslandLocalCover (U\⋃k,K k) (K (thin 1)) D M)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃P:PhysicalPrefix U γ,FatThinContacts Z F K thin P):
    ∃(A:Fin (Fintype.card (obstacleRegistryIndex Z))→Set (Curve Ipar ℂ))
      (C:Set (Curve Ipar ℂ)),
      (∀i,SmoothFamilyIn U (A i))∧SmoothFamilyIn U C∧
      (∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C≤ENNReal.ofReal (2*(D:ℝ)*M)∧
      ∀γ∈Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ:=by
  classical
  let eqv:=Fintype.equivFin (obstacleRegistryIndex Z)
  let A:Fin (Fintype.card (obstacleRegistryIndex Z))→Set (Curve Ipar ℂ):=
    fun i=>obstacleRegistryFamily Z (eqv.symm i)
  let C:=bothIslandPrefixes U K (thin 0) (thin 1)
  have hCW:width volume C≤ENNReal.ofReal (2*(D:ℝ)*M):=by
    apply actual_two_fixed_island_physical_prefix_budget K hK hDis hThin C ?_ hM G₀ G₁
    intro γ hγ
    obtain ⟨P,⟨u,hu,hgu⟩,⟨v,hv,hgv⟩⟩:=hγ
    exact ⟨P.g,P.diff,P.continuous,P.maps,P.curve,u,hu,v,hv,hgu,hgv⟩
  refine ⟨A,C,fun i=>(Z (eqv.symm i).1).family_smooth_in (eqv.symm i).2,
    bothIslandPrefixes_smooth_in U K _ _,fun i=>(Z (eqv.symm i).1).family_bound hM (eqv.symm i).2,hCW,?_⟩
  intro γ hγ
  obtain ⟨P,G⟩:=hΓ γ hγ
  rcases actual_fat_thin_prefix_classification hc Z F K thin P G with h|⟨i,δ,hδ,hSub⟩
  · exact ⟨γ,Or.inl ⟨P,h 0,h 1⟩,actual_subcurve_refl γ⟩
  · exact ⟨δ,Or.inr (mem_iUnion.2 ⟨eqv i,by simpa [A] using hδ⟩),hSub⟩

/-- All no-spiral original-physical earlier prefixes, including
failed earlier lifts, are classified into the actual fixed
registered side/crossing families. Geometry must only supply
the true source fat start/end sectors and true thin neighbor
data on the exact maximal marked full lifts. -/
theorem actual_original_fat_thin_prefix_registry {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {B:ℝ}{q f:ℂ→ℂ}{U Kold:Set ℂ}
    (L:MarkedInitialLift B q f U)(hUc:IsCompact (closure U))(hKold:IsCompact Kold)(hKoldU:Kold⊆U)
    (R:RingCoordinates U Kold)
    {M:ℝ}{Dmax m:ℕ}(hM:0≤M)(hR:R.h⁻¹≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:IslandLocalCover (U\⋃k,K k) (K (thin 0)) D M)
    (G₁:IslandLocalCover (U\⋃k,K k) (K (thin 1)) D M)
    (G:∀j:Fin 2,ThinNeighborRegistryData Z F (K (thin j)))
    (hFat:∀γ∈completePrefixSourceFamily L Kold,∃P:PhysicalPrefix U γ,
      ∀i,Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1)))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L Kold∪completePrefixFamily L Kold):
    ∃(A':Fin (Fintype.card (obstacleRegistryIndex Z))→Set (Curve Ipar ℂ))
      (C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((2*(D:ℝ)+1)*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  have hFull:∀γ∈completePrefixSourceFamily L Kold,∃P:PhysicalPrefix U γ,FatThinContacts Z F K thin P:=by
    intro γ hγ
    obtain ⟨P,hP⟩:=hFat γ hγ
    exact ⟨P,actual_fat_thin_contacts_from_thin_neighbors hc Z F K thin G P hP⟩
  obtain ⟨A,C,hAS,hCS,hA,hC,hPrior⟩:=actual_fat_thin_prefix_registry_smooth hc hM Z F K hK hDis thin hThin
    G₀ G₁ (completePrefixSourceFamily L Kold) hFull
  have hC':width volume C≤ENNReal.ofReal (2*(D:ℝ)*(M+1)):=
    hC.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤(D:ℝ) by positivity]))
  exact actual_original_prefix_registry_from_full_lifts L hUc hKold hKoldU R hM (by positivity) hR
    A hCS hAS hA hC' hPrior Γ hΓ

end GeneralMultibrot.ActualDLRealAttachment
