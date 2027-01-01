/-
Fat/ thin registry with the precise source endpoint hypothesis:
only a MISSED fat petal requires its two outside attached sectors.
If the actual prefix ends on that petal (including y at the
attachment vertex), it already hits it and no exterior-sector
assertion is made.
-/
module
public import GeneralMultibrot.ActualDLFatThinOriginalRegistry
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

structure FatThinContactsWhenMissed {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι κ:Type*}(Z:ι→StandardObstacleData hd c U M Dmax m)
    (F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ):Prop where
  fat:∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1))
  thinPetal:∀j:Fin 2,(∀i:Fin 4,P.hits (Z (F i)).K)→
    ∃i:ι,(Z i).K⊆K (thin j)∧
      ∃a∈Icc (0:ℝ) 1,∃b∈Icc (0:ℝ) 1,a≠b∧Nonempty ((Z i).Endpoints (P.g a) (P.g b))

theorem actual_fat_thin_prefix_classification_when_missed {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι κ:Type*}
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)(G:FatThinContactsWhenMissed Z F K thin P):
    (∀j:Fin 2,P.hits (K (thin j)))∨
      ∃i:obstacleRegistryIndex Z,∃δ∈obstacleRegistryFamily Z i,Subcurve γ δ:=by
  classical
  by_cases hFat:∀i:Fin 4,P.hits (Z (F i)).K
  · by_cases hThin:∀j:Fin 2,P.hits (K (thin j))
    · exact Or.inl hThin
    · push_neg at hThin
      obtain ⟨j,hNo⟩:=hThin
      obtain ⟨i,hi,a,ha,b,hb,hne,⟨E⟩⟩:=G.thinPetal j hFat
      have hAvoid:∀t∈Ioo (min a b) (max a b),P.g t∉(Z i).K:=by
        intro t ht hK
        exact hNo ⟨t,⟨(le_min ha.1 hb.1).trans ht.1.le,ht.2.le.trans (max_le ha.2 hb.2)⟩,hi hK⟩
      obtain ⟨l,δ,hδ,hSub⟩:=(Z i).select hc P.continuous P.diff P.maps P.simple ha hb hne E hAvoid
      exact Or.inr ⟨⟨i,l⟩,δ,hδ,P.curve.symm ▸ hSub⟩
  · push_neg at hFat
    obtain ⟨i,hNo⟩:=hFat
    obtain ⟨E⟩:=G.fat i hNo
    have hAvoid:∀t∈Ioo (min (0:ℝ) 1) (max 0 1),P.g t∉(Z (F i)).K:=by
      intro t ht hK
      have ht':t∈Icc (0:ℝ) 1:=by
        have hI:t∈Ioo (0:ℝ) 1:=by simpa using ht
        exact Ioo_subset_Icc_self hI
      exact hNo ⟨t,ht',hK⟩
    have h0:(0:ℝ)∈Icc 0 1:=by simp
    have h1:(1:ℝ)∈Icc 0 1:=by simp
    obtain ⟨l,δ,hδ,hSub⟩:=(Z (F i)).select (a:=0) (b:=1) hc P.continuous P.diff P.maps P.simple
      h0 h1 zero_ne_one E hAvoid
    exact Or.inr ⟨⟨F i,l⟩,δ,hδ,P.curve.symm ▸ hSub⟩

/-- The true neighbor thin geometry retains the exact missed-fat
endpoint conditional. -/
theorem actual_fat_thin_contacts_when_missed_from_neighbors
    {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι κ:Type*}
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    (G:∀j:Fin 2,ThinNeighborRegistryData Z F (K (thin j)))
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)
    (hFat:∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1))):
    FatThinContactsWhenMissed Z F K thin P:=
  ⟨hFat,fun j h=>(G j).actual_thin_petal_from_hits hc P h⟩

theorem actual_fat_thin_prefix_registry_smooth_when_missed {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}(hM:0≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:IslandLocalCover (U\⋃k,K k) (K (thin 0)) D M)
    (G₁:IslandLocalCover (U\⋃k,K k) (K (thin 1)) D M)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃P:PhysicalPrefix U γ,FatThinContactsWhenMissed Z F K thin P):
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
  rcases actual_fat_thin_prefix_classification_when_missed hc Z F K thin P G with h|⟨i,δ,hδ,hSub⟩
  · exact ⟨γ,Or.inl ⟨P,h 0,h 1⟩,actual_subcurve_refl γ⟩
  · exact ⟨δ,Or.inr (mem_iUnion.2 ⟨eqv i,by simpa [A] using hδ⟩),hSub⟩

theorem actual_original_fat_thin_prefix_registry_when_missed {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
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
      ∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1)))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L Kold∪completePrefixFamily L Kold):
    ∃(A':Fin (Fintype.card (obstacleRegistryIndex Z))→Set (Curve Ipar ℂ))
      (C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((2*(D:ℝ)+1)*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  have hFull:∀γ∈completePrefixSourceFamily L Kold,∃P:PhysicalPrefix U γ,FatThinContactsWhenMissed Z F K thin P:=by
    intro γ hγ
    obtain ⟨P,hP⟩:=hFat γ hγ
    exact ⟨P,actual_fat_thin_contacts_when_missed_from_neighbors hc Z F K thin G P hP⟩
  obtain ⟨A,C,hAS,hCS,hA,hC,hPrior⟩:=actual_fat_thin_prefix_registry_smooth_when_missed hc hM Z F K hK hDis thin hThin
    G₀ G₁ (completePrefixSourceFamily L Kold) hFull
  have hC':width volume C≤ENNReal.ofReal (2*(D:ℝ)*(M+1)):=
    hC.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤(D:ℝ) by positivity]))
  exact actual_original_prefix_registry_from_full_lifts L hUc hKold hKoldU R hM (by positivity) hR
    A hCS hAS hA hC' hPrior Γ hΓ

end GeneralMultibrot.ActualDLRealAttachment
