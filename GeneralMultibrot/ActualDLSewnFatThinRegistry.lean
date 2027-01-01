/-
Fat/ thin registry with the precise source endpoint hypothesis:
only a MISSED fat petal requires its two outside attached sectors.
If the actual prefix ends on that petal (including y at the
attachment vertex), it already hits it and no exterior-sector
assertion is made.
-/
module
public import GeneralMultibrot.ActualDLSewnObstacleRegistry
public import GeneralMultibrot.ActualDLFatThinMissedRegistry
public import GeneralMultibrot.ActualDLSelectedPrefixRegistry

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

theorem SewnStandardObstacleData.family_smooth_in {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    (Z:SewnStandardObstacleData U M Dmax m)(i:Z.RegistryIndex):
    SmoothFamilyIn U (Z.family i):=by
  intro γ hγ
  change Nonempty (ArcLift (shiftProj_diff (Z.B.chart.af.diff.comp Z.R.Rd Z.R.Rm) (i.2.val:ℤ)) (Z.u i.1) (Z.v i.1) m γ) at hγ
  obtain ⟨L⟩:=hγ
  let P:=shiftProj (Z.B.P∘Z.R.R) (i.2.val:ℤ)
  let g:ℝ→ℂ:=fun t=>P (ArcLift.g L t)
  have Pd:=shiftProj_diff (Z.B.chart.af.diff.comp Z.R.Rd Z.R.Rm) (i.2.val:ℤ)
  have gd:DifferentiableOn ℝ g Ipar:=(Pd.restrictScalars ℝ).comp L.gd L.gm
  have gm:MapsTo g Ipar U:=by
    intro t ht
    have hz:=CanonicalIdeal.add_mem (L.gm ht) (i.2.val:ℤ)
    exact (Z.B.chart.af.maps (Z.R.Rm hz)).1
  exact ⟨g,gd,gm,L.eq_curve⟩


abbrev sewnObstacleRegistryIndex {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type*}(Z:ι→SewnStandardObstacleData U M Dmax m):Type _:=
  Σ i:ι,(Z i).RegistryIndex

def sewnObstacleRegistryFamily {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type*}(Z:ι→SewnStandardObstacleData U M Dmax m)
    (j:sewnObstacleRegistryIndex Z):Set (Curve Ipar ℂ):=
  (Z j.1).family j.2


structure SewnFatThinContactsWhenMissed {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι κ:Type*}(Z:ι→SewnStandardObstacleData U M Dmax m)
    (F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ):Prop where
  fat:∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1))
  thinPetal:∀j:Fin 2,(∀i:Fin 4,P.hits (Z (F i)).K)→
    ∃i:ι,(Z i).K⊆K (thin j)∧
      ∃a∈Icc (0:ℝ) 1,∃b∈Icc (0:ℝ) 1,a≠b∧Nonempty ((Z i).Endpoints (P.g a) (P.g b))

theorem actual_sewn_fat_thin_prefix_classification_when_missed 
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι κ:Type*}
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)(G:SewnFatThinContactsWhenMissed Z F K thin P):
    (∀j:Fin 2,P.hits (K (thin j)))∨
      ∃i:sewnObstacleRegistryIndex Z,∃δ∈sewnObstacleRegistryFamily Z i,Subcurve γ δ:=by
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
      obtain ⟨l,δ,hδ,hSub⟩:=(Z i).select P.continuous P.diff P.maps P.simple ha hb hne E hAvoid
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
    obtain ⟨l,δ,hδ,hSub⟩:=(Z (F i)).select (a:=0) (b:=1) P.continuous P.diff P.maps P.simple
      h0 h1 zero_ne_one E hAvoid
    exact Or.inr ⟨⟨F i,l⟩,δ,hδ,P.curve.symm ▸ hSub⟩


theorem actual_sewn_obstacle_registry_card {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type}[Fintype ι](Z:ι→SewnStandardObstacleData U M Dmax m)
    {N:ℕ}(hN:∀i,(Z i).targetN≤N):
    Fintype.card (sewnObstacleRegistryIndex Z)≤Fintype.card ι*N*Dmax:=by
  rw [Fintype.card_sigma]
  calc
    ∑ i:ι,Fintype.card ((Z i).RegistryIndex)≤∑ _i:ι,N*Dmax:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact Nat.mul_le_mul (hN i) (Z i).dLe
    _=Fintype.card ι*N*Dmax:=by simp [Nat.mul_assoc]


theorem actual_sewn_fat_thin_prefix_registry_smooth_when_missed 
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}(hM:0≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:IslandLocalCover (U\⋃k,K k) (K (thin 0)) D M)
    (G₁:IslandLocalCover (U\⋃k,K k) (K (thin 1)) D M)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃P:PhysicalPrefix U γ,SewnFatThinContactsWhenMissed Z F K thin P):
    ∃(A:Fin (Fintype.card (sewnObstacleRegistryIndex Z))→Set (Curve Ipar ℂ))
      (C:Set (Curve Ipar ℂ)),
      (∀i,SmoothFamilyIn U (A i))∧SmoothFamilyIn U C∧
      (∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C≤ENNReal.ofReal (2*(D:ℝ)*M)∧
      ∀γ∈Γ,∃δ∈C∪⋃i,A i,Subcurve γ δ:=by
  classical
  let eqv:=Fintype.equivFin (sewnObstacleRegistryIndex Z)
  let A:Fin (Fintype.card (sewnObstacleRegistryIndex Z))→Set (Curve Ipar ℂ):=
    fun i=>sewnObstacleRegistryFamily Z (eqv.symm i)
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
  rcases actual_sewn_fat_thin_prefix_classification_when_missed Z F K thin P G with h|⟨i,δ,hδ,hSub⟩
  · exact ⟨γ,Or.inl ⟨P,h 0,h 1⟩,actual_subcurve_refl γ⟩
  · exact ⟨δ,Or.inr (mem_iUnion.2 ⟨eqv i,by simpa [A] using hδ⟩),hSub⟩


/-- True neighbor-sector transport of both fat hits in the same
sewn physical chart. The separating actual inverse-petal mark is
provided by original-plane continuum geometry and the cap homeomorphism;
this isolates the exact geometric input from the metric registry. -/
structure SewnThinNeighborRegistryData {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι:Type*}
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(W:Set ℂ) where
  left:Fin 4
  right:Fin 4
  separate:∀p∈(Z (F left)).K,∀q∈(Z (F right)).K,
    p≠q∧∃i:ι,(Z i).K⊆W∧Nonempty ((Z i).Endpoints p q)

theorem SewnThinNeighborRegistryData.actual_thin_petal_from_hits {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι:Type*}
    {Z:ι→SewnStandardObstacleData U M Dmax m}{F:Fin 4→ι}{W:Set ℂ}
    (T₀:SewnThinNeighborRegistryData Z F W)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)(hFat:∀i:Fin 4,P.hits (Z (F i)).K):
    ∃i:ι,(Z i).K⊆W∧∃a∈Icc (0:ℝ) 1,∃b∈Icc (0:ℝ) 1,a≠b∧Nonempty ((Z i).Endpoints (P.g a) (P.g b)):=by
  obtain ⟨a,ha,hPa⟩:=hFat T₀.left
  obtain ⟨b,hb,hPb⟩:=hFat T₀.right
  obtain ⟨hne,i,hi,hE⟩:=T₀.separate _ hPa _ hPb
  exact ⟨i,hi,a,ha,b,hb,fun he=>hne (congrArg P.g he),hE⟩

theorem actual_selected_sewn_fat_thin_prefix_registry_when_missed 
    {B:ℝ}{q f:ℂ→ℂ}{U Kold:Set ℂ}
    (L:MarkedInitialLift B q f U)(hUc:IsCompact (closure U))(hKold:IsCompact Kold)(hKoldU:Kold⊆U)
    (R:RingCoordinates U Kold)
    {M:ℝ}{Dmax m:ℕ}(hM:0≤M)(hR:R.h⁻¹≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:IslandLocalCover (U\⋃k,K k) (K (thin 0)) D M)
    (G₁:IslandLocalCover (U\⋃k,K k) (K (thin 1)) D M)
    (G:∀j:Fin 2,SewnThinNeighborRegistryData Z F (K (thin j)))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L Kold∪completePrefixFamily L Kold)
    (hFat:∀γ∈selectedCompletePrefixSourceFamily L Kold Γ,∃P:PhysicalPrefix U γ,
      ∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1)))
:
    ∃(A':Fin (Fintype.card (sewnObstacleRegistryIndex Z))→Set (Curve Ipar ℂ))
      (C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal ((2*(D:ℝ)+1)*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  have hFull:∀γ∈selectedCompletePrefixSourceFamily L Kold Γ,∃P:PhysicalPrefix U γ,SewnFatThinContactsWhenMissed Z F K thin P:=by
    intro γ hγ
    obtain ⟨P,hP⟩:=hFat γ hγ
    exact ⟨P,⟨hP,fun j h=>(G j).actual_thin_petal_from_hits P h⟩⟩
  obtain ⟨A,C,hAS,hCS,hA,hC,hPrior⟩:=actual_sewn_fat_thin_prefix_registry_smooth_when_missed hM Z F K hK hDis thin hThin
    G₀ G₁ (selectedCompletePrefixSourceFamily L Kold Γ) hFull
  have hC':width volume C≤ENNReal.ofReal (2*(D:ℝ)*(M+1)):=
    hC.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤(D:ℝ) by positivity]))
  exact actual_selected_original_prefix_registry L hUc hKold hKoldU R hM (by positivity) hR
    A hCS hAS hA hC' Γ hΓ hPrior


end GeneralMultibrot.ActualDLRealAttachment
