/- Step3 retains the actual terminal compact island identity, not
an arbitrary outer-boundary escape. Both physically certified
families are inserted into the same finite sewn side registry. -/
module
public import GeneralMultibrot.ActualDLSewnFatThinRegistry
@[expose] public section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The actual terminal point hits a DIFFERENT compact island.
In particular, an arbitrary outer end is not charged this cost. -/
def actualOtherIslandFamily {ι:Type*}(U:Set ℂ)(K:ι→Set ℂ)(i:ι):Set (Curve Ipar ℂ):=
  {γ|∃(p q:ℂ)(β:Path p q)(βd:DifferentiableOn ℝ β.extend Ipar),
    p∈K i∧q∉K i∧q∈⋃k,K k∧(∀t∈Ioo (0:unitInterval) 1,β t∈U\⋃k,K k)∧γ=smoothCurve β.extend βd.continuousOn}
theorem actual_two_true_island_prefix_subcurve {ι:Type*}[Finite ι] {U:Set ℂ}
    (K:ι→Set ℂ)(hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j){g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar U){u v:ℝ}(hu:u∈Icc 0 1)(hv:v∈Icc 0 1)
    (hgu:g u∈K i)(hgv:g v∈K j):
    ∃β∈actualOtherIslandFamily U K i∪actualOtherIslandFamily U K j,
      Subcurve (smoothCurve g gd.continuousOn) β:=by
  have huv:u≠v:=fun he=>disjoint_left.1 (hDis hne) hgu (he.symm ▸ hgv)
  rcases lt_or_gt_of_ne huv with h|h
  · obtain ⟨k,_,p,q,β,βd,hp,hq,hqK,hqY,hβ,hSub⟩:=
      actual_different_island_affine_gap gc gd gm K hK hDis hne hu.1 h hv.2 hgu hgv
    exact ⟨smoothCurve β.extend βd.continuousOn,
      Or.inl ⟨p,q,β,βd,hp,hqK,mem_iUnion.2 ⟨k,hq⟩,hβ,rfl⟩,hSub⟩
  · obtain ⟨k,_,p,q,β,βd,hp,hq,hqK,hqY,hβ,hSub⟩:=
      actual_different_island_affine_gap gc gd gm K hK hDis hne.symm hv.1 h hu.2 hgv hgu
    exact ⟨smoothCurve β.extend βd.continuousOn,
      Or.inr ⟨p,q,β,βd,hp,hqK,mem_iUnion.2 ⟨k,hq⟩,hβ,rfl⟩,hSub⟩

/-- True two-source Step3 upper width, once the actual two
peripheral annular bounds have been derived. -/
theorem actual_two_true_island_prefix_family_budget {ι:Type*}[Finite ι] {U:Set ℂ}
    (K:ι→Set ℂ)(hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
      Continuous g∧MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn∧
      ∃u∈Icc (0:ℝ) 1,∃v∈Icc (0:ℝ) 1,g u∈K i∧g v∈K j)
    {M₀ M₁:ℝ}(h0:0≤M₀)(h1:0≤M₁)
    (hW₀:width volume (actualOtherIslandFamily U K i)≤ENNReal.ofReal M₀)
    (hW₁:width volume (actualOtherIslandFamily U K j)≤ENNReal.ofReal M₁):
    width volume Γ≤ENNReal.ofReal (M₀+M₁):=by
  have hLo:width volume Γ≤width volume
      (actualOtherIslandFamily U K i∪actualOtherIslandFamily U K j):=by
    apply actual_subcurve_family_mono
    intro γ hγ
    obtain ⟨g,gd,gc,gm,rfl,u,hu,v,hv,hgu,hgv⟩:=hΓ γ hγ
    exact actual_two_true_island_prefix_subcurve K hK hDis hne gc gd gm hu hv hgu hgv
  exact hLo.trans ((actual_width_union_le _ _).trans ((add_le_add hW₀ hW₁).trans_eq
    (ENNReal.ofReal_add h0 h1).symm))

theorem actual_sewn_true_fat_thin_prefix_registry_smooth_when_missed 
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}(hM:0≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:width volume (actualOtherIslandFamily U K (thin 0))≤ENNReal.ofReal ((D:ℝ)*M))
    (G₁:width volume (actualOtherIslandFamily U K (thin 1))≤ENNReal.ofReal ((D:ℝ)*M))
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
    have hDM:0≤(D:ℝ)*M:=mul_nonneg (Nat.cast_nonneg D) hM
    have hPaths:∀γ∈C,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
      Continuous g∧MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn∧
      ∃u∈Icc (0:ℝ) 1,∃v∈Icc (0:ℝ) 1,g u∈K (thin 0)∧g v∈K (thin 1):=by
      intro γ hγ
      obtain ⟨P,⟨u,hu,hgu⟩,⟨v,hv,hgv⟩⟩:=hγ
      exact ⟨P.g,P.diff,P.continuous,P.maps,P.curve,u,hu,v,hv,hgu,hgv⟩
    have h:=actual_two_true_island_prefix_family_budget K hK hDis hThin C hPaths hDM hDM G₀ G₁
    convert h using 2 <;> ring
  refine ⟨A,C,fun i=>(Z (eqv.symm i).1).family_smooth_in (eqv.symm i).2,
    bothIslandPrefixes_smooth_in U K _ _,fun i=>(Z (eqv.symm i).1).family_bound hM (eqv.symm i).2,hCW,?_⟩
  intro γ hγ
  obtain ⟨P,G⟩:=hΓ γ hγ
  rcases actual_sewn_fat_thin_prefix_classification_when_missed Z F K thin P G with h|⟨i,δ,hδ,hSub⟩
  · exact ⟨γ,Or.inl ⟨P,h 0,h 1⟩,actual_subcurve_refl γ⟩
  · exact ⟨δ,Or.inr (mem_iUnion.2 ⟨eqv i,by simpa [A] using hδ⟩),hSub⟩


theorem actual_selected_sewn_true_fat_thin_prefix_registry_when_missed 
    {B:ℝ}{q f:ℂ→ℂ}{U Kold:Set ℂ}
    (L:MarkedInitialLift B q f U)(hUc:IsCompact (closure U))(hKold:IsCompact Kold)(hKoldU:Kold⊆U)
    (R:RingCoordinates U Kold)
    {M:ℝ}{Dmax m:ℕ}(hM:0≤M)(hR:R.h⁻¹≤M)
    {ι κ:Type}[Fintype ι][Finite κ]
    (Z:ι→SewnStandardObstacleData U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)
    (hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (thin:Fin 2→κ)(hThin:thin 0≠thin 1)
    {D:ℕ}(G₀:width volume (actualOtherIslandFamily U K (thin 0))≤ENNReal.ofReal ((D:ℝ)*M))
    (G₁:width volume (actualOtherIslandFamily U K (thin 1))≤ENNReal.ofReal ((D:ℝ)*M))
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
  obtain ⟨A,C,hAS,hCS,hA,hC,hPrior⟩:=actual_sewn_true_fat_thin_prefix_registry_smooth_when_missed hM Z F K hK hDis thin hThin
    G₀ G₁ (selectedCompletePrefixSourceFamily L Kold Γ) hFull
  have hC':width volume C≤ENNReal.ofReal (2*(D:ℝ)*(M+1)):=
    hC.trans (ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤(D:ℝ) by positivity]))
  exact actual_selected_original_prefix_registry L hUc hKold hKoldU R hM (by positivity) hR
    A hCS hAS hA hC' Γ hΓ hPrior


end GeneralMultibrot.ActualDLRealAttachment
