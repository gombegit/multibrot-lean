/-
Actual finite fat/thin DL prefix classification. Fat obstacles
must all be hit, or the true marked side escape gives a registry
arc. Then the two thin obstacles must both be hit, or one actual
inverse petal in the missed thin bush gives a true marked side
arc between genuine fat-hit positions. Finally the two-source
different-island crossing budget applies. The geometric input
is only actual contact positions/selected physical petal data.
-/
module
public import GeneralMultibrot.ActualDLObstacleRegistry
public import GeneralMultibrot.ActualDLPhysicalTwoIslandBudget
public import GeneralMultibrot.ActualDLVerifiedRecordGain

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

structure PhysicalPrefix (U:Set ℂ)(γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  continuous:Continuous g
  diff:DifferentiableOn ℝ g Ipar
  maps:MapsTo g Ipar U
  simple:InjOn g Ipar
  curve:γ=smoothCurve g diff.continuousOn

def PhysicalPrefix.hits {U:Set ℂ}{γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)(K:Set ℂ):Prop:=
  ∃t∈Icc (0:ℝ) 1,P.g t∈K

/-- Exact physical geometry for the no-spiral prior prefix. All
four fat obstacles have designated original start/end sectors.
If both neighbor fat hit positions are available, then the thin
bush has an actual inverse petal with those two distinct sectors.
This is furnished by the actual fat/ thin geometric cone (not
a supplied arc metric or path classification). -/
structure FatThinContacts {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι κ:Type*}(Z:ι→StandardObstacleData hd c U M Dmax m)
    (F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ):Prop where
  fat:∀i,Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1))
  thinPetal:∀j:Fin 2,(∀i:Fin 4,P.hits (Z (F i)).K)→
    ∃i:ι,(Z i).K⊆K (thin j)∧
      ∃a∈Icc (0:ℝ) 1,∃b∈Icc (0:ℝ) 1,a≠b∧Nonempty ((Z i).Endpoints (P.g a) (P.g b))

/-- Finite physical registry across all selected actual fat and
thin inverse petals, preserving each side/deck width bound. -/
abbrev obstacleRegistryIndex {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type*}(Z:ι→StandardObstacleData hd c U M Dmax m):Type _:=
  Σ i:ι,(Z i).RegistryIndex

def obstacleRegistryFamily {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type*}(Z:ι→StandardObstacleData hd c U M Dmax m)
    (j:obstacleRegistryIndex Z):Set (Curve Ipar ℂ):=
  (Z j.1).family j.2

/-- The exact geometric fat/ thin dichotomy produces a physical
prefix subcurve of a fixed registry class or both designated
actual thin-island hits. -/
theorem actual_fat_thin_prefix_classification {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι κ:Type*}
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)(G:FatThinContacts Z F K thin P):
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
    obtain ⟨E⟩:=G.fat i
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

/-- Real finite registry cardinality bound using actual selected
petal count, actual target side count and actual local degree. -/
theorem actual_obstacle_registry_card {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type}[Fintype ι](Z:ι→StandardObstacleData hd c U M Dmax m)
    {N:ℕ}(hN:∀i,(Z i).targetN≤N):
    Fintype.card (obstacleRegistryIndex Z)≤Fintype.card ι*N*Dmax:=by
  rw [Fintype.card_sigma]
  calc
    ∑ i:ι,Fintype.card ((Z i).RegistryIndex)≤∑ _i:ι,N*Dmax:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact Nat.mul_le_mul (hN i) (Z i).dLe
    _=Fintype.card ι*N*Dmax:=by simp [Nat.mul_assoc]

/-- Actual whole prefix family for the two final fine obstacles. -/
def bothIslandPrefixes {κ:Type*}(U:Set ℂ)(K:κ→Set ℂ)(i j:κ):Set (Curve Ipar ℂ):=
  {γ|∃P:PhysicalPrefix U γ,P.hits (K i)∧P.hits (K j)}

/-- Genuine family-to-registry decomposition with each literal
actual side class controlled by the wave inequality, and the
two-source whole crossing family controlled by the true local
physical return cover. No width or subcurve premise on Γ. -/
theorem actual_fat_thin_prefix_registry {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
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
  refine ⟨A,C,fun i=>(Z (eqv.symm i).1).family_bound hM (eqv.symm i).2,hCW,?_⟩
  intro γ hγ
  obtain ⟨P,G⟩:=hΓ γ hγ
  rcases actual_fat_thin_prefix_classification hc Z F K thin P G with h|⟨i,δ,hδ,hSub⟩
  · exact ⟨γ,Or.inl ⟨P,h 0,h 1⟩,actual_subcurve_refl γ⟩
  · exact ⟨δ,Or.inr (mem_iUnion.2 ⟨eqv i,by simpa [A] using hδ⟩),hSub⟩

end GeneralMultibrot.ActualDLRealAttachment
