/- True finite measurable partition into full marked route classes for
literal harmonic walks. The total count is a uniform function only of
physical island count and actual planar rank, unrestricted visits.
This uses actual prefix and terminal classes, not symbolic itineraries. -/
module
public import GeneralMultibrot.ActualHarmonicRouteTupleCount
public import GeneralMultibrot.ActualMeasuredAnnularLeaves

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped Classical Finset ENNReal
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualRimRouteClassMeasurable GeneralMultibrot.ActualHarmonicRouteTupleCount
namespace GeneralMultibrot.ActualFullHarmonicRoutePartition
set_option maxHeartbeats 9000000

variable {Λ Isl:Type} {A:Arch ℂ Isl}

def itinerarySet (Z:Sys A Λ) (k:ℕ) (I:Fin k→Isl):Set Λ:=
  {x|Z.Hits x k∧¬Z.Hits x (k+1)∧∀i:Fin k,Z.v x (Z.M x (i+1))=some (I i)}

def routeTuple (Z:Sys A Λ) (B:Rim A) (k:ℕ) (x:Λ):Fin k→Set Λ×Set Λ:=
  fun i=>(Z.pcls B (i+1) x,Z.lcls B (i+1) x)

def routeCell (Z:Sys A Λ) (B:Rim A) (k:ℕ) (I:Fin k→Isl) (Q:Fin k→Set Λ×Set Λ):Set Λ:=
  {x|x∈itinerarySet Z k I∧routeTuple Z B k x=Q}

def itineraryCells (Z:Sys A Λ) (B:Rim A) (k:ℕ) (I:Fin k→Isl):Set (Set Λ):=
  (routeCell Z B k I) '' (routeTuple Z B k '' itinerarySet Z k I)

def RouteTag (Isl:Type) (s:ℕ):Type:=Σ k:Fin (s+1),Fin k→Isl

/-- Literal hit existence is exactly the count of genuinely visited
islands in the full walk. -/
theorem hits_iff_card (Z:Sys A Λ) (x:Λ) (k:ℕ):Z.Hits x k↔k+1≤#(met (Z.v x) (Z.len x)):=by
  constructor
  · rintro ⟨n,hn,h⟩;exact h.trans (Finset.card_le_card (met_mono _ hn))
  · intro h;exact ⟨Z.len x,le_rfl,h⟩

/-- Each true full physical walk starts at a specified island and
ends at a different specified island. Its unique exact first-hit
length is positive and bounded by the number of islands. -/
theorem actual_exact_itinerary [Fintype Isl] (Z:Sys A Λ) {R J:Isl} (hRJ:R≠J) (x:Λ)
    (hR:Z.v x 0=some R) (hJ:Z.v x (Z.len x)=some J):
    ∃k:Fin (Fintype.card Isl+1),1≤k.val∧∃I:Fin k→Isl,x∈itinerarySet Z k I:=by
  classical
  let F:=met (Z.v x) (Z.len x)
  have hRm:R∈F:=mem_met.2 ⟨0,Nat.zero_le _,hR⟩
  have hJm:J∈F:=mem_met.2 ⟨Z.len x,le_rfl,hJ⟩
  have h2:2≤F.card:=Finset.one_lt_card.2 ⟨R,hRm,J,hJm,hRJ⟩
  have hBound:F.card≤Fintype.card Isl:=Finset.card_le_univ _
  let k:=F.card-1
  have hk:1≤k:=by dsimp [k];omega
  let K:Fin (Fintype.card Isl+1):=⟨k,by dsimp [k];omega⟩
  have hHit:Z.Hits x k:=(hits_iff_card Z x k).2 (by change k+1≤F.card;dsimp [k];omega)
  have hNo:¬Z.Hits x (k+1):=by
    rw [hits_iff_card];change ¬ (k+1+1≤F.card);dsimp [k];omega
  have hLabels(i:Fin K):∃I:Isl,Z.v x (Z.M x (i+1))=some I:=by
    have hH:Z.Hits x (i+1):=hHit.mono (by have :=i.2;change i.val<k at this;omega)
    obtain ⟨I,hI,_⟩:=hit_new (show 1 ≤ (i:ℕ)+1 from Nat.succ_pos _) hH.ex
    exact ⟨I,hI⟩
  choose I hI using hLabels
  exact ⟨K,hk,I,hHit,hNo,hI⟩

/-- Nonempty cells of exact ordered marked route tuples are pairwise
disjoint, across both different lengths and different ordered labels. -/
theorem route_cell_inter_eq {Z:Sys A Λ} {B:Rim A} {k l:ℕ} {I:Fin k→Isl} {J:Fin l→Isl}
    {P:Fin k→Set Λ×Set Λ} {Q:Fin l→Set Λ×Set Λ} {x:Λ}
    (hx:x∈routeCell Z B k I P) (hy:x∈routeCell Z B l J Q):
    routeCell Z B k I P=routeCell Z B l J Q:=by
  have hHitK:Z.Hits x k:=hx.1.1
  have hNoK:¬Z.Hits x (k+1):=hx.1.2.1
  have hHitL:Z.Hits x l:=hy.1.1
  have hNoL:¬Z.Hits x (l+1):=hy.1.2.1
  have hkl:k=l:=by
    rcases lt_trichotomy k l with h|h|h
    · exact False.elim (hNoK (hHitL.mono (by omega)))
    · exact h
    · exact False.elim (hNoL (hHitK.mono (by omega)))
  subst l
  have hI:I=J:=funext fun i=>Option.some.inj ((hx.1.2.2 i).symm.trans (hy.1.2.2 i))
  have hQ:P=Q:=hx.2.symm.trans hy.2
  subst J; subst Q; rfl

/-- Exact finite global measurable partition by actual marked route
classes. The coarse but uniform bound depends only on s actual islands
and the rank r of actual surfaces, not on the complexity of their shapes. -/
theorem actual_full_route_partition [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    [Fintype Isl] (Z:Sys A Λ) (B:Rim A) (κ:∀I,B.Cir I) (hκ:∀I,Subsingleton (B.Cir I))
    {R J:Isl} (hRJ:R≠J) (hR:∀x,Z.v x 0=some R) (hJ:∀x,Z.v x (Z.len x)=some J)
    (hSt:Measurable Z.st) (hRing:∀x,Z.st x∈range (B.ring R (κ R)).c)
    {r:ℕ} (hRank:∀T:Set Isl,R∉T→Gen r ↥(A.S T))
    (hIt:∀k:ℕ,1≤k→∀I:Fin k→Isl,MeasurableSet (itinerarySet Z k I)):
    let s:=Fintype.card Isl
    let b:=s+s+s*s*(3*r+3)
    ∃C:Set (Set Λ),C.encard≤((s+1)*s^s*(b*b)^s:ℕ)∧
      (∀S∈C,S.Nonempty∧MeasurableSet S∧
        ∃k:ℕ,1≤k∧k≤s∧∃I:Fin k→Isl,∃Q:Fin k→Set Λ×Set Λ,S=routeCell Z B k I Q)∧
      C.PairwiseDisjoint id∧⋃₀ C=univ:=by
  classical
  let s:=Fintype.card Isl
  let b:=s+s+s*s*(3*r+3)
  letI:Fintype (RouteTag Isl s):=by unfold RouteTag;infer_instance
  let T:Set (RouteTag Isl s):={a|1≤a.1.val}
  let F(a:RouteTag Isl s):Set (Set Λ):=itineraryCells Z B a.1 a.2
  let C:Set (Set Λ):=⋃a∈T,F a
  have hs:0<s:=Fintype.card_pos_iff.mpr ⟨R⟩
  have hb:1≤b:=by dsimp [b];omega
  have hTag:Fintype.card (RouteTag Isl s)≤(s+1)*s^s:=by
    rw [show Fintype.card (RouteTag Isl s)=∑k:Fin (s+1),Fintype.card (Fin k→Isl) from Fintype.card_sigma]
    calc
      _=∑k:Fin (s+1),s^k.val:=by simp [Fintype.card_fun,s]
      _≤∑_:Fin (s+1),s^s:=Finset.sum_le_sum fun k _=>Nat.pow_le_pow_right (by omega) (by have :=k.2;omega)
      _=(s+1)*s^s:=by simp [Nat.mul_comm]
  have hT:T.encard≤((s+1)*s^s:ℕ):=by
    refine (encard_mono (subset_univ T)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hTag
  have hCount(a:RouteTag Isl s)(ha:a∈T):(F a).encard≤((b*b)^s:ℕ):=by
    let k:=a.1.val
    let I:=a.2
    let M:=itinerarySet Z k I
    have hK:1≤k:=ha
    have hV:∀x∈M,∀y∈M,∀j,1≤j→j≤k→Z.v x (Z.M x j)=Z.v y (Z.M y j):=by
      intro x hx y hy j hj hjk
      let i:Fin k:=⟨j-1,by omega⟩
      have he:i.val+1=j:=by dsimp [i];omega
      exact (by simpa only [he] using (hx.2.2 i).trans (hy.2.2 i).symm)
    have hB:=actual_fixed_itinerary_tuple_count Z B κ hκ hK M (fun x _=>hR x) (fun x hx=>hx.1) hV hRank
    change (routeTuple Z B k '' M).encard≤((b*b)^k:ℕ) at hB
    have hC:(F a).encard≤(routeTuple Z B k '' M).encard:=encard_image_le _ _
    exact hC.trans (hB.trans (by exact_mod_cast (Nat.pow_le_pow_right (Nat.mul_pos hb hb) (show k≤s from by have :=a.1.2;omega))))
  refine ⟨C,encard_biUnion_le hT hCount,?_ ,?_ ,?_⟩
  · intro S hS
    obtain ⟨a,ha,hSa⟩:=mem_iUnion₂.1 hS
    obtain ⟨Q,⟨x,hx,he⟩,rfl⟩:=hSa
    have hK:1≤a.1.val:=ha
    have hV:∀x∈itinerarySet Z a.1 a.2,∀y∈itinerarySet Z a.1 a.2,∀j,1≤j→j≤a.1.val→Z.v x (Z.M x j)=Z.v y (Z.M y j):=by
      intro x hx y hy j hj hjk
      let i:Fin a.1:=⟨j-1,by omega⟩
      have he:i.val+1=j:=by dsimp [i];omega
      exact (by simpa only [he] using (hx.2.2 i).trans (hy.2.2 i).symm)
    have hMeas:=actual_measurable_route_class_tuple Z B (κ R) hSt hRing hK _ (hIt _ hK a.2)
      (fun x hx=>hx.1) hV (fun i=>(Q i).1) (fun i=>(Q i).2)
    have heSet:routeCell Z B a.1 a.2 Q={x|x∈itinerarySet Z a.1 a.2∧∀i:Fin a.1,Z.pcls B (i+1) x=(Q i).1∧Z.lcls B (i+1) x=(Q i).2}:=by
      ext y;constructor
      · rintro ⟨hy,he'⟩;exact ⟨hy,fun i=>⟨congrArg (fun f=>(f i).1) he',congrArg (fun f=>(f i).2) he'⟩⟩
      · rintro ⟨hy,he'⟩;exact ⟨hy,funext fun i=>Prod.ext (he' i).1 (he' i).2⟩
    exact ⟨⟨x,hx,he⟩,heSet.symm ▸ hMeas,_,hK,(by have :=a.1.2;omega),a.2,Q,rfl⟩
  · intro S hS S' hS' hNe
    apply disjoint_left.2
    intro x hx hy
    obtain ⟨a,ha,hSa⟩:=mem_iUnion₂.1 hS
    obtain ⟨a',ha',hSa'⟩:=mem_iUnion₂.1 hS'
    obtain ⟨Q,hQ,rfl⟩:=hSa
    obtain ⟨Q',hQ',rfl⟩:=hSa'
    exact hNe (route_cell_inter_eq hx hy)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk,I,hI⟩:=actual_exact_itinerary Z hRJ x (hR x) (hJ x)
    let a:RouteTag Isl s:=⟨k,I⟩
    let Q:=routeTuple Z B k x
    let S:=routeCell Z B k I Q
    have hMem:S∈F a:=⟨Q,⟨x,hI,rfl⟩,rfl⟩
    exact mem_sUnion.2 ⟨S,mem_iUnion₂.2 ⟨a,hk,hMem⟩,hI,rfl⟩

end GeneralMultibrot.ActualFullHarmonicRoutePartition
