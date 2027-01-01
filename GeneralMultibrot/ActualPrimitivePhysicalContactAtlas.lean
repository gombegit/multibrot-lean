/- Genuine closed finite source contact atlas and continuous sorted contact strata. -/
module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Finset.Sort
public import GeneralMultibrot.ActualPrimitiveCertifiedMeasuredChain
@[expose] public section
set_option Elab.async false
section
/- Verbatim originally uncompiled PrimitiveBorelContactCounting SHA256 18c5064493a91da2409e7d3f2dd37356a2b86dfadc8dcbfccdcec5127223a64d. -/
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
namespace GeneralMultibrot.PrimitiveBorelContactCounting
set_option maxHeartbeats 2500000
variable {X T:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X]
    [MetricSpace T][CompactSpace T]
variable (C:Set (X×T))

def contactFiber(x:X):Set T:={t|(x,t)∈C}

def separatedEvent (n j:ℕ):Set X:=
  {x|∃f:Fin n→T,(∀i,(x,f i)∈C)∧∀i k,i≠k→1/(j+1:ℝ)≤dist (f i) (f k)}

/-- Fixed n and fixed strictly positive pairwise separation make
the existential witness set compact in its time coordinates. -/
theorem separated_event_closed(hC:IsClosed C)(n j:ℕ):IsClosed (separatedEvent C n j):=by
  let B:Set (X×(Fin n→T)):={q|(∀i,(q.1,q.2 i)∈C)∧∀i k,i≠k→1/(j+1:ℝ)≤dist (q.2 i) (q.2 k)}
  have hB:B=(⋂i:Fin n,(fun q:X×(Fin n→T)=>(q.1,q.2 i))⁻¹' C)∩
      ⋂i:Fin n,⋂k:{k:Fin n//i≠k},{q|1/(j+1:ℝ)≤dist (q.2 i) (q.2 k.val)}:=by ext q;simp [B]
  have hBcl:IsClosed B:=by
    rw [hB]
    refine (isClosed_iInter fun i=>hC.preimage (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))).inter ?_
    exact isClosed_iInter fun i=>isClosed_iInter fun k=>isClosed_le continuous_const
      (((continuous_apply i).comp continuous_snd).dist ((continuous_apply k.val).comp continuous_snd))
  have hProj:Prod.fst '' B=separatedEvent C n j:=by
    ext x
    constructor
    · rintro ⟨⟨_,f⟩,hf,rfl⟩;exact ⟨f,hf⟩
    · rintro ⟨f,hf⟩;exact ⟨(x,f),hf,rfl⟩
  rw [←hProj]
  exact isClosedMap_fst_of_compactSpace _ hBcl

lemma uniform_positive_finite {ι:Type*}[Finite ι](v:ι→ℝ)(hv:∀i,0<v i):
    ∃ε>0,∀i,ε≤v i:=by
  classical
  letI:=Fintype.ofFinite ι
  by_cases h:Nonempty ι
  · letI:=h
    let M:=Finset.univ.image v
    have hM:M.Nonempty:=by obtain ⟨i⟩:=h;exact ⟨v i,Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩⟩
    refine ⟨M.min' hM,?_,fun i=>Finset.min'_le _ _ (Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩)⟩
    obtain ⟨i,_,hi⟩:=Finset.mem_image.1 (Finset.min'_mem M hM)
    exact hi ▸ hv i
  · exact ⟨1,one_pos,fun i=>(h ⟨i⟩).elim⟩

/-- Cardinal lower events for a genuine closed contact relation are
Borel, even with tangencies and repeated visits. -/
theorem contact_count_measurable(hC:IsClosed C)(n:ℕ):
    MeasurableSet {x|(n:ℕ∞)≤(contactFiber C x).encard}:=by
  have hEq:{x|(n:ℕ∞)≤(contactFiber C x).encard}=⋃j:ℕ,separatedEvent C n j:=by
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf,hinj⟩:=(Set.le_encard_iff_exists_fin_injective (contactFiber C x) n).1 hx
      let v:(Sigma fun i:Fin n=>{k:Fin n//i≠k})→ℝ:=fun q=>dist (f q.1) (f q.2.val)
      obtain ⟨ε,hε,hV⟩:=uniform_positive_finite v (fun q=>dist_pos.2 fun h=>q.2.2 (hinj h))
      obtain ⟨j,hj⟩:=exists_nat_one_div_lt hε
      exact mem_iUnion.2 ⟨j,f,hf,fun i k hik=>hj.le.trans (hV ⟨i,k,hik⟩)⟩
    · intro hx
      obtain ⟨j,f,hf,hSep⟩:=mem_iUnion.1 hx
      apply (Set.le_encard_iff_exists_fin_injective (contactFiber C x) n).2
      refine ⟨f,hf,fun i k he=>?_⟩
      by_contra hn
      have h:=hSep i k hn
      rw [he,dist_self] at h
      exact not_le_of_gt (by positivity : (0:ℝ)<1/(j+1:ℝ)) h
  rw [hEq]
  exact MeasurableSet.iUnion fun j=>(separated_event_closed C hC n j).measurableSet

/-- Contacts at or before any given height, for arbitrary continuous
real height coordinate on the compact physical time slab. -/
theorem contact_prefix_count_measurable(hC:IsClosed C)(u:T→ℝ)(hu:Continuous u)(b:ℝ)(n:ℕ):
    MeasurableSet {x|(n:ℕ∞)≤{t∈contactFiber C x|u t≤b}.encard}:=by
  let D:Set (X×T):=C∩{z|u z.2≤b}
  have hD:IsClosed D:=hC.inter (isClosed_le (hu.comp continuous_snd) continuous_const)
  have he:{x|(n:ℕ∞)≤{t∈contactFiber C x|u t≤b}.encard}={x|(n:ℕ∞)≤(contactFiber D x).encard}:=rfl
  rw [he]
  exact contact_count_measurable D hD n
/-- Exact rank of a finite physically ordered list. No choice of
an enumeration can affect its sorted kth entry. -/
lemma finset_rank_le_iff (F:Finset ℝ)(k:ℕ)(b:ℝ):
    k+1≤(F.filter (·≤b)).card↔∃hk:k<F.card,F.orderEmbOfFin rfl ⟨k,hk⟩≤b:=by
  classical
  let G:=F.filter (·≤b)
  let E:=F.orderIsoOfFin rfl
  constructor
  · intro h
    have hk:k<F.card:=lt_of_lt_of_le (Nat.lt_of_succ_le h) (Finset.card_filter_le _ _)
    refine ⟨hk,?_⟩
    by_contra! hn
    let v:G→F:=fun z=>⟨z,(Finset.mem_filter.1 z.2).1⟩
    have hlt(z:G):((E.symm (v z)):ℕ)<k:=by
      by_contra! hh
      have hMon:E ⟨k,hk⟩≤v z:=E.monotone (show ⟨k,hk⟩≤E.symm (v z) from hh) |>.trans (le_of_eq (E.apply_symm_apply _))
      change (F.orderEmbOfFin rfl ⟨k,hk⟩:ℝ)≤(z:ℝ) at hMon
      exact not_lt_of_ge (hMon.trans (Finset.mem_filter.1 z.2).2) hn
    let f:G→Fin k:=fun z=>⟨E.symm (v z),hlt z⟩
    have hf:Injective f:=by
      intro x y hxy
      apply Subtype.ext
      have he:E.symm (v x)=E.symm (v y):=Fin.ext (congrArg (fun j:Fin k=>(j:ℕ)) hxy)
      exact congrArg (fun z:F=>(z:ℝ)) (E.symm.injective he)
    have hCard:Fintype.card G≤Fintype.card (Fin k):=Fintype.card_le_of_injective f hf
    simp only [Fintype.card_coe, Fintype.card_fin] at hCard
    change k+1≤G.card at h
    omega
  · rintro ⟨hk,hle⟩
    let f:Fin (k+1)→G:=fun j=>⟨F.orderEmbOfFin rfl ⟨j,j.isLt.trans_le (Nat.succ_le_of_lt hk)⟩,
      Finset.mem_filter.2 ⟨F.orderEmbOfFin_mem rfl _,
        ((F.orderEmbOfFin rfl).monotone (show (⟨j,j.isLt.trans_le (Nat.succ_le_of_lt hk)⟩:Fin F.card)≤⟨k,hk⟩ from Nat.le_of_lt_succ j.isLt)).trans hle⟩⟩
    have hf:Injective f:=by
      intro i j hij
      apply Fin.ext
      have he:(F.orderEmbOfFin rfl) (⟨i,i.isLt.trans_le (Nat.succ_le_of_lt hk)⟩:Fin F.card)=(F.orderEmbOfFin rfl) ⟨j,j.isLt.trans_le (Nat.succ_le_of_lt hk)⟩:=congrArg (fun z:G=>(z:ℝ)) hij
      exact congrArg (fun v:Fin F.card=>(v:ℕ)) ((F.orderEmbOfFin rfl).injective he)
    have hCard:Fintype.card (Fin (k+1))≤Fintype.card G:=Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_fin,Fintype.card_coe] using hCard

variable (u:T→ℝ)(hf:∀x:X,(contactFiber C x).Finite)

def contactHeights(x:X):Finset ℝ:=(hf x).toFinset.image u

/-- The literal kth physical contact; outside the existing finite
list keep a fixed arbitrary default. -/
def contactTime (k:ℕ)(default:ℝ)(x:X):ℝ:=
  if hk:k<(contactHeights C u hf x).card then
    (contactHeights C u hf x).orderEmbOfFin rfl ⟨k,hk⟩ else default

lemma filter_heights_encard (hu:Injective u)(x:X)(b:ℝ):
    (((contactHeights C u hf x).filter (·≤b)).card:ℕ∞)={t∈contactFiber C x|u t≤b}.encard:=by
  have he:((↑((contactHeights C u hf x).filter (·≤b)):Set ℝ))=u '' {t∈contactFiber C x|u t≤b}:=by
    ext v
    simp only [Finset.mem_coe,Finset.mem_filter,contactHeights,Finset.mem_image,Set.Finite.mem_toFinset,mem_image,mem_setOf_eq]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hv⟩;exact ⟨t,⟨ht,hv⟩,rfl⟩
    · rintro ⟨t,⟨ht,hv⟩,rfl⟩;exact ⟨⟨t,ht,rfl⟩,hv⟩
  rw [←Set.encard_coe_eq_coe_finsetCard,he,hu.encard_image]

/-- The actual sorted kth contact time is a measurable real
function, with the fixed default on leaves having fewer contacts.
Applied on successive compact slabs, these are the true measurable
retained contact boundaries (no arbitrary classical choices). -/
theorem actual_contact_time_measurable (hC:IsClosed C)(hu:Continuous u)(hInj:Injective u)
    (k:ℕ)(default:ℝ):Measurable (contactTime C u hf k default):=by
  have hCount:{x|(k+1:ℕ∞)≤(contactFiber C x).encard}= {x|k<(contactHeights C u hf x).card}:=by
    ext x
    have he:(((contactHeights C u hf x).card):ℕ∞)=(contactFiber C x).encard:=by
      have hEq:((↑(contactHeights C u hf x):Set ℝ))=u '' contactFiber C x:=by
        ext z;simp [contactHeights]
      rw [←Set.encard_coe_eq_coe_finsetCard,hEq,hInj.encard_image]
    rw [mem_setOf,mem_setOf,←he]
    exact_mod_cast (Nat.succ_le_iff.symm)
  have hEnough:MeasurableSet {x|k<(contactHeights C u hf x).card}:=by
    rw [←hCount]
    exact contact_count_measurable C hC (k+1)
  apply measurable_of_Iic
  intro b
  have he:contactTime C u hf k default ⁻¹' Iic b=
      {x|(k+1:ℕ∞)≤{t∈contactFiber C x|u t≤b}.encard}∪
      ({x|k<(contactHeights C u hf x).card}ᶜ∩{x|default≤b}):=by
    ext x
    have hfilt:=filter_heights_encard C u hf hInj x b
    rw [mem_preimage,mem_Iic,mem_union,mem_setOf,←hfilt,mem_inter_iff,mem_compl_iff,mem_setOf,mem_setOf]
    have hNat:((k+1:ℕ∞)≤(((contactHeights C u hf x).filter (·≤b)).card:ℕ∞))↔k+1≤((contactHeights C u hf x).filter (·≤b)).card:=by exact_mod_cast Iff.rfl
    rw [hNat,finset_rank_le_iff]
    by_cases h:k<(contactHeights C u hf x).card
    · simp [contactTime,h]
    · simp [contactTime,h]
  rw [he]
  refine (contact_prefix_count_measurable C hC u hu b (k+1)).union (hEnough.compl.inter ?_)
  by_cases hb:default≤b
  · simp [hb]
  · simp [hb]
end GeneralMultibrot.PrimitiveBorelContactCounting

namespace GeneralMultibrot.PrimitiveContactAtlas
open GeneralMultibrot.PrimitiveBorelContactCounting
variable {X T:Type*}[TopologicalSpace X][TopologicalSpace T][CompactSpace T]
variable (C:Set (X×T))
/-- On a stratum of leaf parameters where a specified compact time
window contains exactly one physical contact, the contact time is
continuous in the relative parameter topology. A closed graph and
compact time coordinate suffice; no transversality assumption at
the individual contact or differentiability of its time is needed. -/
theorem unique_contact_continuous {A:Set X}(hC:IsClosed C)(f:A→T)
    (hOne:∀x:A,∀t:T,((x: X),t)∈C↔t=f x):Continuous f:=by
  let D:Set (A×T):={(x,t)|((x:X),t)∈C}
  have hD:IsClosed D:=hC.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply continuous_iff_isClosed.2
  intro B hB
  let E:Set (A×T):=D∩Prod.snd ⁻¹' B
  have hE:IsClosed E:=hD.inter (hB.preimage continuous_snd)
  have he:f ⁻¹' B=Prod.fst '' E:=by
    ext x
    constructor
    · intro hx
      exact ⟨(x,f x),⟨(hOne x (f x)).2 rfl,hx⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨ht,hB⟩,rfl⟩
      have heq:t=f x:=(hOne x t).1 ht
      exact heq ▸ hB
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hE

end GeneralMultibrot.PrimitiveContactAtlas
end

section
/- Verbatim originally uncompiled ActualPrimitiveContactAtlas SHA256 e272138a8540466f584e346f949da995ccba9ffca5989f1141447b952573d72e. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveGoodLeaves GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PrimitiveBorelContactCounting GeneralMultibrot.PrimitiveContactAtlas
namespace GeneralMultibrot.ActualPrimitiveContactAtlas
set_option maxHeartbeats 2200000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}(O:Outer M)
variable {q:ℕ}(e:Fin q≃M.level (τ*p))
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c)^[N₀]

def actualFrontiers : Set ℂ:=(⋃i:Fin q,frontier (e i).val)∪frontier (F₀ ⁻¹' O.U)

theorem actual_frontiers_closed:IsClosed (actualFrontiers (τ:=τ) O e):=
  (isClosed_iUnion_of_finite fun _=>isClosed_frontier).union isClosed_frontier

theorem actual_frontiers_iff (z:ℂ):z∈actualFrontiers (τ:=τ) O e↔sourceContact (τ:=τ) O z:=by
  change (z∈(⋃i:Fin q,frontier (e i).val)∪frontier (F₀ ⁻¹' O.U))↔_
  rw [mem_union,mem_iUnion]
  constructor
  · rintro (⟨i,hi⟩|h)
    · exact Or.inl ⟨e i,hi⟩
    · exact Or.inr h
  · rintro (⟨Y,hY⟩|h)
    · exact Or.inl ⟨e.symm Y,by simpa using hY⟩
    · exact Or.inr h

variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)(j:Fin m)
variable (l r:ℝ)(hl:0<l)(hr:r<1)
local notation "X₀"=>Ioo (0:ℝ) (D.X j)
local notation "T₀"=>Icc l r

def windowLeaf (v:X₀×T₀):ℂ:=D.q j (((v.1:ℝ):ℂ)+((v.2:ℝ):ℂ)*I)

include hl hr in
theorem actual_window_leaf_continuous:Continuous (windowLeaf D j l r):=by
  let f:X₀×T₀→ℂ:=fun v=>((v.1:ℝ):ℂ)+((v.2:ℝ):ℂ)*I
  have hf:Continuous f:=by unfold f;fun_prop
  have hMaps(v:X₀×T₀):f v∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j):=
    GeneralMultibrot.CanonicalQuadCore.bx_pt v.1.property ⟨hl.trans_le v.2.property.1,v.2.property.2.trans_lt hr⟩
  exact (D.rect.hol j).continuousOn.comp_continuous hf hMaps

def actualWindowContact : Set (X₀×T₀):=windowLeaf D j l r ⁻¹' actualFrontiers (τ:=τ) O e

include hl hr in
theorem actual_window_contact_closed:IsClosed (actualWindowContact (τ:=τ) O e D j l r):=
  (actual_frontiers_closed O e).preimage (actual_window_leaf_continuous D j l r hl hr)

theorem actual_window_contact_iff (x:X₀)(t:T₀):
    (x,t)∈actualWindowContact (τ:=τ) O e D j l r↔sourceContact (τ:=τ) O (D.q j (((x:ℝ):ℂ)+((t:ℝ):ℂ)*I)):=
  actual_frontiers_iff O e _

include hl hr in
/-- Actual cardinal lower strata for any compact time window. -/
theorem actual_window_count_measurable (k:ℕ):
    MeasurableSet {x:X₀|(k:ℕ∞)≤(contactFiber (actualWindowContact (τ:=τ) O e D j l r) x).encard}:=
  contact_count_measurable _ (actual_window_contact_closed O e D j l r hl hr) k

include hl hr in
/-- A true relative stratum with exactly one physical contact in a
fixed compact window has a continuous contact coordinate. -/
theorem actual_unique_window_contact_continuous {S:Set X₀}(t:S→T₀)
    (hOne:∀x:S,∀u:T₀,((x:X₀),u)∈actualWindowContact (τ:=τ) O e D j l r↔u=t x):Continuous t:=
  unique_contact_continuous _ (actual_window_contact_closed O e D j l r hl hr) t hOne
end GeneralMultibrot.ActualPrimitiveContactAtlas
end

#check GeneralMultibrot.PrimitiveBorelContactCounting.actual_contact_time_measurable
#check GeneralMultibrot.ActualPrimitiveContactAtlas.actual_unique_window_contact_continuous
