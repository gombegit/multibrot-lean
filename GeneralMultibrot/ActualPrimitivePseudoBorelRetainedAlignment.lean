/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoEarlyRawExhaustion
public import GeneralMultibrot.PrimitiveBorelRetainedOrdinals
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
open GeneralMultibrot.ActualPrimitivePseudoFullContactStrata GeneralMultibrot.PrimitiveBorelOpenContactTimes
open GeneralMultibrot.ActualPrimitivePseudoGoodLeaves GeneralMultibrot.ActualPrimitivePseudoContactExterior
open GeneralMultibrot.ActualPrimitivePseudoRawClassBorel GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoRetainedRawAlignment GeneralMultibrot.ActualPrimitivePseudoEarlyRawExhaustion
open GeneralMultibrot.PrimitiveBorelRetainedOrdinals
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoBorelRetainedAlignment
set_option maxHeartbeats 3600000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "Leaf"=>Q.W.data.Leaf
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "Yₙ"=>sourceExterior Q
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Kₙ" => (fun j : Fin Q.q₀ => closure (Subtype.val (Q.e j)))
local notation "W"=>Q.W.data.W
def primSet : Set (Fin Q.q₀):=Q.e ⁻¹' range ((Q.M.actualTower hd).prim (τ*p))
local notation "Prim"=>primSet Q

def freeNT (ℓ:Leaf)(k:ℕ):Prop:=rawFree Q k ℓ∧¬rawTriv Q k ℓ

def rawTerminal (ℓ:Leaf)(k:ℕ):Prop:=freeNT Q ℓ k∧
    (endAt Q (k+1) ℓ=none∨∃i∈Prim,endAt Q (k+1) ℓ=some i)

theorem free_nt_meas (k:ℕ):MeasurableSet {ℓ|freeNT Q ℓ k}:=
  (actual_raw_free_meas Q k).inter (raw_triv_meas Q k).compl

theorem raw_terminal_meas (k:ℕ):MeasurableSet {ℓ|rawTerminal Q ℓ k}:=by
  have he:{ℓ|rawTerminal Q ℓ k}={ℓ|freeNT Q ℓ k}∩
    ((endAt Q (k+1) ⁻¹' {none})∪⋃i:{i:Fin Q.q₀// i∈Prim},endAt Q (k+1) ⁻¹' {some i.val}):=by
    ext ℓ;simp [rawTerminal]
  rw [he]
  exact (free_nt_meas Q k).inter (((actual_end_at_meas Q (k+1)) (measurableSet_singleton none)).union
    (MeasurableSet.iUnion fun i=>(actual_end_at_meas Q (k+1)) (measurableSet_singleton (some i.val))))

def retainedRank (ℓ:Leaf)(j:Fin ((W ℓ).n)):ℕ:=(actual_retained_raw_rank Q ℓ j).choose

theorem retained_rank_spec (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    ∃hk:rawFree Q (retainedRank Q ℓ j) ℓ,
      sortedTime Q (retainedRank Q ℓ j) ℓ=(W ℓ).left j∧
      sortedTime Q (retainedRank Q ℓ j+1) ℓ=(W ℓ).right j∧
      endAt Q (retainedRank Q ℓ j) ℓ=some ((W ℓ).src j)∧
      endAt Q (retainedRank Q ℓ j+1) ℓ=(W ℓ).tgt j∧
      rawPath Q (retainedRank Q ℓ j) ℓ hk=((W ℓ).seg j).γ∧¬rawTriv Q (retainedRank Q ℓ j) ℓ:=
  (actual_retained_raw_rank Q ℓ j).choose_spec

theorem sorted_rank_le (ℓ:Leaf){i j:ℕ}
    (hi:i<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card)
    (hj:j<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card)(hij:i≤j):
    sortedTime Q i ℓ≤sortedTime Q j ℓ:=by
  rw [actual_raw_contact_rank Q i ℓ hi,actual_raw_contact_rank Q j ℓ hj]
  exact (Finset.orderEmbOfFin _ rfl).monotone hij

theorem sorted_rank_eq (ℓ:Leaf){i j:ℕ}
    (hi:i<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card)
    (hj:j<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card)
    (hEq:sortedTime Q i ℓ=sortedTime Q j ℓ):i=j:=by
  rw [actual_raw_contact_rank Q i ℓ hi,actual_raw_contact_rank Q j ℓ hj] at hEq
  exact congrArg Fin.val ((Finset.orderEmbOfFin _ rfl).injective hEq)

theorem retained_rank_strict (ℓ:Leaf):StrictMono (retainedRank Q ℓ):=by
  intro i j hij
  obtain ⟨hi,hLi,hRi,_,_,_,_⟩:=retained_rank_spec Q ℓ i
  obtain ⟨hj,hLj,_,_,_,_,_⟩:=retained_rank_spec Q ℓ j
  have hi':retainedRank Q ℓ i<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=
    (Nat.lt_succ_self _).trans (actual_raw_rank_valid Q _ _ hi)
  have hj':retainedRank Q ℓ j<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=
    (Nat.lt_succ_self _).trans (actual_raw_rank_valid Q _ _ hj)
  by_contra! hle
  have he:=sorted_rank_le Q ℓ hj' hi' hle
  rw [hLj,hLi] at he
  exact (((W ℓ).bounds i).2.1.trans_le ((W ℓ).order i j hij)).not_ge he

theorem actual_retained_terminal_iff (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    rawTerminal Q ℓ (retainedRank Q ℓ j)↔j.val+1=(W ℓ).n:=by
  obtain ⟨hk,_,_,_,hT,_,hNT⟩:=retained_rank_spec Q ℓ j
  unfold rawTerminal freeNT
  rw [hT]
  constructor
  · rintro ⟨_,hTerm⟩
    by_contra hne
    have hj:j.val+1<(W ℓ).n:=by have:=j.isLt;omega
    let j':Fin ((W ℓ).n):=⟨j.val+1,hj⟩
    have hCh: (W ℓ).tgt j=some ((W ℓ).src j'):=(W ℓ).chain j j' rfl
    have hPr: (W ℓ).src j'∉Prim:=(W ℓ).trim j' (by dsimp [j'];omega)
    rw [hCh] at hTerm
    rcases hTerm with h|⟨i,hi,h⟩
    · cases h
    · exact hPr (Option.some.inj h ▸ hi)
  · intro hj
    have hLast:j=(⟨(W ℓ).n-1,by have:=(W ℓ).pos;omega⟩:Fin ((W ℓ).n)):=Fin.ext (by change j.val=(W ℓ).n-1;omega)
    exact ⟨⟨hk,hNT⟩,hLast.symm ▸ (W ℓ).terminal⟩

/-- Retained exact finite set, not just Borel overcount. -/
theorem actual_retained_raw_set (ℓ:Leaf)(k:ℕ):
    retained (freeNT Q) (rawTerminal Q) ℓ k↔k∈range (retainedRank Q ℓ):=by
  let jLast:Fin ((W ℓ).n):=⟨(W ℓ).n-1,by have:=(W ℓ).pos;omega⟩
  let kLast:=retainedRank Q ℓ jLast
  have hLast:rawTerminal Q ℓ kLast:=(actual_retained_terminal_iff Q ℓ jLast).2 (by dsimp [jLast];have:=(W ℓ).pos;omega)
  obtain ⟨hKL,_,hRight,_,_,_,_⟩:=retained_rank_spec Q ℓ jLast
  have hRLast:=actual_raw_rank_valid Q _ _ hKL
  have hEarly (v:ℕ)(hv:freeNT Q ℓ v)(hLe:v≤kLast):v∈range (retainedRank Q ℓ):=by
    have hV:=actual_raw_rank_valid Q _ _ hv.1
    have hEnd:sortedTime Q (v+1) ℓ≤(W ℓ).right jLast:=
      (sorted_rank_le Q ℓ hV hRLast (Nat.succ_le_succ hLe)).trans_eq hRight
    obtain ⟨j,hEq,_⟩:=actual_early_raw_exhausted Q v ℓ hv.1 hv.2 hEnd
    obtain ⟨hk,hLeft,_,_,_,_,_⟩:=retained_rank_spec Q ℓ j
    have hSame:retainedRank Q ℓ j=v:=sorted_rank_eq Q ℓ
      ((Nat.lt_succ_self _).trans (actual_raw_rank_valid Q _ _ hk))
      ((Nat.lt_succ_self _).trans hV) (hLeft.trans hEq.symm)
    exact ⟨j,hSame⟩
  constructor
  · intro h
    have hLe:k≤kLast:=by by_contra! hl;exact h.2 kLast hl hLast
    exact hEarly k h.1 hLe
  · rintro ⟨j,rfl⟩
    obtain ⟨hk,_,_,_,_,_,hNT⟩:=retained_rank_spec Q ℓ j
    refine ⟨⟨hk,hNT⟩,?_⟩
    intro v hv hTerm
    have hLe':retainedRank Q ℓ j≤kLast:=(retained_rank_strict Q ℓ).monotone (by change j.val≤(W ℓ).n-1;have:=j.isLt;omega)
    obtain ⟨i,hi⟩:=hEarly v hTerm.1 (hv.le.trans hLe')
    have hLt:i<j:=(retained_rank_strict Q ℓ).lt_iff_lt.1 (hi.symm ▸ hv)
    have he:rawTerminal Q ℓ (retainedRank Q ℓ i):=hi.symm ▸ hTerm
    have hE: i.val+1=(W ℓ).n:=(actual_retained_terminal_iff Q ℓ i).1 he
    have hJ:=j.isLt
    have hI:i.val<j.val:=hLt
    omega

/-- The ordinal predicate at the true retained rank has exactly
the original finite ordinal, since strictly earlier retained raw
ranks are precisely the image of the finite ordinal initial set. -/
theorem actual_retained_ordinal (ℓ:Leaf)(j:Fin ((W ℓ).n)):
    ordinal (freeNT Q) (rawTerminal Q) ℓ j.val (retainedRank Q ℓ j):=by
  refine ⟨(actual_retained_raw_set Q ℓ _).2 ⟨j,rfl⟩,?_⟩
  let g:=retainedRank Q ℓ
  let R:Finset ℕ:=(Finset.range (g j)).filter (retained (freeNT Q) (rawTerminal Q) ℓ)
  have he:R=(Finset.Iio j).image g:=by
    ext k
    change (k∈(Finset.range (g j)).filter (retained (freeNT Q) (rawTerminal Q) ℓ))↔_
    rw [Finset.mem_filter,Finset.mem_range,actual_retained_raw_set Q ℓ,Finset.mem_image]
    constructor
    · rintro ⟨hlt,⟨i,rfl⟩⟩
      exact ⟨i,Finset.mem_Iio.2 ((retained_rank_strict Q ℓ).lt_iff_lt.1 hlt),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(retained_rank_strict Q ℓ) (Finset.mem_Iio.1 hi),⟨i,rfl⟩⟩
  change R.card=j.val
  rw [he,Finset.card_image_of_injective _ (retained_rank_strict Q ℓ).injective,Fin.card_Iio]
end GeneralMultibrot.ActualPrimitivePseudoBorelRetainedAlignment
