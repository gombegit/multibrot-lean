/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoGoodLeaves GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
open GeneralMultibrot.PrimitiveBorelOpenContactTimes GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoContactExterior GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
-- The finite labels carry the full discrete sigma algebra.
instance pseudoOptionFinMeasurableSpace (n:ℕ):MeasurableSpace (Option (Fin n)):=⊤
instance pseudoOptionFinMeasurableSingleton (n:ℕ):MeasurableSingletonClass (Option (Fin n)):=⟨fun _=>trivial⟩
set_option maxHeartbeats 2400000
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

theorem actual_source_end_closed (e:Option (Fin Q.q₀)):
    IsClosed (endBoundary Uₙ Kₙ e):=by
  cases e with
  | none=>exact Q.Cs.openU.isClosed_compl
  | some j=>exact isClosed_closure

theorem actual_source_end_disjoint :
    Pairwise (Disjoint on endBoundary Uₙ Kₙ):=by
  intro e f hef
  cases e with
  | none=>
    cases f with
    | none=>exact False.elim (hef rfl)
    | some j=>exact disjoint_left.2 (fun z hz hK=>hz (Q.Cs.sub j hK))
  | some j=>
    cases f with
    | none=>exact disjoint_left.2 (fun z hK hz=>hz (Q.Cs.sub j hK))
    | some i=>exact Q.Cs.disj j i (fun h=>hef (congrArg some h))

theorem actual_contact_has_unique_end (z:ℂ)(hz:pseudoSourceContact (τ:=τ) Q.O.outer z):
    ∃! e : Option (Fin Q.q₀),z∈endBoundary Uₙ Kₙ e:=by
  have he:∃e:Option (Fin Q.q₀),z∈endBoundary Uₙ Kₙ e:=by
    rcases hz with ⟨V,hV⟩|hU
    · let j:=Q.e.symm V
      refine ⟨some j,?_⟩
      change z∈closure (Q.e j).val
      dsimp [j];rw [Q.e.apply_symm_apply]
      exact frontier_subset_closure hV
    · refine ⟨none,?_⟩
      change z∉Uₙ
      change z∈frontier Uₙ at hU
      rw [frontier,Q.Cs.openU.interior_eq] at hU
      exact hU.2
  obtain ⟨e,he⟩:=he
  exact ⟨e,he,fun f hf=>by by_contra hne;exact disjoint_left.1 (actual_source_end_disjoint Q hne) hf he⟩

def endAt (k:ℕ)(ℓ:Leaf):Option (Fin Q.q₀):=
  if h:∃e:Option (Fin Q.q₀),safeEval Q (sortedTime Q k) ℓ∈endBoundary Uₙ Kₙ e
    then Classical.choose h else none

theorem actual_end_at_meas (k:ℕ):Measurable (endAt Q k):=by
  apply measurable_to_countable'
  intro e
  let E:Option (Fin Q.q₀)→Set Leaf:=fun f=>(safeEval Q (sortedTime Q k)) ⁻¹' endBoundary Uₙ Kₙ f
  have hm(f:Option (Fin Q.q₀)):MeasurableSet (E f):=
    (actual_source_end_closed Q f).measurableSet.preimage (safe_eval_meas Q _ (sorted_time_meas Q k))
  have he:(endAt Q k) ⁻¹' {e}=E e∪(if e=none then (⋃f,E f)ᶜ else ∅):=by
    ext ℓ
    simp only [mem_preimage,mem_singleton_iff,mem_union]
    by_cases hx:∃f,ℓ∈E f
    · change (if h:∃f,ℓ∈E f then Classical.choose h else none)=e↔_
      rw [dif_pos hx]
      have hn:ℓ∉(⋃f,E f)ᶜ:=fun h=>h (mem_iUnion.2 hx)
      have he':(Classical.choose hx)=e↔ℓ∈E e:=by
        constructor
        · intro h;exact h ▸ Classical.choose_spec hx
        · intro h
          by_contra hne
          exact disjoint_left.1 (actual_source_end_disjoint Q hne) (Classical.choose_spec hx) h
      rw [he']
      split <;> simp_all
    · change (if h:∃f,ℓ∈E f then Classical.choose h else none)=e↔_
      rw [dif_neg hx]
      have hne:ℓ∉E e:=fun h=>hx ⟨e,h⟩
      have hAll:ℓ∈(⋃f,E f)ᶜ:=fun h=>hx (mem_iUnion.1 h)
      split <;> simp_all [eq_comm]
  rw [he]
  refine (hm e).union ?_
  split
  · exact (MeasurableSet.iUnion hm).compl
  · exact MeasurableSet.empty

theorem actual_end_at (k:ℕ)(ℓ:Leaf)
    (hk:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card):
    Q.W.data.g ℓ (sortedTime Q k ℓ)∈endBoundary Uₙ Kₙ (endAt Q k ℓ):=by
  obtain ⟨hT,hC⟩:=actual_raw_contact Q k ℓ hk
  obtain ⟨f,hf,_⟩:=actual_contact_has_unique_end Q _ hC
  have hX:∃e:Option (Fin Q.q₀),safeEval Q (sortedTime Q k) ℓ∈endBoundary Uₙ Kₙ e:=⟨f,by rwa [safe_eval_eq Q _ ℓ hT]⟩
  rw [endAt,dif_pos hX]
  let e:=Classical.choose hX
  have h : safeEval Q (sortedTime Q k) ℓ∈endBoundary Uₙ Kₙ e:=Classical.choose_spec hX
  change Q.W.data.g ℓ (sortedTime Q k ℓ)∈endBoundary Uₙ Kₙ e
  exact Eq.mp (congrArg (fun z:ℂ=>z∈endBoundary Uₙ Kₙ e) (safe_eval_eq Q _ ℓ hT)) h

theorem actual_raw_path_low_tails (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):
    (∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→
      (gapPath (rawPath Q k ℓ hk) (actual_raw_path_free Q k ℓ hk) t:ℂ)∈Q.Ps (endAt Q k ℓ) '' S ε)∧
    ∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→
      (gapPath (rawPath Q k ℓ hk) (actual_raw_path_free Q k ℓ hk) t:ℂ)∈Q.Ps (endAt Q (k+1) ℓ) '' S ε:=by
  have hk1:=actual_raw_rank_valid Q k ℓ hk
  have hk0:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=by omega
  have h0:rawPath Q k ℓ hk 0=Q.W.data.g ℓ (sortedTime Q k ℓ):=by simp [rawPath]
  have h1:rawPath Q k ℓ hk 1=Q.W.data.g ℓ (sortedTime Q (k+1) ℓ):=by simp [rawPath]
  exact actual_gap_low_tails Q.Es _ (actual_raw_path_free Q k ℓ hk) _ _
    (h0.symm ▸ actual_end_at Q k ℓ hk0) (h1.symm ▸ actual_end_at Q (k+1) ℓ hk1)
end GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
