/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoGoodLeaves GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
open GeneralMultibrot.PrimitiveBorelOpenContactTimes GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoContactExterior
set_option maxHeartbeats 2100000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]

theorem true_exterior_frontier_contact (z:ℂ)(hz:z∈frontier (sourceExterior Q)):
    pseudoSourceContact (τ:=τ) Q.O.outer z:=by
  have hXo:IsOpen (sourceExterior Q):=Q.Cs.openDomain
  have hcl:z∈closure (sourceExterior Q):=frontier_subset_closure hz
  have hn:z∉sourceExterior Q:=by
    rw [frontier, hXo.interior_eq] at hz
    exact hz.2
  by_cases hOuter:z∈frontier (F₀ ⁻¹' U)
  · exact Or.inr hOuter
  have hSub:sourceExterior Q⊆F₀ ⁻¹' U:=fun _ hz=>hz.1
  have hzcl:z∈closure (F₀ ⁻¹' U):=closure_mono hSub hcl
  have hUo:IsOpen (F₀ ⁻¹' U):=C.openU.preimage Q.smoothF.continuous
  have hzU:z∈F₀ ⁻¹' U:=by
    by_contra hNot
    exact hOuter (by rw [frontier,hUo.interior_eq];exact ⟨hzcl,hNot⟩)
  have hHole:z∈⋃j:Fin Q.q₀,closure (Q.e j).val:=by
    by_contra hNot
    exact hn ⟨hzU,hNot⟩
  obtain ⟨j,hj⟩:=mem_iUnion.1 hHole
  refine Or.inl ⟨Q.e j,?_⟩
  have hJo:IsOpen (Q.e j).val:=by
    obtain ⟨i,x,hx,he⟩:=(Q.e j).property
    rw [he];exact (Q.M.pre_open hd (τ*p) i).connectedComponentIn
  have hDis:sourceExterior Q⊆((Q.e j).val)ᶜ:=fun y hy hY=>hy.2 (mem_iUnion.2 ⟨j,subset_closure hY⟩)
  have hNot:z∉(Q.e j).val:=closure_minimal hDis hJo.isClosed_compl hcl
  rw [frontier,hJo.interior_eq]
  exact ⟨hj,hNot⟩

theorem true_contact_free_midpoint_exterior (ℓ:Q.W.data.Leaf){s t:ℝ}
    (hs:0<s)(ht:t<1)(hst:s<t)
    (hFree:∀u∈Ioo s t,¬pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ u))
    (hMid:Q.W.data.g ℓ ((s+t)/2)∈sourceExterior Q):
    ∀u∈Ioo s t,Q.W.data.g ℓ u∈sourceExterior Q:=by
  have hXo:IsOpen (sourceExterior Q):=Q.Cs.openDomain
  have hγ:ContinuousOn (Q.W.data.g ℓ) (Ioo s t):=
    (Q.W.data.smooth ℓ).continuousOn.mono (fun _ hu=>⟨hs.trans hu.1,hu.2.trans ht⟩)
  have hConn:IsPreconnected (Q.W.data.g ℓ '' Ioo s t):=isPreconnected_Ioo.image _ hγ
  have hUnion:Q.W.data.g ℓ '' Ioo s t⊆sourceExterior Q∪(closure (sourceExterior Q))ᶜ:=by
    rintro _ ⟨u,hu,rfl⟩
    by_cases h:Q.W.data.g ℓ u∈sourceExterior Q
    · exact Or.inl h
    · right
      intro hcl
      have hFr:Q.W.data.g ℓ u∈frontier (sourceExterior Q):=by
        rw [frontier,hXo.interior_eq];exact ⟨hcl,h⟩
      exact hFree u hu (true_exterior_frontier_contact Q _ hFr)
  have hDis:Disjoint (sourceExterior Q) (closure (sourceExterior Q))ᶜ:=
    disjoint_left.2 fun _ hz hn=>hn (subset_closure hz)
  have hMeet:(Q.W.data.g ℓ '' Ioo s t∩sourceExterior Q).Nonempty:=
    ⟨_,⟨(s+t)/2,⟨by linarith,by linarith⟩,rfl⟩,hMid⟩
  have hInside:=hConn.subset_left_of_subset_union hXo isClosed_closure.isOpen_compl hDis hUnion hMeet
  exact fun u hu=>hInside ⟨u,hu,rfl⟩

/-- Consecutive ranks in a real finite contact set exclude every
intermediate contact, including tangential ones. -/
theorem consecutive_full_time_clear (R:Finset ℝ)(k:ℕ)(hk:k+1<R.card):
    ∀u∈Ioo (R.orderEmbOfFin rfl ⟨k,by omega⟩) (R.orderEmbOfFin rfl ⟨k+1,hk⟩),u∉R:=by
  intro u hu huR
  have hr:range (R.orderEmbOfFin rfl)=(R:Set ℝ):=R.range_orderEmbOfFin _
  obtain ⟨i,hi⟩:=hr.symm ▸ (show u∈(R:Set ℝ) from huR)
  have h1 : (⟨k,by omega⟩:Fin R.card) < i := (R.orderEmbOfFin rfl).lt_iff_lt.1 (hi.symm ▸ hu.1)
  have h2 : i < (⟨k+1,hk⟩:Fin R.card) := (R.orderEmbOfFin rfl).lt_iff_lt.1 (hi.symm ▸ hu.2)
  change k < i.val at h1
  change i.val < k+1 at h2
  omega
end GeneralMultibrot.ActualPrimitivePseudoContactExterior
