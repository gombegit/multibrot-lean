/- Recovery reconstruction: actual Borel raw gap markers from
the ordered physical contour list. A free gap is exactly its
literal midpoint outside all true closed obstacles, because the
two consecutive contacts enclose no further physical boundary. -/
module
public import GeneralMultibrot.ActualALSewnLiteralBorel
public import GeneralMultibrot.ActualALCompactContactRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualPrimitiveRawContactPartition GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualALSewnLiteralBorel GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualALCompactContactRegistry (boundarySet)
namespace GeneralMultibrot.ActualALRawContactRead
set_option maxHeartbeats 3600000
attribute [local instance] literalOptionFinMeasurableSpace literalOptionFinMeasurableSingleton
variable {Λ:Type}[MeasurableSpace Λ]{n:ℕ}{U:Set ℂ}{K:Fin n→Set ℂ}
variable (A:Arch ℂ (Option (Fin n)))(hA:∀i,A.isle i=endBoundary U K i)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)

structure ContactData where
  g:Λ→ℝ→ℂ
  evalMeas:Measurable (fun z:Λ×ℝ=>g z.1 z.2)
  N:Λ→ℕ
  countMeas:Measurable N
  t:ℕ→Λ→ℝ
  timeMeas:∀k,Measurable (t k)
  positive:∀ℓ,0<N ℓ
  cont:∀ℓ,ContinuousOn (g ℓ) (Icc (t 0 ℓ) (t (N ℓ) ℓ))
  order:∀ℓ,StrictMonoOn (fun k=>t k ℓ) (Iic (N ℓ))
  timeWin:∀ℓ k,k≤N ℓ→t k ℓ∈Ioo (0:ℝ) 1
  contact:∀ℓ k,k≤N ℓ→∃i,g ℓ (t k ℓ)∈A.isle i
  boundary:∀ℓ k,k≤N ℓ → g ℓ (t k ℓ)∈boundarySet A
  clear:∀ℓ k,k<N ℓ→∀s∈Ioo (t k ℓ) (t (k+1) ℓ),∀i,g ℓ s∈A.isle i → g ℓ s∈A.intr i

variable (D:ContactData (Λ:=Λ) A)
def endAt(k:ℕ)(ℓ:Λ):Option (Fin n):=
  if he:∃i,D.g ℓ (D.t k ℓ)∈A.isle i then he.choose else none
theorem actual_endAt(k:ℕ)(ℓ:Λ)(hk:k≤D.N ℓ):
    D.g ℓ (D.t k ℓ)∈A.isle (endAt A D k ℓ):=by
  rw[endAt,dite_eq_left (D.contact ℓ k hk)]
  exact (D.contact ℓ k hk).choose_spec

theorem actual_endAt_measurable(k:ℕ):Measurable (endAt A D k):=by
  have heval:Measurable (fun ℓ=>D.g ℓ (D.t k ℓ)):=
    D.evalMeas.comp (measurable_id.prodMk (D.timeMeas k))
  apply measurable_to_countable'
  intro i
  have he:endAt A D k⁻¹'{i}=
      (fun ℓ=>D.g ℓ (D.t k ℓ))⁻¹'A.isle i ∪
      (if i=none then (fun ℓ=>D.g ℓ (D.t k ℓ))⁻¹'(⋃j,A.isle j)ᶜ else ∅):=by
    ext ℓ
    change endAt A D k ℓ=i ↔ _
    by_cases hp:∃j,D.g ℓ (D.t k ℓ)∈A.isle j
    · rw[endAt,dite_eq_left hp]
      have hn:D.g ℓ (D.t k ℓ)∈⋃j,A.isle j:=mem_iUnion.2 ⟨hp.choose,hp.choose_spec⟩
      have hEq:hp.choose=i↔D.g ℓ (D.t k ℓ)∈A.isle i:=
        ⟨fun h=>h ▸ hp.choose_spec,fun h=>A.disj _ _ _ hp.choose_spec h⟩
      split_ifs <;> simpa only [mem_union, mem_preimage, mem_compl_iff, hn,
        not_true_eq_false, notMem_empty, or_false] using hEq
    · rw[endAt,dite_eq_right hp]
      have hn:D.g ℓ (D.t k ℓ)∉⋃j,A.isle j:=fun h=>hp (mem_iUnion.1 h)
      have hn':D.g ℓ (D.t k ℓ)∉A.isle i:=fun h=>hp ⟨i,h⟩
      split_ifs with hi
      · exact iff_of_true hi.symm (Or.inr hn)
      · exact iff_of_false (Ne.symm hi) (fun h => h.elim hn' (notMem_empty ℓ))
  rw[he]
  refine ((A.closed i).measurableSet.preimage heval).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion fun i=>(A.closed i).measurableSet).compl.preimage heval
  · exact MeasurableSet.empty

def free(k:ℕ):Set Λ:={ℓ|k<D.N ℓ∧D.g ℓ ((D.t k ℓ+D.t (k+1) ℓ)/2)∉⋃i,A.isle i}

theorem actual_free_measurable(k:ℕ):MeasurableSet (free A D k):=by
  have hM:Measurable (fun ℓ=>D.g ℓ ((D.t k ℓ+D.t (k+1) ℓ)/2)):=
    D.evalMeas.comp (measurable_id.prodMk (((D.timeMeas k).add (D.timeMeas (k+1))).div_const 2))
  exact (measurableSet_lt measurable_const D.countMeas).inter
    ((MeasurableSet.iUnion fun i=>(A.closed i).measurableSet).compl.preimage hM)

theorem actual_raw_free_iff(ℓ:Λ)(k:ℕ)(hk:k<D.N ℓ):
    ℓ∈free A D k↔FreeGap A (D.g ℓ) (fun j=>D.t j ℓ) k:=by
  have hlt:D.t k ℓ<D.t (k+1) ℓ:=D.order ℓ hk.le hk (by omega)
  have hsub:Icc (D.t k ℓ) (D.t (k+1) ℓ)⊆Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ):=
    Icc_subset_Icc ((D.order ℓ).monotoneOn (Nat.zero_le _) hk.le (Nat.zero_le _))
      ((D.order ℓ).monotoneOn hk (mem_Iic.mpr le_rfl) hk)
  have hClear:∀y∈Ioo (D.t k ℓ) (D.t (k+1) ℓ),
      y∉boundaryContacts A (D.g ℓ) (D.t 0 ℓ) (D.t (D.N ℓ) ℓ):=by
    intro y hy h
    obtain ⟨i,hi,hN⟩:=h.2
    exact hN (D.clear ℓ k hk y hy i hi)
  have hAt:=actual_endAt A D k ℓ hk.le
  have hAlt:=contact_free_gap hlt
    (hsub ⟨le_rfl,hlt.le⟩).1 (hsub ⟨hlt.le,le_rfl⟩).2 (D.cont ℓ) hClear hAt
  have hMid:((D.t k ℓ+D.t (k+1) ℓ)/2)∈Ioo (D.t k ℓ) (D.t (k+1) ℓ):=by
    constructor <;> linarith
  constructor
  · intro h
    rcases hAlt with hf|hs
    · exact hf
    · exact False.elim (h.2 (mem_iUnion.2 ⟨_,hs ⟨hMid.1.le,hMid.2.le⟩⟩))
  · intro hf
    refine ⟨hk,?_⟩
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    exact hf _ hMid i hi

variable {m:ℕ}(idx:Λ→Fin m)(x:Λ→ℝ)(hIdx:Measurable idx)(hx:Measurable x)
variable (Ω:Fin m→Set (ℝ×ℝ))(φ:∀i,C(Ω i,(physicalDomain U K)))
variable (hCoord:∀ℓ y,y∈Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ)→
  ∀z:D.g ℓ y∈(physicalDomain U K),∃p:(x ℓ,y)∈Ω (idx ℓ),φ (idx ℓ) ⟨_,p⟩=⟨D.g ℓ y,z⟩)

variable (hClassEvents:
    ∀(β:∀k ℓ,ℓ∈free A D k→J→(physicalDomain U K)),
    (∀k ℓ hk u,(β k ℓ hk u:ℂ)=D.g ℓ (D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)))→
    (∀k,MeasurableSet {ℓ:Λ|∃hk:ℓ∈free A D k,PTriv (β k ℓ hk)})∧
    ∀{p:ℕ}{U₀:Set ℂ}{K₀:Fin p→Set ℂ}{P₀:Option (Fin p)→ℂ→ℂ}{h₀:Option (Fin p)→ℝ}
      (C₀:PhysicalHoles U₀ K₀)(H₀:Sys (physicalDomain U₀ K₀) (physicalF U₀ K₀) P₀ h₀)
      (L₀:LowSystem H₀)(Ex₀:EndExhaustion (U:=U₀) (K:=K₀) P₀ h₀)
      (q:(physicalDomain U K)→physicalDomain U₀ K₀),IsProperMap q→∀(k:ℕ)(a:Arc P₀ h₀),
      MeasurableSet {ℓ:Λ|∃hk:ℓ∈free A D k,∃B:MarkedPath (Y:=physicalDomain U₀ K₀) a,
        B.path=q∘β k ℓ hk})

include hA Ex hIdx hx hCoord hClassEvents in
theorem actual_raw_registry_literal:
    ∃R:RawRegistry (Λ:=Λ) H L Ω φ,R.idx=idx∧R.x=x∧R.t=D.t∧R.e=endAt A D∧R.free=free A D∧
      ∀k ℓ (hk:ℓ∈R.free k) (u:J),
        (R.gap k ℓ hk u:ℂ)=D.g ℓ (D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)):=by
  have hBuild:∀k ℓ (hk:ℓ∈free A D k),∃β:J→(physicalDomain U K),
      IsProperMap β∧
      (∀u:J,(β u:ℂ)=D.g ℓ (D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)))∧
      (∃r>0,∀u:J,(u:ℝ)<r→β u∈O H L (endAt A D k ℓ))∧
      (∃r>0,∀u:J,1-r<(u:ℝ)→β u∈O H L (endAt A D (k+1) ℓ)):=by
    intro k ℓ hk
    have hlt:D.t k ℓ<D.t (k+1) ℓ:=D.order ℓ hk.1.le hk.1 (by omega)
    have hSub:Icc (D.t k ℓ) (D.t (k+1) ℓ)⊆Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ):=
      Icc_subset_Icc ((D.order ℓ).monotoneOn (Nat.zero_le _) hk.1.le (Nat.zero_le _))
        ((D.order ℓ).monotoneOn hk.1 (mem_Iic.mpr le_rfl) hk.1)
    obtain ⟨γ,hEq,hγ,hL,hR,_,_,hp,hS,hT⟩:=actual_free_completed_gap A hA Ex hlt ((D.cont ℓ).mono hSub)
      _ _ (actual_endAt A D k ℓ hk.1.le) (actual_endAt A D (k+1) ℓ hk.1) ((actual_raw_free_iff A D ℓ k hk.1).1 hk)
    exact ⟨gapPath γ hγ,hp,fun u=>hEq ⟨u.val,u.property.1.le,u.property.2.le⟩,
      hS (L.k _) (L.pos _),hT (L.k _) (L.pos _)⟩
  let β (k : ℕ) (ℓ : Λ) (hk : ℓ ∈ free A D k) := (hBuild k ℓ hk).choose
  have hpr k ℓ hk : IsProperMap (β k ℓ hk) := (hBuild k ℓ hk).choose_spec.1
  have heq k ℓ hk (u : J) :
      (β k ℓ hk u : ℂ) = D.g ℓ (D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)) :=
    (hBuild k ℓ hk).choose_spec.2.1 u
  have hS k ℓ hk : ∃ r > 0, ∀ u : J, (u:ℝ) < r → β k ℓ hk u ∈ O H L (endAt A D k ℓ) :=
    (hBuild k ℓ hk).choose_spec.2.2.1
  have hT k ℓ hk : ∃ r > 0, ∀ u : J, 1-r < (u:ℝ) → β k ℓ hk u ∈ O H L (endAt A D (k+1) ℓ) :=
    (hBuild k ℓ hk).choose_spec.2.2.2
  have hC : ∀ k ℓ (hk : ℓ ∈ free A D k) (u : J),
      ∃ p : (x ℓ,D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)) ∈ Ω (idx ℓ),
        φ (idx ℓ) ⟨_,p⟩ = β k ℓ hk u := by
      intro k ℓ hk u
      let y:=D.t k ℓ+(u:ℝ)*(D.t (k+1) ℓ-D.t k ℓ)
      have hlt:=D.order ℓ hk.1.le hk.1 (show k<k+1 by omega)
      have hY:y∈Icc (D.t k ℓ) (D.t (k+1) ℓ):=by
        dsimp[y]
        constructor <;> nlinarith[mul_nonneg u.property.1.le (sub_nonneg.2 hlt.le),
          mul_nonneg (sub_nonneg.2 u.property.2.le) (sub_nonneg.2 hlt.le)]
      have hSub:Icc (D.t k ℓ) (D.t (k+1) ℓ)⊆Icc (D.t 0 ℓ) (D.t (D.N ℓ) ℓ):=
        Icc_subset_Icc ((D.order ℓ).monotoneOn (Nat.zero_le _) hk.1.le (Nat.zero_le _))
          ((D.order ℓ).monotoneOn hk.1 (mem_Iic.mpr le_rfl) hk.1)
      have hg:D.g ℓ y∈(physicalDomain U K):=(heq k ℓ hk u) ▸ (β k ℓ hk u).property
      obtain ⟨p,hp⟩:=hCoord ℓ y (hSub hY) hg
      exact ⟨p,hp.trans (Subtype.ext (heq k ℓ hk u).symm)⟩
  have hEvents := hClassEvents β heq
  let R : RawRegistry (Λ:=Λ) H L Ω φ :=
    { idx := idx
      x := x
      t := D.t
      e := endAt A D
      free := free A D
      idxMeas := hIdx
      xMeas := hx
      tMeas := D.timeMeas
      eMeas := actual_endAt_measurable A D
      freeMeas := actual_free_measurable A D
      gap := β
      proper := hpr
      start := hS
      finish := hT
      coord := hC
      trivBorel := hEvents.1
      markedBorel := by
        intro p U₀ K₀ P₀ h₀ C₀ H₀ L₀ Ex₀ q hq k a
        exact hEvents.2 C₀ H₀ L₀ Ex₀ q hq k a }
  exact ⟨R,rfl,rfl,rfl,rfl,rfl,fun k ℓ hk u=>heq k ℓ hk u⟩

/-- Actual free gap gets the true proper completed path and both
canonical low tails, then supplies the literal affine coordinate
for the Borel endpoint-lift tests. -/
def rawRegistry : RawRegistry (Λ:=Λ) H L Ω φ :=
  (actual_raw_registry_literal A hA H L Ex D idx x hIdx hx Ω φ hCoord hClassEvents).choose

end GeneralMultibrot.ActualALRawContactRead
