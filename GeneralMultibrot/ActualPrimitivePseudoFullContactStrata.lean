/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedSource
public import GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
public import GeneralMultibrot.ActualPrimitivePseudoSourceContact
public import GeneralMultibrot.PrimitiveBorelOpenContactTimes
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoGoodLeaves
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.PrimitiveBorelOpenContactTimes
open GeneralMultibrot.PrimitiveBorelContactCounting
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
set_option maxHeartbeats 3400000
set_option Elab.async false
local notation "J₀"=>Ioo (0:ℝ) 1
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)

abbrev Cell := ↥(goodHorizontal D.X Q.W.J₀ Q.W.Ebad)
def cellPoint (z:Cell Q):ℝ:=z.val.2
def cellIndex (z:Cell Q):Fin m:=z.val.1

theorem cell_index_cont:Continuous (cellIndex Q):=continuous_fst.comp continuous_subtype_val
theorem cell_point_cont:Continuous (cellPoint Q):=continuous_snd.comp continuous_subtype_val

theorem cell_inside (z:Cell Q):cellPoint Q z∈Ioo (0:ℝ) (D.X (cellIndex Q z)):=by
  obtain ⟨i,hi,hz⟩:=mem_iUnion₂.1 z.property
  change z.val.2∈Ioo (0:ℝ) (D.X z.val.1)
  rw [hz.1]
  exact hz.2.1

def cellLeaf (z:Cell Q×J₀):ℂ:=D.q (cellIndex Q z.1) ((cellPoint Q z.1:ℂ)+(z.2.val:ℂ)*I)

/-- The literal canonical leaf map is jointly continuous on the
whole good-cell atlas times open height (not only along a leaf). -/
theorem actual_cell_leaf_continuous:Continuous (cellLeaf Q):=by
  apply continuous_iff_continuousAt.2
  intro z
  let v:Cell Q×J₀→ℂ:=fun q=>(cellPoint Q q.1:ℂ)+(q.2.val:ℂ)*I
  have hv:Continuous v:=by
    unfold v
    exact (Complex.continuous_ofReal.comp ((cell_point_cont Q).comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  have hzi:v z∈GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X (cellIndex Q z.1)):=
    GeneralMultibrot.CanonicalQuadCore.bx_pt (cell_inside Q z.1) z.2.property
  have hQ:=((D.rect.hol (cellIndex Q z.1)).continuousOn.continuousAt
    ((GeneralMultibrot.FoliatedRectangleFlow.isOpen_Bx _).mem_nhds hzi)).comp hv.continuousAt
  have hN:({cellIndex Q z.1}:Set (Fin m))∈𝓝 (cellIndex Q z.1):=(isOpen_discrete _).mem_nhds (mem_singleton _)
  have hIndex:∀ᶠ q in 𝓝 z,cellIndex Q q.1=cellIndex Q z.1:=
    ((cell_index_cont Q).comp continuous_fst).continuousAt.tendsto.eventually hN
  exact hQ.congr (hIndex.mono fun q h=>by change D.q (cellIndex Q z.1) (v q)=D.q (cellIndex Q q.1) (v q);rw [h])

/-- The actual finite union of corrected F^N source frontiers. -/
def correctedFrontiers : Set ℂ:=
  (⋃i:Fin Q.q₀,frontier (Q.e i).val)∪frontier (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U)
theorem corrected_frontiers_closed:IsClosed (correctedFrontiers Q):=
  (isClosed_iUnion_of_finite fun _=>isClosed_frontier).union isClosed_frontier

theorem corrected_frontiers_iff (z:ℂ):z∈correctedFrontiers Q↔pseudoSourceContact (τ:=τ) Q.O.outer z:=by
  change (z∈(⋃i:Fin Q.q₀,frontier (Q.e i).val)∪frontier (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U))↔_
  rw [mem_union,mem_iUnion]
  constructor
  · rintro (⟨i,hi⟩|h)
    · exact Or.inl ⟨Q.e i,hi⟩
    · exact Or.inr h
  · rintro (⟨Y,hY⟩|h)
    · exact Or.inl ⟨Q.e.symm Y,by simpa using hY⟩
    · exact Or.inr h

def Contact : Set (Cell Q×J₀):=cellLeaf Q ⁻¹' correctedFrontiers Q

theorem actual_contact_closed:IsClosed (Contact Q):=
  (corrected_frontiers_closed Q).preimage (actual_cell_leaf_continuous Q)

theorem actual_cell_contact_iff (z:Cell Q)(t:J₀):
    (z,t)∈Contact Q↔pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g (Q.W.coord.symm z) t.val):=by
  change cellLeaf Q (z,t)∈correctedFrontiers Q↔_
  have hEval:Q.W.data.g (Q.W.coord.symm z) t.val=cellLeaf Q (z,t):=by
    have h:=congrFun (Q.W.leaf_eq (Q.W.coord.symm z)) t.val
    change Q.W.data.g (Q.W.coord.symm z) t.val=D.q (Q.W.coord (Q.W.coord.symm z)).val.1
      (((Q.W.coord (Q.W.coord.symm z)).val.2:ℂ)+(t.val:ℂ)*I) at h
    rw [Q.W.coord.apply_symm_apply] at h
    exact h
  rw [corrected_frontiers_iff Q,hEval]

theorem actual_cell_contact_finite (z:Cell Q):(contactFiber (Contact Q) z).Finite:=by
  have hF:=Q.W.finite_contact (Q.W.coord.symm z)
  apply Set.Finite.of_finite_image (f:=fun t:J₀=>t.val) _ Subtype.val_injective.injOn
  apply hF.subset
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t.property,(actual_cell_contact_iff Q z t).1 ht⟩

/-- The exact sorted kth full physical contact on each actual measured
leaf, with an arbitrary fixed outside-domain default. -/
def actualContactTime (k:ℕ)(default:ℝ)(ℓ:Q.W.data.Leaf):ℝ:=
  fullTime (Contact Q) (actual_cell_contact_finite Q) k default (Q.W.coord ℓ)

theorem actual_contact_time_meas (k:ℕ)(default:ℝ): @Measurable Q.W.data.Leaf ℝ Q.W.data.mLeaf inferInstance (actualContactTime Q k default):=by
  letI:MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
  exact (actual_open_contact_time_measurable (Contact Q) (actual_cell_contact_finite Q) (actual_contact_closed Q) k default).comp Q.W.coord_meas

/-- Full sorted times refer exactly to the real physical source
boundary contacts of the given leaf, not a resampled list. -/
theorem actual_contact_heights_eq (ℓ:Q.W.data.Leaf):
    ((↑(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)):Set ℝ))=
      {t∈Ioo (0:ℝ) 1|pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ t)}:=by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.1 hx
    have he:pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g (Q.W.coord.symm (Q.W.coord ℓ)) t.val):=
      (actual_cell_contact_iff Q (Q.W.coord ℓ) t).1 ((actual_cell_contact_finite Q _).mem_toFinset.1 ht)
    exact ⟨t.property,by simpa using he⟩
  · intro hx
    let t:J₀:=⟨x,hx.1⟩
    apply Finset.mem_image.2
    refine ⟨t,(actual_cell_contact_finite Q _).mem_toFinset.2 ?_,rfl⟩
    exact (actual_cell_contact_iff Q (Q.W.coord ℓ) t).2 (by simpa [t] using hx.2)
end GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
