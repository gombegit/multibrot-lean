/- Actual full open-height physical contact count/strata and measurable original leaf atlas. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalContactAtlas
public import GeneralMultibrot.ActualPrimitivePreparedChain
@[expose] public section
section
/- Verbatim originally uncompiled PrimitiveBorelOpenContactTimes SHA256 13ba34a8af418922e8c4c35a3ffc2b9c8fe0eb3271b84786cea6e2149946cdb8. -/
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
namespace GeneralMultibrot.PrimitiveBorelOpenContactTimes
open GeneralMultibrot.PrimitiveBorelContactCounting
set_option maxHeartbeats 3200000
set_option Elab.async false
local notation "J₀"=>Ioo (0:ℝ) 1
variable {X:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X]
variable (C:Set (X×J₀))

def low (j:ℕ):ℝ:=1/(j+3:ℝ)
def high (j:ℕ):ℝ:=1-low j
lemma low_pos (j:ℕ):0<low j:=by unfold low;positivity
lemma low_lt_half (j:ℕ):low j<1/2:=by
  unfold low;apply (div_lt_div_iff₀ (by positivity) (by norm_num:0<(2:ℝ))).2;linarith [Nat.cast_nonneg (α:=ℝ) j]

def windowIn (j:ℕ):Icc (low j) (high j)→J₀:=fun u=>⟨u.val,(low_pos j).trans_le u.property.1,
  u.property.2.trans_lt (sub_lt_self _ (low_pos j))⟩
theorem windowIn_cont (j:ℕ):Continuous (windowIn j):=continuous_subtype_val.subtype_mk _
theorem windowIn_inj (j:ℕ):Injective (windowIn j):=fun _ _ h=>Subtype.ext (congrArg (fun z:J₀=>z.val) h)

def window (j:ℕ):Set (X×Icc (low j) (high j)):=(fun q=>(q.1,windowIn j q.2)) ⁻¹' C

theorem window_closed (hC:IsClosed C)(j:ℕ):IsClosed (window C j):=
  hC.preimage (continuous_fst.prodMk ((windowIn_cont j).comp continuous_snd))

/-- Any finite family of genuine open height coordinates lies together
in one compact exhausting window. -/
theorem actual_finite_times_in_window {n:ℕ}(f:Fin n→J₀):
    ∃j:ℕ,∀i,(f i:ℝ)∈Icc (low j) (high j):=by
  obtain ⟨ε,hε,hV⟩:=uniform_positive_finite (fun i:Fin n=>min (f i:ℝ) (1-(f i:ℝ))) (fun i=>lt_min (f i).property.1 (sub_pos.2 (f i).property.2))
  obtain ⟨j,hj⟩:=exists_nat_one_div_lt hε
  have hL:low j<ε:=lt_of_le_of_lt (by unfold low;apply div_le_div_of_nonneg_left zero_le_one (by positivity);push_cast;linarith) hj
  refine ⟨j,fun i=>?_⟩
  have h₁:=hL.trans_le ((hV i).trans (min_le_left _ _))
  have h₂:=hL.trans_le ((hV i).trans (min_le_right _ _))
  exact ⟨h₁.le,by unfold high;linarith⟩

/-- Full open-height actual contact count lower events are Borel,
by exact exhaustion by compact windows; no infinite count ambiguity. -/
theorem open_count_measurable (hC:IsClosed C)(n:ℕ):
    MeasurableSet {x|(n:ℕ∞)≤(contactFiber C x).encard}:=by
  have he:{x|(n:ℕ∞)≤(contactFiber C x).encard}=⋃j:ℕ,{x|(n:ℕ∞)≤(contactFiber (window C j) x).encard}:=by
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf,hi⟩:=(le_encard_iff_exists_fin_injective (contactFiber C x) n).1 hx
      obtain ⟨j,hj⟩:=actual_finite_times_in_window f
      let v:Fin n→Icc (low j) (high j):=fun i=>⟨f i,hj i⟩
      have hv:∀i,v i∈contactFiber (window C j) x:=hf
      have hvi:Injective v:=fun i k he=>hi (Subtype.ext (congrArg (fun z:Icc (low j) (high j)=>z.val) he))
      exact mem_iUnion.2 ⟨j,(le_encard_iff_exists_fin_injective _ _).2 ⟨v,hv,hvi⟩⟩
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.1 hx
      obtain ⟨v,hv,hi⟩:=(le_encard_iff_exists_fin_injective (contactFiber (window C j) x) n).1 hj
      exact (le_encard_iff_exists_fin_injective _ _).2 ⟨windowIn j∘v,hv,(windowIn_inj j).comp hi⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  letI:CompactSpace (Icc (low j) (high j)):=isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (low j) (high j)))
  exact contact_count_measurable (window C j) (window_closed C hC j) n

/-- Same exact full count through any given real height. -/
theorem open_prefix_count_measurable (hC:IsClosed C)(b:ℝ)(n:ℕ):
    MeasurableSet {x|(n:ℕ∞)≤{t∈contactFiber C x|(t:ℝ)≤b}.encard}:=by
  let D:Set (X×J₀):=C∩{q|(q.2:ℝ)≤b}
  have hD:IsClosed D:=hC.inter (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  exact open_count_measurable D hD n

variable (hf:∀x:X,(contactFiber C x).Finite)
def fullHeights (x:X):Finset ℝ:=(hf x).toFinset.image Subtype.val

def fullTime (k:ℕ)(default:ℝ)(x:X):ℝ:=
  if hk:k<(fullHeights C hf x).card then (fullHeights C hf x).orderEmbOfFin rfl ⟨k,hk⟩ else default

lemma full_event_encard (x:X)(b:ℝ):
    (((fullHeights C hf x).filter (·≤b)).card:ℕ∞)={t∈contactFiber C x|(t:ℝ)≤b}.encard:=by
  have he:((↑((fullHeights C hf x).filter (·≤b)):Set ℝ))=Subtype.val '' {t∈contactFiber C x|(t:ℝ)≤b}:=by
    ext v
    simp only [Finset.mem_coe,Finset.mem_filter,fullHeights,Finset.mem_image,Set.Finite.mem_toFinset,mem_image,mem_setOf_eq]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hv⟩;exact ⟨t,⟨ht,hv⟩,rfl⟩
    · rintro ⟨t,⟨ht,hv⟩,rfl⟩;exact ⟨⟨t,ht,rfl⟩,hv⟩
  rw [←Set.encard_coe_eq_coe_finsetCard,he,Subtype.val_injective.encard_image]

/-- True kth full physical contact time measurable, including
finite multiplicity and the specified default off its domain. -/
theorem actual_open_contact_time_measurable (hC:IsClosed C)(k:ℕ)(default:ℝ):
    Measurable (fullTime C hf k default):=by
  have hCount:{x|(k+1:ℕ∞)≤(contactFiber C x).encard}={x|k<(fullHeights C hf x).card}:=by
    ext x
    have he:(((fullHeights C hf x).card):ℕ∞)=(contactFiber C x).encard:=by
      have hEq:((↑(fullHeights C hf x):Set ℝ))=Subtype.val '' contactFiber C x:=by ext z;simp [fullHeights]
      rw [←Set.encard_coe_eq_coe_finsetCard,hEq,Subtype.val_injective.encard_image]
    rw [mem_setOf,mem_setOf,←he]
    exact_mod_cast (Nat.succ_le_iff.symm)
  have hEnough:MeasurableSet {x|k<(fullHeights C hf x).card}:=by
    rw [←hCount];exact open_count_measurable C hC (k+1)
  apply measurable_of_Iic
  intro b
  have he:fullTime C hf k default ⁻¹' Iic b=
      {x|(k+1:ℕ∞)≤{t∈contactFiber C x|(t:ℝ)≤b}.encard}∪
      ({x|k<(fullHeights C hf x).card}ᶜ∩{x|default≤b}):=by
    ext x
    have hfilt:=full_event_encard C hf x b
    rw [mem_preimage,mem_Iic,mem_union,mem_setOf,←hfilt,mem_inter_iff,mem_compl_iff,mem_setOf,mem_setOf]
    have hNat:((k+1:ℕ∞)≤(((fullHeights C hf x).filter (·≤b)).card:ℕ∞))↔k+1≤((fullHeights C hf x).filter (·≤b)).card:=by exact_mod_cast Iff.rfl
    rw [hNat,finset_rank_le_iff]
    by_cases h:k<(fullHeights C hf x).card
    · simp [fullTime,h]
    · simp [fullTime,h]
  rw [he]
  refine (open_prefix_count_measurable C hC b (k+1)).union (hEnough.compl.inter ?_)
  by_cases hb:default≤b
  · simp [hb]
  · simp [hb]
end GeneralMultibrot.PrimitiveBorelOpenContactTimes
end

section
/- Verbatim originally uncompiled ActualPrimitiveFullContactStrata SHA256 21147868fdd253381ee9f92cb556c986be9757e7cd0730fb814e5a83557cb1ed. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitiveGoodLeaves
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.PrimitiveBorelOpenContactTimes
open GeneralMultibrot.PrimitiveBorelContactCounting GeneralMultibrot.ActualPrimitiveContactAtlas
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveFullContactStrata
set_option maxHeartbeats 3400000
set_option Elab.async false
local notation "J₀"=>Ioo (0:ℝ) 1
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)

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

def Contact : Set (Cell Q×J₀):=cellLeaf Q ⁻¹' actualFrontiers (τ:=τ) Q.O.outer Q.e

theorem actual_contact_closed:IsClosed (Contact Q):=
  (actual_frontiers_closed Q.O.outer Q.e).preimage (actual_cell_leaf_continuous Q)

theorem actual_cell_contact_iff (z:Cell Q)(t:J₀):
    (z,t)∈Contact Q↔sourceContact (τ:=τ) Q.O.outer (Q.W.data.g (Q.W.coord.symm z) t.val):=by
  change cellLeaf Q (z,t)∈actualFrontiers (τ:=τ) Q.O.outer Q.e↔_
  have hEval:Q.W.data.g (Q.W.coord.symm z) t.val=cellLeaf Q (z,t):=by
    have h:=congrFun (Q.W.leaf_eq (Q.W.coord.symm z)) t.val
    change Q.W.data.g (Q.W.coord.symm z) t.val=D.q (Q.W.coord (Q.W.coord.symm z)).val.1
      (((Q.W.coord (Q.W.coord.symm z)).val.2:ℂ)+(t.val:ℂ)*I) at h
    rw [Q.W.coord.apply_symm_apply] at h
    exact h
  rw [actual_frontiers_iff,hEval]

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
      {t∈Ioo (0:ℝ) 1|sourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ t)}:=by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.1 hx
    have he:sourceContact (τ:=τ) Q.O.outer (Q.W.data.g (Q.W.coord.symm (Q.W.coord ℓ)) t.val):=
      (actual_cell_contact_iff Q (Q.W.coord ℓ) t).1 ((actual_cell_contact_finite Q _).mem_toFinset.1 ht)
    exact ⟨t.property,by simpa using he⟩
  · intro hx
    let t:J₀:=⟨x,hx.1⟩
    apply Finset.mem_image.2
    refine ⟨t,(actual_cell_contact_finite Q _).mem_toFinset.2 ?_,rfl⟩
    exact (actual_cell_contact_iff Q (Q.W.coord ℓ) t).2 (by simpa [t] using hx.2)
end GeneralMultibrot.ActualPrimitiveFullContactStrata
end

#check GeneralMultibrot.PrimitiveBorelOpenContactTimes.actual_open_contact_time_measurable
#check GeneralMultibrot.ActualPrimitiveFullContactStrata.actual_contact_time_meas
#check GeneralMultibrot.ActualPrimitiveFullContactStrata.actual_contact_heights_eq
