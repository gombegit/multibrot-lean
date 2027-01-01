/-
Relative openness of a genuine locally constant class on a Borel
set of good transverse labels gives exactly Borel ambient fibers.
No topology outside the good set and no countability of a class
index is needed. A modification on the discarded null complement
is null-measurable, and need not be Borel in an incomplete measure.
-/
module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
noncomputable section
open Set Topology Filter MeasureTheory
namespace GeneralMultibrot.ActualALRelativeOpenClassMeasurable
set_option maxHeartbeats 400000
set_option Elab.async false

/-- Exact ambient class, as opposed to a Borel a.e. approximation.
The cleaned transverse set B may have empty interior. -/
theorem actual_relative_open_label_class_measurable
    {B:Set ℝ}(hB:MeasurableSet B)(S:Set B)(hS:IsOpen S):
    MeasurableSet (Subtype.val '' S):=by
  obtain ⟨U,hU,hEq⟩:=isOpen_induced_iff.mp hS
  rw [←hEq,Subtype.image_preimage_coe]
  exact hB.inter hU.measurableSet

/-- A literal local class assertion on the RELATIVE good-label
space suffices. Neither a globally open extension nor a countable
atlas choice is asserted or required. -/
theorem actual_locally_constant_label_fibers_measurable
    {B:Set ℝ}(hB:MeasurableSet B){C:Type*}(χ:B→C)
    (hLocal:∀x:B,∃U:Set B,IsOpen U∧x∈U∧∀y∈U,χ y=χ x)
    (c:C):MeasurableSet (Subtype.val '' {x:B|χ x=c}):=by
  apply actual_relative_open_label_class_measurable hB
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨U,hU,hxU,hEq⟩:=hLocal x
  exact mem_of_superset (hU.mem_nhds hxU)
    (fun y hy=>(hEq y hy).trans hx)

/-- For a class set defined arbitrarily on the discarded null labels,
its original exact class on B is preserved. In general the extended
set is only null-measurable, not Borel. -/
theorem actual_label_class_null_extension
    {B S E:Set ℝ}(μ:Measure ℝ)(hS:MeasurableSet S)(hSB:S⊆B)
    (hNull:μ Bᶜ=0)(hExact:E∩B=S):
    NullMeasurableSet E μ:=by
  have hzero:μ (E\B)=0:=measure_mono_null (fun _ h=>h.2) hNull
  have hUnion:E=S∪(E\B):=by
    ext x
    constructor
    · intro hx
      by_cases hb:x∈B
      · exact Or.inl (hExact ▸ (show x∈E∩B from ⟨hx,hb⟩))
      · exact Or.inr ⟨hx,hb⟩
    · rintro (hs|hd)
      · exact ((hExact.symm ▸ hs):x∈E∩B).1
      · exact hd.1
  rw [hUnion]
  exact hS.nullMeasurableSet.union_null hzero

/-- A complete measure permits an arbitrary extension on the null
discard without replacing the literal set by an a.e. representative. -/
theorem actual_label_class_complete_extension
    {B S E:Set ℝ}(μ:Measure ℝ)[μ.IsComplete]
    (hS:MeasurableSet S)(hSB:S⊆B)
    (hNull:μ Bᶜ=0)(hExact:E∩B=S):
    MeasurableSet E:=
  (actual_label_class_null_extension μ hS hSB hNull hExact).measurable_of_complete

/-- For the uncompleted Borel measure, the selected class on the
clean set itself gives an exact measurable representative a.e.,
without assuming the extension was measurable. -/
theorem actual_label_class_extension_ae
    {B S E:Set ℝ}(μ:Measure ℝ)(hNull:μ Bᶜ=0)(hExact:E∩B=S):
    E =ᵐ[μ] S:=by
  have hB:∀ᵐ x ∂μ,x∈B:=ae_iff.2 hNull
  filter_upwards [hB] with x hx
  constructor
  · intro h
    exact hExact ▸ (show x∈E∩B from ⟨h,hx⟩)
  · intro h
    exact ((hExact.symm ▸ h):x∈E∩B).1


/-- Stronger than individual Borel fibers: an arbitrary union of
relative class fibers is still relatively open. -/
theorem actual_locally_constant_label_preimages_measurable
    {B:Set ℝ}(hB:MeasurableSet B){C:Type*}(χ:B→C)
    (hLocal:∀x:B,∃U:Set B,IsOpen U∧x∈U∧∀y∈U,χ y=χ x)
    (T:Set C):MeasurableSet (Subtype.val '' (χ ⁻¹'T)):=by
  apply actual_relative_open_label_class_measurable hB
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨U,hU,hxU,hEq⟩:=hLocal x
  exact mem_of_superset (hU.mem_nhds hxU)
    (fun y hy=>show χ y∈T from (hEq y hy).symm ▸ hx)

/-- Full function extension: every arbitrary total extension matching
the genuine class on B is measurable for a complete measure. -/
theorem actual_locally_constant_label_complete_function
    {B:Set ℝ}(μ:Measure ℝ)[μ.IsComplete](hB:MeasurableSet B)
    (hNull:μ Bᶜ=0){C:Type*}[MeasurableSpace C](χ:B→C)
    (hLocal:∀x:B,∃U:Set B,IsOpen U∧x∈U∧∀y∈U,χ y=χ x)
    (g:ℝ→C)(hMatch:∀x:B,g x=χ x):
    Measurable g:=by
  intro T _
  let S:Set ℝ:=Subtype.val '' (χ ⁻¹'T)
  have hm:MeasurableSet S:=
    actual_locally_constant_label_preimages_measurable hB χ hLocal T
  have hSB:S⊆B:=by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  have hExact:g ⁻¹'T∩B=S:=by
    ext x
    constructor
    · rintro ⟨hg,hb⟩
      refine ⟨⟨x,hb⟩,?_,rfl⟩
      change χ ⟨x,hb⟩∈T
      rw [←hMatch]
      exact hg
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,y.property⟩
      change g y∈T
      rw [hMatch]
      exact hy
  exact actual_label_class_complete_extension μ hm hSB hNull hExact

/-- Even for the incomplete Borel measure, arbitrary matching
extensions are AEMeasurable: the explicitly defined constant
extension is Borel and agrees on the whole original set B. -/
theorem actual_locally_constant_label_ae_function
    {B:Set ℝ}(μ:Measure ℝ)(hB:MeasurableSet B)
    (hNull:μ Bᶜ=0){C:Type*}[MeasurableSpace C](χ:B→C)
    (hLocal:∀x:B,∃U:Set B,IsOpen U∧x∈U∧∀y∈U,χ y=χ x)
    (g:ℝ→C)(hMatch:∀x:B,g x=χ x):
    AEMeasurable g μ:=by
  classical
  let g₀:ℝ→C:=fun x=>if h:x∈B then χ ⟨x,h⟩ else g 0
  have hg₀:Measurable g₀:=by
    intro T _
    let S:Set ℝ:=Subtype.val '' (χ ⁻¹'T)
    have hm:MeasurableSet S:=
      actual_locally_constant_label_preimages_measurable hB χ hLocal T
    by_cases h:g 0∈T
    · have he:g₀ ⁻¹'T=S∪Bᶜ:=by
        ext x
        by_cases hx:x∈B
        · simp only [mem_preimage,g₀,dif_pos hx,mem_union,mem_compl_iff,hx,not_true_eq_false,or_false]
          constructor
          · intro hχ
            exact ⟨⟨x,hx⟩,hχ,rfl⟩
          · rintro ⟨⟨y,hy⟩,hχ,rfl⟩
            exact hχ
        · have hn:x∉S:=by
            rintro ⟨⟨y,hy⟩,_,rfl⟩
            exact hx hy
          simp [g₀,hx,h,hn]
      rw [he]
      exact hm.union hB.compl
    · have he:g₀ ⁻¹'T=S:=by
        ext x
        by_cases hx:x∈B
        · simp only [mem_preimage,g₀,dif_pos hx]
          constructor
          · intro hχ
            exact ⟨⟨x,hx⟩,hχ,rfl⟩
          · rintro ⟨⟨y,hy⟩,hχ,rfl⟩
            exact hχ
        · have hn:x∉S:=by
            rintro ⟨⟨y,hy⟩,_,rfl⟩
            exact hx hy
          simp [g₀,hx,h,hn]
      rw [he]
      exact hm
  have hBae:∀ᵐ x ∂μ,x∈B:=ae_iff.2 hNull
  apply hg₀.aemeasurable.congr
  filter_upwards [hBae] with x hx
  simp only [g₀,dif_pos hx]
  exact (hMatch ⟨x,hx⟩).symm

end GeneralMultibrot.ActualALRelativeOpenClassMeasurable
