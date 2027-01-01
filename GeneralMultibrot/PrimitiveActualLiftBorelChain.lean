/- Consolidated unbuilt exact source drafts. Namespaces unchanged; SHA archived. -/
module
public import GeneralMultibrot.PrimitiveActualOpenLiftTestChain
public import GeneralMultibrot.PrimitiveActualEventualLowLiftChain
@[expose] public section
section
/- Exact unbuilt source PrimitiveActualEventualTestBorel.lean SHA256 37a92473082f390b5adcaa69d2f59a3a4ae05c205d774cb3c338dafb6ace22ae; original archived. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory Function
open scoped Classical
open GeneralMultibrot.PrimitiveActualLiftOpenTest
open GeneralMultibrot.PrimitiveActualEventualLiftTest
namespace GeneralMultibrot.PrimitiveActualEventualTestBorel
set_option maxHeartbeats 1200000
variable {Λ:Type}[MeasurableSpace Λ]
variable {x l r:Λ→ℝ}(hx:Measurable x)(hl:Measurable l)(hr:Measurable r)

def cutParameter (x l r:Λ→ℝ)(n:ℕ)(z:Λ):((ℝ×ℝ)×ℝ):=
  ((x z,l z+(cutLow n:ℝ)*(r z-l z)),l z+(cutHigh n:ℝ)*(r z-l z))

include hx hl hr in
theorem cut_parameter_measurable (n:ℕ):Measurable (cutParameter x l r n):=by
  unfold cutParameter
  exact (hx.prodMk (hl.add (measurable_const.mul (hr.sub hl)))).prodMk
    (hl.add (measurable_const.mul (hr.sub hl)))

variable (O:Set ((ℝ×ℝ)×ℝ))(hO:IsOpen O)

def EventuallyOpenTest : Set Λ:={z|∃n₀:ℕ,∀n≥n₀,cutParameter x l r n z∈O}
include hx hl hr hO in
theorem actual_eventual_open_test_measurable:MeasurableSet (EventuallyOpenTest (x:=x) (l:=l) (r:=r) O):=by
  have he:EventuallyOpenTest (x:=x) (l:=l) (r:=r) O=
      ⋃k:ℕ, ⋂n:ℕ, {z:Λ|k≤n→cutParameter x l r n z∈O}:=by
    ext z;simp [EventuallyOpenTest]
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iInter
  intro n
  by_cases h:k≤n
  · have he:{z:Λ|k≤n→cutParameter x l r n z∈O}=(cutParameter x l r n) ⁻¹' O:=by ext z;simp [h]
    rw [he]
    exact hO.measurableSet.preimage (cut_parameter_measurable hx hl hr n)
  · have he:{z:Λ|k≤n→cutParameter x l r n z∈O}=univ:=by ext z;simp [h]
    rw [he];exact MeasurableSet.univ

variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]{P:S→X}
variable (hP:IsCoveringMap P)(Ω:Set (ℝ×ℝ))(hΩ:IsOpen Ω)(f:C(Ω,X))
variable (A B:Set S)(hA:IsOpen A)(hB:IsOpen B)

include hx hl hr hP hΩ hA hB in
theorem actual_lift_eventual_borel:
    MeasurableSet (EventuallyOpenTest (x:=x) (l:=l) (r:=r) (LiftTest (P:=P) Ω f A B)):=
  actual_eventual_open_test_measurable hx hl hr _ (actual_lift_test_open hP Ω hΩ f A B hA hB)
end GeneralMultibrot.PrimitiveActualEventualTestBorel

end

section
/- Exact unbuilt source PrimitiveActualLiftTestCorrespondence.lean SHA256 edbbb13b822413419f8eaa519a6b1b32404c255248ed7b44157c2de99ae55e97; original archived. -/
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveTwoEndpointLiftContinuity
open GeneralMultibrot.PrimitiveActualLiftOpenTest
open GeneralMultibrot.PrimitiveActualLowMiddleLift
open GeneralMultibrot.PrimitiveActualEventualLiftTest
open GeneralMultibrot.PrimitiveActualEventualTestBorel
namespace GeneralMultibrot.PrimitiveActualLiftTestCorrespondence
set_option maxHeartbeats 1800000
variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)(hY:IsOpen Y)
variable (e f:ι)(T:ℂ→ℂ)(hTc:ContinuousOn T (S (h e)))
variable (Ω:Set (ℝ×ℝ))(hΩ:IsOpen Ω)(φ:C(Ω,Y))

def cov : ↥(S (h e))→Y:=fun z=>⟨P e z.val,(H.af e).maps z.property⟩
def startLow : Set ↥(S (h e)):=Subtype.val ⁻¹' S (L.k e)
def endLow : Set ↥(S (h e)):=(T∘Subtype.val) ⁻¹' S (L.k f)

theorem start_low_open:IsOpen (startLow H L e):=(isOpen_S _).preimage continuous_subtype_val
include hTc in
theorem end_low_open:IsOpen (endLow H L e f T):=
  (isOpen_S _).preimage (continuousOn_iff_continuous_domRestrict.1 hTc)

def param (x l r:ℝ)(n:ℕ):((ℝ×ℝ)×ℝ):=
  ((x,l+(cutLow n:ℝ)*(r-l)),l+(cutHigh n:ℝ)*(r-l))

theorem affine_param_eq (x l r:ℝ)(n:ℕ)(s:unitInterval):
    affine (param x l r n) s=(x,l+(between (cutLow n) (cutHigh n) s:ℝ)*(r-l)):=by
  apply Prod.ext
  · rfl
  · change (l+(cutLow n:ℝ)*(r-l))+(s:ℝ)*((l+(cutHigh n:ℝ)*(r-l))-(l+(cutLow n:ℝ)*(r-l)))=_
    change _=l+((cutLow n:ℝ)+(s:ℝ)*((cutHigh n:ℝ)-(cutLow n:ℝ)))*(r-l)
    ring

variable (β:J→Y)(x l r:ℝ)
variable (hCoord:∀t:J,∃hz:(x,l+(t:ℝ)*(r-l))∈Ω,φ ⟨(x,l+(t:ℝ)*(r-l)),hz⟩=β t)
include hCoord in
theorem actual_middle_test_iff_open_geom (n:ℕ):
    MiddleLow H L e f β T n↔
      param x l r n∈LiftTest (P:=cov H e) Ω φ (startLow H L e) (endLow H L e f T):=by
  have hDom:param x l r n∈verticalDomain Ω:=by
    intro s
    rw [affine_param_eq]
    exact (hCoord (between (cutLow n) (cutHigh n) s)).choose
  have hPath(s:unitInterval):physicalPath Ω φ ⟨param x l r n,hDom⟩ s=
      β (between (cutLow n) (cutHigh n) s):=by
    change φ ⟨affine (param x l r n) s,_⟩=_
    obtain ⟨hz,hzEq⟩:=hCoord (between (cutLow n) (cutHigh n) s)
    have hC:(⟨affine (param x l r n) s,(hDom s)⟩:Ω)=⟨(x,l+(between (cutLow n) (cutHigh n) s:ℝ)*(r-l)),hz⟩:=
      Subtype.ext (affine_param_eq x l r n s)
    rw [hC];exact hzEq
  constructor
  · rintro ⟨g,hg,h0,h1⟩
    exact ⟨hDom,g,fun s=>Subtype.ext ((hg s).trans (congrArg Subtype.val (hPath s)).symm),h0,h1⟩
  · rintro ⟨hD,g,hg,h0,h1⟩
    exact ⟨g,fun s=>(congrArg Subtype.val (hg s)).trans (congrArg Subtype.val (hPath s)),h0,h1⟩

include hCoord in
theorem actual_eventual_test_iff_open_geom:
    (∃n₀:ℕ,∀n≥n₀,MiddleLow H L e f β T n)↔
    ∃n₀:ℕ,∀n≥n₀,param x l r n∈LiftTest (P:=cov H e) Ω φ (startLow H L e) (endLow H L e f T):=
  ⟨fun ⟨k,hk⟩=>⟨k,fun n hn=>(actual_middle_test_iff_open_geom H L e f T Ω φ β x l r hCoord n).1 (hk n hn)⟩,
    fun ⟨k,hk⟩=>⟨k,fun n hn=>(actual_middle_test_iff_open_geom H L e f T Ω φ β x l r hCoord n).2 (hk n hn)⟩⟩
end GeneralMultibrot.PrimitiveActualLiftTestCorrespondence

end

section
/- Exact unbuilt source PrimitiveBorelRetainedOrdinals.lean SHA256 c0ab4186e6ff85d11d3c44d8cabe0e16a00011203fa66505b704dd80fa246e22; original archived. -/
noncomputable section
open Set Function MeasureTheory
open scoped Classical
namespace GeneralMultibrot.PrimitiveBorelRetainedOrdinals
set_option maxHeartbeats 1500000
variable {Λ:Type}[MeasurableSpace Λ]
variable (freeNontriv terminal:Λ→ℕ→Prop)
variable (hFree:∀k,MeasurableSet {ℓ|freeNontriv ℓ k})
variable (hTerm:∀k,MeasurableSet {ℓ|terminal ℓ k})

def retained (ℓ:Λ)(k:ℕ):Prop:=freeNontriv ℓ k∧∀i<k,¬terminal ℓ i

include hFree hTerm in
theorem retained_meas (k:ℕ):MeasurableSet {ℓ|retained freeNontriv terminal ℓ k}:=by
  have he:{ℓ|retained freeNontriv terminal ℓ k}=
      {ℓ|freeNontriv ℓ k}∩⋂i:ℕ,{ℓ|i<k→¬terminal ℓ i}:=by
    ext ℓ;simp [retained]
  rw [he]
  apply (hFree k).inter
  apply MeasurableSet.iInter
  intro i
  by_cases hi:i<k
  · have he:{ℓ|i<k→¬terminal ℓ i}={ℓ|terminal ℓ i}ᶜ:=by ext ℓ;simp [hi]
    rw [he];exact (hTerm i).compl
  · have he:{ℓ:Λ|i<k→¬terminal ℓ i}=univ:=by ext ℓ;simp [hi]
    rw [he];exact MeasurableSet.univ

def before (ℓ:Λ)(k:ℕ):ℕ:=((Finset.range k).filter (retained freeNontriv terminal ℓ)).card

include hFree hTerm in
theorem before_meas (k:ℕ):Measurable (fun ℓ=>before freeNontriv terminal ℓ k):=by
  have he:(fun ℓ=>before freeNontriv terminal ℓ k)=
      fun ℓ=>∑i∈Finset.range k,if retained freeNontriv terminal ℓ i then (1:ℕ) else 0:=by
    funext ℓ
    simp [before,Finset.sum_filter]
  rw [he]
  exact Finset.measurable_sum _ fun i _=>measurable_const.ite (retained_meas freeNontriv terminal hFree hTerm i) measurable_const

def ordinal (ℓ:Λ)(j k:ℕ):Prop:=
  retained freeNontriv terminal ℓ k∧before freeNontriv terminal ℓ k=j

include hFree hTerm in
theorem ordinal_meas (j k:ℕ):MeasurableSet {ℓ|ordinal freeNontriv terminal ℓ j k}:=
  (retained_meas freeNontriv terminal hFree hTerm k).inter
    ((before_meas freeNontriv terminal hFree hTerm k) (measurableSet_singleton j))

theorem ordinal_unique (ℓ:Λ)(j:ℕ){k k':ℕ}
    (hk:ordinal freeNontriv terminal ℓ j k)(hk':ordinal freeNontriv terminal ℓ j k'):k=k':=by
  have hLt{u v:ℕ}(hu:u<v)(hR:retained freeNontriv terminal ℓ u):
      before freeNontriv terminal ℓ u<before freeNontriv terminal ℓ v:=by
    unfold before
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset_filter _ (Finset.range_mono hu.le),?_⟩
    intro he
    have hx:u∈(Finset.range v).filter (retained freeNontriv terminal ℓ):=Finset.mem_filter.2 ⟨Finset.mem_range.2 hu,hR⟩
    have hy:u∈(Finset.range u).filter (retained freeNontriv terminal ℓ):=he.symm ▸ hx
    exact (Nat.lt_irrefl u) (Finset.mem_range.1 (Finset.mem_filter.1 hy).1)
  rcases lt_trichotomy k k' with h|h|h
  · have hh:=hLt h hk.1
    rw [hk.2,hk'.2] at hh
    exact (lt_irrefl j hh).elim
  · exact h
  · have hh:=hLt h hk'.1
    rw [hk.2,hk'.2] at hh
    exact (lt_irrefl j hh).elim

variable {E:Type}[MeasurableSpace E](data:ℕ→Λ→E)(hData:∀k,Measurable (data k))
variable (j:ℕ)(fallback:E)

def ordinalValue (ℓ:Λ):E:=
  if h:∃k,ordinal freeNontriv terminal ℓ j k then data h.choose ℓ else fallback

include hFree hTerm hData in
theorem ordinal_value_meas:Measurable (ordinalValue freeNontriv terminal data j fallback):=by
  intro V hV
  let M:Set Λ:=⋃k:ℕ,{ℓ|ordinal freeNontriv terminal ℓ j k}
  have hM:MeasurableSet M:=MeasurableSet.iUnion fun k=>ordinal_meas freeNontriv terminal hFree hTerm j k
  have he:ordinalValue freeNontriv terminal data j fallback ⁻¹' V=
      (⋃k:ℕ,{ℓ|ordinal freeNontriv terminal ℓ j k}∩(data k ⁻¹' V)) ∪ (Mᶜ∩{ℓ|fallback∈V}):=by
    ext ℓ
    by_cases h:∃k,ordinal freeNontriv terminal ℓ j k
    · have hM':ℓ∈M:=mem_iUnion.2 h
      constructor
      · intro hz
        change ordinalValue freeNontriv terminal data j fallback ℓ∈V at hz
        unfold ordinalValue at hz
        rw [dif_pos h] at hz
        exact Or.inl (mem_iUnion.2 ⟨h.choose,h.choose_spec,hz⟩)
      · rintro (hz|hz)
        · obtain ⟨k,hk,hV⟩:=mem_iUnion.1 hz
          have he:=ordinal_unique freeNontriv terminal ℓ j h.choose_spec hk
          change ordinalValue freeNontriv terminal data j fallback ℓ∈V
          unfold ordinalValue
          rw [dif_pos h,he]
          exact hV
        · exact False.elim (hz.1 hM')
    · have hM':ℓ∉M:=fun hz=>h (mem_iUnion.1 hz)
      constructor
      · intro hz
        change ordinalValue freeNontriv terminal data j fallback ℓ∈V at hz
        unfold ordinalValue at hz
        rw [dif_neg h] at hz
        exact Or.inr ⟨hM',hz⟩
      · rintro (hz|hz)
        · obtain ⟨k,hk,_⟩:=mem_iUnion.1 hz
          exact False.elim (h ⟨k,hk⟩)
        · change ordinalValue freeNontriv terminal data j fallback ℓ∈V
          unfold ordinalValue
          rw [dif_neg h];exact hz.2
  rw [he]
  refine (MeasurableSet.iUnion fun k=>(ordinal_meas freeNontriv terminal hFree hTerm j k).inter (hData k hV)).union (hM.compl.inter ?_)
  exact (measurable_const : Measurable (fun _ : Λ=>fallback)) hV

end GeneralMultibrot.PrimitiveBorelRetainedOrdinals

end
