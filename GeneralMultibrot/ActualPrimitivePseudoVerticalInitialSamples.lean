/- Actual Borel first genuine low sample on every full vertical
proper prefix; no artificial selection of a sample after lifting. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
public import GeneralMultibrot.FoliatedRectangleFlow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped unitInterval
namespace GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
open GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
set_option maxHeartbeats 2500000
set_option Elab.async false
variable (Ω:Set (ℝ×ℝ))

def sample (j:ℕ):ℝ:=1/(j+2:ℝ)
lemma sample_pos (j:ℕ):0<sample j:=by unfold sample;positivity
lemma sample_lt_one (j:ℕ):sample j<1:=by
  unfold sample
  have h:1<(j:ℝ)+2:=by linarith [show 0≤(j:ℝ) by positivity]
  exact (div_lt_one (by positivity)).2 h

def goodSample (j:ℕ):Set ℝ:={x|∀t∈Ioc (0:ℝ) (sample j),(x,t)∈Ω}

/-- A fixed rational sampling height lies in the initial regular
vertical component exactly on a Borel set. The bad event is a
countable union of closed projections over compact height windows. -/
theorem good_sample_measurable (hΩ:IsOpen Ω)(j:ℕ):MeasurableSet (goodSample Ω j):=by
  let B:(n:ℕ)→Set (ℝ×Icc (sample n) (sample j)):=fun n=>{q|(q.1,q.2.val)∉Ω}
  have hB(n:ℕ):IsClosed (B n):=hΩ.isClosed_compl.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he:(goodSample Ω j)ᶜ=⋃n:ℕ,Prod.fst '' B n:=by
    ext x
    constructor
    · intro hx
      change ¬∀t∈Ioc (0:ℝ) (sample j),(x,t)∈Ω at hx
      push_neg at hx
      obtain ⟨t,ht,hNot⟩:=hx
      obtain ⟨n,hn⟩:=exists_nat_one_div_lt ht.1
      have hL:sample n<t:=lt_of_le_of_lt (by unfold sample;apply div_le_div_of_nonneg_left zero_le_one (by positivity);linarith) hn
      exact mem_iUnion.2 ⟨n,(x,⟨t,hL.le,ht.2⟩),hNot,rfl⟩
    · intro h
      obtain ⟨n,⟨q,hq,rfl⟩⟩:=mem_iUnion.1 h
      intro hx
      exact hq (hx q.2.val ⟨(sample_pos n).trans_le q.2.property.1,q.2.property.2⟩)
  have hm:MeasurableSet ((goodSample Ω j)ᶜ):=by
    rw [he];apply MeasurableSet.iUnion;intro n
    letI:CompactSpace (Icc (sample n) (sample j)):=isCompact_iff_compactSpace.mp (isCompact_Icc:IsCompact (Icc (sample n) (sample j)))
    exact (isClosedMap_fst_of_compactSpace _ (hB n)).measurableSet
  exact hm.of_compl

def firstSample (j:ℕ):Set ℝ:=goodSample Ω j\⋃i<j,goodSample Ω i

theorem first_sample_measurable (hΩ:IsOpen Ω)(j:ℕ):MeasurableSet (firstSample Ω j):=
  (good_sample_measurable Ω hΩ j).diff (MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun _=>good_sample_measurable Ω hΩ i)

theorem first_samples_disjoint:Pairwise (Disjoint on firstSample Ω):=by
  intro i j hij
  apply disjoint_left.2
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact hy.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨h,hx.1⟩⟩)
  · exact hx.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨h,hy.1⟩⟩)

/-- Every true initial regular vertical interval contains a genuine
first numbered sampling height. -/
theorem actual_initial_sample_exists {x r:ℝ}(hr:0<r)(hAll:∀t∈Ioc (0:ℝ) r,(x,t)∈Ω):
    ∃j,x∈firstSample Ω j:=by
  classical
  obtain ⟨j,hj⟩:=exists_nat_one_div_lt hr
  have hSm:sample j<r:=lt_of_le_of_lt (by unfold sample;apply div_le_div_of_nonneg_left zero_le_one (by positivity);linarith) hj
  have hEx:∃j,x∈goodSample Ω j:=⟨j,fun t ht=>hAll t ⟨ht.1,ht.2.trans hSm.le⟩⟩
  let k:=Nat.find hEx
  refine ⟨k,Nat.find_spec hEx,?_⟩
  intro h
  obtain ⟨i,h'⟩:=mem_iUnion.1 h
  obtain ⟨hi,he⟩:=mem_iUnion.1 h'
  exact Nat.find_min hEx (show i<Nat.find hEx from hi) he

def sampleDomain (j:ℕ):Set (ℝ×ℝ):=Prod.fst ⁻¹' firstSample Ω j∩verticalDomain Ω (sample j)
def initialDomain:Set (ℝ×ℝ):=⋃j,sampleDomain Ω j

theorem sample_domain_measurable (hΩ:IsOpen Ω)(j:ℕ):MeasurableSet (sampleDomain Ω j):=
  ((first_sample_measurable Ω hΩ j).preimage measurable_fst).inter
    ((vertical_domain_open Ω (sample j) hΩ).measurableSet)

theorem initial_domain_measurable (hΩ:IsOpen Ω):MeasurableSet (initialDomain Ω):=
  MeasurableSet.iUnion (sample_domain_measurable Ω hΩ)

/-- Every height of every true initial regular physical prefix is
contained in the single first-sample component. Thus all retained
pieces are included in this measurable domain, without a measurable
choice of the retained final contact. -/
theorem actual_prefix_in_initial_domain {x t:ℝ}(ht:0<t)(hAll:∀s∈Ioc (0:ℝ) t,(x,s)∈Ω):
    (x,t)∈initialDomain Ω:=by
  obtain ⟨j,hj⟩:=actual_initial_sample_exists Ω ht hAll
  refine mem_iUnion.2 ⟨j,hj,?_⟩
  intro u
  have hLow:0<sample j+(u:ℝ)*(t-sample j):=by
    have h:=mul_nonneg (sub_nonneg.2 u.property.2) (sample_pos j).le
    by_cases hu:(u:ℝ)=0
    · rw [hu];simp [sample_pos]
    · nlinarith [mul_pos (lt_of_le_of_ne u.property.1 (Ne.symm hu)) ht]
  have hTop:sample j+(u:ℝ)*(t-sample j)≤max (sample j) t:=by
    rcases le_total (sample j) t with hh|hh
    · rw [max_eq_right hh];nlinarith [mul_le_mul_of_nonneg_right u.property.2 (sub_nonneg.2 hh)]
    · rw [max_eq_left hh];nlinarith [mul_nonpos_of_nonneg_of_nonpos u.property.1 (sub_nonpos.2 hh)]
  rcases le_total (sample j) t with h|h
  · exact hAll _ ⟨hLow,by rwa [max_eq_right h] at hTop⟩
  · exact hj.1 _ ⟨hLow,by rwa [max_eq_left h] at hTop⟩
end GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples
