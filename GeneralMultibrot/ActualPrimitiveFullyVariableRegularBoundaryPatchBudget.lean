/- Compact model-boundary patch budget, independent of every
physical copy and absolute renormalization period. Only actual
nonroot boundary labels need lie in the compact model boundary.
No continuous global tuning or parameter label map is required. -/
module
public import GeneralMultibrot.ActualPrimitiveRegularPseudohyperbolicCover
public import Mathlib.Data.Finset.Card
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualPrimitiveRegularPseudohyperbolicCover
open GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
namespace GeneralMultibrot.ActualPrimitiveFullyVariableRegularBoundaryPatchBudget
set_option maxHeartbeats 2500000

/-- Choose the finite model cover BEFORE considering any
individual physical copy. Each local model patch may select
a different finite family of true candidate centers for
each copy, and the local cardinal bound may itself depend on the model label; the
finite selected cover is fixed before i, so its sum is uniformly finite. -/
theorem actual_compact_model_fully_variable_regular_boundary_patch_budget
    {Y:Type*}[TopologicalSpace Y]{B:Set Y}(hB:IsCompact B)
    {I:Type*}(A:I→Set ℂ)(E:I→Set ℂ)
    (label:∀i,↥(frontier (A i)\E i)→Y)
    (hLabel:∀i z,label i z∈B)
    (hLocal:∀y∈B,∃V:Set Y,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧y∈V∧
      ∀i:I,∃C:Finset ℂ,C.card≤m∧(∀c∈C,‖c‖<1)∧
        (∀z:↥(frontier (A i)\E i),label i z∈V→∃c∈C,‖φ c z‖≤t)):
    ∃M:ℕ,∃T:ℝ,0<T∧T<1∧∀i:I,∃C:Finset ℂ,C.card≤M∧(∀c∈C,‖c‖<1)∧
      ∀z∈frontier (A i)\E i,∃c∈C,‖φ c z‖≤T:=by
  classical
  have hLocal':∀y:B,∃V:Set Y,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧(y:Y)∈V∧
      ∀i:I,∃C:Finset ℂ,C.card≤m∧(∀c∈C,‖c‖<1)∧
        (∀z:↥(frontier (A i)\E i),label i z∈V→∃c∈C,‖φ c z‖≤t):=
    fun y=>hLocal y y.2
  choose V m t ht ht1 hVo hVy hCV using hLocal'
  have hCov:B⊆⋃y:B,V y:=fun y hy=>mem_iUnion.2 ⟨⟨y,hy⟩,hVy ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩:=hB.elim_finite_subcover V hVo hCov
  have hFinite:∀s:Finset B,∃T:ℝ,0<T∧T<1∧∀y∈s,t y≤T:=by
    intro u
    induction u using Finset.induction_on with
    | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
    | @insert y u hy hu =>
      obtain ⟨T,hT,hT1,hTbound⟩:=hu
      refine ⟨max (t y) T,(ht y).trans_le (le_max_left _ _),max_lt (ht1 y) hT1,?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl|hz
      · exact le_max_left _ _
      · exact (hTbound z hz).trans (le_max_right _ _)
  obtain ⟨T,hT,hT1,hTB⟩:=hFinite s
  refine ⟨∑y∈s,m y,T,hT,hT1,?_⟩
  intro i
  choose C hCm hCD hCovers using (fun y:B=>hCV y i)
  let U:=s.biUnion C
  have hCard:U.card≤∑y∈s,m y:=by
    calc
      U.card≤∑y∈s,(C y).card:=Finset.card_biUnion_le
      _≤∑y∈s,m y:=Finset.sum_le_sum fun y hy=>hCm y
  have hU:∀z∈U,‖z‖<1:=by
    intro z hz
    obtain ⟨y,hy,hzC⟩:=Finset.mem_biUnion.1 hz
    exact hCD y z hzC
  refine ⟨U,hCard,hU,?_⟩
  intro z hz
  let z':↥(frontier (A i)\E i):=⟨z,hz⟩
  obtain ⟨y,hy⟩:=mem_iUnion.1 (hs (hLabel i z'))
  obtain ⟨hys,hyV⟩:=mem_iUnion.1 hy
  obtain ⟨v,hv,hClose⟩:=hCovers y z' hyV
  exact ⟨v,Finset.mem_biUnion.2 ⟨y,hys,hv⟩,hClose.trans (hTB y hys)⟩

/-- Direct final boundary metric consumer. The label covers
and patch counts are uniform, and each genuine actual
parameter map is conformal on its SAME unit disk. The
physical diameters are bounded by a single domain-independent
constant times the actual defining-center conformal radii. -/
theorem actual_uniform_physical_diameter_from_compact_fully_variable_regular_boundary_budget
    {Y:Type*}[TopologicalSpace Y]{B:Set Y}(hB:IsCompact B)
    {I:Type*}(A:I→Set ℂ)(E:I→Set ℂ)
    (hE:∀i,(E i).Countable)
    (hA:∀i,IsCompact (A i))(hAc:∀i,IsPreconnected (A i))(hAn:∀i,(A i).Nontrivial)
    (hD:∀i,A i⊆ball (0:ℂ) 1)(h0:∀i,(0:ℂ)∈A i)
    (label:∀i,↥(frontier (A i)\E i)→Y)(hLabel:∀i z,label i z∈B)
    (hLocal:∀y∈B,∃V:Set Y,∃m:ℕ,∃t:ℝ,0<t∧t<1∧IsOpen V∧y∈V∧
      ∀i:I,∃C:Finset ℂ,C.card≤m∧(∀c∈C,‖c‖<1)∧
        (∀z:↥(frontier (A i)\E i),label i z∈V→∃c∈C,‖φ c z‖≤t))
    (f:I→ℂ→ℂ)(hf:∀i,DifferentiableOn ℂ (f i) (ball 0 1))
    (hfi:∀i,InjOn (f i) (ball 0 1)):
    ∃K>0,∀i:I,Metric.diam (f i ''A i)≤K*‖deriv (f i) 0‖:=by
  classical
  obtain ⟨M,t,ht,ht1,hM⟩:=actual_compact_model_fully_variable_regular_boundary_patch_budget hB A E label hLabel hLocal
  let R:=Real.log ((1+t)/(1-t))
  have hR:0≤R:=Real.log_nonneg (by apply (le_div_iff₀ (by linarith)).2;linarith)
  let D:=2*(M:ℝ)*R
  let r:=(Real.exp D-1)/(Real.exp D+1)
  have hr1:r<1:=by apply (div_lt_iff₀ (by positivity)).2;linarith
  let K:=2/(1-r)^2
  have hK:0<K:=div_pos (by norm_num) (pow_pos (by linarith) _)
  refine ⟨K,hK,?_⟩
  intro i
  obtain ⟨C,hCm,hCD,hCov⟩:=hM i
  let c:C→ℂ:=Subtype.val
  have hCi:∀j:C,‖c j‖<1:=fun j=>hCD j j.2
  have hCard:Fintype.card C≤M:=by simpa using hCm
  have hNonroot:∀z∈frontier (A i)\E i,∃j:C,‖φ (c j) z‖≤t:=by
    intro z hz
    obtain ⟨v,hv,hClose⟩:=hCov z hz
    exact ⟨⟨v,hv⟩,hClose⟩
  have hFull:=actual_regular_pseudohyperbolic_cover (hA i) (hAc i) (hAn i) (hD i)
    c hCi ht ht1 (hE i) hNonroot
  have hDiam:=actual_physical_diameter_from_boundary_cover (hA i) (hAc i) (hD i)
    (h0 i) c hCi hR hFull (hf i) (hfi i)
  let D':=2*(Fintype.card C:ℝ)*R
  let r':=(Real.exp D'-1)/(Real.exp D'+1)
  have hD':D'≤D:=by
    dsimp[D',D]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 hCard) hR
  have he:Real.exp D'≤Real.exp D:=Real.exp_le_exp.mpr hD'
  have hr':r'≤r:=by
    dsimp[r',r]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hh0:0<1-r:=by linarith
  have hh1:(1-r)^2≤(1-r')^2:=pow_le_pow_left₀ hh0.le (by linarith) _
  change Metric.diam (f i ''A i)≤(2/(1-r')^2)*‖deriv (f i) 0‖ at hDiam
  refine hDiam.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  dsimp[K]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hh0 _) hh1
end GeneralMultibrot.ActualPrimitiveFullyVariableRegularBoundaryPatchBudget
