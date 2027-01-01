/-
SPDX-License-Identifier: Apache-2.0
Joint continuous interpolation along the unique regulated segments
of an actual finite rooted hull. A strict continuous Whitney size on
nonempty compact plane sets supplies an intrinsic arc parameter;
no rectifiability, metric-tree or abstract graph premise is needed.
-/
module
public import GeneralMultibrot.PrimitiveFiniteRegulatedHull
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Filter Topology Metric Function
open TopologicalSpace
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.PrimitiveRegulatedInterpolation
noncomputable section
set_option maxHeartbeats 5000000

/-- Whitney size on actual nonempty compact subsets of the plane.
A countable dense sequence detects every strict enlargement. -/
def whitneyTerm (n : ℕ) (S : NonemptyCompacts ℂ) : ℝ :=
  (1/2:ℝ)^n/(1+infDist (denseSeq ℂ n) (S:Set ℂ))

def whitney (S : NonemptyCompacts ℂ) : ℝ := ∑' n,whitneyTerm n S

lemma whitneyTerm_nonneg (n : ℕ) (S : NonemptyCompacts ℂ) :
    0≤whitneyTerm n S := div_nonneg (by positivity) (by have := infDist_nonneg (x:=denseSeq ℂ n) (s:=(S:Set ℂ)); linarith)

lemma whitneyTerm_bound (n : ℕ) (S : NonemptyCompacts ℂ) :
    whitneyTerm n S≤(1/2:ℝ)^n := by
  unfold whitneyTerm
  apply div_le_self (by positivity)
  have := infDist_nonneg (x:=denseSeq ℂ n) (s:=(S:Set ℂ))
  linarith

lemma whitneyTerm_summable (S : NonemptyCompacts ℂ) : Summable (fun n=>whitneyTerm n S) :=
  Summable.of_nonneg_of_le (fun n=>whitneyTerm_nonneg n S) (fun n=>whitneyTerm_bound n S)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem whitney_continuous : Continuous whitney := by
  unfold whitney
  apply continuous_tsum (u:=fun n=>(1/2:ℝ)^n)
  · intro n
    unfold whitneyTerm
    exact continuous_const.div (continuous_const.add (NonemptyCompacts.lipschitz_infDist_const _).continuous)
      (fun S=>by have := infDist_nonneg (x:=denseSeq ℂ n) (s:=(S:Set ℂ)); linarith)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro n S
    rw [Real.norm_of_nonneg (whitneyTerm_nonneg n S)]
    exact whitneyTerm_bound n S

theorem whitneyTerm_mono {S T : NonemptyCompacts ℂ} (h : (S:Set ℂ)⊆T) (n : ℕ) :
    whitneyTerm n S≤whitneyTerm n T := by
  unfold whitneyTerm
  apply div_le_div_of_nonneg_left (by positivity)
    (by have := infDist_nonneg (x:=denseSeq ℂ n) (s:=(T:Set ℂ)); linarith)
  gcongr
  exact infDist_le_infDist_of_subset h S.nonempty

theorem whitney_mono {S T : NonemptyCompacts ℂ} (h : (S:Set ℂ)⊆T) :
    whitney S≤whitney T :=
  Summable.tsum_le_tsum (whitneyTerm_mono h) (whitneyTerm_summable S) (whitneyTerm_summable T)

theorem whitney_strict {S T : NonemptyCompacts ℂ} (h : (S:Set ℂ)⊆T)
    {z : ℂ} (hz : z∈T) (hzS : z∉S) : whitney S<whitney T := by
  let δ := infDist z (S:Set ℂ)
  have hδ : 0<δ := (S.isCompact.isClosed.notMem_iff_infDist_pos S.nonempty).1 hzS
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.1 (denseRange_denseSeq ℂ) z (δ/4) (by linarith)
  have hSmall : infDist (denseSeq ℂ n) (T:Set ℂ)<δ/4 :=
    (infDist_le_dist_of_mem hz).trans_lt (by rwa [dist_comm])
  have hLarge : δ/2 < infDist (denseSeq ℂ n) (S:Set ℂ) := by
    have hh : δ ≤ infDist (denseSeq ℂ n) (S:Set ℂ)+dist z (denseSeq ℂ n) := infDist_le_infDist_add_dist
    linarith [show dist z (denseSeq ℂ n)<δ/4 from hn]
  have hLt : whitneyTerm n S<whitneyTerm n T := by
    unfold whitneyTerm
    apply div_lt_div_of_pos_left (by positivity)
      (by have := infDist_nonneg (x:=denseSeq ℂ n) (s:=(T:Set ℂ));linarith)
    linarith
  exact Summable.tsum_lt_tsum_of_nonneg (fun n=>whitneyTerm_nonneg n S)
    (whitneyTerm_mono h) hLt (whitneyTerm_summable T)

variable {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ} {o : ℂ} {Y : Set ℂ}
variable (A : Fin' K φ o Y)
local notation "Q" => hull K φ o Y
local notation "⟦" x ", " y "⟧" => seg K φ x y

/-- Actual compact regulated segment between two hull points. -/
def segmentCompact (u : Q×Q) : NonemptyCompacts ℂ :=
  ⟨⟨⟦(u.1:ℂ),(u.2:ℂ)⟧,A.cpt (A.sub u.1.property) (A.sub u.2.property)⟩,
    ⟨u.1,A.left (A.sub u.1.property) (A.sub u.2.property)⟩⟩

/-- All small changes of either endpoint of the true finite-rooted
hull produce short regulated side segments; the segment itself is
therefore continuous in the Hausdorff metric. -/
theorem segmentCompact_continuous : Continuous (segmentCompact A) := by
  apply continuous_iff_continuousAt.2
  intro u
  refine Metric.tendsto_nhds.2 fun ε hε=>?_
  let r := ε/3
  have hr : 0<r := by dsimp [r];linarith
  have hNear (x : Q) : ∀ᶠ y : Q in 𝓝 x,⟦(y:ℂ),(x:ℂ)⟧⊆ball (x:ℂ) r := by
    have hh := A.near x.property (ball_mem_nhds _ hr)
    rw [←map_nhds_subtype_val x] at hh
    exact hh
  filter_upwards [(hNear u.1).prod_nhds (hNear u.2)] with v hv
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine (hausdorffDist_le_of_mem_dist (show 0≤2*r by positivity) ?_ ?_).trans_lt ?_
  · intro z hz
    have kz := A.sub v.1.property
    have kw := A.sub v.2.property
    have kx := A.sub u.1.property
    have ky := A.sub u.2.property
    rcases A.tri kz kx kw hz with h|h
    · exact ⟨u.1,A.left kx ky,(mem_ball.1 (hv.1 h)).le.trans (by linarith)⟩
    · rcases A.tri kx ky kw h with h'|h'
      · exact ⟨z,h',by simp;positivity⟩
      · have h'' : z∈⟦(v.2:ℂ),(u.2:ℂ)⟧ := by rwa [←A.symm kw ky]
        exact ⟨u.2,A.right kx ky,(mem_ball.1 (hv.2 h'')).le.trans (by linarith)⟩
  · intro z hz
    have kz := A.sub v.1.property
    have kw := A.sub v.2.property
    have kx := A.sub u.1.property
    have ky := A.sub u.2.property
    rcases A.tri kx kz ky hz with h|h
    · have h' : z∈⟦(v.1:ℂ),(u.1:ℂ)⟧ := by rwa [←A.symm kz kx]
      have hzR := mem_ball.1 (hv.1 h')
      have hvR := mem_ball.1 (hv.1 (A.left kz kx))
      exact ⟨v.1,A.left kz kw,(dist_triangle z (u.1:ℂ) v.1).trans (by rw [dist_comm (u.1:ℂ)];linarith)⟩
    · rcases A.tri kz kw ky h with h'|h'
      · exact ⟨z,h',by simp;positivity⟩
      · have hzR := mem_ball.1 (hv.2 h')
        have hvR := mem_ball.1 (hv.2 (A.left kw ky))
        exact ⟨v.2,A.right kz kw,(dist_triangle z (u.2:ℂ) v.2).trans (by rw [dist_comm (u.2:ℂ)];linarith)⟩
  · dsimp [r];linarith

def segSize (u : Q×Q) : ℝ := whitney (segmentCompact A u)

theorem segSize_continuous : Continuous (segSize A) :=
  whitney_continuous.comp (segmentCompact_continuous A)

/-- Joint continuity of distance from a third physical hull point
to the actual regulated segment. -/
theorem moving_seg_distance_continuous :
    Continuous (fun u : (Q×Q)×Q=>infDist (u.2:ℂ) (segmentCompact A u.1:Set ℂ)) :=
  NonemptyCompacts.uniformContinuous_infDist.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk ((segmentCompact_continuous A).comp continuous_fst))

/-- Size is nondecreasing with progress along any true regulated
segment from fixed initial point. -/
theorem segSize_mono {x y z : Q} (hz : (z:ℂ)∈⟦(x:ℂ),(y:ℂ)⟧) :
    segSize A (x,z)≤segSize A (x,y) :=
  whitney_mono (A.sub' (A.sub x.property) (A.sub y.property) (A.left (A.sub x.property) (A.sub y.property)) hz)

/-- Size strictly increases except when the endpoints coincide. -/
theorem segSize_strict {x y z : Q} (hz : (z:ℂ)∈⟦(x:ℂ),(y:ℂ)⟧) (hne : z≠y) :
    segSize A (x,z)<segSize A (x,y) := by
  have hx := A.sub x.property
  have hy := A.sub y.property
  have hzK := A.sub z.property
  refine whitney_strict (A.sub' hx hy (A.left hx hy) hz) (A.right hx hy) ?_
  intro h
  have he := A.H.seg_antisymm A.hJ A.hAF hy hx (by rwa [A.symm hx hy])
    (by rwa [A.symm hx hzK])
  exact hne (Subtype.ext he)

/-- The parameter value attained on an actual regulated segment is
unique and exists for every normalized interpolation parameter. -/
theorem seg_parameter_unique (s : unitInterval) (x y : Q) :
    ∃! z : Q,(z:ℂ)∈⟦(x:ℂ),(y:ℂ)⟧ ∧
      segSize A (x,z)=(1-(s:ℝ))*segSize A (x,x)+(s:ℝ)*segSize A (x,y) := by
  let U : Set Q := {z | (z:ℂ)∈⟦(x:ℂ),(y:ℂ)⟧}
  have hU : IsPreconnected U := by
    change IsPreconnected (Subtype.val ⁻¹' ⟦(x:ℂ),(y:ℂ)⟧ : Set Q)
    rw [←IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,
      inter_eq_right.2 (A.seg_sub x.property y.property)]
    exact A.pre (A.sub x.property) (A.sub y.property)
  let g : Q→ℝ := fun z=>segSize A (x,z)
  have hg : Continuous g := (segSize_continuous A).comp (continuous_const.prodMk continuous_id)
  have hImage := (hU.image g hg.continuousOn).ordConnected
  have hxU : x∈U := A.left (A.sub x.property) (A.sub y.property)
  have hyU : y∈U := A.right (A.sub x.property) (A.sub y.property)
  have hLe := segSize_mono A hxU
  let t := (1-(s:ℝ))*g x+(s:ℝ)*g y
  have ht : t∈Icc (g x) (g y) := by
    have hs0 := s.property.1
    have hs1 := s.property.2
    change g x≤g y at hLe
    constructor <;> dsimp [t] <;> nlinarith [mul_nonneg hs0 (sub_nonneg.2 hLe),
      mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hLe)]
  obtain ⟨z,hz,hgZ⟩ := hImage.out (mem_image_of_mem g hxU) (mem_image_of_mem g hyU) ht
  refine ⟨z,⟨hz,hgZ⟩,?_⟩
  rintro w ⟨hw,hew⟩
  by_contra hn
  rcases A.H.seg_linear A.hJ A.hAF (A.sub x.property) (A.sub y.property) hw hz with h|h
  · exact (ne_of_lt (segSize_strict A h hn)) (hew.trans hgZ.symm)
  · exact (ne_of_lt (segSize_strict A h (Ne.symm hn))) (hgZ.trans hew.symm)

include A in
/-- Joint continuous real interpolation along every actual regulated
segment of the finite rooted hull. Each slice remains on the true
geometric segment, including all intermediate endpoints. -/
theorem actual_segment_interpolation :
    ∃ I : C(unitInterval×(Q×Q),Q),
      (∀ (s : unitInterval) (x y : Q),(I (s,(x,y)):ℂ)∈⟦(x:ℂ),(y:ℂ)⟧) ∧
      (∀ x y,I (0,(x,y))=x) ∧ (∀ x y,I (1,(x,y))=y) ∧
      (∀ (s : unitInterval) (x y : Q),0<(s:ℝ)→(s:ℝ)<1→x≠y→
        I (s,(x,y))≠x ∧ I (s,(x,y))≠y) := by
  let P := unitInterval×(Q×Q)
  let I : P→Q := fun u=>(seg_parameter_unique A u.1 u.2.1 u.2.2).choose
  have hI (u : P) := (seg_parameter_unique A u.1 u.2.1 u.2.2).choose_spec
  haveI : CompactSpace Q := isCompact_iff_compactSpace.1 A.compact
  let S : Set (P×Q) := {u | (u.2:ℂ)∈⟦(u.1.2.1:ℂ),(u.1.2.2:ℂ)⟧}
  have hSc : IsClosed S := by
    have he : S=(fun u : P×Q=>infDist (u.2:ℂ) (segmentCompact A u.1.2:Set ℂ)) ⁻¹' {0} := by
      ext u
      exact ((segmentCompact A u.1.2).isCompact.isClosed.mem_iff_infDist_zero (segmentCompact A u.1.2).nonempty)
    rw [he]
    exact isClosed_singleton.preimage ((moving_seg_distance_continuous A).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  let G : P×Q→ℝ := fun u=>segSize A (u.1.2.1,u.2)
  let H : P×Q→ℝ := fun u=>(1-(u.1.1:ℝ))*segSize A (u.1.2.1,u.1.2.1)+
    (u.1.1:ℝ)*segSize A (u.1.2.1,u.1.2.2)
  have hX : Continuous (fun u : (unitInterval×(Q×Q))×Q=>u.1.2.1) := by fun_prop
  have hY : Continuous (fun u : (unitInterval×(Q×Q))×Q=>u.1.2.2) := by fun_prop
  have hS0 : Continuous (fun u : (unitInterval×(Q×Q))×Q=>(u.1.1:ℝ)) := by fun_prop
  have hG : Continuous G := (segSize_continuous A).comp (hX.prodMk continuous_snd)
  have hH : Continuous H :=
    ((continuous_const.sub hS0).mul ((segSize_continuous A).comp (hX.prodMk hX))).add
      (hS0.mul ((segSize_continuous A).comp (hX.prodMk hY)))
  have hGraph : I.graph=S∩{u | G u=H u} := by
    ext u
    constructor
    · intro hu
      have he : I u.1=u.2 := hu
      have hp := (hI u.1).1
      change (I u.1:ℂ)∈⟦(u.1.2.1:ℂ),(u.1.2.2:ℂ)⟧ ∧
        segSize A (u.1.2.1,I u.1)=H u at hp
      rw [he] at hp
      exact hp
    · intro hu
      change I u.1=u.2
      exact ((hI u.1).2 u.2 hu).symm
  have hIc : Continuous I := continuous_of_isClosed_graph (hGraph.symm ▸ hSc.inter (isClosed_eq hG hH))
  refine ⟨⟨I,hIc⟩,fun s x y=>(hI (s,(x,y))).1.1,?_,?_,?_⟩
  · intro x y
    exact ((hI (0,(x,y))).2 x ⟨A.left (A.sub x.property) (A.sub y.property),by simp⟩).symm
  · intro x y
    exact ((hI (1,(x,y))).2 y ⟨A.right (A.sub x.property) (A.sub y.property),by simp⟩).symm

  · intro s x y hs0 hs1 hne
    have hLt := segSize_strict A (A.left (A.sub x.property) (A.sub y.property)) hne
    have hparam : segSize A (x,I (s,(x,y)))=(1-(s:ℝ))*segSize A (x,x)+(s:ℝ)*segSize A (x,y) :=
      (hI (s,(x,y))).1.2
    constructor
    · intro h
      change I (s,(x,y))=x at h
      rw [h] at hparam
      nlinarith [mul_pos hs0 (sub_pos.2 hLt)]
    · intro h
      change I (s,(x,y))=y at h
      rw [h] at hparam
      nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 hLt)]

end
end GeneralMultibrot.PrimitiveRegulatedInterpolation
