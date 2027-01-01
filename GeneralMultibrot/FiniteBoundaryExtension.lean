module

public import GeneralMultibrot.MultiplierChartGlobal
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! Continuous closed-disk extension of maps with finite cluster candidate
fibers. Compactness and connected caps suffice; no local-connectivity
assertion about the image boundary is used. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.FiniteBoundaryExtension

set_option maxHeartbeats 1000000

/-- On a boundary point of a disk, a continuous map into a compact set
admits a uniquely determined limit if a closed relation containing its
graph has a finite fiber. -/
theorem limit_of_finite_relation {f : ℂ→ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f (ball 0 1)) (hmap : MapsTo f (ball 0 1) K)
    {R : Set (ℂ × ℂ)} (hR : IsClosed R)
    (hgraph : ∀ z∈ball (0:ℂ) 1,(z,f z)∈R)
    {x : ℂ} (hx : x∈closedBall 0 1)
    (hfin : {y : ℂ | (x,y)∈R}.Finite) :
    ∃ y∈K,(x,y)∈R ∧ Tendsto f (𝓝[ball (0:ℂ) 1] x) (𝓝 y) := by
  let U := ball (0:ℂ) 1
  let D := closedBall (0:ℂ) 1
  let S := K∩{y : ℂ | (x,y)∈R}
  have hS : S.Finite := hfin.subset inter_subset_right
  have hxcl : x∈closure U := by
    rwa [closure_ball _ (by norm_num : (1:ℝ)≠0)]
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hclose (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ z in 𝓝[U] x, ∃ y∈S,‖f z-y‖<ε := by
    let O := ⋃ y∈S,ball y ε
    have hO : IsOpen O := isOpen_biUnion fun _ _=>isOpen_ball
    let B := K\O
    have hB : IsCompact B := hK.diff hO
    let P := Prod.fst '' ((D×ˢ B)∩R)
    have hP : IsClosed P := (((isCompact_closedBall (0:ℂ) (1:ℝ)).prod hB).inter_right hR).image continuous_fst |>.isClosed
    have hxP : x∉P := by
      rintro ⟨⟨z,y⟩,⟨⟨hzD,hyB⟩,hzy⟩,rfl⟩
      have hyS : y∈S := ⟨hyB.1,hzy⟩
      exact hyB.2 (mem_iUnion₂.2 ⟨y,hyS,mem_ball_self hε⟩)
    have hnear : ∀ᶠ z in 𝓝[U] x,z∉P :=
      (show ∀ᶠ z in 𝓝 x,z∉P from hP.isOpen_compl.mem_nhds hxP).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear,self_mem_nhdsWithin] with z hz hzU
    have hzO : f z∈O := by
      by_contra hno
      apply hz
      exact ⟨(z,f z),⟨⟨ball_subset_closedBall hzU,⟨hmap hzU,hno⟩⟩,hgraph z hzU⟩,rfl⟩
    obtain ⟨y,hyS,hy⟩ := mem_iUnion₂.1 hzO
    exact ⟨y,hyS,mem_ball_iff_norm.1 hy⟩
  obtain ⟨ε,hε,hsep⟩ : ∃ ε>0,∀ y∈S,∀ y'∈S,y≠y'→2*ε<‖y-y'‖ := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ y∈S,∀ y'∈S,y≠y'→2*ε<‖y-y'‖ := by
      refine (Filter.eventually_all_finite hS).2 fun y _=>(Filter.eventually_all_finite hS).2 fun y' _=>?_
      by_cases hne : y=y'
      · exact Eventually.of_forall fun _ h=>absurd hne h
      · have h2 : 0<‖y-y'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos h2))] with ε h3 _
        linarith
    obtain ⟨ε,h2,h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε,h3,h2⟩
  obtain ⟨r,hr,hcap⟩ := Metric.mem_nhdsWithin_iff.1 (hclose ε hε)
  let V := ball x r∩U
  have hV : V∈𝓝[U] x := by simpa [V,inter_comm] using inter_mem_nhdsWithin U (ball_mem_nhds x hr)
  obtain ⟨z,hz⟩ := (show ∀ᶠ z in 𝓝[U] x,z∈V from hV).exists
  obtain ⟨y,hy,hyz⟩ := hcap ⟨hz.1,hz.2⟩
  have hVconn : IsPreconnected (f '' V) := ((convex_ball x r).inter (convex_ball 0 1)).isPreconnected.image _
    (hf.mono inter_subset_right)
  have hVsub : f '' V ⊆ ball y ε := by
    refine hVconn.subset_left_of_subset_union (v:=⋃ y'∈S\{y},ball y' ε) isOpen_ball
      (isOpen_biUnion fun _ _=>isOpen_ball) ?_ ?_ ⟨f z,⟨z,hz,rfl⟩,mem_ball_iff_norm.2 hyz⟩
    · refine disjoint_iUnion₂_right.2 fun y' hy'=>ball_disjoint_ball ?_
      rw [dist_eq_norm]
      linarith [hsep y hy y' hy'.1 (fun h=>hy'.2 h.symm)]
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨y',hy',hwy⟩ := hcap ⟨hw.1,hw.2⟩
      by_cases h : y'=y
      · exact Or.inl (by rw [← h]; exact mem_ball_iff_norm.2 hwy)
      · exact Or.inr (mem_iUnion₂.2 ⟨y',⟨hy',h⟩,mem_ball_iff_norm.2 hwy⟩)
  refine ⟨y,hy.1,hy.2,Metric.tendsto_nhds.2 fun δ hδ=>?_⟩
  filter_upwards [hclose (min δ ε) (lt_min hδ hε),show ∀ᶠ z in 𝓝[U] x,z∈V from hV] with w hw hwV
  obtain ⟨y',hy',hwy'⟩ := hw
  have hwy := mem_ball_iff_norm.1 (hVsub ⟨w,hwV,rfl⟩)
  have he : y=y' := by
    by_contra hne
    have h := norm_sub_le (f w-y') (f w-y)
    rw [sub_sub_sub_cancel_left] at h
    linarith [hsep y hy y' hy' hne,hwy'.trans_le (min_le_right _ _)]
  rw [dist_eq_norm,he]
  exact hwy'.trans_le (min_le_left _ _)

/-- The continuation obtained by the finite-relation lemma is continuous
on the actual closed disk, still obeys the relation there, and agrees
with f on the open disk. -/
theorem exists_continuous_closedDisk_extension {f : ℂ→ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : ContinuousOn f (ball 0 1)) (hmap : MapsTo f (ball 0 1) K)
    {R : Set (ℂ × ℂ)} (hR : IsClosed R)
    (hgraph : ∀ z∈ball (0:ℂ) 1,(z,f z)∈R)
    (hfin : ∀ x∈closedBall (0:ℂ) 1,{y : ℂ | (x,y)∈R}.Finite) :
    ∃ F : ℂ→ℂ,ContinuousOn F (closedBall 0 1) ∧ EqOn F f (ball 0 1) ∧
      MapsTo F (closedBall 0 1) K ∧ ∀ x∈closedBall (0:ℂ) 1,(x,F x)∈R := by
  classical
  let U := ball (0:ℂ) 1
  let D := closedBall (0:ℂ) 1
  choose! F hFK hFR hlim using fun x hx=>limit_of_finite_relation hK hf hmap hR hgraph hx (hfin x hx)
  have hlim' : ∀ x∈D,Tendsto f (𝓝[U] x) (𝓝 (F x)) := hlim
  have hEq : EqOn F f U := by
    intro x hx
    have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
    exact tendsto_nhds_unique (hlim' x (ball_subset_closedBall hx)) (hf x hx)
  refine ⟨F,?_,hEq,hFK,hFR⟩
  intro x hx
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  have hxlim := hlim' x hx
  have hclose : ∀ᶠ w in 𝓝[U] x,‖f w-F x‖<ε/2 := by
    simpa only [dist_eq_norm] using hxlim.eventually (ball_mem_nhds _ (half_pos hε))
  obtain ⟨r,hr,hcap⟩ := Metric.mem_nhdsWithin_iff.1 hclose
  have hnear : ∀ᶠ x' in 𝓝[D] x, x'∈ball x (r/2) :=
    (show ∀ᶠ x' in 𝓝 x,x'∈ball x (r/2) from ball_mem_nhds _ (half_pos hr)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear,self_mem_nhdsWithin] with x' hx' hx'D
  have hx'cl : x'∈closure U := by rwa [closure_ball _ (by norm_num : (1:ℝ)≠0)]
  have : (𝓝[U] x').NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx'cl
  have hx'lim := hlim' x' hx'D
  have hev : ∀ᶠ w in 𝓝[U] x',f w∈closedBall (F x) (ε/2) := by
    filter_upwards [(show ∀ᶠ w in 𝓝 x',w∈ball x' (r/2) from ball_mem_nhds _ (half_pos hr)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hwU
    have hwx : w∈ball x r := by
      rw [mem_ball]
      have h := dist_triangle w x' x
      have h1 := mem_ball.1 hw
      have h2 := mem_ball.1 hx'
      linarith
    exact mem_closedBall_iff_norm.2 (hcap ⟨hwx,hwU⟩).le
  have hmem := isClosed_closedBall.mem_of_tendsto hx'lim hev
  exact (mem_closedBall.1 hmem).trans_lt (by linarith)

end GeneralMultibrot.FiniteBoundaryExtension
