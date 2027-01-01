/-
SPDX-License-Identifier: Apache-2.0
Actual parabolic/bounded Fatou-component accesses cannot fold two
distinct disk-boundary marks together. We need only the physical limits
along a single actual crosscut. The proof is the degree-neutral
Jordan/fullness argument plus local circular boundary uniqueness, not
an assumed boundary chart or local connectivity.
-/
module
public import GeneralMultibrot.SatelliteAccessCrosscut
public import GeneralMultibrot.ActualJuliaJordanHull
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ArcConstancy
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ClusterSet

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval TauCeti
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualJuliaJordanHull
namespace GeneralMultibrot.SatelliteAccessNoFold
noncomputable section
set_option maxHeartbeats 2200000
open scoped Classical

/-- A nonempty physical side of a Jordan crosscut cannot approach
an entire circular arc through only one boundary point. This lemma
uses properness of the genuine holomorphic injection, compactness of
the actual filled Julia set, and local analytic continuation by zero. -/
theorem no_arc_under_jordan_side {d : ℕ} (hd : 2≤d) {c p : ℂ}
    {H : ℂ→ℂ} (hHd : DifferentiableOn ℂ H (ball 0 1))
    (hHi : InjOn H (ball 0 1)) (hImg : H '' ball 0 1=fatouComponent d c 0)
    {C : Set ℂ} (hC : IsJordanCurve C)
    (hIns : filledHull C\C⊆fatouComponent d c 0)
    (hBound : C⊆fatouComponent d c 0∪{p})
    {w₀ : ℂ} (hw₀ : w₀∈sphere (0:ℂ) 1) {ε : ℝ} (hε : 0<ε)
    (hNear : MapsTo H (ball w₀ ε∩ball 0 1) (filledHull C\C)) : False := by
  let U := fatouComponent d c 0
  let V := ball w₀ ε
  have hVo : IsOpen V := isOpen_ball
  have hUm : MapsTo H (ball 0 1) U := by
    intro x hx;change H x∈fatouComponent d c 0;rw [←hImg];exact mem_image_of_mem H hx
  have hK : MapsTo H (ball 0 1) (filledJuliaSet d c) := fun _ hz=>
    interior_subset (connectedComponentIn_subset _ _ (hUm hz))
  have hUo : IsOpen U := fatouComponent_isOpen d c 0
  have hL (w : ℂ) (hw : w∈V∩sphere 0 1) : Tendsto H (𝓝[ball 0 1] w) (𝓝 p) := by
    have hW : w∈frontier (ball (0:ℂ) 1) := by rw [frontier_ball _ one_ne_zero];exact hw.2
    refine (isCompact_filledJuliaSet hd c).tendsto_nhds_of_unique_mapClusterPt
      (mem_of_superset self_mem_nhdsWithin hK) ?_
    intro z hz hzcl
    have hzcl' : z∈clusterSetOn H (ball 0 1) w := mem_clusterSetOn_iff.mpr hzcl
    have hzFront := clusterSetOn_subset_frontier_image isOpen_ball hHd hHi hW hzcl'
    rw [hImg,hUo.frontier_eq] at hzFront
    have hzHull : z∈filledHull C := by
      rw [←clusterSetOn_inter_of_mem_nhds (f:=H) (U:=ball 0 1) (hVo.mem_nhds hw.1)] at hzcl'
      have h := clusterSetOn_subset_closure_image hzcl'
      have himage : H '' (ball (0:ℂ) 1∩V)⊆filledHull C\C :=
        by
          rintro y ⟨x,hx,he⟩
          rw [←he];exact hNear ⟨hx.2,hx.1⟩
      have h' := closure_mono himage h
      rwa [hC.closure_filledHull_sdiff] at h'
    have hzC : z∈C := by
      by_contra hh
      exact hzFront.2 (hIns ⟨hzHull,hh⟩)
    exact (hBound hzC).resolve_left hzFront.2
  let B := ball (0:ℂ) 1
  let F := B.piecewise H (fun _=>p)
  have hFE : EqOn F H B := fun z hz=>Set.piecewise_eq_of_mem _ _ _ hz
  have hFdiff : DifferentiableOn ℂ F B := hHd.congr hFE
  have hFi : InjOn F B := fun a ha b hb he=>hHi ha hb (by rwa [hFE ha,hFE hb] at he)
  have hFc : ContinuousOn F (V∩closedBall 0 1) := by
    intro z hz
    by_cases hzB : z∈B
    · have hN : F =ᶠ[𝓝 z] H := by
        filter_upwards [show ∀ᶠ w in 𝓝 z,w∈B from isOpen_ball.mem_nhds hzB] with w hw
        exact hFE hw
      exact ((hHd z hzB).differentiableAt (isOpen_ball.mem_nhds hzB)).continuousAt.congr hN.symm |>.continuousWithinAt
    · have hzS : z∈sphere (0:ℂ) 1 := by
        exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz.2) (le_of_not_gt (fun h=>hzB (mem_ball.mpr h))))
      have hFz : F z=p := Set.piecewise_eq_of_notMem _ _ _ hzB
      rw [Metric.continuousWithinAt_iff,hFz]
      intro δ hδ
      have hT := hL z ⟨hz.1,hzS⟩
      obtain ⟨η,hη,hηP⟩ := Metric.tendsto_nhdsWithin_nhds.mp hT δ hδ
      refine ⟨η,hη,fun w hw hdw=>?_⟩
      by_cases hwB : w∈B
      · rw [hFE hwB];exact hηP hwB hdw
      · change dist (B.piecewise H (fun _=>p) w) p<δ
        rw [Set.piecewise_eq_of_notMem _ _ _ hwB,dist_self];exact hδ
  have hFr : EqOn F (fun _=>p) (V∩sphere 0 1) := by
    intro z hz
    apply Set.piecewise_eq_of_notMem
    intro h
    have he := mem_ball.mp h
    rw [mem_sphere.mp hz.2] at he
    exact (lt_irrefl (1:ℝ)) he
  exact (not_eqOn_const_inter_sphere_of_injOn one_pos hVo hFc hFdiff hFi
    ⟨w₀,mem_ball_self hε,hw₀⟩ p) hFr

/-- Two distinct actual disk-access ends cannot have the same
physical landing if an actual continuous short crosscut joins them.
The fatouComponent is the actual component of the filled Julia set;
no closed conformal chart or boundary regularity is assumed. -/
theorem actual_crosscut_no_fold {d : ℕ} (hd : 2≤d) {c p a b : ℂ}
    {H : ℂ→ℂ} (hHd : DifferentiableOn ℂ H (ball 0 1))
    (hHi : InjOn H (ball 0 1)) (hImg : H '' ball 0 1=fatouComponent d c 0)
    (ha : a∈sphere (0:ℂ) 1) (hb : b∈sphere (0:ℂ) 1) (hab : a≠b)
    (γ : Path a b) (hγ : Injective γ)
    (hγB : ∀ t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1)
    (hp : p∈closure (fatouComponent d c 0)) (hpAway : p∉fatouComponent d c 0)
    {ξ : ℝ→ℂ} (hξ : ContinuousOn ξ (Icc 0 1)) (hξ0 : ξ 0=p) (hξ1 : ξ 1=p)
    (hEq : ∀ t∈Ioo (0:ℝ) 1,ξ t=H (γ.extend t)) : False := by
  let U := fatouComponent d c 0
  have hUm : MapsTo H (ball 0 1) U := by
    intro x hx;change H x∈fatouComponent d c 0;rw [←hImg];exact mem_image_of_mem H hx
  have hγOpen (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : γ.extend t∈ball (0:ℂ) 1 := by
    let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
    rw [←show (t':ℝ)=t from rfl,γ.extend_extends']
    exact hγB t' ht
  have hξU (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : ξ t∈U := hEq t ht ▸ hUm (hγOpen t ht)
  have hξInj : InjOn ξ (Ico 0 1) := by
    intro s hs t ht he
    rcases eq_or_lt_of_le hs.1 with hs0|hs0
    · rcases eq_or_lt_of_le ht.1 with ht0|ht0
      · linarith
      · rw [←hs0,hξ0] at he
        exact False.elim (hpAway (he ▸ hξU t ⟨ht0,ht.2⟩))
    · rcases eq_or_lt_of_le ht.1 with ht0|ht0
      · rw [←ht0,hξ0] at he
        exact False.elim (hpAway (he ▸ hξU s ⟨hs0,hs.2⟩))
      · rw [hEq s ⟨hs0,hs.2⟩,hEq t ⟨ht0,ht.2⟩] at he
        have he' := hHi (hγOpen s ⟨hs0,hs.2⟩) (hγOpen t ⟨ht0,ht.2⟩) he
        let s' : I := ⟨s,hs.1,hs.2.le⟩
        let t' : I := ⟨t,ht.1,ht.2.le⟩
        change γ.extend (s':ℝ)=γ.extend (t':ℝ) at he'
        rw [γ.extend_extends',γ.extend_extends'] at he'
        exact congrArg Subtype.val (hγ he')
  let C := ξ '' Icc (0:ℝ) 1
  have hC : IsJordanCurve C := isJordanCurve_image_Icc one_pos hξ (hξ0.trans hξ1.symm) hξInj
  have hBound : C⊆U∪{p} := by
    rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,hξ0];exact Or.inr rfl
    rcases eq_or_lt_of_le ht.2 with ht1|ht1
    · rw [ht1,hξ1];exact Or.inr rfl
    exact Or.inl (hξU t ⟨ht0,ht1⟩)
  have hCsub : C⊆closure U := hBound.trans (union_subset subset_closure (singleton_subset_iff.mpr hp))
  have hCmeet : (C∩U).Nonempty := ⟨ξ (1/2),mem_image_of_mem _ (by norm_num),hξU _ (by norm_num)⟩
  let D' := filledHull C\C
  have hD'U : D'⊆U := actual_jordan_inside_fatou_component hd hC hCsub hCmeet
  obtain ⟨v,hv⟩ := hC.nonempty_filledHull_sdiff
  obtain ⟨z,hz,hzv⟩ := (show v∈H '' ball 0 1 by rw [hImg];exact hD'U hv)
  have hzD : H z∈D' := hzv.symm ▸ hv
  have hNotC : H z∉C := hzD.2
  have hCross (x : ℂ) (hx : x∈ball (0:ℂ) 1) (hxγ : x∈range γ) : H x∈C := by
    obtain ⟨t,rfl⟩ := hxγ
    have ht : t∈Ioo (0:I) 1 := by
      refine ⟨lt_of_le_of_ne (show (0:I)≤t from t.2.1) ?_,lt_of_le_of_ne (show t≤(1:I) from t.2.2) ?_⟩
      · rintro rfl
        rw [γ.source] at hx
        have he := mem_ball.mp hx;rw [mem_sphere.mp ha] at he;exact (lt_irrefl (1:ℝ)) he
      · rintro rfl
        rw [γ.target] at hx
        have he := mem_ball.mp hx;rw [mem_sphere.mp hb] at he;exact (lt_irrefl (1:ℝ)) he
    refine ⟨t,t.2,?_⟩
    rw [hEq _ ht,γ.extend_extends']
  have hzAway : z∉range γ := fun h=>hNotC (hCross z hz h)
  have hAux (W : Set ℂ) (hW : IsPreconnected W) (hWB : W⊆ball (0:ℂ) 1\range γ)
      (hzW : z∈W) (hNear : ∃ w∈sphere (0:ℂ) 1,∃ ε>0,ball w ε∩ball (0:ℂ) 1⊆W) : False := by
    have hAvoid : H '' W⊆Cᶜ := by
      rintro _ ⟨x,hx,rfl⟩ ⟨t,ht,htx⟩
      rcases eq_or_lt_of_le ht.1 with ht0|ht0
      · rw [←ht0,hξ0] at htx
        exact hpAway (htx ▸ hUm (hWB hx).1)
      rcases eq_or_lt_of_le ht.2 with ht1|ht1
      · rw [ht1,hξ1] at htx
        exact hpAway (htx ▸ hUm (hWB hx).1)
      rw [hEq t ⟨ht0,ht1⟩] at htx
      have he := hHi (hγOpen t ⟨ht0,ht1⟩) (hWB hx).1 htx
      exact (hWB hx).2 ⟨⟨t,ht⟩,by rw [←he,γ.extend_apply ht]⟩
    have hWC := hW.image H (hHd.continuousOn.mono (fun x hx=>(hWB hx).1))
    have hWD : MapsTo H W D' := by
      have h := hWC.subset_connectedComponentIn (mem_image_of_mem H hzW) hAvoid
      rw [←hC.filledHull_sdiff_eq_connectedComponentIn hzD] at h
      exact fun x hx=>h (mem_image_of_mem H hx)
    obtain ⟨w,hw,ε,hε,hsub⟩ := hNear
    exact no_arc_under_jordan_side hd hHd hHi hImg hC hD'U hBound hw hε (hWD.mono_left hsub)
  obtain ⟨α,β,D,E,hα,hβ,hUnion,hInter,hDo,hEo,hDn,hEn,hDc,hEc,hDis,hPart,hDB,hEB,hDcomp,hEcomp,hDF,hEF,hDnear,hEnear⟩ :=
    GeneralMultibrot.SatelliteAccessCrosscut.exhaustive_disk_marked_crosscut_cells ha hb hab γ hγ hγB
  have hNear {x y : ℂ} (A : Path x y) (hA : Injective A) (hAS : range A⊆sphere (0:ℂ) 1)
      {W : Set ℂ} (hNear : ∀ w∈range A\{x,y},∃ ε>0,ball w ε∩ball (0:ℂ) 1⊆W) :
      ∃ w∈sphere (0:ℂ) 1,∃ ε>0,ball w ε∩ball (0:ℂ) 1⊆W := by
    let u : I := ⟨1/2,by norm_num⟩
    have hx : A u≠x := fun h=>by have he:=hA (h.trans A.source.symm);have hh:=congrArg Subtype.val he;norm_num [u] at hh
    have hy : A u≠y := fun h=>by have he:=hA (h.trans A.target.symm);have hh:=congrArg Subtype.val he;norm_num [u] at hh
    exact ⟨A u,hAS (mem_range_self u),hNear _ ⟨mem_range_self u,fun h=>h.elim hx hy⟩⟩
  have hzDE : z∈D∪E := hPart.symm ▸ ⟨hz,hzAway⟩
  rcases hzDE with hzD|hzE
  · exact hAux D hDc hDB hzD (hNear α hα (hUnion ▸ subset_union_left) hDnear)
  · exact hAux E hEc hEB hzE (hNear β hβ (hUnion ▸ subset_union_right) (by simpa [pair_comm] using hEnear))

end
end GeneralMultibrot.SatelliteAccessNoFold
