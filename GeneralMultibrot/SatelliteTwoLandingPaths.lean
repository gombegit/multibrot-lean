/- SPDX-License-Identifier: Apache-2.0
Reduce two actual landing paths to one simple disk crosscut. No
geometric monotonicity or pre-existing accessibility chart is needed:
compact path-image quotient and genuine arc-of-path give the crosscut. -/
module
public import GeneralMultibrot.SatelliteAccessNoFold
public import GeneralMultibrot.PrimitivePathArcs

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.SatelliteAccessNoFold GeneralMultibrot.PrimitivePathArcs
namespace GeneralMultibrot.SatelliteTwoLandingPaths
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

/-- Continuous physical values on a path descend to its compact image. -/
theorem continuousOn_of_path_comp {a b : ℂ} (γ : Path a b) (F : ℂ→ℂ)
    (hc : Continuous (fun t : I=>F (γ t))) : ContinuousOn F (range γ) := by
  let R := range γ
  haveI : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_range γ.continuous)
  let E : I→R := rangeFactorization γ
  have hEc : Continuous E := γ.continuous.subtype_mk _
  have hQ := Topology.IsQuotientMap.of_surjective_continuous (f:=E) rangeFactorization_surjective hEc
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hQ.continuous_iff.mpr
  exact hc

/-- The actual Fatou conformal map cannot identify two distinct disk
marks with genuine (possibly self-overlapping) incoming landing paths. -/
theorem actual_two_disk_landing_paths {d : ℕ} (hd : 2≤d) {c p a b x y : ℂ}
    {H : ℂ→ℂ} (hHd : DifferentiableOn ℂ H (ball 0 1))
    (hHi : InjOn H (ball 0 1)) (hImg : H '' ball 0 1=GeneralMultibrot.FatouComponentCover.fatouComponent d c 0)
    (ha : a∈sphere (0:ℂ) 1) (hb : b∈sphere (0:ℂ) 1) (hab : a≠b)
    (α : Path a x) (β : Path b y)
    (hα : ∀ t : I,t≠0→α t∈ball (0:ℂ) 1) (hβ : ∀ t : I,t≠0→β t∈ball (0:ℂ) 1)
    (hp : p∈closure (GeneralMultibrot.FatouComponentCover.fatouComponent d c 0))
    (hpAway : p∉GeneralMultibrot.FatouComponentCover.fatouComponent d c 0)
    (hαc : Continuous (fun t:I=>(ball (0:ℂ) 1).piecewise H (fun _=>p) (α t)))
    (hβc : Continuous (fun t:I=>(ball (0:ℂ) 1).piecewise H (fun _=>p) (β t))) : False := by
  let B := ball (0:ℂ) 1
  let F := B.piecewise H (fun _=>p)
  have hx : x∈B := α.target ▸ hα 1 (by norm_num)
  have hy : y∈B := β.target ▸ hβ 1 (by norm_num)
  let δ := Path.segment x y
  have hδ : range δ⊆B := by
    rintro _ ⟨t,rfl⟩
    change AffineMap.lineMap x y (t:ℝ)∈B
    rw [AffineMap.lineMap_apply_module]
    -- lineMap is the convex interpolation
    exact (convex_ball (0:ℂ) 1) hx hy (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  have hFa := continuousOn_of_path_comp α F hαc
  have hFb := continuousOn_of_path_comp β F hβc
  have hFd : ContinuousOn F (range δ) := (hHd.continuousOn.mono hδ).congr
    (fun z hz=>piecewise_eq_of_mem _ _ _ (hδ hz))
  let X := (range α∪range δ)∪range β
  have hFX : ContinuousOn F X := (hFa.union_of_isClosed hFd (isCompact_range α.continuous).isClosed
    (isCompact_range δ.continuous).isClosed).union_of_isClosed hFb
      ((isCompact_range α.continuous).union (isCompact_range δ.continuous)).isClosed (isCompact_range β.continuous).isClosed
  have hX : X⊆B∪{a,b} := by
    rintro w ((⟨t,rfl⟩|h)|⟨t,rfl⟩)
    · by_cases ht:t=0
      · subst t;rw [α.source];exact Or.inr (Or.inl rfl)
      · exact Or.inl (hα _ ht)
    · exact Or.inl (hδ h)
    · by_cases ht:t=0
      · subst t;rw [β.source];exact Or.inr (Or.inr rfl)
      · exact Or.inl (hβ _ ht)
  have hJoin : JoinedIn X a b := by
    refine ⟨(α.trans δ).trans β.symm,?_⟩
    rw [←range_subset_iff,Path.trans_range,Path.trans_range,Path.symm_range]
  obtain ⟨Y,hYX,ψ,l,r,hlr,hψ,hψi,hψ0,hψ1,hψY⟩ := arc_of_path hJoin
  have hlr' : l<r := by
    by_contra! h
    have h' : l=r := le_antisymm hlr h
    exact hab (hψ0.symm.trans (h' ▸ hψ1))
  let η : ℝ→ℝ := fun t=>l+(r-l)*t
  have hη : MapsTo η (Icc 0 1) (Icc l r) := by
    intro t ht;dsimp [η]
    exact ⟨by nlinarith [ht.1,sub_nonneg.2 hlr],by nlinarith [ht.2,sub_nonneg.2 hlr]⟩
  let g := ψ∘η
  have hg : ContinuousOn g (Icc 0 1) := hψ.comp (by unfold η;fun_prop) hη
  have hgi : InjOn g (Icc 0 1) := by
    intro s hs t ht he
    have hh := hψi (hη hs) (hη ht) he
    dsimp [η] at hh
    exact mul_left_cancel₀ (sub_ne_zero.2 hlr'.ne') (add_left_cancel hh)
  have hg0 : g 0=a := by simpa [g,η] using hψ0
  have hg1 : g 1=b := by simpa [g,η,add_sub_cancel] using hψ1
  have hgX : MapsTo g (Icc 0 1) X := by
    intro t ht;apply hYX;rw [←hψY];exact ⟨η t,hη ht,rfl⟩
  have hgB : ∀ t∈Ioo (0:ℝ) 1,g t∈B := by
    intro t ht
    rcases hX (hgX (Ioo_subset_Icc_self ht)) with h|h
    · exact h
    · rcases h with he|he
      · have h := hgi (Ioo_subset_Icc_self ht) (show (0:ℝ)∈Icc 0 1 by norm_num) (he.trans hg0.symm)
        exact False.elim (ht.1.ne' h)
      · have h := hgi (Ioo_subset_Icc_self ht) (show (1:ℝ)∈Icc 0 1 by norm_num) ((show g t=b from he).trans hg1.symm)
        exact False.elim (ht.2.ne h)
  let γ : Path a b := ⟨⟨fun t=>g t,continuousOn_iff_continuous_domRestrict.mp hg⟩,hg0,hg1⟩
  have hγ : Injective γ := fun s t he=>Subtype.ext (hgi s.2 t.2 he)
  let ξ := F∘g
  have hξ : ContinuousOn ξ (Icc 0 1) := hFX.comp hg hgX
  have haB : a∉B := fun h=>by have hh:=mem_ball.mp h;rw [mem_sphere.mp ha] at hh;exact (lt_irrefl _) hh
  have hbB : b∉B := fun h=>by have hh:=mem_ball.mp h;rw [mem_sphere.mp hb] at hh;exact (lt_irrefl _) hh
  have hξ0 : ξ 0=p := by change F (g 0)=p;rw [hg0];exact piecewise_eq_of_notMem _ _ _ haB
  have hξ1 : ξ 1=p := by change F (g 1)=p;rw [hg1];exact piecewise_eq_of_notMem _ _ _ hbB
  refine actual_crosscut_no_fold hd hHd hHi hImg ha hb hab γ hγ (fun t ht=>hgB _ ht) hp hpAway hξ hξ0 hξ1 ?_
  intro t ht
  rw [γ.extend_apply (Ioo_subset_Icc_self ht)]
  change F (g t)=H (g t)
  exact piecewise_eq_of_mem _ _ _ (hgB _ ht)

end
end GeneralMultibrot.SatelliteTwoLandingPaths
