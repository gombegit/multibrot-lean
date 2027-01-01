/-
SPDX-License-Identifier: Apache-2.0
An actual full compact hole has arbitrarily small simply connected
open neighborhoods whose complement of that hole is a genuine
round-annulus conformal chart. This derives the one-generator input
to the full-hole van Kampen theorem without boundary LC.
-/
module
public import GeneralMultibrot.PrimitiveActualAnnularRank
public import GeneralMultibrot.PrimitivePhysicalPunctureRank
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.CanonicalPhysicalDomainTopology

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveActualAnnularRank
open GeneralMultibrot.PrimitivePhysicalPunctureRank GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open GeneralMultibrot.ExteriorWinding (exterior)
open scoped Classical
namespace GeneralMultibrot.PrimitiveFullHoleNeighborhood
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual full compact physical continuum admits a bounded open
full simply connected neighborhood D in any prescribed bounded
open neighborhood O; its punctured-by-hole region has one actual
fundamental-group generator. -/
theorem full_hole_neighborhood {K O : Set ℂ} (hK : IsCompact K)
    (hc : IsPreconnected K) (hf : IsPreconnected Kᶜ) (hn : K.Nontrivial)
    (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hKO : K⊆O) :
    ∃ D : Set ℂ,IsOpen D ∧ K⊆D ∧ D⊆O ∧ Gen 0 ↥D ∧ Gen 1 ↥(D\K) := by
  obtain ⟨φ,θ,E⟩ := exterior_pair_exists hK hc hf hn
  obtain ⟨ρ,hρ,hLow⟩ := E.low hO hKO
  let R := Real.exp ρ
  have hR : 1<R := Real.one_lt_exp_iff.2 hρ
  let W := φ '' A R
  let D := K∪W
  have hAE : A R⊆exterior := fun z hz=>hz.1
  have hWK : W⊆Kᶜ := by
    intro w hw
    obtain ⟨z,hz,he⟩ := hw
    rw [←he];exact E.phi_maps (hAE hz)
  have hWO : W⊆O := by
    intro w hw
    obtain ⟨z,hz,he⟩ := hw
    rw [←he];exact hLow z hz.1 hz.2
  have hDO : D⊆O := union_subset hKO hWO
  have hDb : Bornology.IsBounded D := hOb.subset hDO
  have hSub : D\K=W := by
    ext z
    constructor
    · rintro ⟨hz,hnK⟩;exact hz.resolve_left hnK
    · intro hz;exact ⟨Or.inr hz,hWK hz⟩
  have hDo : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with hz|hz
    · filter_upwards [E.near hz hR] with u hu
      by_cases h : u∈K
      · exact Or.inl h
      · exact Or.inr ⟨θ u,⟨E.theta_maps h,hu h⟩,E.right u h⟩
    · let U := Kᶜ∩{u : ℂ | ‖θ u‖<R}
      have hUo : IsOpen U := (E.theta_diff.continuousOn.norm).isOpen_inter_preimage hK.isClosed.isOpen_compl isOpen_Iio
      have hUeq : U=W := by
        ext u
        constructor
        · rintro ⟨hu,huR⟩;exact ⟨θ u,⟨E.theta_maps hu,huR⟩,E.right u hu⟩
        · rintro ⟨w,hw,rfl⟩;exact ⟨E.phi_maps hw.1,by change ‖θ (φ w)‖<R;rw [E.left w hw.1];exact hw.2⟩
      exact mem_of_superset (hUo.mem_nhds (hUeq.symm ▸ hz)) (fun u hu=>Or.inr (hUeq ▸ hu))
  have hF : Dᶜ=φ '' {w : ℂ | R≤‖w‖} := by
    ext z
    constructor
    · intro hz
      have hzK : z∉K := fun h=>hz (Or.inl h)
      have hR' : R≤‖θ z‖ := by
        by_contra! h
        exact hz (Or.inr ⟨θ z,⟨E.theta_maps hzK,h⟩,E.right z hzK⟩)
      exact ⟨θ z,hR',E.right z hzK⟩
    · rintro ⟨w,hw,rfl⟩
      intro hz
      have hwE : w∈exterior := hR.trans_le hw
      rcases hz with hz|⟨v,hv,hEq⟩
      · exact E.phi_maps hwE hz
      · have h := congrArg θ hEq
        rw [E.left v hv.1,E.left w hwE] at h
        exact (not_lt_of_ge hw) (h ▸ hv.2)
  have hFull : IsPreconnected Dᶜ := by
    rw [hF]
    have hOuter : {w : ℂ | R≤‖w‖}=(fun z : ℂ=>(R:ℂ)*z) '' {w : ℂ | 1≤‖w‖} := by
      ext z
      constructor
      · intro hz
        have hRn : (R:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans hR).ne'
        refine ⟨z/(R:ℂ),?_,mul_div_cancel₀ _ hRn⟩
        change 1≤‖z/(R:ℂ)‖
        rw [norm_div,norm_real,Real.norm_of_nonneg (zero_lt_one.trans hR).le,le_div_iff₀ (zero_lt_one.trans hR),one_mul]
        exact hz
      · rintro ⟨w,hw,rfl⟩
        change R≤‖(R:ℂ)*w‖
        rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_lt_one.trans hR).le]
        simpa using mul_le_mul_of_nonneg_left (show 1≤‖w‖ from hw) (zero_lt_one.trans hR).le
    have hPre : IsPreconnected {w : ℂ | R≤‖w‖} := by
      rw [hOuter];exact pre_out.image _ (by fun_prop)
    exact hPre.image _ (E.phi_diff.continuousOn.mono fun z hz=>hR.trans_le hz)
  have hAnn : Gen 1 ↥(A R) := annular_gen hR
  have hWc : IsPreconnected W :=
    (isPathConnected_iff_pathConnectedSpace.2 hAnn.1).isConnected.isPreconnected.image _
      (E.phi_diff.continuousOn.mono hAE)
  have hKnon : K.Nonempty := hn.nonempty
  have hKproper : K≠univ := fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hK.isBounded)
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.2 ⟨hKnon,hKproper⟩
  have hxK : x∈K := hK.isClosed.frontier_subset hx
  have hxW : x∈closure W := by
    have hxK' : x∈closure Kᶜ := frontier_subset_closure (by rwa [frontier_compl])
    have hNear : ∀ᶠ u in 𝓝 x,u∈Kᶜ→u∈W := by
      filter_upwards [E.near hxK hR] with u hu hKu
      exact ⟨θ u,⟨E.theta_maps hKu,hu hKu⟩,E.right u hKu⟩
    haveI : NeBot (𝓝[Kᶜ] x) := mem_closure_iff_nhdsWithin_neBot.1 hxK'
    exact mem_closure_of_tendsto (show Tendsto id (𝓝[Kᶜ] x) (𝓝 x) from nhdsWithin_le_nhds)
      (by filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hKu using hu hKu)
  have hW' : IsPreconnected (insert x W) := hWc.subset_closure (subset_insert _ _) (insert_subset hxW subset_closure)
  have hDc : IsPreconnected D := by
    have h := hc.union x hxK (mem_insert _ _) hW'
    convert h using 1
    ext z
    constructor
    · rintro (hz|hz);exact Or.inl hz;exact Or.inr (Or.inr hz)
    · rintro (hz|hz)
      · exact Or.inl hz
      · rcases hz with rfl|hz
        · exact Or.inl hxK
        · exact Or.inr hz
  have hDconn : IsConnected D := ⟨hKnon.mono subset_union_left,hDc⟩
  obtain ⟨e⟩ := actual_full_domain_plane hDo hDconn hDb hFull
  have hDgen : Gen 0 ↥D := gen_homeo ((Homeomorph.Set.univ ℂ).trans e) (gen_convex convex_univ ⟨0,mem_univ _⟩)
  let eW : ↥(A R)≃ₜ W :=
    { toFun := fun z=>⟨φ z,mem_image_of_mem _ z.2⟩
      invFun := fun z=>⟨θ z,by obtain ⟨w,hw,he⟩ := z.2;rw [←he,E.left _ hw.1];exact hw⟩
      left_inv := fun z=>Subtype.ext (E.left _ z.2.1)
      right_inv := fun z=>Subtype.ext (E.right _ (hWK z.2))
      continuous_toFun := (E.phi_diff.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.2.1)).subtype_mk _
      continuous_invFun := (E.theta_diff.continuousOn.comp_continuous continuous_subtype_val (fun z=>hWK z.2)).subtype_mk (fun z=>by
        obtain ⟨w,hw,he⟩ := z.2
        change θ z.val∈A R
        rw [←he,E.left _ hw.1];exact hw) }
  exact ⟨D,hDo,subset_union_left,hDO,hDgen,gen_homeo (eW.trans (Homeomorph.setCongr hSub.symm)) hAnn⟩

end
end GeneralMultibrot.PrimitiveFullHoleNeighborhood
