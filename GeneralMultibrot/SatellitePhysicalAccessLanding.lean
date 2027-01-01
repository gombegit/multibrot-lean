/-
SPDX-License-Identifier: Apache-2.0
An actual physical parabolic access with vanishing return steps
lands. The genuine connected approach region has preconnected
cluster set, contained in finitely many actual periodic points.
No continuous Riemann map extension is used.
-/
module
public import GeneralMultibrot.SatellitePhysicalAccessCollapse
public import GeneralMultibrot.TauCeti.Topology.ClusterSet
public import GeneralMultibrot.RationalRayLanding

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace GeneralMultibrot.SatellitePhysicalAccessLanding
noncomputable section
set_option maxHeartbeats 2000000

/-- Any actual continuous bounded access whose physical return
recurrence has vanishing displacement lands at an actual fixed
point of the return. -/
theorem actual_periodic_access_landing {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    (c : ℂ) {γ σ : ℝ→ℂ} {ρ : ℝ} (hρ : 0<ρ)
    (hc : ContinuousOn γ (Ioo 0 ρ))
    (hK : MapsTo γ (Ioo 0 ρ) (filledJuliaSet d c))
    (hEq : ∀ᶠ t:ℝ in 𝓝[Ioo 0 ρ] 0,(criticalIter d c)^[n] (σ t)=γ t)
    (hDiff : Tendsto (fun t=>σ t-γ t) (𝓝[Ioo 0 ρ] 0) (𝓝 0)) :
    ∃ p : ℂ,(criticalIter d c)^[n] p=p ∧ Tendsto γ (𝓝[Ioo 0 ρ] 0) (𝓝 p) := by
  let V := Ioo (0:ℝ) ρ
  let K := filledJuliaSet d c
  let F := (criticalIter d c)^[n]
  let S : Set ℂ := {p | F p=p}
  have hS : S.Finite := RationalRayLanding.finite_fixed_iterate hd c hn
  have hFc : Continuous F := (LittleCycleDynamics.iterate_holo d c n).continuous
  have hVcl : (0:ℝ)∈closure V := by
    rw [show V=Ioo 0 ρ from rfl,closure_Ioo (ne_of_lt hρ)]
    exact ⟨le_rfl,hρ.le⟩
  have hAp : TauCeti.IsPreconnectedApproachAt V 0 :=
    TauCeti.isPreconnectedApproachAt_of_isPreconnected_inter_ball (ρ:=1) one_pos
      (fun r hr _=>((convex_Ioo (0:ℝ) ρ).inter (convex_ball (0:ℝ) r)).isPreconnected)
  have hKc : IsCompact K := isCompact_filledJuliaSet hd c
  have hCl : TauCeti.clusterSetOn γ V 0⊆S := by
    intro p hp
    obtain ⟨u,hu,hlim⟩ := mapClusterPt_iff_ultrafilter.mp (TauCeti.mem_clusterSetOn_iff.mp hp)
    have hlimσ : Tendsto σ (u:Filter ℝ) (𝓝 p) := by
      have hh := (hDiff.mono_left hu).add hlim
      simpa only [sub_add_cancel,zero_add] using hh
    have hForb : Tendsto (fun t=>F (σ t)) (u:Filter ℝ) (𝓝 (F p)) :=
      (hFc.tendsto p).comp hlimσ
    have hEqU : ∀ᶠ t in (u:Filter ℝ),F (σ t)=γ t := hu hEq
    have hForb' : Tendsto (fun t=>F (σ t)) (u:Filter ℝ) (𝓝 p) :=
      hlim.congr' (hEqU.mono fun _ h=>h.symm)
    exact tendsto_nhds_unique hForb hForb'
  have hClpre := TauCeti.isPreconnected_clusterSetOn hKc hK hc hAp
  have hSub : (TauCeti.clusterSetOn γ V 0).Subsingleton :=
    hClpre.isDiscrete_iff_subsingleton.mp ((hS.subset hCl).isDiscrete)
  obtain ⟨p,hp⟩ := TauCeti.exists_tendsto_of_clusterSetOn_subsingleton hKc hK hVcl hSub
  haveI : (𝓝[V] (0:ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hVcl
  exact ⟨p,hCl (TauCeti.mem_clusterSetOn_iff.mpr hp.mapClusterPt),hp⟩

end
end GeneralMultibrot.SatellitePhysicalAccessLanding
