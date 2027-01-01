/- SPDX-License-Identifier: Apache-2.0
Distinct finite real ends of the true Fatou half-plane chart have
separate physical landings whenever actual incoming paths land.
This statement needs no analytic boundary extension. -/
module
public import GeneralMultibrot.SatelliteTwoLandingPaths
public import GeneralMultibrot.SatelliteTwoCoordsCover
public import GeneralMultibrot.TauCeti.Topology.Path.Extend.Ioo

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteTwoLandingPaths
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteHalfPlaneAccessDistinct
noncomputable section
set_option maxHeartbeats 1500000
open scoped Classical

theorem chi_den_nonzero {z : ℂ} (hz : 0≤z.im) : z+Complex.I≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  linarith

theorem chi_real_sphere {z : ℂ} (hz : z.im=0) : chi z∈sphere (0:ℂ) 1 := by
  have hn := chi_den_nonzero hz.ge
  have he : ‖z-Complex.I‖=‖z+Complex.I‖ := by
    rw [Complex.norm_def,Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply,hz]
  rw [mem_sphere_zero_iff_norm,chi,norm_div,he,div_self (norm_ne_zero_iff.mpr hn)]

theorem chi_closed_inj : InjOn chi {z:ℂ|0≤z.im} := by
  intro z hz w hw h
  unfold chi at h
  have hh := (div_eq_div_iff (chi_den_nonzero hz) (chi_den_nonzero hw)).mp h
  have hmul : (2*Complex.I)*(z-w)=0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by simp))

/-- A genuine conformal path to a real boundary mark that lands
physically lands in the boundary, never inside the Fatou component. -/
theorem actual_halfplane_landing_boundary {d : ℕ} {c p : ℂ} {Φ : ℂ→ℂ}
    (A : Conf Φ (fatouComponent d c 0)) {u : ℝ→ℂ}
    (hu : ContinuousOn u (Icc 0 1)) (hReal : (u 0).im=0)
    (hPos : ∀ t∈Ioc (0:ℝ) 1,u t∈Hp)
    (hLim : Tendsto (Φ∘u) (𝓝[>] (0:ℝ)) (𝓝 p)) :
    p∈closure (fatouComponent d c 0) ∧ p∉fatouComponent d c 0 := by
  let U := fatouComponent d c 0
  have hE : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),u t∈Hp := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact hPos _ ⟨ht.1,ht.2.le⟩
  have hEU : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),Φ (u t)∈U := hE.mono fun _ ht=>A.mem ht
  have hp : p∈closure U := isClosed_closure.mem_of_tendsto hLim (hEU.mono fun _ ht=>subset_closure ht)
  refine ⟨hp,?_⟩
  intro hpU
  have hLimU : Tendsto (Φ∘u) (𝓝[>] (0:ℝ)) (𝓝[U] p) := tendsto_nhdsWithin_iff.mpr ⟨hLim,hEU⟩
  have hI := ((A.inv_diff p hpU).continuousWithinAt.tendsto).comp hLimU
  have hUlim : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)) := by
    have h := (hu 0 (by norm_num)).mono (show Ioo (0:ℝ) 1⊆Icc 0 1 from Ioo_subset_Icc_self)
    rwa [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsGT one_pos] at h
  have he : u 0=Conf.inv Φ p := tendsto_nhds_unique hUlim (hI.congr' (hE.mono fun _ ht=>A.inv_map ht))
  have him := A.inv_mem hpU
  rw [←he] at him
  change 0<(u 0).im at him
  rw [hReal] at him
  exact (lt_irrefl (0:ℝ)) him

/-- A finite real marked incoming actual open-half-plane path becomes
a disk path whose genuine physical values continuously close up only
at the landing point. -/
theorem disk_path_of_halfplane_access {d : ℕ} {c p : ℂ} {Φ : ℂ→ℂ}
    (A : Conf Φ (fatouComponent d c 0)) {u : ℝ→ℂ}
    (hu : ContinuousOn u (Icc 0 1)) (hReal : (u 0).im=0)
    (hPos : ∀ t∈Ioc (0:ℝ) 1,u t∈Hp)
    (hLim : Tendsto (Φ∘u) (𝓝[>] (0:ℝ)) (𝓝 p)) :
    ∃ α : Path (chi (u 0)) (chi (u 1)),
      (∀ t : I,t≠0→α t∈ball (0:ℂ) 1) ∧
      Continuous (fun t:I=>(ball (0:ℂ) 1).piecewise (Φ∘cay) (fun _=>p) (α t)) := by
  have hDen : ∀ t∈Icc (0:ℝ) 1,u t+Complex.I≠0 := by
    intro t ht
    apply chi_den_nonzero
    rcases eq_or_lt_of_le ht.1 with ht0|ht0
    · rw [←ht0,hReal]
    · exact (hPos t ⟨ht0,ht.2⟩).le
  have hαc : ContinuousOn (chi∘u) (Icc 0 1) := by
    change ContinuousOn (fun t => (u t-Complex.I)/(u t+Complex.I)) (Icc 0 1)
    exact (hu.sub continuousOn_const).div (hu.add continuousOn_const) hDen
  let α : Path (chi (u 0)) (chi (u 1)) :=
    ⟨⟨fun t=>chi (u t),continuousOn_iff_continuous_domRestrict.mp hαc⟩,rfl,rfl⟩
  have hαB : ∀ t : I,t≠0→α t∈ball (0:ℂ) 1 := by
    intro t ht
    exact chi_mem (hPos t ⟨lt_of_le_of_ne t.2.1 (fun h=>ht (Subtype.ext h.symm)),t.2.2⟩)
  have hΦc : ContinuousOn (Φ∘u) (Ioc (0:ℝ) 1) :=
    A.diff.continuousOn.comp (hu.mono Ioc_subset_Icc_self) hPos
  have hRight : Tendsto (Φ∘u) (𝓝[<] (1:ℝ)) (𝓝 (Φ (u 1))) := by
    have h := (hΦc 1 (by norm_num)).mono (show Ioo (0:ℝ) 1⊆Ioc 0 1 from Ioo_subset_Ioc_self)
    rwa [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT one_pos] at h
  let β := Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) (hΦc.mono Ioo_subset_Ioc_self) hLim hRight
  have hEq : ∀ t:I,(ball (0:ℂ) 1).piecewise (Φ∘cay) (fun _=>p) (α t)=β t := by
    intro t
    rcases eq_or_ne t 0 with rfl|ht0
    · rw [α.source,β.source]
      apply piecewise_eq_of_notMem
      intro h
      have hh := mem_ball.mp h
      rw [mem_sphere.mp (chi_real_sphere hReal)] at hh
      exact (lt_irrefl _) hh
    rcases eq_or_ne t 1 with rfl|ht1
    · rw [α.target,β.target,piecewise_eq_of_mem _ _ _ (chi_mem (hPos 1 (by norm_num)))]
      change Φ (cay (chi (u 1)))=Φ (u 1)
      rw [cay_chi (hPos 1 (by norm_num))]
    rw [piecewise_eq_of_mem _ _ _ (hαB t ht0)]
    have ht : t∈Ioo (0:I) 1 := ⟨lt_of_le_of_ne (show (0:I)≤t from t.2.1) ht0.symm,
      lt_of_le_of_ne (show t≤(1:I) from t.2.2) ht1⟩
    rw [show β t=(Φ∘u) (AffineMap.lineMap (0:ℝ) 1 (t:ℝ)) from
      Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    change Φ (cay (chi (u t)))=Φ (u (AffineMap.lineMap (0:ℝ) 1 (t:ℝ)))
    rw [cay_chi (hPos t ⟨ht.1,ht.2.le⟩)]
    simp [AffineMap.lineMap_apply_ring]
  exact ⟨α,hαB,by rw [show (fun t:I=>(ball (0:ℂ) 1).piecewise (Φ∘cay) (fun _=>p) (α t))=β from funext hEq];exact β.continuous⟩

/-- Two distinct finite real marked actual accesses cannot land at
one physical point. -/
theorem actual_distinct_halfplane_access_landings {d : ℕ} (hd : 2≤d) {c p : ℂ}
    {Φ : ℂ→ℂ} (A : Conf Φ (fatouComponent d c 0))
    {u w : ℝ→ℂ} (hu : ContinuousOn u (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (huR : (u 0).im=0) (hwR : (w 0).im=0) (hne : u 0≠w 0)
    (huH : ∀ t∈Ioc (0:ℝ) 1,u t∈Hp) (hwH : ∀ t∈Ioc (0:ℝ) 1,w t∈Hp)
    (huL : Tendsto (Φ∘u) (𝓝[>] (0:ℝ)) (𝓝 p)) (hwL : Tendsto (Φ∘w) (𝓝[>] (0:ℝ)) (𝓝 p)) : False := by
  obtain ⟨hp,hpAway⟩ := actual_halfplane_landing_boundary A hu huR huH huL
  obtain ⟨α,hα,hαc⟩ := disk_path_of_halfplane_access A hu huR huH huL
  obtain ⟨β,hβ,hβc⟩ := disk_path_of_halfplane_access A hw hwR hwH hwL
  have hHd : DifferentiableOn ℂ (Φ∘cay) (ball 0 1) := A.diff.comp cay_diff (fun _ h=>cay_mem h)
  have hHi : InjOn (Φ∘cay) (ball 0 1) := A.inj.comp cay_inj (fun _ h=>cay_mem h)
  have hImg : (Φ∘cay) '' ball 0 1=fatouComponent d c 0 := by
    rw [image_comp,←A.img]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨x,hx,he⟩;rw [←he];exact cay_mem hx
    · intro y hy;exact ⟨chi y,chi_mem hy,cay_chi hy⟩
  exact actual_two_disk_landing_paths hd hHd hHi hImg (chi_real_sphere huR) (chi_real_sphere hwR)
    (fun h=>hne (chi_closed_inj huR.ge hwR.ge h)) α β hα hβ hp hpAway hαc hβc

end
end GeneralMultibrot.SatelliteHalfPlaneAccessDistinct
