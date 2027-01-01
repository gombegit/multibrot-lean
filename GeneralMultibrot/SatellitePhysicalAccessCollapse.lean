/-
SPDX-License-Identifier: Apache-2.0
True physical diameter collapse of uniformly bounded hyperbolic
windows as their base approaches a finite real ideal point of an
actual unicritical Fatou conformal chart. No boundary continuity
nor local connectivity of the actual parabolic basin is assumed.
-/
module
public import GeneralMultibrot.SatelliteTwoCoordsCover
public import GeneralMultibrot.RayNormalFamily
public import GeneralMultibrot.CanonicalQuadCore
public import GeneralMultibrot.ActualJuliaJordanHull

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.RayNormalFamily
namespace GeneralMultibrot.SatellitePhysicalAccessCollapse
noncomputable section
set_option maxHeartbeats 3000000

/-- Every compact normalized disk window collapses in the actual
physical basin when its base tends to a real boundary point in Hp.
The normal-family proof forces all subsequential limit maps to be
constant because their marked base cannot stay in the basin. -/
theorem actual_rescaled_basin_window_collapse {ι : Type*} {l : Filter ι}
    {d : ℕ} (hd : 2≤d) {c : ℂ} {Φ : ℂ→ℂ}
    (A : Conf Φ (fatouComponent d c 0))
    {a z : ι→ℂ} {v₀ : ℂ} (hreal : v₀.im=0) (ha : Tendsto a l (𝓝 v₀))
    (haH : ∀ᶠ i in l,a i∈Hp)
    {r : ℝ} (hr : r<1) (hz : ∀ᶠ i in l,z i∈closedBall 0 r) :
    Tendsto (fun i=>Φ (((a i).re:ℂ)+(a i).im*cay (z i))-Φ (a i)) l (𝓝 0) := by
  let U := fatouComponent d c 0
  let D := ball (0:ℂ) 1
  let M : ι→ℂ→ℂ := fun i w=>((a i).re:ℂ)+(a i).im*cay w
  let B : ι→ℂ→ℂ := fun i w=>Φ (M i w)
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu=>?_
  have haU := ha.mono_left hu
  have haHU : ∀ᶠ i in (u:Filter ι),a i∈Hp := hu haH
  have hzU : ∀ᶠ i in (u:Filter ι),z i∈closedBall 0 r := hu hz
  have hMap (i : ι) (hi : a i∈Hp) : MapsTo (M i) D Hp := by
    intro w hw
    have h : 0<(cay w).im := cay_mem hw
    change 0<(((a i).re:ℂ)+(a i).im*cay w).im
    simp only [add_im,ofReal_im,zero_add,mul_im,ofReal_re,zero_mul,add_zero]
    exact mul_pos (show 0<(a i).im from hi) h
  have hB (i : ι) (hi : a i∈Hp) : MapsTo (B i) D U := by
    intro w hw
    change Φ (M i w)∈fatouComponent d c 0
    rw [←A.img]
    exact mem_image_of_mem _ (hMap i hi hw)
  have hBd (i : ι) (hi : a i∈Hp) : DifferentiableOn ℂ (B i) D :=
    A.diff.comp ((cay_diff.const_mul ((a i).im:ℂ)).const_add ((a i).re:ℂ)) (hMap i hi)
  have hB0 (i : ι) : B i 0=Φ (a i) := by
    dsimp [B,M]
    rw [cay_zero]
    congr 1
    exact Complex.re_add_im (a i)
  have hUk : U⊆filledJuliaSet d c := (connectedComponentIn_subset _ _).trans interior_subset
  obtain ⟨g,gd,hlim⟩ := RayNormalFamily.montel (𝒰:=u) (F:=B) isOpen_ball (fun w hw=>by
    obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp (isOpen_ball : IsOpen D) w hw
    refine ⟨δ,hδ,1+‖c‖,?_⟩
    filter_upwards [haHU] with i hi
    exact ⟨(hBd i hi).mono hδD,fun t ht=>mem_closedBall_zero_iff.mp
      (filledJuliaSet_subset_closedBall hd c (hUk (hB i hi (hδD ht))))⟩)
  have hgK (w : ℂ) (hw : w∈D) : g w∈filledJuliaSet d c :=
    (isClosed_filledJuliaSet hd c).mem_of_tendsto (hlim.tendsto_at hw)
      (haHU.mono fun i hi=>hUk (hB i hi hw))
  have hz0 : (0:ℂ)∈D := mem_ball_self one_pos
  have hg0cl : g 0∈closure U := isClosed_closure.mem_of_tendsto (hlim.tendsto_at hz0)
    (haHU.mono fun i hi=>subset_closure (hB i hi hz0))
  have hgConst : ∀ w∈D,g w=g 0 := by
    rcases (gd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨y,hy⟩|h
    · exact fun w hw=>(hy w hw).trans (hy 0 hz0).symm
    · have hOpen : IsOpen (g '' D) := h _ subset_rfl isOpen_ball
      have hInt : g '' D⊆interior (filledJuliaSet d c) := interior_maximal (image_subset_iff.mpr hgK) hOpen
      have hg0int := hInt (mem_image_of_mem _ hz0)
      have hcl : closure U⊆U∪(interior (filledJuliaSet d c))ᶜ := by
        simpa [U,fatouComponent] using CutTopology.closure_comp
          (X:=ℂ) (isOpen_interior : IsOpen (interior (filledJuliaSet d c))).isClosed_compl (0:ℂ)
      have hg0U : g 0∈U := (hcl hg0cl).resolve_right (fun hn=>hn hg0int)
      let L := Function.invFunOn Φ Hp
      obtain ⟨hL,Ld⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo isOpen_Hp A.diff A.inj
      rw [A.img] at hL Ld
      have hLc : ContinuousAt L (g 0) :=
        (Ld.continuousOn.continuousAt ((isOpen_interior.connectedComponentIn).mem_nhds hg0U))
      have hlimA : Tendsto (fun i=>Φ (a i)) (u:Filter ι) (𝓝 (g 0)) := by
        simpa only [hB0] using hlim.tendsto_at hz0
      have hlimL : Tendsto a (u:Filter ι) (𝓝 (L (g 0))) :=
        (hLc.tendsto.comp hlimA).congr' (haHU.mono fun i hi=>
          A.inj.leftInvOn_invFunOn hi)
      have hEq := tendsto_nhds_unique hlimL haU
      have hnonreal := (hL (g 0) hg0U).1
      change 0<(L (g 0)).im at hnonreal
      rw [hEq,hreal] at hnonreal
      exact (lt_irrefl _ hnonreal).elim
  obtain ⟨w,hw,hW⟩ := (isCompact_closedBall (0:ℂ) r).ultrafilter_le_nhds (u.map z)
    (le_principal_iff.mpr (Ultrafilter.mem_map.mpr hzU))
  have hwD := closedBall_subset_ball hr hw
  have hZW : Tendsto z (u:Filter ι) (𝓝[D] w) := tendsto_nhdsWithin_iff.mpr
    ⟨hW,hzU.mono (fun i hi=>closedBall_subset_ball hr hi)⟩
  have hBz := hlim.tendsto_comp (gd.continuousOn _ hwD) hwD hZW
  have hB0lim := hlim.tendsto_at hz0
  rw [hgConst w hwD] at hBz
  have hDiff := hBz.sub hB0lim
  change Tendsto (fun i=>B i (z i)-Φ (a i)) (u:Filter ι) (𝓝 0)
  simpa only [hB0,sub_self] using hDiff

end
end GeneralMultibrot.SatellitePhysicalAccessCollapse
