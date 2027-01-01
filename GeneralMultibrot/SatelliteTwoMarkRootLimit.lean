/-
SPDX-License-Identifier: Apache-2.0
Degree-neutral actual parabolic half-plane chart limit, following
Kurik, mandelbrot-mlc pinned revision 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/Centers.lean Lemma 10.2(b), eq_of_two and Montel proof.
Unlike Root.HP this uses only open-domain conformal charts. Two
actual physical orbit marks determine the limit; no boundary chart,
local connectivity, or parabolic basin kernel persistence is assumed.
-/
module
public import GeneralMultibrot.SatelliteTwoCoordsCover
public import GeneralMultibrot.AttractingBasinKernelContinuity
public import GeneralMultibrot.CanonicalQuadCore

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.AttractingBasinKernelContinuity
namespace GeneralMultibrot.SatelliteTwoMarkRootLimit
noncomputable section
set_option maxHeartbeats 500000

/-- A holomorphic map into the actual marked half-plane image
agreeing at two distinct interior marked points must be its
conformal parametrization. -/
theorem halfplane_two_marks {Φ g : ℂ→ℂ} {U : Set ℂ} (A : Conf Φ U)
    (gd : DifferentiableOn ℂ g Hp) (gm : MapsTo g Hp U)
    (h0 : g I=Φ I) {v : ℂ} (hv : v∈Hp) (hvI : v≠I) (h1 : g v=Φ v) :
    EqOn g Φ Hp := by
  let L:=Function.invFunOn Φ Hp
  obtain ⟨hL,Ld⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo isOpen_Hp A.diff A.inj
  rw [A.img] at hL Ld
  have Lm : MapsTo L U Hp := fun z hz=>(hL z hz).1
  have LΦ (z : ℂ) (hz : z∈Hp) : L (Φ z)=z := A.inj.leftInvOn_invFunOn hz
  let T : ℂ→ℂ := fun z=>chi (L (g (cay z)))
  have Td : DifferentiableOn ℂ T (ball 0 1) :=
    chi_diff.comp (Ld.comp (gd.comp cay_diff (fun _ hz=>cay_mem hz))
      (fun _ hz=>gm (cay_mem hz))) (fun _ hz=>Lm (gm (cay_mem hz)))
  have Tm : MapsTo T (ball 0 1) (ball 0 1) := fun z hz=>chi_mem (Lm (gm (cay_mem hz)))
  have T0 : T 0=0 := by dsimp [T];rw [cay_zero,h0,LΦ I I_mem,chi_I]
  let z:=chi v
  have hz : z∈ball (0:ℂ) 1 := chi_mem hv
  have hz0 : z≠0 := by
    intro h
    apply hvI
    rw [←cay_chi hv,show chi v=0 from h,cay_zero]
  have Tz : T z=z := by dsimp [T,z];rw [cay_chi hv,h1,LΦ _ hv]
  have hEq : ‖dslope T 0 z‖=(1:ℝ)/1 := by
    rw [dslope_of_ne _ hz0,slope_def_field,T0,Tz,sub_zero,div_self hz0,norm_one,div_one]
  have hAff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div Td
    (show MapsTo T (ball 0 1) (closedBall (T 0) 1) by rw [T0];exact Tm.mono_right ball_subset_closedBall) hz hEq
  have hSlope : dslope T 0 z=1 := by rw [dslope_of_ne _ hz0,slope_def_field,T0,Tz,sub_zero,div_self hz0]
  have hId : EqOn T id (ball 0 1) := fun w hw=>by
    have he:=hAff hw
    simpa [T0,hSlope,smul_eq_mul] using he
  intro w hw
  have he := hId (chi_mem hw)
  change chi (L (g (cay (chi w))))=chi w at he
  rw [cay_chi hw] at he
  have he' := chi_inj (Lm (gm hw)) hw he
  calc g w=Φ (L (g w)) := (hL _ (gm hw)).2.symm
    _=Φ w := congrArg Φ he'

/-- The filled-set relation is closed in the actual parameter and point. -/
theorem actual_filled_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {d : ℕ} (hd : 2≤d) {c z : ι→ℂ} {c₀ z₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (hz : Tendsto z l (𝓝 z₀))
    (hK : ∀ᶠ i in l,z i∈filledJuliaSet d (c i)) :
    z₀∈filledJuliaSet d c₀ := by
  change Bornology.IsBounded (range fun n:ℕ=>(criticalIter d c₀)^[n] z₀)
  refine isBounded_iff_forall_norm_le.mpr ⟨1+‖c₀‖,?_⟩
  rintro _ ⟨n,rfl⟩
  have h : Tendsto (fun i=>orbitPoint d (c i) (z i) n) l (𝓝 (orbitPoint d c₀ z₀ n)) :=
    ((continuous_orbitPoint_joint d n).tendsto (c₀,z₀)).comp (hc.prodMk_nhds hz)
  have hbound : ∀ᶠ i in l,‖orbitPoint d (c i) (z i) n‖≤1+‖c i‖ :=
    hK.mono fun i hi=>GeneralMultibrot.LittleCycleDynamics.iterate_filled_norm_bound d hd hi n
  exact le_of_tendsto_of_tendsto h.norm (hc.norm.const_add 1) hbound

/-- Actual normalized two-mark chart convergence to the parabolic
critical basin. The moving second mark is an interior coordinate
of the actual n-th critical orbit point. This isolates the only
rational return-coordinate limit needed for chart convergence. -/
theorem actual_two_mark_root_limit {ι : Type*} {l : Filter ι} {d n : ℕ}
    (hd : 2≤d) {c : ι→ℂ} {c₀ : ℂ} (hc : Tendsto c l (𝓝 c₀))
    {Φ : ι→ℂ→ℂ} {Φ₀ : ℂ→ℂ} (A₀ : Conf Φ₀ (fatouComponent d c₀ 0))
    (h₀ : Φ₀ I=0) {v : ι→ℂ} {v₀ : ℂ} (hv₀ : v₀∈Hp) (hvI : v₀≠I)
    (hv : Tendsto v l (𝓝 v₀))
    (hmark₀ : Φ₀ v₀=criticalOrbit d c₀ n)
    (hA : ∀ᶠ i in l,Conf (Φ i) (fatouComponent d (c i) 0) ∧ Φ i I=0 ∧
      v i∈Hp ∧ Φ i (v i)=criticalOrbit d (c i) n) :
    TendstoLocallyUniformlyOn Φ Φ₀ l Hp := by
  refine locallyUniformly_of_ultrafilters isOpen_Hp fun u hu=>?_
  have hcU := hc.mono_left hu
  have hvU := hv.mono_left hu
  have hAU : ∀ᶠ i in (u:Filter ι),Conf (Φ i) (fatouComponent d (c i) 0) ∧ Φ i I=0 ∧
      v i∈Hp ∧ Φ i (v i)=criticalOrbit d (c i) n := hu hA
  have hK : ∀ᶠ i in (u:Filter ι),∀ z∈Hp,Φ i z∈filledJuliaSet d (c i) := by
    filter_upwards [hAU] with i hi z hz
    exact interior_subset (connectedComponentIn_subset _ _ (hi.1.img ▸ mem_image_of_mem _ hz))
  obtain ⟨g,gd,hlim⟩ := RayNormalFamily.montel (𝒰:=u) isOpen_Hp (F:=Φ) (fun z hz=>by
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_Hp z hz
    refine ⟨r,hr,2+‖c₀‖,?_⟩
    filter_upwards [hAU,hK,hcU.norm.eventually (gt_mem_nhds (lt_add_one ‖c₀‖))] with i hi hki hci
    refine ⟨hi.1.diff.mono hsub,fun w hw=>?_⟩
    exact (mem_closedBall_zero_iff.mp (filledJuliaSet_subset_closedBall hd (c i) (hki w (hsub hw)))).trans (by linarith))
  have hg0 : g I=0 := tendsto_nhds_unique (hlim.tendsto_at I_mem)
    (tendsto_const_nhds.congr' (hAU.mono fun i hi=>hi.2.1.symm))
  have hvWithin : Tendsto v u (𝓝[Hp] v₀) := tendsto_nhdsWithin_iff.mpr
    ⟨hvU,hAU.mono fun i hi=>hi.2.2.1⟩
  have hgMark : g v₀=Φ₀ v₀ := by
    have hL := hlim.tendsto_comp (gd.continuousOn v₀ hv₀) hv₀ hvWithin
    have hOrb : Tendsto (fun i=>criticalOrbit d (c i) n) u (𝓝 (criticalOrbit d c₀ n)) :=
      (continuous_criticalOrbit d n).continuousAt.tendsto.comp hcU
    rw [hmark₀]
    exact tendsto_nhds_unique hL (hOrb.congr' (hAU.mono fun i hi=>hi.2.2.2.symm))
  have hFilled (z : ℂ) (hz : z∈Hp) : g z∈filledJuliaSet d c₀ :=
    actual_filled_limit hd hcU (hlim.tendsto_at hz) (hK.mono fun i hi=>hi z hz)
  have hne : g v₀≠g I := by rw [hgMark,hg0,←h₀];exact fun he=>hvI (A₀.inj hv₀ I_mem he)
  have hOpen : IsOpen (g '' Hp) := by
    rcases (gd.analyticOnNhd isOpen_Hp).is_constant_or_isOpen convex_Hp.isPreconnected with ⟨z,hz⟩|h
    · exact (hne ((hz _ hv₀).trans (hz _ I_mem).symm)).elim
    · exact h _ subset_rfl isOpen_Hp
  have hInt : g '' Hp⊆interior (filledJuliaSet d c₀) := interior_maximal (image_subset_iff.mpr hFilled) hOpen
  have hGmaps : MapsTo g Hp (fatouComponent d c₀ 0) := by
    have hii : (0:ℂ)∈g '' Hp := ⟨I,I_mem,hg0⟩
    have he : g '' Hp⊆fatouComponent d c₀ 0 := (convex_Hp.isPreconnected.image g gd.continuousOn).subset_connectedComponentIn hii hInt
    exact fun z hz=>he (mem_image_of_mem _ hz)
  exact hlim.congr_right (halfplane_two_marks A₀ gd hGmaps (hg0.trans h₀.symm) hv₀ hvI hgMark)

end
end GeneralMultibrot.SatelliteTwoMarkRootLimit
