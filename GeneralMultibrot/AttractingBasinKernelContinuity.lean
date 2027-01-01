/-
Normalized charts of actual attracting immediate Fatou components
vary locally uniformly at every attracting parameter. Both chart
directions are recovered from Montel limits and the true filled set,
not a parameter boundary or local connectivity assumption.
-/
module
public import GeneralMultibrot.AttractingBasinKernelInterior

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped ComplexOrder
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.AttractingBasinKernelInterior
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.RayNormalFamily

namespace GeneralMultibrot.AttractingBasinKernelContinuity

set_option maxHeartbeats 3000000

theorem locallyUniformly_of_ultrafilters {ι : Type*} {l : Filter ι}
    {F : ι→ℂ→ℂ} {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ u : Ultrafilter ι,(u:Filter ι)≤l→TendstoLocallyUniformlyOn F g u U) :
    TendstoLocallyUniformlyOn F g l U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  change {n : ι | ∀ x∈K,dist (g x) (F n x)<ε}∈l
  rw [←le_principal_iff]
  apply le_iff_ultrafilter.2
  intro u hu
  rw [le_principal_iff]
  have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (h u hu) K hKU hK
  exact (Metric.tendstoUniformlyOn_iff.1 hh) ε hε

/-- Both true normalized physical charts are locally uniformly
continuous, with no continuity of the Fatou boundary required. -/
theorem actual_basin_disc_continuity {ι : Type*} {l : Filter ι}
    {d p : ℕ} (hd : 2≤d) {c₀ a₀ : ℂ}
    (hp : PeriodicPointOfPeriod d c₀ a₀ p) (hm : ‖cycleMultiplier d c₀ a₀ p‖<1)
    {c a : ι→ℂ} (hc : Tendsto c l (𝓝 c₀)) (ha : Tendsto a l (𝓝 a₀))
    (G₀ : BasinDisc (fatouComponent d c₀ a₀) a₀)
    (G : ∀ i,BasinDisc (fatouComponent d (c i) (a i)) (a i)) :
    TendstoLocallyUniformlyOn (fun i=>(G i).ψ) G₀.ψ l (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun i=>(G i).φ) G₀.φ l (fatouComponent d c₀ a₀) := by
  let U := fatouComponent d c₀ a₀
  let D := ball (0:ℂ) 1
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have haU : a₀∈U := G₀.normφ.base_mem
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hK := attracting_component_kernel_local hd hp hm hc ha
  have hAll (u : Ultrafilter ι) (hu : (u:Filter ι)≤l) :
      TendstoLocallyUniformlyOn (fun i=>(G i).ψ) G₀.ψ u D ∧
      TendstoLocallyUniformlyOn (fun i=>(G i).φ) G₀.φ u U := by
    have hcU := hc.mono_left hu
    have haU' := ha.mono_left hu
    have hBound : ∀ᶠ i in u,∀ w∈D,‖(G i).ψ w‖≤2+‖c₀‖ := by
      filter_upwards [hcU.eventually (ball_mem_nhds c₀ one_pos)] with i hi w hw
      have hK' : (G i).ψ w∈filledJuliaSet d (c i) :=
        interior_subset (connectedComponentIn_subset _ _ ((G i).ψbij.mapsTo hw))
      have hnorm := iterate_filled_norm_bound d hd hK' 0
      simp only [Function.iterate_zero,id_eq] at hnorm
      have htri := norm_le_norm_sub_add (c i) c₀
      rw [dist_eq_norm] at hi
      linarith
    obtain ⟨ψ,hψ,hψl⟩ := montel (𝒰:=u) (F:=fun i=>(G i).ψ) isOpen_ball (by
      intro z hz
      obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
      refine ⟨r,hr,2+‖c₀‖,?_⟩
      filter_upwards [hBound] with i hi
      exact ⟨(G i).ψholo.mono hsub,fun w hw=>hi w (hsub hw)⟩)
    obtain ⟨φ,hφ,hφl⟩ := montel (𝒰:=u) (F:=fun i=>(G i).φ) hUo (by
      intro z hz
      obtain ⟨r,hr,hsub⟩ := hK z hz
      refine ⟨r,hr,1,?_⟩
      filter_upwards [hsub.filter_mono hu] with i hi
      exact ⟨(G i).normφ.differentiableOn.mono hi,
        fun w hw=>(mem_ball_zero_iff.1 ((G i).normφ.mapsTo (hi hw))).le⟩)
    have hψ0 : ψ 0=a₀ := by
      apply tendsto_nhds_unique (hψl.tendsto_at (mem_ball_self one_pos))
      exact haU'.congr fun i=>(G i).ψ0.symm
    have hφ0 : φ a₀=0 := by
      have haWithin : Tendsto a u (𝓝[U] a₀) := tendsto_nhdsWithin_iff.2
        ⟨haU',haU'.eventually (hUo.mem_nhds haU)⟩
      apply tendsto_nhds_unique (hφl.tendsto_comp (hφ.continuousOn a₀ haU) haU haWithin)
      exact tendsto_const_nhds.congr fun i=>(G i).normφ.map_base.symm
    have hφbd (z : ℂ) (hz : z∈U) : ‖φ z‖≤1 := by
      obtain ⟨r,hr,hsub⟩ := hK z hz
      exact le_of_tendsto (hφl.tendsto_at hz).norm ((hsub.filter_mono hu).mono fun i hi=>
        (mem_ball_zero_iff.1 ((G i).normφ.mapsTo (hi (mem_ball_self hr)))).le)
    have hφD : MapsTo φ U D := by
      intro z hz
      rw [mem_ball_zero_iff]
      rcases lt_or_eq_of_le (hφbd z hz) with hlt|heq
      · exact hlt
      · exfalso
        have hmax : IsMaxOn (norm ∘ φ) U z := fun w hw=>by simpa [Function.comp_def,heq] using hφbd w hw
        have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hUc hUo hφ hz hmax haU
        simp only [Function.comp_def,hφ0,norm_zero] at hconst
        exact one_ne_zero (heq.symm.trans hconst.symm)
    have hInv (z : ℂ) (hz : z∈U) : ψ (φ z)=z := by
      have hlim := hφl.tendsto_at hz
      have hw := hφD hz
      have hwWithin : Tendsto (fun i=>(G i).φ z) u (𝓝[D] (φ z)) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim,hlim.eventually (isOpen_ball.mem_nhds hw)⟩
      have hcomp := hψl.tendsto_comp (hψ.continuousOn _ hw) hw hwWithin
      obtain ⟨r,hr,hsub⟩ := hK z hz
      have he : ∀ᶠ i in u,(G i).ψ ((G i).φ z)=z :=
        (hsub.filter_mono hu).mono fun i hi=>(G i).inv.2 (hi (mem_ball_self hr))
      exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr' (he.mono fun i hi=>hi.symm))
    have hψK (z : ℂ) (hz : z∈D) : ψ z∈filledJuliaSet d c₀ := by
      have hGreen := (continuous_greenPotential d hd).continuousAt.tendsto.comp
        (hcU.prodMk_nhds (hψl.tendsto_at hz))
      have hg0 (i : ι) : greenPotential d (c i) ((G i).ψ z)=0 :=
        greenPotential_zero_of_mem_filled hd (interior_subset (connectedComponentIn_subset _ _ ((G i).ψbij.mapsTo hz)))
      exact (mem_filledJuliaSet_iff_green hd).2
        (tendsto_nhds_unique hGreen (tendsto_const_nhds.congr fun i=>(hg0 i).symm))
    have hψnon : ¬EqOn ψ (fun _=>ψ 0) D := by
      intro he
      obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hUo a₀ haU
      let z : ℂ := a₀+(r/2:ℝ)
      have hz : z∈U := hsub (by rw [mem_ball_iff_norm]; dsimp [z]; rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)];linarith)
      have h := (he (hφD hz)).symm.trans (hInv z hz)
      rw [hψ0] at h
      have hne : (r/2:ℝ)≠0 := by positivity
      exact hne (by exact_mod_cast (add_left_cancel (show a₀+0=a₀+(r/2:ℝ) by simpa [z] using h)).symm)
    have hψInt (z : ℂ) (hz : z∈D) : ψ z∈interior (filledJuliaSet d c₀) := by
      have ha := hψ.analyticAt (isOpen_ball.mem_nhds hz)
      rcases ha.eventually_constant_or_nhds_le_map_nhds with hconst|ho
      · exfalso
        have he := (hψ.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const isPreconnected_ball hz hconst
        exact hψnon (fun w hw=>(he hw).trans (he (mem_ball_self one_pos)).symm)
      · apply mem_interior_iff_mem_nhds.2
        exact mem_of_superset (ho (image_mem_map (isOpen_ball.mem_nhds hz)))
          (by rintro _ ⟨w,hw,rfl⟩; exact hψK w hw)
    have hψU : MapsTo ψ D U := by
      have hpc := isPreconnected_ball.image ψ hψ.continuousOn
      have hsub : ψ '' D⊆interior (filledJuliaSet d c₀) := by rintro _ ⟨w,hw,rfl⟩; exact hψInt w hw
      have haImage : a₀∈ψ '' D := ⟨0,mem_ball_self one_pos,hψ0⟩
      exact fun w hw=>hpc.subset_connectedComponentIn haImage hsub ⟨w,hw,rfl⟩
    have hInv' (w : ℂ) (hw : w∈D) : φ (ψ w)=w := by
      have hlim := hψl.tendsto_at hw
      have hz := hψU hw
      have hzWithin : Tendsto (fun i=>(G i).ψ w) u (𝓝[U] (ψ w)) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim,hlim.eventually (hUo.mem_nhds hz)⟩
      have hcomp := hφl.tendsto_comp (hφ.continuousOn _ hz) hz hzWithin
      exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr fun i=>((G i).inv.1 hw).symm)
    have hφbij : BijOn φ U D := by
      refine ⟨hφD,?_,?_⟩
      · intro x hx y hy he
        rw [←hInv x hx,←hInv y hy,he]
      · intro x hx
        exact ⟨ψ x,hψU hx,hInv' x hx⟩
    have hφdlim : Tendsto (fun i=>deriv (G i).φ (a i)) u (𝓝 (deriv φ a₀)) := by
      obtain ⟨r,hr,hsub⟩ := hK a₀ haU
      obtain ⟨s,hs,hsU⟩ := Metric.isOpen_iff.mp hUo a₀ haU
      let δ := min r s
      have hδ : 0<δ := lt_min hr hs
      have hδU : ball a₀ δ⊆U := (ball_subset_ball (min_le_right _ _)).trans hsU
      have hHol : ∀ᶠ i in u,DifferentiableOn ℂ (G i).φ (ball a₀ δ) :=
        (hsub.filter_mono hu).mono fun i hi=>(G i).normφ.differentiableOn.mono
          ((ball_subset_ball (min_le_left _ _)).trans hi)
      have hD := (hφl.mono hδU).deriv hHol isOpen_ball
      have haWithin : Tendsto a u (𝓝[ball a₀ δ] a₀) :=
        tendsto_nhdsWithin_iff.2 ⟨haU',haU'.eventually (ball_mem_nhds _ hδ)⟩
      exact hD.tendsto_comp ((hφ.mono hδU).deriv isOpen_ball |>.continuousOn _ (mem_ball_self hδ))
        (mem_ball_self hδ) haWithin
    have hφpositive : 0<deriv φ a₀ := by
      have hnorm : Tendsto (fun i=>((‖deriv (G i).φ (a i)‖:ℝ):ℂ)) u (𝓝 ((‖deriv φ a₀‖:ℝ):ℂ)) :=
        (continuous_ofReal.tendsto _).comp hφdlim.norm
      have he : ((‖deriv φ a₀‖:ℝ):ℂ)=deriv φ a₀ :=
        tendsto_nhds_unique (hnorm.congr fun i=>(G i).normφ.coe_norm_deriv) hφdlim
      have hd0 := TauCeti.deriv_ne_zero_of_injOn hφ hUo hφbij.injOn haU
      rw [←he]
      exact Complex.zero_lt_real.mpr (norm_pos_iff.2 hd0)
    have hnormφ : TauCeti.IsNormalizedRiemannMapOn φ U a₀ :=
      ⟨haU,hφ,hφbij,hφ0,hφpositive⟩
    have hφEq := hnormφ.eqOn G₀.normφ hUo
    have hψEq : EqOn ψ G₀.ψ D := by
      intro w hw
      apply G₀.normφ.injOn (hψU hw) (G₀.ψbij.mapsTo hw)
      rw [←hφEq (hψU hw),hInv' w hw,G₀.inv.1 hw]
    exact ⟨hψl.congr_right hψEq,hφl.congr_right hφEq⟩
  exact ⟨locallyUniformly_of_ultrafilters isOpen_ball (fun u hu=>(hAll u hu).1),
    locallyUniformly_of_ultrafilters hUo (fun u hu=>(hAll u hu).2)⟩

end GeneralMultibrot.AttractingBasinKernelContinuity
