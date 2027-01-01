/- Actual attracting orbit data of a mated normalized Banach return:
the genuinely noncenter model cycle transfers through the hybrid
conjugacy, including multiplier, exact period, and critical orbit
attraction. Supplies the literal Banach multiplier submersion and
uniform-frame survival hypotheses, not an assumed physical orbit. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
public import GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
public import GeneralMultibrot.ActualPrimitiveHyperbolicInteriorAttraction
public import GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
open GeneralMultibrot.ActualPeriodicParameterLanding (attracting_point_interior_filled)
open GeneralMultibrot.PolynomialCovering (criticalIter_zero)
namespace GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_mated_noncenter_orbit_data {d p:ℕ}(hd:2≤d)
    {y w:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
    (hp:ExactPeriodicPoint d y w p)
    (hAtt:‖cycleMultiplier d y w p‖<1)(hMul0:cycleMultiplier d y w p≠0)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(q:Tan d X)
    (L:Frame d (fn q))(hUX:closure L.U⊆X)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMap:H ''filledJuliaSet d y=fill L)
    (hHAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    (hConj:EqOn (fn q) (conjugateIter d y H) X):
    let «λ»:=cycleMultiplier d y w p
    let b:=H w
    ∃N:ℕ,(0:ℂ)∈fill L∧fn q 0≠0∧
      (∀i<p,(fn q)^[i] b∈L.U)∧(fn q)^[p] b=b∧
      HasDerivAt ((fn q)^[p]) «λ» b∧
      b≠0∧(∀i,0 < i → i<p → (fn q)^[i] b≠b)∧
      (∀i<p,deriv (fn q) ((fn q)^[i] b)≠0)∧
      (∏i∈Finset.range p,deriv (fn q) ((fn q)^[i] b))=«λ»∧
      Tendsto (fun k:ℕ=>(fn q)^[p*k+N] 0) atTop (𝓝 b):=by
  dsimp only
  let «λ»:=cycleMultiplier d y w p
  let b:=H w
  let f:=criticalIter d y
  let K:=filledJuliaSet d y
  have hwInt:w∈interior K:=attracting_point_interior_filled hd hp.periodic hAtt
  have hwK:w∈K:=interior_subset hwInt
  have hZero:(0:ℂ)∈K:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  have hCoreX:H ''K⊆X:=by rw[hMap];exact (fill_sub_source L).trans (subset_closure.trans hUX)
  let O:=H⁻¹'X
  have hO:IsOpen O:=hX.preimage H.continuous
  have hKO:K⊆O:=fun z hz=>hCoreX (mem_image_of_mem _ hz)
  have hC:∀z∈O,H (f z)=fn q (H z):=by
    intro z hz
    rw[hConj hz]
    simp[f,conjugateIter]
  have hInvK:MapsTo f K K:=by
    intro z hz
    change z∈f⁻¹'K
    rwa[preimage_filledJuliaSet hd]
  have hIter(z:ℂ)(hz:z∈K)(i:ℕ):
      (fn q)^[i] (H z)=H (f^[i] z):=by
    induction i with
    |zero=>rfl
    |succ i ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,←hC _ (hKO ((hInvK.iterate i) hz))]
  have h0Fill:(0:ℂ)∈fill L:=by rw[←hH0,←hMap];exact mem_image_of_mem H hZero
  have hqCrit:fn q 0=H y:=by
    rw[←hH0,←hC _ (hKO hZero),show f 0=y from criticalIter_zero (by omega) y]
  have hqCrit0:fn q 0≠0:=fun he=>hy0 (H.injective (hqCrit.symm.trans (he.trans hH0.symm)))
  have hOrb(i:ℕ):(fn q)^[i] b∈L.U:=by
    change (fn q)^[i] (H w)∈L.U
    rw[hIter w hwK]
    exact fill_sub_source L (hMap ▸ mem_image_of_mem _ ((hInvK.iterate i) hwK))
  have hFix:(fn q)^[p] b=b:=by
    change (fn q)^[p] (H w)=H w
    rw[hIter w hwK,show f^[p] w=w from hp.periodic.2]
  have hOrbO:∀i<p,f^[i] w∈O:=fun i _=>hKO ((hInvK.iterate i) hwK)
  have hOrbX:∀i<p,(fn q)^[i] b∈X:=fun i _=>hUX (subset_closure (hOrb i))
  have hDer:=actual_iterate_derivative_product hX p hOrbX
  have hEqMul:=actual_marked_hybrid_multiplier_eq hO hH hHAE
    (by simpa[f] using (differentiable_iterate d y 1).differentiableOn) hC hwInt hOrbO hp.periodic.2
    ((differentiable_iterate d y p) _) hDer.differentiableAt
  have hProd:(∏i∈Finset.range p,deriv (fn q) ((fn q)^[i] b))=«λ»:=by
    rw[←hDer.deriv,←hEqMul,deriv_iterate_eq_cycleMultiplier]
  have hReg:∀i<p,deriv (fn q) ((fn q)^[i] b)≠0:=by
    intro i hi he
    exact hMul0 (hProd.symm.trans (Finset.prod_eq_zero (Finset.mem_range.2 hi) he))
  have hw0:w≠0:=by
    intro he
    exact hMul0 ((cycleMultiplier_eq_zero_iff hd y w p).2 ⟨0,hp.1,by simpa using he⟩)
  have hb0:b≠0:=fun he=>hw0 (H.injective (he.trans hH0.symm))
  have hDistinct:∀i,0 < i → i<p → (fn q)^[i] b≠b:=by
    intro i hi hip he
    have he':f^[i] w=w:=H.injective ((hIter w hwK i).symm.trans he)
    have hDiv:p∣i:=by
      rw[←hp.2]
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd.1 he'
    exact (not_le_of_gt hip) (Nat.le_of_dvd hi hDiv)
  obtain ⟨N,hN⟩:=attracting_cycle_attracts_critical hd hp.periodic hAtt
  have hAttr:Tendsto (fun k:ℕ=>(fn q)^[p*k+N] 0) atTop (𝓝 b):=by
    have he:Tendsto (fun k:ℕ=>H (criticalOrbit d y (p*k+N))) atTop (𝓝 (H w)):=
      (H.continuous.tendsto w).comp hN
    apply he.congr
    intro k
    rw[←hH0,hIter 0 hZero]
    rfl
  exact ⟨N,h0Fill,hqCrit0,fun i _=>hOrb i,hFix,(by rw [hProd] at hDer;exact hDer),hb0,hDistinct,hReg,hProd,hAttr⟩
end GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
