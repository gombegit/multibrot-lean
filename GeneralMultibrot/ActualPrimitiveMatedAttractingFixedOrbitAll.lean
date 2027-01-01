/- The actual mated attracting fixed point and critical convergence
transfer through a genuine hybrid chart. This includes y=0, so
nonzero multiplier and nonzero critical value are not presumed. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedNoncenterOrbitData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
open GeneralMultibrot.ActualPeriodicParameterLanding (attracting_point_interior_filled)
namespace GeneralMultibrot.ActualPrimitiveMatedAttractingFixedOrbitAll
set_option maxHeartbeats 3500000

theorem actual_mated_attracting_fixed_orbit_all {d:ℕ}(hd:2≤d)
    {y w:ℂ}(hy:y∈multibrotSet d)(hw:criticalIter d y w=w)
    (hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(q:Tan d X)
    (L:Frame d (fn q))(hUX:closure L.U⊆X)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hMap:H ''filledJuliaSet d y=fill L)
    (hHAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    (hConj:EqOn (fn q) (conjugateIter d y H) X):
    ∃N:ℕ,(0:ℂ)∈fill L∧H w∈L.U∧fn q (H w)=H w∧
      HasDerivAt (fn q) ((d:ℂ)*w^(d-1)) (H w)∧
      Tendsto (fun k:ℕ=>(fn q)^[k+N] 0) atTop (𝓝 (H w)):=by
  let f:=criticalIter d y
  let K:=filledJuliaSet d y
  have hp:PeriodicPointOfPeriod d y w 1:=⟨by omega,by simpa [orbitPoint] using hw⟩
  have hMul:‖cycleMultiplier d y w 1‖<1:=by simpa using hAtt
  have hwInt:w∈interior K:=attracting_point_interior_filled hd hp hMul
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
  have hIter(z:ℂ)(hz:z∈K)(i:ℕ):(fn q)^[i] (H z)=H (f^[i] z):=by
    induction i with
    |zero=>rfl
    |succ i ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,←hC _ (hKO ((hInvK.iterate i) hz))]
  have h0Fill:(0:ℂ)∈fill L:=by rw[←hH0,←hMap];exact mem_image_of_mem H hZero
  have hHU:H w∈L.U:=fill_sub_source L (hMap ▸ mem_image_of_mem _ hwK)
  have hFix:fn q (H w)=H w:=by rw[←hC _ (hKO hwK),show f w=w from hw]
  have hHX:H w∈X:=hUX (subset_closure hHU)
  have hDer:HasDerivAt (fn q) (deriv (fn q) (H w)) (H w):=
    ((fn_diff q).1.differentiableAt (hX.mem_nhds hHX)).hasDerivAt
  have hOrbO:∀i<1,f^[i] w∈O:=fun i _=>hKO ((hInvK.iterate i) hwK)
  have hEqMul:=actual_marked_hybrid_multiplier_eq hO hH hHAE
    (by simpa[f] using (differentiable_iterate d y 1).differentiableOn) hC hwInt hOrbO hp.2
    ((differentiable_iterate d y 1) _) (by simpa using hDer.differentiableAt)
  have hEq:deriv (fn q) (H w)=(d:ℂ)*w^(d-1):=by
    simpa only[f,iterate_one,(hasDerivAt_criticalIter d y w).deriv] using hEqMul.symm
  obtain ⟨N,hN⟩:=attracting_cycle_attracts_critical hd hp hMul
  have hAttr:Tendsto (fun k:ℕ=>(fn q)^[k+N] 0) atTop (𝓝 (H w)):=by
    have he:Tendsto (fun k:ℕ=>H (criticalOrbit d y (1*k+N))) atTop (𝓝 (H w)):= (H.continuous.tendsto w).comp hN
    apply he.congr
    intro k
    rw[one_mul,←hH0,hIter 0 hZero]
    rfl
  exact ⟨N,h0Fill,hHU,hFix,hEq ▸ hDer,hAttr⟩
end GeneralMultibrot.ActualPrimitiveMatedAttractingFixedOrbitAll
