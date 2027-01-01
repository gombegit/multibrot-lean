/- The radial endpoint of an actual marked normalized cusp is its
physical puncture. Distinct punctures of one based cover have distinct
selected boundary directions, independently of quantitative separation. -/
module
public import GeneralMultibrot.UnboundedActualCuspReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCuspEndpoint
open UnboundedActualCuspReturn UnboundedActualCuspPeriod UnboundedActualCuspCorrection
open UnboundedCenterGeometry (cay)
open Function.Periodic (qParam)
set_option maxHeartbeats 500000

theorem actual_radial_cusp_endpoint {P B : ℂ→ℂ} {η : ℂ} {y : ℝ}
    (hη : ‖η‖=1) (hy : 0<y) (hB : ContinuousAt B 0)
    (hPhys : ∀ z∈U,P (cay η y z)=B (Complex.exp (K*z))) :
    Tendsto (fun s : ℝ=>P ((s:ℂ)*η)) (𝓝[<] 1) (𝓝 (B 0)) := by
  let Z := fun s : ℝ=>Complex.I*(y:ℂ)*((1+(s:ℂ))/(1-(s:ℂ)))
  let l := 𝓝[<] (1:ℝ)
  have hReal : Tendsto (fun s : ℝ=>2*y/(1-s)-y) l atTop := by
    have h1 : Tendsto (fun s : ℝ=>1-s) l (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_mem_nhdsWithin.mono fun s (hs:s<1)=>by simp;linarith⟩
      have h : Continuous (fun s : ℝ=>1-s) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ=>2*y/(1-s)) l atTop := by
      simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0<2*y)).comp h1
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-y) h2
  have hZim : ∀ s : ℝ,s<1→(Z s).im=2*y/(1-s)-y := by
    intro s hs
    have hc : (1+(s:ℂ))/(1-(s:ℂ))=(((1+s)/(1-s):ℝ):ℂ) := by push_cast; rfl
    calc (Z s).im = y*((1+s)/(1-s)) := by
           unfold Z
           rw [hc,mul_assoc,←Complex.ofReal_mul]
           simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.ofReal_re]
      _ = _ := by field_simp [sub_ne_zero.2 hs.ne'];ring
  have hZto : Tendsto Z l (comap im atTop) := by
    rw [tendsto_comap_iff]
    exact hReal.congr' (eventually_mem_nhdsWithin.mono fun s hs=>(hZim s hs).symm)
  have hq := ((Function.Periodic.qParam_tendsto (h:=1) one_pos).comp hZto).mono_right nhdsWithin_le_nhds
  have hh := hB.tendsto.comp hq
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
  have hu : (s:ℂ)*η∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,mul_one,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact hs.2
  have huEq : uncay η y ((s:ℂ)*η)=Z s := uncay_radial hη hs.2
  have hZu : Z s∈U := huEq ▸ uncay_mem hη hy hu
  have h := hPhys _ hZu
  rw [←huEq,cay_uncay hη hy hu] at h
  have hqEq : qParam 1 (Z s)=Complex.exp (K*Z s) := by unfold qParam;norm_num
  simpa [hqEq,huEq] using h.symm

theorem distinct_actual_cusp_ends {P B B' : ℂ→ℂ} {η η' : ℂ} {y y' : ℝ}
    (hη : ‖η‖=1) (hη' : ‖η'‖=1) (hy : 0<y) (hy' : 0<y')
    (hB : ContinuousAt B 0) (hB' : ContinuousAt B' 0)
    (hPhys : ∀ z∈U,P (cay η y z)=B (Complex.exp (K*z)))
    (hPhys' : ∀ z∈U,P (cay η' y' z)=B' (Complex.exp (K*z)))
    (hne : B 0≠B' 0) : η≠η' := by
  intro hh
  subst η'
  exact hne (tendsto_nhds_unique (actual_radial_cusp_endpoint hη hy hB hPhys)
    (actual_radial_cusp_endpoint hη' hy' hB' hPhys'))

end GeneralMultibrot.UnboundedActualCuspEndpoint
