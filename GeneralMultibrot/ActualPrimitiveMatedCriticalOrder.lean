/- Local order of the actual mated unicritical return, from exact
complex power-fiber counting and local analytic coordinates.
No equality of topological and analytic local degrees is assumed. -/
module
public import GeneralMultibrot.RigidityGlobalTransfer
public import GeneralMultibrot.ProperExterior
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualPrimitiveMatedCriticalOrder
set_option maxHeartbeats 2800000

theorem actual_mated_critical_order {d:ℕ}(hd:2≤d){a:ℂ}
    (D:ℂ≃ₜℂ)(h0:D 0=0)(hG:AnalyticAt ℂ (conjugateIter d a D) 0):
    analyticOrderAt (fun z=>conjugateIter d a D z-conjugateIter d a D 0) 0=d:=by
  let G:=conjugateIter d a D
  have hzero:D.symm 0=0:=by rw [Homeomorph.symm_apply_eq,h0]
  have hGa:G 0=D a:=by change D ((D.symm 0)^d+a)=D a;rw [hzero,zero_pow (by omega:d≠0),zero_add]
  have hFibre0:∀z:ℂ,G z=G 0  →  z=0:=by
    intro z hz
    have h:D (criticalIter d a (D.symm z))=D a:=hz.trans hGa
    have he:(D.symm z)^d=0:=by
      have h':(D.symm z)^d+a=a:=D.injective h
      linear_combination h'
    exact D.symm.injective (((pow_eq_zero_iff (by omega:d≠0)).1 he).trans hzero.symm)
  have hA:AnalyticAt ℂ (fun z=>G z-G 0) 0:=hG.sub analyticAt_const
  have hNon:¬∀ᶠ z:ℂ in 𝓝 0,G z-G 0=0:=by
    intro he
    haveI:NeBot (𝓝[≠] (0:ℂ)):=inferInstance
    have hNZ:∀ᶠ z:ℂ in 𝓝[≠] 0,z≠0:=self_mem_nhdsWithin
    obtain ⟨z,hz,heq⟩:=(hNZ.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hz (hFibre0 z (sub_eq_zero.mp heq))
  obtain ⟨n,q,hq,hq0,hEq⟩:=hA.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hNon
  have hn:0<n:=by
    by_contra! hz
    have hh:=hEq.self_of_nhds
    simp [show n=0 by omega] at hh
    exact hq0 hh.symm
  have hOrder:analyticOrderAt (fun z=>G z-G 0) 0=n:=hA.analyticOrderAt_eq_natCast.2 ⟨q,hq,hq0,hEq⟩
  let L:ℂ  →  ℂ:=fun z=>Complex.log (q z/q 0)/(n:ℂ)
  let H:ℂ  →  ℂ:=fun z=>z*Complex.exp (L z)
  have hL0:L 0=0:=by simp [L,hq0]
  have hLa:AnalyticAt ℂ L 0:=((hq.div_const (c:=q 0)).clog (by simp [hq0])).div_const
  have hH0:H 0=0:=by simp [H]
  have hHs:HasStrictDerivAt H 1 0:=by
    have he:=(hasStrictDerivAt_id (0:ℂ)).mul (analyticAt_cexp.comp hLa).hasStrictDerivAt
    simpa [H,hL0,Function.comp_def,Pi.mul_def] using he
  have hNorm:∀ᶠ z in 𝓝 (0:ℂ),G z-G 0=q 0*(H z)^n:=by
    filter_upwards [hEq,hq.continuousAt.eventually_ne hq0] with z hz hzq
    rw [smul_eq_mul,sub_zero] at hz
    rw [hz]
    simp only [H,mul_pow,←Complex.exp_nat_mul]
    have he:(n:ℂ)*L z=Complex.log (q z/q 0):=by unfold L;field_simp [show (n:ℂ)≠0 by exact_mod_cast hn.ne']
    rw [he,Complex.exp_log (div_ne_zero hzq hq0)]
    field_simp [hq0]
  let I:=hHs.localInverse H 1 0 one_ne_zero
  have hI0:I 0=0:=by
    have hc:= (hHs.eventually_left_inverse one_ne_zero).self_of_nhds
    change I (H 0)=0 at hc
    rwa [hH0] at hc
  have hIc:ContinuousAt I 0:=by rw [←hH0];exact (hHs.to_localInverse one_ne_zero).hasDerivAt.continuousAt
  have hLeft:∀ᶠ z in 𝓝 (0:ℂ),I (H z)=z:=hHs.eventually_left_inverse one_ne_zero
  have hRight:∀ᶠ w in 𝓝 (0:ℂ),H (I w)=w:=by rw [←hH0];exact hHs.eventually_right_inverse one_ne_zero
  obtain ⟨U,hU,hUo,hzU⟩:=_root_.mem_nhds_iff.1 (hNorm.and hLeft)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1
    (hRight.and (hIc.tendsto.eventually (by rw [hI0];exact hUo.mem_nhds hzU)))
  have hFnear:∀ᶠ y in 𝓝 (G 0),∀z:ℂ,G z=y  →  z∈U:=by
    obtain ⟨ε,hε,hεU⟩:=Metric.mem_nhds_iff.1
      (D.continuous.continuousAt.tendsto.eventually (by rw [h0];exact hUo.mem_nhds hzU))
    have hDlim:Tendsto (fun y:ℂ=>D.symm y-a) (𝓝 (G 0)) (𝓝 0):=by
      have he:=D.symm.continuous.continuousAt (x:=G 0)|>.tendsto.sub_const a
      rw [hGa,D.symm_apply_apply,sub_self] at he
      simpa only [hGa] using he
    have hDnorm:Tendsto (fun y:ℂ=>‖D.symm y-a‖) (𝓝 (G 0)) (𝓝 0):=by simpa using hDlim.norm
    filter_upwards [hDnorm.eventually (Iio_mem_nhds (pow_pos hε d))] with y hy z hz
    have he:(D.symm z)^d=D.symm y-a:=by
      have hh:criticalIter d a (D.symm z)=D.symm y:=by
        apply D.injective
        rw [D.apply_symm_apply]
        exact hz
      exact (eq_sub_iff_add_eq).2 hh
    have hNormz:‖D.symm z‖^d<ε^d:=by rw [←norm_pow,he];exact hy
    have hnz:‖D.symm z‖<ε:=lt_of_not_ge fun h=>not_lt_of_ge (pow_le_pow_left₀ hε.le h _) hNormz
    have hZ:=hεU (mem_ball_zero_iff.2 hnz)
    change D (D.symm z)∈U at hZ
    rwa [D.apply_symm_apply] at hZ
  have hRnear:∀ᶠ y in 𝓝 (G 0),∀w:ℂ,w^n=(y-G 0)/q 0  →  w∈ball 0 r:=by
    have hlim:Tendsto (fun y:ℂ=>(y-G 0)/q 0) (𝓝 (G 0)) (𝓝 (0:ℂ)):=by
      have hcont:Continuous (fun y:ℂ=>(y-G 0)/q 0):=by fun_prop
      simpa only [sub_self,zero_div] using hcont.continuousAt.tendsto (x:=G 0)
    have hNorm:Tendsto (fun y:ℂ=>‖(y-G 0)/q 0‖) (𝓝 (G 0)) (𝓝 0):=by simpa using hlim.norm
    filter_upwards [hNorm.eventually (Iio_mem_nhds (pow_pos hr n))] with y hy w hw
    have hW:‖w‖^n<r^n:=by rw [←norm_pow,hw];exact hy
    exact mem_ball_zero_iff.2 (lt_of_not_ge fun h=>not_lt_of_ge (pow_le_pow_left₀ hr.le h _) hW)
  haveI:NeBot (𝓝[≠] G 0):=inferInstance
  have hNZ:∀ᶠ y:ℂ in 𝓝[≠] G 0,y≠G 0:=self_mem_nhdsWithin
  obtain ⟨y,hy0,hFy,hRy⟩:=(hNZ.and
    ((hFnear.and hRnear).filter_mono nhdsWithin_le_nhds)).exists
  have hCardD:Nat.card {z:ℂ//G z=y}=d:=by
    let e:{z:ℂ//G z=y}≃{w:ℂ//criticalIter d a w=D.symm y}:={
      toFun:=fun z=>⟨D.symm z,by apply D.injective;rw [D.apply_symm_apply];exact z.2⟩
      invFun:=fun w=>⟨D w,by change D (criticalIter d a (D.symm (D w)))=y;rw [D.symm_apply_apply,w.2,D.apply_symm_apply]⟩
      left_inv:=fun z=>Subtype.ext (D.apply_symm_apply _)
      right_inv:=fun w=>Subtype.ext (D.symm_apply_apply _) }
    exact (Nat.card_congr e).trans (criticalIter_fiber_natCard d (by omega) a (D.symm y)
      (fun he=>hy0 (D.symm.injective (by rw [hGa,D.symm_apply_apply];exact he))))
  have hCardN:Nat.card {z:ℂ//G z=y}=n:=by
    let e:{z:ℂ//G z=y}≃{w:ℂ//w^n=(y-G 0)/q 0}:={
      toFun:=fun z=>⟨H z,by
        have hh: G z-G 0=q 0*(H z)^n:=(hU (hFy z z.2)).1
        rw [z.2] at hh
        exact (eq_div_iff hq0).2 (by rw [mul_comm];exact hh.symm)⟩
      invFun:=fun w=>⟨I w,by
        have he:=hR (hRy w w.2)
        have hh:= (hU he.2).1
        rw [he.1,w.2,mul_comm,div_mul_cancel₀ _ hq0] at hh
        linear_combination hh⟩
      left_inv:=fun z=>Subtype.ext (hU (hFy z z.2)).2
      right_inv:=fun w=>Subtype.ext (hR (hRy w w.2)).1 }
    exact (Nat.card_congr e).trans (powerFiber_natCard n hn _ (div_ne_zero (sub_ne_zero.mpr hy0) hq0))
  rw [hCardD] at hCardN
  exact hOrder.trans (by exact_mod_cast hCardN.symm)

end GeneralMultibrot.ActualPrimitiveMatedCriticalOrder
