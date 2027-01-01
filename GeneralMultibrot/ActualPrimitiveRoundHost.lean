/- Narrow actual Jordan neighborhoods of a full compact continuum,
using only its genuine ordinary exterior pair. This independent
topological result does not import satellite width or phase dynamics.
The actual radial boundary proof is the degree-independent geometric
part of the previously verified ActualDLOldHoleClamp. -/
module
public import GeneralMultibrot.CanonicalFanNeighborhood
public import GeneralMultibrot.CanonicalSingleHoleRetract
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualPrimitiveRoundHost
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000

def radius (K:Set ℂ)(θ:ℂ→ℂ)(z:ℂ):ℝ:=if z∈K then 1 else ‖θ z‖

def roundInside(K:Set ℂ)(θ:ℂ→ℂ)(r:ℝ):Set ℂ:=K∪{z|z∈Kᶜ∧‖θ z‖<r}
def closedOrdinaryDisk(K:Set ℂ)(θ:ℂ→ℂ)(r:ℝ):Set ℂ:={z|radius K θ z≤r}

theorem radius_ge_one {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(z:ℂ):
    1≤radius K θ z:=by
  by_cases h:z∈K
  · simp[radius,h]
  · rw[radius,if_neg h]
    exact (E.theta_maps h).le

theorem radius_continuous {K:Set ℂ}{φ θ:ℂ→ℂ}(hK:IsCompact K)(E:ExteriorPair K φ θ):
    Continuous (radius K θ):=by
  refine continuous_iff_continuousAt.2 fun z=>?_
  by_cases hz:z∈K
  · rw[Metric.continuousAt_iff]
    intro e he
    obtain ⟨s,hs,hS⟩:=Metric.mem_nhds_iff.1 (E.near hz (show 1<1+e by linarith))
    refine ⟨s,hs,fun w hw=>?_⟩
    rw[show radius K θ z=1 from if_pos hz,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 (radius_ge_one E w))]
    by_cases hwK:w∈K
    · rw[radius,if_pos hwK,sub_self];exact he
    · rw[radius,if_neg hwK]
      have H:=hS (show w∈ball z s from hw) hwK
      linarith
  · have ho:IsOpen Kᶜ:=hK.isClosed.isOpen_compl
    have hθ:=E.theta_diff.continuousOn.continuousAt (ho.mem_nhds hz)
    exact hθ.norm.congr (by filter_upwards [ho.mem_nhds hz] with w hw; simp[radius,show w∉K from hw])

theorem ordinaryNorm_roundInside_eq {K:Set ℂ}{θ:ℂ→ℂ}{R:ℝ}(hR:1<R):
    roundInside K θ R={z|radius K θ z<R}:=by
  ext z;constructor
  · rintro (hz|⟨hz,h⟩)
    · simp[radius,hz,hR]
    · simp[radius,show z∉K from hz,h]
  · intro hz
    by_cases hk:z∈K
    · exact Or.inl hk
    · refine Or.inr ⟨hk,?_⟩
      simpa[radius,hk] using hz

theorem actual_round_disk_jordan {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    let D:=roundInside K θ R
    TauCeti.IsJordanDomain D∧K⊆D∧closure D=closedOrdinaryDisk K θ R∧frontier D=φ ''sphere 0 R:=by
  let D:=roundInside K θ R
  let C:=φ '' (sphere 0 R)
  have hEq:D={z|radius K θ z<R}:=ordinaryNorm_roundInside_eq hR
  have hN:=radius_continuous hK E
  have hDo:IsOpen D:=hEq.symm▸isOpen_lt hN continuous_const
  have hKD:K⊆D:=fun z hz=>Or.inl hz
  have hCeq:C={z|radius K θ z=R}:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      have hwE:w∈exterior:=by change 1<‖w‖;rw[mem_sphere_zero_iff_norm.1 hw];exact hR
      change radius K θ (φ w)=R
      rw[radius,if_neg (E.phi_maps hwE),E.left w hwE,mem_sphere_zero_iff_norm.1 hw]
    · intro hz
      have hzK:z∉K:=fun h=>by simp[radius,h] at hz;linarith
      refine ⟨θ z,mem_sphere_zero_iff_norm.2 ?_,E.right z hzK⟩
      simpa[radius,hzK] using hz
  have hFrSub:frontier D⊆C:=by
    rw[hCeq,hDo.frontier_eq,hEq]
    rintro z ⟨hz,hz'⟩
    have hcSub:closure {z|radius K θ z<R}⊆{z|radius K θ z≤R}:=
      closure_minimal (fun _ hz=>show radius K θ _≤R from le_of_lt hz) (isClosed_le hN continuous_const)
    exact le_antisymm (hcSub hz) (not_lt.1 hz')
  have hFr:C⊆frontier D:=by
    rintro z ⟨w,hw,rfl⟩
    have hwN:‖w‖=R:=mem_sphere_zero_iff_norm.1 hw
    have hwE:w∈exterior:=show 1<‖w‖ from hwN.symm▸hR
    have hNφ:radius K θ (φ w)=R:=show φ w∈{z|radius K θ z=R} from hCeq▸mem_image_of_mem φ hw
    have hNot:φ w∉D:=by rw[hEq];simpa only[mem_setOf_eq,hNφ,lt_self_iff_false,not_false_eq_true]
    let g:ℝ→ℂ:=fun t=>φ ((t/R:ℝ)*w)
    have hgR:g R=φ w:=by dsimp[g];rw[div_self (show R≠0 by linarith),ofReal_one,one_mul]
    have hgC:ContinuousAt g R:=by
      apply E.phi_diff.continuousOn.continuousAt ?_ |>.comp (by fun_prop)
      exact (isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (R/R:ℝ)*w∈exterior from by rw[div_self (show R≠0 by linarith),ofReal_one,one_mul];exact hwE)
    have hgl:Tendsto g (𝓝[<] R) (𝓝 (φ w)):=hgR ▸ (hgC.tendsto.mono_left nhdsWithin_le_nhds)
    have hge:∀ᶠ t:ℝ in 𝓝[<] R,g t∈D:=by
      filter_upwards [Ioo_mem_nhdsLT hR] with t ht
      have htN:‖((t/R:ℝ):ℂ)*w‖=t:=by
        rw[norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg (zero_le_one.trans ht.1.le) (zero_le_one.trans hR.le)),hwN]
        field_simp
      have hte:((t/R:ℝ):ℂ)*w∈exterior:=show 1<‖((t/R:ℝ):ℂ)*w‖ from htN.symm▸ht.1
      exact Or.inr ⟨E.phi_maps hte,by dsimp[g];rw[E.left _ hte,htN];exact ht.2⟩
    exact hDo.frontier_eq▸⟨mem_closure_of_tendsto hgl hge,hNot⟩
  have hFrEq:frontier D=C:=subset_antisymm hFrSub hFr
  have hCl:closure D=closedOrdinaryDisk K θ R:=by
    ext z;constructor
    · intro hz
      exact closure_minimal (show D⊆closedOrdinaryDisk K θ R from by
        intro z hz;have hz':z∈{z|radius K θ z<R}:=hEq▸hz;change radius K θ z<R at hz'; exact le_of_lt hz') (isClosed_le hN continuous_const) hz
    · intro hz
      by_cases hlt:radius K θ z<R
      · exact subset_closure (hEq.symm▸hlt)
      · exact frontier_subset_closure (hFrEq.symm▸hCeq.symm▸le_antisymm hz (not_lt.1 hlt))
  have hCj:TauCeti.IsJordanCurve C:=(TauCeti.isJordanCurve_sphere (0:ℂ) (by linarith:R>0)).image
    (E.phi_diff.continuousOn.mono (fun w hw=>by change 1<‖w‖;rw[mem_sphere_zero_iff_norm.1 hw];exact hR))
    (fun u hu v hv he=>by
      have hu':u∈exterior:=by change 1<‖u‖;rw[mem_sphere_zero_iff_norm.1 hu];exact hR
      have hv':v∈exterior:=by change 1<‖v‖;rw[mem_sphere_zero_iff_norm.1 hv];exact hR
      rw[←E.left _ hu',←E.left _ hv',he])
  obtain ⟨M,hM⟩:=E.phi_bdd R
  have hDb:IsBounded D:=by
    apply (hK.isBounded.union (isBounded_closedBall (x := (0:ℂ)) (r := M))).subset
    rintro z (hz|hz)
    · exact Or.inl hz
    · right
      have H:=hM (θ z) (E.theta_maps hz.1) hz.2
      rwa[E.right _ hz.1,←mem_closedBall_zero_iff] at H
  have hJ:TauCeti.IsJordanCurve (frontier D):=hFrEq.symm▸hCj
  have hInside:=hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hDo hDb
  have hDc:IsConnected D:=hInside.symm▸hJ.isConnected_filledHull_sdiff
  exact ⟨⟨hDo,hDc,hDb,hJ⟩,hKD,hCl,hFrEq⟩

end GeneralMultibrot.ActualPrimitiveRoundHost
