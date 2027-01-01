/- Actual finite Blaschke periodic boundary coordinate, with the
Koenigs inverse access lying strictly inside the attracting disk. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeFixedGeometry
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.UnboundedSatelliteBifurcation
public import GeneralMultibrot.UnboundedSiblingLocalRadialMark

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingBoundaryLinearization
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.UnboundedPLYLin
set_option maxHeartbeats 2000000

theorem actual_boundary_coordinate {k q:ℕ} (hk:0<k) (hq:0<q) (P:Product k)
    {b:ℂ} (hb:‖b‖=1) (hFix:P.B^[q] b=b):
    ∃ L:ℂ→ℂ,AnalyticAt ℂ L 0 ∧ L 0=b ∧ deriv L 0≠0 ∧
      (∀ᶠ w in 𝓝 (0:ℂ),P.B^[q] (L w)=L ((P.densityIter b q:ℂ)*w)) ∧
      (∀ᶠ w in 𝓝 (0:ℂ),(‖L w‖<1 ↔ w.im<0)) := by
  let G:=P.B^[q]
  have hDen:(P.D q).eval b≠0:=P.D_closed_ne hk hb.le q
  have hDenE:∀ᶠ z in 𝓝 b,(P.D q).eval z≠0:=(P.D q).continuous.continuousAt.eventually_ne hDen
  have hG:AnalyticAt ℂ G b:=((GeneralMultibrot.UnboundedSatelliteBifurcation.analyticAt_poly_eval (P.N q) b).div (GeneralMultibrot.UnboundedSatelliteBifurcation.analyticAt_poly_eval (P.D q) b) hDen).congr
    (hDenE.mono fun z hz=>(P.eval_iterate q z hz).symm)
  have hb0:b≠0:=norm_ne_zero_iff.1 (by rw [hb];exact one_ne_zero)
  have hGD:deriv G b=(P.densityIter b q:ℂ):=by
    rw [(P.iterate_circle_deriv hb q).deriv,hFix,div_self hb0,one_mul]
  have hβ:=P.iterate_density_gt hk hb hq
  have hβnorm:‖deriv G b‖=P.densityIter b q:=by rw [hGD,Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans hβ).le]
  have hExterior:∃ᶠ w in 𝓝 b,1<‖w‖ ∧ 1<‖G w‖:=by
    have hNear:∃ᶠ w in 𝓝 b,1<‖w‖:=by
      let z:ℕ→ℂ:=fun j=>((1+1/((j:ℝ)+1):ℝ):ℂ)*b
      have ht:Tendsto z atTop (𝓝 b):=by
        have he:Tendsto (fun j:ℕ=>1+1/((j:ℝ)+1)) atTop (𝓝 (1:ℝ)):=by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
        simpa [z] using (Complex.continuous_ofReal.continuousAt.tendsto.comp he).mul_const b
      apply ht.frequently
      exact Frequently.of_forall fun j=>by
        change 1<‖z j‖
        dsimp [z]; rw [norm_mul,hb,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        linarith [show 0<(1:ℝ)/(↑j+1) by positivity]
    exact (hNear.and_eventually hDenE).mono fun w hw=>⟨hw.1,
      hw.1.trans (P.iterate_outside_strict hk hw.1 hq hw.2)⟩
  obtain ⟨_,L,hL,hL0,⟨a,ha,hDa⟩,hEq,hSign⟩:=boundary_coordinate hG hb hFix
    (Eventually.of_forall fun w hw=>P.iterate_circle_norm hw q) (hβnorm ▸ hβ) hExterior
  refine ⟨L,hL,hL0,by rwa [hDa.deriv],hEq.mono (fun w hw=>by rwa [hβnorm] at hw),?_⟩
  filter_upwards [hSign] with w hw
  constructor
  · intro h
    by_contra! h'
    rcases lt_or_eq_of_le h' with ht|he
    · exact (not_lt_of_ge h.le) (hw.1.2 ht)
    · exact h.ne (hw.2.2 he.symm)
  · intro h
    by_contra! h'
    rcases lt_or_eq_of_le h' with ht|he
    · exact (not_lt_of_ge h.le) (hw.1.1 ht)
    · exact h.ne (hw.2.1 he.symm)

end GeneralMultibrot.UnboundedSiblingBoundaryLinearization
