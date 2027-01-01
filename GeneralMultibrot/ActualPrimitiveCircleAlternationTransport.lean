/- A continuous injective map of the ordinary circle into itself
preserves alternation of four distinct points up to orientation.
Used to transport true equipotential labels through an arbitrary
Schoenflies disk chart, without imposing an orientation choice. -/
module
public import GeneralMultibrot.ActualCircleAlternation
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCircleAlternation
namespace GeneralMultibrot.ActualPrimitiveCircleAlternationTransport
set_option maxHeartbeats 1500000

theorem actual_circle_alternation_transport {a b c d:ℝ}
    (hab:a<b)(hbc:b<c)(hcd:c<d)(hd1:d<a+1)
    (H:ℂ→ℂ)(hH:ContinuousOn H (sphere (0:ℂ) 1))
    (hHi:InjOn H (sphere (0:ℂ) 1))(hHs:MapsTo H (sphere (0:ℂ) 1) (sphere 0 1)):
    ∃ A B C D:ℝ,phaseAngle A=H (phaseAngle a)∧phaseAngle B=H (phaseAngle b)∧
      phaseAngle C=H (phaseAngle c)∧phaseAngle D=H (phaseAngle d)∧
      A<B∧A<C∧A<D∧B<A+1∧C<A+1∧D<A+1∧
      ((B<C∧C<D)∨(D<C∧C<B)):=by
  have hNorm(t:ℝ):phaseAngle t∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.2 (norm_phaseAngle t)
  have hHNorm(t:ℝ):‖H (phaseAngle t)‖=1:=mem_sphere_zero_iff_norm.1 (hHs (hNorm t))
  have hNe {x y:ℝ}(hlt:x<y)(h1:y<x+1):H (phaseAngle x)≠H (phaseAngle y):=by
    intro e
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (hHi (hNorm x) (hNorm y) e)
    have hk0:(-1:ℝ)<k:=by linarith
    have hk1:(k:ℝ)<0:=by linarith
    have h₀:(-1:ℤ)<k:=by exact_mod_cast hk0
    have h₁:k<0:=by exact_mod_cast hk1
    omega
  let J:=H ''(phaseAngle ''Icc a b)
  let K:=H ''(phaseAngle ''Icc d (a+1))
  have hC:Continuous phaseAngle:=by unfold phaseAngle;fun_prop
  have hPre(u v:ℝ):phaseAngle '' Icc u v⊆sphere (0:ℂ) 1:=by
    rintro z ⟨t,ht,rfl⟩;exact hNorm t
  have hJ:IsPreconnected J:=(isPreconnected_Icc.image _ hC.continuousOn).image _
    (hH.mono (hPre a b))
  have hK:IsPreconnected K:=(isPreconnected_Icc.image _ hC.continuousOn).image _
    (hH.mono (hPre d (a+1)))
  have hJn:J⊆sphere (0:ℂ) 1:=by rintro _ ⟨z,hz,rfl⟩;exact hHs (hPre _ _ hz)
  have hKn:K⊆sphere (0:ℂ) 1:=by rintro _ ⟨z,hz,rfl⟩;exact hHs (hPre _ _ hz)
  have hAJ:H (phaseAngle a)∈J:=⟨_,⟨a,⟨le_rfl,hab.le⟩,rfl⟩,rfl⟩
  have hBJ:H (phaseAngle b)∈J:=⟨_,⟨b,⟨hab.le,le_rfl⟩,rfl⟩,rfl⟩
  have hDK:H (phaseAngle d)∈K:=⟨_,⟨d,⟨le_rfl,hd1.le⟩,rfl⟩,rfl⟩
  have hAK:H (phaseAngle a)∈K:=⟨_,⟨a+1,⟨hd1.le,le_rfl⟩,by
      simpa only[Int.cast_one] using phaseAngle_add_int a (1:ℤ)⟩,rfl⟩
  have hNoJ(t:ℝ)(ht:b<t)(ht1:t<a+1):H (phaseAngle t)∉J:=by
    rintro ⟨z,⟨s,hs,rfl⟩,he⟩
    exact hNe (hs.2.trans_lt ht) (by linarith[hs.1]) he
  have hNoK(t:ℝ)(ht:a<t)(htd:t<d):H (phaseAngle t)∉K:=by
    rintro ⟨z,⟨s,hs,rfl⟩,he⟩
    exact hNe (htd.trans_le hs.1) (by linarith[hs.2]) he.symm
  exact actual_alternating_from_two_separations (hHNorm a) (hHNorm b) (hHNorm c) (hHNorm d)
    (hNe hab (by linarith)) (hNe (hab.trans hbc) (by linarith))
    (hNe (hab.trans (hbc.trans hcd)) hd1) (hNe hbc (by linarith))
    (hNe (hbc.trans hcd) (by linarith)) (hNe hcd (by linarith))
    hJ hK hJn hKn hAJ hBJ (hNoJ c hbc (hcd.trans hd1))
    (hNoJ d (hbc.trans hcd) hd1) hAK hDK (hNoK b hab (hbc.trans hcd))
    (hNoK c (hab.trans hbc) hcd)

end GeneralMultibrot.ActualPrimitiveCircleAlternationTransport
