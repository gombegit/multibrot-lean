/- The existing proper power-return porosity theorem specializes to
the ENTIRE unicritical polynomial at every exact center. No uniform
periodic expansion or external bounded-type hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicBoundaryNull
public import GeneralMultibrot.CenterDynamicalLC

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.CenterDynamicalLC
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveHyperbolicBoundaryNull
namespace GeneralMultibrot.ActualPrimitiveCenterJuliaNull
set_option maxHeartbeats 3500000
set_option autoImplicit false

def affineDisk (a:ℂ)(r:ℝ)(hr:0<r):DiskCoordinates (ball a r) a:=by
  let ψ:ℂ→ℂ:=fun z=>(z-a)/(r:ℂ)
  let φ:ℂ→ℂ:=fun z=>(r:ℂ)*z+a
  have hR:(r:ℂ)≠0:=ofReal_ne_zero.mpr hr.ne'
  have hNorm:‖(r:ℂ)‖=r:=by simp[abs_of_pos hr]
  have hL:∀z,φ (ψ z)=z:=by
    intro z;dsimp[φ,ψ];field_simp;ring
  have hRt:∀z,ψ (φ z)=z:=by
    intro z;dsimp[φ,ψ];field_simp;ring
  have hψM:MapsTo ψ (ball a r) (ball 0 1):=by
    intro z hz
    have h:‖z-a‖<r:=by simpa[dist_eq_norm] using mem_ball.1 hz
    apply mem_ball_zero_iff.2
    dsimp[ψ]
    rw[norm_div,hNorm,div_lt_iff₀ hr,one_mul];exact h
  have hφM:MapsTo φ (ball 0 1) (ball a r):=by
    intro z hz
    have h:=mem_ball_zero_iff.1 hz
    apply mem_ball.2
    rw[dist_eq_norm,show φ z-a=(r:ℂ)*z by simp[φ],norm_mul,hNorm]
    simpa using mul_lt_mul_of_pos_left h hr
  exact ⟨ψ,φ,(by fun_prop),(by fun_prop),
    ⟨hψM,fun x hx y hy h=>(hL x).symm.trans ((congrArg φ h).trans (hL y)),
      fun z hz=>⟨φ z,hφM hz,hRt z⟩⟩,
    ⟨hφM,fun x hx y hy h=>(hRt x).symm.trans ((congrArg ψ h).trans (hRt y)),
      fun z hz=>⟨ψ z,hψM hz,hL z⟩⟩,
    fun z hz=>hL z,fun z hz=>hRt z,by simp[ψ],by simp[φ]⟩

theorem actual_center_julia_boundary_null {d p:ℕ}(hd:2≤d){a:ℂ}(ha:IsCenter d a p):
    volume (frontier (filledJuliaSet d a))=0:=by
  let R:ℝ:=2+‖a‖
  let F:=criticalIter d a
  let U:=ball (0:ℂ) R
  let V:=ball a (R^d)
  let K:=filledJuliaSet d a
  let Post:=range (fun j=>criticalOrbit d a j)
  have hR:0<R:=by dsimp[R];positivity
  have hR1:1≤R:=by dsimp[R];linarith[norm_nonneg a]
  have hRlarge:R+‖a‖≤R^d:=by
    have hPow:R^2≤R^d:=pow_le_pow_right₀ hR1 hd
    have hN:0≤‖a‖:=norm_nonneg _
    dsimp[R] at *
    nlinarith[sq_nonneg ‖a‖]
  have hUV:U⊆V:=by
    intro z hz
    apply mem_ball.2
    calc
      dist z a≤dist z 0+dist 0 a:=dist_triangle _ _ _
      _<R+‖a‖:=by
        rw[dist_zero_left]
        exact add_lt_add_left (mem_ball.1 hz) _
      _≤R^d:=hRlarge
  have hMap:MapsTo F U V:=by
    intro z hz
    apply mem_ball.2
    rw[dist_eq_norm,show F z-a=z^d by simp[F,criticalIter],norm_pow]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le (by omega : d≠0)).2 (mem_ball_zero_iff.1 hz)
  let A:=affineDisk (0:ℂ) R hR
  have hF0:F 0=a:=by simp[F,criticalIter,zero_pow (by omega : d≠0)]
  let B₀ := affineDisk a (R^d) (pow_pos hR _)
  let B : DiskCoordinates V (F 0) :=
    ⟨B₀.ψ, B₀.φ, B₀.ψd, B₀.φd, B₀.ψb, B₀.φb, B₀.left, B₀.right,
      by rw [hF0]; exact B₀.ψ0, B₀.φ0.trans hF0.symm⟩
  have hPower:∀z∈ball (0:ℂ) 1,B.ψ (F (A.φ z))=(1:ℂ)*z^d:=by
    intro z hz
    have hR' : (R:ℂ)≠0:=ofReal_ne_zero.mpr hR.ne'
    simp only[B,B₀,A,affineDisk,F,criticalIter,add_zero,add_sub_cancel_right,
      ofReal_pow,mul_pow,one_mul]
    field_simp
  have hK:IsCompact K:=isCompact_filledJuliaSet hd a
  have hChar:∀z:ℂ,z∈K↔∀j:ℕ,F^[j] z∈U:=by
    intro z
    constructor
    · intro hz j
      have hG:greenPotential d a z=0:=(mem_filledJuliaSet_iff_green hd).1 hz
      have hj:greenPotential d a (F^[j] z)=0:=by
        rw[greenPotential_iterate d hd a z j,hG,mul_zero]
      have hjK: F^[j] z∈K:=(mem_filledJuliaSet_iff_green hd).2 hj
      have hN:=mem_closedBall_zero_iff.1 (filledJuliaSet_subset_closedBall hd a hjK)
      exact mem_ball_zero_iff.2 (hN.trans_lt (by dsimp[R];linarith))
    · intro hz
      change Bornology.IsBounded (range fun j:ℕ=>F^[j] z)
      apply isBounded_iff_forall_norm_le.2
      refine ⟨R,?_⟩
      rintro _ ⟨j,rfl⟩
      exact (mem_ball_zero_iff.1 (hz j)).le
  have hForward:MapsTo F (frontier K) (frontier K):=by
    intro z hz
    rw[frontier,hK.isClosed.closure_eq] at hz ⊢
    refine ⟨?_,?_⟩
    · have he:=preimage_filledJuliaSet hd a
      change z∈F⁻¹'K
      rw[he];exact hz.1
    · intro he
      have hh: F^[1] z∈interior K:=by simpa using he
      exact hz.2 ((GeneralMultibrot.LittleCycleDensity.iterate_interior_iff hd a 1 z).1 hh)
  obtain ⟨hPost,hInt,hM⟩:=center_finite_interiority hd ha
  have hPostCl:IsClosed Post:=hPost.isClosed
  have hPostInt:Post⊆interior K:=by rintro _ ⟨j,rfl⟩;exact hInt j
  have hPO:∀j:ℕ,F^[j] 0∈Post:=by
    intro j
    exact ⟨j,rfl⟩
  exact actual_proper_hyperbolic_boundary_null hd hUV isOpen_ball hMap A B
    (by simp) hPower hK hChar hForward hPostCl hPostInt hPO

end GeneralMultibrot.ActualPrimitiveCenterJuliaNull
