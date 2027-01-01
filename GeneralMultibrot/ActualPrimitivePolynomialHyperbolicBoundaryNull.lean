/- Hyperbolic Julia boundary null for the actual degree-d polynomial,
via the genuine affine round proper power model and the already
proved inverse-hole theorem. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicOrbitBoundaryInput
public import GeneralMultibrot.ActualPrimitiveHyperbolicInteriorAttraction
public import GeneralMultibrot.AttractingBasinKernelInterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveHyperbolicBoundaryNull
open GeneralMultibrot.ActualPrimitiveHyperbolicOrbitBoundaryInput
open GeneralMultibrot.LittleCycleDensity GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPeriodicParameterLanding
namespace GeneralMultibrot.ActualPrimitivePolynomialHyperbolicBoundaryNull
set_option maxHeartbeats 6000000

def affineDisk (a:ℂ){R:ℝ}(hR:0<R):DiskCoordinates (ball a R) a:=by
  have hR0:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  let φ:ℂ→ℂ:=fun z=>a+(R:ℂ)*z
  let ψ:ℂ→ℂ:=fun w=>(w-a)/(R:ℂ)
  have hM:MapsTo ψ (ball a R) (ball (0:ℂ) 1):=by
    intro w hw
    rw[mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_lt_one hR]
    exact mem_ball_iff_norm.1 hw
  have hM':MapsTo φ (ball (0:ℂ) 1) (ball a R):=by
    intro z hz
    rw[mem_ball_iff_norm,show φ z-a=(R:ℂ)*z from by dsimp[φ];ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz)
  have hL:∀w:ℂ,φ (ψ w)=w:=by intro w;dsimp[φ,ψ];field_simp;ring
  have hRight:∀z:ℂ,ψ (φ z)=z:=by intro z;dsimp[φ,ψ];field_simp;ring
  have hψb:BijOn ψ (ball a R) (ball (0:ℂ) 1):=
    ⟨hM,(fun x _ y _ he=>(hL x).symm.trans ((congrArg φ he).trans (hL y))),
      fun y hy=>⟨φ y,hM' hy,hRight y⟩⟩
  have hφb:BijOn φ (ball (0:ℂ) 1) (ball a R):=
    ⟨hM',(fun x _ y _ he=>(hRight x).symm.trans ((congrArg ψ he).trans (hRight y))),
      fun y hy=>⟨ψ y,hM hy,hL y⟩⟩
  exact ⟨ψ,φ,(by dsimp[ψ];fun_prop),(by dsimp[φ];fun_prop),hψb,hφb,
    fun _ _=>hL _,fun _ _=>hRight _,by simp[ψ],by simp[φ]⟩

/-- The actual compact closure of the postcritical orbit lies
inside the attracting filled interior. -/
theorem actual_attracting_postcritical_interior {d p:ℕ}(hd:2≤d){c a:ℂ}
    (hp:PeriodicPointOfPeriod d c a p)(hm:‖cycleMultiplier d c a p‖<1):
    closure (range (criticalOrbit d c))⊆interior (filledJuliaSet d c):=by
  let F:=criticalIter d c
  have ha:=attracting_point_interior_filled hd hp hm
  obtain ⟨j,hj⟩:=attracting_cycle_attracts_critical hd hp hm
  obtain ⟨s,hs,hsA⟩:=Metric.isOpen_iff.1 isOpen_interior a ha
  obtain ⟨n,hn⟩:=(hj.eventually_mem (ball_mem_nhds _ hs)).exists
  have h0:(0:ℂ)∈interior (filledJuliaSet d c):=
    (iterate_interior_iff hd c (p*n+j) 0).1 (hsA hn)
  have hInside(k:ℕ):criticalOrbit d c k∈interior (filledJuliaSet d c):=
    (iterate_interior_iff hd c k 0).2 h0
  let B₀:Set ℂ:=(fun k:Fin j=>criticalOrbit d c k.val) '' univ
  let A(i:Fin p):Set ℂ:=insert (F^[i.val] a)
    (range fun n:ℕ=>criticalOrbit d c (p*n+j+i.val))
  let B:=B₀∪⋃i:Fin p,A i
  have hB₀:B₀.Finite:=finite_univ.image _
  have hFc:Continuous F:=by simpa using (differentiable_iterate d c 1).continuous
  have hRes(i:Fin p):Tendsto (fun n:ℕ=>criticalOrbit d c (p*n+j+i.val))
      atTop (𝓝 (F^[i.val] a)):=by
    have hh: Tendsto (fun n:ℕ=>F^[i.val] (criticalOrbit d c (p*n+j)))
      atTop (𝓝 (F^[i.val] a)):=
      (hFc.iterate i.val).continuousAt.tendsto.comp hj
    apply hh.congr
    intro n
    change F^[i.val] (F^[p*n+j] 0)=F^[p*n+j+i.val] 0
    rw[←iterate_add_apply,add_comm i.val]
  have hBc:IsCompact B:=hB₀.isCompact.union
    (isCompact_iUnion fun i=>(hRes i).isCompact_insert_range)
  have hpost:range (criticalOrbit d c)⊆B:=by
    rintro z ⟨k,rfl⟩
    by_cases hk:k<j
    · exact Or.inl ⟨⟨k,hk⟩,mem_univ _,rfl⟩
    · let i:Fin p:=⟨(k-j)%p,Nat.mod_lt _ hp.1⟩
      have he:p*((k-j)/p)+j+i.val=k:=by
        dsimp[i]
        have hmod:=Nat.mod_add_div (k-j) p
        omega
      exact Or.inr (mem_iUnion.2 ⟨i,Or.inr ⟨(k-j)/p,congrArg (criticalOrbit d c) he⟩⟩)
  apply (closure_minimal hpost hBc.isClosed).trans
  intro z hz
  rcases hz with hz|hz
  · obtain ⟨i,_,rfl⟩:=hz
    exact hInside i.val
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    rcases hi with hi|hi
    · rw[hi]
      exact (iterate_interior_iff hd c i.val a).2 ha
    · obtain ⟨n,rfl⟩:=hi;exact hInside _

theorem actual_polynomial_hyperbolic_boundary_null {d p:ℕ}(hd:2≤d){c a:ℂ}
    (hp:PeriodicPointOfPeriod d c a p)(hm:‖cycleMultiplier d c a p‖<1):
    volume (frontier (filledJuliaSet d c))=0:=by
  let R:ℝ:=3+‖c‖
  have hR:0<R:=by dsimp[R];positivity
  have hR1:1≤R:=by dsimp[R];linarith[norm_nonneg c]
  have hRpow:R+‖c‖<R^d:=by
    have he:R^2≤R^d:=pow_le_pow_right₀ hR1 hd
    dsimp[R] at *
    nlinarith [sq_nonneg ‖c‖]
  let U:=ball (0:ℂ) R
  let F:=criticalIter d c
  let V:=ball (F 0) (R^d)
  have hF0:F 0=c:=by simp[F,criticalIter,zero_pow (by omega:d≠0)]
  let K:=filledJuliaSet d c
  let Post:=closure (range (criticalOrbit d c))
  have hUV:U⊆V:=by
    intro z hz
    rw [show V = ball (F 0) (R^d) from rfl, mem_ball_iff_norm]
    rw[hF0]
    exact (norm_sub_le z c).trans_lt
      ((add_lt_add_left (mem_ball_zero_iff.1 hz) ‖c‖).trans hRpow)
  have hMap:MapsTo F U V:=by
    intro z hz
    rw [show V = ball (F 0) (R^d) from rfl, mem_ball_iff_norm]
    rw[hF0]
    change ‖z^d+c-c‖<R^d
    rw[add_sub_cancel_right,norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hz) (norm_nonneg _) (by omega)
  have hChar:∀z:ℂ,z∈K↔∀j:ℕ,F^[j] z∈U:=by
    intro z
    constructor
    · intro hz j
      apply mem_ball_zero_iff.2
      exact (iterate_filled_norm_bound d hd hz j).trans_lt (by dsimp[R];linarith)
    · intro hz
      change IsBounded (range fun j:ℕ=>F^[j] z)
      apply isBounded_iff_forall_norm_le.2
      refine ⟨R,?_⟩
      rintro x ⟨j,rfl⟩;exact (mem_ball_zero_iff.1 (hz j)).le
  have hK:IsCompact K:=isCompact_filledJuliaSet hd c
  have hF:Continuous F:=by simpa using (differentiable_iterate d c 1).continuous
  have hForward:=actual_orbit_fill_frontier_invariant hK.isClosed isOpen_ball hF.continuousOn hChar
  let A:=affineDisk (0:ℂ) hR
  let B:DiskCoordinates V (F 0):=affineDisk (F 0) (pow_pos hR _)
  have hPower:∀z∈ball (0:ℂ) 1,B.ψ (F (A.φ z))=(1:ℂ)*z^d:=by
    intro z hz
    change (F (0+(R:ℂ)*z)-F 0)/((R^d:ℝ):ℂ)=1*z^d
    rw[hF0,zero_add]
    change (((R:ℂ)*z)^d+c-c)/((R^d:ℝ):ℂ)=1*z^d
    rw[add_sub_cancel_right,one_mul,mul_pow,Complex.ofReal_pow]
    field_simp
  exact actual_proper_hyperbolic_boundary_null hd hUV isOpen_ball hMap A B
    (by simp:‖(1:ℂ)‖=1) hPower hK hChar hForward isClosed_closure
    (actual_attracting_postcritical_interior hd hp hm)
    (fun j=>subset_closure (mem_range_self j))
end GeneralMultibrot.ActualPrimitivePolynomialHyperbolicBoundaryNull
