/- Actual high-ray sample intersection count. A physical inverse ray in the
nonreturn critical-value branch is determined by injectivity of the true
return, and therefore determines at most one exterior parameter. -/
module
public import GeneralMultibrot.ActualParameterHighTransversality
public import GeneralMultibrot.ActualParameterTransportPieces
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualParameterDiagonalCount
open GeneralMultibrot.ActualParameterTransportPieces GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualParameterHighTransversality GeneralMultibrot.ActualMovingZeroCount
open GeneralMultibrot.ActualParameterPulledHighRay GeneralMultibrot.ActualParameterPulledMotion
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.Slod GeneralMultibrot.UnbrokenPeriodicProfile
namespace GeneralMultibrot.ActualParameterHighSample
set_option maxHeartbeats 2000000

/-- Exact angle and potential at the critical value under a true high
ray encounter. All roots have the same radius in the parameter chart. -/
theorem actual_high_encounter {d k:ℕ}(hd:2≤d){c u:ℂ}(hu:‖u‖=1){t:ℝ}
    (ht:greenPotential d c 0<t)
    (hEq:((criticalIter d c)^[k]) c=rayPt (fun p=>globalChi d hd p.1 p.2) c u t):
    let S:=t/(d:ℝ)^k
    let v:=parameterPhi d hd c/(Real.exp S:ℂ)
    c∉multibrotSet d ∧ greenPotential d c 0<S ∧ ‖v‖=1 ∧ v^(d^k)=u ∧
      rayPt (fun p=>globalChi d hd p.1 p.2) c v S=c:=by
  intro S v
  let C:=globalChart d hd
  have hPow:0<(d:ℝ)^k:=by positivity
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have ht0:0<t:=(greenPotential_nonneg d hd c 0).trans_lt ht
  have hS:0<S:=div_pos ht0 hPow
  have hScale:(d:ℝ)^k*S=t:=by dsimp[S];field_simp
  have hGc:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
  have hG:=ray_green_any C hu ht
  rw [←hEq,greenPotential_iterate d hd] at hG
  have hPot:greenPotential d c c=S:=by dsimp[S];apply (eq_div_iff hPow.ne').2;simpa [mul_comm] using hG
  have hG0:0<greenPotential d c 0:=by
    by_contra! h
    rw [hGc] at hPot
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity:(0:ℝ)≤d) h)) (hPot.symm ▸ hS)
  have hc:c∉multibrotSet d:=fun h=>by rw [greenPotential_zero_of_mem hd h] at hG0;linarith
  have hLow:greenPotential d c 0<S:=by
    rw [←hPot,hGc]
    simpa only [one_mul] using (mul_lt_mul_of_pos_right hdR hG0)
  have hNorm:‖parameterPhi d hd c‖=Real.exp S:=by rw [norm_parameterPhi d hd hc,←hGc,hPot]
  have hExp:(Real.exp S:ℂ)≠0:=Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hv:‖v‖=1:=by dsimp[v];rw [norm_div,hNorm,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_self (Real.exp_pos _).ne']
  have hPar:(Real.exp S:ℂ)*v=parameterPhi d hd c:=by dsimp[v];field_simp
  have hRay:rayPt (fun p=>globalChi d hd p.1 p.2) c v S=c:=by
    unfold DynamicalRays.rayPt;rw [hPar];exact C.chi_phi _ (diagonal_mem_dynamicalDomain hd hc)
  have hP:=globalPhi_iterate d hd (diagonal_mem_dynamicalDomain hd hc) k
  rw [hEq,ray_phi_any C hu ht] at hP
  change (Real.exp t:ℂ)*u=parameterPhi d hd c^(d^k) at hP
  rw [←hPar,mul_pow,←Complex.ofReal_pow,←Real.exp_nat_mul,show (↑(d^k:ℕ):ℝ)*S=t by push_cast;exact hScale] at hP
  exact ⟨hc,hLow,hv,(mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne') hP).symm,hRay⟩

/-- One actual high sample has at most one zero, necessarily simple.
The transport and injectivity inputs are genuine already-verified
motions of the actual pieces and actual nonreturn inverse branch. -/
theorem actual_high_sample_one {d k:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {U V W: Set ℂ}(hU:IsOpen U)(hVU:V⊆U)(D:DiskCoordinates U a)(M:Motion)
    (D':DiskCoordinates V a)(M':Motion){u:ℂ}(hu:‖u‖=1){t:ℝ}(ht:0<t)
    (hHigh:∀c∈U,greenPotential d c 0<t)
    (hMove:∀c∈U,M.H (D.ψ c) (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) c u t)
    (hLowMove:∀v:ℂ,‖v‖=1→∀c∈V,
      M'.H (D'.ψ c) (rayPt (fun p=>globalChi d hd p.1 p.2) a v (t/(d:ℝ)^k))=
      rayPt (fun p=>globalChi d hd p.1 p.2) c v (t/(d:ℝ)^k))
    (hVal:MapsTo (transportValue (d:=d) D' M' 0) V W)
    (hInj:InjOn ((criticalIter d a)^[k]) W):
    One (diagonal D M (fun c=>((criticalIter d c)^[k]) c)
      (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)) V:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let x:=rayPt χ a u t
  let P:=fun c:ℂ=>((criticalIter d c)^[k]) c
  let Z:=fun c:ℂ=>M.H (D.ψ c) x
  let S:=t/(d:ℝ)^k
  let v:=fun c:ℂ=>parameterPhi d hd c/(Real.exp S:ℂ)
  have hS:0<S:=by dsimp[S];positivity
  have hSa:greenPotential d a 0<S:=by rw [greenPotential_zero_of_mem hd ha];exact hS
  have hD:∀c∈V,diagonal D M P x c=0→
      c∉multibrotSet d ∧ ‖v c‖=1 ∧ rayPt χ a (v c) S∈W ∧
        ((criticalIter d a)^[k]) (rayPt χ a (v c) S)=x:=by
    intro c hc hz
    have hEq:P c=Z c:=sub_eq_zero.1 hz
    have hEq':P c=rayPt χ c u t:=hEq.trans (hMove c (hVU hc))
    obtain ⟨hext,hDom,hv,hvu,hRay⟩:=actual_high_encounter (k:=k) hd hu (hHigh c (hVU hc)) hEq'
    have hMov:M'.H (D'.ψ c) (rayPt χ a (v c) S)=c:=by rw [hLowMove (v c) hv c hc];exact hRay
    have hW:=hVal hc
    change (M'.H (D'.ψ c)).symm c∈W at hW
    have hInv:(M'.H (D'.ψ c)).symm c=rayPt χ a (v c) S:=
      (M'.H (D'.ψ c)).symm_apply_eq.mpr hMov.symm
    rw [hInv] at hW
    have hIter:=map_iterate_ray_any hd (globalChart d hd) hv hSa k
    change ((criticalIter d a)^[k]) (rayPt χ a (v c) S)=rayPt χ a ((v c)^(d^k)) ((d:ℝ)^k*S) at hIter
    rw [hvu,show (d:ℝ)^k*S=t by dsimp[S];field_simp] at hIter
    exact ⟨hext,hv,hW,hIter⟩
  refine ⟨?_,?_⟩
  · intro c hc c' hc' hz hz'
    obtain ⟨he,hv,hW,hRet⟩:=hD c hc hz
    obtain ⟨he',hv',hW',hRet'⟩:=hD c' hc' hz'
    have hRay:=hInj hW hW' (hRet.trans hRet'.symm)
    have hV: v c=v c':=by
      have hh:=congrArg (globalPhi d hd a) hRay
      rw [ray_phi_any (globalChart d hd) hv hSa,ray_phi_any (globalChart d hd) hv' hSa] at hh
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos S).ne') hh
    apply (actual_parameter_chart_bij_and_connected d hd).1.injOn he he'
    exact (div_left_inj₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos S).ne')).1 hV
  · intro c hc hz
    have hZ:DifferentiableAt ℂ Z c:=((M.hol x).comp D.ψd D.ψb.mapsTo).differentiableAt (hU.mem_nhds (hVU hc))
    have hUevent:∀ᶠ c' in 𝓝 c,c'∈U:=hU.mem_nhds (hVU hc)
    have hEv:∀ᶠ c' in 𝓝 c,greenPotential d c' 0<t ∧ Z c'=rayPt χ c' u t:=
      hUevent.mono fun c' hc'=>⟨hHigh c' hc',hMove c' hc'⟩
    exact actual_high_ray_diagonal_simple hd hu (hHigh c (hVU hc)) hZ hEv (sub_eq_zero.1 hz)

end GeneralMultibrot.ActualParameterHighSample
