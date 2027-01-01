/- Uniform true ORIGINAL connected primitive Taylor frames.
The SAME identity-corrected measured diagram fixes source and
target ring heights and genuine nested collar. Therefore the
normalized Riemann frame has uniform nondegenerate derivatives,
unit power phase, compact source-in-target coordinate cutoff,
and compact filled-core coordinate cutoff. The actual source
and target return domains remain phase-safe and lie in ball 8.
These are the frame normal-family inputs for the initial class
atlas, including the actual defining center Z=0. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformOriginalPhaseSafeLinkedHeight
public import GeneralMultibrot.ActualPrimitiveUniformFrameScale
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveUniformOriginalPhaseSafeLinkedHeight
open GeneralMultibrot.ActualPrimitiveUniformFrameScale
open GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.ActualPrimitiveReturnScale
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualPrimitiveOriginalUniformTaylorRingsLinkedHeight
set_option maxHeartbeats 3500000

def cutoff(m:ℝ):ℝ:=1-Real.exp (-(2*Real.pi*(m⁻¹+1)+1))
theorem actual_cutoff_bounds {m:ℝ}(hm:0<m):0<cutoff m∧cutoff m<1:=by
  dsimp[cutoff]
  have hneg:-(2*Real.pi*(m⁻¹+1)+1)<0:=neg_lt_zero.mpr (by positivity [Real.pi_pos,inv_pos.mpr hm])
  exact ⟨sub_pos.2 (Real.exp_lt_one_iff.2 hneg),by linarith [Real.exp_pos (-(2*Real.pi*(m⁻¹+1)+1))]⟩

private theorem actual_ring_height_cast {U K K':Set ℂ}(h:K=K')(A:RingCoordinates U K):
    (h ▸ A : RingCoordinates U K').h=A.h:=by cases h;rfl

theorem actual_uniform_original_Taylor_frames_with_linked_rings {d:ℕ}(hd:2≤d):
    ∃s B C ρ r:ℝ,0<s∧1≤B∧0<C∧0<ρ∧ρ<1∧0<r∧r<1∧
    ∀{n:ℕ}(hp:2≤n+1){c a σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
    (R:MarkedReturnData d (n+1) c)
    (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L))
    (hLink:∀W:Set ℂ,IsOpen W→littleFill R.L⊆W→Linked d (n+1) c W a)
    (hDis:∀i:ℕ,i<n+1→∀j:ℕ,j<n+1→i≠j→Disjoint
      (closure (CenterPrimitiveHull.U d a i)) (closure (CenterPrimitiveHull.U d a j))),
    ∃R':MarkedReturnData d (n+1) c,∃D₁:DiskCoordinates R'.L.U 0,
    ∃D₂:DiskCoordinates R'.L.V ((criticalIter d c)^[n+1] 0),∃ω:ℂ,
    ∃A₀:RingCoordinates R'.L.U (littleFill R'.L),
    ∃A₁:RingCoordinates R'.L.V (littleFill R'.L),
    ∃A₂:RingCoordinates R'.L.V (closure R'.L.U),
      A₀.h=s/(d:ℝ)∧A₁.h=s∧s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))≤A₂.h∧
      littleFill R'.L=littleFill R.L∧R'.L.V⊆ball (0:ℂ) 8∧
      (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
      ‖ω‖=1∧
      let α:=(scalePolynomial d n σ).eval c
      let f:ℂ→ℂ:=fun z=>α*D₁.φ z
      let g:ℂ→ℂ:=fun z=>α*D₂.φ z
      α≠0∧DifferentiableOn ℂ f (ball 0 1)∧InjOn f (ball 0 1)∧f 0=0∧
      B⁻¹≤‖deriv f 0‖∧‖deriv f 0‖≤B∧
      DifferentiableOn ℂ g (ball 0 1)∧InjOn g (ball 0 1)∧
      ‖g 0‖≤C*B∧(B⁻¹)^d≤‖deriv g 0‖∧‖deriv g 0‖≤B^d∧
      (deriv f 0)^d=ω*deriv g 0∧
      f ''ball 0 1=(fun z:ℂ=>α*z) ''R'.L.U∧
      g ''ball 0 1=(fun z:ℂ=>α*z) ''R'.L.V∧
      f ''ball 0 1⊆g ''closedBall 0 ρ∧
      ((fun z:ℂ=>α*z) ''littleFill R.L)⊆f ''closedBall 0 r∧
      (∀w∈ball (0:ℂ) 1,α*(criticalIter d c)^[n+1] (f w/α)=g (ω*w^d)):=by
  obtain ⟨s,hs,hSafe⟩:=actual_uniform_original_phase_safe_from_linked_height hd
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let m:=s/(d:ℝ)
  have hm:0<m:=div_pos hs hdR
  have hms:m≤s:=div_le_self hs.le (by exact_mod_cast (show 1≤d by omega))
  let m':=s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))
  have hm':0<m':=by
    dsimp [m']
    have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    exact div_pos (mul_pos (mul_pos hs (sub_pos.2 hd1)) (Real.exp_pos _)) (by positivity)
  let r:=cutoff m
  let ρ:=cutoff m'
  obtain ⟨hr,hr1⟩:=actual_cutoff_bounds hm
  obtain ⟨hρ,hρ1⟩:=actual_cutoff_bounds hm'
  obtain ⟨B,C,hB,hC,hScale⟩:=actual_uniform_scaled_return_frame hd hm hms
  refine ⟨s,B,C,ρ,r,hs,hB,hC,hρ,hρ1,hr,hr1,?_⟩
  intro n hp c a σ hσ hc R hSep hLink hDis
  obtain ⟨R',hFill,hUJ,hVJ,hBound,hPhase,A₀,hA₀,A₁,hA₁,A₂,hA₂⟩:=hSafe hp hc R hSep hLink hDis
  obtain ⟨hK,hKc,hKf,hKn⟩:=actual_little_fill_geometry hd (by omega) R.L R.component R.bounded R.full R.skip R.zero
  have hKc':IsPreconnected (littleFill R'.L):=hFill.symm ▸ hKc
  let C₁:RingCoordinates R'.L.U (littleFill R'.L):=hFill.symm ▸ A₀
  let C₂:RingCoordinates R'.L.V (littleFill R'.L):=hFill.symm ▸ A₁
  have hC₁:C₁.h=m:=(actual_ring_height_cast hFill.symm A₀).trans hA₀
  have hC₂:C₂.h=s:=(actual_ring_height_cast hFill.symm A₁).trans hA₁
  obtain ⟨D₁,D₂,ω,hω,hPower,hfL,hfH,hgL,hgH,hCrit⟩:=
    hScale hσ R' hKc' C₁ C₂ (hC₁.ge) (hC₁.trans_le hms) (hms.trans hC₂.ge) hC₂.le
  let α:=(scalePolynomial d n σ).eval c
  let f:ℂ→ℂ:=fun z=>α*D₁.φ z
  let g:ℂ→ℂ:=fun z=>α*D₂.φ z
  have hα:α≠0:=by
    intro he
    change B⁻¹≤‖α‖*‖deriv D₁.φ 0‖ at hfL
    rw[he,norm_zero,zero_mul] at hfL
    exact not_le_of_gt (inv_pos.mpr (zero_lt_one.trans_le hB)) hfL
  have hfd:DifferentiableOn ℂ f (ball 0 1):=D₁.φd.const_mul α
  have hgd:DifferentiableOn ℂ g (ball 0 1):=D₂.φd.const_mul α
  have hfi:InjOn f (ball 0 1):=fun x hx y hy he=>D₁.φb.injOn hx hy (mul_left_cancel₀ hα he)
  have hgi:InjOn g (ball 0 1):=fun x hx y hy he=>D₂.φb.injOn hx hy (mul_left_cancel₀ hα he)
  have hfD:deriv f 0=α*deriv D₁.φ 0:=((D₁.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv
  have hgD:deriv g 0=α*deriv D₂.φ 0:=((D₂.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.const_mul α).deriv
  have hfI:f ''ball 0 1=(fun z:ℂ=>α*z) ''R'.L.U:=by
    change ((fun z:ℂ=>α*z)∘D₁.φ) ''ball 0 1=_
    rw[image_comp,D₁.φb.image_eq]
  have hgI:g ''ball 0 1=(fun z:ℂ=>α*z) ''R'.L.V:=by
    change ((fun z:ℂ=>α*z)∘D₂.φ) ''ball 0 1=_
    rw[image_comp,D₂.φb.image_eq]
  have hKU:littleFill R.L⊆R'.L.U:=by rw[←hFill];exact littleFill_subset_U R'.L
  have hZK:((criticalIter d c)^[n+1]) 0∈littleFill R.L:=by rw[←hFill];exact littleFill_return_invariant R'.L R'.zero
  have hUconn:IsPreconnected (closure R'.L.U):=by rw[R'.component];exact isPreconnected_connectedComponentIn.closure
  have hUcap:∀z∈closure R'.L.U,‖D₂.ψ z‖≤ρ:=
    actual_disk_target_cutoff_from_ring_height R'.L.Vopen R'.bounded R'.L.compactClosure
      hUconn R'.L.closureIn (subset_closure (hKU hZK)) A₂ D₂ hm' hA₂
  have hKcap:∀z∈littleFill R.L,‖D₁.ψ z‖≤r:=
    actual_disk_target_cutoff_from_ring_height R'.L.Uopen (R'.L.compactClosure.isBounded.subset subset_closure)
      hK hKc hKU R.zero A₀ D₁ hm hA₀.ge
  have hJet:(deriv f 0)^d=ω*deriv g 0:=by
    rw[hfD,hgD,mul_pow]
    have he:=actual_return_chart_scale hd hσ R'.L D₁ D₂ hω hPower
    change α^(d-1)*(deriv D₁.φ 0)^d=ω*deriv D₂.φ 0 at he
    calc
      α^d*(deriv D₁.φ 0)^d=α*(α^(d-1)*(deriv D₁.φ 0)^d):=by
        rw[show α^d=α^(d-1)*α by rw[←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]];ring
      _=α*(ω*deriv D₂.φ 0):=congrArg (fun z:ℂ=>α*z) he
      _=_:=by ring
  refine ⟨R',D₁,D₂,ω,C₁,C₂,A₂,hC₁,hC₂,hA₂,hFill,hBound,hPhase,hω,hα,hfd,hfi,by simp[f,D₁.φ0],
    by rw[hfD,norm_mul];exact hfL,by rw[hfD,norm_mul];exact hfH,hgd,hgi,?_,
    by rw[hgD,norm_mul];exact hgL,by rw[hgD,norm_mul];exact hgH,hJet,hfI,hgI,?_,?_,?_⟩
  · change ‖α*D₂.φ 0‖≤C*B
    rw[D₂.φ0,←show ((normalizedCriticalPolynomial d n σ).eval c)=α*((criticalIter d c)^[n+1] 0) by
      rw[normalizedCriticalPolynomial_eval];rfl]
    exact hCrit
  · rw[hfI]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨D₂.ψ z,mem_closedBall_zero_iff.2 (hUcap z (subset_closure hz)),
      congrArg (fun w=>α*w) (D₂.left _ (R'.L.closureIn (subset_closure hz)))⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨D₁.ψ z,mem_closedBall_zero_iff.2 (hKcap z hz),
      congrArg (fun w=>α*w) (D₁.left _ (hKU hz))⟩
  · intro w hw
    change α*(criticalIter d c)^[n+1] (α*D₁.φ w/α)=α*D₂.φ (ω*w^d)
    rw[show α*D₁.φ w/α=D₁.φ w by field_simp[hα],←hPower w hw,D₂.left]
    exact R'.L.maps (D₁.φb.mapsTo hw)
end GeneralMultibrot.ActualPrimitiveOriginalUniformTaylorRingsLinkedHeight
