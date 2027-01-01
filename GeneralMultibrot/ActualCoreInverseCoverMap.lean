/- Genuine inverse of the return on a universal cover based at the
actual fixed anchor. The physical thick-core contraction becomes the
literal derivative contraction of this one globally defined marked
self-map of the disk. -/
module
public import GeneralMultibrot.ActualThickCoreIterateContraction
public import GeneralMultibrot.ActualThickCoreHyperbolicNear
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.ActualHyperbolicCoverArea
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

theorem actual_core_inverse_cover_map {d n:ℕ}(hd:2≤d)(c:ℂ)
    {S Core:Set ℂ}(hS:IsOpen S){P:ℂ→ℂ}(hP:Univ S P)
    {a:ℂ}(ha:a∈S)(hP0:P 0=a):
    let F:=((criticalIter d c)^[n])
    F a=a→F⁻¹'S⊆S →(∀z∈S,deriv F z=0→F z∉S) →
    ∀{k:ℝ},0≤k→(∀w∈Core,F w∈S→∀{Q:ℂ→ℂ},Univ S Q→Q 0=w→lam S w≤k*‖deriv F w‖*lam S (F w))→
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧
      G 0=0∧(∀z∈ball (0:ℂ) 1,F (P (G z))=P z)∧
      (∀z∈ball (0:ℂ) 1,P (G z)∈Core→
        ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2)):=by
  intro F hFix hInv hCrit k hk hCon
  let U:=F⁻¹'S
  have hFh:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c n
  have hU:IsOpen U:=hS.preimage hFh.continuous
  have haU:a∈U:=by change F a∈S;rw [hFix];exact ha
  have hProper:∀A:Set ℂ,IsCompact A→A⊆S→IsCompact (U∩F⁻¹'A):=by
    intro A hA hAS
    have he:U∩F⁻¹'A=F⁻¹'A:=inter_eq_right.2 (preimage_mono hAS)
    rw [he]
    exact isCompact_of_isClosed_isBounded (hA.isClosed.preimage hFh.continuous)
      (iterate_preimage_bounded hd c n hA.isBounded)
  have hQ:∀z∈U,deriv F z=0→F z∈(∅:Finset ℂ):=
    fun z hz he=>False.elim (hCrit z (hInv hz) he hz)
  have C:=actual_proper_iterate_regular_cover hd c hU hS hProper (∅:Finset ℂ) hQ
  have hCov:UnboundedCuspTheory.Cov F U S:=by
    change UnboundedCuspTheory.Cov F (U∩F⁻¹'(S\(↑(∅:Finset ℂ):Set ℂ))) (S\(↑(∅:Finset ℂ):Set ℂ)) at C
    simp only [Finset.coe_empty,sdiff_empty] at C
    have he:U∩F⁻¹'S=U:=by change U∩U=U;exact inter_self _
    rwa [he] at C
  obtain ⟨L,hLd,hLm,hLF,hL0⟩:=hCov.lift isOpen_ball (convex_ball (0:ℂ) 1)
    hP.diff hP.maps h00 haU (hFix.trans hP0.symm)
  have hLS:MapsTo L (ball 0 1) S:=hLm.mono_right hInv
  obtain ⟨G,hGd,hGm,hGL,hG0⟩:=hP.lift L hLd hLS 0 h00 0 h00 (hP0.trans hL0.symm)
  have hEq:∀z∈ball (0:ℂ) 1,F (P (G z))=P z:=by
    intro z hz
    rw [hGL z hz,hLF z hz]
  refine ⟨G,hGd,hGm,hG0,hEq,?_⟩
  intro z hz hzC
  have hzG:=hGm hz
  have hzS:F (P (G z))∈S:=hEq z hz ▸ hP.maps hz
  have hPu:UnboundedCuspTheory.Univ S P:=⟨hP.diff,hP.maps,hP.deriv_ne,hP.lift⟩
  let Q:=fun u=>P (UnboundedCuspTheory.mob (G z) u)
  have hQu:=UnboundedDiskMetric.univ_mob hPu (mem_ball_zero_iff.1 hzG)
  have hQc:Univ S Q:=⟨hQu.diff,hQu.maps,hQu.deriv_ne,hQu.lift⟩
  have hQ0:Q 0=P (G z):=by simp [Q,UnboundedCuspTheory.mob]
  have hC:=hCon _ hzC hzS hQc hQ0
  have hZd:HasDerivAt (fun z=>F (P (G z))) (deriv F (P (G z))*(deriv P (G z)*deriv G z)) z:=
    (hFh (P (G z))).hasDerivAt.comp z
      ((hP.diff.differentiableAt (isOpen_ball.mem_nhds hzG)).hasDerivAt.comp z
        ((hGd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt))
  have hD:=hZd.deriv
  have hEv:(fun u=>F (P (G u)))=ᶠ[𝓝 z]P:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hEq
  have hDE:deriv (fun z=>F (P (G z))) z=deriv P z:=hEv.deriv_eq
  rw [hDE] at hD
  have hDn:‖deriv P z‖=‖deriv F (P (G z))‖*(‖deriv P (G z)‖*‖deriv G z‖):=by rw [hD,norm_mul,norm_mul]
  have hLam₁:=hP.lam_mul hS hzG
  have hLam₂:=hP.lam_mul hS hz
  have hzN:=mem_ball_zero_iff.1 hz
  have hzGN:=mem_ball_zero_iff.1 hzG
  have hzPos:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
  have hzGPos:0<1-‖G z‖^2:=by nlinarith [norm_nonneg (G z)]
  have hMul:=mul_le_mul_of_nonneg_right hC (show 0≤‖deriv P (G z)‖*‖deriv G z‖ by positivity)
  have hAux: (lam S (P (G z))*‖deriv P (G z)‖)*‖deriv G z‖≤
      k*(lam S (P z)*‖deriv P z‖):=by
    rw [hEq z hz] at hMul
    calc
      _=lam S (P (G z))*(‖deriv P (G z)‖*‖deriv G z‖):=by ring
      _≤_:=hMul
      _=k*(lam S (P z)*‖deriv P z‖):=by rw [hDn];ring
  rw [hLam₁,hLam₂] at hAux
  have H:‖deriv G z‖/(1-‖G z‖^2)≤k/(1-‖z‖^2):=by
    have he:=div_le_div_of_nonneg_right hAux (show (0:ℝ)≤2 by norm_num)
    convert he using 1 <;> ring
  exact (div_le_div_iff₀ hzGPos hzPos).1 H

end GeneralMultibrot.ActualCircleEnergySeparation
