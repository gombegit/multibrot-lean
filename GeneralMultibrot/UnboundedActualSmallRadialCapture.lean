/- Genuine end-to-end small-denominator parameter capture on the
actual final radial disk, starting from literal physical center seed.
All finite-depth rays, all true critical punctures, and each radial
step are actual. -/
module
public import GeneralMultibrot.UnboundedActualCaptureSmallPhysical
public import GeneralMultibrot.UnboundedActualCaptureRadialChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualCaptureSmallPhysical
open GeneralMultibrot.UnboundedActualCaptureRadialChain GeneralMultibrot.UnboundedMovingActualPi
open GeneralMultibrot.UnboundedActualRoundCapture GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedActualSmallRadialCapture
set_option maxHeartbeats 1800000

theorem actual_small_radial_capture {d p k N j₀:ℕ}{D:Set ℂ}{Ψ Z B:ℂ → ℂ}(A:Basic d p k N D Ψ Z B)
    {η:ℂ}(hη:‖η‖=1){δ a ε rs ρ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hηδ:δ≤‖η-1‖)
    (ha:0<a)(ha1:a≤1)(hε:0<ε)(hε1:ε≤1/2)(hεa:ε≤a*δ^2)
    (hrs:0<rs)(hrs1:rs≤1/2)(hρ:0<ρ)(hρrs:ρ≤rs/4)
    (hD:ball (0:ℂ) 1∪ball η ε⊆D)
    (hDef:∀μ∈Pi 1 a η δ∩D,a*δ^2/k≤1-(‖cycleMultiplier d (Ψ μ) (B μ) p‖^k)⁻¹)
    {E:ℝ}(hE1:1≤E)
    (hE:∀q:ℂ → ℂ,DifferentiableOn ℂ q (ball 0 1) → (∀s∈ball (0:ℂ) 1,q s≠0∧q s≠1) → 
      ∀a:ℝ,0<a → a≤1/3 → ‖q 0‖≤a^E → ∀s∈ball (0:ℂ) (1/2),‖q s‖<a)
    (θ:Bool → ℝ)(hθ:∀σ,phaseAngle (θ σ)^(d^(p*k))=phaseAngle (θ σ))
    (hSeed:∀r:ℝ,∀g:ℂ → ℂ,RoundAt d (Ψ 0) (B 0) (p*k) (p*k) r g (a*δ^2/(2*k)) → 
      Captures (criticalIter d (Ψ 0))^[p*k] (p*k) (B 0) (fun σ t=>A.Y θ σ t 0)
        (ball (B 0) ((a*δ^2/(8*k))^E*r)) j₀ g)
    (hBound:∀M:ℕ,(M:ℝ)≤1+8/ρ*Real.log (16/ε) → 
      j₀+(M+1)*⌈(E-1)*Real.log (1/(a*δ^2/(8*k)))/(a*δ^2/(2*k))⌉₊+
        ⌈40*Real.log (1/ε)/(a*δ^2/(2*k))⌉₊≤N):
    ∃J:ℕ,J≤N∧∃U:ℂ → Set ℂ,∃g:ℂ → ℂ → ℂ,
      ∀μ∈last η ε '' ball (0:ℂ) 1,
        (∀l:ℕ,1≤l → l≤N*(p*k) → criticalOrbit d (Ψ μ) l∉U μ)∧
        Captures (criticalIter d (Ψ μ))^[p*k] (p*k) (B μ) (fun σ t=>A.Y θ σ t μ) (U μ) J (g μ):=by
  obtain ⟨M,hM,hφ,hφD,hφne,hHalf,hTime,hLink,hZero,hLast⟩:=
    actual_radial_chain (m:=1) (by norm_num) hη ha hδ hδ1
      (fun u hu=>by rw [pow_one] at hu;rw [hu];exact hηδ)
      hε (by linarith) hεa hrs hrs1 hρ hρrs
  let φ:=step η rs ρ ε M
  let sEnd:=timeAt η rs ρ ε M
  let T:=Pi 1 a η δ∩D
  let v:=a*δ^2/(2*(k:ℝ))
  let x:=a*δ^2/(8*(k:ℝ))
  have hk: (2:ℝ)≤k:=by exact_mod_cast A.hk
  have hv:0<v:=by unfold v;positivity
  have hv1:v≤1/2:=by
    unfold v;rw [div_le_iff₀ (by positivity)]
    have hδ2:δ^2≤1:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hδ2 ha.le]
  have hx:0<x:=by unfold x;positivity
  have hxv:x≤v/4:=by unfold x v;ring_nf;exact le_rfl
  have hZero':φ 0 0=0:=by unfold φ;rw [hZero];simp
  have hLast':φ (M+1) 0=((1-ε/16:ℝ):ℂ)*η:=by unfold φ;rw [hLast];simp [lastWide]
  have hDef':∀μ∈T,‖deriv (criticalIter d (Ψ μ))^[p*k] (B μ)‖⁻¹≤1-2*v:=by
    intro μ hμ
    have h:=hDef μ hμ
    rw [deriv_iterate_eq_cycleMultiplier,cycleMultiplier_multiple (A.BP μ hμ.2).periodic k,norm_pow]
    unfold v
    rw [show 2*(a*δ^2/(2*(k:ℝ)))=a*δ^2/(k:ℝ) by
      field_simp [show (k:ℝ)≠0 by linarith]]
    linarith only [h]
  obtain ⟨r,r',g,hR,hCapture⟩:=actual_small_capture_from_basic A (T:=T) inter_subset_right (φ:=φ) (sEnd:=sEnd)
    (fun i=>(hφ i).differentiableOn) (fun i s hs=>hD (hφD i s hs))
    (fun i s hs=>⟨hHalf i s hs,hD (hφD i s (ball_subset_ball (by norm_num) hs))⟩)
    hTime hLink hZero' hη hε hε1 hLast' hv hv1 hx hxv hE1 hE hDef' θ hθ
  let J:=j₀+(M+1)*⌈(E-1)*Real.log (1/x)/v⌉₊+⌈40*Real.log (1/ε)/v⌉₊
  have hJN:J≤N:=hBound M hM
  have hFinal:=hCapture j₀ J (hSeed (r 0) (g 0) hR) rfl hJN
  refine ⟨J,hJN,fun μ=>ball (B μ) (x*r' μ),g,?_⟩
  rintro μ ⟨t,ht,rfl⟩
  let s:ℂ:=t/2
  have hs:s∈ball (0:ℂ) (1/2):=by
    dsimp [s];rw [mem_ball_zero_iff,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
    linarith [mem_ball_zero_iff.1 ht]
  have he:φ (M+1) s=last η ε t:=by
    unfold φ
    rw [hLast,lastWide_eq]
    have he:2*s=t:=by dsimp [s];ring
    rw [he]
  simpa only [he] using hFinal s hs

end GeneralMultibrot.UnboundedActualSmallRadialCapture
