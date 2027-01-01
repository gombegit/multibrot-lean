/- Exact transport of all admissible positive high rays by the true
pulled-graph motion. The proof uses root uniqueness step by step;
no global identity of low ray labels and no assumption of simple
parameter transversality. -/
module
public import GeneralMultibrot.ActualMultiStarGraph
public import GeneralMultibrot.ActualParameterPulledMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.PrecriticalFreeProfiles GeneralMultibrot.PowerCovering GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualMultiStarGraph
namespace GeneralMultibrot.ActualMultiStarPulledHighRay
set_option maxHeartbeats 2000000

theorem actual_multi_pulled_motion_high_ray {d q N:ℕ}(hd:2 ≤ d)
    {U:Set ℂ}(hUc:IsPreconnected U){a:ℂ}(ha:a∈U)
    {A:Set ℂ}{R:ℝ}(hR:0 < R){Y:ℂ→ℂ→ℂ}
    (D:DiskCoordinates U a)(M:Motion)
    (hComm:∀z∈multiPulledGraph hd A q R Y a N,∀c∈U,
      criticalIter d c (M.H (D.ψ c) z)=M.H (D.ψ c) (criticalIter d a z))
    (hHigh:∀u:ℂ,‖u‖=1→∀t:ℝ,R ≤ t→∀c∈U,
      M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t):
    ∀j ≤ N,∀u:ℂ,‖u‖=1→∀t:ℝ,R≤(d:ℝ)^j*t→
      (∀c∈U,greenPotential d c 0 < t)→∀c∈U,
      M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=globalChart d hd
  have hd0:0 < d:=by omega
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1 ≤ d by omega)
  intro j
  induction j with
  | zero =>
    intro hj u hu t ht hG c hc
    apply hHigh u hu t _ c hc
    simpa using ht
  | succ j ih =>
    intro hj u hu t ht hG c hc
    let w:=DynamicalRays.rayPt χ a u t
    have ht0:0 < t:=(greenPotential_nonneg d hd a 0).trans_lt (hG a ha)
    have hScale:R≤(d:ℝ)^j*((d:ℝ)*t):=by
      convert ht using 1
      rw [pow_succ];ring
    have hG':∀c∈U,greenPotential d c 0<(d:ℝ)*t:=fun c hc=>
      (hG c hc).trans_le (le_mul_of_one_le_left ht0.le hdR)
    have hu':‖u^d‖=1:=by simp [norm_pow,hu]
    have hTop:w∈multiPulledGraph hd A q R Y a N:=by
      change ((criticalIter d a)^[N] w)∈multiInitialGraph hd A q R Y a
      left
      change R ≤ greenPotential d a ((criticalIter d a)^[N] w)
      rw [greenPotential_iterate d hd,show greenPotential d a w=t from ray_green_any C hu (hG a ha)]
      exact ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hdR hj) ht0.le)
    let X:ℂ→ℂ:=fun c=>M.H (D.ψ c) w
    let Z:ℂ→ℂ:=fun c=>DynamicalRays.rayPt χ c u t
    have hX:ContinuousOn X U:=((M.hol w).comp D.ψd D.ψb.mapsTo).continuousOn
    have hZ:ContinuousOn Z U:=by
      apply C.chi_cont.comp (by fun_prop)
      intro c hc
      exact target_any hu (hG c hc)
    have hNe:∀c∈U,Z c≠0:=by
      intro c hc he
      have h:=ray_green_any C hu (hG c hc)
      change greenPotential d c (Z c)=t at h
      rw [he] at h
      exact (lt_irrefl _ (h ▸ hG c hc))
    have hPow:∀c∈U,(X c)^d=(Z c)^d:=by
      intro c hc
      have h₁:=map_ray_any hd C hu (hG a ha)
      change criticalIter d a w=DynamicalRays.rayPt χ a (u^d) ((d:ℝ)*t) at h₁
      have h₂:=map_ray_any hd C hu (hG c hc)
      change criticalIter d c (Z c)=DynamicalRays.rayPt χ c (u^d) ((d:ℝ)*t) at h₂
      have h₃:=ih (by omega:j ≤ N) (u^d) hu' ((d:ℝ)*t) hScale hG' c hc
      change M.H (D.ψ c) (DynamicalRays.rayPt χ a (u^d) ((d:ℝ)*t))=
        DynamicalRays.rayPt χ c (u^d) ((d:ℝ)*t) at h₃
      have h₄:criticalIter d c (X c)=criticalIter d c (Z c):=by
        change criticalIter d c (M.H (D.ψ c) w)=criticalIter d c (Z c)
        rw [hComm w hTop c hc,h₁,h₃,←h₂]
      exact add_right_cancel h₄
    have h0:X a=Z a:=by dsimp [X,Z,w];rw [D.ψ0,M.start]
    exact eq_of_npow_eq hd0 hUc hX hZ hPow hNe ha h0 hc

end GeneralMultibrot.ActualMultiStarPulledHighRay
