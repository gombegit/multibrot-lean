/- Fixed nested radial caps of the genuine recovered model frame.
The source cap is chosen with a positive buffer OUTSIDE the target
preimage radius, and the inner cap contains the entire model core.
The degree-d exact power law supplies the two different strict
inclusions. No MLC or global pseudo-map straightening. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakFixedTrap
public import GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
public import GeneralMultibrot.ActualPrimitiveRecoveryAnalyticSubdisk
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
open GeneralMultibrot.ActualPrimitiveRecoveryAnalyticSubdisk
namespace GeneralMultibrot.ActualPrimitiveWeakFrameTrap
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- All three caps are literal analytic Jordan disks of the same
recovered frame. H contains the model core; W and closure W lie
strictly within Q; g(closure H)⊂Q but g(frontier W) misses closure Q. -/
theorem actual_recovered_frame_fixed_traps {d:ℕ}(hd:0<d){g:ℂ→ℂ}
    (L:RecoveryFrame d g){K:Set ℂ}(hK:IsCompact K)(hKU:K⊆L.U)
    (hK0:0∈K)(hKg:g 0∈K):
    ∃Q W H:Set ℂ,
      IsOpen Q∧IsCompact (closure Q)∧IsJordanCurve (frontier Q)∧
      IsOpen W∧IsCompact (closure W)∧closure W⊆L.U∧closure W⊆Q∧
      IsOpen H∧IsPreconnected H∧IsCompact (closure H)∧closure H⊆W∧
      K⊆H∧0∈H∧g 0∈H∧MapsTo g (closure H) Q∧
      MapsTo g (frontier W) (closure Q)ᶜ:=by
  let C₁:=L.source
  let C₂:=L.target
  obtain ⟨x,hx,hmax⟩:=L.compact.exists_isMaxOn ⟨0,subset_closure (hKU hK0)⟩
    (C₂.ψd.continuousOn.norm.mono L.strict)
  obtain ⟨y,hy,hymax⟩:=hK.exists_isMaxOn ⟨0,hK0⟩
    (C₁.ψd.continuousOn.norm.mono hKU)
  have hx1:‖C₂.ψ x‖<1:=mem_ball_zero_iff.1 (C₂.ψb.mapsTo (L.strict hx))
  have hy1:‖C₁.ψ y‖<1:=mem_ball_zero_iff.1 (C₁.ψb.mapsTo (hKU hy))
  have hPowC:Continuous (fun t:ℝ=>t^d):=by fun_prop
  have hNear:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),‖C₂.ψ x‖<r^d:=
    (hPowC.continuousAt.eventually (Ioi_mem_nhds (show ‖C₂.ψ x‖<(1:ℝ)^d by simpa using hx1))).filter_mono nhdsWithin_le_nhds
  have hRad:∀ᶠ r:ℝ in 𝓝[<] (1:ℝ),r∈Ioo ‖C₁.ψ y‖ 1:=Ioo_mem_nhdsLT hy1
  obtain ⟨r,hr,hrP⟩:=(hRad.and hNear).exists
  have hr0:0<r:=(norm_nonneg _).trans_lt hr.1
  obtain ⟨t,hty,htr⟩:=exists_between hr.1
  obtain ⟨u,hru,hu1⟩:=exists_between hr.2
  have ht:t∈Ioo (0:ℝ) 1:=⟨(norm_nonneg _).trans_lt hty,htr.trans hr.2⟩
  have hu:u∈Ioo (0:ℝ) 1:=⟨hr0.trans hru,hu1⟩
  have hrD:r^d∈Ioo (0:ℝ) 1:=⟨pow_pos hr0 _,pow_lt_one₀ hr0.le hr.2 hd.ne'⟩
  let H:=C₁.φ ''ball (0:ℂ) t
  let W:=C₁.φ ''ball (0:ℂ) u
  let Q:=C₂.φ ''ball (0:ℂ) (r^d)
  obtain ⟨hHo,hHco,hHc,hHcl,hHU,hHfr,hHJ,hHd⟩:=actual_recovery_analytic_subdisk C₁ ht
  obtain ⟨hWo,hWco,hWc,hWcl,hWU,hWfr,hWJ,hWd⟩:=actual_recovery_analytic_subdisk C₁ hu
  obtain ⟨hQo,hQco,hQc,hQcl,hQV,hQfr,hQJ,hQd⟩:=actual_recovery_analytic_subdisk C₂ hrD
  have hLV:closure L.U⊆Q:=by
    intro z hz
    exact ⟨C₂.ψ z,mem_ball_zero_iff.2 ((hmax hz).trans_lt hrP),C₂.left _ (L.strict hz)⟩
  have hWQ:closure W⊆Q:=hWU.trans (subset_closure.trans hLV)
  have hHW:closure H⊆W:=by
    change closure (C₁.φ ''ball (0:ℂ) t)⊆C₁.φ ''ball 0 u
    rw[hHcl]
    exact image_mono (closedBall_subset_ball (htr.trans hru))
  have hKH:K⊆H:=by
    intro z hz
    exact ⟨C₁.ψ z,mem_ball_zero_iff.2 ((hymax hz).trans_lt hty),C₁.left _ (hKU hz)⟩
  have hMapH:MapsTo g (closure H) Q:=by
    intro z hz
    rw[hHcl] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwD:w∈ball (0:ℂ) 1:=closedBall_subset_ball ht.2 hw
    rw[L.power w hwD]
    refine ⟨L.ω*w^d,mem_ball_zero_iff.2 ?_,rfl⟩
    rw[norm_mul,L.phase,one_mul,norm_pow]
    calc ‖w‖^d≤t^d:=pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw) _
      _<r^d:=pow_lt_pow_left₀ htr ht.1.le hd.ne'
  have hMapW:MapsTo g (frontier W) (closure Q)ᶜ:=by
    intro z hz
    rw[hWfr] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwu:‖w‖=u:=mem_sphere_zero_iff_norm.1 hw
    have hwD:w∈ball (0:ℂ) 1:=by rw[mem_ball_zero_iff,hwu];exact hu.2
    rw[L.power w hwD]
    intro hBad
    rw[hQcl] at hBad
    obtain ⟨v,hv,he⟩:=hBad
    have hvD:v∈ball (0:ℂ) 1:=closedBall_subset_ball hrD.2 hv
    have hωD:L.ω*w^d∈ball (0:ℂ) 1:=by
      rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,norm_pow,hwu]
      exact pow_lt_one₀ hu.1.le hu.2 hd.ne'
    have hvw:v=L.ω*w^d:=C₂.φb.injOn hvD hωD he
    have hh:=mem_closedBall_zero_iff.1 hv
    rw[hvw,norm_mul,L.phase,one_mul,norm_pow,hwu] at hh
    exact (not_lt_of_ge hh) (pow_lt_pow_left₀ hru hr0.le hd.ne')
  exact ⟨Q,W,H,hQo,hQc,hQJ,hWo,hWc,hWU,hWQ,hHo,hHco,hHc,
    hHW,hKH,hKH hK0,hKH hKg,hMapH,hMapW⟩

/-- Pointwise distance margin on compact model boundary and bridge
implies their strict conditions at the weak chart closed ball. -/
theorem actual_fixed_trap_robust {g G:ℂ→ℂ}{Q W H:Set ℂ}
    (hQ:IsOpen Q)(hW:IsOpen W)(hH:IsOpen H)
    (hWc:IsCompact (closure W))(hHc:IsCompact (closure H))
    (hHW:closure H⊆W)(h0:(0:ℂ)∈H)(hg0:g 0∈H)
    (hg:ContinuousOn g (closure W))(hMap:MapsTo g (closure H) Q)
    (hFr:MapsTo g (frontier W) (closure Q)ᶜ):
    ∃ε>0,∀G:ℂ→ℂ,(∀z∈closure W,dist (G z) (g z)≤ε)→
      G 0∈H∧MapsTo G H Q∧∀z∈frontier W,G z∉Q:=by
  have hHsub:closure H⊆closure W:=hHW.trans subset_closure
  have hImgH:IsCompact (g ''closure H):=hHc.image_of_continuousOn (hg.mono hHsub)
  have hFrC:IsCompact (frontier W):=hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hImgFr:IsCompact (g ''frontier W):=hFrC.image_of_continuousOn (hg.mono frontier_subset_closure)
  obtain ⟨e₁,he₁,h₁⟩:=hImgH.exists_cthickening_subset_open hQ hMap.image_subset
  obtain ⟨e₂,he₂,h₂⟩:=hImgFr.exists_cthickening_subset_open isClosed_closure.isOpen_compl hFr.image_subset
  obtain ⟨e₃,he₃,h₃⟩:=Metric.isOpen_iff.1 hH (g 0) hg0
  let ε:=min e₁ (min e₂ (e₃/2))
  have hε:0<ε:=lt_min he₁ (lt_min he₂ (by positivity))
  have hε₁:ε≤e₁:=min_le_left _ _
  have hε₂:ε≤e₂:=(min_le_right _ _).trans (min_le_left _ _)
  have hε₃:ε<e₃:=(min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self he₃))
  refine ⟨ε,hε,?_⟩
  intro G hDist
  refine ⟨h₃ (mem_ball.2 ((hDist 0 (hHsub (subset_closure h0))).trans_lt hε₃)),?_,?_⟩
  · intro z hz
    apply h₁
    exact closedBall_subset_cthickening (mem_image_of_mem g (subset_closure hz)) e₁
      (mem_closedBall.2 ((hDist z (hHsub (subset_closure hz))).trans hε₁))
  · intro z hz hBad
    have hInside:(G z)∈(closure Q)ᶜ:=h₂
      (closedBall_subset_cthickening (mem_image_of_mem g hz) e₂
        (mem_closedBall.2 ((hDist z (frontier_subset_closure hz)).trans hε₂)))
    exact hInside (subset_closure hBad)

end GeneralMultibrot.ActualPrimitiveWeakFrameTrap
