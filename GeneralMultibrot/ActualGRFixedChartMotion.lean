/- The local physical moving return is normalized in one FIXED pair
of reference Riemann charts. The target is recentered by an explicit
disk Möbius map, and polynomial dependence gives uniform convergence
on any compact source collar. No moving Riemann-map premise. -/
module
public import GeneralMultibrot.ActualGRHolomorphicDiskMotion
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.CriticalValueBlaschkeMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.CriticalValueBlaschkeMotion
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRHolomorphicDiskMotion
namespace GeneralMultibrot.ActualGRFixedChartMotion
set_option maxHeartbeats 2000000

/-- Recenter a true fixed physical Riemann chart at any interior point,
with the literal Möbius formulas for both directions. -/
def recenterDiskCoordinates {V:Set ℂ}{b:ℂ}(D:DiskCoordinates V b){v:ℂ}(hv:v∈V):DiskCoordinates V v:=by
  let a:=D.ψ v
  have ha:‖a‖<1:=mem_ball_zero_iff.1 (D.ψb.mapsTo hv)
  have hna:‖-a‖<1:=by simpa
  let ψ:=m a ∘ D.ψ
  let φ:=D.φ ∘ m (-a)
  have hψm:MapsTo ψ V (ball 0 1):=(m_maps ha).comp D.ψb.mapsTo
  have hφm:MapsTo φ (ball 0 1) V:=D.φb.mapsTo.comp (m_maps hna)
  have hLeft:∀ z∈V,φ (ψ z)=z:=by
    intro z hz
    change D.φ (m (-a) (m a (D.ψ z)))=z
    rw [m_inv ha (D.ψb.mapsTo hz),D.left z hz]
  have hRight:∀ w∈ball (0:ℂ) 1,ψ (φ w)=w:=by
    intro w hw
    change m a (D.ψ (D.φ (m (-a) w)))=w
    rw [D.right _ (m_maps hna hw)]
    simpa only [neg_neg] using m_inv hna hw
  refine ⟨ψ,φ,(m_holo ha).comp D.ψd D.ψb.mapsTo,D.φd.comp (m_holo hna) (m_maps hna),
    ⟨hψm,fun x hx y hy he=>by rw [←hLeft x hx,←hLeft y hy,he],fun w hw=>⟨φ w,hφm hw,hRight w hw⟩⟩,
    ⟨hφm,fun x hx y hy he=>by rw [←hRight x hx,←hRight y hy,he],fun z hz=>⟨ψ z,hψm hz,hLeft z hz⟩⟩,
    hLeft,hRight,?_,?_⟩
  · change m a a=0
    exact m_self a
  · change D.φ (m (-a) 0)=v
    rw [m_zero,neg_neg,D.left v hv]

def movingTargetΨ {d n:ℕ}{c₀:ℂ}{V:Set ℂ}
    (D:DiskCoordinates V (orbitPoint d c₀ 0 n))(c z:ℂ):ℂ:=
  m (D.ψ (orbitPoint d c 0 n)) (D.ψ z)

def movingTargetΦ {d n:ℕ}{c₀:ℂ}{V:Set ℂ}
    (D:DiskCoordinates V (orbitPoint d c₀ 0 n))(c z:ℂ):ℂ:=
  D.φ (m (-(D.ψ (orbitPoint d c 0 n))) z)

def movingNormalReturn {d n:ℕ}{c₀:ℂ}{U V:Set ℂ}
    (D₁:DiskCoordinates U 0)(D₂:DiskCoordinates V (orbitPoint d c₀ 0 n))(c w:ℂ):ℂ:=
  movingTargetΨ D₂ c (orbitPoint d c (D₁.φ w) n)

theorem moving_normal_reference_eq {d n:ℕ}{c₀:ℂ}{U V:Set ℂ}
    (D₁:DiskCoordinates U 0)(D₂:DiskCoordinates V (orbitPoint d c₀ 0 n))
    {ω:ℂ}(hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) n)=ω*w^d):
    ∀w∈ball (0:ℂ) 1,movingNormalReturn D₁ D₂ c₀ w=ω*w^d:=by
  intro w hw
  unfold movingNormalReturn movingTargetΨ
  rw [D₂.ψ0,hPow w hw]
  simp [m]

/-- Actual uniform compact convergence of the fixed-chart normalized
power, and exact holomorphy for moving tested parameters. -/
theorem actual_fixed_chart_return_uniform {d n:ℕ}{c₀:ℂ}
    (R₀:MarkedReturnData d n c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 n))
    {ω:ℂ}(hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) n)=ω*w^d)
    {r ε:ℝ}(hr:r∈Ioo (0:ℝ) 1)(hε:0<ε):
    ∀ᶠ c:ℂ in 𝓝 c₀,
      orbitPoint d c 0 n∈R₀.L.V∧
      (∀w∈closedBall (0:ℂ) r,orbitPoint d c (D₁.φ w) n∈R₀.L.V)∧
      DifferentiableOn ℂ (movingNormalReturn D₁ D₂ c) (ball 0 r)∧
      (∀w∈closedBall (0:ℂ) r,‖movingNormalReturn D₁ D₂ c w-ω*w^d‖<ε):=by
  let F:ℂ × ℂ→ℂ:=fun p=>orbitPoint d p.1 (D₁.φ p.2) n
  let v:ℂ→ℂ:=fun c=>D₂.ψ (orbitPoint d c 0 n)
  let Z:ℂ × ℂ→ℂ:=fun p=>D₂.ψ (F p)
  have h0:0∈R₀.L.U:=littleFill_subset_U R₀.L R₀.zero
  have h0V:orbitPoint d c₀ 0 n∈R₀.L.V:=R₀.L.maps h0
  have hFc:ContinuousAt (fun c:ℂ=>orbitPoint d c 0 n) c₀:=
    (continuous_orbitPoint_joint d n).continuousAt.comp (continuous_id.continuousAt.prodMk continuousAt_const)
  have hv:ContinuousAt v c₀:=by
    have hcont : ContinuousAt D₂.ψ (orbitPoint d c₀ 0 n):=D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds h0V)
    exact hcont.comp (f:=fun c:ℂ=>orbitPoint d c 0 n) hFc
  have hV0:‖v c₀‖<1:=mem_ball_zero_iff.1 (D₂.ψb.mapsTo h0V)
  have hSub:closedBall (0:ℂ) r⊆ball 0 1:=closedBall_subset_ball hr.2
  have hBase(w:ℂ)(hw:w∈closedBall (0:ℂ) r):F (c₀,w)∈R₀.L.V:=R₀.L.maps (D₁.φb.mapsTo (hSub hw))
  have hF(w:ℂ)(hw:w∈closedBall (0:ℂ) r):ContinuousAt F (c₀,w):=
    (continuous_orbitPoint_joint d n).continuousAt.comp (continuous_fst.continuousAt.prodMk
      ((D₁.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hSub hw))).comp continuous_snd.continuousAt))
  have hZ(w:ℂ)(hw:w∈closedBall (0:ℂ) r):ContinuousAt Z (c₀,w):=
    (D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds (hBase w hw))).comp (hF w hw)
  have hNorm(w:ℂ)(hw:w∈closedBall (0:ℂ) r):ContinuousAt (fun p:ℂ × ℂ=>movingNormalReturn D₁ D₂ p.1 p.2) (c₀,w):=
    by
      have hV : ContinuousAt (fun p:ℂ × ℂ=>D₂.ψ (orbitPoint d p.1 0 n)) (c₀,w):= by
        exact ContinuousAt.comp (g:=v) (f:=Prod.fst) hv continuous_fst.continuousAt
      have hZ' : ContinuousAt (fun p:ℂ × ℂ=>D₂.ψ (F p)) (c₀,w):=hZ w hw
      exact m_continuousAt hV hZ' hV0 (mem_ball_zero_iff.1 (D₂.ψb.mapsTo (hBase w hw)))
  have hAll:∀ᶠ c:ℂ in 𝓝 c₀,∀w∈closedBall (0:ℂ) r,
      F (c,w)∈R₀.L.V∧‖movingNormalReturn D₁ D₂ c w-ω*w^d‖<ε:=by
    apply (isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually
    intro w hw
    have h1:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,w),F p∈R₀.L.V:=(hF w hw).eventually (R₀.L.Vopen.mem_nhds (hBase w hw))
    have h2:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,w),‖movingNormalReturn D₁ D₂ p.1 p.2-ω*p.2^d‖<ε:=by
      have hh:=((hNorm w hw).sub (show ContinuousAt (fun p:ℂ × ℂ=>ω*p.2^d) (c₀,w) by fun_prop)).norm
      have hh' : ContinuousAt (fun p:ℂ × ℂ=>‖movingNormalReturn D₁ D₂ p.1 p.2-ω*p.2^d‖) (c₀,w):=hh
      have hval : ‖movingNormalReturn D₁ D₂ c₀ w-ω*w^d‖=0 := by
        rw [moving_normal_reference_eq D₁ D₂ hPow w (hSub hw),sub_self,norm_zero]
      exact hh'.eventually (Iio_mem_nhds (show ‖movingNormalReturn D₁ D₂ c₀ w-ω*w^d‖ < ε by rwa [hval]))
    exact h1.and h2
  filter_upwards [hFc.eventually (R₀.L.Vopen.mem_nhds h0V),hAll] with c hc hcAll
  refine ⟨hc,fun w hw=>(hcAll w hw).1,?_,fun w hw=>(hcAll w hw).2⟩
  let D:=recenterDiskCoordinates D₂ hc
  have hD: D.ψ=movingTargetΨ D₂ c:=rfl
  rw [show movingNormalReturn D₁ D₂ c = D.ψ ∘ (fun z=>orbitPoint d c (D₁.φ z) n) from rfl]
  exact D.ψd.comp (((iterate_holo d c n).differentiableOn).comp (D₁.φd.mono (ball_subset_ball hr.2.le)) (mapsTo_univ _ _))
    (fun z hz=>(hcAll z (ball_subset_closedBall hz)).1)

/-- Exact order d of the moving normal form, even away from a center,
from the true finite noncritical tail of the return and the two
univalent physical charts. -/
theorem actual_moving_normal_order {d n:ℕ}(hd:2≤d)(hn:0<n){c₀ c:ℂ}
    (R₀:MarkedReturnData d n c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 n))
    (hc:orbitPoint d c 0 n∈R₀.L.V)(hSkip:∀ j : ℕ, 0 < j → j < n → orbitPoint d c 0 j≠0):
    analyticOrderAt (movingNormalReturn D₁ D₂ c) 0=(d:ℕ∞):=by
  let D:=recenterDiskCoordinates D₂ hc
  have hψ:AnalyticAt ℂ D.ψ (orbitPoint d c 0 n):=D.ψd.analyticAt (R₀.L.Vopen.mem_nhds hc)
  have hψder:deriv D.ψ (orbitPoint d c 0 n)≠0:=
    ProperExterior.deriv_ne_zero_of_injOn R₀.L.Vopen D.ψd D.ψb.injOn hc
  have hφ:AnalyticAt ℂ D₁.φ 0:=D₁.φd.analyticAt (ball_mem_nhds _ one_pos)
  have hφder:deriv D₁.φ 0≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D₁.φd D₁.φb.injOn (mem_ball_self one_pos)
  let F:ℂ→ℂ:=fun z=>orbitPoint d c z n
  have hFd : Differentiable ℂ F:=iterate_holo d c n
  have hF:AnalyticAt ℂ F 0:= (hFd.analyticAt 0)
  have hOrd:analyticOrderAt (fun z=>F z-F 0) 0=(d:ℕ∞):=actual_finite_return_order hd hn hSkip
  have hψF:AnalyticAt ℂ D.ψ (F 0):=hψ
  have hP:analyticOrderAt D.ψ (F 0)=1:=hψ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero D.ψ0 hψder
  have he:movingNormalReturn D₁ D₂ c=(D.ψ∘F)∘D₁.φ:=rfl
  rw [he,analyticOrderAt_comp_of_deriv_ne_zero hφ hφder,D₁.φ0,hψF.analyticOrderAt_comp hF,hP,one_mul,hOrd]
end GeneralMultibrot.ActualGRFixedChartMotion
