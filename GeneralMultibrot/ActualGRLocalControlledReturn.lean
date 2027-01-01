/- One local GR family: use a fixed physical marked return at a
reference parameter, an actual first-return motion in fixed charts,
true uniform QC sewing, and a genuine globally extended target chart.
Only actual little-fill upper semicontinuity is used for nearby
tested parameters. -/
module
public import GeneralMultibrot.ActualGRMovingEmbedding
public import GeneralMultibrot.ActualGRPhysicalGlobalChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRMovingEmbedding GeneralMultibrot.ActualGRFixedChartMotion
open GeneralMultibrot.ActualGRMovingPhysicalReturn GeneralMultibrot.ActualGRTargetChartGlobal
open GeneralMultibrot.ActualGRUniformSewnStraightening GeneralMultibrot.ActualGRPhysicalGlobalChart
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.ActualGRLocalControlledReturn
set_option maxHeartbeats 2000000

/-- Data of one true globally K-controlled hybrid-coordinate
straightening, retaining both the actual return and the round
outer collar used later in the annular width comparison. -/
structure ControlledReturn (d n:ℕ)(c:ℂ)(K:Set ℂ)(V₀:Set ℂ)(Δ:ℝ) where
  R:MarkedReturnData d n c
  fillEq:littleFill R.L=K
  targetSub:R.L.V⊆V₀
  a:ℂ
  aM:a∈multibrotSet d
  J:ℂ≃ₜℂ
  bJ:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic J bJ
  Kbound:bJ.K≤Δ
  zero:J 0=0
  fillImage:J '' K=filledJuliaSet d a
  conjugacy:∀z∈R.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)
  roundCollar:J.symm '' closedBall (0:ℂ) 8⊆R.L.U

/-- Norm bound on the entire moving recentered old compact source. -/
lemma actual_recentered_source_norm_uniform {d n:ℕ}{c₀:ℂ}
    (R₀:MarkedReturnData d n c₀)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 n))
    {ρ₀ ρ:ℝ}(hρ:ρ₀<ρ)(hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀):
    ∀ᶠ c:ℂ in 𝓝 c₀,∀z∈closure R₀.L.U,‖movingTargetΨ D₂ c z‖<ρ:=by
  let v:ℂ→ℂ:=fun c=>D₂.ψ (orbitPoint d c 0 n)
  have hv0:v c₀=0:=D₂.ψ0
  have hF0:orbitPoint d c₀ 0 n∈R₀.L.V:=R₀.L.maps (littleFill_subset_U R₀.L R₀.zero)
  have hF:ContinuousAt (fun c:ℂ=>orbitPoint d c 0 n) c₀:=
    (continuous_orbitPoint_joint d n).continuousAt.comp (continuous_id.continuousAt.prodMk continuousAt_const)
  have hv:ContinuousAt v c₀:=ContinuousAt.comp (g:=D₂.ψ) (f:=fun c:ℂ=>orbitPoint d c 0 n)
    (D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds hF0)) hF
  apply R₀.L.compactClosure.eventually_forall_of_forall_eventually
  intro z hz
  have hzV:=R₀.L.closureIn hz
  have hZ:ContinuousAt D₂.ψ z:=D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds hzV)
  have h1:ContinuousAt (fun p:ℂ × ℂ=>v p.1) (c₀,z):=ContinuousAt.comp (g:=v) (f:=Prod.fst) hv continuous_fst.continuousAt
  have h2:ContinuousAt (fun p:ℂ × ℂ=>D₂.ψ p.2) (c₀,z):=ContinuousAt.comp (g:=D₂.ψ) (f:=Prod.snd) hZ continuous_snd.continuousAt
  have hM:=m_continuousAt h1 h2 (by rw [hv0,norm_zero];norm_num) (mem_ball_zero_iff.1 (D₂.ψb.mapsTo hzV))
  have hN:ContinuousAt (fun p:ℂ × ℂ=>‖movingTargetΨ D₂ p.1 p.2‖) (c₀,z):=hM.norm
  exact hN.eventually (Iio_mem_nhds (show ‖movingTargetΨ D₂ c₀ z‖<ρ by
    unfold movingTargetΨ
    rw [D₂.ψ0]
    simpa [m] using (hBound z hz).trans_lt hρ))

/-- A single reference marked return gives a genuinely uniform K
on a whole relative neighborhood of the compact carrier, for the
actual continuously changing polynomial and actual marked fill. -/
theorem actual_local_controlled_return {d n:ℕ}(hd:2≤d)(hn:0<n)
    {X:Set ℂ}(c₀:X)(R₀:MarkedReturnData d n c₀)
    (K:X→Set ℂ)
    (hReturns:∀c:X,∃R:MarkedReturnData d n c,littleFill R.L=K c)
    (hNear:∀ᶠ c:X in 𝓝 c₀,K c⊆R₀.L.U):
    ∃ Δ≥1,∀ᶠ c:X in 𝓝 c₀,Nonempty (ControlledReturn d n c (K c) R₀.L.V Δ):=by
  obtain ⟨D₁,D₂,ω,hω,hPow⟩:=actual_little_return_disk_power hd hn R₀.L R₀.component R₀.connected R₀.bounded R₀.full R₀.skip R₀.zero
  have h0U : (0:ℂ)∈R₀.L.U:=littleFill_subset_U R₀.L R₀.zero
  obtain ⟨x,hx,hmax⟩:=R₀.L.compactClosure.exists_isMaxOn ⟨0,subset_closure h0U⟩
    (D₂.ψd.continuousOn.norm.mono R₀.L.closureIn)
  let ρ₀:=‖D₂.ψ x‖
  have hρ₀:ρ₀<1:=mem_ball_zero_iff.1 (D₂.ψb.mapsTo (R₀.L.closureIn hx))
  have hρ₀n:0≤ρ₀:=norm_nonneg _
  have hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀:=fun z hz=>hmax hz
  have hCont:Continuous (fun s:ℝ=>s^d):=by fun_prop
  have hNearS:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),ρ₀<s^d:=(hCont.continuousAt.eventually
    (Ioi_mem_nhds (show ρ₀<(1:ℝ)^d by simpa using hρ₀))).filter_mono nhdsWithin_le_nhds
  have hRad : ∀ᶠ s:ℝ in 𝓝[<] (1:ℝ), s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  obtain ⟨s,hs,hsPow⟩:=(hRad.and hNearS).exists
  let ρ:ℝ:=(ρ₀+s^d)/2
  have hρ:ρ₀<ρ:=by dsimp[ρ];linarith
  have hρs:ρ<s^d:=by dsimp[ρ];linarith
  have hρ0:0<ρ:=hρ₀n.trans_lt hρ
  have hsD : s^d ∈ Ioo (0:ℝ) 1:=⟨pow_pos hs.1 _,pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0)⟩
  let t:ℝ:=(s^d+1)/2
  have ht:t∈Ioo (s^d) 1:=by dsimp[t];constructor <;> linarith[hsD.2]
  let r:ℝ:=(1/s+1)/2
  have hr:1<r:=by
    have h:1<1/s:=(lt_div_iff₀ hs.1).2 (by simpa only [one_mul] using hs.2)
    dsimp[r];linarith
  have hsr:s*r<1:=by
    dsimp[r]
    rw [show s*((1/s+1)/2)=(1+s)/2 by field_simp [hs.1.ne'] <;> ring]
    linarith[hs.2]
  let m₀:ℂ→ℂ:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
  have hsMap:MapsTo (fun w:ℂ=>(s:ℂ)*w) (ball 0 r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs.1).trans hsr
  have hm₀:DifferentiableOn ℂ m₀ (ball 0 r):=D₂.ψd.comp
    (D₁.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hsMap)
    (fun w hw=>R₀.L.closureIn (subset_closure (D₁.φb.mapsTo (hsMap hw))))
  have hi₀:InjOn m₀ (ball 0 r):=by
    intro x hx y hy he
    apply mul_left_cancel₀ (show (s:ℂ)≠0 by exact_mod_cast hs.1.ne')
    apply D₁.φb.injOn (hsMap hx) (hsMap hy)
    exact D₂.ψb.injOn
      (R₀.L.closureIn (subset_closure (D₁.φb.mapsTo (hsMap hx))))
      (R₀.L.closureIn (subset_closure (D₁.φb.mapsTo (hsMap hy)))) he
  have hmap₀:MapsTo m₀ (ball 0 r) (ball 0 ρ):=by
    intro z hz
    exact mem_ball_zero_iff.2 ((hBound _ (subset_closure (D₁.φb.mapsTo (hsMap hz)))).trans_lt hρ)
  obtain ⟨r₁,hr₁,ε,hε,Δ₁,hΔ₁,hSew⟩:=actual_uniform_sewn_straightening hd (show (0:ℝ)<4 by norm_num)
    hs hr hρ0 hρs hm₀ hi₀ hmap₀
  obtain ⟨Δ₂,hΔ₂,hGlob⟩:=actual_uniform_global_target_inverse D₂ R₀.bounded
    (show t∈Ioo (0:ℝ) 1 from ⟨hsD.1.trans ht.1,ht.2⟩)
  have hM:=actual_uniform_moving_source_embedding hd hn R₀ D₁ D₂ hω hPow hs hr hsr hr₁ hρ hρs hε hBound
  have hNorm:=actual_recentered_source_norm_uniform R₀ D₂ hρ hBound
  have hP:ContinuousAt (fun c:ℂ=>D₂.ψ (orbitPoint d c 0 n)) c₀:=by
    have hv:orbitPoint d c₀ 0 n∈R₀.L.V:=R₀.L.maps h0U
    exact ContinuousAt.comp (g:=D₂.ψ) (f:=fun c:ℂ=>orbitPoint d c 0 n)
      (D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds hv))
      ((continuous_orbitPoint_joint d n).continuousAt.comp (continuous_id.continuousAt.prodMk continuousAt_const))
  have hGlob':∀ᶠ c:ℂ in 𝓝 c₀,‖D₂.ψ (orbitPoint d c 0 n)‖<1 ∧
      ∃ H:ℂ≃ₜℂ,∃ bH:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic H bH ∧ bH.K≤Δ₂ ∧
        ∀ z∈closedBall (0:ℂ) t,H z=D₂.φ (m (-(D₂.ψ (orbitPoint d c 0 n))) z) :=by
    have hP':Tendsto (fun c:ℂ=>D₂.ψ (orbitPoint d c 0 n)) (𝓝 (c₀:ℂ)) (𝓝 0):=by
      have hZ:D₂.ψ (orbitPoint d (c₀:ℂ) 0 n)=0:=D₂.ψ0
      have hT:Tendsto (fun c:ℂ=>D₂.ψ (orbitPoint d c 0 n)) (𝓝 (c₀:ℂ)) (𝓝 (D₂.ψ (orbitPoint d (c₀:ℂ) 0 n))):=hP.tendsto
      rwa [hZ] at hT
    exact hP'.eventually hGlob
  have hSub:Tendsto (Subtype.val:X→ℂ) (𝓝 c₀) (𝓝 (c₀:ℂ)):=continuous_subtype_val.continuousAt
  refine ⟨Δ₁*Δ₂,one_le_mul_of_one_le_of_one_le hΔ₁ hΔ₂,?_⟩
  filter_upwards [hNear,hSub.eventually hM,hSub.eventually hNorm,hSub.eventually hGlob'] with c hK hM hNorm hGlob
  obtain ⟨hf,hM⟩:=hM
  let D:=recenterDiskCoordinates D₂ hf
  obtain ⟨m,hmd,hmi,hmap,hm0,hMPow,hSkip,hmCl⟩:=hM
  have hmV:MapsTo m (ball (0:ℂ) 1) (ball 0 (s^d)):=fun w hw=>ball_subset_ball hρs.le (hmap (ball_subset_ball hr.le hw))
  obtain ⟨R,hR⟩:=hReturns c
  have hOldV:littleFill R.L⊆D.φ '' ball 0 (s^d):=by
    intro z hz
    have hzU:=hK (hR ▸ hz)
    have hzV:=R₀.L.closureIn (subset_closure hzU)
    exact ⟨D.ψ z,mem_ball_zero_iff.2 ((hNorm z (subset_closure hzU)).trans hρs),D.left z hzV⟩
  obtain ⟨R',hU,hV,hEq⟩:=actual_moving_physical_return hd hn R R₀.L.Vopen D hr hρ0 hs.1 hs.2
    hρs hω hmd hmi hmap hm0 hMPow hSkip hOldV
  obtain ⟨H,E,S,bE,a,α,hEqc,hK₁,hα,hS,hS0,hQin,hConj,hStay,hCollar⟩:=hSew m hmd hmi hmap hmCl ω hω
  obtain ⟨_,T,bT,hT,hK₂,hTform⟩:=hGlob
  have hTform' : ∀ z∈closedBall (0:ℂ) t,T z=D.φ z:=hTform
  obtain ⟨ha,J,bJ,hJ,hJK,hJ0,hJimg,hJconj,hRound,_⟩:=
    actual_global_chart_from_sewn hd hn R'.L R'.zero D hs ht hmV hU hV hm0 hω hMPow hEqc hT hTform'
      hα hS hS0 hQin hConj hStay hCollar
  have hVSub : R'.L.V⊆R₀.L.V:=by
    rw [hV]
    rintro _ ⟨z,hz,rfl⟩
    exact D.φb.mapsTo (ball_subset_ball hsD.2.le hz)
  have hFill : littleFill R'.L=K c:=hEq.trans hR
  refine ⟨⟨R',hFill,hVSub,a,ha,J,bJ,hJ,?_,hJ0,?_,hJconj,hRound⟩⟩
  · exact hJK.trans (mul_le_mul hK₁ hK₂ (by linarith[bT.one_le_K]) (by linarith[hΔ₁]))
  · rwa [←hFill]
end GeneralMultibrot.ActualGRLocalControlledReturn
