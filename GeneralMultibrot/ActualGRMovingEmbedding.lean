/- Controlled actual moving source embeddings in fixed reference disk
coordinates. The only analytic input is a literal finite polynomial
return and a local power root; Riemann maps are fixed at the reference
parameter and the moving target is explicitly recentered. -/
module
public import GeneralMultibrot.ActualGRFixedChartMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.ActualGRHolomorphicDiskMotion
open GeneralMultibrot.CriticalValueBlaschkeMotion
namespace GeneralMultibrot.ActualGRMovingEmbedding
set_option maxHeartbeats 2000000

def innerEmbedding {d n:ℕ}{c₀:ℂ}{U V:Set ℂ}
    (D₁:DiskCoordinates U 0) (D₂:DiskCoordinates V (orbitPoint d c₀ 0 n)) (c z:ℂ):ℂ :=
  movingTargetΨ D₂ c (D₁.φ z)

/-- Uniform compact convergence of the actual recentered source
embedding, before perturbing its argument. -/
theorem actual_inner_embedding_uniform {d n:ℕ}{c₀:ℂ}
    (R₀:MarkedReturnData d n c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 n))
    {R ε:ℝ}(hR:R∈Ioo (0:ℝ) 1)(hε:0<ε):
    ∀ᶠ c:ℂ in 𝓝 c₀,
      ∀ w∈closedBall (0:ℂ) R,‖innerEmbedding D₁ D₂ c w-D₂.ψ (D₁.φ w)‖<ε:=by
  let F:ℂ→ℂ:=fun c=>orbitPoint d c 0 n
  have h0V : F c₀∈R₀.L.V:=R₀.L.maps (littleFill_subset_U R₀.L R₀.zero)
  let v:ℂ→ℂ:=fun c=>D₂.ψ (F c)
  have hF:ContinuousAt F c₀:=(continuous_orbitPoint_joint d n).continuousAt.comp
    (continuous_id.continuousAt.prodMk continuousAt_const)
  have hv:ContinuousAt v c₀:=ContinuousAt.comp (g:=D₂.ψ) (f:=F)
    (D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds h0V)) hF
  have hv0:‖v c₀‖<1:=mem_ball_zero_iff.1 (D₂.ψb.mapsTo h0V)
  apply (isCompact_closedBall (0:ℂ) R).eventually_forall_of_forall_eventually
  intro w hw
  have hwD:w∈ball (0:ℂ) 1:=closedBall_subset_ball hR.2 hw
  have hwU:=D₁.φb.mapsTo hwD
  have hwV:=R₀.L.closureIn (subset_closure hwU)
  let Z:ℂ→ℂ:=fun w=>D₂.ψ (D₁.φ w)
  have hZ:ContinuousAt Z w:=(D₂.ψd.continuousOn.continuousAt (R₀.L.Vopen.mem_nhds hwV)).comp
    (D₁.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds hwD))
  have hZ1:‖Z w‖<1:=mem_ball_zero_iff.1 (D₂.ψb.mapsTo hwV)
  have h1:ContinuousAt (fun p:ℂ × ℂ=>v p.1) (c₀,w):=ContinuousAt.comp (g:=v) (f:=Prod.fst) hv continuous_fst.continuousAt
  have h2:ContinuousAt (fun p:ℂ × ℂ=>Z p.2) (c₀,w):=ContinuousAt.comp (g:=Z) (f:=Prod.snd) hZ continuous_snd.continuousAt
  have h:=m_continuousAt h1 h2 hv0 hZ1
  have hEq:innerEmbedding D₁ D₂ c₀ w=Z w:=by
    unfold innerEmbedding movingTargetΨ Z
    rw [D₂.ψ0]
    simp [ActualBasinBlaschke.m]
  have h' : ContinuousAt (fun p:ℂ × ℂ=>innerEmbedding D₁ D₂ p.1 p.2-Z p.2) (c₀,w):=h.sub h2
  have hN : ContinuousAt (fun p:ℂ × ℂ=>‖innerEmbedding D₁ D₂ p.1 p.2-Z p.2‖) (c₀,w):=h'.norm
  exact hN.eventually (Iio_mem_nhds (show ‖innerEmbedding D₁ D₂ c₀ w-Z w‖<ε by rw [hEq,sub_self,norm_zero];exact hε))

/-- The full noncritical intermediate phase remains uniformly away from
the critical point on every compact reference-source subdisk. -/
theorem actual_inner_embedding_skip_uniform {d n:ℕ}{c₀:ℂ}
    (R₀:MarkedReturnData d n c₀)(D₁:DiskCoordinates R₀.L.U 0)
    {R:ℝ}(hR:R∈Ioo (0:ℝ) 1):
    ∀ᶠ c:ℂ in 𝓝 c₀,∀ w∈closedBall (0:ℂ) R,∀ j : ℕ, 0 < j → j < n → orbitPoint d c (D₁.φ w) j≠0:=by
  apply (isCompact_closedBall (0:ℂ) R).eventually_forall_of_forall_eventually
  intro w hw
  have hwD:w∈ball (0:ℂ) 1:=closedBall_subset_ball hR.2 hw
  have hP(j:ℕ):ContinuousAt (fun p:ℂ × ℂ=>orbitPoint d p.1 (D₁.φ p.2) j) (c₀,w):=
     (continuous_orbitPoint_joint d j).continuousAt.comp
       (continuous_fst.continuousAt.prodMk
         ((D₁.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds hwD)).comp continuous_snd.continuousAt))
  have hEach : ∀ j ∈ Finset.Ioo 0 n,
      ∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,w),orbitPoint d p.1 (D₁.φ p.2) j≠0:=by
    intro j hj
    have hj' := Finset.mem_Ioo.1 hj
    exact (hP j).eventually (isOpen_ne.mem_nhds (R₀.skip _ (D₁.φb.mapsTo hwD) j hj'.1 hj'.2))
  have hAll := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.Ioo 0 n))).2 hEach
  filter_upwards [hAll] with p hp j hj hjn
  exact hp j (Finset.mem_Ioo.2 ⟨hj,hjn⟩)

/-- Uniformly close true d-th-power normal forms give an actually
univalent physical moving source embedding, with C¹ closeness on
every smaller compact slightly enlarged disk. -/
theorem actual_uniform_moving_source_embedding {d n:ℕ}(hd:2≤d)(hn:0<n){c₀:ℂ}
    (R₀:MarkedReturnData d n c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 n))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) n)=ω*w^d)
    {s r r₁ ρ₀ ρ ε:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hr₁:r₁∈Ioo (1:ℝ) r)(hρ:ρ₀<ρ)(hρs:ρ<s^d)(hε:0<ε)
    (hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀):
    ∀ᶠ c:ℂ in 𝓝 c₀,∃ hf:orbitPoint d c 0 n∈R₀.L.V,
      let D:=recenterDiskCoordinates D₂ hf
      ∃ m:ℂ→ℂ,
        DifferentiableOn ℂ m (ball (0:ℂ) r) ∧ InjOn m (ball (0:ℂ) r) ∧
        MapsTo m (ball (0:ℂ) r) (ball 0 ρ) ∧
        D.φ (m 0)=0 ∧
        (∀ w∈closedBall (0:ℂ) 1,orbitPoint d c (D.φ (m w)) n=D.φ (ω*((s:ℂ)*w)^d)) ∧
        (∀ w∈ball (0:ℂ) 1,∀ j : ℕ, 0 < j → j < n → orbitPoint d c (D.φ (m w)) j≠0) ∧
        (∀ w∈closedBall (0:ℂ) r₁,
          ‖m w-D₂.ψ (D₁.φ ((s:ℂ)*w))‖≤ε ∧
          ‖deriv m w-deriv (fun z=>D₂.ψ (D₁.φ ((s:ℂ)*z))) w‖≤ε):=by
  let σ:ℝ:=(s*r+1)/2
  let R:ℝ:=(σ+1)/2
  let R':ℝ:=(R+1)/2
  let R'':ℝ:=(R'+1)/2
  have hsr0:0<s*r:=mul_pos hs.1 (by linarith)
  have hσ: s*r<σ ∧ σ<1:=by dsimp[σ];constructor <;> linarith
  have hR:σ<R∧R<1:=by dsimp[R];constructor <;> linarith
  have hR':R<R'∧R'<1:=by dsimp[R'];constructor <;> linarith
  have hR'':R'<R''∧R''<1:=by dsimp[R''];constructor <;> linarith
  have hσ0:0<σ:=hsr0.trans hσ.1
  have hR0:0<R:=hσ0.trans hR.1
  have hR'0:0<R':=hR0.trans hR'.1
  let f₀:ℂ→ℂ:=fun w=>D₂.ψ (D₁.φ w)
  have hf₀:DifferentiableOn ℂ f₀ (ball (0:ℂ) 1):=
    D₂.ψd.comp D₁.φd (fun w hw=>R₀.L.closureIn (subset_closure (D₁.φb.mapsTo hw)))
  have hf₀C:UniformContinuousOn f₀ (closedBall (0:ℂ) R):=
    (isCompact_closedBall (0:ℂ) R).uniformContinuousOn_of_continuous (hf₀.continuousOn.mono (closedBall_subset_ball hR.2))
  let b:ℝ:=(r-r₁)/2
  have hb:0<b:=by dsimp[b];linarith[hr₁.2]
  let e:ℝ:=min (ε/2) (min (ε*b/2) ((ρ-ρ₀)/2))
  have he:0<e:=lt_min (by positivity) (lt_min (by positivity) (by linarith))
  obtain ⟨δ,hδ,hUni⟩:=Metric.uniformContinuousOn_iff.1 hf₀C e he
  let τ:ℝ:=min (δ/2) (min ((R-σ)/2) (min (σ/2) (1/8)))
  have hτ:0<τ:=lt_min (by positivity) (lt_min (by linarith[hR.1]) (lt_min (by positivity) (by norm_num)))
  have hτδ:τ<δ:=(min_le_left _ _).trans_lt (by linarith)
  have hτσ:τ<σ:=((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hτσR:σ+τ<R:=by
    have h:τ≤(R-σ)/2:=(min_le_right _ _).trans (min_le_left _ _)
    linarith[hR.1]
  have hτ1:τ≤1/4:=((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (by norm_num)
  obtain ⟨γ,hγ,hRoot⟩:=actual_near_power_normal_form (show 0<d by omega) hω hR0 hR'.1 hR''.1 τ hτ
  have hSkipEv:=actual_inner_embedding_skip_uniform R₀ D₁ (show R''∈Ioo (0:ℝ) 1 from ⟨hR'0.trans hR''.1,hR''.2⟩)
  have hGauge:=actual_inner_embedding_uniform R₀ D₁ D₂ (show R∈Ioo (0:ℝ) 1 from ⟨hR0,hR.2⟩)
    (show 0<e from he)
  have hMove:=actual_fixed_chart_return_uniform R₀ D₁ D₂ hPow
    (show R''∈Ioo (0:ℝ) 1 from ⟨hR'0.trans hR''.1,hR''.2⟩) hγ
  filter_upwards [hSkipEv,hGauge,hMove] with c hSkip hGauge hMov
  obtain ⟨hf,hMap,hHol,hClose⟩:=hMov
  let D:=recenterDiskCoordinates D₂ hf
  have hOrd:=actual_moving_normal_order hd hn R₀ D₁ D₂ hf (by
    intro j hj hjn
    simpa only [D₁.φ0] using hSkip 0 (mem_closedBall_self (hR'0.trans hR''.1).le) j hj hjn)
  obtain ⟨u,hu,hu0,huPow,huClose⟩:=hRoot _ hHol hOrd (by
    intro w hw
    simpa only [mul_comm] using (hClose w (closedBall_subset_closedBall hR''.1.le (sphere_subset_closedBall hw))).le)
  obtain ⟨T,hTd,hTmap,hRight,hTClose⟩:=actual_near_identity_inverse hσ0 hτσR hR'.1 hτ.le hτσ hτ.le hτ1 hu
    (fun w hw=>(huClose w hw).1) (fun w hw=>(huClose w hw).2)
  have hT0:T 0=0:=by
    -- The near-identity normal form is injective on the closed R disk.
    have hD(z:ℂ)(hz:z∈closedBall (0:ℂ) R):DifferentiableAt ℂ (fun w=>u w-w) z:=
      (hu.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR'.1 hz))).sub differentiableAt_id
    have hB(z:ℂ)(hz:z∈closedBall (0:ℂ) R):‖deriv (fun w=>u w-w) z‖≤τ:=by
      change ‖deriv (u-id) z‖≤τ
      rw [((hu.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR'.1 hz))).hasDerivAt.sub (hasDerivAt_id z)).deriv]
      exact (huClose z hz).2
    have hL:‖(u (T 0)-T 0)-(u 0-0)‖≤τ*‖T 0-0‖:=
      (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le hD hB
        (mem_closedBall_self hR0.le) (ball_subset_closedBall (hTmap (mem_ball_self hσ0)))
    simp only [hu0,hRight 0 (mem_ball_self hσ0),sub_zero,zero_sub,norm_neg] at hL
    have hz:‖T 0‖=0:=by nlinarith [norm_nonneg (T 0)]
    exact norm_eq_zero.1 hz
  let m:ℂ→ℂ:=fun z=>D.ψ (D₁.φ (T ((s:ℂ)*z)))
  let m₀:ℂ→ℂ:=fun z=>f₀ ((s:ℂ)*z)
  have hsMap : MapsTo (fun z:ℂ=>(s:ℂ)*z) (closedBall 0 r) (ball 0 σ):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hs.1.le).trans_lt hσ.1
  have hW(z:ℂ)(hz:z∈closedBall (0:ℂ) r):T ((s:ℂ)*z)∈closedBall 0 R:=
    ball_subset_closedBall (hTmap (hsMap hz))
  have hWu(z:ℂ)(hz:z∈closedBall (0:ℂ) r):D₁.φ (T ((s:ℂ)*z))∈R₀.L.U:=
    D₁.φb.mapsTo (closedBall_subset_ball hR.2 (hW z hz))
  have hWv(z:ℂ)(hz:z∈closedBall (0:ℂ) r):D₁.φ (T ((s:ℂ)*z))∈R₀.L.V:=
    R₀.L.closureIn (subset_closure (hWu z hz))
  have hm:DifferentiableOn ℂ m (ball 0 r):=D.ψd.comp
    (D₁.φd.comp (hTd.comp (differentiableOn_const _ |>.mul differentiableOn_id)
      (fun z hz=>hsMap (ball_subset_closedBall hz))) (fun z hz=>closedBall_subset_ball hR.2 (hW z (ball_subset_closedBall hz))))
    (fun z hz=>hWv z (ball_subset_closedBall hz))
  have hmi:InjOn m (ball 0 r):=by
    intro x hx y hy he
    have h₁:=D.ψb.injOn (hWv x (ball_subset_closedBall hx)) (hWv y (ball_subset_closedBall hy)) he
    have h₂:=D₁.φb.injOn (closedBall_subset_ball hR.2 (hW x (ball_subset_closedBall hx)))
      (closedBall_subset_ball hR.2 (hW y (ball_subset_closedBall hy))) h₁
    have h₃: (s:ℂ)*x=(s:ℂ)*y:=by
      calc (s:ℂ)*x = u (T ((s:ℂ)*x)) := (hRight ((s:ℂ)*x) (hsMap (ball_subset_closedBall hx))).symm
           _ = u (T ((s:ℂ)*y)) := congrArg u h₂
           _ = (s:ℂ)*y := hRight ((s:ℂ)*y) (hsMap (ball_subset_closedBall hy))
    exact mul_left_cancel₀ (by exact_mod_cast hs.1.ne') h₃
  have hNorm(z:ℂ)(hz:z∈closedBall (0:ℂ) r):‖m z-f₀ (T ((s:ℂ)*z))‖<e:=
    hGauge _ (hW z hz)
  have hmMap:MapsTo m (ball 0 r) (ball 0 ρ):=by
    intro z hz
    have hz':=ball_subset_closedBall hz
    have hTri:=norm_add_le (m z-f₀ (T ((s:ℂ)*z))) (f₀ (T ((s:ℂ)*z)))
    rw [sub_add_cancel] at hTri
    have hB:=hBound _ (subset_closure (hWu z hz'))
    have heρ:e≤(ρ-ρ₀)/2:=(min_le_right _ _).trans (min_le_right _ _)
    rw [mem_ball_zero_iff]
    linarith[hNorm z hz']
  have hEq(z:ℂ)(hz:z∈closedBall (0:ℂ) r):D.φ (m z)=D₁.φ (T ((s:ℂ)*z)):=D.left _ (hWv z hz)
  have hm0:D.φ (m 0)=0:=by
    rw [hEq 0 (mem_closedBall_self (by linarith)),mul_zero,hT0,D₁.φ0]
  have hFullPow(w:ℂ)(hw:w∈closedBall (0:ℂ) 1):orbitPoint d c (D.φ (m w)) n=D.φ (ω*((s:ℂ)*w)^d):=by
    have hw':=closedBall_subset_closedBall hr.le hw
    rw [hEq w hw']
    have hFv:=hMap _ (closedBall_subset_closedBall (hR'.1.le.trans hR''.1.le) (hW w hw'))
    rw [←D.left _ hFv]
    change D.φ (movingNormalReturn D₁ D₂ c (T ((s:ℂ)*w)))=_
    rw [huPow _ (closedBall_subset_ball hR'.1 (hW w hw')),hRight _ (hsMap hw')]
  have hSk(w:ℂ)(hw:w∈ball (0:ℂ) 1)(j:ℕ)(hj:0<j)(hjn:j<n):orbitPoint d c (D.φ (m w)) j≠0:=by
    have hw':=closedBall_subset_closedBall hr.le (ball_subset_closedBall hw)
    rw [hEq w hw']
    exact hSkip _ (closedBall_subset_closedBall (hR'.1.le.trans hR''.1.le) (hW w hw')) j hj hjn
  have hDist(z:ℂ)(hz:z∈closedBall (0:ℂ) r):‖m z-m₀ z‖≤2*e:=by
    have hv:=hTClose _ (hsMap hz)
    have hUe:(s:ℂ)*z∈closedBall (0:ℂ) R:=ball_subset_closedBall (ball_subset_ball hR.1.le (hsMap hz))
    have hF := hUni _ (hW z hz) _ hUe (by rw [dist_eq_norm]; exact hv.1.trans_lt hτδ)
    rw [dist_eq_norm] at hF
    calc ‖m z-m₀ z‖ ≤ ‖m z-f₀ (T ((s:ℂ)*z))‖+‖f₀ (T ((s:ℂ)*z))-m₀ z‖ := by
          have h:=norm_add_le (m z-f₀ (T ((s:ℂ)*z))) (f₀ (T ((s:ℂ)*z))-m₀ z)
          rwa [sub_add_sub_cancel] at h
      _≤2*e:=by dsimp[m₀];linarith[hNorm z hz]
  have hm₀:DifferentiableOn ℂ m₀ (ball (0:ℂ) r):=hf₀.comp
    (differentiableOn_const _ |>.mul differentiableOn_id)
    (fun z hz=>ball_subset_ball hσ.2.le (hsMap (ball_subset_closedBall hz)))
  refine ⟨hf,m,hm,hmi,hmMap,hm0,hFullPow,hSk,?_⟩
  intro z hz
  have hzR: z∈ball (0:ℂ) r := closedBall_subset_ball hr₁.2 hz
  have hSub:closedBall z b⊆ball (0:ℂ) r:=by
    intro w hw
    have h1:=norm_add_le (w-z) z
    rw [sub_add_cancel] at h1
    have hw':‖w-z‖≤b:=mem_closedBall_iff_norm.1 hw
    have hz':‖z‖≤r₁:=mem_closedBall_zero_iff.1 hz
    rw [mem_ball_zero_iff];dsimp[b] at *;linarith[hr₁.2]
  have hD:DiffContOnCl ℂ (fun w=>m w-m₀ w) (ball z b):=
    ((hm.sub hm₀).mono (by rw [closure_ball _ hb.ne'];exact hSub)).diffContOnCl
  have hDer:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (R:=b) (C:=2*e) hb hD
      (fun w hw=>hDist w (ball_subset_closedBall (hSub (sphere_subset_closedBall hw))))
  change ‖deriv (m-m₀) z‖≤2*e/b at hDer
  rw [((hm.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt.sub
    (hm₀.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt).deriv] at hDer
  refine ⟨(hDist z (closedBall_subset_closedBall hr₁.2.le hz)).trans ?_,hDer.trans ?_⟩
  · have := min_le_left (ε/2) (min (ε*b/2) ((ρ-ρ₀)/2))
    linarith
  · apply (div_le_iff₀ hb).2
    have h:= (min_le_right (ε/2) (min (ε*b/2) ((ρ-ρ₀)/2))).trans (min_le_left _ _)
    linarith

end GeneralMultibrot.ActualGRMovingEmbedding
