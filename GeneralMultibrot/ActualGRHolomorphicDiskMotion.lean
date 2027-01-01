/- The normalized degree-d return can be perturbed on fixed analytic
source/target collars: exact order at the critical point, uniform
holomorphic factor bound, and genuine controlled smaller disk inverse.
These are physical-domain-friendly, not moving abstract disk charts. -/
module
public import GeneralMultibrot.CenterBasinChart
public import GeneralMultibrot.ActualReturnAnalyticCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualGRHolomorphicDiskMotion
set_option maxHeartbeats 1700000

/-- Exact finite-return order even at a noncenter parameter, provided
only the first n-1 critical iterates avoid zero. -/
theorem actual_finite_return_order {d n:ℕ}(hd:2≤d)(hn:0<n){c:ℂ}
    (hSkip:∀ j : ℕ, 0 < j → j < n → orbitPoint d c 0 j≠0):
    analyticOrderAt (fun z=>orbitPoint d c z n-orbitPoint d c 0 n) 0=(d:ℕ∞):=by
  let f:=criticalIter d c
  let R:=f^[n-1]
  let S:ℂ→ℂ:=fun w=>R (w+c)-R c
  let V:ℂ→ℂ:=fun w=>w^d
  have hRder:deriv R c≠0:=by
    change deriv ((criticalIter d c)^[n-1]) c≠0
    rw [deriv_iterate_eq_cycleMultiplier]
    intro he
    obtain ⟨j,hj,hz⟩:=(cycleMultiplier_eq_zero_iff hd c c (n-1)).mp he
    have hEq:f^[j] c=orbitPoint d c 0 (j+1):=by
      change f^[j] c=f^[j+1] 0
      rw [iterate_succ_apply]
      simp [f,criticalIter,zero_pow (by omega:d≠0)]
    exact hSkip (j+1) (by omega) (by omega) (hEq ▸ hz)
  have hS0:S 0=0:=by simp [S]
  have hSa:AnalyticAt ℂ S 0:=(((iterate_holo d c (n-1)).comp (differentiable_id.add_const c)).analyticAt _).sub analyticAt_const
  have hSder:deriv S 0≠0:=by
    have hR':HasDerivAt R (deriv R c) ((fun w:ℂ=>w+c) 0):=by simpa [R] using ((iterate_holo d c (n-1)) c).hasDerivAt
    have hA:HasDerivAt (fun w:ℂ=>w+c) 1 0:=by simpa only [id_eq] using ((hasDerivAt_id (0:ℂ)).add_const c)
    have he:HasDerivAt S (deriv R c) 0:=by simpa [S,Function.comp_def] using (hR'.comp 0 hA).sub_const (R c)
    rw [he.deriv];exact hRder
  have hOrd:=hSa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hS0 hSder
  have hVa:AnalyticAt ℂ V 0:=analyticAt_id.pow d
  have hV0:V 0=0:=zero_pow (by omega:d≠0)
  have hSa':AnalyticAt ℂ S (V 0):=by rwa [hV0]
  have he:(fun z=>orbitPoint d c z n-orbitPoint d c 0 n)=S∘V:=by
    funext z
    simp only [orbitPoint,Function.comp_apply,S,V,R]
    rw [←show (n-1)+1=n by omega,iterate_succ_apply,iterate_succ_apply]
    simp [f,criticalIter,zero_pow (by omega:d≠0)]
  rw [he,hSa'.analyticOrderAt_comp hVa,hV0,hOrd,one_mul]
  simp only [sub_zero]
  change analyticOrderAt ((id:ℂ→ℂ)^d) 0=(d:ℕ∞)
  simp [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]

/-- Removing the exact d-fold zero extends to the whole available
analytic disk, not only to a germ. -/
theorem holomorphic_power_factor {d:ℕ}(hd:0<d){g:ℂ→ℂ}{r:ℝ}(hr:0<r)
    (hg:DifferentiableOn ℂ g (ball 0 r))(hOrder:analyticOrderAt g 0=(d:ℕ∞)):
    ∃ H:ℂ→ℂ,DifferentiableOn ℂ H (ball 0 r)∧H 0≠0∧
      ∀z∈ball (0:ℂ) r,g z=z^d*H z:=by
  classical
  have hA:=hg.analyticAt (ball_mem_nhds (0:ℂ) hr)
  obtain ⟨p,hpA,hp0,hpe⟩:=hA.analyticOrderAt_eq_natCast.mp hOrder
  let H:ℂ→ℂ:=fun z=>if z=0 then p 0 else g z/z^d
  have hH0:H 0=p 0:=by simp [H]
  have hNear:H=ᶠ[𝓝 (0:ℂ)] p:=by
    filter_upwards [hpe] with z hz
    by_cases hz0:z=0
    · simp [hz0,H]
    · change (if z=0 then p 0 else g z/z^d)=p z
      rw [if_neg hz0,div_eq_iff (pow_ne_zero _ hz0)]
      simpa [smul_eq_mul,mul_comm] using hz
  have hH:DifferentiableOn ℂ H (ball 0 r):=by
    intro z hz
    by_cases hz0:z=0
    · subst z;exact (hpA.differentiableAt.congr_of_eventuallyEq hNear).differentiableWithinAt
    · have he:(fun w=>g w/w^d)=ᶠ[𝓝 z] H:=by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [H,hw]
      exact (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).div
        ((differentiable_id.pow d).differentiableAt) (pow_ne_zero _ hz0)).congr_of_eventuallyEq he.symm).differentiableWithinAt
  refine ⟨H,hH,by rwa [hH0],?_⟩
  intro z hz
  by_cases h:z=0
  · subst z
    have he:=hpe.self_of_nhds
    simpa [H,zero_pow hd.ne'] using he
  · simp [H,h,mul_div_cancel₀ _ (pow_ne_zero _ h)]

/-- Uniform boundary closeness of true degree-d normal forms implies
uniform closeness of the analytic quotients, including at zero. -/
theorem power_factor_close_on_closed_disk {g H:ℂ→ℂ}{d:ℕ}{ω:ℂ}{R r ε:ℝ}
    (hR:0<R)(hRr:R<r)(hH:DifferentiableOn ℂ H (ball (0:ℂ) r))
    (hFac:∀z∈ball (0:ℂ) r,g z=z^d*H z)
    (hClose:∀z∈sphere (0:ℂ) R,‖g z-z^d*ω‖≤ε):
    ∀z∈closedBall (0:ℂ) R,‖H z-ω‖≤ε/R^d:=by
  have hSub:closedBall (0:ℂ) R⊆ball 0 r:=closedBall_subset_ball hRr
  have hd:DiffContOnCl ℂ (fun w=>H w-ω) (ball 0 R):=
    ((hH.sub_const ω).mono (by rw [closure_ball _ hR.ne'];exact hSub)).diffContOnCl
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ (by rwa [closure_ball _ hR.ne'])
  intro w hw
  rw [frontier_ball _ hR.ne'] at hw
  have hc:=hClose w hw
  rw [hFac w (hSub (sphere_subset_closedBall hw)),←mul_sub,norm_mul,norm_pow,mem_sphere_zero_iff_norm.1 hw] at hc
  exact (le_div_iff₀ (pow_pos hR _)).mpr (by simpa [mul_comm] using hc)

/-- Near-identity holomorphic disk motion has an actual inverse on a
common strictly smaller disk. Its displacement and derivative are both
controlled, without a moving-domain Riemann mapping premise. -/
theorem actual_near_identity_inverse {g:ℂ→ℂ}{s R r ε η:ℝ}
    (hs:0<s)(hsR:s+ε<R)(hRr:R<r)(hε:0≤ε)(hεs:ε<s)(hη:0≤η)(hη1:η≤1/4)
    (hg:DifferentiableOn ℂ g (ball (0:ℂ) r))
    (hSup:∀z∈closedBall (0:ℂ) R,‖g z-z‖≤ε)
    (hDer:∀z∈closedBall (0:ℂ) R,‖deriv g z-1‖≤η):
    ∃ T:ℂ→ℂ,DifferentiableOn ℂ T (ball (0:ℂ) s)∧ MapsTo T (ball 0 s) (ball 0 R)∧
      (∀z∈ball (0:ℂ) s,g (T z)=z)∧
      (∀z∈ball (0:ℂ) s,‖T z-z‖≤ε∧‖deriv T z-1‖≤2*η):=by
  have hR:0<R:=by linarith
  have hSub:closedBall (0:ℂ) R⊆ball 0 r:=closedBall_subset_ball hRr
  have hInj:InjOn g (closedBall (0:ℂ) R):=by
    intro x hx y hy he
    have hD(z:ℂ)(hz:z∈closedBall (0:ℂ) R):DifferentiableAt ℂ (fun w=>g w-w) z:=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hSub hz))).sub differentiableAt_id
    have hDb(z:ℂ)(hz:z∈closedBall (0:ℂ) R):‖deriv (fun w=>g w-w) z‖≤η:=by
      change ‖deriv (g-id) z‖ ≤ η
      rw [((hg.differentiableAt (isOpen_ball.mem_nhds (hSub hz))).hasDerivAt.sub (hasDerivAt_id z)).deriv]
      exact hDer z hz
    have hL:‖(g x-x)-(g y-y)‖≤η*‖x-y‖:=
      (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le hD hDb hy hx
    rw [he,show g y-x-(g y-y)=-(x-y) by ring,norm_neg] at hL
    have hz:‖x-y‖=0:=by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hz)
  let U:=g '' ball (0:ℂ) R
  have hgd:=hg.mono (ball_subset_ball hRr.le)
  have hi:=hInj.mono ball_subset_closedBall
  have hU:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hgd hi
  have hUc:ContinuousOn g (closure (ball (0:ℂ) R)):=by rw [closure_ball _ hR.ne'];exact hg.continuousOn.mono hSub
  have hFront:frontier U=g '' sphere (0:ℂ) R:=by
    have he:=TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hgd hi hUc (fun _ _=>rfl)
    rw [frontier_ball _ hR.ne'] at he
    exact he.symm
  have hAvoid:Disjoint (ball (0:ℂ) s) (frontier U):=by
    rw [hFront]
    refine disjoint_left.2 ?_
    rintro w hw ⟨z,hz,rfl⟩
    have ht:=norm_sub_norm_le z (g z)
    rw [norm_sub_rev,mem_sphere_zero_iff_norm.1 hz] at ht
    have hD:=hSup z (sphere_subset_closedBall hz)
    have hW:=mem_ball_zero_iff.1 hw
    linarith
  have hHit:(ball (0:ℂ) s∩U).Nonempty:=by
    refine ⟨g 0,?_,mem_image_of_mem _ (mem_ball_self hR)⟩
    rw [mem_ball_zero_iff]
    have h:=hSup 0 (mem_closedBall_self hR.le)
    simpa only [sub_zero] using h.trans_lt hεs
  have hBU:ball (0:ℂ) s⊆U:=(convex_ball (0:ℂ) s).isPreconnected.subset_of_disjoint_frontier hAvoid hHit
  let T:=invFunOn g (ball (0:ℂ) R)
  have hTd:DifferentiableOn ℂ T U:=DifferentiableOn.invFunOn hgd isOpen_ball hi
  have hMap:MapsTo T (ball (0:ℂ) s) (ball 0 R):=fun z hz=>invFunOn_mem (hBU hz)
  have hRight:∀z∈ball (0:ℂ) s,g (T z)=z:=fun z hz=>invFunOn_eq (hBU hz)
  refine ⟨T,hTd.mono hBU,hMap,hRight,?_⟩
  intro z hz
  have hw:=hMap hz
  have h1:=hSup (T z) (ball_subset_closedBall hw)
  rw [hRight z hz,norm_sub_rev] at h1
  refine ⟨h1,?_⟩
  have hD:=hDer (T z) (ball_subset_closedBall hw)
  have hder:‖deriv g (T z)‖≥3/4:=by
    have h:=norm_sub_le (deriv g (T z)) (deriv g (T z)-1)
    rw [sub_sub_cancel,norm_one] at h
    linarith
  have hCh:=((hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hRr.le hw))).hasDerivAt.comp z
    ((hTd.differentiableAt (hU.mem_nhds (hBU hz))).hasDerivAt))
  have he:(g∘T)=ᶠ[𝓝 z] id:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hRight w hw
  have hdEq:deriv g (T z)*deriv T z=1:= (hCh.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id z)
  have hn:deriv g (T z)≠0:=norm_ne_zero_iff.1 (by linarith)
  have hdT:deriv T z=(deriv g (T z))⁻¹:=by
    apply mul_left_cancel₀ hn
    rw [hdEq,mul_inv_cancel₀ hn]
  rw [hdT,←one_div,show 1/deriv g (T z)-1=(1-deriv g (T z))/deriv g (T z) by field_simp,norm_div,norm_sub_rev]
  apply (div_le_iff₀ (by linarith:0<‖deriv g (T z)‖)).2
  nlinarith

/-- A true degree-d normalized return sufficiently close to the
reference power admits a holomorphic near-identity dth root on a
common larger disk, with controlled displacement and derivative on
the strictly smaller disk. -/
theorem actual_near_power_normal_form {d:ℕ}(hd:0<d){ω:ℂ}(hω:‖ω‖=1)
    {s R r:ℝ}(hs:0<s)(hsR:s<R)(hRr:R<r)(τ:ℝ)(hτ:0<τ):
    ∃ ε>0,∀ g:ℂ→ℂ,DifferentiableOn ℂ g (ball 0 r)→analyticOrderAt g 0=(d:ℕ∞)→
      (∀w∈sphere (0:ℂ) R,‖g w-w^d*ω‖≤ε)→
      ∃ u:ℂ→ℂ,DifferentiableOn ℂ u (ball (0:ℂ) R)∧u 0=0∧
        (∀w∈ball (0:ℂ) R,g w=ω*(u w)^d)∧
        (∀w∈closedBall (0:ℂ) s,‖u w-w‖≤τ∧‖deriv u w-1‖≤τ):=by
  have hR:0<R:=hs.trans hsR
  have hr:0<r:=hR.trans hRr
  let b:ℝ:=(R-s)/2
  have hb:0<b:=by dsimp[b];positivity
  let C:ℝ:=min τ (τ*b)
  have hC:0<C:=lt_min hτ (mul_pos hτ hb)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw [hω];norm_num)
  have hdC:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  let L:ℂ→ℂ:=fun z=>exp (log z/(d:ℂ))
  have hL:ContinuousAt L (1:ℂ):=continuous_exp.continuousAt.comp
    ((Complex.differentiableAt_log Complex.one_mem_slitPlane).continuousAt.div_const _)
  have hL1:L 1=1:=by simp[L]
  obtain ⟨δ,hδ,hδnear⟩:=Metric.eventually_nhds_iff_ball.1
    (hL.tendsto.eventually (show ball (1:ℂ) (C/R)∈𝓝 (L 1) by rw [hL1];exact ball_mem_nhds _ (div_pos hC hR)))
  let e:ℝ:=min (δ/2) (1/4)
  have he:0<e:=lt_min (by positivity) (by norm_num)
  have heδ:e<δ:=by exact (min_le_left _ _).trans_lt (by linarith)
  have heHalf:e<1/2:=by exact (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨e*R^d,mul_pos he (pow_pos hR _),?_⟩
  intro g hg hOrder hClose
  obtain ⟨H,hH,_,hFac⟩:=holomorphic_power_factor hd hr hg hOrder
  have hCl:=power_factor_close_on_closed_disk hR hRr hH hFac hClose
  let Q:ℂ→ℂ:=fun z=>H z/ω
  have hQd:DifferentiableOn ℂ Q (ball 0 R):=(hH.div_const ω).mono (ball_subset_ball hRr.le)
  have hQ(z:ℂ)(hz:z∈closedBall (0:ℂ) R):‖Q z-1‖≤e:=by
    have h:=hCl z hz
    rw [mul_div_cancel_right₀ e (pow_pos hR _).ne'] at h
    change ‖H z/ω-1‖≤e
    rw [show H z/ω-1=(H z-ω)/ω by field_simp,norm_div,hω,div_one]
    exact h
  have hQre(z:ℂ)(hz:z∈ball (0:ℂ) R):0<(Q z).re:=by
    have hh:|(Q z-1).re|≤‖Q z-1‖:=abs_re_le_norm _
    have h1:|(Q z).re-1|≤e:=by simpa only [sub_re,one_re] using hh.trans (hQ z (ball_subset_closedBall hz))
    linarith [(abs_le.1 h1).1]
  let u:ℂ→ℂ:=fun z=>z*L (Q z)
  have hu:DifferentiableOn ℂ u (ball 0 R):=by
    apply differentiableOn_id.mul
    intro z hz
    have hLog:DifferentiableAt ℂ (fun w=>log (Q w)) z:=
      (Complex.differentiableAt_log (Or.inl (hQre z hz))).comp z (hQd.differentiableAt (isOpen_ball.mem_nhds hz))
    exact ((hLog.div_const (d:ℂ)).cexp).differentiableWithinAt
  have hPow(z:ℂ)(hz:z∈ball (0:ℂ) R):g z=ω*(u z)^d:=by
    have hQ0:Q z≠0:=by
      intro h
      have hh:=hQre z hz
      rw [h,zero_re] at hh
      exact (lt_irrefl _ hh)
    have hq:(L (Q z))^d=Q z:=by
      dsimp [L]
      rw [←exp_nat_mul,show (d:ℂ)*(log (Q z)/(d:ℂ))=log (Q z) by field_simp,exp_log hQ0]
    rw [hFac z (ball_subset_ball hRr.le hz)]
    change z^d*H z=ω*(z*L (Q z))^d
    rw [mul_pow,hq]
    dsimp [Q];field_simp
  have hSup(z:ℂ)(hz:z∈ball (0:ℂ) R):‖u z-z‖≤C:=by
    have hnear:Q z∈ball (1:ℂ) δ:=mem_ball_iff_norm.2 ((hQ z (ball_subset_closedBall hz)).trans_lt heδ)
    have hroot:‖L (Q z)-1‖≤C/R:=(mem_ball_iff_norm.1 (hδnear _ hnear)).le
    change ‖z*L (Q z)-z‖≤C
    rw [show z*L (Q z)-z=z*(L (Q z)-1) by ring,norm_mul]
    calc _≤R*(C/R):=mul_le_mul (mem_ball_zero_iff.1 hz).le hroot (norm_nonneg _) hR.le
         _=C:=by field_simp
  refine ⟨u,hu,by simp [u],hPow,?_⟩
  intro z hz
  have hzR:z∈ball (0:ℂ) R:=closedBall_subset_ball hsR hz
  refine ⟨(hSup z hzR).trans (min_le_left _ _),?_⟩
  have hSub:closedBall z b⊆ball (0:ℂ) R:=by
    intro w hw
    have h1:=norm_add_le (w-z) z
    rw [sub_add_cancel] at h1
    have hw':‖w-z‖≤b:=mem_closedBall_iff_norm.1 hw
    have hz':‖z‖≤s:=mem_closedBall_zero_iff.1 hz
    rw [mem_ball_zero_iff];dsimp[b] at *;linarith
  have hdif:DiffContOnCl ℂ (fun w=>u w-w) (ball z b):=
    ((hu.sub differentiableOn_id).mono (by rw [closure_ball _ hb.ne'];exact hSub)).diffContOnCl
  have hBound:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=z) (R:=b) (C:=C) hb hdif
    (fun w hw=>hSup w (hSub (sphere_subset_closedBall hw)))
  change ‖deriv (u-id) z‖≤C/b at hBound
  rw [((hu.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt.sub (hasDerivAt_id z)).deriv] at hBound
  exact hBound.trans ((div_le_iff₀ hb).2 (min_le_right _ _))
end GeneralMultibrot.ActualGRHolomorphicDiskMotion
