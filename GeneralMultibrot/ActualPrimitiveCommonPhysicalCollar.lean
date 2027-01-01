/- Uniform branch matching on one actual compact physical collar.
Index by source points, not target values, so all d sheets are
kept and local holomorphic branches agree on overlaps by literal
preimage uniqueness. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveJointInverseBranch
public import GeneralMultibrot.ActualPrimitiveRegularDiskMatch
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveJointInverseBranch
open GeneralMultibrot.ActualPrimitiveRegularDiskMatch
namespace GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Cauchy perturbation estimate on actual source disk. -/
theorem actual_Tan_deriv_difference {d:ℕ}{U:Set ℂ}(hU:IsOpen U)
    (k k':Tan d U){w:ℂ}{r:ℝ}(hr:0<r)(hw:ball w r⊆U):
    ‖deriv (fn k') w-deriv (fn k) w‖≤2*‖k'-k‖/r:=by
  have hw0:=hw (mem_ball_self hr)
  let F:ℂ→ℂ:=fun x=>fn k' x-fn k x
  have hF:DifferentiableOn ℂ F (ball w r):=
    ((fn_diff k').1.sub (fn_diff k).1).mono hw
  have hMaps:MapsTo F (ball w r) (closedBall (F w) (2*‖k'-k‖)):=by
    intro x hx
    rw[mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      have h1:=fn_sub_le k' k (subset_closure (hw hx))
      have h2:=fn_sub_le k' k (subset_closure hw0)
      simpa only [two_mul] using add_le_add h1 h2)
  have hB:=Complex.norm_deriv_le_div_of_mapsTo_ball hF hMaps hr
  have he:deriv F w=deriv (fn k') w-deriv (fn k) w:=
    deriv_sub ((fn_diff k').1.differentiableAt (hU.mem_nhds hw0))
      ((fn_diff k).1.differentiableAt (hU.mem_nhds hw0))
  rw[he] at hB
  exact hB

/-- A common compact regular collar, all-source unique matching and
actual joint Banach/physical analyticity on the interior. -/
theorem actual_common_physical_collar {d:ℕ}{U K:Set ℂ}
    (hd:0<d)(hU:IsOpen U)(h0:(0:ℂ)∈U)(hK:IsCompact K)(hKn:K.Nonempty)
    (hKU:K⊆U)(k:Tan d U)(hReg:∀z∈K,deriv (fn k) z≠0):
    ∃S:Set ℂ,∃r ε:ℝ,∃H:Tan d U × ℂ→ℂ,
      IsCompact S ∧ K⊆interior S ∧ S⊆U ∧ 0<r ∧ 0<ε ∧
      (∀x∈S,closedBall x r⊆U) ∧
      (∀k'∈ball k ε,∀x∈S,H (k',x)∈ball x (r/2) ∧
         fn k' (H (k',x))=fn k x ∧
         (∀v∈closedBall x r,fn k' v=fn k x→v=H (k',x))) ∧
      (∀x∈S,H (k,x)=x) ∧
      AnalyticOnNhd ℂ H (ball k ε×ˢinterior S):=by
  classical
  have hDk:ContinuousOn (deriv (fn k)) U:=
    ((fn_diff k).1.analyticOnNhd hU).deriv.continuousOn
  let O:=U∩(deriv (fn k))⁻¹'({0}:Set ℂ)ᶜ
  have hO:IsOpen O:=hDk.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hKO:K⊆O:=fun z hz=>⟨hKU hz,hReg z hz⟩
  obtain ⟨b,hb,hbO⟩:=hK.exists_cthickening_subset_open hO hKO
  let S:=cthickening b K
  have hSc:IsCompact S:=hK.cthickening
  have hKS:K⊆interior S:=(self_subset_thickening hb _).trans (thickening_subset_interior_cthickening _ _)
  have hSO:S⊆O:=hbO
  have hSU:S⊆U:=fun x hx=>(hSO hx).1
  obtain ⟨x₀,hx₀,hmin⟩:=hSc.exists_isMinOn (hKn.mono (hKS.trans interior_subset)) (hDk.norm.mono hSU)
  let m:=‖deriv (fn k) x₀‖
  have hm:0<m:=norm_pos_iff.2 (hSO hx₀).2
  have hmle:∀x∈S,m≤‖deriv (fn k) x‖:=fun x hx=>hmin hx
  obtain ⟨a,ha,haU⟩:=hSc.exists_cthickening_subset_open hU hSU
  let L:=cthickening a S
  have hLc:IsCompact L:=hSc.cthickening
  have hLU:L⊆U:=haU
  have hSL:S⊆L:=self_subset_cthickening _
  obtain ⟨δ,hδ,hδD⟩:=Metric.uniformContinuousOn_iff.1
    (hLc.uniformContinuousOn_of_continuous (hDk.mono hLU)) (m/4) (by positivity)
  let r:=min a δ/4
  have hr:0<r:=by dsimp[r];positivity
  have hra:2*r<a:=by dsimp[r];linarith[min_le_left a δ]
  have hrδ:r<δ:=by dsimp[r];linarith[min_le_right a δ]
  let ε:=m*r/16
  have hε:0<ε:=by dsimp[ε];positivity
  have hDisk:∀x∈S,closedBall x r⊆L:=fun x hx=>
    (closedBall_subset_cthickening hx r).trans (cthickening_mono (by linarith) S)
  have hBallU:∀x∈S,∀w∈closedBall x r,ball w r⊆U:=by
    intro x hx w hw v hv
    apply hLU
    apply closedBall_subset_cthickening hx a
    rw[mem_closedBall] at hw ⊢
    exact (dist_triangle v w x).trans (by linarith[show dist v w<r from hv])
  have hder:∀k'∈ball k ε,∀x∈S,∀w∈closedBall x r,
      ‖deriv (fn k') w-deriv (fn k) x‖≤‖deriv (fn k) x‖/2:=by
    intro k' hk' x hx w hw
    have h1:=actual_Tan_deriv_difference hU k k' hr (hBallU x hx w hw)
    have hkdist:‖k'-k‖<ε:=by simpa[dist_eq_norm] using hk'
    have h2:‖deriv (fn k') w-deriv (fn k) w‖<m/8:=by
      refine h1.trans_lt ?_
      apply (div_lt_iff₀ hr).2
      change ‖k'-k‖ < m*r/16 at hkdist
      linarith
    have h3:‖deriv (fn k) w-deriv (fn k) x‖<m/4:=by
      simpa[dist_eq_norm] using hδD w (hDisk x hx hw) x (hSL hx)
        ((show dist w x≤r from hw).trans_lt hrδ)
    have ht:=norm_sub_le_norm_sub_add_norm_sub (deriv (fn k') w) (deriv (fn k) w) (deriv (fn k) x)
    linarith[hmle x hx]
  have hPoss:∀k'∈ball k ε,∀x∈S,
      ∃w∈ball x (r/2),fn k' w=fn k x ∧
       ∀v∈closedBall x r,fn k' v=fn k x→v=w:=by
    intro k' hk' x hx
    have hA:AnalyticOnNhd ℂ (fn k') (closedBall x r):=
      ((fn_diff k').1.analyticOnNhd hU).mono ((hDisk x hx).trans hLU)
    have hn:deriv (fn k) x≠0:=norm_pos_iff.1 (hm.trans_le (hmle x hx))
    have hclose:‖fn k' x-fn k x‖<‖deriv (fn k) x‖*r/4:=by
      have h1:=fn_sub_le k' k (subset_closure (hSU hx))
      have h2:‖k'-k‖<ε:=by simpa[dist_eq_norm] using hk'
      refine h1.trans_lt (h2.trans_le ?_)
      dsimp[ε];nlinarith[hmle x hx]
    exact actual_disk_match_unique hr hn hA (hder k' hk' x hx) hclose
  let H(p:Tan d U × ℂ):ℂ:=if hp:p.1∈ball k ε ∧ p.2∈S then
    (hPoss p.1 hp.1 p.2 hp.2).choose else 0
  have hH:∀k'∈ball k ε,∀x∈S,H (k',x)∈ball x (r/2)∧
      fn k' (H (k',x))=fn k x∧
      (∀v∈closedBall x r,fn k' v=fn k x→v=H (k',x)):=by
    intro k' hk' x hx
    dsimp[H];rw[dif_pos ⟨hk',hx⟩]
    exact (hPoss k' hk' x hx).choose_spec
  refine ⟨S,r,ε,H,hSc,hKS,hSU,hr,hε,fun x hx=>(hDisk x hx).trans hLU,hH,?_,?_⟩
  · intro x hx
    exact ((hH k (mem_ball_self hε) x hx).2.2 x (mem_closedBall_self hr.le) rfl).symm
  · intro p hp
    obtain ⟨hp1,hp2⟩:=hp
    have hpS:p.2∈S:=interior_subset hp2
    let w:=H p
    have hW: w∈ball p.2 (r/2):=(hH p.1 hp1 p.2 hpS).1
    have hWe:fn p.1 w=fn k p.2:=(hH p.1 hp1 p.2 hpS).2.1
    have hwc:w∈closedBall p.2 r:=ball_subset_closedBall (ball_subset_ball (by linarith) hW)
    have hwU:=hLU (hDisk p.2 hpS hwc)
    have hwD:deriv (fn p.1) w≠0:=by
      intro he
      have h:=hder p.1 hp1 p.2 hpS w hwc
      rw[he,zero_sub,norm_neg] at h
      linarith[hmle p.2 hpS]
    obtain ⟨ξ,hξ,hξw,hEq⟩:=actual_joint_inverse_branch hd hU h0 p.1 hwU hwD
    let J(q:Tan d U × ℂ):Tan d U × ℂ:=(q.1,fn k q.2)
    have hJp:J p=(p.1,fn p.1 w):=by simp[J,hWe]
    have hJa:AnalyticAt ℂ J p:=analyticAt_fst.prod
      (((fn_diff k).1.analyticAt (hU.mem_nhds (hSU hpS))).comp analyticAt_snd)
    have hξat:AnalyticAt ℂ ξ (J p):=hJp.symm ▸ hξ
    have hξa:AnalyticAt ℂ (ξ∘J) p:=hξat.comp hJa
    have hξHp:(ξ∘J) p=w:=by simp[Function.comp_apply,hJp,hξw]
    have hCurve:Tendsto (fun q=>(J q,(ξ∘J) q)) (𝓝 p) (𝓝 ((p.1,fn p.1 w),w)):=by
      rw[←hJp,←hξHp]
      exact (hJa.continuousAt.prodMk hξa.continuousAt).tendsto
    have hMatch:∀ᶠ q in 𝓝 p,fn q.1 ((ξ∘J) q)=fn k q.2:=by
      filter_upwards[hCurve.eventually hEq] with q hq
      exact hq.2 rfl
    have hRoom:∀ᶠ q in 𝓝 p,(ξ∘J) q∈closedBall q.2 r:=by
      have hT:ContinuousAt (fun q=>dist ((ξ∘J) q) q.2) p:=
        hξa.continuousAt.dist continuous_snd.continuousAt
      have hb:dist ((ξ∘J) p) p.2<r:=by rw[hξHp];linarith[show dist w p.2<r/2 from hW]
      exact (hT.tendsto.eventually_mem (Iio_mem_nhds hb)).mono fun q hq=>le_of_lt hq
    have hMem:∀ᶠ q in 𝓝 p,q.1∈ball k ε∧q.2∈S:=by
      have hN:ball k ε×ˢinterior S∈𝓝 p:=
        (isOpen_ball.prod isOpen_interior).mem_nhds ⟨hp1,hp2⟩
      filter_upwards [hN] with q hq
      exact ⟨hq.1,interior_subset hq.2⟩
    have hSame:(ξ∘J)=ᶠ[𝓝 p] H:=by
      filter_upwards[hMem,hRoom,hMatch] with q hq hqr hqm
      exact (hH q.1 hq.1 q.2 hq.2).2.2 _ hqr hqm
    exact hξa.congr hSame

end GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
