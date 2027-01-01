/- A true model-zero chart does not divide by G(0). Work instead
with round disks near the actual unit filled Julia disk and pull
them back by the existing hybrid homeomorphism. This provides the
same ModelChart and strict target/source room needed by the
compact eligible graph, including the zero fiber. -/
module
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
public import GeneralMultibrot.ActualMainCenterStart
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFrameTrap
open GeneralMultibrot.ActualMotionQuasisymmetry
namespace GeneralMultibrot.ActualPrimitiveZeroModelRoomChart
set_option maxHeartbeats 4000000

theorem actual_zero_model_room_chart {d:ℕ}(hd:2≤d){G:ℂ→ℂ}{K O:Set ℂ}
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d 0)
    (hO:IsOpen O)(hKO:K⊆O)(hG:ContinuousOn G O)
    (hConj:∀z∈O,J (G z)=(J z)^d)(floor:ℝ):
    ∃X:ModelChart G K O,∃L:ℝ,0<L∧floor<L∧closure X.Q⊆O∧
      (∀z∈closure X.Q,‖G z‖≤L/4):=by
  have hJu:J ''K=closedBall (0:ℂ) 1:=hJ.trans (actual_zero_filled_disk hd)
  have hK:K=J.symm ''closedBall (0:ℂ) 1:=by rw[←hJu,image_image];simp[Function.comp_def]
  have hC:closedBall (0:ℂ) 1⊆J ''O:=hJu ▸ image_mono hKO
  obtain ⟨ε,hε,hεO⟩:=(isCompact_closedBall (0:ℂ) 1).exists_cthickening_subset_open
    (J.isOpenMap O hO) hC
  let R:ℝ:=1+ε
  have hR:1<R:=by dsimp[R];linarith
  have hRO:closedBall (0:ℂ) R⊆J ''O:=by
    rw[cthickening_closedBall hε.le zero_le_one (0:ℂ),add_comm ε 1] at hεO
    exact hεO
  have hPow:Continuous (fun r:ℝ=>r^d):=continuous_id.pow d
  have hAt:∀ᶠ r in 𝓝[>] (1:ℝ),r^d<R:=
    (hPow.continuousAt.eventually (Iio_mem_nhds (show (1:ℝ)^d<R by simpa using hR))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hrR⟩:=((eventually_mem_set.mpr (self_mem_nhdsWithin (s:=Ioi (1:ℝ)))).and hAt).exists
  have hr1:1<r:=hr
  have hrD:r<r^d:=by
    calc
      r=r^1:=by simp
      _<r^d:=pow_lt_pow_right₀ hr1 (by omega)
  obtain ⟨t,ht,htr⟩:=exists_between hr1
  obtain ⟨u,hru,hu⟩:=exists_between hrD
  let Q:=J.symm ''ball (0:ℂ) (r^d)
  let W:=J.symm ''ball (0:ℂ) u
  let H:=J.symm ''ball (0:ℂ) t
  have hQo:IsOpen Q:=J.symm.isOpenMap _ isOpen_ball
  have hWo:IsOpen W:=J.symm.isOpenMap _ isOpen_ball
  have hHo:IsOpen H:=J.symm.isOpenMap _ isOpen_ball
  have hrD0:0<r^d:=pow_pos (zero_lt_one.trans hr1) _
  have hu0:0<u:=zero_lt_one.trans (hr1.trans hru)
  have ht0:0<t:=zero_lt_one.trans ht
  have hQcl:closure Q=J.symm ''closedBall (0:ℂ) (r^d):=by
    rw[←J.symm.image_closure,closure_ball _ hrD0.ne']
  have hWcl:closure W=J.symm ''closedBall (0:ℂ) u:=by
    rw[←J.symm.image_closure,closure_ball _ hu0.ne']
  have hHcl:closure H=J.symm ''closedBall (0:ℂ) t:=by
    rw[←J.symm.image_closure,closure_ball _ ht0.ne']
  have hQfr:frontier Q=J.symm ''sphere (0:ℂ) (r^d):=by
    rw[←J.symm.image_frontier,frontier_ball _ hrD0.ne']
  have hWfr:frontier W=J.symm ''sphere (0:ℂ) u:=by
    rw[←J.symm.image_frontier,frontier_ball _ hu0.ne']
  have hQc:IsCompact (closure Q):=hQcl.symm ▸ (isCompact_closedBall _ _).image J.symm.continuous
  have hWc:IsCompact (closure W):=hWcl.symm ▸ (isCompact_closedBall _ _).image J.symm.continuous
  have hHc:IsCompact (closure H):=hHcl.symm ▸ (isCompact_closedBall _ _).image J.symm.continuous
  have hQO:closure Q⊆O:=by
    rw[hQcl]
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩:=hRO (closedBall_subset_closedBall hrR.le hw)
    rw[←he,J.symm_apply_apply]
    exact hv
  have hWQ:closure W⊆Q:=hWcl.symm ▸ image_mono (closedBall_subset_ball hu)
  have hHW:closure H⊆W:=hHcl.symm ▸ image_mono (closedBall_subset_ball (htr.trans hru))
  have hWO:closure W⊆O:=hWQ.trans (subset_closure.trans hQO)
  have hKH:K⊆H:=hK.symm ▸ image_mono (closedBall_subset_ball ht)
  have h0H:(0:ℂ)∈H:=⟨0,mem_ball_self ht0,by rw[←hJ0,J.symm_apply_apply,hJ0]⟩
  have hK0:(0:ℂ)∈K:=hK.symm ▸ ⟨0,mem_closedBall_self zero_le_one,by rw[←hJ0,J.symm_apply_apply,hJ0]⟩
  have hG0:G 0=0:=J.injective (by rw[hConj 0 (hKO hK0),hJ0,zero_pow (by omega:d≠0)])
  have hGH:G 0∈H:=by rw[hG0];exact h0H
  have hMap:MapsTo G (closure H) Q:=by
    intro z hz
    have hJz:‖J z‖≤t:=by
      rw[hHcl] at hz
      obtain ⟨w,hw,rfl⟩:=hz
      simpa using (mem_closedBall_zero_iff.1 hw)
    have hzO:z∈O:=hWO (subset_closure (hHW hz))
    refine ⟨J (G z),mem_ball_zero_iff.2 ?_,J.symm_apply_apply _⟩
    rw[hConj z hzO,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hJz _).trans_lt (pow_lt_pow_left₀ htr ht0.le (by omega:d≠0))
  have hFr:MapsTo G (frontier W) (closure Q)ᶜ:=by
    intro z hz hzQ
    have hzO:z∈O:=hWO (frontier_subset_closure hz)
    have hzU:‖J z‖=u:=by
      rw[hWfr] at hz
      obtain ⟨w,hw,rfl⟩:=hz
      simpa[dist_zero_right] using hw
    rw[hQcl] at hzQ
    obtain ⟨w,hw,he⟩:=hzQ
    have he':w=J (G z):=by rw[←he,J.apply_symm_apply]
    rw[he',mem_closedBall_zero_iff,hConj z hzO,norm_pow,hzU] at hw
    exact (not_le_of_gt (pow_lt_pow_left₀ hru (zero_lt_one.trans hr1).le (by omega:d≠0))) hw
  have hQJ:IsJordanCurve (frontier Q):=by
    rw[hQfr]
    exact (TauCeti.isJordanCurve_sphere (0:ℂ) hrD0).image J.symm.continuous.continuousOn J.symm.injective.injOn
  have hQb:IsBounded Q:=hQc.isBounded.subset subset_closure
  have hDomain:IsJordanDomain Q:=⟨hQo,hQJ.isConnected_of_isOpen_of_isBounded hQo hQb,hQb,hQJ⟩
  obtain ⟨φ,hφ,hφd,-⟩:=TauCeti.riemannMapping hQo hDomain.isSimplyConnected hDomain.ne_univ
  let JQ:ℂ≃ₜ↥Q:=Homeomorph.unitBall.trans (hφd.toHomeomorphOfBijOn hQo hφ).symm
  let w:ℂ:=J.symm (1:ℂ)
  have hwQ:w∈Q:=⟨1,mem_ball_zero_iff.2 (by simpa using hr1.trans hrD),rfl⟩
  have hw0:w≠0:=by intro he;have hh:=congrArg J he;simpa[w,hJ0] using hh
  have hHconn:IsPreconnected H:=((convex_ball (0:ℂ) t).isPreconnected).image _ J.symm.continuous.continuousOn
  obtain ⟨η,hη,hRobust⟩:=actual_fixed_trap_robust (G:=G) hQo hWo hHo hWc hHc hHW h0H hGH (hG.mono hWO) hMap hFr
  let X:ModelChart G K O:=⟨Q,W,H,hQo,hQc,hQJ,JQ,w,subset_closure hwQ,hw0,
    hWo,hWc,hWO,hWQ,hHo,hHconn,hHc,hHW,hKH,h0H,hGH,hG.mono hWO,η,hη,hRobust⟩
  obtain ⟨M,hM⟩:=isBounded_iff_forall_norm_le.1 (hQc.image_of_continuousOn (hG.mono hQO)).isBounded
  let L:=max (1+max floor 0) (4*(1+max M 0))
  refine ⟨X,L,by dsimp[L];linarith[le_max_right floor 0,le_max_left (1+max floor 0) (4*(1+max M 0))],
    by dsimp[L];linarith[le_max_left floor 0,le_max_left (1+max floor 0) (4*(1+max M 0))],hQO,?_⟩
  intro z hz
  have hBound:=hM _ (mem_image_of_mem G hz)
  dsimp[L]
  linarith[le_max_left M 0,le_max_right (1+max floor 0) (4*(1+max M 0))]

end GeneralMultibrot.ActualPrimitiveZeroModelRoomChart
