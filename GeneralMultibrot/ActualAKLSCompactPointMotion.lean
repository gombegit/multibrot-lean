/- Move a marked critical value inside one actual open connected
puzzle cell by a genuine global QC correction fixing the entire
complement. No boundary regularity or cell parametrization is needed. -/
module
public import GeneralMultibrot.ActualAKLSLocalCollarCorrection
public import GeneralMultibrot.ActualAKLSPolynomialQCLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualAKLSLocalCollarCorrection GeneralMultibrot.ActualAKLSPolynomialQCLift
open GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualAKLSCompactPointMotion
set_option maxHeartbeats 2200000

def CanMove (U:Set ℂ)(x y:ℂ):Prop:=
  ∃H:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
    NoWanderingDomains.IsQCAnalytic H b∧H x=y∧∀z∉U,H z=z

lemma canMove_refl (U:Set ℂ)(x:ℂ):CanMove U x x:=by
  obtain ⟨b,hb⟩:=qc_affine (a:=1) one_ne_zero 0
  exact ⟨fun z:ℂ=>z,b,by simpa using hb,rfl,fun _ _=>rfl⟩

lemma CanMove.trans {U:Set ℂ}{x y z:ℂ}(h:CanMove U x y)(k:CanMove U y z):CanMove U x z:=by
  obtain ⟨F,bF,hF,hFx,hFU⟩:=h
  obtain ⟨G,bG,hG,hGy,hGU⟩:=k
  obtain ⟨b,hb⟩:=qc_comp hG hF
  exact ⟨G∘F,b,hb,by simp [hFx,hGy],fun v hv=>by simp [hFU v hv,hGU v hv]⟩

lemma CanMove.symm {U:Set ℂ}{x y:ℂ}(h:CanMove U x y):CanMove U y x:=by
  obtain ⟨F,bF,hF,hFx,hFU⟩:=h
  let H:=hF.1.1.homeomorph F
  obtain ⟨b,hb⟩:=hF.inverse_isQCAnalytic
  refine ⟨H.symm,b,hb,?_ ,?_⟩
  · change H.symm y=x
    rw [←hFx,show F x=H x from rfl,H.symm_apply_apply]
  · intro z hz
    apply H.injective
    rw [H.apply_symm_apply]
    exact (hFU z hz).symm

theorem actual_local_qc_point_motion {U:Set ℂ}(hU:IsOpen U){x:ℂ}(hx:x∈U):
    ∃ε>0,∀y∈ball x ε,CanMove U x y:=by
  obtain ⟨r,hr,hR⟩:=Metric.isOpen_iff.1 hU x hx
  let V:=ball x (r/2)
  have hVU:closure V⊆U:=by
    change closure (ball x (r/2))⊆U
    exact ((closure_ball_subset_closedBall).trans
      (closedBall_subset_ball (by linarith: r/2<r))).trans hR
  have hxV:x∈V:=mem_ball_self (half_pos hr)
  have hKV:({x}:Set ℂ)⊆V:=singleton_subset_iff.2 hxV
  have hMap:MapsTo (id:ℂ→ℂ) (closure V) U:=fun _ hz=>hVU hz
  obtain ⟨ε,hε,hMove⟩ := actual_local_analytic_collar_correction
      (m₀:=id) isOpen_univ isOpen_ball isBounded_ball
      (subset_univ _) isCompact_singleton hKV differentiableOn_id injective_id.injOn hMap
  refine ⟨ε,hε,?_⟩
  intro y hy
  let m:ℂ→ℂ:=fun z=>z+(y-x)
  have hm:DifferentiableOn ℂ m univ:=(differentiableOn_id.add_const _)
  have hClose(w:ℂ)(_ :w∈closure V):‖m w-id w‖≤ε∧‖deriv m w-deriv id w‖≤ε:=by
    constructor
    · have h: m w-id w=y-x:=by dsimp [m];ring
      rw [h]
      exact (by simpa only [dist_eq_norm] using (mem_ball.1 hy).le)
    · have hd:HasDerivAt m 1 w:=(hasDerivAt_id w).add_const _
      rw [hd.deriv,deriv_id,sub_self,norm_zero]
      exact hε.le
  obtain ⟨H,b,hH,_,hMatch,hOutside⟩:=hMove m hm hClose
  refine ⟨H,b,hH,?_,hOutside⟩
  have h:=hMatch x (mem_singleton x)
  change H x=x+(y-x) at h
  convert h using 1 <;> ring

theorem actual_qc_move_inside_open_component {U:Set ℂ}(hU:IsOpen U)(hUc:IsConnected U)
    {x y:ℂ}(hx:x∈U)(hy:y∈U):CanMove U x y:=by
  letI:ConnectedSpace U:=isConnected_iff_connectedSpace.1 hUc
  let E:Set U:={z:U|CanMove U x z}
  have hEo:IsOpen E:=by
    apply isOpen_iff_mem_nhds.2
    intro z hz
    obtain ⟨ε,hε,hM⟩:=actual_local_qc_point_motion hU z.2
    have hNear : (Subtype.val ⁻¹' ball (z:ℂ) ε : Set U) ∈ 𝓝 z :=
      (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hε)
    apply Filter.mem_of_superset hNear
    intro w hw
    exact (show CanMove U x z from hz).trans (hM w hw)
  have hEco:IsOpen Eᶜ:=by
    apply isOpen_iff_mem_nhds.2
    intro z hz
    obtain ⟨ε,hε,hM⟩:=actual_local_qc_point_motion hU z.2
    have hNear : (Subtype.val ⁻¹' ball (z:ℂ) ε : Set U) ∈ 𝓝 z :=
      (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self hε)
    apply Filter.mem_of_superset hNear
    intro w hw hwE
    exact hz ((show CanMove U x w from hwE).trans (hM w hw).symm)
  have hEall:E=univ:=IsClopen.eq_univ ⟨isOpen_compl_iff.1 hEco,hEo⟩ ⟨⟨x,hx⟩,canMove_refl U x⟩
  have he:(⟨y,hy⟩:U)∈E:=hEall.symm ▸ mem_univ _
  exact he

end GeneralMultibrot.ActualAKLSCompactPointMotion
