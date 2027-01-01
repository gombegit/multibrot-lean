/- Genuine disk semi-conjugacy and exact derivative at zero
for all physical attracting parameters, including centers. -/
module
public import GeneralMultibrot.UnboundedMovingCircleIterate
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open ActualBasinBlaschke AttractingBasinImmediate FatouComponentCover CenterBasinChart
open LittleCycleDynamics BasinBlaschkeReal
set_option maxHeartbeats 1800000

theorem Family.disk_maps {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    MapsTo (F.returnMap s) (ball 0 1) (ball 0 1):=by
  intro z hz
  have h:‖F.v s‖<1:=(F.data s).2.1
  have hu:‖F.u s‖<1:=(F.data s).1
  have hIn:=m_maps hu hz
  unfold Family.returnMap
  apply m_maps (by simpa using h)
  rw [mem_ball_zero_iff,norm_mul,(F.data s).2.2.1,one_mul,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hIn) (by omega)

theorem Family.disk_semi {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H)
    (z:ℂ)(hz:z∈ball 0 1):
    (criticalIter d (s:ℂ))^[p] ((F.G s).ψ z)=(F.G s).ψ (F.returnMap s z):=by
  obtain ⟨_,_,_,_,hc,hU,hmin⟩:=actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  have hIn:(F.G s).ψ z∈fatouComponent d s s:=(F.G s).ψbij.mapsTo hz
  have hW := mem_image_of_mem ((criticalIter d (s:ℂ))^[p]) hIn
  change (criticalIter d (s:ℂ))^[p] '' fatouComponent d s s=fatouComponent d s s at hU
  rw [hU] at hW
  have hEq: (F.G s).φ ((criticalIter d (s:ℂ))^[p] ((F.G s).ψ z))=F.returnMap s z:=(F.data s).2.2.2.2.2.2 z hz
  rw [←hEq,(F.G s).inv.2 hW]

theorem Family.disk_iterate_semi {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H)
    (q:ℕ)(z:ℂ)(hz:z∈ball 0 1):
    (criticalIter d (s:ℂ))^[p*q] ((F.G s).ψ z)=(F.G s).ψ ((F.returnMap s)^[q] z):=by
  rw [iterate_mul]
  induction q with
  | zero=>rfl
  | succ q ih=>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    exact F.disk_semi hd s _ ((F.disk_maps hd s).iterate q hz)

theorem Family.disk_zero {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    F.returnMap s 0=0:=by
  have h:=F.disk_semi hd s 0 (mem_ball_self one_pos)
  have he:(criticalIter d (s:ℂ))^[p] ((F.G s).ψ 0)=(F.G s).ψ 0:=calc
    _=(criticalIter d (s:ℂ))^[p] (F.a s):=congrArg _ (F.G s).ψ0
    _=F.a s:=(F.a_spec s).2.1.periodic.2
    _=(F.G s).ψ 0:=(F.G s).ψ0.symm
  exact (F.G s).ψbij.injOn (F.disk_maps hd s (mem_ball_self one_pos)) (mem_ball_self one_pos) (h.symm.trans he)

theorem Family.disk_holo {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    DifferentiableOn ℂ (F.returnMap s) (ball 0 1):=by
  let U:=fatouComponent d s s
  let G:=F.G s
  let R:ℂ→ℂ:=(criticalIter d (s:ℂ))^[p]
  obtain ⟨_,_,_,_,hc,hU,hmin⟩:=actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
  have hRm:MapsTo R U U:=by
    intro z hz
    have h:=mem_image_of_mem R hz
    change R '' U=U at hU
    rwa [hU] at h
  have hH:DifferentiableOn ℂ (G.φ ∘ R ∘ G.ψ) (ball 0 1):=
    G.normφ.differentiableOn.comp ((iterate_holo d (s:ℂ) p).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
      (hRm.comp G.ψbij.mapsTo)
  apply hH.congr
  exact fun z hz=>(F.data s).2.2.2.2.2.2 z hz |>.symm

theorem Family.disk_zero_deriv {d p:ℕ} (hd:2≤d) {H:Set ℂ}(F:Family d p H)(s:H):
    deriv (F.returnMap s) 0=cycleMultiplier d (s:ℂ) (F.a s) p:=by
  let G:=F.G s
  let R:ℂ→ℂ:=(criticalIter d (s:ℂ))^[p]
  have hEq:(G.φ ∘ R ∘ G.ψ)=ᶠ[𝓝 (0:ℂ)] F.returnMap s:=
    (show ∀ᶠ z:ℂ in 𝓝 0,z∈ball 0 1 from ball_mem_nhds _ one_pos).mono
      fun z hz=>(F.data s).2.2.2.2.2.2 z hz
  rw [←hEq.deriv_eq,chart_multiplier (fatouComponent_isOpen d s s) G
    (iterate_holo d (s:ℂ) p).differentiableOn (F.a_spec s).2.1.periodic.2,
    deriv_iterate_eq_cycleMultiplier]

end GeneralMultibrot.CriticalValueBlaschkeMotion
