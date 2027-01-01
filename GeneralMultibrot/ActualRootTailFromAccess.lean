/- The physical local upper-half-plane accesses give the exact two
side Tail hypotheses, including their actual terminal point. -/
module
public import GeneralMultibrot.ActualRootPreAdapter
public import GeneralMultibrot.SatelliteLocalEndpointChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteLocalEndpointChart
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

theorem actual_tail_from_access {δ Q vs ε:ℝ}(hδ:0<δ)(hδQ:δ≤Q)(hQ:Q<1)
    {Φ Ψ:ℝ→ℂ→ℂ}{x u:ℝ→ℂ}{ϖ:ℝ→ℝ→ℂ}
    (hChart:∀ q∈Ioc 0 Q,JordanChart (Ψ q)∧EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1))
    (hu:∀ q∈Ioc 0 Q,‖u q‖=1∧x q=Ψ q (u q))
    (hC:ContinuousOn (fun p:ℝ × ℝ=>ϖ p.1 p.2) (Ico 0 δ×ˢIcc 0 1))
    (hNear:∀ q∈Ico 0 δ,∀ t∈Icc (0:ℝ) 1,‖ϖ q t-vs‖<ε)
    (hHp:∀ q∈Ico 0 δ,∀ t∈Ico (0:ℝ) 1,0<(ϖ q t).im)
    (hReal:∀ q∈Ico 0 δ,(ϖ q 1).im=0)
    (hPhys:ContinuousOn (fun p:ℝ × ℝ=>if p.2<1 then Φ p.1 (ϖ p.1 p.2) else x p.1) (Ico 0 δ×ˢIcc 0 1)) :
    Tail Ψ (Φ 0) x vs ε δ ϖ:=by
  refine ⟨hC,hNear,hHp,hReal,?_,?_⟩
  · intro q hq
    have hqQ:q∈Ioc 0 Q:=⟨hq.1,hq.2.le.trans hδQ⟩
    have hql:q<1:=hqQ.2.trans_lt hQ
    have hqD:q∈Ico 0 δ:=⟨hq.1.le,hq.2⟩
    have hOne:ContinuousOn (ϖ q) (Icc 0 1):=
      hC.comp (f:=fun t:ℝ=>(q,t)) (by fun_prop) fun t ht=>⟨hqD,ht⟩
    have hPhysOne:ContinuousOn (fun t=>if t<1 then Φ q (ϖ q t) else x q) (Icc 0 1):=
      hPhys.comp (f:=fun t:ℝ=>(q,t)) (by fun_prop) fun t ht=>⟨hqD,ht⟩
    exact actual_local_endpoint_stop hq.1 hql (hChart q hqQ).1 (hChart q hqQ).2 (hu q hqQ).1 (hu q hqQ).2 hOne
      (hHp q hqD) (hReal q hqD) hPhysOne
  · refine hPhys.congr ?_
    intro p hp
    by_cases h:p.2<1
    · change (if p.2<1 then Phq Ψ (Φ 0) p.1 (ϖ p.1 p.2) else x p.1)=(if p.2<1 then Φ p.1 (ϖ p.1 p.2) else x p.1)
      rw [if_pos h,if_pos h]
      rcases hp.1.1.eq_or_lt with he|he
      · have h0:p.1=0:=he.symm
        simp [Phq,h0]
      · have hqQ:p.1∈Ioc 0 Q:=⟨he,hp.1.2.le.trans hδQ⟩
        rw [Phq,if_neg (not_le.2 he)]
        exact (actual_open_halfplane_alignment he (hqQ.2.trans_lt hQ) (hChart p.1 hqQ).2 (hHp p.1 hp.1 p.2 ⟨hp.2.1,h⟩)).symm
    · simp [h]

end GeneralMultibrot.ActualMotionQuasisymmetry
