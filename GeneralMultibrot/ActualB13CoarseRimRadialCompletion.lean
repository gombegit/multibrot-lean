/-  At the coarse terminal rim (height ye) and its inner
radial start (height ya), use the SAME selected native label
and deck integer in the SAME actual universal disk. The physical
chart radial followed by any completion at ya is homotopic to
any completion at ye. No physical-endpoint-only lift equality. -/
module
public import GeneralMultibrot.ActualB13CalibratedMetricRadialLift
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.ActualB13FineReferenceBlockAncestry
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_calibrated_coarse_rim_radial_completion
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)
    (n:ℕ)(i:Fin (T.p n)){θ Cref:ℝ}(Q:LocalStrips T n i θ Cref)
    {ya ye r₀ Rχ Λ:ℝ}(hya:0<ya)(hyae:ya≤ye)(hye:ye<θ)
    (hR:0<Rχ)(hΛ:0<Λ)(hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)
    (χ:ℂ≃ₜℂ)(hχ:∀z∉T.K n i,r₀≤‖T.θ n i z‖→χ z=T.θ n i z/(Rχ:ℂ))
    {O:Set ℂ}(hΦc:ContinuousOn Q.Φ 𝔻)(hΦm:MapsTo Q.Φ 𝔻 O)
    (u:Fin (T.q n))(k:ℤ){rA rE:ℝ→ℂ}
    (hA:FullPath 𝔻 (Q.oldLift u ((ya:ℂ)*I+k)) 0 rA)
    (hE:FullPath 𝔻 (Q.oldLift u ((ye:ℂ)*I+k)) 0 rE):
    Lnd O (join (physicalChartRadial χ Λ) (Q.Φ∘rA)) (Q.Φ∘rE):=by
  have hScale:Real.exp (2*Real.pi*(ye-ya))=Λ:=by
    rw[show 2*Real.pi*(ye-ya)=2*Real.pi*ye-2*Real.pi*ya by ring,Real.exp_sub]
    change heightRadius ye/heightRadius ya=Λ
    rw[hYe,hYa]
    field_simp [hR.ne',hΛ.ne']
  have hχ':∀z∉T.K n i,r₀≤‖T.θ n i z‖→χ z=T.θ n i z/(Real.exp (2*Real.pi*ye):ℂ):=by
    intro z hz hNorm
    rw[show Real.exp (2*Real.pi*ye)=Rχ from hYe]
    exact hχ z hz hNorm
  obtain ⟨rad,hrad,hRad⟩:=actual_calibrated_native_metric_radial (T.exterior n i)
    (Φ:=Q.Φ) (L:=Q.oldLift u) hya hyae hye h0a χ hχ'
    (Q.oldDiff u).continuousOn (Q.oldMaps u) (Q.oldProject u) k
  have hrad':FullPath 𝔻 (Q.oldLift u ((ye:ℂ)*I+k)) (Q.oldLift u ((ya:ℂ)*I+k)) rad:=by
    simpa only[add_comm] using hrad
  have hRad':EqOn (Q.Φ∘rad) (physicalChartRadial χ Λ) (Icc 0 1):=by
    simpa only[hScale] using hRad
  have H:=actual_convex_projection_class (convex_ball (0:ℂ) 1) hΦc hΦm (hrad'.cat hA) hE
  rw[comp_join_eq] at H
  exact H.congr (fun t ht=>by
    by_cases h:t≤1/2
    · simp only[join,if_pos h]
      exact hRad' ⟨by linarith[ht.1],by linarith⟩
    · simp only[join,if_neg h]) (fun _ _=>rfl)

/-- Attach the actual high reference preserving the chosen native
deck start at ye while replacing its inner completion by the
literal chart radial plus a completed tail at ya. -/
theorem actual_coarse_rim_extend_reference
    {O:Set ℂ}{p b x:ℂ}{ω rad qA qE H:ℝ→ℂ}
    (W:FullPath O p b ω)(Q:FullPath O b x qE)
    (hRad:Lnd O (join rad qA) qE)
    (hOld:Lnd O (join ω qE) H):
    Lnd O (join ω (join rad qA)) H:=by
  exact (W.refl_class.cat hRad (W.2.2.2.trans (hRad.ends.1.trans Q.2.2.1).symm)).trans hOld

end GeneralMultibrot.ActualNormalizedFilledEnd
