/- Source only. An ordinary parent turn has a nonzero actual
winding about any point inside sibling flower. A loop wholly in
the selected child's genuine Jordan collar has zero winding
there. Thus parent deck shift cannot be erased by replacing it
with a selected child's peripheral turn. -/
module
public import GeneralMultibrot.ActualFunnelHorizontalWinding
public import GeneralMultibrot.ActualB13MetricShiftedCrossStart
public import GeneralMultibrot.ActualB13LandedPathClassOperations
public import GeneralMultibrot.ActualB13TowerTerminalGeometry
public import GeneralMultibrot.ActualPhaseAB10PostcriticalClass
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate
open GeneralMultibrot GeneralMultibrot.CanonicalWinding GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip (exterior_log_increment half)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 2000000

theorem actual_parent_ordinary_one_turn_wind
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {z a:ℂ}(hz:0<z.im)(ha:a∈K):
    wind (ordinaryHorizontalLoop φ z 1) a = -1:=by
  obtain ⟨lam,hLam,hInf⟩:=E.phi_norm
  obtain ⟨M,hMd,hMe,hMp⟩:=exterior_log_increment E.phi_diff
    (fun u hu H=>E.phi_maps hu (H ▸ ha)) hLam hInf
  let u:ℝ→ℂ:=fun t=>-2*(π:ℂ)*I*(z+(t:ℂ))
  have huc:Continuous u:=by dsimp[u];fun_prop
  have hu:MapsTo u I₁ half:=by
    intro t ht
    change 0<(u t).re
    have he:(u t).re=2*π*z.im:=by simp[u,mul_re,mul_im]
    rw[he]
    positivity
  let L:=M∘u
  have hLc:ContinuousOn L I₁:=hMd.continuousOn.comp huc.continuousOn hu
  have hE:∀t∈I₁,exp (L t)=ordinaryHorizontalLoop φ z 1 t-a:=by
    intro t ht
    change exp (M (u t)) = _
    rw[hMe _ (hu ht)]
    simp[ordinaryHorizontalLoop,ordinaryPx,u]
  have h:=wind_eq hLc hE
  have he:u 1=u 0-2*π*I:=by dsimp[u];push_cast;ring
  have hΔ:L 1-L 0=-(2*π*I):=by
    change M (u 1)-M (u 0)=_
    have hP:=hMp _ (hu oI)
    rw[show u 1+2*π*I=u 0 by rw[he];ring] at hP
    linear_combination -hP
  rw[hΔ] at h
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -h

/-- Same-class comparison of closed actual paths yields ordinary
winding invariance. The full endpoint condition is essential;
a genuinely punctured landing tail would not satisfy it. -/
theorem actual_closed_landed_class_preserves_wind
    {Y:Set ℂ}{g h:ℝ→ℂ}(S:Lnd Y g h)(hClose:g 0=g 1)(hEnd:g 1∈Y)
    {a:ℂ}(ha:a∉Y):wind g a=wind h a:=by
  obtain ⟨F,hFc,hFm,hFe,hFs⟩:=S.full_square hEnd
  let G:ℂ→ℂ:=fun z=>F (z.re,z.im)
  have hG:ContinuousOn G (I₁×ℂI₁):=
    hFc.comp (by fun_prop) (fun z hz=>hz)
  have hGM:MapsTo G (I₁×ℂI₁) Y:=fun z hz=>hFm hz
  have H:FreeHtpy Y g h:=by
    refine ⟨G,hG,hGM,?_,?_,?_⟩
    · intro t ht;simpa[G,mul_re,mul_im] using (hFe t ht).1
    · intro t ht;simpa[G,add_re,add_im,mul_re,mul_im] using (hFe t ht).2
    · intro s hs
      have hEq:F (s,1)=F (s,0):=(hFs s hs).2.trans (hClose.symm.trans (hFs s hs).1.symm)
      simpa[G,add_re,add_im] using hEq
  exact H.wind_eq ha

theorem actual_parent_turn_cannot_be_child_peripheral
    {K U Y:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {z a:ℂ}(hz:0<z.im)(ha:a∈K)(hU:TauCeti.IsJordanDomain U)(haU:a∉U)(haY:a∉Y)
    {g:ℝ→ℂ}(G:FullPath U (g 0) (g 0) g)
    (hEnd:ordinaryHorizontalLoop φ z 1 1∈Y):
    ¬Lnd Y (ordinaryHorizontalLoop φ z 1) g:=by
  intro S
  have hClose:ordinaryHorizontalLoop φ z 1 0=ordinaryHorizontalLoop φ z 1 1:=by
    simp only[ordinaryHorizontalLoop,Complex.ofReal_zero,Complex.ofReal_one,Int.cast_one,zero_mul,add_zero,one_mul]
    simpa only [Int.cast_one] using (ordinaryPx_add_int φ z (1:ℤ)).symm
  have h:=actual_closed_landed_class_preserves_wind S hClose hEnd haY
  rw[actual_parent_ordinary_one_turn_wind E hz ha,
    actual_bounded_collar_wind_zero hU G.1 G.2.2.2.symm G.2.1 haU] at h
  norm_num at h

/-- Actual sibling in the literal bounded metric tower.
The mark is the real critical-orbit point at the sibling phase.
There is no abstract auxiliary puncture in this application. -/
theorem actual_B10_parent_turn_not_child_peripheral
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ θ Cref:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)(hR:1<R)
    (n:ℕ)(i:Fin (T.p n))(j j':Fin (T.q n))(hjj:j≠j')
    (W:LocalStrips T n i θ Cref){z:ℂ}(hz:z∈S θ)
    {g:ℝ→ℂ}(G:FullPath
      (roundInside (T.K (n+1) (T.child n i j)) (T.θ (n+1) (T.child n i j)) R)
      (g 0) (g 0) g):
    ¬Lnd (positivePostcritical d c)ᶜ (ordinaryHorizontalLoop (T.φ n i) z 1) g:=by
  let v:=T.child n i j'
  let a:=criticalOrbit d c (v.val+1)
  have ha:T.K (n+1) v⊆T.K n i:=T.child_subset hc n i j'
  have hMark:a∈T.K (n+1) v:=actual_tower_prefix_point_mem_own_flower T (n+1) v
  have hPa:a∈positivePostcritical d c:=⟨v.val,rfl⟩
  have hOff:a∉roundInside (T.K (n+1) (T.child n i j)) (T.θ (n+1) (T.child n i j)) R:=by
    intro h
    exact disjoint_left.1 (M.siblings n i hjj) h (Or.inl hMark)
  have hEnd:ordinaryHorizontalLoop (T.φ n i) z 1 1∈(positivePostcritical d c)ᶜ:=by
    have h:=W.Φ_avoid_postcritical M hc (W.oldMaps j hz)
    change W.A.Q (W.D.φ (W.p (W.oldLift j z))) ∈ (postcritical d c)ᶜ at h
    rw[W.oldProject j z hz] at h
    simp only[ordinaryHorizontalLoop,Complex.ofReal_one,one_mul,ordinaryPx_add_int]
    exact h
  have hGeo:=T.flower_geometry hc (n+1) (T.child n i j)
  obtain ⟨J,_,_,_⟩:=GeneralMultibrot.ActualDLOldHoleClamp.actual_round_disk_jordan hGeo.1 hGeo.2.1 hGeo.2.2.2.nonempty
    (T.exterior (n+1) (T.child n i j)) hR
  exact actual_parent_turn_cannot_be_child_peripheral (T.exterior n i) hz.1 (ha hMark)
    J hOff (by simpa using hPa) G hEnd

end GeneralMultibrot.ActualNormalizedFilledEnd
