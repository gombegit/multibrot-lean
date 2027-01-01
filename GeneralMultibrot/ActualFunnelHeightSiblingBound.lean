/- True uniform upper annular height from a nearby marked sibling.
The proof measures only the portion of each genuine winding loop
inside a fixed ball. No bound on the diameter of the entire collar
or of any thin exterior pocket is needed. -/
module
public import GeneralMultibrot.ActualRingBallArc
public import GeneralMultibrot.ActualFunnelHorizontalWinding
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal
@[expose] public section
noncomputable section
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.ActualFiniteStripBandLifts
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 3500000

theorem actual_funnel_height_sibling_bound {K Y D:Set ℂ}{φ θ P:ℂ→ ℂ}{h height:ℝ}
    (hHeight:0<height)(hHeightHalf:height≤h/2)
    (hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)(A:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hD:TauCeti.IsJordanDomain D)(hPD:MapsTo P (S height) D)
    (hFib:∀z∈S height,∀w∈S height,P z=P w→ ∃n:ℤ,w=z+n)
    {a b p:ℂ}(ha:a∈K)(hb:b∈K)(hp:p∉D)
    {s R:ℝ}(hs:0<s)(hR:0≤R)
    (hSpan:s/2≤dist a b)(hNear:dist a p≤R*s):
    height≤16*π*(R+1/2)^2:=by
  have hh:0<h:=A.af.h_pos
  have hab:a≠b:=by intro H;rw [H,dist_self] at hSpan;linarith
  have hPBand:DifferentiableOn ℂ P (extendedBand 0 height):=
    A.af.diff.mono (extendedBand_strip le_rfl (hHeightHalf.trans (half_lt_self hh).le))
  have hInject:InjOn P (fundamentalBand 0 height):=by
    intro z hz w hw he
    have hzS: z∈S height:=extendedBand_strip le_rfl le_rfl (fundamentalBand_sub _ _ hz)
    have hwS: w∈S height:=extendedBand_strip le_rfl le_rfl (fundamentalBand_sub _ _ hw)
    obtain ⟨n,hn⟩:=hFib z hzS w hwS he
    have H:w.re=z.re+(n:ℝ):=by simpa using congrArg Complex.re hn
    have h1:(-1:ℤ)<n:=by exact_mod_cast (show (-1:ℝ)<(n:ℝ) by linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2])
    have h2:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [hz.1.1,hz.1.2,hw.1.1,hw.1.2])
    have hn0:n=0:=by omega
    simpa [hn0] using hn.symm
  have hBallR:0<(R+1/2)*s:=mul_pos (by linarith) hs
  have hL:0<s/4:=by positivity
  have hLength:∀y∈Ioo (0:ℝ) height,ENNReal.ofReal (s/4)≤∫⁻x in Ico (0:ℝ) 1,
      (ball a ((R+1/2)*s)).indicator (fun _=>(1:ℝ≥0∞)) (P ((x:ℂ)+(y:ℂ)*I))*
        ‖deriv P ((x:ℂ)+(y:ℂ)*I)‖ₑ:=by
    intro y hy
    let g:ℝ→ ℂ:=fun x=>((x:ℂ)+(y:ℂ)*I)
    let γ:ℝ→ ℂ:=P∘g
    let γ':ℝ→ ℂ:=fun x=>deriv P (g x)
    have hgHalf:MapsTo g univ (S height):=by
      intro x hx
      simpa [g,S,Complex.add_im,Complex.mul_im] using hy
    have hgFull:MapsTo g univ (S h):=hgHalf.mono_right (S_mono (hHeightHalf.trans (half_lt_self hh).le))
    have hgc:Continuous g:=by dsimp[g];fun_prop
    have hγ:ContinuousOn γ (Icc 0 1):=A.af.diff.continuousOn.comp hgc.continuousOn
      (hgFull.mono_left (subset_univ _))
    have hγ':ContinuousOn γ' (Icc 0 1):=
      ((A.af.diff.analyticOnNhd (isOpen_S h)).deriv.continuousOn).comp hgc.continuousOn
        (hgFull.mono_left (subset_univ _))
    have hDerivative:∀t∈Icc (0:ℝ) 1,HasDerivAt γ (γ' t) t:=by
      intro t ht
      have hS:g t∈S h:=hgFull (mem_univ _)
      have H:=((A.af.diff.differentiableAt (isOpen_S h |>.mem_nhds hS)).hasDerivAt).comp
        (t:ℂ) ((hasDerivAt_id (t:ℂ)).add_const ((y:ℂ)*I))
      simpa [γ,γ',g,Function.comp_def] using H.comp_ofReal
    have h01:γ 0=γ 1:=by
      have hE:g 1=g 0+1:=by simp[g,add_comm]
      change P (g 0)=P (g 1)
      rw [hE,A.af.period _ (hgFull (mem_univ _))]
    have hWa:=actual_horizontal_end_winding_nonzero hY E A hy.1 ((hy.2.trans_le hHeightHalf).trans (half_lt_self hh)) ha
    have hWb:=actual_horizontal_end_winding_nonzero hY E A hy.1 ((hy.2.trans_le hHeightHalf).trans (half_lt_self hh)) hb
    have hγD:MapsTo γ (Icc 0 1) D:=fun x hx=>hPD (hgHalf (mem_univ x))
    have hWp:=actual_bounded_collar_wind_zero hD hγ h01 hγD hp
    have hW:wind γ a≠wind γ p:=by rw [hWp];exact hWa
    obtain ⟨t₀,h₀,u,hu,hEq⟩:=actual_loop_crosses_wind_segment hγ h01 hW
    have hNear':dist (γ t₀) a≤R*s:=by
      rw [hEq,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu.1]
      rw [←dist_eq_norm]
      exact ((mul_le_of_le_one_left (dist_nonneg) hu.2)).trans (by rwa [dist_comm])
    obtain ⟨x,hx,z,hz,hPhysical⟩:=actual_loop_wind_span hγ h01 hab hWa hWb
    have H:=actual_ring_weighted_loop_length hγ hγ' hDerivative (half_pos hs) h₀ hx hz hNear' (hSpan.trans hPhysical)
    convert H using 1
    · ring
    · congr 1
      funext t
      have H:(R+1/2)*s=R*s+s/2:=by ring
      rw [H];rfl
  have H:=actual_embedded_ring_height_bound (a:=0) (b:=height) (R:=(R+1/2)*s) (L:=s/4)
    hHeight hBallR hL hPBand hInject a hLength
  rw [sub_zero,show (s/4)^2*height=(s^2/16)*height by ring,
    show π*((R+1/2)*s)^2=(s^2/16)*(16*π*(R+1/2)^2) by ring] at H
  exact (mul_le_mul_iff_right₀ (show 0<s^2/16 by positivity)).1 H

end GeneralMultibrot.ActualCircleEnergySeparation
