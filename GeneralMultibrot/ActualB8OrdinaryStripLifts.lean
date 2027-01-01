/- The ordinary unrotated exterior of every literal physical
flower lifts to one common low marked strip. Its deck is +1,
by the actual logarithmic mark, not an assumed winding choice. -/
module
public import GeneralMultibrot.ActualB8UniformLowInverse
public import GeneralMultibrot.ActualB10PhysicalSidePaths
public import GeneralMultibrot.CanonicalSingleHoleFibers
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000

theorem actual_deck_one_ordinary_strip_lift {D K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(R:RingCoordinates D K)(hθ:R.theta=θ)
    {ε:ℝ}(hε:0<ε)
    (hOrd:MapsTo (ordinaryPx φ) (S ε) (D\K)):
    ∃L:ℂ→ℂ,DifferentiableOn ℂ L (S ε)∧MapsTo L (S ε) (S R.h)∧
      (∀z∈S ε,R.P (L z)=ordinaryPx φ z)∧
      (∀z∈S ε,L (z+1)=L z+1):=by
  have hArg:MapsTo (fun z:ℂ=>exp (-2*(π:ℂ)*I*z)) (S ε) exterior:=by
    intro z hz
    change 1<‖exp (-2*(π:ℂ)*I*z)‖
    rw[ordinaryPx_norm_arg]
    exact Real.one_lt_exp_iff.2 (by positivity [hz.1])
  have hd:DifferentiableOn ℂ (ordinaryPx φ) (S ε):=
    E.phi_diff.comp (by fun_prop) hArg
  let x:ℂ:=(ε/2:ℝ)*I
  have hx:x∈S ε:=by simp[x,S,hε]
  obtain ⟨u,hu,he⟩:=R.chart.af.surj _ (hOrd hx)
  obtain ⟨L,hLd,hLm,hLproj,hLx⟩:=R.chart.af.lift (S ε) (isOpen_S ε) (convex_S ε)
    (ordinaryPx φ) hd hOrd x hx u hu he
  obtain ⟨l,ld,le,lp⟩:=R.chart.log_mark
  have hExp:∀z∈S ε,exp (l (L z))=exp (-2*(π:ℂ)*I*z):=by
    intro z hz
    rw[le _ (hLm hz),hLproj _ hz,hθ,ordinaryPx,E.left _ (hArg hz)]
  refine ⟨L,hLd,hLm,hLproj,?_⟩
  intro z hz
  have hz1:z+1∈S ε:=by simpa only[Int.cast_one] using add_mem hz (1:ℤ)
  have ho:ordinaryPx φ (z+1)=ordinaryPx φ z:=by simpa only[Int.cast_one] using ordinaryPx_add_int φ z (1:ℤ)
  obtain ⟨n,hn⟩:=R.fibers (L z) (hLm hz) (L (z+1)) (hLm hz1)
    (by rw[hLproj _ hz,hLproj _ hz1,ho])
  have H:=CanonicalWinding.log_unique (convex_S ε).isPreconnected
    (ld.continuousOn.comp hLd.continuousOn hLm)
    (show ContinuousOn (fun z:ℂ=>-2*(π:ℂ)*I*z) (S ε) from by fun_prop)
    hExp hz hz1
  change l (L (z+1))-l (L z)=-2*(π:ℂ)*I*(z+1)- -2*(π:ℂ)*I*z at H
  rw[hn,log_period_int lp (hLm hz)] at H
  have hI:((n:ℂ)-1)*(2*(π:ℂ)*I)=0:=by linear_combination -H
  have hN:(n:ℂ)=1:=sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_right
    (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero))
  have he:n=1:=by exact_mod_cast hN
  simpa[he] using hn

/-- Choose the low physical funnel BEFORE choosing the ordinary
height. Both are uniform, and the lifted strip retains the exact
original peripheral chart P of each phase. -/
theorem actual_tower_uniform_ordinary_strips {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hB:0<B)(hc:c∈RepellingInfinite d)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {smax:ℝ}(hsmax:0<smax):
    ∃s θ:ℝ,0<s∧s<smax∧s<1/(2*B)∧0<θ∧∀n i,
      ∃L:ℂ→ℂ,DifferentiableOn ℂ L (S θ)∧MapsTo L (S θ) (S s)∧
        (∀z∈S θ,T.P n (T.idx n i) (L z)=ordinaryPx (T.φ n i) z)∧
        (∀z∈S θ,L (z+1)=L z+1):=by
  let s:=min smax (1/(4*B))/2
  have hs:0<s:=half_pos (lt_min hsmax (by positivity))
  have hsmax':s<smax:=by dsimp[s];have H:=min_le_left smax (1/(4*B));linarith
  have hsB:s<1/(2*B):=by
    dsimp[s]
    have H:=min_le_right smax (1/(4*B))
    rw[show (1/(4*B):ℝ)=1/B/4 by ring] at H ⊢
    rw[show (1/(2*B):ℝ)=1/B/2 by ring]
    linarith [show 0<1/B by positivity]
  let radius:=1+Real.exp (-(32*π*Ls^2/s+1))
  have hr:1<radius:=by dsimp[radius];linarith [Real.exp_pos (-(32*π*Ls^2/s+1))]
  let θ:=Real.log radius/(4*π)
  have hθ:0<θ:=div_pos (Real.log_pos hr) (by positivity)
  refine ⟨s,θ,hs,hsmax',hsB,hθ,?_⟩
  intro n i
  have hGeo:=T.flower_geometry hc n i
  have hh:= (T.endMark n i).af.h_pos
  have hHalf:s<T.h n (T.idx n i)/2:=by
    have H:=T.height_lower hB hc n i
    rw[show (1/(2*B):ℝ)=1/B/2 by ring] at hsB
    linarith
  obtain ⟨D,hD,hDE,hCollar,_⟩:=actual_sys_uniform_physical_collar
    (T.sys n) (T.idx n i) hGeo.1 hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2
    (T.domain_off n i) (T.exterior n i) (T.endMark n i) hs hHalf hLs0 hLs
  have hIm:T.P n (T.idx n i) '' S s=D\T.K n i:=by
    rw[hDE]
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨Or.inr (mem_image_of_mem _ hu),
        T.domain_off n i ((T.endMark n i).af.maps (S_mono (by linarith) hu))⟩
    · rintro ⟨H,hz⟩
      exact H.resolve_left hz
  obtain ⟨R,hRh,hRP,hRθ⟩:=actual_prescribed_physical_funnel_ring hGeo.1 (T.exterior n i)
    (T.endMark n i) hs (by linarith) hD.isOpen hIm
    (fun z hz w hw he=>T.physical_half_fibers n i z (S_mono hHalf.le hz) w (S_mono hHalf.le hw) he)
  have hOrd:MapsTo (ordinaryPx (T.φ n i)) (S θ) (D\T.K n i):=by
    intro z hz
    let w:=exp (-2*(π:ℂ)*I*z)
    have hN:‖w‖=Real.exp (2*π*z.im):=ordinaryPx_norm_arg z
    have hW:1<‖w‖:=by rw[hN];exact Real.one_lt_exp_iff.2 (by positivity [hz.1])
    have hWR:‖w‖<radius:=by
      rw[hN,←Real.exp_log (zero_lt_one.trans hr)]
      apply Real.exp_lt_exp.2
      have H:=mul_lt_mul_of_pos_left hz.2 (show 0<2*π by positivity)
      have he:2*π*θ=Real.log radius/2:=by dsimp[θ];field_simp <;> ring
      rw[he] at H
      linarith [Real.log_pos hr]
    refine ⟨hCollar (Or.inr ⟨w,⟨hW,hWR⟩,rfl⟩),?_⟩
    exact (T.exterior n i).phi_maps hW
  obtain ⟨L,hLd,hLm,hLp,hLper⟩:=actual_deck_one_ordinary_strip_lift (T.exterior n i) R hRθ hθ hOrd
  refine ⟨L,hLd,?_,?_,hLper⟩
  · rwa[hRh] at hLm
  · rwa[hRP] at hLp

end GeneralMultibrot.ActualPhaseAB10
