/- The ordinary lower strip on every original physical flower
lands in every prescribed true lower physical collar, uniformly.
The exact peripheral lift inherits the genuine low-end filter by
the actual half-strip fibers. -/
module
public import GeneralMultibrot.ActualB8OrdinaryStripLifts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3000000

theorem actual_ordinary_inside_round {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){z:ℂ}(hz:0<z.im){r:ℝ}
    (hR:Real.exp (2*π*z.im)<r):
    ordinaryPx φ z∈roundInside K θ r:=by
  have he:1<‖exp (-2*(π:ℂ)*I*z)‖:=by
    rw[ordinaryPx_norm_arg];exact Real.one_lt_exp_iff.2 (by positivity)
  exact Or.inr ⟨E.phi_maps he,by rw[ordinaryPx_theta_norm E hz];exact hR⟩

theorem actual_tower_ordinary_parent_low {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hB:0<B)(hc:c∈RepellingInfinite d)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {s:ℝ}(hs:0<s)(hsB:s<1/(2*B)):
    ∃θ:ℝ,0<θ∧∀n i,∀z∈S θ,
      ordinaryPx (T.φ n i) z∈Lower (T.K n i) (T.P n (T.idx n i)) s∧
      ∀j:Fin (T.q n),ordinaryPx (T.φ (n+1) (T.child n i j)) z∈Lower (T.K n i) (T.P n (T.idx n i)) s:=by
  let a:=1+Real.exp (-(32*π*Ls^2/s+1))
  have ha:1<a:=by dsimp[a];linarith [Real.exp_pos (-(32*π*Ls^2/s+1))]
  let θ:=Real.log a/(4*π)
  have hθ:0<θ:=div_pos (Real.log_pos ha) (by positivity)
  refine ⟨θ,hθ,?_⟩
  intro n i z hz
  have hExp:Real.exp (2*π*z.im)<a:=by
    rw[←Real.exp_log (zero_lt_one.trans ha)]
    apply Real.exp_lt_exp.2
    have H:=mul_lt_mul_of_pos_left hz.2 (show 0<2*π by positivity)
    have he:2*π*θ=Real.log a/2:=by dsimp[θ];field_simp <;> ring
    rw[he] at H
    linarith[Real.log_pos ha]
  have hCollar:=T.low_contains_ordinary hB hc hs hsB hLs0 hLs n i
  refine ⟨hCollar (actual_ordinary_inside_round (T.exterior n i) hz.1 hExp),?_⟩
  intro j
  apply hCollar
  apply actual_round_inside_mono (T.flower_geometry hc (n+1) (T.child n i j)).1
    (T.child_subset hc n i j) (T.exterior (n+1) (T.child n i j)) (T.exterior n i)
  exact actual_ordinary_inside_round (T.exterior (n+1) (T.child n i j)) hz.1 hExp

theorem actual_tower_ordinary_lift_low {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hB:0<B)(hc:c∈RepellingInfinite d)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {s θ:ℝ}(hs:0<s)(hsB:s<1/(2*B))
    (n:ℕ)(i:Fin (T.p n)){L:ℂ→ℂ}(hLm:MapsTo L (S θ) (S s))
    (hP:∀z∈S θ,T.P n (T.idx n i) (L z)=ordinaryPx (T.φ n i) z):
    ∀ε>0,∃δ>0,∀z∈S θ,z.im<δ→(L z).im<ε:=by
  intro ε hε
  let t:=min ε s/2
  have ht:0<t:=half_pos (lt_min hε hs)
  have htt:t<ε:=by dsimp[t];have H:=min_le_left ε s;linarith
  have hts:t<s:=by dsimp[t];have H:=min_le_right ε s;linarith
  have htB:t<1/(2*B):=hts.trans hsB
  obtain ⟨δ,hδ,hD⟩:=actual_tower_ordinary_parent_low T hB hc hLs0 hLs ht htB
  refine ⟨δ,hδ,?_⟩
  intro z hz hzδ
  have hL:=hD n i z ⟨hz.1,hzδ⟩
  have hOff:ordinaryPx (T.φ n i) z∉T.K n i:=by
    apply (T.exterior n i).phi_maps
    change 1<‖exp (-2*(π:ℂ)*I*z)‖
    rw[ordinaryPx_norm_arg];exact Real.one_lt_exp_iff.2 (by positivity [hz.1])
  rcases hL.1 with h|⟨u,hu,he⟩
  · exact False.elim (hOff h)
  · have hHalf:s<T.h n (T.idx n i)/2:=by
      have H:=T.height_lower hB hc n i
      rw[show (1/(2*B):ℝ)=1/B/2 by ring] at hsB
      linarith
    obtain ⟨k,hk⟩:=T.physical_half_fibers n i u (S_mono (hts.trans hHalf).le hu)
      (L z) (S_mono hHalf.le (hLm hz)) (he.trans (hP _ hz).symm)
    rw[hk]
    simpa using hu.2.trans htt

end GeneralMultibrot.ActualPhaseAB10
