/- Strong B10 geometric piece inclusion, allowing prescribed inner
radii: sufficiently deep descendants enter narrower child collars
by the genuine B9 depth estimate. Vertical ordinary paths are
controlled using the same unrotated physical exterior chart. -/
module
public import GeneralMultibrot.ActualPhaseAB10SuffixCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3000000

lemma tower_period_dvd {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n m:ℕ):
    T.p n∣T.p (n+m):=by
  induction m with
  | zero=>simp
  | succ m ih=>exact ih.trans (dvd_mul_right _ _)

theorem actual_uniform_prefix_collar_inclusion {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)(hδ:0<δ)(hγ:0<γ)
    {r s L:ℝ}(hr:1<r)(hs:1<s)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃depth:ℕ,0<depth∧∀n l (a:Fin (T.p (n+l))) j,depth≤j→
      roundInside (T.K (n+j) (T.residue n l a j)) (T.θ (n+j) (T.residue n l a j)) s⊆
      roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) r:=by
  obtain ⟨depth,hD,hDeep⟩:=M.actual_residue_deep_ordinary_inclusion hc hδ hγ hr hs hL0 hL
  refine ⟨depth,hD,fun n l a j hj=>?_⟩
  let z:=T.residue n l a j
  have he:T.residue n j z 0=T.residue n l a 0:=Fin.ext (by
    change (a.val%T.p (n+j))%T.p n=a.val%T.p n
    exact Nat.mod_mod_of_dvd _ (tower_period_dvd T n j))
  have H:=hDeep j hj n z
  rwa[he] at H

theorem actual_local_piece_in_deep_descendant_piece {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)
    {n l m:ℕ}(a:Fin (T.p (n+l)))
    {t aChild rO rI:ℝ}(hiR:rI≤R₀)
    (hLocal:Lower (T.K (n+m) (T.residue n l a m)) (T.P (n+m) (T.idx (n+m) (T.residue n l a m))) t⊆
      roundInside (T.K (n+m) (T.residue n l a m)) (T.θ (n+m) (T.residue n l a m)) R₀)
    (hOuter:Lower (T.K (n+m) (T.residue n l a m)) (T.P (n+m) (T.idx (n+m) (T.residue n l a m))) t⊆
      roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) rO)
    (hAt:∀v:Fin (T.p (n+l)),roundInside (T.K (n+l) v) (T.θ (n+l) v) rI⊆
      roundInside (T.K (n+m) (T.residue n l v m)) (T.θ (n+m) (T.residue n l v m)) R₀)
    (hDown:∀v:Fin (T.p (n+l)),roundInside (T.K (n+l) v) (T.θ (n+l) v) rI⊆
      roundInside (T.K (n+m+1) (T.residue n l v (m+1))) (T.θ (n+m+1) (T.residue n l v (m+1))) aChild):
    PhysicalLowPiece (T.K (n+m) (T.residue n l a m))
      (T.P (n+m) (T.idx (n+m) (T.residue n l a m))) t
      (fun j:Fin (T.q (n+m))=>T.K (n+m+1) (T.child (n+m) (T.residue n l a m) j))
      (fun j:Fin (T.q (n+m))=>T.θ (n+m+1) (T.child (n+m) (T.residue n l a m) j)) aChild
      ⊆descendantPiece T n l a rO rI:=by
  intro z hz
  refine ⟨hOuter hz.1,?_⟩
  intro H
  obtain ⟨v,hv⟩:=mem_iUnion.1 H
  by_cases hEq:T.residue n l v.val m=T.residue n l a m
  · obtain ⟨k,hk⟩:=T.residue_child n l v.val m
    have hC:=hDown v.val hv
    rw[←hk,hEq] at hC
    exact hz.2 (mem_iUnion.2 ⟨k,hC⟩)
  · have hp:0<n+m:=by
      by_contra! hn
      have hm0:m=0:=by omega
      subst m
      exact hEq v.property
    exact disjoint_left.1 (M.positive_level_collars hp (Ne.symm hEq))
      (hLocal hz.1) (hAt v.val hv)

/-- A genuine ordinary point between two specified exterior
radii belongs to the chosen ancestor piece, provided the younger
collars inside its level are strictly below its lower radius. -/
theorem actual_ordinary_band_in_descendant_piece {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)
    {n l m:ℕ}(a:Fin (T.p (n+l)))
    {rlo rhi rO rI:ℝ}(hrhi:rhi≤R₀)
    (hOuter:roundInside (T.K (n+m) (T.residue n l a m)) (T.θ (n+m) (T.residue n l a m)) rhi⊆
      roundInside (T.K n (T.residue n l a 0)) (T.θ n (T.residue n l a 0)) rO)
    (hAt:∀v:Fin (T.p (n+l)),roundInside (T.K (n+l) v) (T.θ (n+l) v) rI⊆
      roundInside (T.K (n+m) (T.residue n l v m)) (T.θ (n+m) (T.residue n l v m)) R₀)
    (hDeep:∀v:Fin (T.p (n+l)),roundInside (T.K (n+l) v) (T.θ (n+l) v) rI⊆
      roundInside (T.K (n+m) (T.residue n l v m)) (T.θ (n+m) (T.residue n l v m)) rlo)
    {z:ℂ}(hz0:0<z.im)(hLo:rlo≤Real.exp (2*Real.pi*z.im))(hHi:Real.exp (2*Real.pi*z.im)<rhi):
    ordinaryPx (T.φ (n+m) (T.residue n l a m)) z∈descendantPiece T n l a rO rI:=by
  let i:=T.residue n l a m
  let w:=ordinaryPx (T.φ (n+m) i) z
  have hArg:1<‖exp (-2*(Real.pi:ℂ)*I*z)‖:=by
    rw[ordinaryPx_norm_arg];exact Real.one_lt_exp_iff.2 (by positivity)
  have hwOff:w∉T.K (n+m) i:=(T.exterior (n+m) i).phi_maps hArg
  have hwNorm:‖T.θ (n+m) i w‖=Real.exp (2*Real.pi*z.im):=ordinaryPx_theta_norm (T.exterior (n+m) i) hz0
  have hw: w∈roundInside (T.K (n+m) i) (T.θ (n+m) i) rhi:=
    Or.inr ⟨hwOff,by rw[hwNorm];exact hHi⟩
  refine ⟨hOuter hw,?_⟩
  intro H
  obtain ⟨v,hv⟩:=mem_iUnion.1 H
  by_cases hEq:T.residue n l v.val m=i
  · have H':=hDeep v.val hv
    rw[hEq] at H'
    rcases H' with H'|H'
    · exact hwOff H'
    · exact not_lt_of_ge (by rw[hwNorm];exact hLo) H'.2
  · have hp:0<n+m:=by
      by_contra! hn
      have hm0:m=0:=by omega
      subst m
      exact hEq v.property
    exact disjoint_left.1 (M.positive_level_collars hp (Ne.symm hEq))
      (round_radius_mono hrhi hw) (hAt v.val hv)

/-- Without a depth requirement the same-radius ordinary collar
is still contained in any earlier ancestor. -/
theorem actual_descendant_collar_mono {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)
    {n l m:ℕ}(hm:m≤l)(v:Fin (T.p (n+l))){r s:ℝ}(hrs:r≤s):
    roundInside (T.K (n+l) v) (T.θ (n+l) v) r⊆
      roundInside (T.K (n+m) (T.residue n l v m)) (T.θ (n+m) (T.residue n l v m)) s:=by
  have H:=actual_residue_between T M n l v hm
  rw[T.residue_last n l v] at H
  exact (actual_round_inside_mono (T.flower_geometry hc (n+l) v).1 H
    (T.exterior (n+l) v) (T.exterior (n+m) (T.residue n l v m))).trans (round_radius_mono hrs)

end GeneralMultibrot.ActualPhaseAB10
