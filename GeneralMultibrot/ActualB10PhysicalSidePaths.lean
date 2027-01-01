/- Genuine B10 σ side paths for all physical tower phases. The
chosen old-lift integer shift is retained literally. The terminal
round hole is centered at the actual positive postcritical mark,
and every other child round hole is avoided by true sibling collar
separation. B8 LocalStrips remain an explicit input. -/
module
public import GeneralMultibrot.ActualB10OrdinaryHolePath
public import GeneralMultibrot.ActualPhaseAB10PrescribedBundle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.ActualB10RoundHolePath
open GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedNoWinding (cat cat_zero cat_one)
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualDLOldHoleClamp GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 6500000
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1

/-- Class bound in every larger physical domain, by the actual
disk cover of the bounded open source and its literal path lift.
No connectedness assumption on irrelevant components is needed. -/
theorem bp_mono_bounded {P O:Set ℂ}{L:ℝ}{g:ℝ→ℂ}
    (hP:IsOpen P)(hPb:IsBounded P)(hPO:P⊆O)(h:Bp P L g):Bp O L g:=by
  obtain ⟨p,hp,hp0⟩:=UnboundedPlaneCover.bounded_diskcover_any hP hPb (h.2.1 zero_mem)
  have hU:Univ P p:=⟨hp.diff,hp.maps,hp.der,hp.lift⟩
  have hc:Continuous (fun t:unitInterval=>g t):=
    h.1.comp_continuous continuous_subtype_val (fun t=>t.2)
  obtain ⟨f,hfc,hfm,hfe,hf0⟩:=hU.path_lift hP hc (fun t=>h.2.1 t.2)
    (show ‖(0:ℂ)‖<1 by simp) hp0
  let F:=fun t:ℝ=>if ht:t∈I₁ then f ⟨t,ht⟩ else 0
  have hF (t:ℝ)(ht:t∈I₁):F t=f ⟨t,ht⟩:=dif_pos ht
  have hFc:ContinuousOn F I₁:=by
    apply continuousOn_iff_continuous_restrict.2
    exact hfc.congr (fun t=>(hF t t.2).symm)
  have hFm:MapsTo F I₁ 𝔻:=fun t ht=>mem_ball_zero_iff.2 (by rw[hF t ht];exact hfm ⟨t,ht⟩)
  have hFProj:∀t∈I₁,p (F t)=g t:=fun t ht=>by rw[hF t ht];exact hfe ⟨t,ht⟩
  exact (bp_map hp.diff (hp.maps.mono_right hPO) hFc hFm (h.2.2 p hU F ⟨hFc,hFm,hFProj⟩)).congr hFProj

def orbitMark {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n)):ℂ:=(criticalIter d c)^[i.val+1] 0

theorem actual_orbit_mark_mem_tower_flower {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):orbitMark T n i∈T.K n i:=by
  let j:Fin (T.q n):=⟨0,by have:=(T.qBound n).1;omega⟩
  refine mem_iUnion.2 ⟨j,?_⟩
  change orbitMark T n i∈(criticalIter d c)^[j.val*T.p n+i.val+1] '' littleFill (T.L (n+1))
  exact ⟨0,(T.G (n+1)).zero,by simp[j,orbitMark]⟩

def sidePiece {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(rO c₁ r:ℝ):Set ℂ:=
  roundInside (T.K n i) (T.θ n i) rO\⋃j:Fin (T.q n),
    closedBall (orbitMark T (n+1) (T.child n i j)) (c₁*Metric.diam (T.K (n+1) (T.child n i j))/r)

lemma ordinaryPx_add_int (φ:ℂ→ℂ)(z:ℂ)(k:ℤ):ordinaryPx φ (z+k)=ordinaryPx φ z:=by
  unfold ordinaryPx
  rw[show -2*(π:ℂ)*I*(z+k)=-2*(π:ℂ)*I*z+(-k:ℤ)*(2*π*I) by push_cast;ring,
    exp_add,exp_int_mul_two_pi_mul_I,mul_one]

/-- True σ at a specified old integer shift. The initial disk
part and the terminal physical round-hole path are retained, as
is the straight radial completion to the same original mark.
All constants are uniform throughout the variable-period tower. -/
theorem actual_tower_prescribed_side_paths {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R₀ γ)(hB:0<B)
    (hc:c∈RepellingInfinite d)(hδ:0<δ)(hR₀:1<R₀)
    {θ Cref Ls ya yO r:ℝ}(hθ:0<θ)(ha0:0<ya)(haO:ya<yO)(hOθ:yO≤θ)(hr:1<r)
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃y R₁ R₂ cMax:ℝ,0<y∧y<ya∧1<R₁∧R₁<R₂∧R₂≤R₀∧0<cMax∧
      (∀n i,roundInside (T.K n i) (T.θ n i) R₂⊆Lower (T.K n i) (T.P n (T.idx n i)) (1/(4*B)))∧
      ∀c₁:ℝ,0<c₁→c₁≤cMax→∀kb:ℝ,∃Lb≥(0:ℝ),
        ∀n i (W:LocalStrips T n i θ Cref)(j:Fin (T.q n))(k:ℤ),|(k:ℝ)|≤kb→
        ∀O:Set ℂ,sidePiece T n i (heightRadius yO) c₁ r⊆O→
        let J:=T.child n i j
        let a:=orbitMark T (n+1) J
        let ρ:=c₁*Metric.diam (T.K (n+1) J)
        ∃g g':ℝ→ℂ,
          Pth 𝔻 (W.oldLift j ((ya:ℂ)*I+k)) (W.childLift j ((y:ℂ)*I)) g∧
          Pth (roundInside (T.K (n+1) J) (T.θ (n+1) J) R₂\closedBall a (ρ/r))
            (ordinaryPx (T.φ (n+1) J) ((y:ℂ)*I)) (a+(ρ:ℂ)) g'∧
          (∀t∈I₁,a+(((1-t)*ρ:ℝ):ℂ)∈roundInside (T.K (n+1) J) (T.θ (n+1) J) R₁)∧
          Pth O (ordinaryPx (T.φ n i) ((ya:ℂ)*I)) (a+(ρ:ℂ)) (cat (W.Φ∘g) g')∧
          Bp O Lb (cat (W.Φ∘g) g'):=by
  let rO:=heightRadius yO
  have hrO:1<rO:=heightRadius_pos (ha0.trans haO)
  let s₀:ℝ:=1/(4*B)
  have hs₀:0<s₀:=by positivity
  have hsB:s₀<1/(2*B):=by
    dsimp[s₀]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    linarith
  let A₀:=1+Real.exp (-(32*π*Ls^2/s₀+1))
  have hA₀:1<A₀:=by dsimp[A₀];linarith [Real.exp_pos (-(32*π*Ls^2/s₀+1))]
  let R₂:=min R₀ (min rO A₀)
  have h₂:1<R₂:=lt_min hR₀ (lt_min hrO hA₀)
  let R₁:=(1+R₂)/2
  have h₁:1<R₁:=by dsimp[R₁];linarith
  have h₁₂:R₁<R₂:=by dsimp[R₁];linarith
  have h₂₀:R₂≤R₀:=min_le_left _ _
  have h₂O:R₂≤rO:=(min_le_right _ _).trans (min_le_left _ _)
  have h₂A:R₂≤A₀:=(min_le_right _ _).trans (min_le_right _ _)
  have hFunnel(n:ℕ)(i:Fin (T.p n)):roundInside (T.K n i) (T.θ n i) R₂⊆
      Lower (T.K n i) (T.P n (T.idx n i)) s₀:=
    (round_radius_mono h₂A).trans (T.low_contains_ordinary hB hc hs₀ hsB hLs0 hLs n i)
  obtain ⟨t,ht,htB,hThin⟩:=actual_tower_uniform_funnel_thin T M hB hc hδ hLs0 hLs hrO
  have hBineq:(1/(16*B):ℝ)<1/(2*B):=by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    linarith
  obtain ⟨ymax,hymax,hymaxθ,hPaths⟩:=actual_tower_low_bridge T hB hc hθ ht (htB.trans hBineq)
    hLs0 hLs (Cref:=Cref)
  let y:=min ymax (min (ya/2) (Real.log R₁/(4*π)))
  have hy:0<y:=lt_min hymax (lt_min (half_pos ha0) (by positivity [Real.log_pos h₁]))
  have hyA:y<ya:=(min_le_right ymax _).trans_lt ((min_le_left (ya/2) (Real.log R₁/(4*π))).trans_lt (half_lt_self ha0))
  have hyθ:y<θ:=hyA.trans (haO.trans_le hOθ)
  have hyS:heightRadius y≤R₁:=by
    unfold heightRadius
    rw[←Real.exp_log (one_pos.trans h₁)]
    apply Real.exp_le_exp.2
    have H:=mul_le_mul_of_nonneg_left ((min_le_right ymax _).trans (min_le_right (ya/2) (Real.log R₁/(4*π)))) Real.two_pi_pos.le
    rw[show 2*π*(Real.log R₁/(4*π))=Real.log R₁/2 by field_simp <;> ring] at H
    linarith[Real.log_pos h₁]
  obtain ⟨aChild,LB,haChild,hLB,hBridge⟩:=hPaths y hy (min_le_left _ _)
  obtain ⟨cChild,hcChild,hChildPath⟩:=actual_uniform_ordinary_hole_path
    (heightRadius_pos hy) hyS h₁₂ hr hLs0 hLs
  let rSmall:=min aChild (min R₁ (heightRadius (y/2)))
  have hrSmall:1<rSmall:=lt_min haChild (lt_min h₁ (heightRadius_pos (half_pos hy)))
  let Csmall:=Real.exp (-(2*π*roundEnergyBound rSmall Ls+1))/4
  have hCsmall:0<Csmall:=by dsimp[Csmall];positivity
  let cMax:=min cChild Csmall
  have hcMax:0<cMax:=lt_min hcChild hCsmall
  refine ⟨y,R₁,R₂,cMax,hy,hyA,h₁,h₁₂,h₂₀,hcMax,hFunnel,?_⟩
  intro c₁ hc1 hcc kb
  obtain ⟨LC,hLC,hChild⟩:=hChildPath c₁ hc1 (hcc.trans (min_le_left _ _))
  obtain ⟨LE,hLE,hStrip⟩:=strip_br (θ:=θ) (a₀:=y/2) (b₀:=yO) (a:=y) (b:=ya) (x₀:=kb)
    (by positivity) (half_lt_self hy) haO hOθ hyA.le
  refine ⟨LE+LB+LC,by positivity,?_⟩
  intro n i W j k hk O hO J a ρ
  have hAllHole(j':Fin (T.q n)):
      closedBall (orbitMark T (n+1) (T.child n i j'))
        (c₁*Metric.diam (T.K (n+1) (T.child n i j')))⊆
      roundInside (T.K (n+1) (T.child n i j')) (T.θ (n+1) (T.child n i j')) rSmall:=by
    let K:=T.K (n+1) (T.child n i j')
    let x:=orbitMark T (n+1) (T.child n i j')
    have hG:=T.flower_geometry hc (n+1) (T.child n i j')
    have hx:x∈K:=actual_orbit_mark_mem_tower_flower T _ _
    have hD:0<Metric.diam K:=Metric.diam_pos hG.2.2.2 hG.1.isBounded
    intro z hz
    by_contra hoff
    have H:=actual_collar_external_center_separation (Real.exp_pos _)
      (actual_round_inside_metric_separation hG.1 hG.2.1 hG.2.2.2.nonempty (T.exterior _ _) hrSmall hLs0 hLs)
      hx hoff
    have hR:dist z x≤c₁*Metric.diam K:=mem_closedBall.1 hz
    rw[dist_comm] at hR
    have hCC:c₁<Real.exp (-(2*π*roundEnergyBound rSmall Ls+1))/2:=
      (hcc.trans (min_le_right _ _)).trans_lt (by dsimp[Csmall];linarith [Real.exp_pos (-(2*π*roundEnergyBound rSmall Ls+1))])
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hCC hD)) (H.trans hR)
  have hHole(j':Fin (T.q n)):
      closedBall (orbitMark T (n+1) (T.child n i j'))
        (c₁*Metric.diam (T.K (n+1) (T.child n i j'))/r)⊆
      roundInside (T.K (n+1) (T.child n i j')) (T.θ (n+1) (T.child n i j')) rSmall:=
    (closedBall_subset_closedBall (div_le_self (by positivity) hr.le)).trans (hAllHole j')
  have hPhys:PhysicalLowPiece (T.K n i) (T.P n (T.idx n i)) t
      (fun j':Fin (T.q n)=>T.K (n+1) (T.child n i j'))
      (fun j':Fin (T.q n)=>T.θ (n+1) (T.child n i j')) aChild⊆O:=by
    intro z hz
    apply hO
    refine ⟨hThin n i hz.1,?_⟩
    intro H
    obtain ⟨j',hj'⟩:=mem_iUnion.1 H
    exact hz.2 (mem_iUnion.2 ⟨j',round_radius_mono (min_le_left _ _) (hHole j' hj')⟩)
  have hyComplex:((y:ℂ)*I)∈S θ:=by simp[S,hy,hyθ]
  have haComplex:((ya:ℂ)*I+k)∈S θ:=by simp[S,ha0,haO.trans_le hOθ]
  have hΦd:DifferentiableOn ℂ W.Φ 𝔻:=((W.A.Qdiff.comp W.D.φd W.D.φb.mapsTo).comp W.cover.diff (fun z hz=>(W.cover.maps hz).1))
  have hFirst:=hStrip W.Φ (W.oldLift j) O hΦd (W.oldDiff j) (W.oldMaps j) (by
    intro z hz hlo hhi
    change W.A.Q (W.D.φ (W.p (W.oldLift j z)))∈O
    rw[W.oldProject _ _ hz]
    apply hO
    have hArg:1<‖exp (-2*(π:ℂ)*I*z)‖:=by rw[ordinaryPx_norm_arg];exact Real.one_lt_exp_iff.2 (by positivity [hz.1])
    have hOff:ordinaryPx (T.φ n i) z∉T.K n i:=(T.exterior n i).phi_maps hArg
    have hN:=ordinaryPx_theta_norm (T.exterior n i) hz.1
    refine ⟨Or.inr ⟨hOff,by rw[hN];exact heightRadius_lt hhi⟩,?_⟩
    intro h
    obtain ⟨j',hj'⟩:=mem_iUnion.1 h
    have H:=actual_round_inside_mono (T.flower_geometry hc (n+1) (T.child n i j')).1
      (M.nest n i j') (T.exterior (n+1) _) (T.exterior n i) (hHole j' hj')
    rcases H with H|H
    · exact hOff H
    · change ordinaryPx (T.φ n i) z∉T.K n i∧‖T.θ n i (ordinaryPx (T.φ n i) z)‖<rSmall at H
      rw[hN] at H
      have hSm:rSmall≤heightRadius (y/2):=(min_le_right _ _).trans (min_le_right _ _)
      exact not_lt_of_ge (hSm.trans (heightRadius_le hlo.le)) H.2)
    ((ya:ℂ)*I+k) ((y:ℂ)*I) (by simp [hyA.le]) (by simp[hyA.le]) (by simpa using hk)
  have hSecond:=hBridge n i W j O hPhys y ⟨le_rfl,min_le_left _ _⟩ y ⟨le_rfl,min_le_left _ _⟩
  obtain ⟨g,hg,hBg⟩:=hFirst.trans hSecond
  let K:=T.K (n+1) J
  let U:=roundInside K (T.θ (n+1) J) R₂
  let P:=U\closedBall a (ρ/r)
  have hG:=T.flower_geometry hc (n+1) J
  have ha:a∈K:=actual_orbit_mark_mem_tower_flower T _ _
  let w:=exp (-2*(π:ℂ)*I*((y:ℂ)*I))
  have hw:‖w‖=heightRadius y:=by
    change ‖exp (-2*(π:ℂ)*I*((y:ℂ)*I))‖=heightRadius y
    rw[ordinaryPx_norm_arg]
    simp[heightRadius]
  obtain ⟨hb,⟨g',hg',hBg'⟩⟩:=hChild hG.1 hG.2.1 hG.2.2.2 (T.exterior (n+1) J) ha
    (w:=w) (by rw[hw]) (by rw[hw];exact hyS)
  have hPSub:P⊆O:=by
    intro z hz
    apply hO
    refine ⟨round_radius_mono h₂O (actual_round_inside_mono hG.1 (M.nest n i j)
      (T.exterior (n+1) J) (T.exterior n i) hz.1),?_⟩
    intro H
    obtain ⟨j',hj'⟩:=mem_iUnion.1 H
    by_cases he:j'=j
    · subst j';exact hz.2 hj'
    · exact disjoint_left.1 (M.siblings n i (Ne.symm he))
        (round_radius_mono h₂₀ hz.1)
        (round_radius_mono ((min_le_right _ _).trans ((min_le_left _ _).trans (h₁₂.le.trans h₂₀))) (hHole j' hj'))
  have hUo:IsOpen U:=actual_round_inside_open hG.1 (T.exterior (n+1) J) h₂
  have hUb:IsBounded U:=(actual_round_disk_jordan hG.1 hG.2.1 hG.2.2.2.nonempty
    (T.exterior (n+1) J) h₂).1.isBounded
  have hB':Bp O LC g':=bp_mono_bounded (hUo.sdiff isClosed_closedBall) (hUb.subset sdiff_subset) hPSub hBg'
  have he0:(W.Φ∘g) 0=ordinaryPx (T.φ n i) ((ya:ℂ)*I):=by
    change W.Φ (g 0)=_
    rw[hg.2.2.1]
    exact (W.oldProject _ _ haComplex).trans (ordinaryPx_add_int _ _ _)
  have he1:(W.Φ∘g) 1=g' 0:=by
    rw[hg'.2.2.1]
    change W.Φ (g 1)=_
    rw[hg.2.2.2]
    exact W.childProject _ _ hyComplex
  have hBcat:=hBg.cat hB' he1
  refine ⟨g,g',hg,hg',?_,⟨hBcat.1,hBcat.2.1,?_,?_⟩,?_⟩
  · intro s hs
    apply hb
    rw[mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_of_nonneg (by positivity [hs.2])]
    nlinarith [hs.1,hs.2,show 0≤ρ by positivity]
  · rw[cat_zero,he0]
  · rw[cat_one,hg'.2.2.2]
  · exact hBcat

end GeneralMultibrot.ActualPhaseAB10
