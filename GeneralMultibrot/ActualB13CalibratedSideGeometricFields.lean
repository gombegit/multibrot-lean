/-  Simultaneously construct the actual χ and round-hole geometry
of Side for the fixed deep stride. All constants and charts are
chosen before any Cmp. No unknown geometric premise is added. -/
module
public import GeneralMultibrot.ActualB13SideOrbitAndHoleGeometry
public import GeneralMultibrot.ActualB13SideBddUniversalBase
public import GeneralMultibrot.ActualB13CalibratedQCChartSideAnnulus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 8000000

theorem actual_calibrated_side_geometric_fields
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R₀ γ:ℝ}(T:Tower hd c b B)
    (M:Metrics T δ R₀ γ)(hc:c∈RepellingInfinite d)
    (hδ:0<δ)(hγ:0<γ)
    {r Λ Rχ r₀ Ls c₁:ℝ}(hr:1<r)(hΛ:r≤Λ)(hr₀:1<r₀)
    (hLower:r₀<Rχ/(Λ*r))(hUpper:Rχ*r≤R₀)
    (hRootCollar:Pairwise (Disjoint on fun i:Fin (T.p 0)=>
      roundInside (T.K 0 i) (T.θ 0 i) (Rχ*r)))
    (hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (hc₁:0<c₁)(hSep:2*r*c₁≤γ)
    (hIn:r*c₁≤Real.exp (-(2*Real.pi*roundEnergyBound (Rχ/(Λ*r)) Ls+1))/2):
    ∃lmin:ℕ,0<lmin∧∀l≥lmin,
      ∃χ:∀n:ℕ,Fin (T.p n)→ℂ≃ₜℂ,
      ∃β:∀n:ℕ,Fin (T.p n)→NoWanderingDomains.BeltramiCoeff,
      (∀n i,NoWanderingDomains.IsQCAnalytic (χ n i) (β n i))∧
      (∀n i,χ n i (orbitMark T n i)=0)∧
      (∀n i,DifferentiableOn ℂ (χ n i) {z:ℂ|1/r<Λ*‖χ n i z‖∧‖χ n i z‖<r})∧
      (∀n i z,z∉T.K n i → r₀≤‖T.θ n i z‖→χ n i z=T.θ n i z/(Rχ:ℂ))∧
      (∀n i ρ,r₀/Rχ<ρ→{z:ℂ|‖χ n i z‖<ρ}=
        roundInside (T.K n i) (T.θ n i) (Rχ*ρ))∧
      (∀n i ρ,r₀/Rχ≤ρ→{z:ℂ|‖χ n i z‖≤ρ}=
        ActualPrimitiveRoundHost.closedOrdinaryDisk (T.K n i) (T.θ n i) (Rχ*ρ))∧
      (∀n (i j:Fin (T.p n)),i≠j→∀z,‖χ n i z‖<r → r≤‖χ n j z‖)∧
      (∀n v z,‖χ (n+l) v z‖<r→Λ*‖χ n (T.residue n l v 0) z‖≤1/r)∧
      (∀n k,Λ*‖χ n ⟨k%T.p n,Nat.mod_lt _ (T.p_pos _)⟩ (criticalOrbit d c (k+1))‖≤1/r)∧
      let ρ:=fun n (v:Fin (T.p (n+1)))=>c₁*Metric.diam (T.K (n+1) v)
      (∀n v,0<ρ n v)∧
      (∀n (i j:Fin (T.p (n+1))),i≠j→∀z,‖z-orbitMark T (n+1) i‖<r*ρ n i→
        r*ρ n j≤‖z-orbitMark T (n+1) j‖)∧
      (∀n i j z,‖z-orbitMark T (n+1) (T.child n i j)‖<r*ρ n (T.child n i j)→
        Λ*‖χ n i z‖≤1/r)∧
      ∃Rsize:ℝ,0<Rsize∧∀n (i:Fin (T.p n)),∃x:ℂ,∃D:ℝ,0<D∧
        (∀z,Λ*‖χ n i z‖<r→‖z-x‖<Rsize*D)∧
        D/Rsize≤Metric.diam {z:ℂ|Λ*‖χ n i z‖=1}∧
        (∀v:Fin (T.p (n+l)),T.residue n l v 0=i→
          D/Rsize≤Metric.diam {z:ℂ|‖χ (n+l) v z‖=1})∧
        ∀j:Fin (T.q n),D/Rsize≤ρ n (T.child n i j):=by
  classical
  have hrp:0<r:=zero_lt_one.trans hr
  have hΛp:0<Λ:=hrp.trans_le hΛ
  have hLR:1<Rχ/(Λ*r):=hr₀.trans hLower
  have hRχ:0<Rχ:=by
    have H:= (lt_div_iff₀ (mul_pos hΛp hrp)).1 (zero_lt_one.trans hLR)
    simpa using H
  have hRχr₀:r₀≤Rχ:=by
    have hMul:= (lt_div_iff₀ (mul_pos hΛp hrp)).1 hLower
    have h1:1≤Λ*r:=by nlinarith [mul_nonneg (sub_nonneg.2 (hr.le.trans hΛ)) (sub_nonneg.2 hr.le)]
    have H:=mul_le_mul_of_nonneg_left h1 (zero_lt_one.trans hr₀).le
    exact (by simpa using (H.trans hMul.le))
  have hCut:r₀/Rχ<1/(Λ*r):=by
    have h:= (lt_div_iff₀ (mul_pos hΛp hrp)).1 hLower
    apply (div_lt_div_iff₀ hRχ (mul_pos hΛp hrp)).2
    simpa using h
  have hCut₀:r₀/Rχ<1/Λ:=hCut.trans_le (one_div_le_one_div_of_le hΛp
    (le_mul_of_one_le_right hΛp.le hr.le))
  have hCut₁:r₀/Rχ<1:=hCut₀.trans_le (by
    simpa using one_div_le_one_div_of_le zero_lt_one (hr.le.trans hΛ))
  have hCutOuter:r₀/Rχ<r/Λ:=hCut₀.trans_le
    (div_le_div_of_nonneg_right hr.le hΛp.le)
  have hRχOuter:1<Rχ*r:=by
    have h:= (lt_div_iff₀ (mul_pos hΛp hrp)).1 hLR
    have hprod:1<Λ*r:=by nlinarith [mul_nonneg (sub_nonneg.2 hr.le) (sub_nonneg.2 (hr.le.trans hΛ))]
    have hRχ1:1<Rχ:=hprod.trans (by simpa using h)
    nlinarith [mul_nonneg (sub_nonneg.2 hr.le) (sub_nonneg.2 hRχ1.le)]
  obtain ⟨lmin,hlmin,hDeep⟩:=M.actual_residue_deep_ordinary_inclusion hc hδ hγ hLR hRχOuter hLs0 hLs
  refine ⟨lmin,hlmin,?_⟩
  intro l hl
  have hChart(n:ℕ)(i:Fin (T.p n)):=actual_calibrated_ordinary_QC_chart (T.exterior n i)
    (actual_orbit_mark_mem_tower_flower T n i) hr₀ hRχr₀
  choose χ β hQC hZero hχ hSmall hClosed using hChart
  have hAnn(n:ℕ)(i:Fin (T.p n)):=actual_QC_chart_side_annulus
    (T.flower_geometry hc n i).1 (T.exterior n i) hr₀ hRχr₀ (χ n i) (hχ n i) (hSmall n i)
  have hOpen:∀n i ρ,r₀/Rχ<ρ→{z:ℂ|‖χ n i z‖<ρ}=
      roundInside (T.K n i) (T.θ n i) (Rχ*ρ):=fun n i ρ hρ=>(hAnn n i).2 ρ hρ
  have hLowNorm:∀n i,∀z∈T.K n i,‖χ n i z‖≤r₀/Rχ:=by
    intro n i z hz
    apply hSmall n i z
    simpa only[ActualPrimitiveRoundHost.radius,if_pos hz] using hr₀.le
  have hKnorm:∀n i,T.K n i⊆{z|‖χ n i z‖<1/Λ}:=
    fun n i z hz=>(hLowNorm n i z hz).trans_lt hCut₀
  have hKnorm':∀n i,T.K n i⊆{z|‖χ n i z‖<1}:=
    fun n i z hz=>(hLowNorm n i z hz).trans_lt hCut₁
  have hO:∀n i,{z:ℂ|‖χ n i z‖<r/Λ}=
      roundInside (T.K n i) (T.θ n i) (Rχ*(r/Λ)):=
    fun n i=>hOpen n i _ hCutOuter
  refine ⟨χ,β,hQC,hZero,?_,hχ,hOpen,hClosed,?_,?_,?_,?_⟩
  · intro n i
    apply (hAnn n i).1.mono
    intro z hz
    apply hCut.trans
    apply (div_lt_iff₀ (mul_pos hΛp hrp)).2
    have H:=mul_lt_mul_of_pos_right hz.1 hrp
    rw[one_div_mul_cancel hrp.ne'] at H
    nlinarith
  · intro n i j hij z hz
    by_contra! he
    have hI:z∈roundInside (T.K n i) (T.θ n i) (Rχ*r):=hOpen n i r (hCut₁.trans hr) ▸ hz
    have hJ:z∈roundInside (T.K n j) (T.θ n j) (Rχ*r):=hOpen n j r (hCut₁.trans hr) ▸ he
    by_cases hn:n=0
    · subst n
      exact (disjoint_left.1 (hRootCollar hij)) hI hJ
    · exact (disjoint_left.1 ((M.positive_level_collars (Nat.pos_of_ne_zero hn)) hij))
        (round_radius_mono hUpper hI) (round_radius_mono hUpper hJ)
  · intro n v z hz
    have hZ:z∈roundInside (T.K (n+l) v) (T.θ (n+l) v) (Rχ*r):=
      hOpen (n+l) v r (hCut₁.trans hr) ▸ hz
    have H:=hDeep l hl n v hZ
    have hE:Rχ*(1/(Λ*r))=Rχ/(Λ*r):=by ring
    rw[←hE,←hOpen n (T.residue n l v 0) _ hCut] at H
    have h:=mul_lt_mul_of_pos_left (show ‖χ n (T.residue n l v 0) z‖<1/(Λ*r) from H) hΛp
    have he:Λ*(1/(Λ*r))=1/r:=by field_simp <;> ring
    rw[he] at h
    exact h.le
  · intro n k
    have H:=hLowNorm n ⟨k%T.p n,Nat.mod_lt _ (T.p_pos _)⟩ _ (actual_every_orbit_in_its_tower_residue T n k)
    have H':Λ*‖χ n _ (criticalOrbit d c (k+1))‖<Λ*(1/(Λ*r)):=
      mul_lt_mul_of_pos_left (H.trans_lt hCut) hΛp
    have he:Λ*(1/(Λ*r))=1/r:=by field_simp <;> ring
    rw[he] at H'
    exact H'.le
  intro ρ
  obtain ⟨hPos,hSib,hNest⟩:=actual_side_mark_round_hole_geometry T M hc hγ hLR hr hLs0 hLs hc₁ hSep hIn
  refine ⟨hPos,hSib,?_,?_⟩
  · intro n i j z hz
    have hz':z∈ball (orbitMark T (n+1) (T.child n i j)) (r*ρ n (T.child n i j)):=by
      rw[mem_ball,dist_eq_norm]
      exact hz
    have H:=hNest n i j hz'
    have he:Rχ*(1/(Λ*r))=Rχ/(Λ*r):=by ring
    rw[←he,←hOpen n i _ hCut] at H
    have h:=mul_lt_mul_of_pos_left (show ‖χ n i z‖<1/(Λ*r) from H) hΛp
    have hE:Λ*(1/(Λ*r))=1/r:=by field_simp <;> ring
    rw[hE] at h
    exact h.le
  · have hR:1≤Rχ*(r/Λ):=by
      have H:= (lt_div_iff₀ (mul_pos hΛp hrp)).1 hLR
      apply le_of_lt
      rw[←mul_div_assoc]
      apply (lt_div_iff₀ hΛp).2
      rw[one_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 hr.le) hRχ.le,
        mul_nonneg (sub_nonneg.2 hr.le) hΛp.le]
    exact actual_side_uniform_size_geometry T M hc hδ χ l hr hΛp hR hc₁ hKnorm hKnorm' hO

end GeneralMultibrot.ActualNormalizedFilledEnd
