/- Actual curve Γ_l and the complete finite set of parameters over
the characteristic vertex. Both one-sided approach labels refer to
the genuine target rays; no abstract curve marking is assumed. -/
module
public import GeneralMultibrot.ActualRawSectorTarget
public import GeneralMultibrot.ActualOldGateArc
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalSectorSeparation
namespace GeneralMultibrot.UnboundedActualCenterCurve
set_option maxHeartbeats 3500000

/-- Literal physical target boundary alternatives at a nonvertex. -/
theorem cap_boundary_nonvertex {d:ℕ} (hd:2≤d) {c q:ℂ} (hc:c∈multibrotSet d)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 q))
    {z:ℂ} (hz:z∈frontier (sectorBelow hd c a b 1 q)) (hzq:z≠q):
    (∃θ∈Icc a b,z=physicalStrip hd c (1,θ))∨
      (∃ σ:Bool,∃ t∈Ioo (0:ℝ) 1,z=physicalStrip hd c (t,if σ then b else a)):=by
  change z∈frontier (_∩{w | greenPotential d c w<1}) at hz
  rw [actual_truncated_sector_frontier_eq hd hc one_pos hab hb1 hA hB,
    capJordan_eq_three_arcs hd c (q:=q) one_pos hab] at hz
  have hside (θ:ℝ) (hθ:θ=a∨θ=b) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) (he:completedRay hd c θ q t=z):
      (∃s∈Icc a b,z=physicalStrip hd c (1,s))∨
      (∃ σ:Bool,∃ r∈Ioo (0:ℝ) 1,z=physicalStrip hd c (r,if σ then b else a)):=by
    rcases ht.1.eq_or_lt with h0|hp
    · subst t;exfalso;exact hzq (by simpa [completedRay,extendLanding] using he.symm)
    have hpz:z=physicalStrip hd c (t,θ):=by simpa [completedRay,extendLanding,hp,physicalStrip_eq_angle_ray] using he.symm
    rcases ht.2.eq_or_lt with ht1|ht1
    · left;exact ⟨θ,by rcases hθ with rfl|rfl <;> simp [hab.le],by rwa [←ht1]⟩
    · right
      rcases hθ with rfl|rfl
      · exact ⟨false,t,⟨hp,ht1⟩,hpz⟩
      · exact ⟨true,t,⟨hp,ht1⟩,hpz⟩
  rcases hz with (⟨t,ht,he⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,he⟩)|⟨t,ht,he⟩
  · exact hside a (Or.inl rfl) ht he
  · change t=1 at ht
    subst t;exact Or.inl ⟨θ,hθ,he.symm⟩
  · exact hside b (Or.inr rfl) ht he

theorem cap_strip_phase (r θ:ℝ):
    stripExp (r,θ)=((Real.exp r:ℝ):ℂ)*phaseAngle θ:=by
  unfold stripExp phaseAngle
  have h:stripComplex (r,θ)=(r:ℂ)+(2*Real.pi*θ:ℝ)*I:=by
    apply Complex.ext <;> simp [stripComplex]
  rw [h,exp_add,←ofReal_exp]

theorem cap_normalized_read {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {r:ℝ} (hr:0<r) (θ:ℝ):
    globalPhi d hd c (physicalStrip hd c (r,θ)) /
      ((Real.exp (greenPotential d c (physicalStrip hd c (r,θ))):ℝ):ℂ)=phaseAngle θ:=by
  rw [physicalStrip_phi hd hc hr,physicalStrip_green hd hc hr,cap_strip_phase]
  rw [mul_comm,mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (Real.exp_pos _).ne')]

theorem cap_phase_distinct {a b:ℝ} (hab:a<b) (hb1:b<a+1):phaseAngle a≠phaseAngle b:=by
  intro he
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 he
  have h0:(0:ℝ)>(m:ℝ):=by linarith
  have h1:(-1:ℝ)<(m:ℝ):=by linarith
  have h0':m<0:=by exact_mod_cast h0
  have h1':(-1:ℤ)<m:=by exact_mod_cast h1
  omega

theorem continuous_cap_normalized {d:ℕ} (hd:2≤d) {c:ℂ}
    {S:Set ℝ} {u:ℝ→ℂ} (hu:ContinuousOn u S)
    (hDom:MapsTo (fun t:ℝ=>(c,u t)) S (dynamicalDomain d)):
    ContinuousOn (fun t=>globalPhi d hd c (u t) /
      ((Real.exp (greenPotential d c (u t)):ℝ):ℂ)) S:=by
  let φ:ℂ→ℂ:=globalPhi d hd c
  let G:ℂ→ℝ:=greenPotential d c
  have hmap:MapsTo u S {z:ℂ|G 0<G z}:=fun t ht=>hDom ht
  have hf:ContinuousOn (φ∘u) S:=
    (differentiableOn_globalPhi d hd c).continuousOn.comp hu hmap
  have hG:Continuous G:=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hg:ContinuousOn (G∘u) S:=hG.continuousOn.comp hu (mapsTo_univ _ _)
  have hE:ContinuousOn (fun t=>Real.exp ((G∘u) t)) S:=
    Real.continuous_exp.continuousOn.comp hg (mapsTo_univ _ _)
  have hex:ContinuousOn (fun t=>((Real.exp ((G∘u) t):ℝ):ℂ)) S:=
    continuous_ofReal.continuousOn.comp hE (mapsTo_univ _ _)
  change ContinuousOn (fun t=>(φ∘u) t / ((Real.exp ((G∘u) t):ℝ):ℂ)) S
  exact hf.div hex (fun t ht=>ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- On any preconnected parameter interval mapped to the two open
target ray sides (never the common vertex), exactly one fixed ray
side is used. -/
theorem connected_cap_side {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1) {S:Set ℝ} (hS:IsPreconnected S) (hSne:S.Nonempty)
    {u:ℝ→ℂ} (hu:ContinuousOn u S)
    (hSide:∀ t∈S,∃ σ:Bool,∃ r>0,u t=physicalStrip hd c (r,if σ then b else a)):
    ∃ σ:Bool,∀ t∈S,∃ r>0,u t=physicalStrip hd c (r,if σ then b else a):=by
  let ν:ℝ→ℂ:=fun t=>globalPhi d hd c (u t)/((Real.exp (greenPotential d c (u t)):ℝ):ℂ)
  have hNu:∀ t∈S,ν t∈({phaseAngle a,phaseAngle b}:Set ℂ):=by
    intro t ht
    obtain ⟨σ,r,hr,hEq⟩:=hSide t ht
    have hPhase:ν t=phaseAngle (if σ then b else a):=by
      change globalPhi d hd c (u t) / ↑(Real.exp (greenPotential d c (u t)))=_
      rw [hEq]
      exact cap_normalized_read hd hc hr _
    rw [hPhase]
    cases σ <;> simp
  have hDom:MapsTo (fun t:ℝ=>(c,u t)) S (dynamicalDomain d):=by
    intro t ht
    obtain ⟨σ,r,hr,he⟩:=hSide t ht
    change (c,u t)∈dynamicalDomain d
    rw [he]
    exact physicalStrip_domain hd hc hr
  have hNcont:ContinuousOn ν S:=continuous_cap_normalized hd hu hDom
  have hAB:phaseAngle a≠phaseAngle b:=cap_phase_distinct hab hb1
  have hConn:IsPreconnected (ν '' S):=hS.image _ hNcont
  have hPair:ν '' S⊆({phaseAngle a}:Set ℂ)∪{phaseAngle b}:=by
    rintro _ ⟨t,ht,rfl⟩
    simpa only [mem_union,mem_singleton_iff,mem_insert_iff] using hNu t ht
  have hConst:(ν '' S⊆{phaseAngle a})∨(ν '' S⊆{phaseAngle b}):=by
    by_contra! hh
    obtain ⟨x,hx,hxa⟩:=not_subset.1 hh.1
    obtain ⟨y,hy,hyb⟩:=not_subset.1 hh.2
    have h1:(ν '' S∩{phaseAngle a}).Nonempty:=⟨y,hy,(hPair hy).resolve_right hyb⟩
    have h2:(ν '' S∩{phaseAngle b}).Nonempty:=⟨x,hx,(hPair hx).resolve_left hxa⟩
    obtain ⟨z,hz,ha,hb⟩:=isPreconnected_closed_iff.mp hConn _ _ isClosed_singleton isClosed_singleton hPair h1 h2
    exact hAB ((mem_singleton_iff.1 ha).symm.trans (mem_singleton_iff.1 hb))
  have hRead:∀t∈S,∀ σ:Bool,∀r>0,u t=physicalStrip hd c (r,if σ then b else a)→ν t=phaseAngle (if σ then b else a):=by
    intro t ht σ r hr he
    change globalPhi d hd c (u t) / ↑(Real.exp (greenPotential d c (u t)))=_
    rw [he]
    exact cap_normalized_read hd hc hr _
  rcases hConst with h|h
  · refine ⟨false,?_⟩
    intro t ht
    obtain ⟨σ,r,hr,he⟩:=hSide t ht
    have hh:=mem_singleton_iff.1 (h ⟨t,ht,rfl⟩)
    cases σ with
    | false=>exact ⟨r,hr,he⟩
    | true=>exact False.elim (hAB (hh.symm.trans (hRead t ht true r hr he)))
  · refine ⟨true,?_⟩
    intro t ht
    obtain ⟨σ,r,hr,he⟩:=hSide t ht
    have hh:=mem_singleton_iff.1 (h ⟨t,ht,rfl⟩)
    cases σ with
    | false=>exact False.elim (hAB ((hRead t ht false r hr he).symm.trans hh))
    | true=>exact ⟨r,hr,he⟩

end GeneralMultibrot.UnboundedActualCenterCurve
