/- Actual Stage F: final internal and exterior retractions of a true
physical short path; prescribed reference path fixed exactly, no
period or parameter dependence in the cost. -/
module
public import GeneralMultibrot.SatelliteExteriorRetraction
public import GeneralMultibrot.ActualStageCGeometry
public import GeneralMultibrot.SatellitePairToZero
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal NNReal unitInterval
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.ActualCanonicalExteriorPair GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.SatelliteExteriorRetraction
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
namespace GeneralMultibrot.SatelliteActualAdmissibleRetraction
set_option maxHeartbeats 3500000

lemma actual_phase_sys {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p) (G:MarkedPhaseFamily d p c):
    Sys p G.H:=by
  refine ⟨hc.periodic.1,?_,?_,?_,?_⟩
  · intro i hi;obtain ⟨B,e⟩:=G.chart i hi.le;exact e.symm ▸ B.holo
  · intro i hi;obtain ⟨B,e⟩:=G.chart i hi.le;exact e.symm ▸ B.cont
  · intro i hi;obtain ⟨B,e⟩:=G.chart i hi.le;exact e.symm ▸ B.bijInner.injOn
  · intro i hi j hj hij
    obtain ⟨B,e⟩:=G.chart i hi.le
    obtain ⟨D,f⟩:=G.chart j hj.le
    rw [e,f,B.bijInner.image_eq,D.bijInner.image_eq]
    refine Set.disjoint_left.2 (fun z hz hz'=>?_ )
    have e:fatouComponent d c ((criticalIter d c)^[i] 0)=fatouComponent d c ((criticalIter d c)^[j] 0):=
      (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
    exact center_actual_phase_distinct hd hc hi hj hij e

lemma actual_phase_marks_eq {d p:ℕ} {c:ℂ} (hc:IsCenter d c p) (G:MarkedPhaseFamily d p c):
    Sys.marks p G.H=centerMarks d c:=by
  rw [centerMarks_eq hc]
  ext z;constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨B,e⟩:=G.chart i hi.le
    exact ⟨i,hi,by rw [e,B.base];rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨B,e⟩:=G.chart i hi.le
    exact ⟨i,hi,by rw [e,B.base];rfl⟩

lemma actual_phase_green_zero {d p:ℕ} (hd:2≤d) {c:ℂ} (G:MarkedPhaseFamily d p c)
    {i:ℕ} (hi:i<p) {b:ℂ} (hb:‖b‖<1):
    greenPotential d c (G.H i b)=0:=by
  obtain ⟨B,e⟩:=G.chart i hi.le
  rw [e]
  exact greenPotential_zero_of_mem_filled hd (interior_subset (connectedComponentIn_subset _ _ (B.bijInner.mapsTo (mem_ball_zero_iff.2 hb))))

lemma actual_green_exterior_log {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) :
    ∀ w∈exterior,greenPotential d c (globalChi d hd c w)=Real.log ‖w‖:=by
  intro w hw
  have h0:=greenPotential_zero_of_mem hd hc
  have hR:(c,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖w‖
    rwa [h0,Real.exp_zero]
  have hM: (c,globalChi d hd c w)∈dynamicalDomain d:=(globalChart d hd).chi_maps (c,w) hR
  have e:‖globalPhi d hd c (globalChi d hd c w)‖=Real.exp (greenPotential d c (globalChi d hd c w)):=(globalChart d hd).phi_norm _ hM
  rw [show globalPhi d hd c (globalChi d hd c w)=w from (globalChart d hd).phi_chi (c,w) hR] at e
  rw [e,Real.log_exp]

lemma lam_le_ed {W:Set ℂ} (hW:W.Finite) (hWn:W.Nonempty) {z:ℂ} (hz:z∉W):
    lam Wᶜ z≤2*ed W z:=by
  have hr : 0 < infDist z W:=(hW.isClosed.notMem_iff_infDist_pos hWn).1 hz
  set r:=infDist z W with hr'
  have hd:∀ t:ℂ,HasDerivAt (fun t:ℂ=>z+r*t) r t:=fun t=>by
    simpa using ((hasDerivAt_id t).const_mul (r:ℂ)).const_add z
  refine csInf_le (lam_bdd _ _) ⟨fun t=>z+r*t,fun t _=>(hd t).differentiableAt.differentiableWithinAt,?_,by simp,?_,?_⟩
  · intro t ht h
    have h1:infDist z W≤dist z (z+r*t):=infDist_le_dist_of_mem h
    rw [dist_eq_norm,show z-(z+r*t) = -(r*t) by ring,norm_neg,norm_mul,norm_real,Real.norm_of_nonneg hr.le,←hr'] at h1
    rw [mem_ball_zero_iff] at ht
    nlinarith
  · rw [(hd 0).deriv];exact_mod_cast hr.ne'
  · rw [(hd 0).deriv,norm_real,Real.norm_of_nonneg hr.le,ed,←hr'];rfl

lemma shortA_of_eq {U A:Set ℂ} {ρ:ℂ→ℝ} {x y x' y':ℂ}
    {γ:Path x y} {γ':Path x' y'} {ℓ:ℝ} (h:∀t,γ t=γ' t) (hs:ShortA U A ρ γ ℓ):
    ShortA U A ρ γ' ℓ:=by
  obtain rfl:x=x':=by have :=h 0;rwa [γ.source,γ'.source] at this
  obtain rfl:y=y':=by have :=h 1;rwa [γ.target,γ'.target] at this
  rwa [←Path.ext (funext h)]

/-- Both retractions fix any genuinely admissible physical reference
path, while a short representative is retracted into admissibility.
The true hyperbolic density is controlled on the resulting path. -/
theorem actual_stage_F_retract {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {x y:ℂ} {β:Path x y}
    (hβ:∀t,PhysicalAdmissible d p c G (β t)) {ℓ:ℝ}
    (hS:Short (centerMarks d c)ᶜ (ed (centerMarks d c)) β ℓ):
    ShortA (centerMarks d c)ᶜ {z|PhysicalAdmissible d p c G z} (lam (centerMarks d c)ᶜ) β
      ((2*(4000*(512/(1/2:ℝ)^4)))*ℓ):=by
  let W:=Sys.marks p G.H
  have hW:W=centerMarks d c:=actual_phase_marks_eq hc G
  rw [←hW] at hS ⊢
  have hWf:W.Finite:=hW.symm ▸ centerMarks_finite hc
  have hW0:(0:ℂ)∈W:=by
    rw [hW];exact ⟨0,by simp [orbitPoint]⟩
  have hWK:∀e∈W,greenPotential d c e=0:=by
    rintro _ ⟨i,hi,rfl⟩
    exact actual_phase_green_zero hd G hi (by simp)
  have S:=actual_phase_sys hd hc G
  have hhalf:(1:ℝ)-1/2=1/2:=by norm_num
  have hl (z:ℂ) (hz:z∉W):= S.R_local (η:=1/2) (by norm_num) le_rfl (E:=W)
    ⟨0,hW0⟩ (by rintro _ ⟨i,hi,rfl⟩;exact ⟨i,hi,0,by norm_num,rfl⟩)
    hWf hz
  simp only [hhalf] at hl
  let A:Set ℂ:={z|∀i<p,∀b:ℂ,‖b‖<1/2→G.H i b≠z}
  have hAW:∀ z∈A,z∉W:=by rintro z hz ⟨i,hi,rfl⟩;exact hz i hi 0 (by norm_num) rfl
  have hRA:∀z∉W,Sys.R p G.H (1/2) z∈A:=fun z hz=>(hl z hz).2
  have hRc:ContinuousOn (Sys.R p G.H (1/2)) Wᶜ:=continuousOn_of_local fun z hz=>by
    obtain ⟨⟨M,hM,_⟩,_⟩:=hl z hz;exact ⟨M,hM⟩
  let Y:=globalChi d hd c
  let Γ:=greenPotential d c
  have hY:=actual_global_exterior_pair hd hc.mem_multibrotSet
  have h0:(0:ℂ)∈filledJuliaSet d c:=interior_subset (center_orbit_interior hd hc.periodic.1 hc.periodic.2 0)
  have hΓ:∀w∈exterior,Γ (Y w)=Real.log ‖w‖:=actual_green_exterior_log hd hc.mem_multibrotSet
  have hpos:∀z,0<Γ z→z∉filledJuliaSet d c:=fun z hz he=>by
    change 0<greenPotential d c z at hz;rw [greenPotential_zero_of_mem_filled hd he] at hz;exact lt_irrefl _ hz
  have hΓc:Continuous Γ:=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hoc:ContinuousOn (Ro Y) Wᶜ:=continuousOn_of_local fun z hz=>by
    obtain ⟨M,hM,_⟩:=Ro_local hY h0 hΓ hpos hWf hW0 hWK hΓc hz
    exact ⟨M,hM⟩
  have hoA:∀z∈A,z∉W→PhysicalAdmissible d p c G (Ro Y z):=by
    intro z hz _
    rcases le_or_gt (Γ z) 1 with he|he
    · rw [Ro_id hY h0 hΓ hpos he]
      refine ⟨he,fun i hi b hb hbz=>?_⟩
      by_contra! h
      exact hz i hi b h hbz
    · obtain ⟨w,_,_,_,h⟩:=Ro_high hY h0 hΓ hpos he.le
      refine ⟨h.le,fun i hi b hb hbz=>?_⟩
      have e:=actual_phase_green_zero hd G hi hb
      rw [hbz] at e
      change greenPotential d c (Ro Y z)=1 at h
      rw [h] at e;norm_num at e
  have hoW:MapsTo (Ro Y) Wᶜ Wᶜ:=by
    intro z hz he
    rcases le_or_gt (Γ z) 1 with h|h
    · rw [Ro_id hY h0 hΓ hpos h] at he;exact hz he
    · obtain ⟨w,_,_,_,hh⟩:=Ro_high hY h0 hΓ hpos h.le
      have e:=hWK _ he
      change greenPotential d c (Ro Y z)=1 at hh
      rw [hh] at e;norm_num at e
  obtain ⟨γ,hγ,hH,hLen⟩:=hS
  have r1:=retract (W:=W) (E:=W) (A:=univ) (A':=A) (R:=Sys.R p G.H (1/2)) (K:=512/(1/2)^4)
    (ρ:=ed W) (ρ':=ed W) (by positivity) (ed_nonneg W) (fun z hz=>(hl z hz).1)
    (fun z hz=>hAW _ (hRA z hz)) (fun z _ hz=>hRA z hz) hRc (γ:=β) (fun t=>hH.left t)
    ⟨γ,hγ,hH,fun _=>mem_univ _,hLen⟩
  have hfixA:∀t:I,Sys.R p G.H (1/2) (β t)=β t:=by
    intro t
    refine Sys.R_out (fun i hi b hb he=>?_ )
    exact not_le_of_gt hb ((hβ t).2 i hi b (hb.trans (by norm_num)) he)
  have r1':ShortA Wᶜ A (ed W) β (512/(1/2)^4*ℓ):=shortA_of_eq (fun t=>by
    change Sys.R p G.H (1/2) (β t)=β t;exact hfixA t) r1
  have r2:=retract (W:=W) (E:=W) (A:=A) (A':={z|PhysicalAdmissible d p c G z}) (R:=Ro Y) (K:=4000)
    (ρ:=ed W) (ρ':=ed W) (by norm_num) (ed_nonneg W)
    (fun z hz=>Ro_local hY h0 hΓ hpos hWf hW0 hWK hΓc hz) hoW hoA hoc (γ:=β)
    (fun t=>hH.left t) r1'
  have hfixo:∀t:I,Ro Y (β t)=β t:=fun t=>Ro_id hY h0 hΓ hpos (hβ t).1
  obtain ⟨γ',hγ',hH',hAd,hL⟩:=shortA_of_eq (γ':=β) (fun t=>by change Ro Y (β t)=β t;exact hfixo t) r2
  refine ⟨γ',hγ',hH',hAd,?_⟩
  have hC:=len_mono (ρ:=ed W) (ρ':=lam Wᶜ) (γ:=γ'.extend) (a:=0) (b:=1) (C:=2)
    (by norm_num) (fun t ht=>lam_le_ed hWf ⟨0,hW0⟩ (extend_mem hH'.right t))
  refine hC.trans ?_
  rw [show 2*(4000*(512/(1/2:ℝ)^4))*ℓ=2*(4000*(512/(1/2:ℝ)^4*ℓ)) by ring,
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  exact mul_le_mul_right hL _

end GeneralMultibrot.SatelliteActualAdmissibleRetraction
