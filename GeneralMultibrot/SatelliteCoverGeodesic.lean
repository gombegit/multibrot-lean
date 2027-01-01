/- Geodesic replacement in the same genuine relative homotopy class:
explicit radial exponential parameter after a disk automorphism. Its
physical projection has true hyperbolic length equal to disk distance. -/
module
public import GeneralMultibrot.SatelliteActualPairLift
public import GeneralMultibrot.UnboundedOuterBoundaryBalls
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal NNReal unitInterval UpperHalfPlane
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedOuterBoundaryBalls GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualHalfplaneMaps GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedShorten
namespace GeneralMultibrot.SatelliteCoverGeodesic
set_option maxHeartbeats 3500000

lemma rr_deriv (x:ℝ):HasDerivAt rr ((1-rr x^2)/2) x:=by
  unfold rr
  have he:=Real.hasDerivAt_exp x
  have h:=(he.sub_const 1).div (he.add_const 1) (show Real.exp x+1≠0 by positivity)
  apply h.congr_deriv
  field_simp
  <;> ring

lemma rr_nonneg {x:ℝ} (hx:0≤x):0≤rr x:=by
  unfold rr; exact div_nonneg (sub_nonneg.2 (Real.one_le_exp_iff.2 hx)) (by positivity)

lemma rr_contDiff:ContDiff ℝ 1 rr:=by
  unfold rr
  exact (Real.contDiff_exp.sub contDiff_const).div (Real.contDiff_exp.add contDiff_const) (fun _=>by positivity)

lemma clip_Lips:LipschitzWith 1 (fun t:ℝ=>max 0 (min 1 t)):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y;simpa [Real.dist_eq] using clip_sub x y

/-- From a genuine lifted reference path, the projected disk geodesic
lies in its actual fixed-end homotopy class. -/
theorem actual_projected_geodesic_short {X:Set ℂ} (hX:IsOpen X)
    {Q:ℂ→ℂ} (hQ:Univ X Q) {a b x y:ℂ} {β:Path x y}
    (η:Path a b) (hm:∀t,η t∈ball (0:ℂ) 1) (hproj:∀t,Q (η t)=β t):
    Short X (lam X) β (dd a b):=by
  have ha:‖a‖<1:=by have h:=hm 0;rwa [η.source,mem_ball1] at h
  have hb:‖b‖<1:=by have h:=hm 1;rwa [η.target,mem_ball1] at h
  let v:=mob (-a) b
  have hv:‖v‖<1:=mob_neg_lt ha hb
  let D:=dd a b
  have hD:0≤D:=dd_nonneg ha hb
  have hRD:‖v‖=rr D:=(dd_eq_iff hv D).1 dd_mob.symm
  let w:ℂ:=if v=0 then 1 else v/(‖v‖:ℂ)
  have hw:‖w‖=1:=by
    unfold w
    split_ifs with h
    · simp
    · rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg v),div_self (norm_ne_zero_iff.2 h)]
  have hvw:((rr D:ℝ):ℂ)*w=v:=by
    rw [←hRD]
    unfold w
    split_ifs with h
    · simp [h]
    · field_simp [show (‖v‖:ℂ)≠0 by exact_mod_cast (norm_ne_zero_iff.2 h)]
  let T:=fun t:ℝ=>max 0 (min 1 t)
  have hT:∀t,0≤T t∧T t≤1:=fun t=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  let g:ℝ→ℂ:=fun t=>(rr (D*T t):ℝ)*w
  have hgL:LocallyLipschitz g:=by
    refine ll_comp (φ:=fun t:ℝ=>(rr (D*t):ℝ)*w) clip_Lips.locallyLipschitz ?_
    intro t
    have h:(ContDiff ℝ 1 (fun u:ℝ=>rr (D*u))) := rr_contDiff.comp (by fun_prop)
    have h':ContDiff ℝ 1 (fun u:ℝ=>(rr (D*u):ℂ)*w):=(Complex.ofRealCLM.contDiff.comp h).mul contDiff_const
    exact h'.contDiffAt
  have hg:∀t,g t∈ball (0:ℂ) 1:=by
    intro t
    rw [mem_ball1]
    unfold g
    rw [norm_mul,hw,mul_one,norm_real,Real.norm_of_nonneg (rr_nonneg (mul_nonneg hD (hT t).1))]
    exact rr_lt _
  have hg0:g 0=0:=by simp [g,T,rr]
  have hg1:g 1=v:=by simpa [g,T] using hvw
  let P:ℂ→ℂ:=fun z=>Q (mob a z)
  have hP:Univ X P:=univ_mob hQ ha
  let γ:Path x y:=⟨⟨fun t=>P (g t),hP.diff.continuousOn.comp_continuous (hgL.continuous.comp continuous_subtype_val) (fun t=>hg _)⟩,
    by change P (g 0)=x;rw [hg0];unfold P;rw [mob_zero,←η.source,hproj,β.source],
    by change P (g 1)=y;rw [hg1];unfold P;rw [show mob a v=b from mob_neg_mob ha hb,←η.target,hproj,β.target]⟩
  have hge:∀t:ℝ,γ.extend t=P (g t):=by
    intro t
    change P (g (projIcc (0:ℝ) 1 zero_le_one t))=P (g t)
    congr 1
    dsimp [g,T]
    rw [coe_projIcc]
    have h:=hT t
    dsimp [T] at h
    rw [min_eq_right h.2,max_eq_right h.1]
  have hγL:LocallyLipschitz γ.extend:=by
    rw [funext hge]
    intro t
    obtain ⟨K,S,hS,hK⟩:=(hP.diff.analyticAt (isOpen_ball.mem_nhds (hg t))).hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
    obtain ⟨K',S',hS',hK'⟩:=hgL t
    exact ⟨K*K',S'∩g⁻¹' S,inter_mem hS' (hgL.continuous.continuousAt.preimage_mem_nhds hS),
      hK.comp (hK'.mono inter_subset_left) (fun u hu=>hu.2)⟩
  have hm2:∀t:I,mob a (g t)∈ball (0:ℂ) 1:=fun t=>mapsTo_mob ha (hg _)
  have hWf:∀z:I×I,((1-z.1:ℝ):ℂ)*η z.2+(z.1:ℂ)*mob a (g z.2)∈ball (0:ℂ) 1:=by
    intro z
    have h:=(convex_ball (0:ℂ) 1) (hm z.2) (hm2 z.2) (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
    simpa [Complex.real_smul] using h
  let F:I×I→ℂ:=fun z=>Q (((1-z.1:ℝ):ℂ)*η z.2+(z.1:ℂ)*mob a (g z.2))
  have hF:Continuous F:=hQ.diff.continuousOn.comp_continuous (by
    have hmC:Continuous (fun t:I=>mob a (g t)):= (differentiableOn_mob ha).continuousOn.comp_continuous
      (hgL.continuous.comp continuous_subtype_val) (fun t=>hg _)
    have hs:Continuous (fun z:I×I=>(z.1:ℝ)):=continuous_subtype_val.comp continuous_fst
    exact ((continuous_ofReal.comp (continuous_const.sub hs)).mul (η.continuous.comp continuous_snd)).add
      ((continuous_ofReal.comp hs).mul (hmC.comp continuous_snd))) hWf
  have hFa:∀t:I,F (0,t)=β t:=by intro t;simp [F,hproj]
  have hFb:∀t:I,F (1,t)=γ t:=by intro t;change _=P (g t);simp [F,P]
  have hF0:∀t:I,F (t,0)=x:=by
    intro t
    have e:Q a=x:=by rw [←η.source,hproj,β.source]
    have h0:η 0=a:=η.source
    dsimp [F];rw [h0,hg0,mob_zero]
    rw [show ((1-(t:ℝ):ℝ):ℂ)*a+(t:ℂ)*a=a by push_cast;ring,e]
  have hF1:∀t:I,F (t,1)=y:=by
    intro t
    have e:Q b=y:=by rw [←η.target,hproj,β.target]
    have h1:η 1=b:=η.target
    dsimp [F];rw [h1,hg1,show mob a v=b from mob_neg_mob ha hb]
    rw [show ((1-(t:ℝ):ℝ):ℂ)*b+(t:ℂ)*b=b by push_cast;ring,e]
  refine ⟨γ,hγL,HomIn.of_family F hF hFa hFb hF0 hF1 (fun z=>hQ.maps (hWf z)),?_⟩
  have hNorm:∀t,‖g t‖=rr (D*T t):=by
    intro t;unfold g;rw [norm_mul,hw,mul_one,norm_real,Real.norm_of_nonneg (rr_nonneg (mul_nonneg hD (hT t).1))]
  have hDer (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):HasDerivAt g (((D*(1-rr (D*t)^2)/2:ℝ):ℂ)*w) t:=by
    have hTloc:∀ᶠ r in 𝓝 t,T r=r:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      dsimp [T]
      rw [min_eq_right hr.2.le,max_eq_right hr.1.le]
    have ht0:T t=t:=hTloc.self_of_nhds
    have hbase:HasDerivAt (fun r:ℝ=>D*r) D t:=by simpa using ((hasDerivAt_id t).const_mul D)
    have h1:=((rr_deriv (D*t)).comp t hbase).ofReal_comp
    have h2:=h1.mul_const w
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hTloc] with r hr;dsimp [g];rw [hr]
    · push_cast;ring
  unfold len
  rw [←setLIntegral_congr (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc)]
  calc
    _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1,ENNReal.ofReal D := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht=>?_ )
      have hTt:T t=t:=by dsimp [T];rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
      have h1:=hDer t ht
      have h2:HasDerivAt γ.extend ((((D*(1-rr (D*t)^2)/2:ℝ):ℂ)*w) • deriv P (g t)) t:=by
        rw [show γ.extend=(fun x=>P (g x)) from funext hge]
        exact (hP.diff.differentiableAt (isOpen_ball.mem_nhds (hg t))).hasDerivAt.scomp t h1
      have h3:=hP.lam_mul hX (hg t)
      have h4:0<1-rr (D*t)^2:=by
        have hh:=rr_nonneg (mul_nonneg hD ht.1.le)
        nlinarith [rr_lt (D*t)]
      rw [hNorm,hTt] at h3
      rw [hge,h2.deriv,←ofReal_norm,norm_smul,norm_mul,norm_real,hw,mul_one,
        Real.norm_of_nonneg (by positivity),←ENNReal.ofReal_mul (lam_nonneg _ _)]
      have e:lam X (P (g t)) * (D * (1 - rr (D*t)^2) / 2 * ‖deriv P (g t)‖)=D:=by
        calc _=(lam X (P (g t))*‖deriv P (g t)‖)*(D*(1-rr (D*t)^2)/2):=by ring
          _=D:=by rw [h3];field_simp
      rw [e]
    _ = ENNReal.ofReal (dd a b) := by rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
end GeneralMultibrot.SatelliteCoverGeodesic
