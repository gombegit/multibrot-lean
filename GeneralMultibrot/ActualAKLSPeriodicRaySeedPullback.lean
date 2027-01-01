/- A genuine QC seed conjugating on a neighborhood of its real
little cycle and carrying its finite forward-invariant exterior
ray marks exactly suffices for ALL normalized pullbacks. No initial
relative-postcritical isotopy is postulated, and no model parameter
frontier is needed. The seed itself is still a geometric obligation. -/
module
public import GeneralMultibrot.ActualRelativePostcriticalIsotopy
public import GeneralMultibrot.DynamicalRays
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualRelativePostcriticalIsotopy
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
set_option maxHeartbeats 5000000

def actualRay (d:ℕ)(hd:2≤d)(a u:ℂ)(t:ℝ):ℂ:=
  rayPt (fun p=>globalChi d hd p.1 p.2) a u t

def RayMarks (d:ℕ)(hd:2≤d)(a b:ℂ)(Θ:Set ℂ)(H:ℂ→ℂ):Prop:=
  ∀u∈Θ,∀t>0,H (actualRay d hd a u t)=actualRay d hd b u t

lemma actualRay_step {d:ℕ}(hd:2≤d){a u:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)
    {t:ℝ}(ht:0<t):criticalIter d a (actualRay d hd a u t)=
      actualRay d hd a (u^d) ((d:ℝ)*t):=
  map_ray hd (globalChart d hd) ha hu ht

theorem actual_ray_marks_of_normalized_lift {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {Θ:Set ℂ}(hΘ:∀u∈Θ,‖u‖=1)(hPow:∀u∈Θ,u^d∈Θ)
    {H J:ℂ→ℂ}(hJ:Continuous J)
    {s:ℝ}(hs:0<s)(hExt:ExteriorMark d hd a b s J)
    (hEq:∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))
    (hH:RayMarks d hd a b Θ H):RayMarks d hd a b Θ J:=by
  intro u hu t ht
  have hun:=hΘ u hu
  have hdpos:0 < (d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let A:=actualRay d hd a u
  let B:=actualRay d hd b u
  have hAc:ContinuousOn A (Ioi (0:ℝ)):=continuousOn_ray hd (globalChart d hd) ha hun
  have hBc:ContinuousOn B (Ioi (0:ℝ)):=continuousOn_ray hd (globalChart d hd) hb hun
  have hR(r:ℝ)(hr:0<r):criticalIter d b (J (A r))=criticalIter d b (B r):=by
    rw [hEq]
    change H (criticalIter d a (actualRay d hd a u r))=
      criticalIter d b (actualRay d hd b u r)
    rw [actualRay_step hd ha hun hr,actualRay_step hd hb hun hr,
      hH _ (hPow u hu) _ (mul_pos hdpos hr)]
  have hAvoid(r:ℝ)(hr:0<r):criticalIter d b (B r)≠b:=by
    have hG:greenPotential d b (criticalIter d b (B r))=(d:ℝ)*r:=by
      rw [greenPotential_step d hd,show greenPotential d b (B r)=r from
        ray_green hd (globalChart d hd) hb hun hr]
    have hbG:greenPotential d b b=0:=by
      have he:criticalIter d b 0=b:=by simp [criticalIter,zero_pow (by omega:d≠0)]
      calc
        _=greenPotential d b (criticalIter d b 0):=congrArg (greenPotential d b) he.symm
        _=0:=by rw [greenPotential_step d hd,greenPotential_zero_of_mem hd hb,mul_zero]
    intro h
    rw [h,hbG] at hG
    exact (mul_pos hdpos hr).ne' hG.symm
  let r:=s+1
  have hr:0<r:=by dsimp [r];linarith
  have he:J (A r)=B r:=by
    have hAr:s<greenPotential d a (A r):=by
      rw [show greenPotential d a (A r)=r from ray_green hd (globalChart d hd) ha hun hr]
      dsimp [r];linarith
    rw [exterior_mark_actual_eq hd ha hb hs.le hExt hAr]
    change globalChi d hd b (globalPhi d hd a (actualRay d hd a u r))=B r
    rw [show globalPhi d hd a (actualRay d hd a u r)=(Real.exp r:ℂ)*u from
      ray_phi hd (globalChart d hd) ha hun hr]
    rfl
  exact moving_parameter_roots_eqOn (show 0<d by omega) isPreconnected_Ioi
    (c:=fun _=>b) (g:=fun r=>criticalIter d b (B r))
    (hJ.continuousOn.comp hAc (mapsTo_univ _ _)) hBc
    hR (fun _ _=>rfl) hAvoid (show r∈Ioi (0:ℝ) from hr) he ht

lemma actual_ray_mark_landing {d:ℕ}(hd:2≤d){a b u x y:ℂ}{H:ℂ→ℂ}
    (hH:Continuous H)(hEq:∀t>0,H (actualRay d hd a u t)=actualRay d hd b u t)
    (hA:Tendsto (actualRay d hd a u) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (actualRay d hd b u) (𝓝[>]0) (𝓝 y)):
    H x=y:=by
  apply tendsto_nhds_unique (hH.continuousAt.tendsto.comp hA)
  apply hB.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hEq t ht).symm

/-- One actual local agreement around each entire connected phase
survives the normalized pullback, including the critical phase
through zero. The normalized exterior ray landing fixes its sheet. -/
theorem actual_lift_near_connected_phases {d:ℕ}(hd:2≤d)
    {a b:ℂ}{K:Set ℂ}{I:Type*}(C:I→Set ℂ)(x:I→ℂ)
    (hCover:K=⋃i,C i)(hC:∀i,IsPreconnected (C i))(hx:∀i,x i∈C i)
    (hx0:∀i,x i≠0)
    {H₀ H J:ℂ→ℂ}(h₀:Continuous H₀)(hH:Injective H)(hJ:Continuous J)
    (h₀0:H₀ 0=0)(hJ0:J 0=0)(hV:H a=b)
    (hK:MapsTo (criticalIter d a) K K)
    {U V:Set ℂ}(hU:IsOpen U)(hVopen:IsOpen V)(hKU:K⊆U)(hKV:K⊆V)
    (h₀C:∀z∈U,criticalIter d b (H₀ z)=H₀ (criticalIter d a z))
    (hEq:EqOn H H₀ V)
    (hLift:∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))
    (hX:∀i,J (x i)=H₀ (x i)):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧EqOn J H₀ W:=by
  let O:=U∩(criticalIter d a)⁻¹' V
  have hO:IsOpen O:=hU.inter (hVopen.preimage (by fun_prop [criticalIter]))
  have hKO:K⊆O:=fun z hz=>⟨hKU hz,hKV (hK hz)⟩
  let Wᵢ (i:I):Set ℂ:=connectedComponentIn O (x i)
  have hWi(i:I):IsOpen (Wᵢ i):=hO.connectedComponentIn
  have hCsub(i:I):C i⊆Wᵢ i:=(hC i).subset_connectedComponentIn (hx i)
    (fun z hz=>hKO (hCover.symm ▸ mem_iUnion.2 ⟨i,hz⟩))
  have hWsub(i:I):Wᵢ i⊆O:=connectedComponentIn_subset O (x i)
  have hWpc(i:I):IsPreconnected (Wᵢ i):=isPreconnected_connectedComponentIn
  let W:=⋃i,Wᵢ i
  refine ⟨W,isOpen_iUnion hWi,?_,?_⟩
  · rw [hCover]
    exact iUnion_mono hCsub
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    by_cases h:z=0
    · subst z;rw [hJ0,h₀0]
    have hP:IsPreconnected (Wᵢ i\({0}:Set ℂ)):=
      TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
        (E:=ℂ) (by rw [Complex.rank_real_complex];norm_num) (hWi i) (hWpc i)
          isClosed_singleton (Set.subsingleton_singleton.isDiscrete)
    have hR(w:ℂ)(hw:w∈Wᵢ i\({0}:Set ℂ)):
        criticalIter d b (H₀ w)=H (criticalIter d a w):=by
      rw [h₀C w (hWsub i hw.1).1,hEq (hWsub i hw.1).2]
    have hOff(w:ℂ)(hw:w∈Wᵢ i\({0}:Set ℂ)):H (criticalIter d a w)≠b:=by
      intro he
      have e:criticalIter d a w=a:=hH (he.trans hV.symm)
      have hz':w^d=0:=by simpa [criticalIter] using e
      exact hw.2 ((pow_eq_zero_iff (by omega:d≠0)).1 hz')
    exact moving_parameter_roots_eqOn (show 0<d by omega) hP
      (c:=fun _=>b) (g:=fun w=>H (criticalIter d a w)) hJ.continuousOn h₀.continuousOn
      (fun w _=>hLift w) hR hOff
      (show x i∈Wᵢ i\({0}:Set ℂ) from ⟨hCsub i (hx i),hx0 i⟩)
      (hX i) ⟨hi,h⟩

/-- A true marked QC comparison near a forward-invariant cycle, plus
genuine canonical ray identification and one exterior cutoff, proves
rigidity of the ORIGINAL boundary parameter. It never invokes local
connectivity, model frontier, or a prior tuning-injectivity statement. -/
theorem actual_original_boundary_rigidity_of_ray_seed {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    {K:Set ℂ}{I:Type*}(C:I→Set ℂ)(x:I→ℂ)(u:I→ℂ)
    (hCover:K=⋃i,C i)(hC:∀i,IsPreconnected (C i))(hx:∀i,x i∈C i)
    (hx0:∀i,x i≠0)
    (hKa:a∈K)(hK:MapsTo (criticalIter d a) K K)
    {Θ:Set ℂ}(hΘ:∀v∈Θ,‖v‖=1)(hPow:∀v∈Θ,v^d∈Θ)(hu:∀i,u i∈Θ)
    {H₀:ℂ→ℂ}{b₀:NoWanderingDomains.BeltramiCoeff}
    (h₀:NoWanderingDomains.IsQCAnalytic H₀ b₀)(h₀0:H₀ 0=0)(hVal:H₀ a=b)
    (hLand:∀i,Tendsto (actualRay d hd a (u i)) (𝓝[>]0) (𝓝 (x i)))
    (hLand':∀i,Tendsto (actualRay d hd b (u i)) (𝓝[>]0) (𝓝 (H₀ (x i))))
    (hMarks:RayMarks d hd a b Θ H₀)
    {U:Set ℂ}(hU:IsOpen U)(hKU:K⊆U)
    (hConj:∀z∈U,criticalIter d b (H₀ z)=H₀ (criticalIter d a z))
    {s:ℝ}(hs:0<s)(hExt:ExteriorMark d hd a b s H₀):a=b:=by
  let τ(i:ℕ):ℝ:=s/(d:ℝ)^i
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hτpos(i:ℕ):0<τ i:=div_pos hs (pow_pos hdR _)
  have hτS(i:ℕ):τ (i+1)=τ i/(d:ℝ):=by simp [τ,pow_succ,div_div]
  have hAll(i:ℕ):∃H:ℂ→ℂ,∃B:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H B∧B.K≤b₀.K∧
      RayMarks d hd a b Θ H∧ExteriorMark d hd a b (τ i) H∧
      ∃V:Set ℂ,IsOpen V∧K⊆V∧EqOn H H₀ V:=by
    induction i with
    | zero=>
      refine ⟨H₀,b₀,h₀,le_rfl,hMarks,?_,univ,isOpen_univ,subset_univ _,fun _ _=>rfl⟩
      simpa [τ] using hExt
    | succ i ih=>
      obtain ⟨H,B,hH,hB,hM,hE,V,hVo,hKV,hHV⟩:=ih
      have hHV':H a=b:=(hHV (hKV hKa)).trans hVal
      obtain ⟨J,D,hJ,hDK,hJ0,hEq,hJE⟩:=actual_normalized_polynomial_QC_lift hd ha.1 hb (hτpos i) hH hHV' hE
      have hJM:RayMarks d hd a b Θ J:=actual_ray_marks_of_normalized_lift hd ha.1 hb hΘ hPow
        hJ.1.1.continuous (div_pos (hτpos i) hdR) hJE hEq hM
      have hX(j:I):J (x j)=H₀ (x j):=actual_ray_mark_landing hd hJ.1.1.continuous (hJM _ (hu j))
        (hLand j) (hLand' j)
      obtain ⟨W,hWo,hKW,hW⟩:=actual_lift_near_connected_phases hd C x hCover hC hx hx0
        h₀.1.1.continuous hH.1.1.injective hJ.1.1.continuous h₀0 hJ0 hHV' hK hU hVo hKU hKV
        hConj hHV hEq hX
      exact ⟨J,D,hJ,hDK.trans hB,hJM,(hτS i).symm ▸ hJE,W,hWo,hKW,hW⟩
  choose H B hH hBK hHM hHE hHV using hAll
  have hQC(i:ℕ):NoWanderingDomains.IsQCGeometric (H i) b₀.K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic b₀.one_le_K (normInf_bound_of_K_le b₀.one_le_K (hBK i)) (hH i)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hτlim:Tendsto τ atTop (𝓝 0):=by
    have hP:=tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hdR.le) ((inv_lt_one₀ hdR).2 hd1)
    have hM:=hP.const_mul s
    rw [mul_zero] at hM
    refine hM.congr ?_
    intro i
    dsimp [τ]
    rw [inv_pow,div_eq_mul_inv]
  obtain ⟨hBi,hBh,hBn,hBc⟩:=actual_exterior_conjugacy d hd ha.1 hb
  exact boundary_rigidity_from_finite_comparisons d hd haB
    (actual_repellingInfinite_boundary_no_interior hd ha haB) hQC hBi hBh hBn hBc
    (fun i z hz=>exterior_mark_actual_eq hd ha.1 hb (hτpos i).le (hHE i) hz) hτlim

end GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
