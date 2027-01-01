/- One actual marked isotopy seed suffices for all subsequent
global normalized unicritical pullbacks. Each lift preserves the
same postcritical marks, and its exterior agreement descends by d.
No topological lifting or preservation of the critical value is
postulated after the initial seed. -/
module
public import GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
public import GeneralMultibrot.ActualAKLSNoPeriodicFatou
public import GeneralMultibrot.RigidityExteriorNormalization
public import GeneralMultibrot.RigidityCompactness
public import GeneralMultibrot.PolynomialCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSLocalQCGlobal
namespace GeneralMultibrot.ActualRelativePostcriticalIsotopy
set_option maxHeartbeats 5000000

/-- An initial relative isotopy, keeping every actual critical orbit
point and the genuine exterior correspondence at a fixed positive
height. Injectivity along the path suffices; each endpoint is QC. -/
def MarkedPath (d:ℕ)(hd:2≤d)(a b:ℂ)(s:ℝ)(H J:ℂ→ℂ):Prop:=
  ∃P:ℝ × ℂ→ℂ,ContinuousOn P (Icc 0 1 ×ˢ univ)∧
    (∀t∈Icc (0:ℝ) 1,Injective (fun z:ℂ=>P (t,z)))∧
    (∀z:ℂ,P (0,z)=H z)∧(∀z:ℂ,P (1,z)=J z)∧
    (∀t∈Icc (0:ℝ) 1,∀j:ℕ,P (t,criticalOrbit d a j)=criticalOrbit d b j)∧
    ∀t∈Icc (0:ℝ) 1,ExteriorMark d hd a b s (fun z=>P (t,z))

lemma exterior_mark_actual_eq {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {s:ℝ}(hs:0≤s){H:ℂ→ℂ}(hExt:ExteriorMark d hd a b s H)
    {z:ℂ}(hz:s<greenPotential d a z):
    H z=globalChi d hd b (globalPhi d hd a z):=by
  obtain ⟨hp,he⟩:=hExt z hz
  have hD:(b,H z)∈dynamicalDomain d:=by
    change greenPotential d b 0<greenPotential d b (H z)
    rwa [greenPotential_zero_of_mem hd hb]
  rw [←he]
  exact ((globalChart d hd).chi_phi _ hD).symm

/-- Actual continuous lifting of a full marked postcritical isotopy.
The lifted path preserves every critical mark, not just zero and the
current critical value, and its true exterior height improves. -/
theorem actual_relative_postcritical_isotopy_lift {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {s:ℝ}(hs:0<s){H J:ℂ→ℂ}{bJ:NoWanderingDomains.BeltramiCoeff}
    (hJ:NoWanderingDomains.IsQCAnalytic J bJ)
    (hEq:∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))
    (hJext:ExteriorMark d hd a b (s/(d:ℝ)) J)
    (hPath:MarkedPath d hd a b s H J):
    ∃L:ℂ→ℂ,∃bL:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic L bL∧bL.K≤bJ.K∧
      (∀z:ℂ,criticalIter d b (L z)=J (criticalIter d a z))∧
      ExteriorMark d hd a b (s/(d:ℝ)^2) L∧
      MarkedPath d hd a b (s/(d:ℝ)) J L:=by
  obtain ⟨P,hPc,hPi,hPH,hPJ,hPcrit,hPext⟩:=hPath
  have hd0:0<d:=by omega
  have hdR:0<(d:ℝ):=by exact_mod_cast hd0
  have h0I:(0:ℝ)∈Icc 0 1:=by simp
  have h1I:(1:ℝ)∈Icc 0 1:=by simp
  have hCritVal(t:ℝ)(ht:t∈Icc 0 1):P (t,a)=b:=by
    simpa only [criticalOrbit_one_of_pos hd0] using hPcrit t ht 1
  have hJ0:J 0=0:=by rw [←hPJ];simpa [criticalOrbit] using hPcrit 1 h1I 0
  have hJVal:J a=b:=(hPJ a).symm.trans (hCritVal 1 h1I)
  have hJcrit(j:ℕ):J (criticalOrbit d a j)=criticalOrbit d b j:=
    (hPJ _).symm.trans (hPcrit 1 h1I j)
  let g:ℝ × ℂ→ℂ:=fun x=>P (x.1,criticalIter d a x.2)
  let D:=Icc (0:ℝ) 1 ×ˢ (univ:Set ℂ)
  let A:=({0}:Set ℂ)ᶜ
  let D' := Icc (0:ℝ) 1 ×ˢ A
  have hg:ContinuousOn g D:=hPc.comp (by fun_prop [criticalIter])
    (fun x hx=>⟨hx.1,mem_univ _⟩)
  have havoid(x:ℝ × ℂ)(hx:x∈D'):g x≠b:=by
    intro he
    have hcrit:criticalIter d a x.2=a:=(hPi x.1 hx.1) (he.trans (hCritVal x.1 hx.1).symm)
    have hp:x.2^d=0:=by simpa [criticalIter] using hcrit
    exact hx.2 ((pow_eq_zero_iff hd0.ne').1 hp)
  have hDsub:D'⊆D:=prod_mono subset_rfl (subset_univ _)
  obtain ⟨Q,hQc,hQ,hQ0⟩:=lift_moving_parameter hd0
    (c:=fun _ : ℝ × ℂ=>b) continuousOn_const (hg.mono hDsub) havoid
    (hJ.1.1.continuous.continuousOn (s:=A))
    (fun z hz=>(hEq z).trans (hPH (criticalIter d a z)).symm)
  let R:ℝ × ℂ→ℂ:=fun x=>if x.2=0 then 0 else Q x
  have hR0(t:ℝ):R (t,0)=0:=by simp [R]
  have hRlift(x:ℝ × ℂ)(hx:x∈D):criticalIter d b (R x)=g x:=by
    by_cases he:x.2=0
    · rw [show R x=0 from if_pos he]
      dsimp [g]
      rw [he]
      simpa [criticalIter,zero_pow hd0.ne'] using (hCritVal x.1 hx.1).symm
    · rw [show R x=Q x from if_neg he]
      exact hQ x ⟨hx.1,he⟩
  have hRnorm(x:ℝ × ℂ)(hx:x∈D):‖R x‖^d=‖g x-b‖:=by
    rw [←norm_pow]
    congr 1
    exact eq_sub_of_add_eq (hRlift x hx)
  have hRc:ContinuousOn R D:=by
    intro x hx
    by_cases hx0:x.2=0
    · have hRx:R x=0:=if_pos hx0
      have hgx:g x=b:=by
        dsimp [g]
        rw [hx0]
        simpa [criticalIter,zero_pow hd0.ne'] using hCritVal x.1 hx.1
      change Tendsto R (𝓝[D] x) (𝓝 (R x))
      rw [hRx]
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hT:Tendsto (fun y=>g y-b) (𝓝[D] x) (𝓝 0):=by
        simpa only [hgx,sub_self] using (hg x hx).sub_const b
      filter_upwards [hT.eventually (ball_mem_nhds 0 (pow_pos hε d)),self_mem_nhdsWithin] with y hy hyD
      have hNorm:‖g y-b‖<ε^d:=mem_ball_zero_iff.1 hy
      rw [←hRnorm y hyD] at hNorm
      exact mem_ball_zero_iff.2 ((pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hd0.ne').1 hNorm)
    · have hx':x∈D':=⟨hx.1,hx0⟩
      have hN:{y:ℝ × ℂ|y.2≠0}∈𝓝 x:=
        ((isClosed_singleton.isOpen_compl).preimage continuous_snd).mem_nhds hx0
      have hFilter:𝓝[D'] x=𝓝[D] x:=by
        rw [show D'=D∩{y:ℝ × ℂ|y.2≠0} by ext y;simp [D,D',A]]
        exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN)
      have hT:Tendsto Q (𝓝[D] x) (𝓝 (Q x)):=by rw [←hFilter];exact hQc x hx'
      have hRx:R x=Q x:=if_neg hx0
      rw [show ContinuousWithinAt R D x ↔ Tendsto R (𝓝[D] x) (𝓝 (R x)) from Iff.rfl,hRx]
      apply hT.congr'
      filter_upwards [nhdsWithin_le_nhds hN] with y hy
      exact (if_neg hy).symm
  have hRstart(z:ℂ):R (0,z)=J z:=by
    by_cases he:z=0
    · subst z;rw [hR0,hJ0]
    · exact (if_neg he).trans (hQ0 z he)
  have hSlice(z:ℂ):ContinuousOn (fun t:ℝ=>R (t,z)) (Icc 0 1):=
    hRc.comp (by fun_prop) (fun t ht=>⟨ht,mem_univ _⟩)
  have hRnon(t:ℝ)(ht:t∈Icc 0 1){z:ℂ}(hz:z≠0):R (t,z)≠0:=by
    intro he
    apply havoid (t,z) ⟨ht,hz⟩
    simpa [he,criticalIter,zero_pow hd0.ne'] using (hRlift (t,z) ⟨ht,mem_univ _⟩).symm
  have hRi(t:ℝ)(ht:t∈Icc 0 1):Injective (fun z:ℂ=>R (t,z)):=by
    intro z w he
    by_cases hz:z=0
    · subst z
      by_contra hw
      exact hRnon t ht (fun e=>hw e.symm) (he.symm.trans (hR0 t))
    by_cases hw:w=0
    · subst w
      exact False.elim (hRnon t ht hz (he.trans (hR0 t)))
    have hF:criticalIter d a z=criticalIter d a w:=(hPi t ht)
      ((hRlift (t,z) ⟨ht,mem_univ _⟩).symm.trans
        ((congrArg (criticalIter d b) he).trans (hRlift (t,w) ⟨ht,mem_univ _⟩)))
    have hSame:=moving_parameter_roots_eqOn hd0 isPreconnected_Icc
      (g:=fun u:ℝ=>g (u,z)) (c:=fun _=>b) (hSlice z) (hSlice w)
      (fun u hu=>hRlift (u,z) ⟨hu,mem_univ _⟩)
      (fun u hu=>by rw [hRlift (u,w) ⟨hu,mem_univ _⟩];change P (u,criticalIter d a w)=P (u,criticalIter d a z);rw [hF])
      (fun u hu=>havoid (u,z) ⟨hu,hz⟩) ht he
    exact hJ.1.1.injective ((hRstart z).symm.trans ((hSame h0I).trans (hRstart w)))
  have hRcrit(t:ℝ)(ht:t∈Icc 0 1)(j:ℕ):
      R (t,criticalOrbit d a j)=criticalOrbit d b j:=by
    let z:=criticalOrbit d a j
    by_cases hz:z=0
    · change R (t,z)=criticalOrbit d b j
      rw [hz,hR0,←hJcrit j]
      change 0=J z
      rw [hz,hJ0]
    have hSame:=moving_parameter_roots_eqOn hd0 isPreconnected_Icc
      (g:=fun u:ℝ=>g (u,z)) (c:=fun _=>b) (hSlice z) continuousOn_const
      (fun u hu=>hRlift (u,z) ⟨hu,mem_univ _⟩)
      (fun u hu=>by
        dsimp [g,z,criticalIter]
        rw [←criticalOrbit_succ,←criticalOrbit_succ,hPcrit u hu (j+1)])
      (fun u hu=>havoid (u,z) ⟨hu,hz⟩) h0I ((hRstart z).trans (hJcrit j))
    exact hSame ht
  let t0:=s/(d:ℝ)
  have ht0:0<t0:=div_pos hs hdR
  have hRext(t:ℝ)(ht:t∈Icc 0 1):ExteriorMark d hd a b t0 (fun z=>R (t,z)):=by
    intro z hz
    have hz0:z≠0:=by
      intro he
      subst z
      rw [greenPotential_zero_of_mem hd ha] at hz
      exact ht0.not_gt hz
    have hzF:s<greenPotential d a (criticalIter d a z):=by
      rw [greenPotential_step d hd]
      exact (by simpa [t0,mul_comm] using (div_lt_iff₀ hdR).1 hz)
    have hVal(u:ℝ)(hu:u∈Icc 0 1):g (u,z)=H (criticalIter d a z):=by
      rw [←hPH]
      exact (exterior_mark_actual_eq hd ha hb hs.le (hPext u hu) hzF).trans
        (exterior_mark_actual_eq hd ha hb hs.le (hPext 0 h0I) hzF).symm
    have hSame:=moving_parameter_roots_eqOn hd0 isPreconnected_Icc
      (g:=fun u:ℝ=>g (u,z)) (c:=fun _=>b) (hSlice z) continuousOn_const
      (fun u hu=>hRlift (u,z) ⟨hu,mem_univ _⟩)
      (fun u hu=>(hEq z).trans (hVal u hu).symm)
      (fun u hu=>havoid (u,z) ⟨hu,hz0⟩) h0I (hRstart z)
    simpa only [hSame ht] using hJext z hz
  obtain ⟨L,bL,hL,hLK,hL0,hLEq,hLExt⟩:=actual_normalized_polynomial_QC_lift hd ha hb ht0 hJ hJVal hJext
  have hEnd:∀z:ℂ,R (1,z)=L z:=by
    have hDom:IsPreconnected A:=(isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex];norm_num) (0:ℂ)).isPreconnected
    have hRay1:ContinuousOn (fun z:ℂ=>R (1,z)) A:=
      hRc.comp (by fun_prop) (fun z hz=>⟨h1I,mem_univ _⟩)
    have hTarget(z:ℂ)(hz:z∈A):J (criticalIter d a z)≠b:=by
      simpa only [g,hPJ] using havoid (1,z) ⟨h1I,hz⟩
    obtain ⟨v,hv⟩:=greenSuperlevel_nonempty hd a t0
    have hv0:v∈A:=by
      intro he
      subst v
      change t0<greenPotential d a 0 at hv
      rw [greenPotential_zero_of_mem hd ha] at hv
      exact ht0.not_gt hv
    have hLHigh:t0/(d:ℝ)<greenPotential d a v:=
      (div_le_self ht0.le (by exact_mod_cast (show 1≤d by omega))).trans_lt hv
    have he:R (1,v)=L v:=
      (exterior_mark_actual_eq hd ha hb ht0.le (hRext 1 h1I) hv).trans
        (exterior_mark_actual_eq hd ha hb (by positivity) hLExt hLHigh).symm
    have hAll:=moving_parameter_roots_eqOn hd0 hDom (c:=fun _=>b) (g:=fun z=>J (criticalIter d a z))
      hRay1 hL.1.1.continuous.continuousOn
      (fun z hz=>by simpa only [g,hPJ] using hRlift (1,z) ⟨h1I,mem_univ _⟩)
      (fun z _=>hLEq z) hTarget hv0 he
    intro z
    by_cases hz:z=0
    · rw [hz,hR0,hL0]
    · exact hAll hz
  refine ⟨L,bL,hL,hLK,hLEq,?_,⟨R,hRc,hRi,hRstart,hEnd,hRcrit,hRext⟩⟩
  simpa only [t0,div_div,pow_two] using hLExt

/-- A single genuine marked seed upgrades to a uniformly QC sequence
with exterior cutoffs tending exactly to zero. The actual boundary
parameter is then rigid. This theorem isolates the one remaining
finite-prefix geometry obligation; subsequent lifts are proved. -/
theorem actual_boundary_rigidity_of_relative_postcritical_seed {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    {s:ℝ}(hs:0<s){H J:ℂ→ℂ}{bH bJ:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hJ:NoWanderingDomains.IsQCAnalytic J bJ)
    (hEq:∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))
    (hHext:ExteriorMark d hd a b s H)
    (hJext:ExteriorMark d hd a b (s/(d:ℝ)) J)
    (hPath:MarkedPath d hd a b s H J):a=b:=by
  let K:=max bH.K bJ.K
  have hK:1≤K:=bH.one_le_K.trans (le_max_left _ _)
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let τ(i:ℕ):ℝ:=s/(d:ℝ)^i
  have hτpos(i:ℕ):0<τ i:=div_pos hs (pow_pos hdR _)
  have hτS(i:ℕ):τ (i+1)=τ i/(d:ℝ):=by simp [τ,pow_succ,div_div]
  have hAll(i:ℕ):∃H J:ℂ→ℂ,∃B C:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H B∧NoWanderingDomains.IsQCAnalytic J C∧B.K≤K∧C.K≤K∧
      (∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))∧
      ExteriorMark d hd a b (τ i) H∧ExteriorMark d hd a b (τ i/(d:ℝ)) J∧
      MarkedPath d hd a b (τ i) H J:=by
    induction i with
    | zero=>
      have ht:τ 0=s:=by simp [τ]
      exact ⟨H,J,bH,bJ,hH,hJ,le_max_left _ _,le_max_right _ _,hEq,
        ht.symm ▸ hHext,ht.symm ▸ hJext,ht.symm ▸ hPath⟩
    | succ i ih=>
      obtain ⟨H,J,B,C,hH,hJ,hBK,hCK,hE,hHE,hJE,hP⟩:=ih
      obtain ⟨L,D,hL,hDC,hLEq,hLExt,hLP⟩:=actual_relative_postcritical_isotopy_lift
        hd ha.1 hb (hτpos i) hJ hE hJE hP
      have hT:τ (i+1)/(d:ℝ)=τ i/(d:ℝ)^2:=by rw [hτS,div_div,pow_two]
      refine ⟨J,L,C,D,hJ,hL,hCK,hDC.trans hCK,hLEq,?_,?_,?_⟩
      · rw [hτS];exact hJE
      · rw [hT];exact hLExt
      · rw [hτS];exact hLP
  choose F G B C hF hG hBK hCK hE hFE hGE hP using hAll
  have hQC(i:ℕ):NoWanderingDomains.IsQCGeometric (F i) K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hBK i)) (hF i)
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
    (fun i z hz=>exterior_mark_actual_eq hd ha.1 hb (hτpos i).le (hFE i) hz) hτlim

end GeneralMultibrot.ActualRelativePostcriticalIsotopy
