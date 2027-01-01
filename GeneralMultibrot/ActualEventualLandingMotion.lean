/-
Genuine simultaneous landing motion of eventual periodic phases in
the physical complement of the actual finite forbidden cut. The
marked lift descends a continuous positive-height periodic ray to
its true endpoint using the true parameter-dependent polynomial
covering. No arbitrary choices of preperiodic landing labels.
-/
module
public import GeneralMultibrot.ActualEventualPhaseForbidden
public import GeneralMultibrot.MovingOrbitInverse

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPeriodicLandingJointEndpoint
open GeneralMultibrot.MovingOrbitInverse GeneralMultibrot.RepellingRayStability
namespace GeneralMultibrot.ActualEventualLandingMotion
set_option maxHeartbeats 3500000

/-- The genuine forbidden-cut complement is fixed by the chosen
preperiod and period, simultaneously for every such eventual phase. -/
def motionDomain (d:ℕ) (hd:2≤d) (m n:ℕ):Set ℂ:=(eventualForbidden d hd m n)ᶜ

/-- Continuous true eventual landing endpoints throughout the physical
allowed domain, and exact noncritical pullback of a repelling return.
The value agrees with actual external ray landing at every actual
connectedness parameter within this domain. -/
theorem exists_actual_eventual_landing_motion {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {u:ℂ} (hu:u∈eventualPhaseSet d m n):
    ∃Y:motionDomain d hd m n→ℂ,Continuous Y∧
      (∀ c : motionDomain d hd m n,
        PeriodicPointOfPeriod d c (orbitPoint d c (Y c) m) n ∧
        1<‖cycleMultiplier d c (orbitPoint d c (Y c) m) n‖ ∧
        cycleMultiplier d c (Y c) m≠0)∧
      ∀c:motionDomain d hd m n,(c:ℂ)∈multibrotSet d→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (Y c)):=by
  let U:=motionDomain d hd m n
  let C:=globalChart d hd
  let φ:=fun p : ℂ × ℂ =>globalPhi d hd p.1 p.2
  let χ:=fun p : ℂ × ℂ =>globalChi d hd p.1 p.2
  let v:=u^(d^m)
  have hv:‖v‖=1:=by simp [v,norm_pow,hu.1]
  have hvP:v^(d^n)=v:=hu.2
  let D:=LandingDomain d φ v n
  have hMem(c:U):(c:ℂ)∈D:=periodicLandingDomain_of_eventualForbidden_avoid hd hv hvP c.2
  let J:U→D:=fun c=>⟨c,hMem c⟩
  have hJ:Continuous J:=continuous_subtype_val.subtype_mk hMem
  obtain ⟨Z,R,hRc,hSpecs,hZero,hPos⟩:=exists_actual_periodic_ray_joint_closed hd C hv hn hvP
  let T:U→ℝ:=fun c=>greenPotential d c 0+1
  have hTC:Continuous T:=((continuous_parameterPotential d hd).comp continuous_subtype_val).add continuous_const
  have hTH(c:U):greenPotential d c 0<T c:=by dsimp [T];linarith
  have hT(c:U):0<T c:=(greenPotential_nonneg d hd c 0).trans_lt (hTH c)
  let g : (ℝ × U) → ℂ :=fun p=>R (J p.2,(d:ℝ)^m*T p.2*(1-p.1))
  have hg:Continuous g:=hRc.comp ((hJ.comp continuous_snd).prodMk
    (((continuous_const.mul (hTC.comp continuous_snd))).mul (continuous_const.sub continuous_fst)))
  let r₀:U→ℂ:=fun c=>rayPt χ c u (T c)
  have hInitC:ContinuousOn r₀ univ:=by
    let F : U → (ℂ × ℂ) :=fun c=>(c,(Real.exp (T c):ℂ)*u)
    have hF:Continuous F:=continuous_subtype_val.prodMk ((continuous_ofReal.comp (Real.continuous_exp.comp hTC)).mul continuous_const)
    exact C.chi_cont.comp hF.continuousOn (fun c _=>target_any hu.1 (hTH c))
  have hQ:0<(d:ℝ)^m:=pow_pos (by exact_mod_cast (show 0<d by omega)) _
  have hG(c:U):greenPotential d c 0<(d:ℝ)^m*T c:=
    (hTH c).trans_le (le_mul_of_one_le_left (hT c).le (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))))
  have hInit(c:U)(hc:c∈(univ:Set U)):
      (criticalIter d (c:ℂ))^[m] (r₀ c)=g (0,c):=by
    have he:=map_iterate_ray_any hd C hu.1 (hTH c) m
    change orbitPoint d c (r₀ c) m=rayPt χ c v ((d:ℝ)^m*T c) at he
    change orbitPoint d c (r₀ c) m=R (J c,(d:ℝ)^m*T c*(1-0))
    rw [sub_zero,mul_one,hPos _ _ (mul_pos hQ (hT c))]
    rw [actualPeriodicRay_eq_high hd C hv hn hvP (hMem c).1 (hG c)]
    exact he
  have hAvoid(p : ℝ × U)(hp:p∈Icc (0:ℝ) 1×ˢ(univ:Set U)):
      g p∉criticalValueSet d p.2 m:=by
    have ht:0≤(d:ℝ)^m*T p.2*(1-p.1):=mul_nonneg (mul_pos hQ (hT p.2)).le (sub_nonneg.2 hp.1.2)
    rcases ht.lt_or_eq with ht|ht
    · change R (J p.2,(d:ℝ)^m*T p.2*(1-p.1))∉criticalValueSet d p.2 m
      rw [hPos _ _ ht]
      exact periodic_positive_ray_avoids_critical_values hd hn hv hvP p.2.2 ht
    · change R (J p.2,(d:ℝ)^m*T p.2*(1-p.1))∉criticalValueSet d p.2 m
      rw [←ht,hZero]
      exact periodic_endpoint_avoids_critical_values hd p.2.2 (hSpecs (J p.2)).1.2
  obtain ⟨r,hR,hVal,hStart⟩:=lift_moving_parameter_iterate (d:=d) (by omega:0<d) m
    (A:=(univ:Set U)) (c:=fun p : ℝ × U =>p.2.val) (g:=g)
    (by fun_prop) hg.continuousOn hAvoid hInitC hInit
  let Y:U→ℂ:=fun c=>r (1,c)
  have hYC:Continuous Y:=continuousOn_univ.mp (hR.comp (by fun_prop)
    (fun c _=>⟨by simp,mem_univ _⟩))
  have hYValue(c:U):orbitPoint d c (Y c) m=Z (J c):=by
    have he:=hVal (1,c) ⟨by simp,mem_univ _⟩
    change orbitPoint d c (Y c) m=g (1,c) at he
    rwa [show g (1,c)=R (J c,0) by simp [g],hZero] at he
  have hReg(c:U):cycleMultiplier d c (Y c) m≠0:=by
    intro hμ
    obtain ⟨i,hi,h0⟩:=(cycleMultiplier_eq_zero_iff hd c (Y c) m).mp hμ
    have hVal':orbitPoint d c (Y c) m=criticalOrbit d c (m-i):=by
      change orbitPoint d c (Y c) m=orbitPoint d c 0 (m-i)
      calc
        orbitPoint d c (Y c) m=orbitPoint d c (Y c) ((m-i)+i):=by rw [Nat.sub_add_cancel hi.le]
        _=orbitPoint d c (orbitPoint d c (Y c) i) (m-i):=orbitPoint_add d c (Y c) (m-i) i
        _=orbitPoint d c 0 (m-i):=by rw [h0]
    have hA:=periodic_endpoint_avoids_critical_values (d:=d) (m:=m) (n:=n) hd c.2 (hSpecs (J c)).1.2
    exact (not_mem_criticalValueSet_iff.mp hA) (m-i) (by omega) (by omega) ((hYValue c).symm.trans hVal')
  refine ⟨Y,hYC,fun c=>⟨by rw [hYValue];exact (hSpecs (J c)).1,by rw [hYValue];exact (hSpecs (J c)).2.1,hReg c⟩,?_⟩
  intro c hcM
  let sRay:ℝ→ℂ:=fun t=>rayPt χ c u ((1-t)*T c)
  let rRay:ℝ→ℂ:=fun t=>r (t,c)
  have hI:∀ t∈Ico (0:ℝ) 1,0<(1-t)*T c:=fun t ht=>mul_pos (sub_pos.2 ht.2) (hT c)
  have hrRay:ContinuousOn rRay (Ico 0 1):=hR.comp (by fun_prop)
    (fun t ht=>⟨⟨ht.1,ht.2.le⟩,mem_univ _⟩)
  have hsRay:ContinuousOn sRay (Ico 0 1):=(continuousOn_ray hd C hcM hu.1).comp
    (by fun_prop) hI
  have hSVal(t:ℝ)(ht:t∈Ico 0 1):
      (criticalIter d (c:ℂ))^[m] (sRay t)=g (t,c):=by
    rw [show sRay t=rayPt χ c u ((1-t)*T c) from rfl,map_iterate_ray hd C hcM hu.1 (hI t ht) m]
    have he:(d:ℝ)^m*T c*(1-t)>0:=mul_pos (mul_pos hQ (hT c)) (sub_pos.2 ht.2)
    rw [show g (t,c)=R (J c,(d:ℝ)^m*T c*(1-t)) from rfl,hPos _ _ he]
    have hRay:actualPeriodicRay d χ c v n ((d:ℝ)^m*T c*(1-t))=
        rayPt χ c v ((d:ℝ)^m*T c*(1-t)):=by
      classical
      rw [actualPeriodicRay,dite_eq_left hcM]
    rw [hRay]
    congr 1
    ring
  have hAgree:EqOn rRay sRay (Ico 0 1):=moving_iterate_roots_eqOn
    (d:=d) (by omega:0<d) m (convex_Ico _ _).isPreconnected (c:=fun _=>c.val)
    (g:=fun t=>g (t,c)) continuousOn_const hrRay hsRay
    (fun t ht=>hVal (t,c) ⟨⟨ht.1,ht.2.le⟩,mem_univ _⟩) hSVal
    (fun t ht=>hAvoid (t,c) ⟨⟨ht.1,ht.2.le⟩,mem_univ _⟩)
    (by norm_num:0∈Ico (0:ℝ) 1) (by dsimp [rRay,sRay];rw [hStart _ (mem_univ _),sub_zero,one_mul])
  let B:ℝ→ℂ:=fun s=>r (1-s/T c,c)
  have hBC:ContinuousOn B (Icc 0 (T c)):=hR.comp (by fun_prop) (by
    intro s hs
    have h1:0≤s/T c:=div_nonneg hs.1 (hT c).le
    have h2:s/T c≤1:=(div_le_iff₀ (hT c)).2 (by simpa using hs.2)
    exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩)
  have hlim:Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (Y c)):=by
    have hh:ContinuousWithinAt B (Icc 0 (T c)) 0:=hBC _ ⟨by norm_num,(hT c).le⟩
    have hLe:(𝓝[>] (0:ℝ))≤𝓝[Icc 0 (T c)] 0:=by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.2
        (mem_of_superset (Ioc_mem_nhdsGT (hT c)) (fun t ht=>⟨ht.1.le,ht.2⟩)))
    have he:=hh.tendsto.mono_left hLe
    change Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (B 0)) at he
    simpa [B,Y] using he
  apply hlim.congr'
  filter_upwards [Ioc_mem_nhdsGT (hT c)] with s hs
  have hτ:1-s/T c∈Ico (0:ℝ) 1:=by
    refine ⟨by
      have h: s/T c≤1:=(div_le_iff₀ (hT c)).2 (by simpa using hs.2)
      linarith,by linarith [div_pos hs.1 (hT c)]⟩
  have he:=hAgree hτ
  change B s=rayPt χ c u ((1-(1-s/T c))*T c) at he
  rw [show (1-(1-s/T c))*T c=s by field_simp [(hT c).ne'] <;> ring] at he
  exact he

end GeneralMultibrot.ActualEventualLandingMotion
