/-
Actual marked complete eventual ray profiles on a larger genuine
finite-cut domain. The lift depth m and the finite exclusion bound B
are independent, with m≤B. A variable continuous high outer level
allows compact graph motion that also controls any fixed critical
orbit index. No arbitrary access marking.
-/
module
public import GeneralMultibrot.ActualEventualLandingMotion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualPeriodicLandingJointEndpoint
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
namespace GeneralMultibrot.ActualEventualMarkedProfiles
set_option maxHeartbeats 3600000

/-- A marked physical ray, descending in height from t=0 to t=1.
The moving outer potential T can be chosen separately for a finite
graph and critical orbit index. -/
structure MarkedProfile (d m n B:ℕ) (hd:2≤d) (u:ℂ)
    (T:motionDomain d hd B n→ℝ) where
  X : (ℝ × motionDomain d hd B n) → ℂ
  cont : ContinuousOn X (Icc (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n)))
  initial : ∀c,X (0,c)=rayPt (fun p=>globalChi d hd p.1 p.2) c u (T c)
  positive_target : ∀p∈Ico (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n)),
    orbitPoint d p.2 (X p) m=actualPeriodicRay d
      (fun q=>globalChi d hd q.1 q.2) p.2 (u^(d^m)) n ((d:ℝ)^m*T p.2*(1-p.1))
  endpoint : ∀ c : motionDomain d hd B n,
    PeriodicPointOfPeriod d c (orbitPoint d c (X (1,c)) m) n ∧
      1<‖cycleMultiplier d c (orbitPoint d c (X (1,c)) m) n‖∧
      cycleMultiplier d c (X (1,c)) m≠0
  green : ∀p∈Icc (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n)),
    greenPotential d p.2 (X p)=T p.2*(1-p.1)
  high : ∀p∈Icc (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n)),
    greenPotential d p.2 0<T p.2*(1-p.1)→
      X p=rayPt (fun q=>globalChi d hd q.1 q.2) p.2 u (T p.2*(1-p.1))
  lands : ∀c:motionDomain d hd B n,(c:ℂ)∈multibrotSet d→
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (X (1,c)))

theorem criticalValueSet_mono_bound {d m B:ℕ} {c:ℂ} (hmB:m≤B) :
    criticalValueSet d c m⊆criticalValueSet d c B :=
  image_mono (Icc_subset_Icc_right hmB)

/-- Existence of an actually normalized complete moving ray profile
on any enlarged allowed cutoff domain. -/
theorem actual_marked_eventual_profile {d m n B:ℕ} (hd:2≤d) (hn:0<n) (hmB:m≤B)
    {u:ℂ} (hu:u∈eventualPhaseSet d m n)
    {T:motionDomain d hd B n→ℝ} (hTC:Continuous T)
    (hTH:∀c : motionDomain d hd B n,greenPotential d c 0<T c):
    Nonempty (MarkedProfile d m n B hd u T):=by
  let U:=motionDomain d hd B n
  let C:=globalChart d hd
  let φ:=fun p : ℂ × ℂ=>globalPhi d hd p.1 p.2
  let χ:=fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let v:=u^(d^m)
  have hv:‖v‖=1:=by simp [v,norm_pow,hu.1]
  have hvP:v^(d^n)=v:=hu.2
  let D:=LandingDomain d φ v n
  have hMem(c:U):(c:ℂ)∈D:=periodicLandingDomain_of_eventualForbidden_avoid hd hv hvP c.2
  let J:U→D:=fun c=>⟨c,hMem c⟩
  have hJ:Continuous J:=continuous_subtype_val.subtype_mk hMem
  obtain ⟨Z,R,hRc,hSpecs,hZero,hPos⟩:=exists_actual_periodic_ray_joint_closed hd C hv hn hvP
  have hT(c:U):0<T c:=(greenPotential_nonneg d hd c 0).trans_lt (hTH c)
  let g : (ℝ × U) → ℂ:=fun p=>R (J p.2,(d:ℝ)^m*T p.2*(1-p.1))
  have hg:Continuous g:=hRc.comp ((hJ.comp continuous_snd).prodMk
    (((continuous_const.mul (hTC.comp continuous_snd))).mul (continuous_const.sub continuous_fst)))
  let r₀:U→ℂ:=fun c=>rayPt χ c u (T c)
  have hInitC:ContinuousOn r₀ univ:=by
    let F:U→(ℂ × ℂ):=fun c=>(c,(Real.exp (T c):ℂ)*u)
    have hF:Continuous F:=continuous_subtype_val.prodMk ((continuous_ofReal.comp (Real.continuous_exp.comp hTC)).mul continuous_const)
    exact C.chi_cont.comp hF.continuousOn (fun c _=>target_any hu.1 (hTH c))
  have hQ:0<(d:ℝ)^m:=pow_pos (by exact_mod_cast (show 0<d by omega)) _
  have hQ1:1≤(d:ℝ)^m:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hG(c:U):greenPotential d c 0<(d:ℝ)^m*T c:=
    (hTH c).trans_le (le_mul_of_one_le_left (hT c).le hQ1)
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
    intro hbad
    have hb: g p∈criticalValueSet d p.2 B:=criticalValueSet_mono_bound hmB hbad
    have ht:0≤(d:ℝ)^m*T p.2*(1-p.1):=mul_nonneg (mul_pos hQ (hT p.2)).le (sub_nonneg.2 hp.1.2)
    rcases ht.lt_or_eq with ht|ht
    · change R (J p.2,(d:ℝ)^m*T p.2*(1-p.1))∈criticalValueSet d p.2 B at hb
      rw [hPos _ _ ht] at hb
      exact periodic_positive_ray_avoids_critical_values hd hn hv hvP p.2.2 ht hb
    · change R (J p.2,(d:ℝ)^m*T p.2*(1-p.1))∈criticalValueSet d p.2 B at hb
      rw [←ht,hZero] at hb
      exact periodic_endpoint_avoids_critical_values hd p.2.2 (hSpecs (J p.2)).1.2 hb
  obtain ⟨r,hR,hVal,hStart⟩:=lift_moving_parameter_iterate (d:=d) (by omega:0<d) m
    (A:=(univ:Set U)) (c:=fun p : ℝ × U =>p.2.val) (g:=g)
    (by fun_prop) hg.continuousOn hAvoid hInitC hInit
  have hYValue(c:U):orbitPoint d c (r (1,c)) m=Z (J c):=by
    have he:=hVal (1,c) ⟨by simp,mem_univ _⟩
    change orbitPoint d c (r (1,c)) m=g (1,c) at he
    rwa [show g (1,c)=R (J c,0) by simp [g],hZero] at he
  have hReg(c:U):cycleMultiplier d c (r (1,c)) m≠0:=by
    intro hμ
    obtain ⟨i,hi,h0⟩:=(cycleMultiplier_eq_zero_iff hd c (r (1,c)) m).mp hμ
    have hVal':orbitPoint d c (r (1,c)) m=criticalOrbit d c (m-i):=by
      change orbitPoint d c (r (1,c)) m=orbitPoint d c 0 (m-i)
      calc
        orbitPoint d c (r (1,c)) m=orbitPoint d c (r (1,c)) ((m-i)+i):=by rw [Nat.sub_add_cancel hi.le]
        _=orbitPoint d c (orbitPoint d c (r (1,c)) i) (m-i):=orbitPoint_add d c (r (1,c)) (m-i) i
        _=orbitPoint d c 0 (m-i):=by rw [h0]
    have hA:=periodic_endpoint_avoids_critical_values (d:=d) (m:=B) (n:=n) hd c.2 (hSpecs (J c)).1.2
    exact (not_mem_criticalValueSet_iff.mp hA) (m-i) (by omega) (by omega) ((hYValue c).symm.trans hVal')
  have hP(p : ℝ × U)(hp:p∈Ico (0:ℝ) 1×ˢ(univ:Set U)):
      orbitPoint d p.2 (r p) m=actualPeriodicRay d χ p.2 v n ((d:ℝ)^m*T p.2*(1-p.1)):=by
    have he:=hVal p ⟨⟨hp.1.1,hp.1.2.le⟩,hp.2⟩
    change orbitPoint d p.2 (r p) m=R (J p.2,(d:ℝ)^m*T p.2*(1-p.1)) at he
    rw [hPos _ _ (mul_pos (mul_pos hQ (hT p.2)) (sub_pos.2 hp.1.2))] at he
    exact he
  have hGreen(p : ℝ × U)(hp:p∈Icc (0:ℝ) 1×ˢ(univ:Set U)):
      greenPotential d p.2 (r p)=T p.2*(1-p.1):=by
    have he:=greenPotential_iterate d hd p.2 (r p) m
    rcases hp.1.2.lt_or_eq with ht|ht
    · rw [show (criticalIter d (p.2:ℂ))^[m] (r p)=orbitPoint d p.2 (r p) m from rfl,
        hP p ⟨⟨hp.1.1,ht⟩,hp.2⟩,actualPeriodicRay_green hd C hv hn hvP (hMem p.2).1
          (mul_pos (mul_pos hQ (hT p.2)) (sub_pos.2 ht))] at he
      exact mul_left_cancel₀ hQ.ne' (by simpa only [mul_assoc] using he.symm)
    · have hp':p=(1,p.2):=Prod.ext ht rfl
      rw [hp'] at he ⊢
      have hK:Z (J p.2)∈filledJuliaSet d p.2:=periodicPoint_bounded_orbit (hSpecs (J p.2)).1
      rw [show (criticalIter d (p.2:ℂ))^[m] (r (1,p.2))=orbitPoint d p.2 (r (1,p.2)) m from rfl,
        hYValue,greenPotential_zero_of_mem_filled hd hK] at he
      simp only [sub_self,mul_zero]
      exact (mul_eq_zero.mp he.symm).resolve_left hQ.ne'
  have hHigh(p : ℝ × U)(hp:p∈Icc (0:ℝ) 1×ˢ(univ:Set U))
      (hH:greenPotential d p.2 0<T p.2*(1-p.1)):
      r p=rayPt χ p.2 u (T p.2*(1-p.1)):=by
    let c:=p.2
    let S:=Icc (0:ℝ) p.1
    have hIv:S⊆Icc (0:ℝ) 1:=Icc_subset_Icc_right hp.1.2
    have hH'(t:ℝ)(ht:t∈S):greenPotential d c 0<(1-t)*T c:=by
      have hle:(1-p.1)*T c≤(1-t)*T c:=mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 _) (hT c).le
      exact (by simpa only [mul_comm] using hH : greenPotential d c 0<(1-p.1)*T c).trans_le hle
    let sRay:ℝ→ℂ:=fun t=>rayPt χ c u ((1-t)*T c)
    let rRay:ℝ→ℂ:=fun t=>r (t,c)
    have hrRay:ContinuousOn rRay S:=hR.comp (by fun_prop) (fun t ht=>⟨hIv ht,mem_univ _⟩)
    have hsRay:ContinuousOn sRay S:=(continuousOn_ray_any C hu.1).comp (by fun_prop) hH'
    have hSVal(t:ℝ)(ht:t∈S):(criticalIter d (c:ℂ))^[m] (sRay t)=g (t,c):=by
      have hH0:=hH' t ht
      have hHp:0<(1-t)*T c:=(greenPotential_nonneg d hd c 0).trans_lt hH0
      have hGT:greenPotential d c 0<(d:ℝ)^m*T c*(1-t):=by
        have hle: (1-t)*T c≤(d:ℝ)^m*((1-t)*T c):=le_mul_of_one_le_left hHp.le hQ1
        exact hH0.trans_le (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hle)
      have hMap:=map_iterate_ray_any hd C hu.1 hH0 m
      change orbitPoint d c (sRay t) m=rayPt χ c v ((d:ℝ)^m*((1-t)*T c)) at hMap
      change orbitPoint d c (sRay t) m=R (J c,(d:ℝ)^m*T c*(1-t))
      rw [hMap,hPos _ _ ((greenPotential_nonneg d hd c 0).trans_lt hGT),
        actualPeriodicRay_eq_high hd C hv hn hvP (hMem c).1 hGT]
      congr 1
      ring
    have hh:EqOn rRay sRay S:=moving_iterate_roots_eqOn (d:=d) (by omega:0<d) m
      (convex_Icc _ _).isPreconnected (c:=fun _=>c.val) (g:=fun t=>g (t,c))
      continuousOn_const hrRay hsRay
      (fun t ht=>hVal (t,c) ⟨hIv ht,mem_univ _⟩) hSVal
      (fun t ht=>hAvoid (t,c) ⟨hIv ht,mem_univ _⟩)
      ⟨le_rfl,hp.1.1⟩ (by dsimp [rRay,sRay];rw [hStart _ (mem_univ _),sub_zero,one_mul])
    have he:=hh ⟨hp.1.1,le_rfl⟩
    change r p=rayPt χ p.2 u ((1-p.1)*T p.2) at he
    simpa only [mul_comm] using he
  refine ⟨⟨r,hR,fun c=>hStart c (mem_univ _),hP,
    fun c=>⟨by rw [hYValue];exact (hSpecs (J c)).1,by rw [hYValue];exact (hSpecs (J c)).2.1,hReg c⟩,
    hGreen,hHigh,?_⟩⟩
  intro c hcM
  let Bfun:ℝ→ℂ:=fun s=>r (1-s/T c,c)
  have hBC:ContinuousOn Bfun (Icc 0 (T c)):=hR.comp (by fun_prop) (by
    intro s hs
    have h1:0≤s/T c:=div_nonneg hs.1 (hT c).le
    have h2:s/T c≤1:=(div_le_iff₀ (hT c)).2 (by simpa using hs.2)
    exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩)
  have hlim:Tendsto Bfun (𝓝[>] (0:ℝ)) (𝓝 (r (1,c))):=by
    have hh:ContinuousWithinAt Bfun (Icc 0 (T c)) 0:=hBC _ ⟨by norm_num,(hT c).le⟩
    have hLe:(𝓝[>] (0:ℝ))≤𝓝[Icc 0 (T c)] 0:=by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.2
        (mem_of_superset (Ioc_mem_nhdsGT (hT c)) (fun t ht=>⟨ht.1.le,ht.2⟩)))
    have he:=hh.tendsto.mono_left hLe
    change Tendsto Bfun (𝓝[>] (0:ℝ)) (𝓝 (Bfun 0)) at he
    simpa [Bfun] using he
  apply hlim.congr'
  filter_upwards [Ioc_mem_nhdsGT (hT c)] with s hs
  have hτ:1-s/T c∈Icc (0:ℝ) 1:=by
    refine ⟨by
      have h:s/T c≤1:=(div_le_iff₀ (hT c)).2 (by simpa using hs.2)
      linarith,by linarith [div_pos hs.1 (hT c)]⟩
  have hEq:T c*(1-(1-s/T c))=s:=by field_simp [(hT c).ne'] <;> ring
  have hHigh':greenPotential d c 0<T c*(1-(1-s/T c)):=by rw [greenPotential_zero_of_mem hd hcM,hEq];exact hs.1
  have he:=hHigh (1-s/T c,c) ⟨hτ,mem_univ _⟩ hHigh'
  change Bfun s=rayPt χ c u (T c*(1-(1-s/T c))) at he
  rw [hEq] at he
  exact he

end GeneralMultibrot.ActualEventualMarkedProfiles
