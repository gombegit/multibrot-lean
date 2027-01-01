/- A periodic normalized actual ray profile gives a simple
Abel-cylinder loop; all integer translates are audited at the
same physical profile, not merely formally declared disjoint. -/
module
public import GeneralMultibrot.ActualParabolicPhasePeriod
public import GeneralMultibrot.PeriodicArcLatticeHomotopy

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.ParabolicPhasePeriod
open GeneralMultibrot.PeriodicArcLatticeHomotopy

namespace GeneralMultibrot.ActualAbelPeriodicArc
set_option maxHeartbeats 1000000

def phaseSegment (d q : ℕ) (t : unitInterval) : ℂ :=
  ((1+(t:ℝ)*((d:ℝ)^q-1):ℝ):ℂ)

theorem phaseSegment_cont (d q : ℕ) : Continuous (phaseSegment d q) := by
  unfold phaseSegment; fun_prop

theorem phaseSegment_zero (d q : ℕ) : phaseSegment d q 0=1 := by simp [phaseSegment]

theorem phaseSegment_one (d q : ℕ) : phaseSegment d q 1=(d:ℂ)^q := by
  simp [phaseSegment]

theorem phaseSegment_range {d q : ℕ} (hd : 2≤d) (hq : 0<q) (t : unitInterval) :
    1≤(phaseSegment d q t).re ∧ (phaseSegment d q t).re≤(d:ℝ)^q := by
  have hD : 1<(d:ℝ)^q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
  simp only [phaseSegment,Complex.ofReal_re]
  constructor
  · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hD.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hD.le)]

theorem phaseSegment_dom {d q : ℕ} (hd : 2≤d) (hq : 0<q) (t : unitInterval) :
    phaseSegment d q t∈profileDomain := by
  change (1:ℝ)/2<(phaseSegment d q t).re
  linarith [(phaseSegment_range hd hq t).1]

theorem phaseSegment_lt {d q : ℕ} (hd : 2≤d) (hq : 0<q) {t : unitInterval} (ht : t≠1) :
    (phaseSegment d q t).re<(d:ℝ)^q := by
  have hD : 1<(d:ℝ)^q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
  have ht' : (t:ℝ)<1 := lt_of_le_of_ne t.2.2 (fun he=>ht (Subtype.ext he))
  simp only [phaseSegment,Complex.ofReal_re]
  nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hD)]

theorem scaled_phaseSegment_mem {d q : ℕ} (hd : 2≤d) (hq : 0<q) (k : ℕ) (t : unitInterval) :
    (d:ℂ)^(q*k)*phaseSegment d q t∈profileDomain :=
  powScale_mem_profileDomain hd (phaseSegment_dom hd hq t)

/-- Half-open positive return segments never overlap under different
integer scales. This supplies the actual quotient arc injectivity. -/
theorem scaled_phaseSegment_unique {d q i j : ℕ} (hd : 2≤d) (hq : 0<q)
    {s t : unitInterval} (hs : s≠1) (ht : t≠1)
    (he : (d:ℂ)^(q*i)*phaseSegment d q s=(d:ℂ)^(q*j)*phaseSegment d q t) :
    s=t := by
  let D : ℝ := (d:ℝ)^q
  have hD : 1<D := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
  have hDer : D^i*(phaseSegment d q s).re=D^j*(phaseSegment d q t).re := by
    have he' := congrArg Complex.re he
    simp only [Complex.mul_re,← Complex.ofReal_natCast,← Complex.ofReal_pow,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he'
    simpa [D,pow_mul] using he'
  have hsi : 1≤(phaseSegment d q s).re := (phaseSegment_range hd hq s).1
  have hti : 1≤(phaseSegment d q t).re := (phaseSegment_range hd hq t).1
  have hsD : (phaseSegment d q s).re<D := phaseSegment_lt hd hq hs
  have htD : (phaseSegment d q t).re<D := phaseSegment_lt hd hq ht
  have hij : i=j := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have h1 : D^i*(phaseSegment d q s).re<D^(i+1) := by
        rw [pow_succ]; exact mul_lt_mul_of_pos_left hsD (pow_pos (by linarith) _)
      have h2 : D^(i+1)≤D^j := pow_le_pow_right₀ hD.le (by omega)
      have h3 : D^j≤D^j*(phaseSegment d q t).re := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hti (pow_nonneg (by linarith) j)
      linarith
    · have h1 : D^j*(phaseSegment d q t).re<D^(j+1) := by
        rw [pow_succ]; exact mul_lt_mul_of_pos_left htD (pow_pos (by linarith) _)
      have h2 : D^(j+1)≤D^i := pow_le_pow_right₀ hD.le (by omega)
      have h3 : D^i≤D^i*(phaseSegment d q s).re := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsi (pow_nonneg (by linarith) i)
      linarith
  subst j
  have he'' : (phaseSegment d q s).re=(phaseSegment d q t).re :=
    mul_left_cancel₀ (pow_ne_zero _ (by linarith : D≠0)) hDer
  apply Subtype.ext
  simp only [phaseSegment,Complex.ofReal_re] at he''
  have hne : (d:ℝ)^q-1≠0 := by dsimp [D] at hD; linarith
  exact mul_right_cancel₀ hne (by linarith)

/-- Distinct half-open points on a periodic actual profile cannot
have Abel coordinates congruent modulo integers. -/
theorem actual_abel_periodic_arc_inj {d q l n m : ℕ} (hd : 2≤d) (hq : 0<q)
    {c u : ℂ} (hn : l≤n) (hper : u^(d^(l+q))=u^(d^l))
    {U : Set ℂ} {Ψ : ℂ→ℂ} {g : ℕ→ℂ→ℂ}
    (hPU : MapsTo ((criticalIter d c)^[q]) U U)
    (hShift : ∀ z∈U,Ψ ((criticalIter d c)^[q] z)=Ψ z+1)
    (hFib : ∀ z∈U,∀ w∈U,Ψ z=Ψ w →
      ∃ k : ℕ,((criticalIter d c)^[q*m])^[k] z=((criticalIter d c)^[q*m])^[k] w)
    (hInj : InjOn (g n) profileDomain)
    (hGmap : MapsTo (g n) profileDomain U)
    (hStep : ∀ i w,w∈profileDomain→g (i+1) w=criticalIter d c (g i w))
    (hScale : ∀ i k,u^(d^(i+k))=u^(d^i)→∀ w∈profileDomain,g (i+k) w=g i ((d:ℂ)^k*w))
    {s t : unitInterval} (hs : s≠1) (ht : t≠1)
    (hProj : Complex.exp (turnFactor*Ψ (g n (phaseSegment d q s)))=
      Complex.exp (turnFactor*Ψ (g n (phaseSegment d q t)))) :
    s=t := by
  let P := (criticalIter d c)^[q]
  let f := criticalIter d c
  have hIter (i k : ℕ) (w : ℂ) (hw : w∈profileDomain) : f^[k] (g i w)=g (i+k) w := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,Nat.add_succ,hStep _ _ hw]
  have hShiftI (z : ℂ) (hz : z∈U) (k : ℕ) : Ψ (P^[k] z)=Ψ z+(k:ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',hShift _ (hPU.iterate _ hz),ih]
      push_cast; ring
  let x := g n (phaseSegment d q s)
  let y := g n (phaseSegment d q t)
  obtain ⟨j,hj⟩ := period_exponential_eq_integer (m:=1) (by omega) (by simpa [x,y,turnFactor] using hProj)
  have hj' : Ψ x=Ψ y+(j:ℂ) := by simpa using hj
  let j₁ := (-j).toNat
  let j₂ := j.toNat
  have hjCast : (j:ℂ)=(j₂:ℂ)-(j₁:ℂ) := by exact_mod_cast (Int.toNat_sub_toNat_neg j).symm
  have hxU : x∈U := hGmap (phaseSegment_dom hd hq s)
  have hyU : y∈U := hGmap (phaseSegment_dom hd hq t)
  have he : Ψ (P^[j₁] x)=Ψ (P^[j₂] y) := by
    rw [hShiftI _ hxU,hShiftI _ hyU,hj',hjCast]; ring
  obtain ⟨k,hk⟩ := hFib _ (hPU.iterate _ hxU) _ (hPU.iterate _ hyU) he
  have hX (i : ℕ) (v : unitInterval) :
      ((f^[q*m])^[k]) (P^[i] (g n (phaseSegment d q v)))=
        g n ((d:ℂ)^(q*(i+m*k))*phaseSegment d q v) := by
    rw [← Function.iterate_mul]
    change f^[q*m*k] (f^[q]^[i] (g n (phaseSegment d q v)))=_
    rw [← Function.iterate_mul,← Function.iterate_add_apply,
      show q*m*k+q*i=q*(i+m*k) by ring,hIter _ _ _ (phaseSegment_dom hd hq v),
      hScale _ _ (phase_period_multiple hper hn _) _ (phaseSegment_dom hd hq v)]
  change ((f^[q*m])^[k]) (P^[j₁] x)=((f^[q*m])^[k]) (P^[j₂] y) at hk
  rw [show x=g n (phaseSegment d q s) from rfl,show y=g n (phaseSegment d q t) from rfl,hX,hX] at hk
  exact scaled_phaseSegment_unique hd hq hs ht
    (hInj (scaled_phaseSegment_mem hd hq _ _) (scaled_phaseSegment_mem hd hq _ _) hk)

/-- A simple actual Abel-projected arc has a relative lattice
homotopy after translating its two endpoints to zero and one. -/
theorem actual_abel_periodic_arc_homotopy {d q l n m : ℕ} (hd : 2≤d) (hq : 0<q)
    {c u : ℂ} (hn : l≤n) (hper : u^(d^(l+q))=u^(d^l))
    {U : Set ℂ} {Ψ : ℂ→ℂ} {g : ℕ→ℂ→ℂ}
    (hPU : MapsTo ((criticalIter d c)^[q]) U U)
    (hShift : ∀ z∈U,Ψ ((criticalIter d c)^[q] z)=Ψ z+1)
    (hFib : ∀ z∈U,∀ w∈U,Ψ z=Ψ w →
      ∃ k : ℕ,((criticalIter d c)^[q*m])^[k] z=((criticalIter d c)^[q*m])^[k] w)
    (hInj : InjOn (g n) profileDomain)
    (hCont : ContinuousOn (g n) profileDomain) (hΨ : ContinuousOn Ψ U)
    (hGmap : MapsTo (g n) profileDomain U)
    (hStep : ∀ i w,w∈profileDomain→g (i+1) w=criticalIter d c (g i w))
    (hScale : ∀ i k,u^(d^(i+k))=u^(d^i)→∀ w∈profileDomain,g (i+k) w=g i ((d:ℂ)^k*w)) :
    ∃ Γ : C(unitInterval×unitInterval,ℂ),
      (∀ t,Γ (0,t)=Ψ (g n (phaseSegment d q t))-Ψ (g n 1)) ∧
      (∀ s,Γ (s,0)=0 ∧ Γ (s,1)=1) ∧
      (∀ s t,t≠0→t≠1→∀ j : ℤ,Γ (s,t)≠(j:ℂ)) ∧
      (∀ t,(Γ (1,t)).im=0 ∧ 0≤(Γ (1,t)).re ∧ (Γ (1,t)).re≤1) := by
  let f := criticalIter d c
  have hIter (i k : ℕ) (w : ℂ) (hw : w∈profileDomain) : f^[k] (g i w)=g (i+k) w := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,Nat.add_succ,hStep _ _ hw]
  have hqp : u^(d^(n+q))=u^(d^n) := by simpa using phase_period_multiple hper hn 1
  have hEq : g n ((d:ℂ)^q)=f^[q] (g n 1) := by
    rw [hIter _ _ _ one_mem_profileDomain,hScale _ _ hqp _ one_mem_profileDomain,mul_one]
  let γ : Path (0:ℂ) 1 := {
    toFun := fun t=>Ψ (g n (phaseSegment d q t))-Ψ (g n 1)
    continuous_toFun := ((hΨ.comp hCont hGmap).comp_continuous (phaseSegment_cont _ _)
      (phaseSegment_dom hd hq)).sub continuous_const
    source' := by rw [phaseSegment_zero,sub_self]
    target' := by rw [phaseSegment_one,hEq,hShift _ (hGmap one_mem_profileDomain)]; ring }
  let K := fun t : unitInterval=>Complex.exp (turnFactor*γ t)
  have hK : Continuous K := by unfold K; fun_prop
  have hK0 : K 0=1 := by simp [K,γ.source]
  have hK1 : K 1=1 := by
    change Complex.exp (turnFactor*γ 1)=1
    rw [γ.target]
    simpa using exp_turnFactor_int 1
  have hInjK (s t : unitInterval) (hs : s≠1) (ht : t≠1) (he : K s=K t) : s=t := by
    apply actual_abel_periodic_arc_inj hd hq hn hper hPU hShift hFib hInj hGmap hStep hScale hs ht
    change Complex.exp (turnFactor*(Ψ (g n (phaseSegment d q s))-Ψ (g n 1)))=
      Complex.exp (turnFactor*(Ψ (g n (phaseSegment d q t))-Ψ (g n 1))) at he
    rw [mul_sub,mul_sub,Complex.exp_sub,Complex.exp_sub] at he
    exact (div_left_inj' (Complex.exp_ne_zero _)).mp he
  let π : ℝ→unitInterval := projIcc 0 1 zero_le_one
  have hπ : Continuous π := continuous_projIcc
  have hπval (v : unitInterval) : π (v:ℝ)=v := projIcc_val _ _
  have hπ0 : π 0=0 := hπval 0
  have hπ1 : π 1=1 := hπval 1
  have hJordan : IsJordanCurve (range K) := by
    have htr := TauCeti.isJordanCurve_image_Icc (γ:=K∘π) (a:=0) (b:=1)
      zero_lt_one (hK.comp hπ).continuousOn (by simp [Function.comp_apply,hπ0,hπ1,hK0,hK1])
      (by
        intro x hx y hy he
        let x' : unitInterval := ⟨x,⟨hx.1,hx.2.le⟩⟩
        let y' : unitInterval := ⟨y,⟨hy.1,hy.2.le⟩⟩
        have he' : K x'=K y' := by
          change K (π (x':ℝ))=K (π (y':ℝ)) at he
          rwa [hπval,hπval] at he
        have hx' : x'≠1 := fun h=>hx.2.ne (congrArg Subtype.val h)
        have hy' : y'≠1 := fun h=>hy.2.ne (congrArg Subtype.val h)
        exact congrArg Subtype.val (hInjK x' y' hx' hy' he'))
    have he : (K∘π) '' Icc 0 1=range K := by
      ext w; constructor
      · rintro ⟨x,_,rfl⟩; exact ⟨π x,rfl⟩
      · rintro ⟨t,rfl⟩; exact ⟨(t:ℝ),t.2,congrArg K (hπval t)⟩
    rwa [he] at htr
  have hNo : ∀ t : unitInterval,t≠0→t≠1→K t≠1 := by
    intro t ht0 ht1 he
    exact ht0 (hInjK t 0 ht1 (by intro h; have h' := congrArg Subtype.val h; norm_num at h') (he.trans hK0.symm))
  exact periodic_arc_lattice_homotopy γ hJordan hNo

/-- Invariant open absorbing sets capture every compact subset
uniformly in finite forward time. -/
theorem eventually_iterate_mem_of_compact {X : Type*} [TopologicalSpace X]
    {F : X→X} (hF : Continuous F) {V K : Set X} (hVo : IsOpen V)
    (hK : IsCompact K) (hMap : MapsTo F V V)
    (hEntry : ∀ z∈K,∃ j : ℕ,F^[j] z∈V) :
    ∀ᶠ n : ℕ in atTop,∀ z∈K,F^[n] z∈V := by
  classical
  let O : ℕ→Set X := fun n=>(F^[n]) ⁻¹' V
  have hOo (n : ℕ) : IsOpen (O n) := hVo.preimage (hF.iterate n)
  have hCov : K⊆⋃ n,O n := by
    intro z hz
    obtain ⟨j,hj⟩ := hEntry z hz
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover O hOo hCov
  refine eventually_atTop.2 ⟨I.sup id,fun n hn z hz=>?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hI hz)
  obtain ⟨hji,hv⟩ := mem_iUnion.mp hj
  have hle : j≤n := (Finset.le_sup (f:=id) hji).trans hn
  rw [← Nat.sub_add_cancel hle,Function.iterate_add_apply]
  exact hMap.iterate _ hv

end GeneralMultibrot.ActualAbelPeriodicArc
