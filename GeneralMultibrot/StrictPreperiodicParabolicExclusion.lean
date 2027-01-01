/- Arbitrary-degree actual parameter rays: a rational ray accumulating
at a parabolic parameter must already be periodic, not strictly
preperiodic. Petersen–Ryd's backward-arc argument is implemented using
the actual first-return critical sheet and the canonical Abel inverse. -/
module
public import GeneralMultibrot.ActualAbelPeriodicArc
public import GeneralMultibrot.ParabolicArcBacklift

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ParabolicBasinPeriod GeneralMultibrot.ParabolicPhasePeriod
open GeneralMultibrot.ActualParabolicPhasePeriod GeneralMultibrot.ActualAbelPeriodicArc
open GeneralMultibrot.CanonicalParabolicInverse GeneralMultibrot.ParabolicArcBacklift

namespace GeneralMultibrot.StrictPreperiodicParabolicExclusion
set_option maxHeartbeats 1500000

/-- All actual normalized phase profiles at multiples of the
eventual period have connected images inside the true critical
value component, even BEFORE the phase becomes periodic. -/
theorem actual_parabolic_cluster_phase_is_periodic
    {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c u b : ℂ} (hc : c∈multibrotSet d) (hu : ‖u‖=1)
    (hcl : c∈closure (phaseParameters d φ u))
    {N : ℕ} (hN : 0<N) (hfix : orbitPoint d c b N=b)
    (hpara : cycleMultiplier d c b N=1)
    {l q : ℕ} (hq : 0<q) (hper : u^(d^(l+q))=u^(d^l))
    (hmin : ∀ j : ℕ,0<j→j<q→u^(d^(l+j))≠u^(d^l)) :
    u^(d^q)=u := by
  obtain ⟨hcI,hperiod⟩ := actual_parabolic_cluster_has_exact_basin_period hd C hc hu hcl hN hfix hpara hq hper hmin
  obtain ⟨_,hperN,b',hfix',hμ',hconv⟩ := actual_criticalValue_basin_converges hd hN hfix hpara
  let f := criticalIter d c
  let P := f^[q]
  let U := fatouComponent d c c
  have hperq : P '' U=U := (hperiod q).mpr dvd_rfl
  have hminq (j : ℕ) (hj : 0<j) (hj' : j<q) : f^[j] '' U≠U := by
    intro he
    exact (not_le_of_gt hj') (Nat.le_of_dvd hj ((hperiod j).mp he))
  have hcU : c∈U := mem_connectedComponentIn hcI
  have hPm : MapsTo P U U := fun z hz=>by
    have hh : P z∈P '' U := ⟨z,hz,rfl⟩
    rwa [hperq] at hh
  obtain ⟨hFixCommon,hMuCommon⟩ := multiplier_one_repeat (d:=d) hfix' hμ' q
  have hConvCommon : ∀ w∈U,Tendsto (fun j : ℕ=>(f^[N*q])^[j] w) atTop (𝓝 b') := by
    intro w hw
    have ht : Tendsto (fun j : ℕ=>q*j) atTop atTop :=
      tendsto_atTop_mono (fun j=>Nat.le_mul_of_pos_left j hq) tendsto_id
    refine ((hconv w hw).comp ht).congr fun j=>?_
    change (f^[N])^[q*j] w=(f^[N*q])^[j] w
    rw [← Function.iterate_mul,← Function.iterate_mul,mul_assoc]
  obtain ⟨m,V,Ψ,hm,hmEq,hVo,hVU,hΨ,hInj,hZero,hFV,hShift,hEntry,hFib,hDisks⟩ :=
    actual_minimal_basin_abel_with_chart hd (Nat.mul_pos hN hq) hq (dvd_mul_left q N)
      hcI hperq hFixCommon hMuCommon hConvCommon
  have hEq : f^[N*q]=P^[m] := by rw [hmEq,Function.iterate_mul]
  rw [hEq] at hFV hEntry hFib
  obtain ⟨J,N₀,hJ,hJ0,hJHigh,hN₀⟩ := canonical_parabolic_inverse_strip hd hcI hq hm hperq hminq
    hVo hVU hΨ hInj hZero hFV hShift hEntry hDisks
  obtain ⟨g,hG,hMap,hCenter,hStep,hScale,hDisj⟩ :=
    parabolic_cluster_univalent_profiles hd C hc hu hcl hN hfix hpara hq hper
  have hIter (i j : ℕ) (w : ℂ) (hw : w∈profileDomain) : f^[j] (g i w)=g (i+j) w := by
    induction j with
    | zero => simp
    | succ j ih=>rw [Function.iterate_succ_apply',ih,Nat.add_succ,hStep _ _ hw]
  have hMapU (j : ℕ) : MapsTo (g (q*j)) profileDomain U := by
    have hC : f^[q*j] c∈U := by rw [Function.iterate_mul]; exact hPm.iterate _ hcU
    have hpc : IsPreconnected (g (q*j) '' profileDomain) :=
      convex_profileDomain.isPreconnected.image _ (hG _).1.continuousOn
    have hin : g (q*j) '' profileDomain⊆interior (filledJuliaSet d c) := by
      rintro _ ⟨w,hw,rfl⟩; exact hMap _ hw
    have hmem : f^[q*j] c∈g (q*j) '' profileDomain := ⟨1,one_mem_profileDomain,hCenter _⟩
    have hh := hpc.subset_connectedComponentIn hmem hin
    rw [← connectedComponentIn_eq (hC : f^[q*j] c∈connectedComponentIn (interior (filledJuliaSet d c)) c)] at hh
    exact fun w hw=>hh ⟨w,hw,rfl⟩
  let a : ℕ→unitInterval→ℂ := fun j t=>g (q*j) (phaseSegment d q t)
  have haC (j : ℕ) : Continuous (a j) :=
    (hG _).1.continuousOn.comp_continuous (phaseSegment_cont _ _) (phaseSegment_dom hd hq)
  have haM (j : ℕ) (t : unitInterval) : a j t∈U := hMapU _ (phaseSegment_dom hd hq t)
  have ha0 (j : ℕ) : a j 0=P^[j] c := by
    dsimp [a]; rw [phaseSegment_zero,hCenter,Function.iterate_mul]
  have haP (j : ℕ) (t : unitInterval) : P (a j t)=a (j+1) t := by
    change f^[q] (g (q*j) (phaseSegment d q t))=g (q*(j+1)) (phaseSegment d q t)
    rw [hIter _ _ _ (phaseSegment_dom hd hq t),Nat.mul_succ]
  have haPI (j k : ℕ) (t : unitInterval) : P^[k] (a j t)=a (j+k) t := by
    induction k with
    | zero => simp
    | succ k ih=>rw [Function.iterate_succ_apply',ih,haP,Nat.add_assoc]
  have hShiftI (z : ℂ) (hz : z∈U) (k : ℕ) : Ψ (P^[k] z)=Ψ z+(k:ℂ) := by
    induction k with
    | zero => simp
    | succ k ih=>
      rw [Function.iterate_succ_apply',hShift _ (hPm.iterate _ hz),ih]
      push_cast; ring
  have hCenterΨ (j : ℕ) : Ψ (g (q*j) 1)=(j:ℂ) := by
    rw [hCenter,Function.iterate_mul,hShiftI _ hcU,hZero,zero_add]
  obtain ⟨Γ,hInit,hEnds,hNo,hReal⟩ := actual_abel_periodic_arc_homotopy hd hq
    (n:=q*l) (m:=m) (Nat.le_mul_of_pos_left _ hq) hper hPm hShift
    (fun z hz w hw he=>by
      obtain ⟨k,hk⟩ := (hFib z hz w hw).mp he
      refine ⟨k,?_⟩
      simpa only [Function.iterate_mul] using hk)
    (hG _).2 (hG _).1.continuousOn hΨ.continuousOn (hMapU l) hStep hScale
  have hInit' (t : unitInterval) : Γ (0,t)=Ψ (a l t)-(l:ℂ) := by
    rw [hInit,hCenterΨ]
  have hCompact : IsCompact (range (a l)) := isCompact_range (haC l)
  have hEntryCompact : ∀ᶠ k : ℕ in atTop,∀ z∈range (a l),(P^[m])^[k] z∈V :=
    eventually_iterate_mem_of_compact ((show Continuous f by unfold f criticalIter; fun_prop).iterate _ |>.iterate _)
      hVo hCompact hFV (by rintro z ⟨t,rfl⟩; exact hEntry _ (haM l t))
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range Γ.continuous).isBounded
  have hB0 : 0≤B := norm_nonneg (Γ (0,0)) |>.trans (hB _ (mem_range_self _))
  let M := B+(l:ℝ)+1
  have hM : 0<M := by dsimp [M]; positivity
  have hMany : ∀ᶠ k : ℕ in atTop,N₀≤k := eventually_ge_atTop _
  obtain ⟨k,hkV,hkD,hkBig⟩ := (hEntryCompact.and ((hDisks M hM).and hMany)).exists
  let n := l+m*k
  have hnBig : N₀≤n := hkBig.trans ((Nat.le_mul_of_pos_left k hm).trans (Nat.le_add_left _ _))
  have hnA (t : unitInterval) : a n t∈V := by
    have h := hkV _ (mem_range_self t)
    rw [← Function.iterate_mul,haPI] at h
    exact h
  have hnΨ (t : unitInterval) : Ψ (a n t)=(n:ℂ)+Γ (0,t) := by
    rw [show a n t=P^[m*k] (a l t) from (haPI _ _ _).symm,hShiftI _ (haM l t),hInit']
    dsimp [n]; push_cast; ring
  let X : unitInterval×unitInterval→ℂ := fun p=>(n:ℂ)+Γ p
  have hXcont : Continuous X := by unfold X; fun_prop
  have hX (s t : unitInterval) : X (s,t)∈Ψ '' V := by
    apply hkD
    rw [mem_ball_iff_norm]
    have he : X (s,t)-(m:ℂ)*(k:ℂ)=(l:ℂ)+Γ (s,t) := by dsimp [X,n]; push_cast; ring
    rw [he]
    have hb := hB _ (mem_range_self (s,t))
    have ht := norm_add_le (l:ℂ) (Γ (s,t))
    rw [Complex.norm_natCast] at ht
    dsimp [M]; linarith
  let A := invFunOn Ψ V
  have hA : DifferentiableOn ℂ A (Ψ '' V) :=
    DifferentiableOn.invFunOn (hΨ.mono hVU) hVo hInj
  let H : C(unitInterval×unitInterval,ℂ) := ⟨A∘X,
    hA.continuousOn.comp_continuous hXcont (fun v=>hX v.1 v.2)⟩
  have hHV (s t : unitInterval) : H (s,t)∈V := by
    obtain ⟨z,hz,he⟩ := hX s t
    change A (X (s,t))∈V
    rw [← he]
    exact invFunOn_apply_mem hz
  have hHc (s t : unitInterval) : Ψ (H (s,t))=(n:ℂ)+Γ (s,t) :=
    (show SurjOn Ψ V (Ψ '' V) from fun _ hy=>hy).rightInvOn_invFunOn (hX s t)
  have hHighReal (t : unitInterval) : (n:ℂ)+Γ (1,t)∈halfStrip ((N₀:ℝ)-1/2) 1 := by
    have hb : (N₀:ℝ)≤(n:ℝ) := by exact_mod_cast hnBig
    change (N₀:ℝ)-1/2<((n:ℂ)+Γ (1,t)).re ∧ |((n:ℂ)+Γ (1,t)).im|<1
    simp only [Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,zero_add,
      (hReal t).1,abs_zero,zero_lt_one,and_true]
    linarith [(hReal t).2.1]
  have hHFin (t : unitInterval) : H (1,t)=J ((n:ℂ)+Γ (1,t)) :=
    (hJHigh (hHighReal t)).symm
  have hHH : ArcHomotopy P Ψ J U c a Γ n H := by
    refine ⟨fun s t=>hVU (hHV s t),hHc,fun t=>?_,hHFin,fun s=>⟨?_,?_⟩⟩
    · exact hInj (hHV 0 t) (hnA t) ((hHc 0 t).trans (hnΨ t).symm)
    · have he : H (s,0)=H (1,0) := hInj (hHV s 0) (hHV 1 0) (by rw [hHc,hHc,(hEnds s).1,(hEnds 1).1])
      rw [he,hHFin,(hEnds 1).1,add_zero,canonical_inverse_nat hJ hJ0 n]
    · have he : H (s,1)=H (1,1) := hInj (hHV s 1) (hHV 1 1) (by rw [hHc,hHc,(hEnds s).2,(hEnds 1).2])
      rw [he,hHFin,(hEnds 1).2,← Nat.cast_succ,canonical_inverse_nat hJ hJ0 (n+1)]
  have hDown (j : ℕ) : (∃ H : C(unitInterval×unitInterval,ℂ),ArcHomotopy P Ψ J U c a Γ j H) →
      ∃ H : C(unitInterval×unitInterval,ℂ),ArcHomotopy P Ψ J U c a Γ 0 H := by
    induction j with
    | zero => exact id
    | succ j ih =>
      rintro ⟨Q,hQ⟩
      exact ih (backlift_abel_arc_one hd hcI hq hperq hminq hZero hShift hJ hJ0 haC haM ha0 haP hEnds hNo hReal hQ)
  obtain ⟨Q,hQ⟩ := hDown n ⟨H,hHH⟩
  have he : a 0 1=a 1 0 := by
    rw [← hQ.initial,(hQ.ends 0).2,ha0]
  by_contra hn
  have hz : g 0 (phaseSegment d q 1)=g q 1 := by
    change g (q*0) (phaseSegment d q 1)=g (q*1) (phaseSegment d q 0) at he
    simpa only [mul_zero,mul_one,phaseSegment_zero] using he
  have hneq : u^(d^0)≠u^(d^q) := by simpa using Ne.symm hn
  exact Set.disjoint_left.mp (hDisj 0 q hneq)
    ⟨phaseSegment d q 1,phaseSegment_dom hd hq 1,rfl⟩
    ⟨1,one_mem_profileDomain,hz.symm⟩

end GeneralMultibrot.StrictPreperiodicParabolicExclusion
