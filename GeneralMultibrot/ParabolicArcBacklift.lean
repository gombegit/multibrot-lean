/- Lift the actual normalized periodic-Abel arc all the way back
through the critical-value first return. -/
module
public import GeneralMultibrot.CanonicalParabolicInverse
public import GeneralMultibrot.ActualFirstReturnHomotopy
public import GeneralMultibrot.PeriodicArcLatticeHomotopy

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.ActualFirstReturnHomotopy GeneralMultibrot.CanonicalParabolicInverse

namespace GeneralMultibrot.ParabolicArcBacklift
set_option maxHeartbeats 1000000

structure ArcHomotopy (P Ψ J : ℂ→ℂ) (U : Set ℂ) (c : ℂ)
    (a : ℕ→unitInterval→ℂ) (Γ : C(unitInterval×unitInterval,ℂ)) (n : ℕ)
    (H : C(unitInterval×unitInterval,ℂ)) : Prop where
  maps : ∀ s t,H (s,t)∈U
  coord : ∀ s t,Ψ (H (s,t))=(n:ℂ)+Γ (s,t)
  initial : ∀ t,H (0,t)=a n t
  final : ∀ t,H (1,t)=J ((n:ℂ)+Γ (1,t))
  ends : ∀ s,H (s,0)=P^[n] c ∧ H (s,1)=P^[n+1] c

theorem canonical_inverse_nat {P Ψ J : ℂ→ℂ} {U : Set ℂ} {c : ℂ}
    (hJ : InverseStrip P Ψ U (-1/2) 1 J) (hJ0 : J 0=c) (n : ℕ) :
    J (n:ℂ)=P^[n] c := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hn : (n:ℂ)∈halfStrip (-1/2) 1 := by
      change (-1/2:ℝ)<(n:ℂ).re ∧ |(n:ℂ).im|<1
      simp only [Complex.natCast_re,Complex.natCast_im,abs_zero,zero_lt_one,and_true]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [Nat.cast_succ,hJ.shift _ hn,ih,Function.iterate_succ_apply']

theorem backlift_abel_arc_one {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {Ψ J : ℂ→ℂ} (hZero : Ψ c=0)
    (hShift : ∀ z∈fatouComponent d c c,Ψ ((criticalIter d c)^[p] z)=Ψ z+1)
    (hJ : InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) (-1/2) 1 J)
    (hJ0 : J 0=c)
    {a : ℕ→unitInterval→ℂ} (haC : ∀ n,Continuous (a n))
    (haM : ∀ n t,a n t∈fatouComponent d c c)
    (ha0 : ∀ n,a n 0=((criticalIter d c)^[p])^[n] c)
    (haP : ∀ n t,(criticalIter d c)^[p] (a n t)=a (n+1) t)
    {Γ : C(unitInterval×unitInterval,ℂ)}
    (hEnds : ∀ s,Γ (s,0)=0 ∧ Γ (s,1)=1)
    (hNo : ∀ s t,t≠0→t≠1→∀ j : ℤ,Γ (s,t)≠(j:ℂ))
    (hReal : ∀ t,(Γ (1,t)).im=0 ∧ 0≤(Γ (1,t)).re ∧ (Γ (1,t)).re≤1)
    {n : ℕ} {H : C(unitInterval×unitInterval,ℂ)}
    (hH : ArcHomotopy ((criticalIter d c)^[p]) Ψ J (fatouComponent d c c) c a Γ (n+1) H) :
    ∃ Q : C(unitInterval×unitInterval,ℂ),
      ArcHomotopy ((criticalIter d c)^[p]) Ψ J (fatouComponent d c c) c a Γ n Q := by
  let P := (criticalIter d c)^[p]
  let U := fatouComponent d c c
  have hcU : c∈U := mem_connectedComponentIn hc
  have hPm : MapsTo P U U := fun z hz=>by
    have h : P z∈P '' U := ⟨z,hz,rfl⟩
    rw [show P '' U=U from hper] at h
    exact h
  have hAvoid (s t : unitInterval) : H (s,t)≠c := by
    intro he
    have h := hH.coord s t
    rw [he,hZero] at h
    by_cases ht0 : t=0
    · rw [ht0,(hEnds s).1,add_zero] at h
      exact (Nat.cast_ne_zero.mpr (by omega : n+1≠0)) h.symm
    by_cases ht1 : t=1
    · rw [ht1,(hEnds s).2,← Nat.cast_succ] at h
      exact (Nat.cast_ne_zero.mpr (by omega : n+1+1≠0)) h.symm
    · apply hNo s t ht0 ht1 (-((n+1:ℕ):ℤ))
      push_cast at h ⊢
      linear_combination -h
  have hz : P^[n] c∈U := hPm.iterate _ hcU
  obtain ⟨Q,hQm,hQ0,hQE⟩ := lift_firstReturn_homotopy hd hc hp hper hmin H hH.maps hAvoid hz
    (fun s=>by rw [(hH.ends s).1,Function.iterate_succ_apply'])
  have hQcoord (s t : unitInterval) : Ψ (Q (s,t))=(n:ℂ)+Γ (s,t) := by
    have h := hShift _ (hQm s t)
    rw [hQE,hH.coord] at h
    push_cast at h
    linear_combination -h
  have hQInit (t : unitInterval) : Q (0,t)=a n t := by
    have he := firstReturn_lift_unique hd hc hp hper hmin
      (X:=unitInterval) (D:=univ) isPreconnected_univ
      (H:=fun t=>H (0,t)) (Q:=fun t=>Q (0,t)) (Q':=a n)
      (by fun_prop) (haC n).continuousOn
      (fun t _=>hQm 0 t) (fun t _=>haM n t)
      (fun t _=>hQE 0 t) (fun t _=>(haP n t).trans (hH.initial t).symm)
      (fun t _=>hAvoid 0 t) (w₀:=0) (mem_univ _) ((hQ0 0).trans (ha0 n).symm)
    exact he (mem_univ t)
  have hDom (j : ℕ) (t : unitInterval) : (j:ℂ)+Γ (1,t)∈halfStrip (-1/2) 1 := by
    change (-1/2:ℝ)<((j:ℂ)+Γ (1,t)).re ∧ |((j:ℂ)+Γ (1,t)).im|<1
    simp only [Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,zero_add,
      (hReal t).1,abs_zero,zero_lt_one,and_true]
    linarith [Nat.cast_nonneg (α:=ℝ) j,(hReal t).2.1]
  let B : unitInterval→ℂ := fun t=>J ((n:ℂ)+Γ (1,t))
  have hBc : Continuous B := hJ.holo.continuousOn.comp_continuous
    (by fun_prop : Continuous fun t : unitInterval=>(n:ℂ)+Γ (1,t)) (hDom n)
  have hB0 : B 0=P^[n] c := by
    dsimp [B]; rw [(hEnds 1).1,add_zero,canonical_inverse_nat hJ hJ0 n]
  have hBE (t : unitInterval) : P (B t)=H (1,t) := by
    change (criticalIter d c)^[p] (J ((n:ℂ)+Γ (1,t)))=H (1,t)
    rw [← hJ.shift _ (hDom n t),hH.final]
    congr 1
    push_cast; ring
  have hQFin (t : unitInterval) : Q (1,t)=B t := by
    have he := firstReturn_lift_unique hd hc hp hper hmin
      (X:=unitInterval) (D:=univ) isPreconnected_univ
      (H:=fun t=>H (1,t)) (Q:=fun t=>Q (1,t)) (Q':=B)
      (by fun_prop) hBc.continuousOn
      (fun t _=>hQm 1 t) (fun t _=>hJ.maps (hDom n t))
      (fun t _=>hQE 1 t) (fun t _=>hBE t)
      (fun t _=>hAvoid 1 t) (w₀:=0) (mem_univ _) ((hQ0 1).trans hB0.symm)
    exact he (mem_univ t)
  have hB1 : B 1=P^[n+1] c := by
    change J ((n:ℂ)+Γ (1,1))=((criticalIter d c)^[p])^[n+1] c
    rw [(hEnds 1).2,← Nat.cast_succ,canonical_inverse_nat hJ hJ0 (n+1)]
  have hQ1 (s : unitInterval) : Q (s,1)=P^[n+1] c := by
    have he := firstReturn_lift_unique hd hc hp hper hmin
      (X:=unitInterval) (D:=univ) isPreconnected_univ
      (H:=fun s=>H (s,1)) (Q:=fun s=>Q (s,1)) (Q':=fun _=>P^[n+1] c)
      (by fun_prop) continuousOn_const
      (fun s _=>hQm s 1) (fun _ _=>hPm.iterate _ hcU)
      (fun s _=>hQE s 1) (fun s _=>by rw [(hH.ends s).2]; change P (P^[n+1] c)=P^[n+1+1] c; exact (Function.iterate_succ_apply' P (n+1) c).symm)
      (fun s _=>hAvoid s 1) (w₀:=1) (mem_univ _) ((hQFin 1).trans hB1)
    exact he (mem_univ s)
  exact ⟨Q,hQm,hQcoord,hQInit,hQFin,fun s=>⟨hQ0 s,hQ1 s⟩⟩

end GeneralMultibrot.ParabolicArcBacklift
