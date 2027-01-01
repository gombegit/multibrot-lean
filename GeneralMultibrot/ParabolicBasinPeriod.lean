/- Actual critical-value immediate basin and its minimal positive
return, together with a common-depth global Abel coordinate
adapted to the true minimal component period. -/
module

public import GeneralMultibrot.ParabolicBasinAbel
public import GeneralMultibrot.ParabolicFirstReturnAbel

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ParabolicCriticalBasin
open GeneralMultibrot.ParabolicBasinAbel GeneralMultibrot.ParabolicFirstReturnAbel

namespace GeneralMultibrot.ParabolicBasinPeriod
set_option maxHeartbeats 750000

/-- Critical value sits in a periodic immediate basin and its
return iterates converge throughout that actual component to a
multiplier-one fixed point of the return. -/
theorem actual_criticalValue_basin_converges {d N : ℕ} (hd : 2≤d)
    {c b : ℂ} (hN : 0<N) (hfix : (criticalIter d c)^[N] b=b)
    (hμ : cycleMultiplier d c b N=1) :
    c∈interior (filledJuliaSet d c) ∧
    (criticalIter d c)^[N] '' fatouComponent d c c=fatouComponent d c c ∧
    ∃ b' : ℂ,(criticalIter d c)^[N] b'=b' ∧ cycleMultiplier d c b' N=1 ∧
      ∀ z∈fatouComponent d c c,Tendsto
        (fun j : ℕ=>((criticalIter d c)^[N])^[j] z) atTop (𝓝 b') := by
  obtain ⟨z,hzI,hper,⟨i,hi,h0⟩,P,hPo,hzP,hP,hconv⟩ :=
    actual_parabolic_component_captures_critical hd hN hfix hμ
  let f := criticalIter d c
  let U := fatouComponent d c z
  let C := fatouComponent d c c
  let F := f^[N]
  let L := f^[i+1]
  have h0I : (0:ℂ)∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ h0
  have hcI : c∈interior (filledJuliaSet d c) := by
    have h := h0I
    rw [← preimage_interior_filled hd c] at h
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using h
  have him : L '' U=C := by
    change (f^[i+1]) '' U=C
    rw [show f^[i+1]=f ∘ f^[i] from Function.iterate_succ' f i,image_comp]
    have heq : f^[i] '' U=fatouComponent d c 0 :=
      (iterate_image_fatouComponent hd hzI i).trans (connectedComponentIn_eq h0)
    rw [heq,image_fatouComponent hd h0I]
    simp [C,criticalIter,zero_pow (show d≠0 by omega)]
  have hCper : F '' C=C := by
    rw [← him,← image_comp]
    have he : F ∘ L = L ∘ F := by
      calc
        F ∘ L = f^[N+(i+1)] := (Function.iterate_add f N (i+1)).symm
        _ = f^[(i+1)+N] := by rw [Nat.add_comm]
        _ = L ∘ F := Function.iterate_add f (i+1) N
    rw [he,image_comp,hper]
  let b' := L b
  have hComm : ∀ j : ℕ, F^[j] ∘ L = L ∘ F^[j] := fun j=>by
    calc
      F^[j] ∘ L = f^[N*j] ∘ f^[i+1] := by rw [Function.iterate_mul]
      _ = f^[N*j+(i+1)] := (Function.iterate_add f (N*j) (i+1)).symm
      _ = f^[(i+1)+N*j] := by rw [Nat.add_comm]
      _ = f^[i+1] ∘ f^[N*j] := Function.iterate_add f (i+1) (N*j)
      _ = L ∘ F^[j] := by rw [Function.iterate_mul]
  have hfix' : F b'=b' := by
    have he := congrFun (hComm 1) b
    rw [Function.iterate_one] at he
    change F (L b)=L (F b) at he
    rw [show F b=b from hfix] at he
    exact he
  have hLdiff : Differentiable ℂ L := (differentiable_criticalIter d c).iterate _
  have hFdiff : Differentiable ℂ F := (differentiable_criticalIter d c).iterate _
  have hLder : HasDerivAt L (cycleMultiplier d c b (i+1)) b :=
    hasDerivAt_orbitPoint d c b _
  have hFder : HasDerivAt F (1:ℂ) b := by
    change HasDerivAt (fun w=>orbitPoint d c w N) (1:ℂ) b
    rw [← hμ]; exact hasDerivAt_orbitPoint d c b N
  have hLne : cycleMultiplier d c b (i+1)≠0 := by
    intro h
    obtain ⟨j,hj,he⟩ := (cycleMultiplier_eq_zero_iff hd c b (i+1)).mp h
    exact one_ne_zero (hμ.symm.trans ((cycleMultiplier_eq_zero_iff hd c b N).mpr
      ⟨j,by omega,he⟩))
  have hμ' : cycleMultiplier d c b' N=1 := by
    have hD : HasDerivAt F (cycleMultiplier d c b' N) (L b) := hasDerivAt_orbitPoint d c b' N
    have hd₁ := hD.comp b hLder
    have hd₂ : HasDerivAt L (cycleMultiplier d c b (i+1)) (F b) := by rw [show F b=b from hfix]; exact hLder
    have hd₃ := hd₂.comp b hFder
    have he : F ∘ L = L ∘ F := by simpa only [Function.iterate_one] using hComm 1
    rw [he] at hd₁
    have hc' := hd₁.unique hd₃
    rw [mul_one] at hc'
    exact mul_right_cancel₀ hLne (hc'.trans (one_mul _).symm)
  refine ⟨hcI,hCper,b',hfix',hμ',?_⟩
  intro w hw
  change w∈C at hw
  rw [← him] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  have hvlim := petal_convergence_on_component hd hzI hPo hzP hP hconv v hv
  have hLc : Continuous L := (show Continuous f by dsimp [f]; unfold criticalIter; fun_prop).iterate _
  have ht := (hLc.tendsto b).comp hvlim
  refine ht.congr fun j=>?_
  exact (congrFun (hComm j) v).symm

/-- Positive return indices of an actual component form exactly
the positive multiples of its least positive return. -/
theorem actual_component_min_period {d N : ℕ} (_hd : 2≤d)
    {c z : ℂ} (_hz : z∈interior (filledJuliaSet d c))
    (hN : 0<N) (hper : (criticalIter d c)^[N] '' fatouComponent d c z=fatouComponent d c z) :
    ∃ p : ℕ,0<p ∧ (∀ j : ℕ,
      (criticalIter d c)^[j] '' fatouComponent d c z=fatouComponent d c z ↔ p∣j) := by
  let f := criticalIter d c
  let U := fatouComponent d c z
  have hex : ∃ p : ℕ,0<p ∧ f^[p] '' U=U := ⟨N,hN,hper⟩
  let p := Nat.find hex
  obtain ⟨hp,hp'⟩ := Nat.find_spec hex
  have hmul (k : ℕ) : f^[p*k] '' U=U := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,Function.iterate_add,image_comp,hp',ih]
  refine ⟨p,hp,fun j=>⟨fun hj=>?_ ,?_⟩⟩
  · have hrem : f^[j%p] '' U=U := by
      have h := hj
      rw [← Nat.mod_add_div j p,Function.iterate_add,image_comp,hmul] at h
      exact h
    by_cases h0 : j%p=0
    · exact Nat.dvd_of_mod_eq_zero h0
    · have hpos : 0<j%p := Nat.pos_of_ne_zero h0
      have hmin := Nat.find_min' hex (show 0<j%p ∧ f^[j%p] '' U=U from ⟨hpos,hrem⟩)
      exact False.elim ((not_lt_of_ge hmin) (Nat.mod_lt _ hp))
  · rintro ⟨k,rfl⟩; exact hmul k

/-- Iterate multiplication preserves the same multiplier-one
periodic orbit and its actual uniform return-limit component. -/
theorem multiplier_one_repeat {d N : ℕ} {c b : ℂ}
    (hfix : (criticalIter d c)^[N] b=b) (hμ : cycleMultiplier d c b N=1) (j : ℕ) :
    (criticalIter d c)^[N*j] b=b ∧ cycleMultiplier d c b (N*j)=1 := by
  let F := (criticalIter d c)^[N]
  have hD : HasDerivAt F (1:ℂ) b := by
    change HasDerivAt (fun w=>orbitPoint d c w N) (1:ℂ) b
    rw [← hμ]; exact hasDerivAt_orbitPoint d c b N
  have hD' := hD.iterate b hfix j
  rw [one_pow] at hD'
  refine ⟨by rw [Function.iterate_mul]; exact Function.iterate_fixed hfix j,?_⟩
  have hEq : cycleMultiplier d c b (N*j)=deriv (fun w=>orbitPoint d c w (N*j)) b :=
    (hasDerivAt_orbitPoint d c b (N*j)).deriv.symm
  rw [hEq]
  change deriv ((criticalIter d c)^[N*j]) b=1
  rw [Function.iterate_mul]
  exact hD'.deriv

/-- Global Abel coordinate adapted to the actual minimum basin
period p. It translates the first return by one and identifies
points exactly when their sufficiently deep COMMON return
iterates coincide. -/
theorem actual_minimal_basin_abel {d N p : ℕ} (hd : 2≤d)
    {c b : ℂ} (hN : 0<N) (hp : 0<p) (hpN : p∣N)
    (hc : c∈interior (filledJuliaSet d c))
    (hPN : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hfix : (criticalIter d c)^[N] b=b) (hμ : cycleMultiplier d c b N=1)
    (hconv : ∀ z∈fatouComponent d c c,Tendsto
      (fun j : ℕ=>((criticalIter d c)^[N])^[j] z) atTop (𝓝 b)) :
    let U := fatouComponent d c c
    let F := (criticalIter d c)^[N]
    let P := (criticalIter d c)^[p]
    ∃ Ψ : ℂ→ℂ,DifferentiableOn ℂ Ψ U ∧
      (∀ z∈U,Ψ (P z)=Ψ z+1) ∧
      (∀ z∈U,∀ w∈U,Ψ z=Ψ w ↔ ∃ j : ℕ,F^[j] z=F^[j] w) := by
  intro U F P
  obtain ⟨m,hm⟩ := hpN
  have hm0 : 0<m := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hm; omega
  have hEq : F=P^[m] := by dsimp [F,P]; rw [hm,Function.iterate_mul]
  have hPP : P '' U=U := hPN
  have hAux (j : ℕ) : P^[j] '' U=U := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ',image_comp,ih,hPP]
  have hFF : F '' U=U := hEq.symm ▸ hAux m
  obtain ⟨V,Φ,hVo,hΦ,hFV,hΦinj,hShift,hEntry,hFib,hVU,hDisks⟩ :=
    actual_global_abel_with_absorbing_chart hd hN hfix hμ hc hFF hconv
  have hPm : MapsTo P U U := fun z hz=>by
    have hh : P z∈P '' U := ⟨z,hz,rfl⟩
    rwa [hPP] at hh
  have hΦV : InjOn Φ V := by
    intro x hx y hy he
    exact hΦinj (show x∈V∩U from ⟨hx,hVU hx⟩) (show y∈V∩U from ⟨hy,hVU hy⟩) he
  have hU_ne : U.Nonempty := ⟨c,mem_connectedComponentIn hc⟩
  have hFraction := first_return_fractional_translation hVo hVU hU_ne
    hm0 hEq ((differentiable_criticalIter d c).iterate p).differentiableOn hPm hΦ hΦV hFV hShift hEntry hDisks
  let Ψ := fun z=> (m:ℂ)*Φ z
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm0.ne'
  refine ⟨Ψ,hΦ.const_mul _,fun z hz=>?_,fun z hz w hw=>?_⟩
  · dsimp [Ψ]
    rw [hFraction z hz,mul_add,mul_inv_cancel₀ hmC]
  · change (m:ℂ)*Φ z=(m:ℂ)*Φ w ↔ _
    exact ⟨fun h=>(hFib z hz w hw).mp (mul_left_cancel₀ hmC h),
      fun h=>congrArg (fun w=>(m:ℂ)*w) ((hFib z hz w hw).mpr h)⟩

end GeneralMultibrot.ParabolicBasinPeriod
