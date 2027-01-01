/-
The connecting technical fact for the exact period of an actual parabolic
Fatou component: every point of the connected component eventually lies
in one and the same physical reciprocal petal branch.
The branch-selection proof below is extracted from the already checked
GeneralMultibrot.ParabolicBasinAbel.actual_global_abel_with_absorbing_chart.
-/
module
public import GeneralMultibrot.ParabolicBasinAbel
public import GeneralMultibrot.ParabolicBasinPeriod
public import GeneralMultibrot.ActualArcOrderCore
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.ParabolicPetal GeneralMultibrot.ParabolicAbelLimit
open GeneralMultibrot.ParabolicReciprocalAbel GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PowerCovering GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ParabolicBasinAbel GeneralMultibrot.ArcOrder

namespace GeneralMultibrot.ParabolicBasinMultiplierOne
set_option maxHeartbeats 1500000

theorem actual_common_attracting_branch {d q : ℕ} (hd : 2≤d)
    {c b z₀ : ℂ} (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1)
    (hz₀ : z₀∈interior (filledJuliaSet d c))
    (hper : (criticalIter d c)^[q] '' fatouComponent d c z₀=fatouComponent d c z₀)
    (hconv : ∀ z∈fatouComponent d c z₀,Tendsto
      (fun j : ℕ=>((criticalIter d c)^[q])^[j] z) atTop (𝓝 b)) :
    let U := fatouComponent d c z₀
    let F := (criticalIter d c)^[q]
    ∃ (k : ℕ) (H : ℂ[X]) (a : ℂ) (R : ℝ),0<k ∧ H.eval 0≠0 ∧
      a^k= -1/((k:ℂ)*H.eval 0) ∧ 0<R ∧
      (∀ w,F (b+w)=b+w+w^(k+1)*H.eval w) ∧
      ∀ z∈U,∀ᶠ n : ℕ in atTop,
        F^[n] z-b∈petalBranch k a R := by
  intro U F
  obtain ⟨k,H,hk,hH,hfac⟩ := actual_parabolic_factor hd hq hfix hμ
  let A : ℂ := -1/((k:ℂ)*H.eval 0)
  have hA : A≠0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero (by exact_mod_cast hk.ne') hH)
  let S : Set ℂ := {a : ℂ | a^k=A}
  have hS : S.Finite := powerFiber_finite k hk A hA
  let r : ℂ→ℂ→ℂ := reciprocalRoot k
  let f : ℂ→ℂ := fun w=> w+w^(k+1)*H.eval w
  let T : ℂ→ℂ→ℂ := fun a w=>A/(f (r a w))^k
  have hchoice : ∀ a∈S, ∃ R>0,∃ Φ : ℂ→ℂ,
      DifferentiableOn ℂ Φ (halfPlane R) ∧ InjOn Φ (halfPlane R) ∧
      MapsTo (T a) (halfPlane R) (halfPlane R) ∧
      (∀ w∈halfPlane R,r a (T a w)=f (r a w) ∧ Φ (T a w)=Φ w+1) ∧
      ∃ κ : ℝ,0≤κ ∧ κ<1 ∧ ∀ z∈halfPlane R,∀ w∈halfPlane R,
        ‖(Φ z-Φ w)-(z-w)‖≤κ*‖z-w‖ := by
    intro a ha
    obtain ⟨R,hR,Φ,hΦ,hI,hM,hC,κ,hκ,hκ',hDist⟩ := actual_reciprocal_abel hk hH ha
    exact ⟨R,hR,Φ,hΦ,hI,hM,hC,κ,hκ,hκ',hDist⟩
  choose! R hR ψ hψ hψinj hTmap hConj κ hκ hκ' hDist using hchoice
  let V : ℂ→Set ℂ := fun a=> (fun w : ℂ=>w-b)⁻¹' petalBranch k a (R a)
  have ha0 (a : ℂ) (ha : a∈S) : a≠0 := by
    intro h; change a^k=A at ha; rw [h,zero_pow hk.ne'] at ha; exact hA ha.symm
  have hVo (a : ℂ) (ha : a∈S) : IsOpen (V a) :=
    (petalBranch_open hk (ha0 a ha) (hR a ha)).preimage (continuous_id.sub continuous_const)
  have hVdis (a a' : ℂ) (ha : a∈S) (ha' : a'∈S) (hne : a≠a') :
      Disjoint (V a) (V a') :=
    (petalBranch_disjoint hk hA ha ha' hne (hR a ha) (hR a' ha')).preimage _
  have hF (w : ℂ) : F (b+w)=b+f w := by
    change (criticalIter d c)^[q] (b+w)=_
    rw [hfac]; dsimp [f]; ring
  have hVm (a : ℂ) (ha : a∈S) : MapsTo F (V a) (V a) := by
    intro z hz
    obtain ⟨w,hw,he⟩ : z-b∈petalBranch k a (R a) := hz
    change r a w=z-b at he
    have he' : b+r a w=z := by rw [he]; ring
    change F z-b∈petalBranch k a (R a)
    refine ⟨T a w,hTmap a ha hw,?_⟩
    change r a (T a w)=F z-b
    rw [(hConj a ha w hw).1,← he',hF,add_sub_cancel_left]
  have hUm : MapsTo F U U := fun w hw=>by
    have ht : F w∈F '' U := ⟨w,hw,rfl⟩
    rwa [hper] at ht
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have hzU : z₀∈U := mem_connectedComponentIn hz₀
  have hbI := parabolic_fixed_not_interior hd hq hfix hμ
  have hUn : b∉U := fun h=>hbI (connectedComponentIn_subset _ _ h)
  have hEntry : ∀ z∈U,∃ a∈S,∃ n : ℕ,F^[n] z∈V a := by
    intro z hz
    let p := fun n : ℕ=>F^[n] z-b
    have hp0 (n : ℕ) : p n≠0 := by
      apply sub_ne_zero.mpr
      intro h
      exact hUn (h ▸ hUm.iterate n hz)
    have hprec (n : ℕ) : p (n+1)=p n+(p n)^(k+1)*H.eval (p n) := by
      change F^[n+1] z-b=_
      rw [Function.iterate_succ_apply']
      have he := hF (F^[n] z-b)
      rw [show b+(F^[n] z-b)=F^[n] z by ring] at he
      rw [he,add_sub_cancel_left]
    have hpLim : Tendsto p atTop (𝓝 0) := by simpa [p] using (hconv z hz).sub_const b
    have ht := eventually_high_reciprocal hk hH hprec hp0 hpLim
    have hall : ∀ᶠ n in atTop,∀ a∈S,R a<(A/(p n)^k).re :=
      (Filter.eventually_all_finite hS).mpr fun a _=>ht.eventually_gt_atTop (R a)
    obtain ⟨n,hn⟩ := hall.exists
    obtain ⟨a,ha,hMem⟩ := exists_petalBranch_of_high hk hA (hp0 n)
      (R:=0) (by
        obtain ⟨u,hu⟩ := criticalIter_surjective k hk (0:ℂ) A
        have hu' : u∈S := by simpa [criticalIter,S] using hu
        exact (hR u hu').trans (hn u hu'))
    obtain ⟨w,hw,he⟩ := hMem
    have hw0 : w≠0 := by intro h; subst w; change 0<(0:ℂ).re at hw; norm_num at hw
    have he' : w=A/(p n)^k := by
      rw [← he,reciprocalRoot_pow hk a hw0,ha]
      field_simp
    refine ⟨a,ha,n,w,?_ ,he⟩
    rw [he']
    exact hn a ha
  let E : ℂ→Set ℂ := fun a=>⋃ n : ℕ,(F^[n])⁻¹' V a
  have hfcont : Continuous F := (show Continuous (criticalIter d c) by unfold criticalIter; fun_prop).iterate q
  have hEo (a : ℂ) (ha : a∈S) : IsOpen (E a) :=
    isOpen_iUnion (fun n=>(hVo a ha).preimage (hfcont.iterate n))
  have hEdis (a a' : ℂ) (ha : a∈S) (ha' : a'∈S) (hne : a≠a') : Disjoint (E a) (E a') := by
    rw [Set.disjoint_left]
    intro w hw hw'
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    obtain ⟨m,hm⟩ := mem_iUnion.mp hw'
    have h₁ : F^[max n m] w∈V a := by
      rw [← Nat.sub_add_cancel (le_max_left n m),Function.iterate_add_apply]
      exact (hVm a ha).iterate _ hn
    have h₂ : F^[max n m] w∈V a' := by
      rw [← Nat.sub_add_cancel (le_max_right n m),Function.iterate_add_apply]
      exact (hVm a' ha').iterate _ hm
    exact Set.disjoint_left.mp (hVdis a a' ha ha' hne) h₁ h₂
  obtain ⟨a,ha,n,hn⟩ := hEntry z₀ hzU
  let O := ⋃ a'∈S,⋃ _ : a'≠a,E a'
  have hOo : IsOpen O := isOpen_iUnion (fun a'=>isOpen_iUnion fun ha'=>isOpen_iUnion fun _=>hEo a' ha')
  have hCover : U⊆E a ∪ O := by
    intro w hw
    obtain ⟨a',ha',m,hm⟩ := hEntry w hw
    by_cases he : a'=a
    · exact Or.inl (he ▸ mem_iUnion.mpr ⟨m,hm⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨a',mem_iUnion.mpr ⟨ha',mem_iUnion.mpr ⟨he,mem_iUnion.mpr ⟨m,hm⟩⟩⟩⟩)
  have hDis : Disjoint (E a) O := by
    rw [Set.disjoint_left]
    intro w hw hw'
    obtain ⟨a',ha'⟩ := mem_iUnion.mp hw'
    obtain ⟨hs,ha''⟩ := mem_iUnion.mp ha'
    obtain ⟨hne,he⟩ := mem_iUnion.mp ha''
    exact Set.disjoint_left.mp (hEdis a a' ha hs hne.symm) hw he
  have hUentry : U⊆E a :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union (hEo a ha) hOo hDis hCover
      ⟨z₀,hzU,mem_iUnion.mpr ⟨n,hn⟩⟩
  have hN₀ : ∀ z∈U,∃ n : ℕ,F^[n] z∈V a := fun z hz=>mem_iUnion.mp (hUentry hz)
  refine ⟨k,H,a,R a,hk,hH,ha,hR a ha,hfac,?_⟩
  intro z hz
  obtain ⟨m,hm⟩ := hN₀ z hz
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← Nat.sub_add_cancel hn,Function.iterate_add_apply]
  exact (hVm a ha).iterate _ hm

/-- Actual parabolic reciprocal coordinates are asymptotic to the
iteration index itself, in the complex plane, not merely real part. -/
theorem reciprocal_over_index_tendsto_one {k : ℕ} (hk : 0<k) {H : ℂ[X]}
    (hH : H.eval 0≠0) {z : ℕ→ℂ}
    (hrec : ∀ n,z (n+1)=z n+(z n)^(k+1)*H.eval (z n))
    (hne : ∀ n,z n≠0) (hlim : Tendsto z atTop (𝓝 0)) :
    let A : ℂ := -1/((k:ℂ)*H.eval 0)
    Tendsto (fun n=>(A/(z n)^k)/(n:ℂ)) atTop (𝓝 1) := by
  intro A
  let W : ℕ→ℂ := fun n=>A/(z n)^k
  have hp : Tendsto z atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hne)
  have ht := (parabolic_reciprocal_translation hk hH).comp hp
  have hStep : Tendsto (fun n=>W (n+1)-W n) atTop (𝓝 1) := by
    apply ht.congr
    intro n
    change A/(z n+(z n)^(k+1)*H.eval (z n))^k-A/(z n)^k=W (n+1)-W n
    rw [← hrec]
  have hTel (n : ℕ) : ∑ i∈Finset.range n,(W (i+1)-W i)=W n-W 0 := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih];ring
  have hCes : Tendsto (fun n : ℕ=> (W n-W 0)/(n:ℂ)) atTop (𝓝 1) := by
    apply hStep.cesaro_smul.congr
    intro n
    rw [hTel,Complex.real_smul,ofReal_inv,ofReal_natCast,div_eq_mul_inv,mul_comm]
  have hNat : Tendsto (fun n : ℕ=>(n:ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hW0 := (tendsto_inv₀_cobounded.comp hNat).const_mul (W 0)
  have h := hCes.add hW0
  rw [mul_zero,add_zero] at h
  apply h.congr
  intro n
  change (W n-W 0)/(n:ℂ)+W 0*(n:ℂ)⁻¹=W n/(n:ℂ)
  rw [sub_div,div_eq_mul_inv (W 0)]
  ring


/-- If a smaller iterate preserves the actual component converging to a
multiplier-one return fixed point, it fixes that point and its multiplier
there is necessarily one. The physical branch identity and the actual
normalized reciprocal limits rule out a nontrivial root-of-unity rotation. -/
theorem component_preserving_iterate_multiplier_one {d q m : ℕ} (hd : 2≤d)
    {c b z₀ : ℂ} (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1)
    (hz₀ : z₀∈interior (filledJuliaSet d c))
    (hper : (criticalIter d c)^[q] '' fatouComponent d c z₀=fatouComponent d c z₀)
    (hconv : ∀ z∈fatouComponent d c z₀,Tendsto
      (fun j : ℕ=>((criticalIter d c)^[q])^[j] z) atTop (𝓝 b))
    (hPreserve : MapsTo ((criticalIter d c)^[m]) (fatouComponent d c z₀) (fatouComponent d c z₀)) :
    orbitPoint d c b m=b ∧ cycleMultiplier d c b m=1 := by
  let U := fatouComponent d c z₀
  let f := criticalIter d c
  let F := f^[q]
  let P := f^[m]
  have hPc : Continuous P := ((differentiable_criticalIter d c).continuous.iterate m)
  have hzU : z₀∈U := mem_connectedComponentIn hz₀
  have hPzU : P z₀∈U := hPreserve hzU
  have hFcomm : Function.Commute F P := Function.Commute.iterate_iterate (Function.Commute.refl f) q m
  have hcomm (n : ℕ) : P (F^[n] z₀)=F^[n] (P z₀) :=
    (hFcomm.symm.iterate_right n) z₀
  have hPfix : P b=b := by
    have h1 := hPc.continuousAt.tendsto.comp (hconv z₀ hzU)
    have h2 := hconv (P z₀) hPzU
    exact tendsto_nhds_unique h1 (h2.congr fun n=>(hcomm n).symm)
  obtain ⟨k,H,a,R,hk,hH,ha,hR,hfac,hEntry⟩ := actual_common_attracting_branch hd hq hfix hμ hz₀ hper hconv
  let A : ℂ := -1/((k:ℂ)*H.eval 0)
  have hA : A≠0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') hH)
  have ha0 : a≠0 := by intro he;rw [he,zero_pow hk.ne'] at ha;exact hA ha.symm
  let X : ℕ→ℂ := fun n=>F^[n] z₀-b
  let Y : ℕ→ℂ := fun n=>F^[n] (P z₀)-b
  have hFMap : MapsTo F U U := by
    intro w hw
    have he : F w∈F '' U := ⟨w,hw,rfl⟩
    rwa [hper] at he
  have hbNot : b∉U := fun he=>parabolic_fixed_not_interior hd hq hfix hμ
    (connectedComponentIn_subset _ _ he)
  have hNe (w : ℂ) (hw : w∈U) (n : ℕ) : F^[n] w-b≠0 := by
    intro he
    exact hbNot ((sub_eq_zero.1 he) ▸ (hFMap.iterate n hw))
  have hRec (w : ℂ) (n : ℕ) :
      F^[n+1] w-b=(F^[n] w-b)+(F^[n] w-b)^(k+1)*H.eval (F^[n] w-b) := by
    have he := hfac (F^[n] w-b)
    change F (b+(F^[n] w-b))=b+(F^[n] w-b)+(F^[n] w-b)^(k+1)*H.eval (F^[n] w-b) at he
    rw [show b+(F^[n] w-b)=F^[n] w by ring] at he
    rw [Function.iterate_succ_apply']
    linear_combination he
  have hLimX : Tendsto X atTop (𝓝 0) := by
    simpa [X] using (hconv z₀ hzU).sub_const b
  have hLimY : Tendsto Y atTop (𝓝 0) := by
    simpa [Y] using (hconv (P z₀) hPzU).sub_const b
  let WX : ℕ→ℂ := fun n=>A/(X n)^k
  let WY : ℕ→ℂ := fun n=>A/(Y n)^k
  have hWX : Tendsto (fun n=>WX n/(n:ℂ)) atTop (𝓝 1) :=
    reciprocal_over_index_tendsto_one hk hH (hRec z₀) (hNe z₀ hzU) hLimX
  have hWY : Tendsto (fun n=>WY n/(n:ℂ)) atTop (𝓝 1) :=
    reciprocal_over_index_tendsto_one hk hH (hRec (P z₀)) (hNe (P z₀) hPzU) hLimY
  have hWXne (n : ℕ) : WX n≠0 := div_ne_zero hA (pow_ne_zero _ (hNe z₀ hzU n))
  have hWYne (n : ℕ) : WY n≠0 := div_ne_zero hA (pow_ne_zero _ (hNe (P z₀) hPzU n))
  have hRatio : Tendsto (fun n=>WY n/WX n) atTop (𝓝 1) := by
    have h := hWY.div hWX one_ne_zero
    rw [div_self one_ne_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change WY n/(n:ℂ)/(WX n/(n:ℂ))=WY n/WX n
    field_simp [hWXne n,show (n:ℂ)≠0 from Nat.cast_ne_zero.2 hn.ne']
  have hEntryW (v : ℂ) (hv : v∈petalBranch k a R) :
      0<(A/v^k).re ∧ reciprocalRoot k a (A/v^k)=v := by
    obtain ⟨t,ht,he⟩ := hv
    have ht0 : t≠0 := by
      intro he';subst t
      have : R<(0:ℂ).re := ht
      simp at this
      linarith
    have hh : A/v^k=t := by
      rw [← he,reciprocalRoot_pow hk a ht0,ha]
      change A/(A/t)=t
      field_simp [hA,ht0]
    exact ⟨hR.trans (by rwa [hh]),hh ▸ he⟩
  have hLog : Tendsto (fun n=>Complex.log (WY n/WX n)) atTop (𝓝 0) := by
    have h := hRatio.clog one_mem_slitPlane
    simpa using h
  have hRatioXY : Tendsto (fun n=>Y n/X n) atTop (𝓝 1) := by
    have ht := ((hLog.neg.div_const (k:ℂ))).cexp
    simp only [neg_zero,zero_div,Complex.exp_zero] at ht
    apply ht.congr'
    filter_upwards [hEntry z₀ hzU,hEntry (P z₀) hPzU] with n hnX hnY
    have hX := hEntryW (X n) hnX
    have hY := hEntryW (Y n) hnY
    change 0<(WX n).re ∧ reciprocalRoot k a (WX n)=X n at hX
    change 0<(WY n).re ∧ reciprocalRoot k a (WY n)=Y n at hY
    rw [log_mul_near hX.1 hY.1,← hX.2,← hY.2,reciprocalRoot,reciprocalRoot, mul_div_mul_left _ _ ha0]
    rw [← Complex.exp_sub]
    congr 1
    ring
  have hDer : HasDerivAt P (cycleMultiplier d c b m) b := hasDerivAt_orbitPoint d c b m
  have hXpunct : Tendsto X atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hLimX (Eventually.of_forall (hNe z₀ hzU))
  have hDlim := (hasDerivAt_iff_tendsto_slope_zero.1 hDer).comp hXpunct
  have hDlim' : Tendsto (fun n=>Y n/X n) atTop (𝓝 (cycleMultiplier d c b m)) := by
    apply hDlim.congr
    intro n
    change (X n)⁻¹ • (P (b+X n)-P b)=Y n/X n
    rw [hPfix,show b+X n=F^[n] z₀ from by dsimp [X];ring,hcomm]
    simp [Y,div_eq_mul_inv,mul_comm,smul_eq_mul]
  exact ⟨hPfix,tendsto_nhds_unique hDlim' hRatioXY⟩

/-- Exact period of the actual critical-value Fatou component at a
parabolic primitive multiplier: minimal dynamical period times
the primitive order. -/
theorem actual_parabolic_basin_period_eq {d p q : ℕ} (hd : 2≤d) (hq : 0<q)
    {c b : ℂ} (hb : ExactPeriodicPoint d c b p)
    (hPrim : IsPrimitiveRoot (cycleMultiplier d c b p) q) :
    c∈interior (filledJuliaSet d c) ∧
      ∀ j : ℕ,(criticalIter d c)^[j] '' fatouComponent d c c=fatouComponent d c c ↔ p*q∣j := by
  let N := p*q
  have hN : 0<N := Nat.mul_pos hb.1 hq
  have hfixN : (criticalIter d c)^[N] b=b := (show IsPeriodicPt (criticalIter d c) p b from hb.periodic.2).mul_const q
  have hμN : cycleMultiplier d c b N=1 := by rw [show N=p*q from rfl,cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨hcI,hperN,b',hfix',hμ',hconv⟩ := ParabolicBasinPeriod.actual_criticalValue_basin_converges hd hN hfixN hμN
  obtain ⟨m,hm,hper⟩ := ParabolicBasinPeriod.actual_component_min_period hd hcI hN hperN
  have hmN : m∣N := (hper N).1 hperN
  have hmU := (hper m).2 dvd_rfl
  have hMap : MapsTo ((criticalIter d c)^[m]) (fatouComponent d c c) (fatouComponent d c c) := by
    intro z hz
    have he : (criticalIter d c)^[m] z∈(criticalIter d c)^[m] '' fatouComponent d c c := ⟨z,hz,rfl⟩
    rwa [hmU] at he
  obtain ⟨hfixm,hμm⟩ := component_preserving_iterate_multiplier_one hd hN hfix' hμ' hcI hperN hconv hMap
  have hp' := periodicPoint_minimalPeriod (show PeriodicPointOfPeriod d c b' N from ⟨hN,hfix'⟩)
  let p' := minimalPeriod (criticalIter d c) b'
  have hp'N := (show IsPeriodicPt (criticalIter d c) N b' from hfix').minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hp'N
  have hk0 : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    rw [he,mul_zero] at hk
    exact hN.ne' hk
  have hμp' : (cycleMultiplier d c b' p')^k=1 := by
    rwa [hk,cycleMultiplier_multiple hp'.periodic] at hμ'
  have hUnit' := Complex.norm_eq_one_of_pow_eq_one hμp' hk0.ne'
  have hUnit := Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hq.ne'
  obtain ⟨i,hi⟩ := LevinMixed.nonrepelling_cycles_same_orbit hd hb hp' hUnit.le hUnit'.le
  have hEqP := LevinMixed.nonrepelling_minimal_period_unique hd hb hp' hUnit.le hUnit'.le
  have hPB : ExactPeriodicPoint d c b' p := hEqP.symm ▸ hp'
  obtain ⟨j,hj⟩ := (show IsPeriodicPt (criticalIter d c) m b' from hfixm).minimalPeriod_dvd
  rw [hPB.2] at hj
  have hqj : q∣j := (hPrim.pow_eq_one_iff_dvd j).1 (by
    rw [← cycleMultiplier_periodic_shift hb.periodic (i:=i),hi,← cycleMultiplier_multiple hPB.periodic,← hj,hμm])
  obtain ⟨l,hl⟩ := hqj
  have hNm : N∣m := ⟨l,by dsimp [N];rw [hj,hl,Nat.mul_assoc]⟩
  have he := Nat.dvd_antisymm hmN hNm
  exact ⟨hcI,fun j=>by simpa [he,N] using hper j⟩

end GeneralMultibrot.ParabolicBasinMultiplierOne
