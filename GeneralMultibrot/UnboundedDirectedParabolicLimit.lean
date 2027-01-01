/-
Private GeneralMultibrot research development.
Actual rescaled local satellite return limit at a parabolic root,
the universal polynomial P_k of Jaswal Lemma 15.1(d).
Derived from the checked exact k-petal factorization and graph.
-/
module
public import GeneralMultibrot.SatelliteMultiplicityComplete
public import GeneralMultibrot.SatelliteChildPeriod
public import GeneralMultibrot.UnboundedSatelliteDescent
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedDirectedParabolicLimit
open UnboundedSatelliteBifurcation UnboundedSatelliteDescent
set_option maxHeartbeats 1800000

/-- Universal local directed-return polynomial of the k-petal root. -/
noncomputable def directedPetal (k : ℕ) (ω x : ℂ) : ℂ :=
  ((1+(ω-1)*x)^(k+1)-(1+(ω-1)*x))/((k:ℂ)*(ω-1))

/-- Exact rescaled return difference from the factorized actual
polynomial germ, before passing to the limit. -/
theorem directed_factored_return_formula {k : ℕ}
    {H J : ℂ→ℂ} {a u w m x : ℂ}
    (ha : a≠0) (hu : u≠0) (hm : m≠0) (hw : w-u≠0) :
    let y := u+(w-u)*x
    (factoredReturn k H J a y-y)/((w-u)*m) =
      ((y/u)*(1+(y/u)^k*(u^k/a)*H y+y*J y)) /
        (((w-u)/u)*(m/a)) := by
  dsimp only
  unfold factoredReturn
  rw [div_pow]
  field_simp [ha,hu,hm,hw,pow_ne_zero k hu]
  ring

/-- The limiting polynomial follows from the actual noncentral
fixed-point equation and child-multiplier ratio. The ratio of
the directed neighboring phases tends to the selected primitive
root ω. No coefficient of the desired limit is assumed. -/
theorem directed_factored_return_tendsto_variable {ι : Type*} {l : Filter ι} {k : ℕ}
    (hk : 0<k) {ω : ℂ} (hω : ω≠1)
    {a u w m : ι→ℂ} {H J : ι→ℂ→ℂ} {H₀ J₀ : ℂ} (hH₀ : H₀≠0)
    (hu : Tendsto u l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hratio : Tendsto (fun i=>w i/u i) l (𝓝 ω))
    (hmratio : Tendsto (fun i=>m i/a i) l (𝓝 (-(k:ℂ))))
    (hHu : Tendsto (fun i=>H i (u i)) l (𝓝 H₀))
    (hJu : Tendsto (fun i=>J i (u i)) l (𝓝 J₀))
    (hData : ∀ᶠ i in l,a i≠0 ∧ u i≠0 ∧ w i-u i≠0 ∧ m i≠0 ∧
      factoredReturn k (H i) (J i) (a i) (u i)=u i)
    {x : ι→ℂ} {x₀ : ℂ} (hx : Tendsto x l (𝓝 x₀))
    (hHy : Tendsto (fun i=>H i (u i+(w i-u i)*x i)) l (𝓝 H₀))
    (hJy : Tendsto (fun i=>J i (u i+(w i-u i)*x i)) l (𝓝 J₀)) :
    Tendsto (fun i=> (factoredReturn k (H i) (J i) (a i) (u i+(w i-u i)*x i)-
      (u i+(w i-u i)*x i))/((w i-u i)*m i)) l (𝓝 (directedPetal k ω x₀)) := by
  let y := fun i=>u i+(w i-u i)*x i
  let Q := 1+(ω-1)*x₀
  have hY : Tendsto y l (𝓝 0) := by
    simpa [y] using hu.add ((hw.sub hu).mul hx)
  have hEdge : Tendsto (fun i=>(w i-u i)/u i) l (𝓝 (ω-1)) := by
    apply (hratio.sub tendsto_const_nhds).congr'
    filter_upwards [hData] with i hi
    field_simp [hi.2.1]
  have hYratio : Tendsto (fun i=>y i/u i) l (𝓝 Q) := by
    have hb : Tendsto (fun i=>1+((w i-u i)/u i)*x i) l (𝓝 Q) :=
      (tendsto_const_nhds : Tendsto (fun _ : ι=>(1:ℂ)) l (𝓝 1)).add
        (hEdge.mul hx)
    apply hb.congr'
    filter_upwards [hData] with i hi
    unfold y
    field_simp [hi.2.1] <;> ring
  have hHne := hHu.eventually_ne hH₀
  have hUka : Tendsto (fun i=>(u i)^k/a i) l (𝓝 (-1/H₀)) := by
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ι=>(1:ℂ)) l (𝓝 1)).add (hu.mul hJu)).neg.div hHu hH₀
    have hh' : Tendsto (fun i=> -(1+u i*J i (u i))/H i (u i)) l (𝓝 (-1/H₀)) := by
      change Tendsto (fun i=> -(1+u i*J i (u i))/H i (u i)) l _ at hh
      simpa only [zero_mul,add_zero] using hh
    apply hh'.congr'
    filter_upwards [hData,hHne] with i hi hH
    rcases hi with ⟨ha,hu,hw,hm,hfix⟩
    have hRoot : a i+(u i)^k*H i (u i)+a i*u i*J i (u i)=0 := by
      unfold factoredReturn at hfix
      exact (mul_eq_zero.mp (show u i*(a i+(u i)^k*H i (u i)+a i*u i*J i (u i))=0 by linear_combination hfix)).resolve_left hu
    field_simp [ha,hH]
    linear_combination -hRoot
  have hThird := ((hYratio.pow k).mul hUka).mul hHy
  have hThird' : Tendsto (fun i=>(y i/u i)^k*((u i)^k/a i)*H i (y i)) l (𝓝 (-(Q^k))) := by
    convert hThird using 1
    field_simp [hH₀]
  have hJy' : Tendsto (fun i=>J i (y i)) l (𝓝 J₀) := hJy
  have hTerm : Tendsto (fun i=>1+(y i/u i)^k*((u i)^k/a i)*H i (y i)+y i*J i (y i)) l (𝓝 (1-Q^k)) := by
    simpa only [zero_mul,add_zero,sub_eq_add_neg] using
      (tendsto_const_nhds.add hThird').add (hY.mul hJy')
  have hden0 : (ω-1)*(-(k:ℂ))≠0 :=
    mul_ne_zero (sub_ne_zero.2 hω) (neg_ne_zero.2 (Nat.cast_ne_zero.2 hk.ne'))
  have hlim := (hYratio.mul hTerm).div (hEdge.mul hmratio) hden0
  have hlim' : Tendsto (fun i=>((y i/u i)*(1+(y i/u i)^k*((u i)^k/a i)*H i (y i)+y i*J i (y i))) /
      (((w i-u i)/u i)*(m i/a i))) l (𝓝 (directedPetal k ω x₀)) := by
    convert hlim using 1
    apply congrArg nhds
    change (Q^(k+1)-Q)/((k:ℂ)*(ω-1))=Q*(1-Q^k)/((ω-1)*(-(k:ℂ)))
    rw [pow_succ]
    field_simp [sub_ne_zero.2 hω,Nat.cast_ne_zero.2 hk.ne'] <;> ring
  apply hlim'.congr'
  filter_upwards [hData] with i hi
  exact (directed_factored_return_formula (k:=k) (H:=H i) (J:=J i)
    (x:=x i) hi.1 hi.2.1 hi.2.2.2.1 hi.2.2.1).symm

theorem directed_factored_return_tendsto {ι : Type*} {l : Filter ι} {k : ℕ}
    (hk : 0<k) {ω : ℂ} (hω : ω≠1)
    {a u w m : ι→ℂ} {H J : ι→ℂ→ℂ} {H₀ J₀ : ℂ} (hH₀ : H₀≠0)
    (hu : Tendsto u l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hratio : Tendsto (fun i=>w i/u i) l (𝓝 ω))
    (hmratio : Tendsto (fun i=>m i/a i) l (𝓝 (-(k:ℂ))))
    (hHu : Tendsto (fun i=>H i (u i)) l (𝓝 H₀))
    (hJu : Tendsto (fun i=>J i (u i)) l (𝓝 J₀))
    (hData : ∀ᶠ i in l,a i≠0 ∧ u i≠0 ∧ w i-u i≠0 ∧ m i≠0 ∧
      factoredReturn k (H i) (J i) (a i) (u i)=u i)
    (x : ℂ)
    (hHy : Tendsto (fun i=>H i (u i+(w i-u i)*x)) l (𝓝 H₀))
    (hJy : Tendsto (fun i=>J i (u i+(w i-u i)*x)) l (𝓝 J₀)) :
    Tendsto (fun i=> (factoredReturn k (H i) (J i) (a i) (u i+(w i-u i)*x)-
      (u i+(w i-u i)*x))/((w i-u i)*m i)) l (𝓝 (directedPetal k ω x)) := by
  exact directed_factored_return_tendsto_variable hk hω hH₀ hu hw hratio hmratio hHu hJu hData
    (tendsto_const_nhds : Tendsto (fun _ : ι=>x) l (𝓝 x)) hHy hJy

/-- Actual child parameter graph near a genuine satellite root:
the two marked branches separated by a primitive power turn have
the exact universal local normalized return as their directed
scale. The child multiplier may be complex, and the limit is
punctured-plane, not a single real or radial branch. -/
theorem actual_satellite_directed_parabolic_limit_moving_graph {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    ∃ C Z : ℂ→ℂ,AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c₀ ∧ Z 0=z₀ ∧
      (∀ᶠ s in 𝓝[≠] (0:ℂ),C (ω*s)=C s ∧ Z (ω*s)≠Z s ∧
        ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
        ExactPeriodicPoint d (C s) (Z (ω*s)) (p*k) ∧
        cycleMultiplier d (C s) (Z s) (p*k)≠1) ∧
      (∃ r : ℝ,0<r ∧ ∀ x y : ℂ,‖x‖<r→‖y‖<r→x^k=y^k→
        C x=C y ∧ (x≠y→Z x≠Z y)) ∧
      Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*k)-1)/s^k)
        (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ))) ∧
      ∀ x : ℂ,
        Tendsto (fun v : ℂ × ℂ=>
          let δ := Z (ω*v.1)-Z v.1
          let y := Z v.1+δ*v.2
          (orbitPoint d (C v.1) y (p*k)-y)/(δ*(cycleMultiplier d (C v.1) (Z v.1) (p*k)-1)))
          ((𝓝[≠] (0:ℂ)) ×ˢ (𝓝 x)) (𝓝 (directedPetal k ω x)) := by
  have hk0 : 0<k := by omega
  have hp : 0<p := hz.1
  have hξ1 : cycleMultiplier d c₀ z₀ p≠1 := by
    intro h
    have hdiv := hξ.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hdiv)
  have hξ0 := hξ.ne_zero (by omega)
  have hξN := Complex.norm_eq_one_of_pow_eq_one hξ.pow_eq_one (by omega)
  have hω0 := hω.ne_zero (by omega)
  have hωN := Complex.norm_eq_one_of_pow_eq_one hω.pow_eq_one (by omega)
  have hω1 : ω≠1 := by
    intro h
    have hdiv := hω.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hdiv)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hξ1
  have hLd := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hfix hξ0 hξ1 hξN.le
  have hroot : (cycleMultiplier d c₀ (γ c₀) p)^k=1 := by rw [hγ0];exact hξ.pow_eq_one
  obtain ⟨hlow,hhigh⟩ := SatelliteMultiplicity.actual_satellite_coefficients hd hk hz hξ
  have hl : ∀ i : ℕ, 2 ≤ i → i ≤ k → movedCoefficient d (p*k) γ i c₀=0 := by
    intro i h1 h2
    unfold movedCoefficient
    rw [hγ0]
    exact hlow i h1 h2
  have hh : movedCoefficient d (p*k) γ (k+1) c₀≠0 := by unfold movedCoefficient;rw [hγ0];exact hhigh
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hGraph,hFiber,hRatio,hCover⟩ :=
    actual_satellite_parameter_graph_complete hd hp hk0 hk0 hγ hfix hroot hLd hl hh
  obtain ⟨H,J,hH0,hHa,hJa,hHc,hJc,hHd,hJd,hDiff,hFact⟩ :=
    actual_petal_factorization hd hp hk0 hγ hfix hroot hLd hl hh
  let l := 𝓝[≠] (0:ℂ)
  let W := fun s : ℂ=>Z (ω*s)
  let u := fun s : ℂ=>Z s-γ (C s)
  let w := fun s : ℂ=>W s-γ (C s)
  let aa := fun s : ℂ=>s^k
  let m := fun s : ℂ=>cycleMultiplier d (C s) (Z s) (p*k)-1
  have hCto : Tendsto C l (𝓝 c₀) := (hC0 ▸ hC.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hZto : Tendsto Z l (𝓝 (γ c₀)) := (hZ0 ▸ hZ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hγCto : Tendsto (γ ∘ C) l (𝓝 (γ c₀)) := hγ.continuousAt.tendsto.comp hCto
  have huA : AnalyticAt ℂ u 0 := hZ.fun_sub (hγ.comp_of_eq hC hC0)
  have hu0 : u 0=0 := by dsimp [u];rw [hZ0,hC0,sub_self]
  have hu : Tendsto u l (𝓝 0) := (hu0 ▸ huA.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hturn : Tendsto (fun s : ℂ=>ω*s) l l := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · simpa only [mul_zero] using ((show ContinuousAt (fun s : ℂ=>ω*s) 0 by fun_prop).tendsto.mono_left (show l≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_ne_zero hω0 hs
  obtain ⟨r,hr,Hr⟩ := hFiber
  have hSame : ∀ᶠ s in l,C (ω*s)=C s ∧ Z (ω*s)≠Z s := by
    have hb : ∀ᶠ s in 𝓝 (0:ℂ),s∈ball (0:ℂ) r := ball_mem_nhds _ hr
    have hn : ∀ᶠ s in l,‖s‖<r := (hb.mono (fun _ h=>mem_ball_zero_iff.1 h)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn,self_mem_nhdsWithin] with s hs hs0
    have hwR : ‖ω*s‖<r := by rw [norm_mul,hωN,one_mul];exact hs
    have he : (ω*s)^k=s^k := by rw [mul_pow,hω.pow_eq_one,one_mul]
    have hne : ω*s≠s := by intro h;exact hω1 (mul_right_cancel₀ hs0 (by simpa only [one_mul] using h))
    exact ⟨(Hr _ _ hwR hs he).1,(Hr _ _ hwR hs he).2 hne⟩
  have hWto : Tendsto W l (𝓝 (γ c₀)) := hZto.comp hturn
  have hw : Tendsto w l (𝓝 0) := by simpa [w] using hWto.sub hγCto
  have hGraph' := hGraph.filter_mono (show l≤𝓝 0 from nhdsWithin_le_nhds)
  have hPair := hCto.prodMk_nhds hu
  have hHu : Tendsto (fun s=>H (C s) (u s)) l (𝓝 (H c₀ 0)) := hHc.tendsto.comp hPair
  have hJu : Tendsto (fun s=>J (C s) (u s)) l (𝓝 (J c₀ 0)) := hJc.tendsto.comp hPair
  have hUfixed : ∀ᶠ s in l,factoredReturn k (H (C s)) (J (C s)) (aa s) (u s)=u s := by
    filter_upwards [hPair.eventually hFact,hGraph'] with s hf hg
    change displacedReturn d (p*k) γ (C s) (u s)=factoredReturn k (H (C s)) (J (C s))
      ((cycleMultiplier d (C s) (γ (C s)) p)^k-1) (u s) at hf
    rw [hg.1] at hf
    unfold displacedReturn u at hf
    rw [show γ (C s)+(Z s-γ (C s))=Z s by ring,hg.2.1] at hf
    exact hf.symm
  have hUne : ∀ᶠ s in l,u s≠0 := by
    filter_upwards [hGraph',self_mem_nhdsWithin] with s hg hs
    exact sub_ne_zero.2 (hg.2.2 hs)
  have hUdiv : Tendsto (fun s=>u s/s) l (𝓝 (deriv u 0)) := by
    apply (hasDerivAt_iff_tendsto_slope.1 huA.differentiableAt.hasDerivAt).congr
    intro s
    rw [slope_def_field,hu0,sub_zero,sub_zero]
  have hPower := hUdiv.pow k
  have hPowerOther : Tendsto (fun s=>(u s/s)^k) l (𝓝 (-1/(H c₀ 0))) := by
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℂ=>(1:ℂ)) l (𝓝 1)).add (hu.mul hJu)).neg.div hHu hH0
    have hh' : Tendsto (fun s=> -(1+u s*J (C s) (u s))/H (C s) (u s)) l (𝓝 (-1/(H c₀ 0))) := by
      change Tendsto (fun s=> -(1+u s*J (C s) (u s))/H (C s) (u s)) l _ at hh
      simpa only [zero_mul,add_zero] using hh
    apply hh'.congr'
    filter_upwards [hUfixed,hUne,hHu.eventually_ne hH0,self_mem_nhdsWithin] with s hf hu' hH hs
    unfold factoredReturn at hf
    have he := (mul_eq_zero.mp (show u s*(aa s+(u s)^k*H (C s) (u s)+aa s*u s*J (C s) (u s))=0 by linear_combination hf)).resolve_left hu'
    change s^k+(u s)^k*H (C s) (u s)+s^k*u s*J (C s) (u s)=0 at he
    have hs' : s≠0 := hs
    rw [div_pow]
    field_simp [hs',hH,pow_ne_zero k hs']
    linear_combination -he
  have hDne : deriv u 0≠0 := by
    have h := tendsto_nhds_unique hPower hPowerOther
    intro he
    rw [he,zero_pow hk0.ne'] at h
    exact (div_ne_zero (neg_ne_zero.2 one_ne_zero) hH0) h.symm
  have hWratio : Tendsto (fun s=>w s/u s) l (𝓝 ω) := by
    have hComp : Tendsto (fun s=>u (ω*s)/(ω*s)) l (𝓝 (deriv u 0)) := hUdiv.comp hturn
    have hh := hComp.div hUdiv hDne
    have hh' : Tendsto (fun s=>ω*((u (ω*s)/(ω*s))/(u s/s))) l (𝓝 ω) := by
      have ht := hh.const_mul ω
      change Tendsto (fun s=>ω*((u (ω*s)/(ω*s))/(u s/s))) l _ at ht
      simpa only [div_self hDne,mul_one] using ht
    apply hh'.congr'
    filter_upwards [hSame,hUne,self_mem_nhdsWithin] with s hs hu' hs0
    have hEq : w s=u (ω*s) := by unfold w W u;rw [hs.1]
    rw [hEq]
    have hs0' : s≠0 := hs0
    field_simp [hω0,hu',hs0'] <;> ring
  have hOld := hCto.eventually hfix
  have hExact := SatelliteMultiplicity.satellite_child_exact_period_eventually hk hz hξ hCto
    (by rwa [hγ0] at hZto) (by rwa [hγ0] at hγCto)
    (hGraph'.mono (fun _ h=>h.2.1)) hOld
    (hGraph'.and self_mem_nhdsWithin |>.mono (fun _ h=>h.1.2.2 h.2))
  have hWExact : ∀ᶠ s in l,ExactPeriodicPoint d (C s) (W s) (p*k) := by
    filter_upwards [hturn.eventually hExact,hSame] with s he hs
    exact hs.1 ▸ he
  have hMratio : Tendsto (fun s=>m s/aa s) l (𝓝 (-(k:ℂ))) := hRatio
  have hMne : ∀ᶠ s in l,m s≠0 := by
    filter_upwards [hMratio.eventually_ne (neg_ne_zero.2 (Nat.cast_ne_zero.2 hk0.ne'))] with s h
    exact fun hm=>h (by rw [hm,zero_div])
  refine ⟨C,Z,hC,hZ,hC0,hZ0.trans hγ0,?_,⟨r,hr,Hr⟩,hRatio,?_⟩
  · filter_upwards [hSame,hExact,hWExact,hMne] with s hs he hw hm
    exact ⟨hs.1,hs.2,he,hw,sub_ne_zero.1 hm⟩
  · intro x
    let l' := l ×ˢ (𝓝 x)
    let u' := fun v : ℂ × ℂ=>u v.1
    let w' := fun v : ℂ × ℂ=>w v.1
    let a' := fun v : ℂ × ℂ=>aa v.1
    let m' := fun v : ℂ × ℂ=>m v.1
    let H' := fun v : ℂ × ℂ=>H (C v.1)
    let J' := fun v : ℂ × ℂ=>J (C v.1)
    let y := fun v : ℂ × ℂ=>u' v+(w' v-u' v)*v.2
    have hf : Tendsto Prod.fst l' l := tendsto_fst
    have hs : Tendsto Prod.snd l' (𝓝 x) := tendsto_snd
    have hy : Tendsto y l' (𝓝 0) := by
      simpa [y,u',w',Function.comp_apply] using (hu.comp hf).add (((hw.comp hf).sub (hu.comp hf)).mul hs)
    have hCy := (hCto.comp hf).prodMk_nhds hy
    have hHy : Tendsto (fun v=>H' v (y v)) l' (𝓝 (H c₀ 0)) := hHc.tendsto.comp hCy
    have hJy : Tendsto (fun v=>J' v (y v)) l' (𝓝 (J c₀ 0)) := hJc.tendsto.comp hCy
    have hData : ∀ᶠ s in l,aa s≠0 ∧ u s≠0 ∧ w s-u s≠0 ∧ m s≠0 ∧
        factoredReturn k (H (C s)) (J (C s)) (aa s) (u s)=u s := by
      filter_upwards [self_mem_nhdsWithin,hUne,hSame,hMne,hUfixed] with s hs hu' he hm hfix'
      refine ⟨pow_ne_zero _ hs,hu',?_,hm,hfix'⟩
      unfold w W u
      rw [show Z (ω*s)-γ (C s)-(Z s-γ (C s))=Z (ω*s)-Z s by ring]
      exact sub_ne_zero.2 he.2
    have h := directed_factored_return_tendsto_variable hk0 hω1 hH0
      (hu.comp hf) (hw.comp hf) (hWratio.comp hf) (hMratio.comp hf)
      (hHu.comp hf) (hJu.comp hf) (hf.eventually hData) hs hHy hJy
    apply h.congr'
    filter_upwards [hCy.eventually hFact,hf.eventually hGraph'] with v he hg
    change displacedReturn d (p*k) γ (C v.1) (y v)=factoredReturn k (H (C v.1)) (J (C v.1))
      ((cycleMultiplier d (C v.1) (γ (C v.1)) p)^k-1) (y v) at he
    rw [hg.1] at he
    have hyphys : γ (C v.1)+y v=Z v.1+(Z (ω*v.1)-Z v.1)*v.2 := by unfold y u' w' w W u;ring
    have hδ : w' v-u' v=Z (ω*v.1)-Z v.1 := by unfold w' u' w W u;ring
    change (factoredReturn k (H (C v.1)) (J (C v.1)) (aa v.1) (y v)-y v)/((w' v-u' v)*m v.1)=_
    change displacedReturn d (p*k) γ (C v.1) (y v)=factoredReturn k (H (C v.1)) (J (C v.1)) (aa v.1) (y v) at he
    rw [←he,hδ]
    unfold displacedReturn
    rw [hyphys]
    congr 1
    linear_combination hyphys

theorem actual_satellite_directed_parabolic_limit_with_graph {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    ∃ C Z : ℂ→ℂ,AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c₀ ∧ Z 0=z₀ ∧
      (∀ᶠ s in 𝓝[≠] (0:ℂ),C (ω*s)=C s ∧ Z (ω*s)≠Z s ∧
        ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
        ExactPeriodicPoint d (C s) (Z (ω*s)) (p*k) ∧
        cycleMultiplier d (C s) (Z s) (p*k)≠1) ∧
      (∃ r : ℝ,0<r ∧ ∀ x y : ℂ,‖x‖<r→‖y‖<r→x^k=y^k→
        C x=C y ∧ (x≠y→Z x≠Z y)) ∧
      Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*k)-1)/s^k)
        (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ))) ∧
      ∀ x : ℂ,
        Tendsto (fun s : ℂ=>
          let δ := Z (ω*s)-Z s
          let y := Z s+δ*x
          (orbitPoint d (C s) y (p*k)-y)/(δ*(cycleMultiplier d (C s) (Z s) (p*k)-1)))
          (𝓝[≠] (0:ℂ)) (𝓝 (directedPetal k ω x)) := by
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hExact,hFiber,hRatio,hlim⟩ :=
    actual_satellite_directed_parabolic_limit_moving_graph hd hk hz hξ hω
  refine ⟨C,Z,hC,hZ,hC0,hZ0,hExact,hFiber,hRatio,?_⟩
  intro x
  exact (hlim x).comp (tendsto_id.prodMk (tendsto_const_nhds : Tendsto (fun _ : ℂ=>x) (𝓝[≠] (0:ℂ)) (𝓝 x)))

/-- Actual directed limit with the local graph data suppressed. -/
theorem actual_satellite_directed_parabolic_limit {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {ω : ℂ} (hω : IsPrimitiveRoot ω k) :
    ∃ C Z : ℂ→ℂ,AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c₀ ∧ Z 0=z₀ ∧
      (∀ᶠ s in 𝓝[≠] (0:ℂ),C (ω*s)=C s ∧ Z (ω*s)≠Z s ∧
        ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
        ExactPeriodicPoint d (C s) (Z (ω*s)) (p*k) ∧
        cycleMultiplier d (C s) (Z s) (p*k)≠1) ∧
      ∀ x : ℂ,
        Tendsto (fun s : ℂ=>
          let δ := Z (ω*s)-Z s
          let y := Z s+δ*x
          (orbitPoint d (C s) y (p*k)-y)/(δ*(cycleMultiplier d (C s) (Z s) (p*k)-1)))
          (𝓝[≠] (0:ℂ)) (𝓝 (directedPetal k ω x)) := by
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hExact,_,_,hlim⟩ :=
    actual_satellite_directed_parabolic_limit_with_graph hd hk hz hξ hω
  exact ⟨C,Z,hC,hZ,hC0,hZ0,hExact,hlim⟩

end GeneralMultibrot.UnboundedDirectedParabolicLimit
