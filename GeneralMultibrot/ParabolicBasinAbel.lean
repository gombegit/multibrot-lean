/- Extension of the actual local univalent Abel charts into the true
periodic Fatou component. No local connectivity of its boundary
is assumed. -/
module

public import GeneralMultibrot.ParabolicReciprocalAbel

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.ParabolicPetal
open GeneralMultibrot.ParabolicAbelLimit
open GeneralMultibrot.ParabolicReciprocalAbel
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PowerCovering GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.ParabolicBasinAbel
set_option maxHeartbeats 1000000

/-- An actual multiplier-one periodic point is NOT interior to its
filled Julia set. Montel on a hypothetical interior disk would
produce a constant limit on an open portion of an attracting
petal, contradicting derivative one at the periodic point. -/
theorem parabolic_fixed_not_interior {d q : ℕ} (hd : 2≤d)
    {c b : ℂ} (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1) :
    b∉interior (filledJuliaSet d c) := by
  intro hb
  obtain ⟨z,η,P,hη,hzP,hzne,hPo,hPI,hPmap,hPconv,hFz,hdisk,hdispl,hnear⟩ :=
    actual_parabolic_petal_disks hd hq hfix hμ
  let F := (criticalIter d c)^[q]
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  let V := ball b r
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_filledJuliaSet hd c).isBounded
  have hFmap : MapsTo F (filledJuliaSet d c) (filledJuliaSet d c) := by
    intro w hw
    apply (mem_filledJuliaSet_iff_green hd).mpr
    rw [show F w=(criticalIter d c)^[q] w from rfl,greenPotential_iterate d hd,
      greenPotential_zero_of_mem_filled hd hw,mul_zero]
  have hdiff : Differentiable ℂ F := (differentiable_criticalIter d c).iterate q
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨G,hG,hGlim⟩ := RayNormalFamily.montel (𝒰:=𝒰) (F:=fun j : ℕ=>F^[j]) isOpen_ball
    (fun w hw=>by
      obtain ⟨ρ,hρ,hρV⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
      exact ⟨ρ,hρ,M,Eventually.of_forall fun j=>⟨(hdiff.iterate j).differentiableOn,
        fun a ha=>hM _ (hFmap.iterate j (hsub (hρV ha)))⟩⟩)
  have hlim := hPconv z hzP
  obtain ⟨j,hj⟩ := (hlim.eventually (ball_mem_nhds b hr)).exists
  let w := F^[j] z
  have hwP : w∈P := hPmap.iterate j hzP
  have hwV : w∈V := hj
  have hGconst : EqOn G (fun _=>b) V := by
    have he : G =ᶠ[𝓝 w] (fun _=>b) := by
      filter_upwards [hPo.mem_nhds hwP,isOpen_ball.mem_nhds hwV] with x hx hx'
      exact tendsto_nhds_unique (hGlim.tendsto_at hx') ((hPconv x hx).mono_left h𝒰)
    exact (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_ball hwV he
  have hbV : b∈V := mem_ball_self hr
  have hDer : HasDerivAt F 1 b := by
    change HasDerivAt (fun w=>orbitPoint d c w q) 1 b
    rw [← hμ]
    exact hasDerivAt_orbitPoint d c b q
  have hDer' (j : ℕ) : deriv (F^[j]) b=1 := by
    rw [(hDer.iterate b hfix j).deriv,one_pow]
  have hdLim := (hGlim.deriv (Eventually.of_forall fun j=>(hdiff.iterate j).differentiableOn)
    isOpen_ball).tendsto_at hbV
  have hderG : deriv G b=1 := tendsto_nhds_unique hdLim
    (tendsto_const_nhds.congr fun j=>(hDer' j).symm)
  have hzero : deriv G b=0 :=
    ((hasDerivAt_const b b).congr_of_eventuallyEq
      ((show ∀ᶠ x in 𝓝 b,x∈V from isOpen_ball.mem_nhds hbV).mono fun x hx=>hGconst hx)).deriv
  exact zero_ne_one (hzero.symm.trans hderG)

/-- A nonzero centered orbit converging to parabolic zero eventually
has reciprocal coordinate of arbitrarily large positive real part. -/
theorem eventually_high_reciprocal {k : ℕ} (hk : 0<k) {H : ℂ[X]}
    (hH : H.eval 0≠0) {z : ℕ→ℂ}
    (hrec : ∀ n,z (n+1)=z n+(z n)^(k+1)*H.eval (z n))
    (hne : ∀ n,z n≠0) (hlim : Tendsto z atTop (𝓝 0)) :
    let A : ℂ := -1/((k:ℂ)*H.eval 0)
    Tendsto (fun n=>(A/(z n)^k).re) atTop atTop := by
  intro A
  have hp : Tendsto z atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hne)
  have ht := (parabolic_reciprocal_translation hk hH).comp hp
  have he : ∀ᶠ n in atTop,1/2≤(A/(z (n+1))^k).re-(A/(z n)^k).re := by
    have hre := ((Complex.continuous_re.tendsto (1:ℂ)).comp ht)
    have hh : ∀ᶠ n in atTop,(1/2:ℝ)<(A/(z (n+1))^k).re-(A/(z n)^k).re := by
      have h := hre.eventually_const_lt (show (1/2:ℝ)<(1:ℂ).re by norm_num)
      filter_upwards [h] with n hn
      rw [hrec]
      simpa only [Function.comp_apply,Complex.sub_re] using hn
    exact hh.mono fun n hn=>hn.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have hg (j : ℕ) : (A/(z (N+j))^k).re≥(A/(z N)^k).re+(j:ℝ)/2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ]
      push_cast
      linarith [hN (N+j) (by omega)]
  have htail : Tendsto (fun j : ℕ=>(A/(z (N+j))^k).re) atTop atTop := by
    apply tendsto_atTop_mono hg
    have ht := tendsto_natCast_atTop_atTop.atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
    simpa only [div_eq_mul_inv,one_mul,add_comm] using tendsto_atTop_add_const_right _ (A/(z N)^k).re ht
  exact (tendsto_add_atTop_iff_nat N).mp (by simpa [add_comm] using htail)

/-- Physical petal branch of the actual normalized reciprocal root. -/
def petalBranch (k : ℕ) (a : ℂ) (R : ℝ) : Set ℂ :=
  reciprocalRoot k a '' halfPlane R

theorem reciprocalRoot_injectiveOn {k : ℕ} (hk : 0<k) {a : ℂ} (ha : a≠0)
    {R : ℝ} (hR : 0<R) : InjOn (reciprocalRoot k a) (halfPlane R) := by
  intro w hw v hv he
  have hw0 : w≠0 := by intro h; subst w; exact (not_lt_of_ge hR.le) hw
  have hv0 : v≠0 := by intro h; subst v; exact (not_lt_of_ge hR.le) hv
  have h := congrArg (fun z=>z^k) he
  rw [reciprocalRoot_pow hk a hw0,reciprocalRoot_pow hk a hv0] at h
  have h' := (div_eq_div_iff hw0 hv0).mp h
  exact (mul_left_cancel₀ (pow_ne_zero _ ha) h').symm

theorem petalBranch_open {k : ℕ} (hk : 0<k) {a : ℂ} (ha : a≠0)
    {R : ℝ} (hR : 0<R) : IsOpen (petalBranch k a R) := by
  have hA : AnalyticOnNhd ℂ (reciprocalRoot k a) (halfPlane R) :=
    (reciprocalRoot_holomorphic (k:=k) a hR.le).analyticOnNhd (halfPlane_open R)
  rcases hA.is_constant_or_isOpen (halfPlane_convex R).isPreconnected with ⟨v,hv⟩ | hopen
  · let w₁ : ℂ := ((R+1:ℝ):ℂ)
    let w₂ : ℂ := ((R+2:ℝ):ℂ)
    have hw₁ : w₁∈halfPlane R := by change R<w₁.re; simp [w₁]
    have hw₂ : w₂∈halfPlane R := by change R<w₂.re; simp [w₂]
    have he := reciprocalRoot_injectiveOn hk ha hR hw₁ hw₂ ((hv _ hw₁).trans (hv _ hw₂).symm)
    have hRe := congrArg Complex.re he
    simp [w₁,w₂] at hRe
  · exact hopen _ subset_rfl (halfPlane_open R)

/-- Exact branch disjointness for different roots of the reciprocal
leading coefficient, even with different height cutoffs. -/
theorem petalBranch_disjoint {k : ℕ} (hk : 0<k) {A a a' : ℂ} (hA : A≠0)
    (ha : a^k=A) (ha' : a'^k=A) (hne : a≠a')
    {R R' : ℝ} (hR : 0<R) (hR' : 0<R') :
    Disjoint (petalBranch k a R) (petalBranch k a' R') := by
  rw [Set.disjoint_left]
  rintro x ⟨w,hw,rfl⟩ ⟨w',hw',he⟩
  have hw0 : w≠0 := by intro h; subst w; exact (not_lt_of_ge hR.le) hw
  have hw0' : w'≠0 := by intro h; subst w'; exact (not_lt_of_ge hR'.le) hw'
  have hp := congrArg (fun z=>z^k) he
  rw [reciprocalRoot_pow hk a hw0,reciprocalRoot_pow hk a' hw0',ha,ha'] at hp
  have hww := mul_left_cancel₀ hA ((div_eq_div_iff hw0' hw0).mp hp)
  apply hne
  rw [hww] at he
  exact (mul_right_cancel₀ (Complex.exp_ne_zero _) he).symm


/-- Every nonzero point having high reciprocal coordinate belongs
to some actual root branch. -/
theorem exists_petalBranch_of_high {k : ℕ} (hk : 0<k) {A z : ℂ}
    (hA : A≠0) (hz : z≠0) {R : ℝ} (hW : A/z^k∈halfPlane R) :
    ∃ a : ℂ,a^k=A ∧ z∈petalBranch k a R := by
  let w := A/z^k
  have hw0 : w≠0 := div_ne_zero hA (pow_ne_zero _ hz)
  let u := reciprocalRoot k 1 w
  have hu0 : u≠0 := reciprocalRoot_nonzero one_ne_zero w
  have hu : u^k=1/w := by simpa [u] using reciprocalRoot_pow hk 1 hw0
  let a := z/u
  have ha : a^k=A := by
    dsimp [a]
    rw [div_pow,hu,div_div_eq_mul_div]
    dsimp [w]
    field_simp
  refine ⟨a,ha,w,hW,?_⟩
  dsimp [reciprocalRoot,a,u]
  rw [one_mul,div_mul_cancel₀]
  exact Complex.exp_ne_zero _

/-- Unique absorbing branch and genuine global Abel function on
the actual Fatou component whose return iterates tend to a
parabolic point. All local branch, holomorphy and capture
conditions are derived from the actual polynomial return. -/
theorem actual_global_abel_with_absorbing_chart {d q : ℕ} (hd : 2≤d)
    {c b z₀ : ℂ} (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1)
    (hz₀ : z₀∈interior (filledJuliaSet d c))
    (hper : (criticalIter d c)^[q] '' fatouComponent d c z₀=fatouComponent d c z₀)
    (hconv : ∀ z∈fatouComponent d c z₀,Tendsto
      (fun j : ℕ=>((criticalIter d c)^[q])^[j] z) atTop (𝓝 b)) :
    let U := fatouComponent d c z₀
    let F := (criticalIter d c)^[q]
    ∃ (V : Set ℂ) (Φ : ℂ→ℂ),
      IsOpen V ∧ DifferentiableOn ℂ Φ U ∧
      MapsTo F V V ∧ InjOn Φ (V∩U) ∧
      (∀ z∈U,Φ (F z)=Φ z+1) ∧
      (∀ z∈U,∃ n,F^[n] z∈V) ∧
      (∀ z∈U,∀ w∈U,Φ z=Φ w ↔ ∃ n : ℕ,F^[n] z=F^[n] w) ∧
      V⊆U ∧
      (∀ z∈U,∀ M>0,∀ᶠ j : ℕ in atTop,ball (Φ (F^[j] z)) M⊆Φ '' V) := by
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
  choose! N hN using hN₀
  let W := fun w : ℂ=>A/(w-b)^k
  let φ := fun w : ℂ=>ψ a (W w)
  have hVW (w : ℂ) (hw : w∈V a) :
      W w∈halfPlane (R a) ∧ r a (W w)=w-b := by
    obtain ⟨t,ht,he⟩ : w-b∈petalBranch k a (R a) := hw
    have ht0 : t≠0 := by
      intro h; subst t; exact (not_lt_of_ge (hR a ha).le) ht
    have he' : W w=t := by
      change A/(w-b)^k=t
      rw [← he,reciprocalRoot_pow hk a ht0,ha]
      field_simp
    rw [he']
    exact ⟨ht,he⟩

  have hVbounded : ∃ M : ℝ,∀ w∈V a,‖w‖≤M := by
    refine ⟨‖b‖+1+‖A‖/(R a),fun w hw=>?_⟩
    have h := hVW w hw
    have ht := reciprocalRoot_pow hk a (show W w≠0 from by
      intro h'; have hh : R a<(W w).re := h.1
      rw [h',Complex.zero_re] at hh; linarith [hR a ha])
    change (r a (W w))^k=a^k/W w at ht
    rw [ha,h.2] at ht
    have hn := congrArg norm ht
    rw [norm_pow,norm_div] at hn
    have hR' : R a<‖W w‖ := (show R a<(W w).re from h.1).trans_le (Complex.re_le_norm _)
    have hbnd : ‖w-b‖^k≤‖A‖/(R a) := hn.trans_le
      (div_le_div_of_nonneg_left (norm_nonneg _) (hR a ha) hR'.le)
    have hsmall : ‖w-b‖≤1+‖A‖/(R a) := by
      by_contra! he
      have hpos : 1≤‖w-b‖ := by linarith [div_nonneg (norm_nonneg A) (hR a ha).le]
      have hp : ‖w-b‖≤‖w-b‖^k := by
        simpa using pow_le_pow_right₀ hpos (show 1≤k by omega)
      linarith
    have htri : ‖w‖≤‖w-b‖+‖b‖ := by simpa only [sub_add_cancel] using norm_add_le (w-b) b
    linarith
  obtain ⟨M,hM⟩ := hVbounded
  have hVK : V a⊆filledJuliaSet d c := by
    intro w hw
    have hgreen : Continuous (fun z : ℂ=>greenPotential d c z) := by
      have hP : Continuous (fun z : ℂ=>(c,z)) := continuous_const.prodMk continuous_id
      exact (continuous_greenPotential d hd).comp hP
    have hbound := ((isCompact_closedBall (0:ℂ) M).image hgreen).isBounded
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hbound
    have hB : ∀ j : ℕ,‖greenPotential d c (F^[j] w)‖≤C := fun j=>
      hC _ ⟨_,mem_closedBall_zero_iff.mpr (hM _ ((hVm a ha).iterate j hw)),rfl⟩
    rw [mem_filledJuliaSet_iff_green hd]
    by_contra hn
    have hg : 0<greenPotential d c w :=
      lt_of_le_of_ne (greenPotential_nonneg d hd c w) (Ne.symm hn)
    have hgt : 1<(d:ℝ)^q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
    have hl := (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hg
    obtain ⟨j,hj⟩ := (hl.eventually_gt_atTop C).exists
    have hh := hB j
    change ‖greenPotential d c (((criticalIter d c)^[q])^[j] w)‖≤C at hh
    rw [← Function.iterate_mul,greenPotential_iterate d hd,pow_mul,
      Real.norm_of_nonneg (by positivity)] at hh
    exact (not_lt_of_ge hh) hj
  have hVI := interior_maximal hVK (hVo a ha)
  have hVconn : IsPreconnected (V a) := by
    have he : V a=(fun w=>b+r a w) '' halfPlane (R a) := by
      ext w
      constructor
      · rintro ⟨t,ht,he⟩
        refine ⟨t,ht,?_⟩
        change b+reciprocalRoot k a t=w
        rw [he]; ring
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,ht,by ring⟩
    rw [he]
    exact (halfPlane_convex _).isPreconnected.image _
      ((reciprocalRoot_holomorphic (k:=k) a (hR a ha).le).continuousOn.const_add b)
  have hVU : V a⊆U := by
    have h := hVconn.subset_connectedComponentIn hn hVI
    rw [← connectedComponentIn_eq ((hUm.iterate n hzU) :
      F^[n] z₀∈connectedComponentIn (interior (filledJuliaSet d c)) z₀)] at h
    exact h
  have hφD : DifferentiableOn ℂ φ (V a) := by
    apply (hψ a ha).comp
    · apply (differentiable_const A).differentiableOn.div ((differentiable_id.sub_const _).pow k).differentiableOn
      intro w hw
      have h := (hVW w hw).2
      exact pow_ne_zero _ (h ▸ reciprocalRoot_nonzero (ha0 a ha) (W w))
    · exact fun w hw=>(hVW w hw).1
  have hφinj : InjOn φ (V a) := by
    intro z hz w hw he
    have he' := hψinj a ha (hVW z hz).1 (hVW w hw).1 he
    have h := congrArg (r a) he'
    rw [(hVW z hz).2,(hVW w hw).2] at h
    exact sub_left_injective h
  have hφConj (w : ℂ) (hw : w∈V a) : φ (F w)=φ w+1 := by
    have he : W (F w)=T a (W w) := by
      change A/(F w-b)^k=A/(f (r a (W w)))^k
      rw [(hVW w hw).2,← show b+(w-b)=w by ring,hF,add_sub_cancel_left]
      ring_nf
    change ψ a (W (F w))=ψ a (W w)+1
    rw [he]
    exact (hConj a ha _ (hVW w hw).1).2
  have hφiter (w : ℂ) (hw : w∈V a) (j : ℕ) : φ (F^[j] w)=φ w+(j:ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',hφConj _ ((hVm a ha).iterate j hw),ih]
      push_cast; ring
  let Φ := fun w=>φ (F^[N w] w)-(N w:ℂ)
  have hΦformula (w : ℂ) (hw : w∈U) (j : ℕ) (hj : F^[j] w∈V a) :
      Φ w=φ (F^[j] w)-(j:ℂ) := by
    have hNw := hN w hw
    have he₁ := hφiter (F^[N w] w) hNw (max (N w) j-N w)
    have he₂ := hφiter (F^[j] w) hj (max (N w) j-j)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_max_left _ _)] at he₁
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (le_max_right _ _)] at he₂
    dsimp [Φ]
    have h₁ : ((max (N w) j-N w:ℕ):ℂ)=((max (N w) j:ℕ):ℂ)-(N w:ℂ) :=
      Nat.cast_sub (le_max_left _ _)
    have h₂ : ((max (N w) j-j:ℕ):ℂ)=((max (N w) j:ℕ):ℂ)-(j:ℂ) :=
      Nat.cast_sub (le_max_right _ _)
    rw [h₁] at he₁
    rw [h₂] at he₂
    linear_combination he₂-he₁
  have hΦD : DifferentiableOn ℂ Φ U := by
    intro w hw
    let j := N w
    have hj : F^[j] w∈V a := hN w hw
    let O' := U∩(F^[j])⁻¹' V a
    have hO' : IsOpen O' := hUo.inter ((hVo a ha).preimage (hfcont.iterate j))
    have hwO : w∈O' := ⟨hw,hj⟩
    have hFdiff : Differentiable ℂ F := (differentiable_criticalIter d c).iterate q
    have hloc : DifferentiableOn ℂ (fun v=>φ (F^[j] v)-(j:ℂ)) O' :=
      (hφD.comp (hFdiff.iterate j).differentiableOn (fun v (hv : v∈O')=>hv.2)).sub_const _
    exact ((hloc.differentiableAt (hO'.mem_nhds hwO)).congr_of_eventuallyEq
      ((show ∀ᶠ v in 𝓝 w,v∈O' from hO'.mem_nhds hwO).mono
        fun v (hv : v∈O')=>hΦformula v hv.1 j hv.2)).differentiableWithinAt
  have hΦConj (w : ℂ) (hw : w∈U) : Φ (F w)=Φ w+1 := by
    let j := N w
    have hj : F^[j] w∈V a := hN w hw
    have he : F^[j] (F w)=F (F^[j] w) :=
      (Function.iterate_succ_apply F j w).symm.trans (Function.iterate_succ_apply' F j w)
    rw [hΦformula w hw j hj,hΦformula (F w) (hUm hw) j (he.symm ▸ hVm a ha hj),he,hφConj _ hj]
    ring
  refine ⟨V a,Φ,hVo a ha,hΦD,hVm a ha,?_,hΦConj,fun z hz=>⟨N z,hN z hz⟩,?_,hVU,?_⟩
  · intro z hz w hw he
    rw [hΦformula z hz.2 0 hz.1,hΦformula w hw.2 0 hw.1] at he
    exact hφinj hz.1 hw.1 (by simpa using he)
  · intro z hz w hw
    constructor
    · intro he
      let j := max (N z) (N w)
      have hzj : F^[j] z∈V a := by
        dsimp [j]
        rw [← Nat.sub_add_cancel (le_max_left (N z) (N w)),Function.iterate_add_apply]
        exact (hVm a ha).iterate _ (hN z hz)
      have hwj : F^[j] w∈V a := by
        dsimp [j]
        rw [← Nat.sub_add_cancel (le_max_right (N z) (N w)),Function.iterate_add_apply]
        exact (hVm a ha).iterate _ (hN w hw)
      rw [hΦformula z hz j hzj,hΦformula w hw j hwj] at he
      exact ⟨j,hφinj hzj hwj (sub_left_injective he)⟩
    · rintro ⟨j,he⟩
      let m := N (F^[j] z)
      have hm := hN (F^[j] z) (hUm.iterate j hz)
      have hzm : F^[m+j] z∈V a := by rw [Function.iterate_add_apply]; exact hm
      have hwm : F^[m+j] w∈V a := by rw [Function.iterate_add_apply,← he]; exact hm
      rw [hΦformula z hz _ hzm,hΦformula w hw _ hwm,Function.iterate_add_apply,Function.iterate_add_apply,he]


  · intro z hz B hB
    let p := fun j : ℕ=>F^[j] z-b
    have hp0 (j : ℕ) : p j≠0 := by
      apply sub_ne_zero.mpr
      intro h
      exact hUn (h ▸ hUm.iterate j hz)
    have hpRec (j : ℕ) : p (j+1)=p j+(p j)^(k+1)*H.eval (p j) := by
      change F^[j+1] z-b=_
      rw [Function.iterate_succ_apply']
      have h := hF (F^[j] z-b)
      rw [show b+(F^[j] z-b)=F^[j] z by ring] at h
      rw [h,add_sub_cancel_left]
    have hpLim : Tendsto p atTop (𝓝 0) := by simpa [p] using (hconv z hz).sub_const b
    have hwLim := eventually_high_reciprocal hk hH hpRec hp0 hpLim
    have hevent : ∀ᶠ j : ℕ in atTop,F^[j] z∈V a := by
      filter_upwards [eventually_ge_atTop (N z)] with j hj
      rw [← Nat.sub_add_cancel hj,Function.iterate_add_apply]
      exact (hVm a ha).iterate _ (hN z hz)
    filter_upwards [hevent, hwLim.eventually_gt_atTop (R a+8*B/(1-κ a))] with j hjV hjW
    let t := W (F^[j] z)
    have ht : t∈halfPlane (R a) := (hVW _ hjV).1
    let ρ := (t.re-R a)/2
    have hρ : 0<ρ := by dsimp [ρ]; exact half_pos (sub_pos.mpr ht)
    have hdisk : ball t ρ⊆halfPlane (R a) := by
      intro v hv
      have h := Complex.abs_re_le_norm (v-t)
      rw [Complex.sub_re] at h
      have hn := mem_ball_iff_norm.mp hv
      change R a<v.re
      dsimp [ρ] at hn
      have ht' : R a<t.re := ht
      linarith [neg_le_abs (v.re-t.re)]
    have hDer := ((hψ a ha).differentiableAt ((halfPlane_open _).mem_nhds ht)).hasDerivAt
    have hDer' := hDer.sub (hasDerivAt_id' t)
    have hL : ‖deriv (ψ a) t-1‖≤κ a := by
      apply HasDerivAt.le_of_lip' hDer' (hκ a ha)
      filter_upwards [(halfPlane_open _).mem_nhds ht] with v hv
      have he : (ψ a v-v)-(ψ a t-t)=(ψ a v-ψ a t)-(v-t) := by ring
      change ‖(ψ a v-v)-(ψ a t-t)‖≤κ a*‖v-t‖
      rw [he]
      exact hDist a ha v hv t ht
    have hDerLower : 1-κ a≤‖deriv (ψ a) t‖ := by
      have h := norm_sub_norm_le (1:ℂ) (deriv (ψ a) t)
      rw [norm_one,norm_sub_rev] at h
      linarith
    have hQuarter := KoebeQuarter.quarter' hρ ((hψ a ha).mono hdisk) ((hψinj a ha).mono hdisk)
    have hsmall : B≤ρ*‖deriv (ψ a) t‖/4 := by
      have hh : R a+8*B/(1-κ a)<t.re := hjW
      have hκp : 0<1-κ a := sub_pos.mpr (hκ' a ha)
      have hh' : 8*B<(t.re-R a)*(1-κ a) := (div_lt_iff₀ hκp).mp (by linarith)
      have hp := mul_le_mul_of_nonneg_left hDerLower hρ.le
      dsimp [ρ] at *
      nlinarith
    intro v hv
    have hΦz : Φ (F^[j] z)=ψ a t := by
      simpa [φ,t] using hΦformula _ (hUm.iterate j hz) 0 hjV
    rw [hΦz] at hv
    obtain ⟨x,hx,hxe⟩ := hQuarter (ball_subset_ball hsmall hv)
    let y := b+r a x
    have hy : y∈V a := by
      change b+r a x-b∈petalBranch k a (R a)
      rw [add_sub_cancel_left]
      exact ⟨x,hdisk hx,rfl⟩
    have hx0 : x≠0 := by intro h; have hx' : R a<x.re := hdisk hx; rw [h,Complex.zero_re] at hx'; linarith [hR a ha]
    have hWy : W y=x := by
      change A/(b+r a x-b)^k=x
      rw [add_sub_cancel_left,reciprocalRoot_pow hk a hx0,ha]
      field_simp
    refine ⟨y,hy,?_⟩
    have hΦy := hΦformula y (hVU hy) 0 hy
    simp only [Function.iterate_zero,id_eq,Nat.cast_zero,sub_zero] at hΦy
    rw [hΦy,show φ y=ψ a (W y) from rfl,hWy,hxe]

/-- Compatibility wrapper retaining the original exact Abel API. -/
theorem actual_global_abel_on_parabolic_component {d q : ℕ} (hd : 2≤d)
    {c b z₀ : ℂ} (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1)
    (hz₀ : z₀∈interior (filledJuliaSet d c))
    (hper : (criticalIter d c)^[q] '' fatouComponent d c z₀=fatouComponent d c z₀)
    (hconv : ∀ z∈fatouComponent d c z₀,Tendsto
      (fun j : ℕ=>((criticalIter d c)^[q])^[j] z) atTop (𝓝 b)) :
    let U := fatouComponent d c z₀
    let F := (criticalIter d c)^[q]
    ∃ (V : Set ℂ) (Φ : ℂ→ℂ),
      IsOpen V ∧ DifferentiableOn ℂ Φ U ∧
      MapsTo F V V ∧ InjOn Φ (V∩U) ∧
      (∀ z∈U,Φ (F z)=Φ z+1) ∧
      (∀ z∈U,∃ n,F^[n] z∈V) ∧
      (∀ z∈U,∀ w∈U,Φ z=Φ w ↔ ∃ n : ℕ,F^[n] z=F^[n] w) := by
  obtain ⟨V,Φ,hVo,hΦ,hVm,hI,hShift,hEntry,hEq,_⟩ :=
    actual_global_abel_with_absorbing_chart hd hq hfix hμ hz₀ hper hconv
  exact ⟨V,Φ,hVo,hΦ,hVm,hI,hShift,hEntry,hEq⟩

end GeneralMultibrot.ParabolicBasinAbel
