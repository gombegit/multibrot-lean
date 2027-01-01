/-
Private general-degree Multibrot. Complete a true simple nonradial
access tail to a proper embedding by truncation at its FIRST positive
ordinary equipotential level, then follow the exact ordinary radial
ray.  The whole completed arm stays in one chosen intrinsic angular
window. This provides disjoint physical arms from only distinct
intrinsic limits, without assuming LC or radial limits at the cusp.
-/
module
public import GeneralMultibrot.CanonicalProperAccessPair
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveHullInversion (stripExp stripComplex stripExp_norm stripExp_onto stripExp_period)
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

def intrinsicDirection (z : ℂ) : ℂ := z / (‖z‖:ℂ)

lemma intrinsicDirection_stripExp (t r : ℝ) :
    intrinsicDirection (stripExp (t,r))=stripExp (0,r) := by
  have he : stripComplex (t,r)=(t:ℂ)+stripComplex (0,r) := by
    apply Complex.ext <;> simp [stripComplex]
  rw [intrinsicDirection,stripExp_norm,stripExp,he,exp_add,←ofReal_exp]
  have hn : (Real.exp t:ℂ)≠0 := ofReal_ne_zero.mpr (Real.exp_ne_zero t)
  change (Real.exp t:ℂ)*exp (stripComplex (0,r)) / (Real.exp t:ℂ)=stripExp (0,r)
  rw [mul_comm,mul_div_cancel_right₀ _ hn]
  rfl

/-- Exact first hit at the chosen actual ordinary equipotential.
Neither continuity of the chart on the boundary nor monotonic height
of the original physical path is required. -/
theorem first_access_equipotential {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {γ : ℝ→ℂ} (hγ : Continuous γ) {T H : ℝ} (hT : 0<T) (hH : 0<H)
    (hOut : ∀ t∈Ioc 0 T,γ t∈Kᶜ)
    {q : ℂ} (hq : ‖q‖=1) (hlim : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hTop : Real.exp H<‖θ (γ T)‖) :
    ∃ t₀∈Ioc 0 T,‖θ (γ t₀)‖=Real.exp H ∧
      ∀ t∈Ioo 0 t₀,‖θ (γ t)‖<Real.exp H := by
  let g : ℝ→ℝ := fun t=>‖θ (γ t)‖
  have hG : ContinuousOn g (Ioc 0 T) :=
    (E.theta_diff.continuousOn.comp hγ.continuousOn hOut).norm
  have hl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hh := continuous_norm.continuousAt.tendsto.comp hlim
    change Tendsto g (𝓝[>] (0:ℝ)) (𝓝 ‖q‖) at hh
    rwa [hq] at hh
  have ht : (1:ℝ)<Real.exp H := Real.one_lt_exp_iff.mpr hH
  obtain ⟨ε,hε,hSmall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ((Real.exp H-1)/2) (by linarith)
  let a := min ε T/2
  have ha : 0<a := half_pos (lt_min hε hT)
  have haε : a<ε := (half_lt_self (lt_min hε hT)).trans_le (min_le_left _ _)
  have haT : a<T := (half_lt_self (lt_min hε hT)).trans_le (min_le_right _ _)
  have hLow {t : ℝ} (ht : 0<t) (hta : t≤a) : g t<Real.exp H := by
    have he := hSmall (show t∈Ioi 0 from ht) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht];exact hta.trans_lt haε)
    rw [Real.dist_eq] at he
    linarith [(abs_lt.mp he).2]
  have hgc : ContinuousOn g (Icc a T) := hG.mono (fun t ht=>⟨ha.trans_le ht.1,ht.2⟩)
  let D := Icc a T∩g⁻¹' {Real.exp H}
  have hDn : D.Nonempty := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc haT.le hgc ⟨(hLow ha le_rfl).le,hTop.le⟩
    exact ⟨u,hu,he⟩
  have hDc : IsCompact D := isCompact_Icc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t₀,ht₀,hMin⟩ := hDc.exists_isMinOn hDn continuous_id.continuousOn
  have h0 : 0<t₀ := ha.trans_le ht₀.1.1
  refine ⟨t₀,⟨h0,ht₀.1.2⟩,ht₀.2,?_⟩
  intro s hs
  by_cases hsa : s≤a
  · exact hLow hs.1 hsa
  by_contra! hge
  have hsT : s≤T := hs.2.le.trans ht₀.1.2
  have hac : ContinuousOn g (Icc a s) := hgc.mono (Icc_subset_Icc_right hsT)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (le_of_not_ge hsa) hac ⟨(hLow ha le_rfl).le,hge⟩
  have huD : u∈D := ⟨⟨hu.1,hu.2.trans hsT⟩,he⟩
  exact (not_lt_of_ge (hMin huD)) (hu.2.trans_lt hs.2)

/-- Genuine simple nonradial tail completed at first level crossing.
Its radial continuation has the same intrinsic direction as that
first hit, which stays in the prescribed angular window. -/
theorem actual_complete_access_arm {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    (hK : IsCompact K) {p : ℂ} (hp : p∈K) {γ : ℝ→ℂ}
    (hγ : Continuous γ) (hγ0 : γ 0=p) {T H : ℝ} (hT : 0<T) (hH : 0<H)
    (hOut : ∀ t∈Ioc 0 T,γ t∈Kᶜ) (hInj : InjOn γ (Icc 0 T))
    {q : ℂ} (hq : ‖q‖=1) (hlim : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hTop : Real.exp H<‖θ (γ T)‖) {W : Set ℂ}
    (hW : ∀ t∈Ioc 0 T,intrinsicDirection (θ (γ t))∈W) :
    ∃ r : ℝ,0≤r∧r<1∧∃ A : FarAccessArm K φ θ p H r,
      A.phase=q ∧ ∀ t>0,intrinsicDirection (θ (A.f t))∈W := by
  obtain ⟨t₀,ht₀,hLevel,hBefore⟩ := first_access_equipotential E hγ hT hH hOut hq hlim hTop
  have ht₀H : 0<t₀/H := div_pos ht₀.1 hH
  have hθ0 : θ (γ t₀)≠0 := norm_ne_zero_iff.mp (hLevel ▸ Real.exp_ne_zero H)
  obtain ⟨u,hu,he⟩ := stripExp_onto hθ0
  have huH : u.1=H := by rw [hu,hLevel,Real.log_exp]
  let r := u.2-(⌊u.2⌋:ℝ)
  have hr0 : 0≤r := sub_nonneg.mpr (Int.floor_le _)
  have hr1 : r<1 := Int.fract_lt_one u.2
  have hR : stripExp (H,r)=θ (γ t₀) := by
    rw [show r=u.2+(-(⌊u.2⌋:ℤ):ℤ) by push_cast;ring,stripExp_period,←huH]
    exact he
  let near : ℝ→ℂ := fun t=>γ (t*(t₀/H))
  let far : ℝ→ℂ := fun t=>φ (stripExp (t,r))
  let F : ℝ→ℂ := fun t=>if t≤H then near t else far t
  have hNear : Continuous near := hγ.comp (continuous_id.mul continuous_const)
  have hFarOut {t : ℝ} (ht : H≤t) : stripExp (t,r)∈exterior := by
    change 1<‖stripExp (t,r)‖
    rw [stripExp_norm]
    exact Real.one_lt_exp_iff.mpr (hH.trans_le ht)
  have hFar : ContinuousOn far (Ici H) :=
    E.phi_diff.continuousOn.comp (GeneralMultibrot.PrimitiveHullInversion.continuous_stripExp.comp
      (continuous_id.prodMk continuous_const)).continuousOn (fun _ ht=>hFarOut ht)
  have hNEnd : near H=γ t₀ := by dsimp [near];congr 1;field_simp
  have hFEnd : far H=γ t₀ := by dsimp [far];rw [hR,E.right _ (hOut _ ht₀)]
  have hFc : Continuous F := by
    have hh : Continuous (piecewise (Iic H) near far) := by
      apply continuous_piecewise
      · intro t ht
        have he : t=H := by simpa using ht
        subst t
        rw [hNEnd,hFEnd]
      · exact hNear.continuousOn
      · simpa using hFar
    exact hh
  have hF0 : F 0=p := by simp [F,hH.le,near,hγ0]
  have hFn {t : ℝ} (ht : t≤H) : F t=near t := if_pos ht
  have hFf {t : ℝ} (ht : H≤t) : F t=far t := by
    by_cases he : t=H
    · subst t;rw [hFn le_rfl,hNEnd,hFEnd]
    · exact if_neg (fun ht'=>he (le_antisymm ht' ht))
  have hs {t : ℝ} (ht : 0<t) (htH : t≤H) : t*(t₀/H)∈Ioc 0 t₀ := by
    refine ⟨mul_pos ht ht₀H,?_⟩
    calc t*(t₀/H)≤H*(t₀/H) := mul_le_mul_of_nonneg_right htH ht₀H.le
      _=t₀ := by field_simp
  have hFO {t : ℝ} (ht : 0<t) : F t∈Kᶜ := by
    by_cases h : t≤H
    · rw [hFn h];exact hOut _ ⟨(hs ht h).1,(hs ht h).2.trans ht₀.2⟩
    · rw [hFf (le_of_not_ge h)]
      exact E.phi_maps (hFarOut (le_of_not_ge h))
  have hNB {t : ℝ} (ht : t∈Ioo 0 H) : ‖θ (F t)‖<Real.exp H := by
    rw [hFn ht.2.le]
    apply hBefore
    refine ⟨mul_pos ht.1 ht₀H,?_⟩
    calc t*(t₀/H)<H*(t₀/H) := mul_lt_mul_of_pos_right ht.2 ht₀H
      _=t₀ := by field_simp
  have hFB {t : ℝ} (ht : H≤t) : ‖θ (F t)‖=Real.exp t := by
    rw [hFf ht];change ‖θ (φ (stripExp (t,r)))‖=Real.exp t
    rw [E.left _ (hFarOut ht),stripExp_norm]
  have hFi : InjOn F (Ici 0) := by
    intro a ha b hb he
    by_cases ha0 : a=0
    · subst a
      by_contra hne
      exact hFO (lt_of_le_of_ne hb hne) (by rw [←he,hF0];exact hp)
    by_cases hb0 : b=0
    · subst b
      exact False.elim (hFO (lt_of_le_of_ne ha (Ne.symm ha0)) (by rw [he,hF0];exact hp))
    have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
    by_cases h₁ : a<H
    · by_cases h₂ : b<H
      · rw [hFn h₁.le,hFn h₂.le] at he
        have hh := hInj (show a*(t₀/H)∈Icc 0 T from ⟨(hs ha' h₁.le).1.le,
          (hs ha' h₁.le).2.trans ht₀.2⟩)
          (show b*(t₀/H)∈Icc 0 T from ⟨(hs hb' h₂.le).1.le,
          (hs hb' h₂.le).2.trans ht₀.2⟩) he
        exact (mul_left_inj' ht₀H.ne').mp hh
      · have hh := hNB ⟨ha',h₁⟩
        rw [he,hFB (le_of_not_gt h₂)] at hh
        exact False.elim ((not_lt_of_ge (Real.exp_le_exp.mpr (le_of_not_gt h₂))) hh)
    · by_cases h₂ : b<H
      · have hh := hNB ⟨hb',h₂⟩
        rw [←he,hFB (le_of_not_gt h₁)] at hh
        exact False.elim ((not_lt_of_ge (Real.exp_le_exp.mpr (le_of_not_gt h₁))) hh)
      · exact Real.exp_injective ((hFB (le_of_not_gt h₁)).symm.trans
          ((congrArg (fun z=>‖θ z‖) he).trans (hFB (le_of_not_gt h₂))))
  have hFlim : Tendsto (θ∘F) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    have hScale : Tendsto (fun t : ℝ=>t*(t₀/H)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc' : Continuous (fun t : ℝ=>t*(t₀/H)) := by fun_prop
        simpa using (hc'.continuousAt (x:=(0:ℝ))).tendsto.mono_left
          (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ht ht₀H
    refine (hlim.comp hScale).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hH] with t ht
    change θ (near t)=θ (F t)
    rw [hFn ht.2.le]
  let A : FarAccessArm K φ θ p H r :=
    ⟨F,hFc,hF0,fun _ ht=>hFO ht,hFi,q,hFlim,fun _ ht=>hNB ht,fun _ ht=>hFf ht⟩
  refine ⟨r,hr0,hr1,A,rfl,?_⟩
  intro t ht
  by_cases h : t≤H
  · change intrinsicDirection (θ (F t))∈W
    rw [hFn h]
    exact hW _ ⟨(hs ht h).1,(hs ht h).2.trans ht₀.2⟩
  · change intrinsicDirection (θ (F t))∈W
    rw [hFf (le_of_not_ge h)]
    change intrinsicDirection (θ (φ (stripExp (t,r))))∈W
    rw [E.left _ (hFarOut (le_of_not_ge h)),intrinsicDirection_stripExp,←intrinsicDirection_stripExp H r,hR]
    exact hW _ ht₀

end GeneralMultibrot.CanonicalFullContinuum
