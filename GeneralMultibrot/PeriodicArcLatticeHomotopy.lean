/- An actual homotopy for a simple periodic Abel-coordinate arc
relative to the integer lattice. Rather than ambient isotopy,
invert the projected Jordan curve, use its Riemann homeomorphism
of the disc, and contract radially using the removable divided
difference. The complex exponential covering then lifts this
homotopy. -/
module

public import GeneralMultibrot.ParabolicPeriodTopology
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Complement
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
public import GeneralMultibrot.TauCeti.Logic.Equiv.Set

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.ParabolicPeriodTopology

namespace GeneralMultibrot.PeriodicArcLatticeHomotopy
set_option maxHeartbeats 1000000

/-- Unit-turn exponential factor, nonzero. -/
def turnFactor : ℂ := 2*Real.pi*Complex.I

theorem turnFactor_ne_zero : turnFactor≠0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero

theorem exp_turnFactor_int (j : ℤ) : Complex.exp (turnFactor*(j:ℂ))=1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j,by unfold turnFactor; ring⟩

/-- A projected simple periodic arc can be homotoped relative
its endpoints to the unit circle, avoiding the marked point
at all interior times. The homotopy is continuous all the
way to its radial limit by a divided-difference formula. -/
theorem exists_projected_arc_homotopy (γ : Path (0:ℂ) 1)
    (hJordan : IsJordanCurve (range fun t : unitInterval=>Complex.exp (turnFactor*γ t)))
    (hOne : ∀ t : unitInterval,t≠0→t≠1→Complex.exp (turnFactor*γ t)≠1) :
    ∃ H : C(unitInterval×unitInterval,ℂ),
      (∀ s t,H (s,t)≠0) ∧
      (∀ t,H (0,t)=Complex.exp (turnFactor*γ t)) ∧
      (∀ s,H (s,0)=1 ∧ H (s,1)=1) ∧
      (∀ s t,t≠0→t≠1→H (s,t)≠1) ∧
      ∀ t,‖H (1,t)‖=1 := by
  let h : unitInterval→ℂ := fun t=>Complex.exp (turnFactor*γ t)
  have hhC : Continuous h := Complex.continuous_exp.comp (continuous_const.mul γ.continuous)
  have hh0 (t : unitInterval) : h t≠0 := Complex.exp_ne_zero _
  have hhEnd : h 0=1 ∧ h 1=1 := by
    constructor
    · simp [h]
    · simpa [h] using exp_turnFactor_int 1
  let J := (fun z : ℂ=>z⁻¹) '' range h
  have hJ : IsJordanCurve J := hJordan.image
    (continuousOn_inv₀.mono (by rintro _ ⟨t,rfl⟩; exact hh0 t))
    (inv_injective.injOn)
  have hJ0 : (0:ℂ)∈filledHull J\J := by
    refine ⟨?_,?_⟩
    · let p : Path (1:ℂ) (-1) :=
        { toFun := fun t=>Complex.exp (-Real.pi*Complex.I*γ t)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp [Complex.exp_neg,show -(Real.pi:ℂ)*I= -(Real.pi*I) by ring,Complex.exp_pi_mul_I] }
      have hp := nonclosed_square_lift_encloses_zero p (by norm_num) (by norm_num)
      have he : range (fun t : unitInterval=>(p t)^2)=J := by
        dsimp [J]
        rw [← range_comp]
        apply congrArg Set.range
        funext t
        change (Complex.exp (-Real.pi*Complex.I*γ t))^2=(Complex.exp (turnFactor*γ t))⁻¹
        rw [← Complex.exp_nat_mul,← Complex.exp_neg]
        congr 1
        unfold turnFactor
        push_cast; ring
      rwa [he] at hp
    · rintro ⟨z,⟨t,rfl⟩,he⟩
      exact (inv_ne_zero (hh0 t)) he
  obtain ⟨G,hGc,hGd,hGb,hGs,hG0,e,he⟩ :=
    hJ.exists_homeomorph_closedBall_filledHull hJ0
  have hGclosed := e.toEquiv.bijOn_of_coe_eq he
  let a : unitInterval→ℂ := fun t=>(e.symm ⟨(h t)⁻¹,subset_filledHull ⟨h t,mem_range_self t,rfl⟩⟩:ℂ)
  have haC : Continuous a := continuous_subtype_val.comp (e.symm.continuous.comp
    ((hhC.inv₀ hh0).subtype_mk _))
  have haG (t : unitInterval) : G (a t)=(h t)⁻¹ := by
    rw [← he (e.symm _), e.apply_symm_apply]
  have haS (t : unitInterval) : a t∈sphere 0 1 := by
    obtain ⟨w,hw,hew⟩ := hGs.surjOn (show (h t)⁻¹∈J from ⟨h t,mem_range_self t,rfl⟩)
    have he' := hGclosed.injOn (e.symm _).2 (sphere_subset_closedBall hw) ((haG t).trans hew.symm)
    change a t=w at he'
    rwa [he']
  have haNorm (t : unitInterval) : ‖a t‖=1 := mem_sphere_zero_iff_norm.mp (haS t)
  have ha0 (t : unitInterval) : a t≠0 := by
    intro h; have he := haNorm t; rw [h,norm_zero] at he; exact zero_ne_one he
  let ξ := a 0
  have hξNorm : ‖ξ‖=1 := haNorm 0
  have hξ0 : ξ≠0 := ha0 0
  have hξG : G ξ=1 := by rw [haG,hhEnd.1,inv_one]
  have haEnd : a 1=ξ := by
    apply hGs.injOn (haS 1) (haS 0)
    rw [haG,hξG,hhEnd.2,inv_one]
  have hane (t : unitInterval) (ht0 : t≠0) (ht1 : t≠1) : a t≠ξ := by
    intro heq
    have he' := congrArg G heq
    rw [haG,hξG] at he'
    exact hOne t ht0 ht1 (by simpa using congrArg Inv.inv he')
  let D := dslope G (0:ℂ)
  have hDc : ContinuousOn D (closedBall 0 1) :=
    (continuousOn_dslope (closedBall_mem_nhds _ one_pos)).mpr
      ⟨hGc,hGd.differentiableAt (ball_mem_nhds _ one_pos)⟩
  have hD0 : D 0≠0 := by
    rw [show D 0=deriv G 0 from dslope_same G 0]
    exact ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hGd hGb.injOn (mem_ball_self one_pos)
  have hDG (z : ℂ) : G z=z*D z := by
    have h := sub_smul_dslope G (0:ℂ) z
    simpa [hG0,D] using h.symm
  have hDne (z : ℂ) (hz : z∈closedBall 0 1) : D z≠0 := by
    by_cases heq : z=0
    · simpa [heq] using hD0
    · intro h
      have hGz : G z=G 0 := by rw [hDG,h,mul_zero,hG0]
      exact heq (hGclosed.injOn hz (mem_closedBall_self zero_le_one) hGz)
  let σ : unitInterval→ℂ := fun s=> (1:ℂ)-(s:ℝ)
  have hσ (s : unitInterval) : ‖σ s‖≤1 := by
    change ‖(1:ℂ)-(s:ℂ)‖≤1
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr s.2.2)]
    linarith [s.2.1]
  have hσ0 : σ 0=1 := by simp [σ]
  have hσ1 : σ 1=0 := by simp [σ]
  have hσne (s : unitInterval) (hs : s≠1) : σ s≠0 := by
    intro h; apply hs; exact Subtype.ext (by
      have he := congrArg Complex.re h
      simp [σ] at he
      exact (sub_eq_zero.mp he).symm)
  let H : unitInterval×unitInterval→ℂ := fun x=>(ξ/a x.2)*D (σ x.1*ξ)/D (σ x.1*a x.2)
  have hDom₁ (x : unitInterval×unitInterval) : σ x.1*ξ∈closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,norm_mul,hξNorm,mul_one]; exact hσ x.1
  have hDom₂ (x : unitInterval×unitInterval) : σ x.1*a x.2∈closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,norm_mul,haNorm,mul_one]; exact hσ x.1
  have hσC : Continuous σ := by unfold σ; fun_prop
  have hHC : Continuous H := by
    apply Continuous.div
    · exact (continuous_const.div (haC.comp continuous_snd) (fun x=>ha0 _)).mul
        (hDc.comp_continuous ((hσC.comp continuous_fst).mul continuous_const) hDom₁)
    · exact hDc.comp_continuous ((hσC.comp continuous_fst).mul (haC.comp continuous_snd)) hDom₂
    · exact fun x=>hDne _ (hDom₂ x)
  have hHnz (s t : unitInterval) : H (s,t)≠0 :=
    div_ne_zero (mul_ne_zero (div_ne_zero hξ0 (ha0 t)) (hDne _ (hDom₁ (s,t)))) (hDne _ (hDom₂ (s,t)))
  have hRatio (s t : unitInterval) (hs : s≠1) : H (s,t)=G (σ s*ξ)/G (σ s*a t) := by
    rw [hDG (σ s*ξ), hDG (σ s*a t)]
    dsimp [H]
    field_simp [hξ0,ha0 t,hσne s hs,hDne _ (hDom₂ (s,t))]
  have hInit (t : unitInterval) : H (0,t)=h t := by
    rw [hRatio 0 t (by norm_num),hσ0,one_mul,one_mul,hξG,haG,one_div,inv_inv]
  have hFin (t : unitInterval) : H (1,t)=ξ/a t := by
    dsimp [H]
    rw [hσ1,zero_mul,zero_mul,mul_div_cancel_right₀ _ hD0]
  have hEnds (s : unitInterval) : H (s,0)=1 ∧ H (s,1)=1 := by
    constructor
    · change ξ/ξ*D (σ s*ξ)/D (σ s*ξ)=1
      rw [div_self hξ0,one_mul,div_self (hDne _ (hDom₁ (s,0)))]
    · dsimp [H]
      rw [haEnd,div_self hξ0,one_mul,div_self (hDne _ (hDom₁ (s,1)))]
  refine ⟨⟨H,hHC⟩,hHnz,hInit,hEnds,?_,?_⟩
  · intro s t ht0 ht1
    intro heq
    change H (s,t)=1 at heq
    by_cases hs : s=1
    · subst s
      rw [hFin] at heq
      exact hane t ht0 ht1 ((div_eq_one_iff_eq (ha0 t)).mp heq).symm
    · rw [hRatio s t hs] at heq
      have hne : G (σ s*a t)≠0 := by
        rw [hDG]
        exact mul_ne_zero (mul_ne_zero (hσne s hs) (ha0 t)) (hDne _ (hDom₂ (s,t)))
      have he := hGclosed.injOn (hDom₁ (s,t)) (hDom₂ (s,t)) ((div_eq_one_iff_eq hne).mp heq)
      exact hane t ht0 ht1 (mul_left_cancel₀ (hσne s hs) he).symm
  · intro t
    change ‖H (1,t)‖=1
    rw [hFin,norm_div,hξNorm,haNorm,div_one]

/-- Lift the projected homotopy through the genuine exponential
covering. Interior points avoid the integer lattice, and its
last path is real because the last projected path is unit
circled. -/
theorem lift_projected_arc_homotopy (γ : Path (0:ℂ) 1)
    {H : C(unitInterval×unitInterval,ℂ)}
    (hHnz : ∀ s t,H (s,t)≠0)
    (hInit : ∀ t,H (0,t)=Complex.exp (turnFactor*γ t))
    (hEnds : ∀ s,H (s,0)=1 ∧ H (s,1)=1)
    (hNo : ∀ s t,t≠0→t≠1→H (s,t)≠1)
    (hFin : ∀ t,‖H (1,t)‖=1) :
    ∃ Γ : C(unitInterval×unitInterval,ℂ),
      (∀ t,Γ (0,t)=γ t) ∧ (∀ s,Γ (s,0)=0 ∧ Γ (s,1)=1) ∧
      (∀ s t,t≠0→t≠1→∀ j : ℤ,Γ (s,t)≠(j:ℂ)) ∧
      (∀ t,(Γ (1,t)).im=0) := by
  let H' : C(unitInterval×unitInterval,{z : ℂ // z≠0}) :=
    ⟨fun x=>⟨H x,hHnz x.1 x.2⟩, H.continuous.subtype_mk _⟩
  let g : C(unitInterval,ℂ) := ⟨fun t=>turnFactor*γ t, continuous_const.mul γ.continuous⟩
  have h₀ (t : unitInterval) : H' (0,t)=⟨Complex.exp (g t),Complex.exp_ne_zero _⟩ :=
    Subtype.ext (hInit t)
  let L := Complex.isCoveringMap_exp.liftHomotopy H' g h₀
  have hLift (s t : unitInterval) : Complex.exp (L (s,t))=H (s,t) :=
    congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts H' g h₀) (s,t))
  have hLInit (t : unitInterval) : L (0,t)=g t :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H' g h₀ t
  let Γ : C(unitInterval×unitInterval,ℂ) :=
    ⟨fun x=>L x/turnFactor,L.continuous.div_const _⟩
  have hΓexp (s t : unitInterval) : Complex.exp (turnFactor*Γ (s,t))=H (s,t) := by
    change Complex.exp (turnFactor*(L (s,t)/turnFactor))=H (s,t)
    rw [mul_comm,div_mul_cancel₀ _ turnFactor_ne_zero]
    exact hLift s t
  have hΓinit (t : unitInterval) : Γ (0,t)=γ t := by
    change L (0,t)/turnFactor=γ t
    rw [hLInit]
    exact mul_div_cancel_left₀ _ turnFactor_ne_zero
  have hL0 (s : unitInterval) : L (s,0)=L (0,0) :=
    Complex.isCoveringMap_exp.const_of_comp (g:=fun s=>L (s,0)) (by fun_prop)
      (fun s t=>Subtype.ext (by change Complex.exp (L (s,0))=Complex.exp (L (t,0)); rw [hLift,hLift,(hEnds s).1,(hEnds t).1])) s 0
  have hL1 (s : unitInterval) : L (s,1)=L (0,1) :=
    Complex.isCoveringMap_exp.const_of_comp (g:=fun s=>L (s,1)) (by fun_prop)
      (fun s t=>Subtype.ext (by change Complex.exp (L (s,1))=Complex.exp (L (t,1)); rw [hLift,hLift,(hEnds s).2,(hEnds t).2])) s 0
  refine ⟨Γ,hΓinit,?_,?_,?_⟩
  · intro s
    exact ⟨by change L (s,0)/turnFactor=0; rw [hL0]; exact (hΓinit 0).trans γ.source,
      by change L (s,1)/turnFactor=1; rw [hL1]; exact (hΓinit 1).trans γ.target⟩
  · intro s t ht0 ht1 j he
    have h := hΓexp s t
    rw [he,exp_turnFactor_int] at h
    exact hNo s t ht0 ht1 h.symm
  · intro t
    have h := congrArg norm (hΓexp 1 t)
    rw [hFin,Complex.norm_exp] at h
    have he : (turnFactor*Γ (1,t)).re=0 := Real.exp_injective (by simpa using h)
    unfold turnFactor at he
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im] at he
    norm_num at he
    nlinarith [Real.pi_pos]


/-- Final real path of the lifted homotopy remains in [0,1]:
any excursion past either endpoint would encounter an integer
at an interior time by the intermediate value theorem. -/
theorem real_lattice_avoiding_path_between {Q : unitInterval→ℂ}
    (hQ : Continuous Q) (h0 : Q 0=0) (h1 : Q 1=1)
    (hreal : ∀ t,(Q t).im=0)
    (hNo : ∀ t,t≠0→t≠1→∀ j : ℤ,Q t≠(j:ℂ)) :
    ∀ t,0≤(Q t).re ∧ (Q t).re≤1 := by
  let p : unitInterval→ℝ := fun t=>(Q t).re
  have hp : Continuous p := Complex.continuous_re.comp hQ
  intro t
  constructor
  · by_contra! h
    have ht0 : t≠0 := by intro he; rw [he,h0,Complex.zero_re] at h; exact h.false
    have hm : (0:ℝ)∈Icc (p t) (p 1) := ⟨h.le,by simp [p,h1]⟩
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show t≤1 from le_top) hp.continuousOn hm
    have hs0 : s≠0 := by intro heq; subst s; exact ht0 (le_antisymm hs.1 bot_le)
    have hs1 : s≠1 := by intro heq; subst s; simp [p,h1] at he
    have hx : Q s=0 := Complex.ext he (hreal s)
    exact hNo s hs0 hs1 0 (by simpa using hx)
  · by_contra! h
    have ht1 : t≠1 := by intro he; rw [he,h1,Complex.one_re] at h; exact h.false
    have hm : (1:ℝ)∈Icc (p 0) (p t) := ⟨by simp [p,h0],h.le⟩
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show (0:unitInterval)≤t from bot_le) hp.continuousOn hm
    have hs1 : s≠1 := by intro heq; subst s; exact ht1 (le_antisymm le_top hs.2)
    have hs0 : s≠0 := by intro heq; subst s; simp [p,h0] at he
    have hx : Q s=1 := Complex.ext he (hreal s)
    exact hNo s hs0 hs1 1 (by simpa using hx)

/-- The primitive periodic Abel arc has a relative homotopy to a
real segment, preserving integer endpoints and avoiding the
entire integer lattice in the interior. -/
theorem periodic_arc_lattice_homotopy (γ : Path (0:ℂ) 1)
    (hJordan : IsJordanCurve (range fun t : unitInterval=>Complex.exp (turnFactor*γ t)))
    (hOne : ∀ t : unitInterval,t≠0→t≠1→Complex.exp (turnFactor*γ t)≠1) :
    ∃ Γ : C(unitInterval×unitInterval,ℂ),
      (∀ t,Γ (0,t)=γ t) ∧ (∀ s,Γ (s,0)=0 ∧ Γ (s,1)=1) ∧
      (∀ s t,t≠0→t≠1→∀ j : ℤ,Γ (s,t)≠(j:ℂ)) ∧
      (∀ t,(Γ (1,t)).im=0 ∧ 0≤(Γ (1,t)).re ∧ (Γ (1,t)).re≤1) := by
  obtain ⟨H,hHnz,hInit,hEnds,hNo,hFin⟩ := exists_projected_arc_homotopy γ hJordan hOne
  obtain ⟨Γ,hΓinit,hΓEnds,hΓNo,hΓreal⟩ :=
    lift_projected_arc_homotopy γ hHnz hInit hEnds hNo hFin
  have hb := real_lattice_avoiding_path_between (Q:=fun t=>Γ (1,t)) (by fun_prop)
    (hΓEnds 1).1 (hΓEnds 1).2 hΓreal (hΓNo 1)
  exact ⟨Γ,hΓinit,hΓEnds,hΓNo,fun t=>⟨hΓreal t,hb t⟩⟩

end GeneralMultibrot.PeriodicArcLatticeHomotopy
