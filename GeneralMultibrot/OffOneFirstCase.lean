/-
Off-one near-neutral rotation forces actual first-case visibility of
each new marked postcritical point; first step of degree-d Proposition 4.1.
-/
module
public import GeneralMultibrot.OffOneCuspNormalization
public import GeneralMultibrot.UnboundedA2IdentityComplete

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real Polynomial ENNReal
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree Uniformization)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
section seq
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)}
theorem second_of_case_norm {T : CuspTheory} (N : CuspLemmas T) (hp : ∀ n, 2 ≤ p n)
    (hμn : Tendsto (fun n => ‖(B n).mult‖) 𝒰 (𝓝 1)) {K : ℝ} (hK : 1 ≤ K) (hL : ∀ n, RatioLe (B n) K)
    (h : SecondCase T 𝒰 B) : ∃ Y c₃, Second T 𝒰 B Y c₃ := by
  classical
  obtain ⟨ε, hε, Y, v, h1, h2⟩ := h
  obtain ⟨C₀, u, hC₀, -, -, h21⟩ := N.l21
  obtain ⟨C₂, h24⟩ := N.l24
  have hμ0 : ∀ᶠ n in 𝒰, (B n).mult ≠ 0 :=
    (hμn.eventually_ne (show (1 : ℝ)≠0 from one_ne_zero)).mono fun n hn=>norm_ne_zero_iff.1 hn
  have hstep : ∀ᶠ n in 𝒰, Step (B n) (Y n) (insert (v n) (Y n)) := h1.mono fun n ⟨g, _⟩ =>
    ⟨g.sub, Finset.subset_insert _ _, by rcases g.crit with h | h <;> simp [h], fun e he => by
      rcases g.inv e he with h | h <;> simp [h]⟩
  -- Step 1: the costs vanish
  have hcost : ∀ τ > 0, ∀ᶠ n in 𝒰, ∑ i, T.cost (Y n) (insert (v n) (Y n)) ((B n).b i) ≤ τ := fun τ hτ => by
    rcases h2 with h2 | ⟨h2, h3⟩
    · filter_upwards [h2, hstep] with n h4 h5
      rw [Finset.insert_eq_of_mem h4]
      refine (Finset.sum_eq_zero fun i _ => ?_).le.trans hτ.le
      rw [CuspTheory.cost, div_self (CuspTheory.R_pos (h5.two (hp n)) (h5.mem i)).ne', Real.log_one]
    · obtain ⟨a, ha0, ha1, h4⟩ := N.p32 τ hτ
      filter_upwards [h2, h3 a ha1, hstep] with n h5 h6 h7
      have h8 := h4 (Y n) (bfin (B n)) (v n) (h7.two (hp n)) h7.sub h5 fun e he t ht => by
        obtain ⟨m, -, rfl⟩ := exists_pt (B n) ((mem_bfin (B n)).1 he)
        exact h6 m t ht
      rw [bfin, Finset.sum_image fun i _ k _ hik => (B n).inj hik] at h8
      exact h8
  refine ⟨Y, min 1 ε / C₀ ^ 2 * Real.exp (-(2 * Real.log 2 + 1 + 2 * (Deg.d:ℝ) * Real.log K + 2 * C₂)), ?_, ?_, ?_, ?_⟩
  · have : 0 < min 1 ε := lt_min one_pos hε
    have : 0 < C₀ := by linarith
    positivity
  · exact h1.mono fun n h => ⟨h.1.sub, h.1.card⟩
  · filter_upwards [hμ0, hμn.eventually_le_const one_lt_two, hstep, hcost 1 one_pos, h1] with n g0 g2 g3 g4 g5 m
    exact separation N (hp n) g0 g2 hK (hL n) hC₀ (fun E e a b => ⟨(h21 E e a b).1, (h21 E e a b).2.1⟩)
      (h24 _ _ (B n) K (hp n) g0 hK (hL n)) g3 g4 hε g5.2 m
  · intro h e hh hh1 he
    obtain ⟨τ, hτ, h34⟩ := N.p34 h e hh hh1 he
    filter_upwards [hstep, hcost τ hτ, hμn.eventually (ball_mem_nhds _ hτ)] with n g1 g2 g3 m l hl hlp
    exact h34 _ _ (B n) (Y n) _ (hp n) (by rw [← Real.dist_eq]; exact g3) g1.sub g1.le g1.crit g1.inv g2 m l hl hlp

end seq

def conjP (c β δ : ℂ) (w : ℂ) : ℂ := (f c (β+δ*w)-β)/δ

lemma conjP_iter (c β : ℂ) {δ : ℂ} (hδ : δ≠0) (l : ℕ) (w : ℂ) :
    (conjP c β δ)^[l] w = ((f c)^[l] (β+δ*w)-β)/δ := by
  induction l with
  | zero =>
    simp only [iterate_zero,id_eq]
    field_simp
    ring
  | succ l ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,conjP]
    congr 2
    field_simp
    ring

lemma conjP_poly (c β : ℂ) {δ : ℂ} (hδ : δ≠0) (l : ℕ) :
    ∃ P : ℂ[X], ∀ z, (conjP c β δ)^[l] z = P.eval z := by
  obtain ⟨R,hR⟩ := exists_poly_iter c l
  refine ⟨(R.comp (Polynomial.C β+Polynomial.C δ*Polynomial.X)-Polynomial.C β)*Polynomial.C δ⁻¹,?_⟩
  intro z
  rw [conjP_iter c β hδ l]
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_comp,Polynomial.eval_C,
    Polynomial.eval_add,Polynomial.eval_X,hR,div_eq_mul_inv]

lemma conjP_diff (c β δ : ℂ) : Differentiable ℂ (conjP c β δ) := by
  unfold conjP
  simp only [f_eq]
  fun_prop

section actual

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
variable {B : ∀ n, Cycle (c n) (p n)}

open OffOneRotationArea

/-- The second case is impossible if the limiting multiplier is a
unit different from one. The actual cusp metric and actual polynomial
returns satisfy the normalized rotation-area obstruction. -/
theorem actual_off_one_not_second (hU : Uniformization)
    (hp : ∀ n,2≤p n) {ξ : ℂ} (hξ : ‖ξ‖=1) (hξ1 : ξ≠1)
    (hμ : Tendsto (fun n=>(B n).mult) 𝒰 (𝓝 ξ))
    {K : ℝ} (hK : 1≤K) (hL : ∀ n,RatioLe (B n) K)
    (hsec : SecondCase (cuspTheory hU) 𝒰 B) : False := by
  classical
  have hμnorm : Tendsto (fun n=>‖(B n).mult‖) 𝒰 (𝓝 1) := by simpa only [hξ] using hμ.norm
  obtain ⟨Y,η,H⟩ := second_of_case_norm (cuspLemmas hU) hp hμnorm hK hL hsec
  obtain ⟨Cu,cl,hCl,hBounds⟩ := OffOneRotationArea.exists_const hU
  let good := fun n=>bfin (B n)⊆Y n ∧ (Y n).card≤2*p n ∧
    ∀ m,η*sp (B n) m≤esp (Y n) (pt (B n) m)
  have hg : ∀ᶠ n in 𝒰,good n := (H.sub.and H.sep).mono fun n hn=>⟨hn.1.1,hn.1.2,hn.2⟩
  obtain ⟨n₀,hn₀⟩ := hg.exists
  let ρ := fun n : ℕ=>if good n then n else n₀
  have hρ : ∀ n,good (ρ n) := by intro n; dsimp [ρ]; split <;> assumption
  have hρid : ∀ᶠ n in 𝒰,ρ n=n := hg.mono fun n hn=>if_pos hn
  have hclosest : ∀ n,∃ (t : ZMod (p n)) (j : ℕ),
    Closest ((B n).shift t) j ∧ ell ((B n).shift t) j≠0 := fun n=>exists_closest (B n) (hp n)
  choose t j hcl hδ using hclosest
  let α := fun n=>pt (B n) (t n).val
  let δ := fun n=>ell ((B n).shift (t n)) (j n)
  have hδ0 : ∀ n,δ n≠0 := hδ
  have hpt : ∀ n m,pt ((B n).shift (t n)) m=pt (B n) ((t n).val+m) := by
    intro n m
    simp [pt,Cycle.shift,Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
  have hα : ∀ n,pt ((B n).shift (t n)) 0=α n := by simp [hpt,α]
  have hδeq : ∀ n,δ n=pt (B n) ((t n).val+j n)-α n := by intro n;change ell ((B n).shift (t n)) (j n)=_;rw [ell,hpt,hα]
  have hsp : ∀ n m,‖δ n‖≤sp (B n) m := by
    intro n m
    have hn : (pts (B n) \ {pt (B n) m}).Nonempty := by
      obtain ⟨x,hx,hne⟩ := exists_other (B:=B n) (hp n) m
      exact ⟨x,hx,hne⟩
    refine (le_infDist hn).2 ?_
    intro x hx
    rw [dist_eq_norm]
    apply (hcl n).sep
    · rw [pts,Cycle.shift_range];exact pt_mem (B n) m
    · rw [pts,Cycle.shift_range];exact hx.1
    · exact fun he=>hx.2 he.symm
  have hY2 : ∀ n,2≤(Y (ρ n)).card := fun n=>
    (show 2≤(bfin (B (ρ n))).card by rw [card_bfin];exact hp _).trans (Finset.card_le_card (hρ n).1)
  have hYmem : ∀ n m,pt (B (ρ n)) m∈Y (ρ n) :=
    fun n m=>(hρ n).1 ((mem_bfin _).2 (pt_mem _ _))
  let A := fun n (x : ℂ)=>α (ρ n)+δ (ρ n)*x
  let Z := fun n (z : ℂ)=>(z-α (ρ n))/δ (ρ n)
  have hAZ : ∀ n z,A n (Z n z)=z := by intro n z;unfold A Z;field_simp [hδ0 _];ring
  have hZA : ∀ n w,Z n (A n w)=w := by intro n w;unfold A Z;field_simp [hδ0 _];ring
  have hAinj : ∀ n,Injective (A n) := fun n x y he=>mul_left_cancel₀ (hδ0 _) (add_left_cancel he)
  let E := fun n=>A n ⁻¹' (Y (ρ n):Set ℂ)
  let b := fun n m=>Z n (pt (B (ρ n)) ((t (ρ n)).val+m))
  let Q := fun n=>conjP (c (ρ n)) (α (ρ n)) (δ (ρ n))
  let ψ := fun n m u=>Z n ((cuspTheory hU).χ (Y (ρ n)) (pt (B (ρ n)) ((t (ρ n)).val+m)) u)
  let lam := fun n w=>‖δ (ρ n)‖*UnboundedCuspTheory.lam (Y (ρ n):Set ℂ)ᶜ (A n w)
  have hconj : ∀ n l w,(Q n)^[l] w=Z n ((f (c (ρ n)))^[l] (A n w)) :=
    fun n l w=>conjP_iter _ _ (hδ0 _) l w
  have hζ : Tendsto (fun n=>(B n).mult/(‖(B n).mult‖:ℂ)) 𝒰 (𝓝 ξ) := by
    have hh := hμ.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hμnorm) (by norm_num : (1:ℂ)≠0)
    simp only [Complex.ofReal_one,div_one] at hh
    exact hh.congr (fun n=>Pi.div_apply _ _ n)
  refine OffOneRotationArea.Seq.false (𝒰:=𝒰) (ξ:=ξ) (η:=η) (Cu:=Cu) (cl:=cl)
    (p:=fun n=>p (ρ n)) (E:=E) (b:=b) (Q:=Q) (ψ:=ψ) (lam:=lam)
    GeneralMultibrot.ElementarySchottkyConsequences.schottky ?_
  refine (show OffOneRotationArea.Seq 𝒰 ξ η Cu cl (fun n=>p (ρ n)) E b Q ψ lam from
    { xi_norm := hξ
      xi_ne := hξ1
      eta_pos := H.pos
      cl_pos := fun a ha=>(hCl a ha).2
      p_pos := fun n=>by have := hp (ρ n);omega
      fin := fun n=>(Y (ρ n)).finite_toSet.preimage (hAinj n).injOn
      poly := fun n=>conjP_poly _ _ (hδ0 _) _
      Qd := fun n=>conjP_diff _ _ _
      b_zero := ?_
      b_one := ?_
      b_mem := ?_
      fix := ?_
      sep := ?_
      ne := ?_
      psi_per := ?_
      chart := ?_
      rot := ?_
      area := ?_ })
  · intro n
    simp [b,Z,α]
  · intro n
    refine ⟨j (ρ n),?_⟩
    change (pt (B (ρ n)) ((t (ρ n)).val+j (ρ n))-α (ρ n))/δ (ρ n)=1
    rw [←hδeq,div_self (hδ0 _)]
  · intro n m
    change A n (Z n _)∈Y (ρ n)
    rw [hAZ]
    exact hYmem n _
  · intro n i
    rw [hconj]
    dsimp [b]
    rw [hAZ,iter_pt,pt_add_p]
  · intro n m e he hne
    have he' : A n e∈Y (ρ n) := he
    have hn : A n e≠pt (B (ρ n)) ((t (ρ n)).val+m) := fun h=>hne (by change e=Z n _;rw [←h,hZA])
    have hsp' := mul_le_mul_of_nonneg_left (hsp (ρ n) ((t (ρ n)).val+m)) H.pos.le
    have hh := (hsp'.trans ((hρ n).2.2 ((t (ρ n)).val+m))).trans
      (UnboundedCuspTheory.spacing_le (show A n e∈(Y (ρ n):Set ℂ) from he') hn)
    have hnorm : ‖e-b n m‖=‖A n e-pt (B (ρ n)) ((t (ρ n)).val+m)‖/‖δ (ρ n)‖ := by
      change ‖e-Z n (pt (B (ρ n)) ((t (ρ n)).val+m))‖=_
      conv_lhs => rw [←hZA n e]
      unfold Z
      rw [←sub_div,sub_sub_sub_cancel_right,norm_div]
    rw [hnorm,le_div_iff₀ (norm_pos_iff.2 (hδ0 _))]
    exact hh
  · intro n i hi hip
    intro h
    have h1 : pt (B (ρ n)) ((t (ρ n)).val+i)=α (ρ n) := by
      have he := congrArg (A n) h
      change A n (Z n _) = A n 0 at he
      rw [hAZ] at he
      simpa [A] using he
    rw [←hpt,←hα] at h1
    have h2 := pt_inj _ hip (by have := hp (ρ n);omega : 0<p (ρ n)) h1
    omega
  · intro n
    funext x
    change Z n ((cuspTheory hU).χ (Y (ρ n)) (pt (B (ρ n)) ((t (ρ n)).val+p (ρ n))) x)=_
    dsimp only [ψ]
    rw [pt_add_p,add_zero]
  · intro n i
    exact OffOneRotationArea.chart_normalize hU hCl hBounds (Y (ρ n)).finite_toSet
      (nontriv (hY2 n)) (hYmem n _) (chi_chart hU (hY2 n) (hYmem n _)) (hδ0 _)
  · intro a ha ε hε
    let h := max a (1/2)
    have hh : 0<h := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_right _ _)
    have hh1 : h<1 := max_lt ha (by norm_num)
    filter_upwards [hρid,H.rot h ε hh hh1 hε,(tendsto_iff_norm_sub_tendsto_zero.1 hζ).eventually_lt_const hε]
      with n hn hrot hzeta l hl
    by_cases hl0 : l=0
    · subst l
      refine ⟨id,1,differentiableOn_id,norm_one,fun he=>False.elim ((Nat.ne_of_gt (by have := hp (ρ n);omega)) he.symm),?_⟩
      intro u hu
      exact ⟨(mem_ball_zero_iff.1 hu).trans ha,fun h=>h,by simp,by simpa using hε.le,by simpa using hε.le⟩
    · have hl' : l≤p n := by simpa [hn] using hl
      obtain ⟨Φ,ζ,hζ1,hΦ,hinj,hmap,heq,hap,hend⟩ := hrot (t n).val l (by omega) hl'
      refine ⟨Φ,ζ,hΦ.mono (ball_subset_ball (le_max_left _ _)),hζ1,fun he=>?_,?_⟩
      · rw [hend (by simpa [hn] using he)];exact hzeta.le
      · intro u hu
        have hu' : u∈ball (0:ℂ) h := ball_subset_ball (le_max_left _ _) hu
        have he := heq u hu'
        have hΦ0 : Φ 0=0 := by
          -- both physical marks and the actual return at zero agree; the
          -- punctured cusp chart omits its center.
          have he0 := heq 0 (mem_ball_self hh)
          have he0' : (cuspTheory hU).χ (Y n) (pt (B n) ((t n).val+l)) (Φ 0)=pt (B n) ((t n).val+l) := by
            have hgood : good n := by simpa [hn] using hρ n
            have h2 : 2≤(Y n).card := by simpa [hn] using hY2 n
            have hm : pt (B n) (t n).val∈Y n := hgood.1 ((mem_bfin _).2 (pt_mem _ _))
            rw [(cuspTheory hU).zero _ _ h2 hm,iter_pt] at he0
            exact he0.symm
          have hgood : good n := by simpa [hn] using hρ n
          have h2 : 2≤(Y n).card := by simpa [hn] using hY2 n
          have hm : pt (B n) ((t n).val+l)∈Y n := hgood.1 ((mem_bfin _).2 (pt_mem _ _))
          by_contra hne
          exact (cuspTheory hU).omits _ _ h2 hm _ (hmap (mem_ball_self hh)) hne (by rw [he0'];exact hm)
        refine ⟨mem_ball_zero_iff.1 (hmap hu'),fun hne h0=>hne (hinj hu' (mem_ball_self hh) (h0.trans hΦ0.symm)),?_,(le_add_of_nonneg_right (norm_nonneg _)).trans (hap u hu'),(le_add_of_nonneg_left (norm_nonneg _)).trans (hap u hu')⟩
        rw [hconj]
        dsimp only [ψ]
        rw [hAZ,hn,add_zero,he]
  · intro n
    rw [show (∫⁻ z in (E n)ᶜ,ENNReal.ofReal (lam n z^2)) =
        ENNReal.ofReal (2*π*((Y (ρ n)).card-1)) from
      area_normalize hU (Y (ρ n)) (nontriv (hY2 n)) (hδ0 _)]
    apply ENNReal.ofReal_le_ofReal
    have hcard : ((Y (ρ n)).card:ℝ)≤2*p (ρ n) := by exact_mod_cast (hρ n).2.1
    nlinarith [Real.pi_pos]

/-- Actual general-degree first-case visibility at all off-one
unit-multiplier limits. -/
theorem actual_off_one_firstCase (hU : Uniformization)
    (h𝒰 : (𝒰 : Filter ℕ)≤atTop) (hp : ∀ n,2≤p n)
    {ξ : ℂ} (hξ : ‖ξ‖=1) (hξ1 : ξ≠1)
    (hμ : Tendsto (fun n=>(B n).mult) 𝒰 (𝓝 ξ))
    {K : ℝ} (hK : 1≤K) (hL : ∀ n,RatioLe (B n) K) :
    FirstCase (cuspTheory hU) 𝒰 B :=
  (first_or_second (cuspTheory hU) h𝒰 B).resolve_right
    (actual_off_one_not_second hU hp hξ hξ1 hμ hK hL)

end actual

end GeneralMultibrot.UnboundedA2
