/-
Complete bounded-ratio off-one stationary contradiction, degree d.
All data are actual cycles; the finite critical prefix separation,
actual inverse branches and actual normalized differential masses
supply the global impossible inverse, without any postulated
critical orbit scale system.
-/
module
public import GeneralMultibrot.OffOneBlowExtraction

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
open scoped BigOperators Real
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.Levin
open UnboundedNearNeutralExtraction UnboundedNearNeutralNormalizedChain
variable [Deg : CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

/-- The actual residue bound at an arbitrary phase follows from the
second derivative estimate on its genuine transport disk. -/
theorem off_one_coefficient_bound {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
    (hp : 2≤p) {ρ C ε : ℝ} (hρ : 0<ρ) (hε : 0<ε) (hP : P51 B ρ C)
    (hlo : (1/2:ℝ)≤‖B.mult‖) (haway : ε≤‖1-B.mult‖) (i : ZMod p) :
    ‖B.a i‖*B.sp i≤16/(3*ρ^2*ε) := by
  have hs : 0<B.sp i := B.sp_pos hp i
  have hMap := (hP i p (by omega) le_rfl).1.2.1
  simp only [CharP.cast_eq_zero,add_zero] at hMap
  have hB : ∀ w∈ball (B.b i) (ρ*B.sp i),‖(f c)^[p] w-B.b i‖≤B.sp i/3 :=
    fun w hw=>(mem_ball_iff_norm.1 (hMap hw)).le
  have h2 := OffOneInverseLimitTools.second_deriv_le
    (mul_pos hρ hs) ((diff_iter (c:=c) p).differentiableOn) hB
  have hμ0 : 0<‖B.mult‖ := by linarith
  have hω0 : 0<‖1-B.mult‖ := hε.trans_le haway
  unfold Cycle.a
  rw [(B.hasDerivAt_return i).deriv,norm_div,norm_div]
  have hh : ‖deriv (deriv (f c)^[p]) (B.b i)‖ * B.sp i ≤ 8/(3*ρ^2) := by
    have he := mul_le_mul_of_nonneg_left h2 hs.le
    rw [mul_div_assoc] at he
    convert he using 1
    · ring
    · field_simp
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [div_le_iff₀ hω0,div_le_iff₀ hμ0]
  refine hh.trans ?_
  calc _ = (16/(3*ρ^2*ε))*ε*(1/2:ℝ) := by field_simp;norm_num
    _≤_ := by gcongr

/-- No stationary sequence with a fixed finite minimum modulus ratio
and an off-one neutral limit can exist. The cycle is labeled at a
closest pair here; a phase shift supplies this labeling generally. -/
theorem no_off_one_stationary_bounded_closest
    {c : ℕ→ℂ} {p : ℕ→ℕ} [∀ n,NeZero (p n)]
    (B : ∀ n,Cycle (c n) (p n)) (j : ℕ→ℕ)
    (hp : ∀ n,2≤p n) (hcl : ∀ n,Closest (B n) (j n))
    (hj : ∀ n,ell (B n) (j n)≠0)
    {K ε : ℝ} (hK : 1≤K) (hL : ∀ n,RatioLe (B n) K) (hε : 0<ε)
    (hlo : ∀ n,(1/2:ℝ)≤‖(B n).mult‖) (hup : ∀ n,‖(B n).mult‖≤2)
    (haway : ∀ n,ε≤‖1-(B n).mult‖)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ)≤atTop)
    {ξ : ℂ} (hξ : ‖ξ‖=1) (hξ1 : ξ≠1)
    (hμ : Tendsto (fun n=>(B n).mult) 𝒰 (𝓝 ξ))
    (hstat : ∀ n,(B n).Stationary) : False := by
  classical
  have hμ' := hμ
  have hμn : Tendsto (fun n=>‖(B n).mult‖) 𝒰 (𝓝 1) := by simpa only [hξ] using hμ'.norm
  have hm0 : ∀ n,(B n).mult≠0 := fun n=>norm_ne_zero_iff.1 (by linarith [hlo n])
  have hm1 : ∀ n,(B n).mult≠1 := fun n he=>by
    have hh := haway n
    rw [he,sub_self,norm_zero] at hh
    linarith
  let α := fun n=>ell (B n) (j n)
  let γ := fun n=>(B n).b 0
  have hα : ∀ n,α n≠0 := hj
  have hαpos : ∀ n,0<‖α n‖ := fun n=>norm_pos_iff.2 (hα n)
  have hαk : ∀ n,‖α n‖=(B n).sp 0 := by
    intro n
    rw [Cycle.sp_val]
    simpa only [ZMod.val_zero] using ((hcl n).sp_zero (hp n) (hj n)).symm
  have hsp : ∀ n m,‖α n‖≤sp (B n) m := by
    intro n m
    obtain ⟨w,hw,hwm⟩ := exists_other (B:=B n) (hp n) m
    refine (le_infDist (show (pts (B n) \ {pt (B n) m}).Nonempty from ⟨w,hw,hwm⟩)).2 fun z hz=>?_
    rw [dist_comm,dist_eq_norm]
    exact (hcl n).sep hz.1 (pt_mem _ _) hz.2
  let A := fun n=>Classical.choice (hstat n)
  have hz : ∀ n,ExactPeriodicPoint Deg.d (c n) (γ n) (p n) := fun n=>(B n).exact_at_zero
  have hactual : ∀ n,cycleMultiplier Deg.d (c n) (γ n) (p n)=(B n).mult := fun n=>(B n).actual_mult
  have hnm0 : ∀ n,cycleMultiplier Deg.d (c n) (γ n) (p n)≠0 := fun n=>by rw [hactual];exact hm0 n
  have hnormμ : Tendsto (fun n=>‖cycleMultiplier Deg.d (c n) (γ n) (p n)‖) 𝒰 (𝓝 1) :=
    hμn.congr fun n=>congrArg norm (hactual n).symm
  obtain ⟨ρ,C,hρ,hC,h51⟩ := actual_P51 hK
  have hP : ∀ n,P51 (B n) ρ C := fun n=>h51 _ _ _ (hp n) (hm0 n) (hup n) (hL n)
  let M := 16/(3*ρ^2*ε)
  have hM : 0≤M := by positivity
  let e := fun n=>normalizedPoles Deg.d (p n) (c n) (γ n) (α n)
  let a := fun n=>normalizedResidues Deg.d (p n) (c n) (γ n) (A n).initialCoeff (α n) 1
  let i₀ := fun n=>(⟨0,by have := hp n;omega⟩:Fin (p n))
  have he0 : ∀ n,e n (i₀ n)=0 := by intro n;simp [e,i₀,normalizedPoles,γ]
  have hCoeff : ∀ n i,‖a n i‖≤M := by
    intro n i
    change ‖1*(α n*poleCoeff Deg.d (c n) (γ n) (A n).initialCoeff i)‖≤M
    rw [one_mul,(B n).actual_coeff (hm0 n) (hm1 n) (A n) i,norm_mul,mul_comm]
    have h := off_one_coefficient_bound (B n) (hp n) hρ hε (hP n) (hlo n) (haway n) (i.val:ZMod (p n))
    have hs : ‖α n‖≤(B n).sp (i.val:ZMod (p n)) := by
      change ‖α n‖ ≤ infDist ((B n).b (i.val:ZMod (p n))) (pts (B n) \ {((B n).b (i.val:ZMod (p n)))})
      exact hsp n i.val
    exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans h
  have hEdiff : ∀ n i i',i≠i'→1≤‖e n i-e n i'‖ := by
    intro n i i' hne
    change 1≤‖(orbitPoint Deg.d (c n) (γ n) i-γ n)/α n-
      (orbitPoint Deg.d (c n) (γ n) i'-γ n)/α n‖
    rw [←sub_div,sub_sub_sub_cancel_right,norm_div,one_le_div (hαpos n)]
    rw [(B n).actual_orbit,(B n).actual_orbit]
    exact (hcl n) _ _ fun h=>hne (Fin.ext (by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt i'.isLt] at h
      exact h))
  have hU := GeneralMultibrot.UnboundedPuncturedArea.actual_Uniformization
  have hfirst := actual_off_one_firstCase hU h𝒰 hp hξ hξ1 hμ' hK hL
  obtain ⟨h,d,hh,hd,hsep⟩ := first_case_critical_separation (cuspLemmas hU)
    GeneralMultibrot.ElementarySchottkyConsequences.schottky hp hμn hK hL hfirst
  let σ := min 1 (min h d)
  have hσ : 0<σ := lt_min one_pos (lt_min hh hd)
  let cNorm := fun n l=>(crit (c n) l-γ n)/α n
  let Y := fun n=>range (e n) ∪ cNorm n '' (Finset.Icc 1 (p n):Set ℕ)
  have hYY : ∀ᶠ n in 𝒰,∀ x∈Y n,∀ y∈Y n,x≠y→σ≤‖x-y‖ := by
    filter_upwards [hsep] with n hn x hx y hy hne
    have hcross : ∀ i : Fin (p n),∀ l,1≤l→l≤p n→σ≤‖cNorm n l-e n i‖ := by
      intro i l hl hlp
      change σ≤‖(crit (c n) l-γ n)/α n-
        (orbitPoint Deg.d (c n) (γ n) i-γ n)/α n‖
      rw [←sub_div,sub_sub_sub_cancel_right,norm_div,le_div_iff₀ (hαpos n)]
      rw [(B n).actual_orbit]
      exact ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hsp n i.val) hh.le)).trans (hn.1 l hl hlp i.val)
    rcases hx with hx|hx
    · obtain ⟨i,rfl⟩ := hx
      rcases hy with hy|hy
      · obtain ⟨i',rfl⟩ := hy
        exact (min_le_left _ _).trans (hEdiff n i i' fun he=>hne (congrArg (e n) he))
      · obtain ⟨l,hl,rfl⟩ := hy
        rw [norm_sub_rev]
        exact hcross i l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
    · obtain ⟨l,hl,rfl⟩ := hx
      rcases hy with hy|hy
      · obtain ⟨i,rfl⟩ := hy
        exact hcross i l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2
      · obtain ⟨m,hm,rfl⟩ := hy
        have hl' := Finset.mem_Icc.1 hl
        have hm' := Finset.mem_Icc.1 hm
        have hsep' : ∀ l m,1≤m→m≤p n→l<m→σ≤‖cNorm n m-cNorm n l‖ := by
          intro l m hm1 hm2 hlm
          obtain ⟨v,hv⟩ := hn.2 m hm1 hm2 l hlm
          change σ≤‖(crit (c n) m-γ n)/α n-(crit (c n) l-γ n)/α n‖
          rw [←sub_div,sub_sub_sub_cancel_right,norm_div,le_div_iff₀ (hαpos n)]
          exact ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (hsp n v) hd.le)).trans hv
        rcases lt_trichotomy l m with he|he|he
        · rw [norm_sub_rev];exact hsep' l m hm'.1 hm'.2 he
        · exact (hne (congrArg (cNorm n) he)).elim
        · exact hsep' m l hl'.1 hl'.2 he
  obtain ⟨E,hE,hEloc⟩ := ultra_locConv (𝒰:=𝒰) Y
  have hEseparate := hEloc.sep_eventually hYY
  have hEdisc := separated_discrete hσ hEseparate
  obtain ⟨P,hPc,hPloc⟩ := ultra_locConv (𝒰:=𝒰) (fun n=>range (e n))
  have hPsep := hPloc.sep fun n x hx y hy hne=>by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨i',rfl⟩ := hy
    exact hEdiff n i i' (fun he=>hne (congrArg (e n) he))
  have hPsub : P⊆E := by
    intro x hx
    obtain ⟨z,hz,ht⟩ := hPloc.exists_tendsto (fun n=>finite_range _) (fun n=>range_nonempty (e n)) hx
    exact hEloc.mem hE (Eventually.of_forall fun n=>Or.inl (hz n)) ht
  have hP0 : (0:ℂ)∈P := hPloc.zero_mem hPc fun n=>⟨i₀ n,he0 n⟩
  obtain ⟨N,q,L⟩ := exists_plim (𝒰:=𝒰) (e:=e) (w:=fun _=>1) (a:=a) (S:=P)
    (by norm_num : (0:ℝ)<1) hM i₀ he0 hEdiff (fun _=>by norm_num) hCoeff hPc hPsep hPloc
  have hmero := L.meromorphic_everywhere (by norm_num : (0:ℝ)<1) hPc hPloc i₀
  have hdiff : DifferentiableOn ℂ q Eᶜ := L.diff.mono (compl_subset_compl.2 hPsub)
  obtain ⟨g,hg,hgQ,hgne⟩ := L.germ (by norm_num : (0:ℝ)<1) i₀ he0 hP0 hPsep
    ⟨1,by norm_num,Eventually.of_forall fun n=>Or.inl (by norm_num)⟩
  have hne : ∃ x∉E,q x≠0 := by
    by_contra! H
    have hq0 : ∀ᶠ x in 𝓝[≠] (0:ℂ),g x=0 := by
      filter_upwards [hgQ, OffOneInverseLimitTools.ev_notMem hE hEdisc 0] with x hx hxE
      rw [hx,H x hxE,mul_zero]
    have hg0 : g 0=0 := tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hq0.mono fun x hx=>hx.symm))
    apply hgne
    rw [eventually_nhdsWithin_iff] at hq0
    filter_upwards [hq0] with x hx
    by_cases he : x=0
    · simpa [he] using hg0
    · exact hx he
  have hfree : ∀ x r,closedBall x r⊆Eᶜ→∀ᶠ n in 𝒰,∀ z∈closedBall x r,
      (∀ i,(α n)*z+γ n≠(B n).b i) ∧ ∀ l,1≤l→l≤p n→α n*z+γ n≠crit (c n) l := by
    intro x r hsub
    filter_upwards [hEloc.eventually_avoid_closedBall hE hsub] with n hn z hz
    constructor
    · intro i he
      apply hn z hz
      left
      refine ⟨⟨i.val,ZMod.val_lt i⟩,?_⟩
      change (orbitPoint Deg.d (c n) (γ n) i.val-γ n)/α n=z
      rw [(B n).actual_orbit,ZMod.natCast_zmod_val,←he]
      field_simp [hα n]
      exact add_sub_cancel_right _ _
    · intro l hl1 hlp he
      apply hn z hz
      right
      refine ⟨l,Finset.mem_Icc.2 ⟨hl1,hlp⟩,?_⟩
      change (crit (c n) l-γ n)/α n=z
      rw [←he]
      field_simp [hα n]
      exact add_sub_cancel_right _ _
  let S : OffOneBlow := {
    𝒰 := 𝒰
    le := h𝒰
    c := c
    p := p
    B := B
    two_le := hp
    k := fun _=>0
    α := α
    γ := γ
    hα := hα
    hγ := fun _=>rfl
    hαk := hαk
    hz := hz
    hm0 := hnm0
    normμ := hnormμ
    A := A
    E := E
    closed := hE
    disc := hEdisc
    free := hfree
    N := N
    one_le := L.one_le
    q := q
    mero := hmero
    diffQ := hdiff
    ne0 := hne
    conv := L.conv.mono (compl_subset_compl.2 hPsub) }
  have hI' : ∀ᶠ n in 𝒰,∃ I,BD (B n) 0 (α n) (γ n) C 0 (min ρ (min h 1)) I ∧ I 0=0 := by
    filter_upwards [hsep] with n hn
    apply initial_branch (B n) (hp n) hρ hC hh (hP n) 0 _ (hαk n)
    intro l hl hlp
    simpa only [Cycle.sp_val,ZMod.val_zero,pt,Nat.cast_zero,crit] using hn.1 l hl hlp 0
  obtain ⟨I,hI⟩ := hI'.choice
  exact OffOneBlow.actual_global_inverse_absurd S (fun _=>rfl) hαk
    (fun n=>⟨(j n:ZMod (p n)),by change ell (B n) (j n)+γ n=_;simp [ell,γ,pt,S]⟩)
    hξ hξ1 hμ' (by positivity : 0<min ρ (min h 1)) hg hgQ hgne hI

end GeneralMultibrot.UnboundedA2
