/-
Private GeneralMultibrot research development.
Actual arbitrary-degree stationary contradiction and near-neutral
multiplier noncriticality, with verified A.2 and A.3 and true
minimum/second-minimum cusp transport. Named cycle selection
uses Kurik MLC/PropositionA3.lean closing assembly (Apache-2.0,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296).
-/
module
public import GeneralMultibrot.UnboundedA3Contradiction
public import GeneralMultibrot.UnboundedA3Setup
public import GeneralMultibrot.UnboundedA2IdentityComplete

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.Levin
open GeneralMultibrot.UnboundedCuspOrbitGeometry (MinPair)
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]

section AssemblyOne
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
lemma exists_closest (hp : 2 ≤ p) : ∃ (t : ZMod p) (j : ℕ), Closest (B.shift t) j ∧ ell (B.shift t) j ≠ 0 := by
  have hne : (Finset.univ.filter fun u : ZMod p × ZMod p => u.1 ≠ u.2).Nonempty := by
    refine ⟨((0 : ℕ), (1 : ℕ)), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩⟩
    have h1 : ((0 : ℕ) : ZMod p) = (1 : ℕ) := h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun u : ZMod p × ZMod p => ‖B.b u.1 - B.b u.2‖) hne
  have hu : u.1 ≠ u.2 := (Finset.mem_filter.1 hu).2
  have hell : ell (B.shift u.2) (u.1 - u.2).val = B.b u.1 - B.b u.2 := by
    simp [ell, pt, Cycle.shift]
  refine ⟨u.2, (u.1 - u.2).val, fun i k hik => ?_, ?_⟩
  · rw [hell]
    exact hmin (i + u.2, k + u.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hik (add_right_cancel h)⟩)
  · rw [hell]; exact sub_ne_zero.2 fun h => hu (B.inj h)

lemma mult_bounds (h : ‖B.mult - 1‖ ≤ 1 / 2) : 1 / 2 ≤ ‖B.mult‖ ∧ ‖B.mult‖ ≤ 2 ∧ B.mult ≠ 0 := by
  have h1 := norm_sub_norm_le (1 : ℂ) B.mult
  have h2 := norm_sub_norm_le B.mult 1
  rw [norm_one, norm_sub_rev] at h1; rw [norm_one] at h2
  refine ⟨by linarith, by linarith, fun h0 => ?_⟩
  rw [h0, zero_sub, norm_neg, norm_one] at h; linarith


end AssemblyOne
lemma tendsto_of_lt {μ : ℕ → ℂ} (h : ∀ n : ℕ, ‖μ n - 1‖ < 1 / ((n : ℝ) + 2)) : Tendsto μ atTop (𝓝 1) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    push_cast; ring
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => (h n).le) hε)

lemma one_div_le_half (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le <;> linarith [Nat.cast_nonneg (α := ℝ) n]


/-- A stationary invariant differential on a one-point cycle would
have both zero simple residue and moment -1, impossible. -/
theorem stationary_two_le {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (h : B.Stationary) : 2≤p := by
  by_contra! hh
  have hp : p=1 := by have := NeZero.one_le (n:=p);omega
  subst p
  obtain ⟨A⟩ := h
  have hres := A.residueSum
  have hmom := A.momentSum
  rw [Finset.sum_range_one,poleCoeff] at hres
  rw [Finset.sum_range_one,poleCoeff,hres,mul_zero] at hmom
  norm_num at hmom

/-- The verified near-one large-isolation obstruction gives a
bounded ratio for every stationary named cycle, after temporary
relabelling to its minimum modulus mark. -/
theorem actual_stationary_ratio_named :
    ∃ K≥1,∃ η>0,∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
      B.mult≠0→B.mult≠1→‖B.mult-1‖<η→B.Stationary→RatioLe B K := by
  obtain ⟨K,hK,η,hη,hbound⟩ := UnboundedActualCuspTransport.actual_stationary_ratio_bound
    GeneralMultibrot.UnboundedPuncturedArea.actual_Uniformization Deg.hd
  refine ⟨K,hK,η,hη,?_⟩
  intro c p _ B h0 h1 hc hstat
  have hp := stationary_two_le B hstat
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod p))
    (fun t=>‖B.b t‖) ⟨0,Finset.mem_univ _⟩
  let B' := B.shift t
  have hEq : B'.mult=B.mult := B.shift_mult t
  have h0' : B'.mult≠0 := by rwa [hEq]
  have h1' : B'.mult≠1 := by rwa [hEq]
  have hstat' := B.shiftStationary hstat t
  have hmin' : ∀ i : ZMod p,‖B'.b 0‖≤‖B'.b i‖ := fun i=>by
    change ‖B.b (0+t)‖≤‖B.b (i+t)‖
    rw [zero_add];exact hmin _ (Finset.mem_univ _)
  obtain ⟨j,hj,hjmin⟩ := Finset.exists_min_image (Finset.Ico 1 p) (fun j : ℕ=>‖B'.b (j:ZMod p)‖)
    ⟨1,by rw [Finset.mem_Ico];omega⟩
  rw [Finset.mem_Ico] at hj
  let R := ‖B'.b (j:ZMod p)‖
  have hR : MinPair Deg.d p c (B'.b 0) R :=
    ⟨B'.b_ne h0' _,fun i hi=>by rw [B'.actual_orbit];exact hmin' _,
      fun i hi hi0=>by rw [B'.actual_orbit];exact hjmin i (Finset.mem_Ico.2 ⟨hi0,hi⟩),
      ⟨j,hj.2,hj.1,by rw [B'.actual_orbit]⟩⟩
  have hRatio := hbound p c (B'.b 0) R B'.exact_at_zero hp hR
    (by rwa [B'.actual_mult,hEq]) (by rwa [B'.actual_mult,hEq]) hstat'
  have hB' : RatioLe B' K := by
    refine ⟨0,(j:ZMod p),fun h=>?_,hmin',hRatio.le⟩
    have hh : ((0:ℕ):ZMod p)=(j:ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff',Nat.zero_mod,Nat.mod_eq_of_lt hj.2] at hh
    omega
  obtain ⟨i,k,hik,hmin,hk⟩ := hB'
  refine ⟨i+t,k+t,fun he=>hik (add_right_cancel he),?_,hk⟩
  intro m
  have hh := hmin (m-t)
  change ‖B.b (i+t)‖≤‖B.b (m-t+t)‖ at hh
  rwa [sub_add_cancel] at hh

/-- There is no sequence of genuine stationary bounded-ratio
cycles approaching multiplier one. The fixed-disk identity is
the actual closest-phase extraction; both A.2 global cases and
the full stationary A.3 contour contradiction are checked. -/
theorem stationary_no_sequence
    {c : ℕ→ℂ} {p : ℕ→ℕ} [∀ n,NeZero (p n)]
    (B : ∀ n,Cycle (c n) (p n)) (j : ℕ→ℕ)
    (hp : ∀ n,2≤p n) (hcl : ∀ n,Closest (B n) (j n)) (hj : ∀ n,ell (B n) (j n)≠0)
    (h0 : ∀ n,(B n).mult≠0) (h1 : ∀ n,(B n).mult≠1)
    (hup : ∀ n,‖(B n).mult‖≤2)
    (hμ : Tendsto (fun n=>(B n).mult) atTop (𝓝 1))
    (hstat : ∀ n,(B n).Stationary) {K : ℝ} (hK : 1≤K) (hL : ∀ n,RatioLe (B n) K) : False := by
  obtain ⟨ρ,C,hρ,hρ3,hC,hT⟩ := actual_cuspLemmas.l25 K hK
  have htr : ∀ n,Transport (B n) ρ C := fun n=> hT _ _ (B n) (hp n) (h0 n) (hup n) (hL n)
  have hG := named_fixed_identity B j hp hcl hj h0 hμ hstat hρ hρ3 hC htr
  obtain ⟨hId,_,φ,hφ,S,η,hC'⟩ := actual_lemma_A_2 hp hμ hL hj hcl hG
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ)≤atTop := by rw [←Nat.cofinite_eq_atTop];exact hyperfilter_le_cofinite
  have hφ' := hφ.tendsto_atTop.mono_left h𝒰
  have hgood : ∀ L ε : ℝ,0<ε→∀ᶠ n in atTop,Good (B (φ n)) (j (φ n)) L ε := fun L ε hε=>
    hφ.tendsto_atTop.eventually (eventually_good (Eventually.of_forall fun n=>⟨h0 n,hj n⟩) hId L hε)
  have hLim : Lim atTop (fun n=>B (φ n)) (fun n=>j (φ n)) S :=
    ⟨hgood,fun n=>hcl _,hC'.closed,fun R ε hε=>(hC'.conv R ε hε).mono fun n hh=>hh 0 (Nat.pos_of_ne_zero (NeZero.ne _))⟩
  have hStat : Stat 𝒰 (fun n=>B (φ n)) (fun n=>j (φ n)) S (etaOf S) (C*(1+32*C^2/ρ)) :=
    { two := fun n=>hp _
      m0 := fun n=>h0 _
      m1 := fun n=>h1 _
      stat := fun n=>hstat _
      ell_ne := fun n=>hj _
      closest := fun n=>hcl _
      lim := hμ.comp hφ'
      good := fun L ε hε=>h𝒰 (hgood L ε hε)
      partC := partC (hLim.mono h𝒰)
      C_nonneg := by positivity
      coef := fun n i=>named_coef_bound _ (hp _) (hcl _) (hj _) (h0 _) (h1 _) (hstat _) hρ hρ3 hC (htr _) i }
  exact hStat.false

theorem actual_uniform_stationary_noncritical_named :
    ∃ η : ℝ,0<η ∧ η<1/2 ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),
      B.mult≠1→‖B.mult-1‖<η→¬ B.Stationary := by
  by_contra! H
  obtain ⟨K,hK,η₁,hη₁,hratio⟩ := actual_stationary_ratio_named
  have hseq : ∀ n : ℕ,∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B : Cycle c p) (j : ℕ),
      ‖B.mult-1‖<1/((n:ℝ)+2) ∧ B.mult≠1 ∧ B.Stationary ∧ 2≤p ∧
      RatioLe B K ∧ Closest B j ∧ ell B j≠0 := by
    intro n
    have hε : 0<min (1/((n:ℝ)+3)) η₁ := lt_min (by positivity) hη₁
    obtain ⟨c,p,hp,B,h1,hclose,hstat⟩ := H _ hε ((min_le_left _ _).trans_lt (by
      rw [div_lt_iff₀ (by positivity)];nlinarith [Nat.cast_nonneg (α:=ℝ) n]))
    have hp2 := stationary_two_le B hstat
    have hclose' : ‖B.mult-1‖<1/((n:ℝ)+2) := hclose.trans_le ((min_le_left _ _).trans (by
      gcongr <;> norm_num))
    have h0 := (mult_bounds B (hclose'.le.trans (by rw [div_le_iff₀ (by positivity)];nlinarith [Nat.cast_nonneg (α:=ℝ) n]))).2.2
    have hR := hratio c p B h0 h1 (hclose.trans_le (min_le_right _ _)) hstat
    obtain ⟨t,j,hcl,hj⟩ := exists_closest B hp2
    exact ⟨c,p,hp,B.shift t,j,by rwa [B.shift_mult],by rwa [B.shift_mult],
      B.shiftStationary hstat t,hp2,B.shiftRatio hR t,hcl,hj⟩
  choose c p hp B j h1 h2 h3 hp2 hL hcl hj using hseq
  have hhalf : ∀ n,‖(B n).mult-1‖≤1/2 := fun n=>(h1 n).le.trans (by
    rw [div_le_iff₀ (by positivity)];nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  have hb := fun n=>mult_bounds (B n) (hhalf n)
  exact stationary_no_sequence B j hp2 hcl hj (fun n=>(hb n).2.2) h2 (fun n=>(hb n).2.1)
    (tendsto_of_lt h1) h3 hK hL

omit Deg in
/-- Actual all-degree near-one nonstationarity of exact periodic
orbits, with no hypotheses beyond the genuine invariant data. -/
theorem actual_uniform_near_one_nonstationary {d : ℕ} (hd : 2≤d) :
    ∃ η : ℝ,0<η ∧ η<1/2 ∧ ∀ (p : ℕ) (c z : ℂ),ExactPeriodicPoint d c z p→
      cycleMultiplier d c z p≠1→‖cycleMultiplier d c z p-1‖<η→
        ¬Nonempty (InvariantCycleData d p c z) := by
  letI : CuspDegree := ⟨d,hd⟩
  obtain ⟨η,hη,hη1,h⟩ := actual_uniform_stationary_noncritical_named
  refine ⟨η,hη,hη1,?_⟩
  intro p c z hp hμ hclose hstat
  letI : NeZero p := ⟨hp.1.ne'⟩
  let B := Cycle.ofExact hp
  have h0 : B.b 0=z := Cycle.ofExact_zero hp
  have hm : B.mult=cycleMultiplier d c z p := by rw [←B.actual_mult,h0];rfl
  exact h c p B (by rwa [hm]) (by rwa [hm]) (by rwa [Cycle.Stationary,h0])

omit Deg in
theorem actual_uniform_near_one_branch_deriv {d : ℕ} (hd : 2≤d) :
    ∃ η : ℝ,0<η ∧ η<1/2 ∧ ∀ (p : ℕ) (c z : ℂ),ExactPeriodicPoint d c z p→
      cycleMultiplier d c z p≠1→‖cycleMultiplier d c z p-1‖<η→
      ∀ γ : ℂ→ℂ,γ c=z→AnalyticAt ℂ γ c→
        (∀ᶠ t in 𝓝 c,orbitPoint d t (γ t) p=γ t)→
        deriv (fun t=>cycleMultiplier d t (γ t) p) c≠0 := by
  obtain ⟨η,hη,hη1,h⟩ := actual_uniform_near_one_nonstationary hd
  refine ⟨η,hη,hη1,?_⟩
  intro p c z hp hμ hclose γ hγ0 hγ hfix hder
  have hm0 : cycleMultiplier d c z p≠0 := by
    intro h0
    rw [h0,zero_sub,norm_neg,norm_one] at hclose
    linarith
  obtain ⟨A⟩ := exists_invariantCycleData_of_periodic_branch_deriv_zero hd hp hγ0 hγ hfix hm0 hμ hder
  exact h p c z hp hμ hclose ⟨A⟩

end GeneralMultibrot.UnboundedA2
