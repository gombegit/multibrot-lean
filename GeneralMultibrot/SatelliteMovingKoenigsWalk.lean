/- SPDX-License-Identifier: Apache-2.0
Construct the genuine moving inverse-access path with zero-parameter
initial segment exactly on the verified Koenigs ray. This prevents
silently assuming continuity of the root conformal chart at its boundary. -/
module
public import GeneralMultibrot.SatelliteMovingAccessWalk
public import GeneralMultibrot.SatelliteRootAccessNonfixed

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open scoped Classical
open GeneralMultibrot.SatelliteMovingRealInverse GeneralMultibrot.SatelliteMovingAccessWalk
open GeneralMultibrot.SatelliteTwoCoords
namespace GeneralMultibrot.SatelliteMovingKoenigsWalk
noncomputable section
set_option maxHeartbeats 2500000

/-- Correct the initial segment at the moving endpoint, preserving the
actual root Koenigs segment when `s=0`. Every subsequent inverse image
at `s=0` then lies on the *same* actual access, with positive real ray
parameter tending to zero. -/
theorem actual_koenigs_walk {P h : ℝ→ℂ→ℂ} {v : ℂ} {M r δ : ℝ}
    (W : Inv P h v M r δ) {χ : ℂ→ℂ} (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0=0)
    {D ρ : ℝ} (hD : 1<D) (hρ : 0<ρ)
    (hAccess : ∀ t∈Ioo (0:ℝ) ρ,v+χ ((t:ℂ)*Complex.I)∈Hp)
    (hRec : ∀ t∈Ioo (0:ℝ) ρ,P 0 (v+χ (((t/D:ℝ):ℂ)*Complex.I))=v+χ ((t:ℂ)*Complex.I)) :
    ∃ δ'>0,δ'≤δ ∧ ∃ u : ℂ,∃ B : ℝ→ℝ→ℂ,∃ θ : ℝ→ℝ,
      Segment h v u r δ' B ∧
      (∀ τ≥0,walk h B 0 τ=v+χ (((θ τ:ℝ):ℂ)*Complex.I)) ∧
      Tendsto θ atTop (𝓝[Ioo (0:ℝ) ρ] 0) := by
  let Γ : ℝ→ℂ := fun t => v+χ ((t:ℂ)*Complex.I)
  have h00 : (0:ℝ)∈Ioo (-δ) δ := ⟨by linarith [W.δ_pos],W.δ_pos⟩
  have hD0 : 0<D := by linarith
  have hSmall : ∀ᶠ z:ℂ in 𝓝 0,AnalyticAt ℂ χ z ∧ χ z∈ball 0 (r/2) := by
    have h := hχ.continuousAt.tendsto
    rw [hχ0] at h
    exact hχ.eventually_analyticAt.and (h.eventually (ball_mem_nhds _ (half_pos W.r_pos)))
  obtain ⟨η,hη,hηB⟩ := Metric.mem_nhds_iff.mp hSmall
  let R := min η ρ/2
  have hR : 0<R := by dsimp [R];positivity
  have hRη : R<η := by dsimp [R];linarith [min_le_left η ρ]
  have hRρ : R<ρ := by dsimp [R];linarith [min_le_right η ρ]
  have hχmem (t : ℝ) (ht : t∈Icc 0 R) : (t:ℂ)*Complex.I∈ball (0:ℂ) η := by
    rw [mem_ball_zero_iff,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hRη
  have hΓsmall (t : ℝ) (ht : t∈Icc 0 R) : Γ t∈ball v (r/2) := by
    have h := (hηB (hχmem t ht)).2
    rw [mem_ball_zero_iff] at h
    simpa [Γ,mem_ball_iff_norm] using h
  have hΓball (t : ℝ) (ht : t∈Icc 0 R) : Γ t∈closedBall v r :=
    ball_subset_closedBall (ball_subset_ball (by linarith [W.r_pos]) (hΓsmall t ht))
  have hΓcont : ContinuousOn Γ (Icc (0:ℝ) R) := by
    intro t ht
    have h := ((hηB (hχmem t ht)).1.continuousAt).comp (f:=fun t:ℝ => (t:ℂ)*Complex.I) (by fun_prop)
    exact (h.const_add v).continuousWithinAt
  have hInv (t : ℝ) (ht : t∈Ioc (0:ℝ) R) : h 0 (Γ t)=Γ (t/D) := by
    have htb : Γ t∈closedBall v r := hΓball t ⟨ht.1.le,ht.2⟩
    have htd : t/D∈Icc (0:ℝ) R := ⟨(div_pos ht.1 hD0).le,(div_lt_self ht.1 hD).le.trans ht.2⟩
    have htdb := hΓball _ htd
    have he := W.expand h00 (W.maps 0 h00 htb) htdb
    rw [W.inv 0 h00 _ htb,show P 0 (Γ (t/D))=Γ t from hRec t ⟨ht.1,ht.2.trans_lt hRρ⟩,sub_self,norm_zero] at he
    have hn := norm_nonneg (h 0 (Γ t)-Γ (t/D))
    have h0 : ‖h 0 (Γ t)-Γ (t/D)‖=0 := by nlinarith [W.M_gt]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let τ₀ : ℝ→ℝ := fun t => (1-t)*R+t*(R/D)
  have hτ₀ (t : ℝ) (ht : t∈Icc 0 1) : τ₀ t∈Ioc (0:ℝ) R := by
    dsimp [τ₀]
    have hRD : 0<R/D := div_pos hR hD0
    have hRDb : R/D≤R := (div_lt_self hR hD).le
    constructor
    · by_cases he:t=0
      · subst t;simpa using hR
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hR.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm he)) hRD)
    · nlinarith [mul_le_mul_of_nonneg_left hRDb ht.1]
  let u := Γ R
  let B : ℝ→ℝ→ℂ := fun s t => Γ (τ₀ t)+(t:ℂ)*(h s u-h 0 u)
  have hu : u∈closedBall v r := hΓball R ⟨hR.le,le_rfl⟩
  have hB0 (t : ℝ) : B 0 t=Γ (τ₀ t) := by simp [B]
  have hBsource (s : ℝ) : B s 0=u := by simp [B,τ₀,u]
  have hBtarget (s : ℝ) : B s 1=h s u := by
    dsimp [B,τ₀,u]
    rw [sub_self,zero_mul,one_mul,zero_add,one_mul, hInv R ⟨hR,le_rfl⟩]
    ring
  have hBcont : ContinuousOn (fun q : ℝ × ℝ => B q.1 q.2) (Ioo (-δ) δ×ˢ Icc 0 1) := by
    have hb : ContinuousOn (fun q : ℝ × ℝ => Γ (τ₀ q.2)) (Ioo (-δ) δ×ˢ Icc 0 1) :=
      hΓcont.comp (show Continuous (fun q:ℝ × ℝ => τ₀ q.2) by unfold τ₀;fun_prop).continuousOn
        (fun q hq => ⟨(hτ₀ _ hq.2).1.le,(hτ₀ _ hq.2).2⟩)
    have hhc : ContinuousOn (fun q : ℝ × ℝ => h q.1 u) (Ioo (-δ) δ×ˢ Icc 0 1) :=
      W.cont.comp (f:=fun q:ℝ × ℝ => (q.1,u)) (by fun_prop) (fun q hq => ⟨hq.1,hu⟩)
    exact hb.add ((continuous_ofReal.comp continuous_snd).continuousOn.mul (hhc.sub continuousOn_const))
  have hEvt : ∀ᶠ s in 𝓝[Ioo (-δ) δ] (0:ℝ),∀ t∈Icc (0:ℝ) 1,B s t∈ball v r∩Hp := by
    rw [eventually_nhdsWithin_iff]
    have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀:=(0:ℝ)) (K:=Icc (0:ℝ) 1)
      (P:=fun s t => s∈Ioo (-δ) δ→t∈Icc (0:ℝ) 1→B s t∈ball v r∩Hp) (fun t ht => by
        have ht₀ := hτ₀ t ht
        have hBt : B 0 t∈ball v r∩Hp := by
          rw [hB0]
          exact ⟨ball_subset_ball (by linarith [W.r_pos]) (hΓsmall _ ⟨ht₀.1.le,ht₀.2⟩),hAccess _ ⟨ht₀.1,ht₀.2.trans_lt hRρ⟩⟩
        have hc := (hBcont (0,t) ⟨h00,ht⟩).eventually ((isOpen_ball.inter isOpen_Hp).mem_nhds hBt)
        rw [eventually_nhdsWithin_iff] at hc
        filter_upwards [hc] with q hq hq1 hq2
        exact hq ⟨hq1,hq2⟩)
    filter_upwards [h] with s hs hsA t ht
    exact hs t ht hsA ht
  obtain ⟨δ₁,hδ₁,hδ₁B⟩ := Metric.mem_nhdsWithin_iff.mp hEvt
  let δ' := min δ δ₁
  have hδ' : 0<δ' := by dsimp [δ'];positivity [W.δ_pos]
  have hδ'δ : δ'≤δ := min_le_left _ _
  have hδ'δ₁ : δ'≤δ₁ := min_le_right _ _
  have hsub : Ioo (-δ') δ'⊆Ioo (-δ) δ := Ioo_subset_Ioo (by linarith) hδ'δ
  have hBB (s : ℝ) (hs : s∈Ioo (-δ') δ') (t : ℝ) (ht : t∈Icc 0 1) : B s t∈ball v r∩Hp := by
    apply hδ₁B (show s∈ball (0:ℝ) δ₁∩Ioo (-δ) δ from ⟨?_,hsub hs⟩) t ht
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [hs.1],hs.2.trans_le hδ'δ₁⟩
  have S : Segment h v u r δ' B := ⟨hBcont.mono (prod_mono hsub subset_rfl),fun s _ => hBsource s,fun s _ => hBtarget s,
    fun s hs t ht => ball_subset_closedBall (hBB s hs t ht).1,fun s hs t ht => (hBB s hs t ht).2⟩
  let θ : ℝ→ℝ := fun t => τ₀ (t-⌊t⌋₊)/D^⌊t⌋₊
  have hIt (j : ℕ) (t : ℝ) (ht : t∈Ioc (0:ℝ) R) : (h 0)^[j] (Γ t)=Γ (t/D^j) := by
    induction j with
    | zero => simp
    | succ j ih => 
      rw [Function.iterate_succ_apply',ih]
      have hj : t/D^j∈Ioc (0:ℝ) R :=
        ⟨div_pos ht.1 (pow_pos hD0 _),(div_le_self ht.1.le (one_le_pow₀ hD.le)).trans ht.2⟩
      rw [hInv _ hj,pow_succ,div_div]
  have hθpos (t : ℝ) (ht : 0≤t) : θ t∈Ioo (0:ℝ) ρ := by
    have h := hτ₀ _ (Inv.sub_mem' (Inv.floor_mem ht))
    exact ⟨div_pos h.1 (pow_pos hD0 _),((div_le_self h.1.le (one_le_pow₀ hD.le)).trans h.2).trans_lt hRρ⟩
  have hθlim : Tendsto θ atTop (𝓝[Ioo (0:ℝ) ρ] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(eventually_ge_atTop (0:ℝ)).mono fun t ht => hθpos t ht⟩
    have hUpper : Tendsto (fun t:ℝ => R*(D⁻¹)^⌊t⌋₊) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hD0.le) (inv_lt_one_of_one_lt₀ hD)).comp (tendsto_nat_floor_atTop (α:=ℝ))
      simpa using h.const_mul R
    refine squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (hθpos t ht).1.le) ?_ hUpper
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have h := hτ₀ _ (Inv.sub_mem' (Inv.floor_mem ht))
    dsimp [θ]
    rw [div_eq_mul_inv,inv_pow]
    exact mul_le_mul_of_nonneg_right h.2 (by positivity)
  refine ⟨δ',hδ',hδ'δ,u,B,θ,S,?_,hθlim⟩
  intro t ht
  have h0δ' : (0:ℝ)∈Ioo (-δ') δ' := ⟨by linarith,hδ'⟩
  rw [walk_eq S h0δ' _ (Inv.floor_mem ht),hB0]
  exact hIt _ _ (hτ₀ _ (Inv.sub_mem' (Inv.floor_mem ht)))

end
end GeneralMultibrot.SatelliteMovingKoenigsWalk
