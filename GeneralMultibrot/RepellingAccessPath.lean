module

public import GeneralMultibrot.RepellingAccessReturn

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- An actual boundary-safe logarithmic path joins a true marked exterior
point to a higher inverse iterate of itself. The connector is made of a
ray subarc and the lift of a straight segment contained in a fat exterior
disk. No periodic-ray accessibility is used in this construction. -/
theorem AccessPassages.log_connector {d n : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c x w : ℂ}
    (hc : c∈multibrotSet d) {g : ℂ→ℂ} {r B : ℝ} {u : ℕ→ℂ} {s τ : ℕ→ℝ}
    (A : AccessPassages (d:=d) n χ c x w g r B u s τ)
    {L : ℝ} (hL : 1<L)
    (hinv : ∀ z∈closedBall x r,(criticalIter d c)^[n] (g z)=z)
    (hcon : ∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L)
    {η : ℝ} (hη : 0<η)
    (hfat : ∀ N,∃ j≥N,∃ t∈Icc (s j) (τ j),
      η ≤ infDist (logRay χ c (u j) (t:ℂ)) (filledJuliaSet d c)) :
    ∃ p : ℕ,0<p ∧ ∃ P : Set ℂ,∃ ζ : ℂ,∃ κ : ℤ,
      IsPreconnected P ∧ ζ∈P ∧ affineTurn d (n*p) κ ζ∈P ∧
      (∀ z∈P,0<z.re) ∧ (∀ z∈P,Elog χ c z∈closedBall x r) ∧
      Elog χ c (affineTurn d (n*p) κ ζ)=g^[p] (Elog χ c ζ) := by
  obtain ⟨i,p,hp,t,ht,t',ht',hdist,hη'⟩ := A.close_fat_pair hη hfat
  let Q := logRay χ c (u i) (t:ℂ)
  let Q' := logRay χ c (u (i+p)) (t':ℂ)
  let t₁ := t-(p:ℝ)*((n:ℝ)*Real.log d)
  have hQB : Q∈closedBall x r := A.inside i t ht
  have hQ'B : Q'∈closedBall x r := A.inside _ _ ht'
  obtain ⟨ht₁,hreturn⟩ := A.iterate_lift ht p
  have hball : ∀ z∈ball Q' η,0<greenPotential d c z := by
    intro z hz
    apply greenPotential_pos_of_not_mem_filled hd
    intro hzK
    have hdist' : infDist Q' (filledJuliaSet d c)≤dist Q' z := infDist_le_dist_of_mem hzK
    have hz' := mem_ball.1 hz
    rw [dist_comm] at hz'
    exact not_lt_of_ge (hη'.trans hdist') hz'
  obtain ⟨L₀,hL₀,hL₀spec⟩ := exists_exterior_log hd C hc hη hball
  let b := Complex.log (u (i+p))
  have hu0 : u (i+p)≠0 := norm_pos_iff.1 (by rw [A.norm_phase]; norm_num)
  have hb : Complex.exp b=u (i+p) := Complex.exp_log hu0
  have hbr : b.re=0 := by dsimp [b]; rw [Complex.log_re,A.norm_phase,Real.log_one]
  let om : ℝ→ℂ := fun v=>(Real.exp v:ℂ)+b
  have hom : ∀ v : ℝ,0<(om v).re ∧ Elog χ c (om v)=logRay χ c (u (i+p)) (v:ℂ) := by
    intro v
    constructor
    · change 0<((Real.exp v:ℂ)+b).re
      rw [add_re,ofReal_re,hbr,add_zero]
      exact Real.exp_pos _
    · unfold Elog om logRay
      rw [Complex.exp_add,hb,Complex.ofReal_exp]
  have hQ'b : Q'∈ball Q' η := mem_ball_self hη
  have hQb : Q∈ball Q' η := mem_ball_iff_norm.2 hdist
  have hexp : Complex.exp (om t')=Complex.exp (L₀ Q') := by
    rw [← Elog_phi hd C hc (hom t').1,← Elog_phi hd C hc (hL₀spec Q' hQ'b).1]
    rw [(hom t').2,show Elog χ c (L₀ Q')=Q' from (hL₀spec Q' hQ'b).2]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  let H : ℂ→ℂ := fun z=>L₀ z+(m:ℂ)*(2*Real.pi*I)
  have hH : ∀ z∈ball Q' η,0<(H z).re ∧ Elog χ c (H z)=z := by
    intro z hz
    refine ⟨by simpa [H] using (hL₀spec z hz).1,?_⟩
    have he : Complex.exp (H z)=Complex.exp (L₀ z) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨m,rfl⟩
    unfold Elog
    rw [he]
    exact (hL₀spec z hz).2
  let ζ := H Q
  let P : Set ℂ := om '' uIcc t₁ t' ∪ H '' segment ℝ Q' Q
  have hseg : segment ℝ Q' Q⊆ball Q' η := (convex_ball Q' η).segment_subset hQ'b hQb
  have hPc : IsPreconnected P := by
    apply IsPreconnected.union (om t')
    · exact ⟨t',right_mem_uIcc,rfl⟩
    · exact ⟨Q',left_mem_segment ℝ _ _,hm.symm⟩
    · exact isPreconnected_uIcc.image _ (by fun_prop)
    · exact (convex_segment Q' Q).isPreconnected.image _ ((hL₀.mono hseg).add continuousOn_const)
  have hPext : ∀ z∈P,0<z.re := by
    rintro z (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · exact (hom v).1
    · exact (hH v (hseg hv)).1
  have hPB : ∀ z∈P,Elog χ c z∈closedBall x r := by
    rintro z (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · rw [(hom v).2]
      exact A.inside _ _ (uIcc_subset_Icc ht₁ ht' hv)
    · rw [(hH v (hseg hv)).2]
      exact (convex_closedBall x r).segment_subset hQ'B hQB hv
  have hζP : ζ∈P := Or.inr ⟨Q,right_mem_segment ℝ _ _,rfl⟩
  have homb : om t₁∈P := Or.inl ⟨t₁,left_mem_uIcc,rfl⟩
  have hphys : Elog χ c (om t₁)=g^[p] (Elog χ c ζ) := by
    rw [(hom t₁).2,hreturn]
    rw [show Elog χ c ζ=Q from (hH Q hQb).2]
  have hmap : Elog χ c ((d:ℂ)^(n*p)*om t₁)=Elog χ c ζ := by
    rw [← Elog_iterate hd C hc (hom t₁).1,hphys]
    exact (inverse_iterate_estimate hL hinv hcon (hPB ζ hζP) p).2.2
  have hreal : 0<((d:ℂ)^(n*p)*om t₁).re := by
    rw [← ofReal_natCast,← ofReal_pow,re_ofReal_mul]
    exact mul_pos (pow_pos (by exact_mod_cast (show 0<d by omega)) _) (hom t₁).1
  have hExpEq : Complex.exp ((d:ℂ)^(n*p)*om t₁)=Complex.exp ζ := by
    rw [← Elog_phi hd C hc hreal,← Elog_phi hd C hc (hPext ζ hζP),hmap]
  obtain ⟨κ,hκ⟩ := Complex.exp_eq_exp_iff_exists_int.1 hExpEq
  have hT : affineTurn d (n*p) κ ζ=om t₁ := by
    unfold affineTurn
    rw [← hκ]
    have hD : (d:ℂ)^(n*p)≠0 := pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega))
    field_simp 
  exact ⟨p,hp,P,ζ,κ,hPc,hζP,hT ▸ homb,hPext,hPB,by rw [hT]; exact hphys⟩

end GeneralMultibrot.RepellingAccessibility
