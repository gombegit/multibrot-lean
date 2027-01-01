/-
Private general-degree Multibrot.
Every actual open connected physical sector meeting a compact hole and
its exterior has a genuinely landed straight approach arc wholly in
that sector. This supplies circular-side witnesses without assuming
density of external rays on a little Julia set.
-/
module
public import GeneralMultibrot.CanonicalCircularInterval

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

theorem actual_access_inside_open_sector {A U : Set ℂ}
    (hA : IsCompact A) (hUo : IsOpen U) (hUc : IsPreconnected U)
    (ha : (A∩U).Nonempty) (hz : (Aᶜ∩U).Nonempty) :
    ∃ γ : ℝ→ℂ, Continuous γ ∧ γ 0∈A∩U ∧
      ∀ t∈Ioc 0 1,γ t∈Aᶜ∩U := by
  have hfr : (frontier A∩U).Nonempty := by
    by_contra h
    have hsub : U⊆interior A∪Aᶜ := by
      intro x hx
      by_cases he : x∈A
      · exact Or.inl (by
          by_contra hni
          exact h ⟨x,⟨⟨subset_closure he,hni⟩,hx⟩⟩)
      · exact Or.inr he
    obtain ⟨a,ha⟩ := ha
    obtain ⟨z,hz⟩ := hz
    have hai : a∈interior A := (hsub ha.2).resolve_right (fun e=>e ha.1)
    have hc := hUc.subset_left_of_subset_union isOpen_interior hA.isClosed.isOpen_compl
      (disjoint_left.mpr fun _ hx hy=>hy (interior_subset hx)) hsub ⟨a,ha.2,hai⟩
    exact hz.1 (interior_subset (hc hz.2))
  obtain ⟨p,hp,hpU⟩ := hfr
  have hpA : p∈A := hA.isClosed.closure_eq ▸ hp.1
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hUo p hpU
  have hpEx : p∈closure Aᶜ := by rw [closure_compl]; exact hp.2
  obtain ⟨z,hzδ,hzA⟩ := mem_closure_iff_nhds.mp hpEx (ball p (δ/4)) (ball_mem_nhds _ (by positivity))
  have hpne : A.Nonempty := ⟨p,hpA⟩
  obtain ⟨a,ha,hmin⟩ := hA.exists_isMinOn hpne (continuous_const.dist continuous_id).continuousOn
  have hdist : dist z a≤dist z p := hmin hpA
  have haP : dist a p<δ := by
    have h1 := dist_triangle a z p
    rw [dist_comm a z] at h1
    have h2 := mem_ball.mp hzδ
    linarith
  have hzP : z∈ball p δ := ball_subset_ball (by linarith) hzδ
  have haB : a∈ball p δ := mem_ball.mpr haP
  let γ : ℝ→ℂ := fun t=>a+(t:ℂ)*(z-a)
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hγ0 : γ 0=a := by simp [γ]
  have haz : a≠z := fun e=>hzA (e ▸ ha)
  refine ⟨γ,hγ,?_,?_⟩
  · rw [hγ0]; exact ⟨ha,hδU haB⟩
  · intro t ht
    have ht0 : 0<t := ht.1
    have ht1 : t≤1 := ht.2
    have hdistγ : dist z (γ t)=(1-t)*dist z a := by
      rw [dist_eq_norm,show z-γ t=((1-t:ℝ):ℂ)*(z-a) by dsimp [γ];push_cast;ring,
        norm_mul,norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht1),←dist_eq_norm]
    have hnot : γ t∉A := fun he=>by
      have hD := hmin he
      change dist z a≤dist z (γ t) at hD
      rw [hdistγ] at hD
      nlinarith [dist_pos.mpr haz.symm]
    have hγBall : γ t∈ball p δ := by
      have e : γ t=(1-t) • a+t • z := by dsimp [γ];simp [Complex.real_smul];push_cast;ring
      rw [e]
      exact (convex_ball p δ) haB hzP (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel _ _)
    exact ⟨hnot,hδU hγBall⟩

end GeneralMultibrot.CanonicalFullContinuum
