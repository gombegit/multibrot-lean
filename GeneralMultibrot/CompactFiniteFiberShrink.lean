module

public import GeneralMultibrot.MisiurewiczUniformShrink

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.CompactFiniteFiberShrink

set_option maxHeartbeats 1000000

/-- A continuous map with finite fibers uniformly shrinks connected
subsets of any fixed compact domain when their images are small.
The proof uses a finite family of actual isolating circles. -/
theorem compact_finite_fiber_shrink {F : ℂ → ℂ} (hF : Continuous F)
    (hf : ∀ b : ℂ,{z : ℂ | F z=b}.Finite) {K : Set ℂ} (hK : IsCompact K) :
    ∀ ε>0,∃ δ>0,∀ S⊆K,IsPreconnected S → ∀ x∈S,∀ y∈S,
      (∀ z∈S,dist (F z) (F x)<δ) → dist x y<ε := by
  intro ε hε
  have hlocal (a : ℂ) : ∃ r>0,∃ b>0,r<ε/2 ∧ ∀ z∈sphere a r,b<dist (F z) (F a) := by
    let A := {z : ℂ | F z=F a}\{a}
    have hA : A.Finite := (hf (F a)).subset sdiff_subset
    have ha : a∉A := by simp [A]
    obtain ⟨s,hs,hsA⟩ := Metric.mem_nhds_iff.1 (hA.isClosed.isOpen_compl.mem_nhds ha)
    let r := min s (ε/2)/2
    have hr : 0<r := by dsimp [r]; positivity
    have hrs : r<s := by dsimp [r]; linarith [min_le_left s (ε/2)]
    have hre : r<ε/2 := by dsimp [r]; linarith [min_le_right s (ε/2)]
    have hne : ∀ z∈sphere a r,F z≠F a := by
      intro z hz hEq
      have hzA : z∈A := by
        refine ⟨hEq,?_⟩
        intro he
        have he' : z=a := he
        rw [he',mem_sphere,dist_self] at hz
        exact hr.ne hz
      exact hsA (sphere_subset_ball hrs hz) hzA
    obtain ⟨w,hw,hmin⟩ := (isCompact_sphere a r).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr.le) (hF.dist continuous_const).continuousOn
    refine ⟨r,hr,dist (F w) (F a)/2,half_pos (dist_pos.2 (hne w hw)),hre,?_⟩
    intro z hz
    have h := hmin hz
    change dist (F w) (F a)≤dist (F z) (F a) at h
    linarith [dist_pos.2 (hne w hw)]
  choose r hr b hb hre hsep using hlocal
  let U := fun a : ℂ => ball a (r a) ∩ F ⁻¹' ball (F a) (b a/2)
  have hU : ∀ a : ℂ,U a∈𝓝 a := by
    intro a
    exact inter_mem (ball_mem_nhds a (hr a)) (hF.continuousAt (ball_mem_nhds (F a) (half_pos (hb a))))
  obtain ⟨s,hs,hsK⟩ := hK.elim_nhds_subcover U (fun a _=>hU a)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ a∈s,t<b a/2 := by
    apply (Filter.eventually_all_finset s).2
    intro a ha
    exact (gt_mem_nhds (half_pos (hb a))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδsmall⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and hsmall).exists
  refine ⟨δ,hδ,fun S hSK hS x hx y hy hsmallImg=>?_⟩
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.1 (hsK (hSK hx))
  have hxa : dist x a<r a := mem_ball.1 hax.1
  have hFa : dist (F x) (F a)<b a/2 := mem_ball.1 hax.2
  have hya : dist y a<r a := by
    by_contra! hya
    have hconn := hS.image (fun z : ℂ=>dist z a) ((continuous_id.dist continuous_const).continuousOn)
    obtain ⟨z,hz,hza⟩ := hconn.ordConnected.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (show r a∈Icc (dist x a) (dist y a) from ⟨hxa.le,hya⟩)
    have hlarge := hsep a z (mem_sphere.2 hza)
    have htri := dist_triangle (F z) (F x) (F a)
    linarith [hsmallImg z hz,hδsmall a ha]
  exact (dist_triangle x a y).trans_lt (by rw [dist_comm a y]; linarith [hre a])

/-- The uniform bound simultaneously covers all positive powers up to
the fixed critical degree; it depends only on the compact disk and
the requested diameter, not on a pullback order. -/
theorem uniformly_small_power_images {d : ℕ} {r : ℝ}
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0,∀ k : ℕ,0<k → k≤d → ∀ S⊆closedBall (0:ℂ) r,IsPreconnected S →
      ∀ x∈S,∀ y∈S,(∀ z∈S,dist (z^k) (x^k)<δ) → dist x y<ε := by
  have hchoose (k : ℕ) (hk : 0<k) :
      ∃ δ>0,∀ S⊆closedBall (0:ℂ) r,IsPreconnected S →
      ∀ x∈S,∀ y∈S,(∀ z∈S,dist (z^k) (x^k)<δ) → dist x y<ε := by
    apply compact_finite_fiber_shrink (continuous_id.pow k) _ (isCompact_closedBall 0 r) ε hε
    intro b
    by_cases h : b=0
    · rw [h]
      apply (finite_singleton (0:ℂ)).subset
      intro z hz
      exact eq_zero_of_pow_eq_zero hz
    · exact powerFiber_finite k hk b h
  let I : Finset ℕ := Finset.Icc 1 d
  have htrans : ∀ k∈I,0<k := fun k hk=>by have := (Finset.mem_Icc.1 hk).1; omega
  choose Δ hΔ hbound using fun k : I=>hchoose k (htrans k k.property)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ k : I,t<Δ k :=
    (Filter.eventually_all.2 fun k => (gt_mem_nhds (hΔ k)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,hδsmall⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and hsmall).exists
  refine ⟨δ,hδ,fun k hk hkd S hSK hS x hx y hy hsmallImg=>?_⟩
  let i : I := ⟨k,Finset.mem_Icc.2 ⟨by omega,hkd⟩⟩
  exact hbound i S hSK hS x hx y hy (fun z hz=>(hsmallImg z hz).trans (hδsmall i))

end GeneralMultibrot.CompactFiniteFiberShrink
