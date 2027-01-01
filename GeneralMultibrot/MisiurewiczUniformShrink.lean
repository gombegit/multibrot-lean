module

public import GeneralMultibrot.ActualPreimageComponentShrink

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualPreimageComponentShrink
open GeneralMultibrot.FinitePostcriticalDynamics GeneralMultibrot.PostcriticalPhaseCorrespondence

namespace GeneralMultibrot.MisiurewiczUniformShrink

set_option maxHeartbeats 1000000

/-- The genuine uniform shrinking criterion on the entire actual filled
set for a finite postcritical, nonrecurrent-critical parameter with
empty filled interior. The disk radius is uniform in the basepoint
a ∈ K; the conclusion concerns all connected preimage components. -/
theorem actual_uniform_shrink_on_filled {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    {B : Set ℂ} (hB : B.Finite)
    (hpost : ∀ j,1 ≤ j  →  criticalOrbit d c j ∈ B)
    (h0 : ∀ p : ℕ,0<p  →  orbitPoint d c 0 p≠0)
    (hEmpty : interior (filledJuliaSet d c)=∅) :
    ∀ ε>0,∃ δ>0,∃ N : ℕ,∀ a ∈ filledJuliaSet d c,∀ n≥N,∀ x,
      orbitPoint d c x n ∈ ball a δ  → 
      ∀ y ∈ connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a δ) x,
        dist x y<ε := by
  intro ε hε
  have hchoose (a : ℂ) : ∃ R>0,∀ n,ball a R \ {a} ⊆ (criticalValueSet d c n)ᶜ := by
    let B' := B\{a}
    have hB' : B'.Finite := hB.subset sdiff_subset
    have ha : a ∉ B' := by simp [B']
    obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 (hB'.isClosed.isOpen_compl.mem_nhds ha)
    refine ⟨r,hr,fun n z hz hzcrit=>?_⟩
    obtain ⟨j,hj,hjEq⟩ := hzcrit
    have hzB : z ∈ B := hjEq ▸ hpost j hj.1
    exact hrB hz.1 ⟨hzB,hz.2⟩
  choose R hR havoid using hchoose
  let r := fun a : ℂ=>R a*(1/2:ℝ)^d
  have hr : ∀ a,0<r a := by
    intro a
    dsimp [r]
    exact mul_pos (hR a) (pow_pos (by norm_num) _)
  have hNchoose : ∀ a : ℂ,∃ N : ℕ,∀ n≥N,∀ x,
      orbitPoint d c x n ∈ ball a (r a)  → 
      ∀ y ∈ connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (r a)) x,
        dist x y<ε := fun a=>uniform_shrink_single_postcritical_disk hd (hR a) h0 (havoid a) hEmpty ε hε
  choose N hN using hNchoose
  obtain ⟨s,hs,hcover⟩ := (isCompact_filledJuliaSet hd c).elim_nhds_subcover
    (fun a=>ball a (r a/2)) (fun a _=>ball_mem_nhds _ (half_pos (hr a)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,∀ b ∈ s,t<r b/2 := by
    apply (Filter.eventually_all_finset s).2
    intro b hb
    exact (gt_mem_nhds (half_pos (hr b))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδsmall⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and hsmall).exists
  have hlarge : ∀ᶠ k : ℕ in atTop,∀ b ∈ s,N b ≤ k := by
    exact (Filter.eventually_all_finset s).2 fun b hb=>eventually_ge_atTop (N b)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hlarge
  refine ⟨δ,hδ,M,fun a ha n hn x hx y hy=>?_⟩
  obtain ⟨b,hb,hab⟩ := mem_iUnion₂.1 (hcover ha)
  have hballs : ball a δ ⊆ ball b (r b) := by
    intro z hz
    have h1 := mem_ball.1 hz
    have h2 := mem_ball.1 hab
    exact mem_ball.2 ((dist_triangle z a b).trans_lt (by linarith [hδsmall b hb]))
  exact hN b n (hM n hn b hb) x (hballs hx) y
    (connectedComponentIn_mono x (preimage_mono hballs) hy)

/-- Finiteness of the positive critical orbit is a consequence of its
actual eventual periodicity, without an additional compact orbit datum. -/
theorem finite_postcritical_of_eventual_periodic {d m n : ℕ} (hd : 2 ≤ d) (hn : 0<n)
    {c w : ℂ} (hw : orbitPoint d c c m=w)
    (hfix : orbitPoint d c w n=w) :
    (range (fun i : ℕ=>criticalOrbit d c (i+1))).Finite := by
  have hperiod : ∀ k : ℕ,orbitPoint d c w (n*k)=w := by
    intro k
    unfold orbitPoint
    rw [iterate_mul]
    exact Function.iterate_fixed hfix k
  have hres : ∀ j : ℕ,m ≤ j → orbitPoint d c c j=orbitPoint d c c (m+(j-m)%n) := by
    intro j hj
    have he : j=(j-m)%n+n*((j-m)/n)+m := by
      have h := Nat.mod_add_div (j-m) n
      omega
    calc
      orbitPoint d c c j=orbitPoint d c c ((j-m)%n+n*((j-m)/n)+m) := congrArg (orbitPoint d c c) he
      _=orbitPoint d c w ((j-m)%n) := by rw [orbitPoint_add,orbitPoint_add,hw,hperiod]
      _=orbitPoint d c c (m+(j-m)%n) := by rw [Nat.add_comm,orbitPoint_add,hw]
  have hshift : ∀ j,criticalOrbit d c (j+1)=orbitPoint d c c j := by
    intro j
    change orbitPoint d c 0 (j+1)=orbitPoint d c c j
    rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (by omega : d≠0),zero_add]
  apply ((Finset.range (m+n)).finite_toSet.image (fun k=>orbitPoint d c c k)).subset
  rintro _ ⟨j,rfl⟩
  change criticalOrbit d c (j+1) ∈ (fun k=>orbitPoint d c c k) '' (Finset.range (m+n):Set ℕ)
  rw [hshift]
  by_cases hj : j<m
  · exact ⟨j,Finset.mem_range.2 (by omega),rfl⟩
  · have hj' : m ≤ j := le_of_not_gt hj
    refine ⟨m+(j-m)%n,Finset.mem_range.2 ?_,(hres j hj').symm⟩
    have h := Nat.mod_lt (j-m) hn
    omega

/-- All-degree Misiurewicz uniform shrinking of arbitrary actual
components of sufficiently high preimages of small disks around the
filled Julia set. Empty interior and finite nonrecurrent critical
configuration are derived from the actual repelling critical orbit. -/
theorem misiurewicz_uniform_preimage_shrink {d m n : ℕ} (hd : 2 ≤ d) (hn : 0<n)
    {c w : ℂ} (hc : c ∈ multibrotSet d) (hw : orbitPoint d c c m=w)
    (hfix : orbitPoint d c w n=w) (hrep : 1<‖cycleMultiplier d c w n‖) :
    ∀ ε>0,∃ δ>0,∃ N : ℕ,∀ a ∈ filledJuliaSet d c,∀ k≥N,∀ x,
      orbitPoint d c x k ∈ ball a δ  → 
      ∀ y ∈ connectedComponentIn ((fun z=>orbitPoint d c z k) ⁻¹' ball a δ) x,
        dist x y<ε := by
  have hEmpty := misiurewicz_filled_interior_empty hd hn hw hfix hrep
  have hcK : c ∈ filledJuliaSet d c := by
    apply (mem_filledJuliaSet_iff_green hd).2
    have h := greenPotential_step d hd c 0
    rw [greenPotential_zero_of_mem hd hc,mul_zero] at h
    simpa [criticalIter,zero_pow (by omega : d≠0)] using h
  have hcJ : c ∈ frontier (filledJuliaSet d c) := by
    rw [frontier,(isClosed_filledJuliaSet hd c).closure_eq,hEmpty,diff_empty]
    exact hcK
  have h0 : ∀ p : ℕ,0<p  →  orbitPoint d c 0 p≠0 := by
    intro p hp he
    have h : orbitPoint d c c (p-1)=0 := by
      calc
        _=orbitPoint d c 0 ((p-1)+1) := by
          rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (by omega : d≠0),zero_add]
        _=0 := by rw [Nat.sub_add_cancel hp,he]
    exact julia_critical_value_noncritical_chain hd hcJ p
      ((cycleMultiplier_eq_zero_iff hd c c p).2 ⟨p-1,by omega,h⟩)
  let B : Set ℂ := range (fun i : ℕ=>criticalOrbit d c (i+1))
  have hB : B.Finite := finite_postcritical_of_eventual_periodic hd hn hw hfix
  have hpost : ∀ j,1 ≤ j → criticalOrbit d c j ∈ B := by
    intro j hj
    refine ⟨j-1,?_⟩
    change criticalOrbit d c ((j-1)+1)=criticalOrbit d c j
    rw [Nat.sub_add_cancel hj]
  exact actual_uniform_shrink_on_filled hd hB hpost h0 hEmpty

end GeneralMultibrot.MisiurewiczUniformShrink
