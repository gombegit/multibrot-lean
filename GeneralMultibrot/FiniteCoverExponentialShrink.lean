module

public import GeneralMultibrot.ActualPullbackBlock

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualFilledPowerComponent
open GeneralMultibrot.ActualPreimageComponentShrink GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPullbackBlock

namespace GeneralMultibrot.FiniteCoverExponentialShrink

set_option maxHeartbeats 2000000

/-- An actual finite disk cover of the filled Julia set with exponentially
shrinking components in all physical iterates. The block length N and
constant D are fixed before the iterate n, with no assumption on the
distribution of ramification along the iterated preimage. -/
theorem finite_cover_exponential_shrink {d : ℕ} (hd : 2≤d) {c : ℂ}
    {B : Set ℂ} (hB : B.Finite)
    (hpost : ∀ j,1≤j → criticalOrbit d c j∈B)
    (h0 : ∀ p : ℕ,0<p → orbitPoint d c 0 p≠0)
    (hEmpty : interior (filledJuliaSet d c)=∅) :
    ∃ s : Finset ℂ, (↑s:Set ℂ)⊆filledJuliaSet d c ∧ ∃ R : ℂ→ℝ,
      (∀ a∈s,0<R a) ∧
      filledJuliaSet d c⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d) ∧
      ∃ N : ℕ,0<N ∧ ∃ D>0,∀ n : ℕ,∀ a∈s,∀ x,
        orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
        ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
          dist x y≤D*(1/2:ℝ)^(n/N) := by
  have hchoose (a : ℂ) : ∃ R>0,∀ n,ball a R\{a}⊆(criticalValueSet d c n)ᶜ := by
    let A := B\{a}
    have hA := hB.subset (show A⊆B from sdiff_subset)
    have ha : a∉A := by simp [A]
    obtain ⟨r,hr,hrA⟩ := Metric.mem_nhds_iff.1 (hA.isClosed.isOpen_compl.mem_nhds ha)
    refine ⟨r,hr,fun n z hz hzcrit=>?_⟩
    obtain ⟨j,hj,he⟩ := hzcrit
    exact hrA hz.1 ⟨he ▸ hpost j hj.1,hz.2⟩
  choose R hR havoid using hchoose
  let q : ℝ := (1/2:ℝ)^d
  have hq : 0<q := by dsimp [q]; positivity
  have hq1 : q<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega : d≠0)
  let U := fun a : ℂ=>ball a (R a*q)
  let Core := fun a : ℂ=>ball a (R a*(q/4)^d)
  obtain ⟨s,hs,hcover⟩ := (isCompact_filledJuliaSet hd c).elim_nhds_subcover Core
    (fun a _=>ball_mem_nhds a (mul_pos (hR a) (pow_pos (by positivity) _)))
  obtain ⟨η,hη,hblock⟩ := actual_pullback_one_block hd
  have hgap : 0<(q/2)^d-(q/4)^d := sub_pos.2
    (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega : d≠0))
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] 0,∀ a∈s,δ<R a*η ∧ δ<R a*((q/2)^d-(q/4)^d) := by
    apply (Filter.eventually_all_finset s).2
    intro a ha
    exact (((gt_mem_nhds (mul_pos (hR a) hη)).and
      (gt_mem_nhds (mul_pos (hR a) hgap))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,hδsmall⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and hδevent).exists
  have hNc : ∀ a : ℂ,∃ N : ℕ,∀ n≥N,∀ x,orbitPoint d c x n∈U a →
      ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' U a) x,dist x y<δ :=
    fun a=>uniform_shrink_single_postcritical_disk hd (hR a) h0 (havoid a) hEmpty δ hδ
  choose N₀ hN₀ using hNc
  have hNevent : ∀ᶠ n : ℕ in atTop,∀ a∈s,N₀ a≤n :=
    (Filter.eventually_all_finset s).2 fun a _=>eventually_ge_atTop (N₀ a)
  obtain ⟨N,hNpos,hN⟩ := ((eventually_gt_atTop (0:ℕ)).and hNevent).exists
  have hMevent : ∀ᶠ M : ℝ in atTop,∀ a∈s,‖a‖+R a≤M :=
    (Filter.eventually_all_finset s).2 fun a _=>eventually_ge_atTop (‖a‖+R a)
  obtain ⟨M,hM,hMa⟩ := ((eventually_ge_atTop (2+‖c‖:ℝ)).and hMevent).exists
  have hMp : 0<M := by linarith [norm_nonneg c]
  have hUlarge : ∀ a : ℂ,U a⊆ball a (R a) := fun a=>ball_subset_ball (mul_le_of_le_one_right (hR a).le hq1.le)
  have hcoreU : ∀ a : ℂ,Core a⊆U a := by
    intro a
    apply ball_subset_ball
    apply mul_le_mul_of_nonneg_left _ (hR a).le
    calc
      (q/4)^d ≤ (q/4)^1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      _≤q := by simp; linarith
  have hcover' : filledJuliaSet d c⊆⋃ a∈s,U a := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := mem_iUnion₂.1 (hcover hz)
    exact mem_iUnion₂.2 ⟨a,ha,hcoreU a hza⟩
  refine ⟨s,hs,R,fun a _=>hR a,hcover',N,hNpos,2*M,by positivity,?_⟩
  have hbase : ∀ n : ℕ,∀ a∈s,∀ x,orbitPoint d c x n∈U a → ‖x‖≤M := by
    intro n a ha x hx
    apply backward_bound hd (c:=c) (N:=n) hM
    have hh := mem_ball_iff_norm.1 (hUlarge a hx)
    have ht := norm_add_le (orbitPoint d c x n-a) a
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith [hMa a ha])
  have hmain : ∀ j : ℕ,∀ l : ℕ,∀ a∈s,∀ x,orbitPoint d c x (j*N+l)∈U a →
      ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z (j*N+l)) ⁻¹' U a) x,
        dist x y≤2*M*(1/2:ℝ)^j := by
    intro j
    induction j with
    | zero=>
      intro l a ha x hx y hy
      have hy' := connectedComponentIn_subset _ _ hy
      have hxx := hbase _ a ha x hx
      have hyy := hbase _ a ha y hy'
      simp only [pow_zero,mul_one]
      rw [dist_eq_norm]
      exact (norm_sub_le x y).trans (by linarith)
    | succ j ih=>
      intro l a ha x hx y hy
      let n := j*N+l
      have hidx : (j+1)*N+l=N+n := by dsimp [n]; rw [Nat.add_mul]; simp only [one_mul]; omega
      rw [hidx] at hx hy
      let F := fun z : ℂ=>orbitPoint d c z n
      let G := fun z : ℂ=>orbitPoint d c z N
      let W := connectedComponentIn ((fun z=>orbitPoint d c z (N+n)) ⁻¹' U a) x
      have hxW : x∈W := mem_connectedComponentIn hx
      have hyW : y∈W := hy
      have hW : IsPreconnected W := isPreconnected_connectedComponentIn
      have hF : Continuous F := (continuous_orbitPoint_joint d n).comp (continuous_const.prodMk continuous_id)
      let V := connectedComponentIn (G ⁻¹' U a) (F x)
      have hGWF : ∀ w∈W,G (F w)∈U a := by
        intro w hw
        have he := connectedComponentIn_subset _ _ hw
        change orbitPoint d c w (N+n)∈U a at he
        rwa [orbitPoint_add] at he
      have hFW : F '' W⊆V :=
        (hW.image _ hF.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hxW)
          (by rintro _ ⟨w,hw,rfl⟩; exact hGWF w hw)
      have hFx : G (F x)∈U a := hGWF x hxW
      obtain ⟨k,hk,hkd,H,hH,hHi,hproj,hcomp⟩ :=
        actual_filled_power_component hd (hR a) (havoid a N) h0 (hUlarge a hFx)
      have hCenter := small_component_meets_center (hR a) (mul_pos (hR a) hq)
        (mul_le_of_le_one_right (hR a).le hq1.le) hk hH hproj hcomp hFx
      let b := H 0
      have hbV : b∈V := hCenter.1
      have hbK : b∈filledJuliaSet d c := by
        have hgreen := greenPotential_iterate d hd c b N
        change greenPotential d c (orbitPoint d c b N) = (d:ℝ)^N*greenPotential d c b at hgreen
        rw [hCenter.2,(mem_filledJuliaSet_iff_green hd).1 (hs a ha)] at hgreen
        exact (mem_filledJuliaSet_iff_green hd).2 ((mul_eq_zero.1 hgreen.symm).resolve_left
          (pow_ne_zero _ (by exact_mod_cast (by omega : d≠0))))
      obtain ⟨a',ha',hba'⟩ := mem_iUnion₂.1 (hcover hbK)
      have hVnear : ∀ u∈V,∀ v∈V,dist u v<δ := by
        intro u hu v hv
        have hVeq : connectedComponentIn (G ⁻¹' U a) (F x)=connectedComponentIn (G ⁻¹' U a) u :=
          connectedComponentIn_eq hu
        exact hN₀ a N (hN a ha) u (show G u∈U a from connectedComponentIn_subset (G ⁻¹' U a) (F x) hu) v (hVeq ▸ hv)
      have hWsmall : ∀ w∈W,orbitPoint d c w n∈ball a' (R a'*(q/2)^d) := by
        intro w hw
        have h1 := hVnear (F w) (hFW (mem_image_of_mem _ hw)) b hbV
        have h2 := mem_ball.1 hba'
        exact mem_ball.2 ((dist_triangle (F w) b a').trans_lt (by linarith [(hδsmall a' ha').2]))
      have hWnear : ∀ u∈W,∀ v∈W,dist (orbitPoint d c u n) (orbitPoint d c v n)<R a'*η :=
        fun u hu v hv => (hVnear (F u) (hFW (mem_image_of_mem _ hu))
          (F v) (hFW (mem_image_of_mem _ hv))).trans (hδsmall a' ha').1
      have hD : 0≤2*M*(1/2:ℝ)^j := by positivity
      have hcon := hblock (hR a') hD n h0 (havoid a' n)
        (fun z hz w hw=>ih l a' ha' z hz w hw) W hW hWsmall hWnear x hxW y hyW
      calc
        dist x y≤(2*M*(1/2:ℝ)^j)/2 := hcon
        _=2*M*(1/2:ℝ)^(j+1) := by rw [pow_succ]; ring
  intro n a ha x hx y hy
  have hidx : n=n/N*N+n%N := by
    have h := Nat.mod_add_div n N
    rw [Nat.mul_comm N] at h
    omega
  exact hmain (n/N) (n%N) a ha x (hidx ▸ hx) y (hidx ▸ hy)


/-- True exponential shrinking at every parameter whose critical
value eventually reaches an actual repelling cycle, in all degrees. -/
theorem misiurewicz_exponential_preimage_shrink {d m n : ℕ} (hd : 2 ≤ d) (hn : 0<n)
    {c w : ℂ} (hc : c ∈ multibrotSet d) (hw : orbitPoint d c c m=w)
    (hfix : orbitPoint d c w n=w) (hrep : 1<‖cycleMultiplier d c w n‖) :
    ∃ s : Finset ℂ, (↑s:Set ℂ)⊆filledJuliaSet d c ∧ ∃ R : ℂ→ℝ,
      (∀ a∈s,0<R a) ∧
      filledJuliaSet d c⊆⋃ a∈s,ball a (R a*(1/2:ℝ)^d) ∧
      ∃ N : ℕ,0<N ∧ ∃ D>0,∀ n : ℕ,∀ a∈s,∀ x,
        orbitPoint d c x n∈ball a (R a*(1/2:ℝ)^d) →
        ∀ y∈connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R a*(1/2:ℝ)^d)) x,
          dist x y≤D*(1/2:ℝ)^(n/N) := by
  have hEmpty := GeneralMultibrot.FinitePostcriticalDynamics.misiurewicz_filled_interior_empty hd hn hw hfix hrep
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
    exact GeneralMultibrot.PostcriticalPhaseCorrespondence.julia_critical_value_noncritical_chain hd hcJ p
      ((cycleMultiplier_eq_zero_iff hd c c p).2 ⟨p-1,by omega,h⟩)
  let B : Set ℂ := range (fun i : ℕ=>criticalOrbit d c (i+1))
  have hB : B.Finite := GeneralMultibrot.MisiurewiczUniformShrink.finite_postcritical_of_eventual_periodic hd hn hw hfix
  have hpost : ∀ j,1 ≤ j → criticalOrbit d c j ∈ B := by
    intro j hj
    refine ⟨j-1,?_⟩
    change criticalOrbit d c ((j-1)+1)=criticalOrbit d c j
    rw [Nat.sub_add_cancel hj]
  exact finite_cover_exponential_shrink hd hB hpost h0 hEmpty

end GeneralMultibrot.FiniteCoverExponentialShrink
