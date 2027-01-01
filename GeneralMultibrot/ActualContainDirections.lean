/- Adapted from Kaarel Kurik, MLC/Contain.lean §2, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Actual all-degree intrinsic angular direction at the same marked noncut vertex, replacing false quadratic-only uniqueness of the exterior circle map fixed point. -/
module
public import GeneralMultibrot.UnboundedPLYExterior
public import GeneralMultibrot.UnboundedPLYRayData
public import GeneralMultibrot.CanonicalArbitraryCuspAccessCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYHarnack (vstrip)
open GeneralMultibrot.UnboundedPLYLin (iterate_circle)
open GeneralMultibrot.UnboundedPLYBound (expanding_near_circle converges_of_expanding)
open GeneralMultibrot.CanonicalFullContinuum (ExteriorPair actual_arbitrary_cusp_access_count)
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding continuous_extendLanding)
set_option maxHeartbeats 3800000
variable {F φ Θ A B:ℂ→ℂ}{K D D':Set ℂ}{ρ c:ℝ}{d deg:ℕ}
lemma conj_near (C : Circ F K φ Θ A B ρ c d) (X : Ext K φ Θ) {u : ℂ} (hu : u ∉ K) (hu' : u ∈ Wn K Θ ρ) :
    A (Θ u) = Θ (F u) := by
  obtain ⟨ζ, h1, h2, h3⟩ := X.exists_log_coord hu
  have h4 : ζ ∈ vstrip ρ := ⟨h1, by rw [← h2] at hu'; exact (X.mem_Wn h1).1 hu'⟩
  rw [← h3, C.A_exp _ (vstrip_abs h4), C.exp_B _ h4, h2]

/-- **[Jas26b, Lemma 3.5(a)] for rays fixed by `F`**: all curves off `K` that are fixed by `F` and land in `K` have the same direction `v` in the exterior coordinate of `K`,
the only fixed point of the circle map. -/
theorem direction_limit_family (X : Ext K φ Θ) (Y : Dyn deg F K D D') :
    ∃ A:ℂ→ℂ,∀ (α:ℂ) (R:ℝ→ℂ),α∈K→ContinuousOn R (Ici 0)→(∀t≥0,R t∉K)→
      (∀t≥0,F (R (t+1))=R t)→Tendsto R atTop (𝓝 α)→
      ∃ y:ℂ,‖y‖=1∧A y=y∧Tendsto (fun t=>Θ (R t)) atTop (𝓝 y) := by
  obtain ⟨A, B, ρ, c, d, C, hs⟩ := exists_circ Y X
  obtain ⟨N, hN⟩ := C.expands X Y hs
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; have := hN 1 (by simp); simp at this
    · exact h
  have hAN := fun (w : ℂ) (hw : ‖w‖ = 1) => iterate_circle (fun w hw => C.A_an hw) (fun w hw => C.A_circle hw) N (w := w) hw
  obtain ⟨q, hq, r, hr, hG⟩ := expanding_near_circle (G := A^[N]) (fun w hw => (hAN w hw).1) hN
  have ts : Tendsto (fun t : ℝ => t + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_id
  have key : ∀ (α : ℂ) (R : ℝ → ℂ), α ∈ K → ContinuousOn R (Ici 0) → (∀ t ≥ 0, R t ∉ K) → (∀ t ≥ 0, F (R (t + 1)) = R t) → Tendsto R atTop (𝓝 α) →
      ∃ y : ℂ, ‖y‖ = 1 ∧ A y = y ∧ Tendsto (fun t => Θ (R t)) atTop (𝓝 y) := by
    intro α R hα hRc hRK hRd hRl
    have hW : ∀ᶠ u in 𝓝 α, u ∈ Wn K Θ ρ := (X.isOpen_Wn C.ρ_pos).mem_nhds (sub_Wn ρ hα)
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and ((hRl.comp ts).eventually hW))
    have hT0 : 0 ≤ T := (hT T le_rfl).1
    have hstep : ∀ t ≥ T, A (Θ (R (t + 1))) = Θ (R t) := fun t ht => by
      obtain ⟨h0, h1⟩ := hT t ht
      rw [conj_near C X (hRK _ (by linarith)) h1, hRd t h0]
    have hstepk : ∀ k : ℕ, ∀ t ≥ T, A^[k] (Θ (R (t + k))) = Θ (R t) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro t ht
        have hk : (0 : ℝ) ≤ k := k.cast_nonneg
        rw [Function.iterate_succ_apply, show t + ((k + 1 : ℕ) : ℝ) = t + k + 1 by push_cast; ring, hstep _ (by linarith), ih t ht]
    have hcont : ContinuousOn (fun t => Θ (R t)) (Ici T) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := Θ) (X.Θ_cont (hRK t (hT0.trans ht))) ((hRc t (hT0.trans ht)).mono (Ici_subset_Ici.2 hT0))
    have hnorm : Tendsto (fun t => ‖Θ (R t)‖) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨T', hT'⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and (hRl.eventually (X.near hα hε)))
      refine ⟨T', fun t ht => ?_⟩
      obtain ⟨h1, h2⟩ := hT' t ht.le
      have h3 := h2 (hRK t h1)
      have h4 := X.Θ_norm _ (hRK t h1)
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    obtain ⟨y, hy, hlim⟩ := converges_of_expanding hq hr hG hcont hnorm (τ := N) (by exact_mod_cast hN0) fun t ht => hstepk N t ht
    refine ⟨y, hy, ?_, hlim⟩
    have h1 := (C.A_an hy).continuousAt.tendsto.comp (hlim.comp ts)
    refine tendsto_nhds_unique h1 (hlim.congr' ?_)
    filter_upwards [eventually_ge_atTop T] with t ht using (hstep t ht).symm
  exact ⟨A,key⟩

/-- Distinct intrinsic angular limits of two genuinely simple landed
accesses at a noncut physical vertex are impossible. The two paths
need not be radial in the intrinsic coordinate, so no radial landing
or Lindelöf boundary continuity assertion is used. -/
theorem actual_same_vertex_direction (X:Ext K φ Θ) (hK:IsCompact K) {α:ℂ}(hα:α∈K)
    (hNC:IsPreconnected (K\{α})) (R:Bool→ℝ→ℂ)
    (hc:∀ b,ContinuousOn (R b) (Ici 0)) (hi:∀ b,InjOn (R b) (Ici 0))
    (ho:∀ b t,t≥0→R b t∉K) (hL:∀ b,Tendsto (R b) atTop (𝓝 α))
    {v:Bool→ℂ}(hv:∀b,‖v b‖=1) (hV:∀b,Tendsto (fun t=>Θ (R b t)) atTop (𝓝 (v b))):
    v false=v true := by
  by_contra hne
  let b:Fin 2→Bool:=fun i=>if i.val=0 then false else true
  have hb:Injective b:=by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [b] at he ⊢
  let γ:Fin 2→ℝ→ℂ:=fun i=>extendLanding (fun t=>R (b i) t⁻¹) α
  have hγc:∀ i,Continuous (γ i):=fun i=>continuous_extendLanding
    ((hc (b i)).comp (continuousOn_id.inv₀ (fun t ht=>ne_of_gt ht)) (fun t ht=>inv_nonneg.mpr ht.le))
    ((hL (b i)).comp tendsto_inv_nhdsGT_zero)
  have hγ0:∀ i,γ i 0=α:=fun i=>by simp [γ,extendLanding]
  have hγο:∀ i t,t∈Ioc 0 1→γ i t∈Kᶜ:=fun i t ht=>by
    simp only [γ,extendLanding,if_pos ht.1,mem_compl_iff]
    exact ho (b i) _ (inv_nonneg.mpr ht.1.le)
  have hγi:∀ i,InjOn (γ i) (Icc 0 1):=by
    intro i t ht s hs he
    by_cases h0:t=0
    · subst t
      by_contra hn
      exact hγο i s ⟨lt_of_le_of_ne hs.1 hn,hs.2⟩ (by rw [←he,hγ0 i];exact hα)
    by_cases h1:s=0
    · subst s
      exact False.elim (hγο i t ⟨lt_of_le_of_ne ht.1 (Ne.symm (show t≠0 from h0)),ht.2⟩ (by rw [he,hγ0 i];exact hα))
    have ht0:0<t:=lt_of_le_of_ne ht.1 (Ne.symm (show t≠0 from h0))
    have hs0:0<s:=lt_of_le_of_ne hs.1 (Ne.symm (show s≠0 from h1))
    have he':R (b i) t⁻¹=R (b i) s⁻¹:=by simpa [γ,extendLanding,ht0,hs0] using he
    exact inv_injective ((hi (b i)) (inv_nonneg.mpr ht.1) (inv_nonneg.mpr hs.1) he')
  have hvI:Injective (v∘b):=by
    intro i j he
    apply hb
    have e:v (b i)=v (b j):=he
    cases bi:b i <;> cases bj:b j <;> simp_all
  have hγL:∀i,Tendsto (Θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 ((v∘b) i)):=by
    intro i
    refine ((hV (b i)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Function.comp_def,γ,extendLanding,show 0<t from ht]
  have hBound:=actual_arbitrary_cusp_access_count X.toExteriorPair hK hα (m:=2) (q:=1) (by omega) γ hγc hγ0 hγο hγi (v∘b) hvI (fun i=>hv (b i)) hγL
    (fun _=>K\{α}) (fun _=>hNC) (by ext x;simp)
  omega

/-- Invariant simple rays landing at the same actual noncut vertex
have a common intrinsic direction, for arbitrary degree. -/
theorem common_direction (X:Ext K φ Θ) (Y:Dyn deg F K D D') {α:ℂ}(hα:α∈K)
    (hNC:IsPreconnected (K\{α})) (R:Bool→ℝ→ℂ)
    (hc:∀b,ContinuousOn (R b) (Ici 0)) (hi:∀b,InjOn (R b) (Ici 0))
    (ho:∀b t,t≥0→R b t∉K) (hf:∀b t,t≥0→F (R b (t+1))=R b t)
    (hL:∀b,Tendsto (R b) atTop (𝓝 α)):
    ∃v:ℂ,‖v‖=1∧∀b,Tendsto (fun t=>Θ (R b t)) atTop (𝓝 v) := by
  obtain ⟨A,hA⟩:=direction_limit_family X Y
  choose v hv using fun b:Bool=>hA α (R b) hα (hc b) (ho b) (hf b) (hL b)
  have he:=actual_same_vertex_direction X Y.isCompact_K hα hNC R hc hi ho hL (fun b=>(hv b).1) (fun b=>(hv b).2.2)
  refine ⟨v false,(hv false).1,fun b=>?_⟩
  cases b
  · exact (hv false).2.2
  · rw [he];exact (hv true).2.2

end GeneralMultibrot.ActualContain
