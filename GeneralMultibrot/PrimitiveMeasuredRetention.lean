/-
SPDX-License-Identifier: Apache-2.0
Measured retained arc flag bound and total mass upper estimate from
Kurik AmpFinal.lean (pinned 1927e00ddc59), for arbitrary flag depth and
actual center Kahn model. Genuine projection/metric/segment realization
data enter explicitly; alignment and graph flags are derived, not data.
-/
module
public import GeneralMultibrot.PrimitiveRetainedAlignment
public import GeneralMultibrot.PrimitiveGraphFlags
public import GeneralMultibrot.PrimitiveFlagMetric

@[expose] public section
open Set Finset Filter Topology MeasureTheory ENNReal Function
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveRetainedAlignment GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveFlagMetric
open scoped Classical BigOperators Finset
namespace GeneralMultibrot.PrimitiveMeasuredRetention
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} {B : Arcs p κ w Wout Cerr}
variable {Λ Y : Type} [MeasurableSpace Λ] [MeasurableSpace Y] {N : ℕ}
variable (A : SegmentAlign B Λ N)
variable {μ : Measure Λ} {ν : Measure Y} {R : Set Λ} {η : ℝ}
variable (flow : Flow μ ν (ENNReal.ofReal κ))

structure MeasuredSegments where
  arc_or : ∀ ℓ∈R,∀ ℓ'∈R,A.arc ℓ'≠B.rev (A.arc ℓ)
  tpiece : ℕ→Λ→ℕ→ Set ℝ
  tpiece_meas : ∀ t ℓ n,MeasurableSet (tpiece t ℓ n)
  tpiece_sub : ∀ t ℓ n,tpiece t ℓ n⊆Ioo 0 1
  tpiece_disj : ∀ t ℓ n n',n<A.tlen t ℓ→ n'<A.tlen t ℓ→ n≠n'→
    Disjoint (tpiece t ℓ n) (tpiece t ℓ n')
  W : ℕ→Λ→ℕ→ℝ
  W_nonneg : ∀ t ℓ n,0≤W t ℓ n
  proj : ∀ ℓ∈R,∀ t≤N,∀ n<A.tlen t ℓ,∃ α,
    Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α)∧
      W t ℓ n+2≤κ*(B.X α+2)∧η*w/3≤B.X α
  test : ∀ t≤N,∀ ℓ∈R,∀ n<A.tlen t ℓ,∃ ρ:Y→ℝ≥0∞,Measurable ρ∧
    ∫⁻ y,ρ y^2 ∂ν≤ENNReal.ofReal (1.1*(W t ℓ n+2)+1)∧
      ∀ ℓ'∈R,∀ n'<A.tlen t ℓ',HomU (A.M.Fl t) (A.tseg t ℓ' n') (A.tseg t ℓ n)→
        1≤flow.len ρ ℓ' (tpiece t ℓ' n')

variable (C : MeasuredSegments (R:=R) (η:=η) A flow)

/-- The endpoints of a time-`5p` segment, as an edge of `ℋ_{5p}`. -/
def edge (l : ℕ) (ℓ : Λ) (n : ℕ) : Sym2 (Set A.M.S) :=
  s(A.M.comp l (A.tseg l ℓ n 0), A.M.comp l (A.tseg l ℓ n 1))

/-- One flag of `ℋ_l` is tested by one metric of area at most `2w` (Section 4.4). At most `3κ/c` classes of the flag
are used, since their images are distinct arcs at one end `K_j`, of weight at least `c w / 3`. -/
theorem flag_metric (hc : 0 < η) (hw : 100 ≤ η * w) {l : ℕ} (hl : l ≤ N)
    (hal : ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, A.M.Aligned l (A.tseg l ℓ n)) (v₀ : Set A.M.S) (Q : (A.K.blocks l).B)
    (hv : v₀ ∈ (A.K.blocks l).verts Q) : ∃ ρ : Y → ℝ≥0∞, Measurable ρ ∧
      ∫⁻ y, ρ y ^ 2 ∂ν ≤ ENNReal.ofReal (2 * w) ∧
      ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, edge A l ℓ n ∈ (A.K.blocks l).flag v₀ Q → 1 ≤ flow.len ρ ℓ (C.tpiece l ℓ n) := by
  have hκ := B.κ_ge
  have hκ' := B.κ_le
  have hw0 := B.w_pos
  rcases R.eq_empty_or_nonempty with h | ⟨ℓ₀, -⟩
  · exact ⟨0, measurable_const, by simp, fun ℓ hℓ => by rw [h] at hℓ; exact absurd hℓ (notMem_empty _)⟩
  have : Nonempty Λ := ⟨ℓ₀⟩
  have : Nonempty C(I, A.M.S) := ⟨A.tseg 0 ℓ₀ 0⟩
  have hharc : ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, A.M.HArc l (A.tseg l ℓ n) := fun ℓ hℓ n hn =>
    A.tseg_arc l hl ℓ n hn
  let Good : B.Arc → Λ → ℕ → C(I, A.M.S) → Prop := fun α ℓ n a => ℓ ∈ R ∧ n < A.tlen l ℓ ∧
    (a = A.tseg l ℓ n ∨ a = revp (A.tseg l ℓ n)) ∧ A.M.comp l (a 0) = v₀ ∧ A.M.comp l (a 1) ∈ (A.K.blocks l).verts Q ∧
    Hom (A.M.Fl 0) ((A.M.it l).comp a) (A.mark α) ∧ C.W l ℓ n + 2 ≤ κ * (B.X α + 2) ∧ η * w / 3 ≤ B.X α
  have hgood : ∀ ℓ ∈ R, ∀ n < A.tlen l ℓ, edge A l ℓ n ∈ (A.K.blocks l).flag v₀ Q → ∃ α a, Good α ℓ n a := by
    rintro ℓ hℓ n hn ⟨u, hu, -, he⟩
    obtain ⟨α, h1, h2, h3⟩ := C.proj ℓ hℓ l hl n hn
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨α, _, hℓ, hn, Or.inl rfl, e1, e2 ▸ hu, h1, h2, h3⟩
    · refine ⟨B.rev α, _, hℓ, hn, Or.inr rfl, by simpa using e2, by simpa [e1] using hu, ?_, ?_, ?_⟩
      · exact h1.revp.trans (A.mark_rev α).symm
      · rwa [B.X_rev]
      · rwa [B.X_rev]
  have hG : ∀ {α ℓ n a}, Good α ℓ n a → A.M.HArc l a ∧ A.M.Aligned l a := by
    rintro α ℓ n a ⟨h1, h2, h3, -⟩
    rcases h3 with rfl | rfl
    · exact ⟨hharc ℓ h1 n h2, hal ℓ h1 n h2⟩
    · exact ⟨(hharc ℓ h1 n h2).revp, (hal ℓ h1 n h2).revp⟩
  let F : Finset B.Arc := Finset.univ.filter fun α => ∃ ℓ n a, Good α ℓ n a
  have hF : ∀ α ∈ F, ∃ ℓ n a, Good α ℓ n a := fun α hα => (Finset.mem_filter.1 hα).2
  -- the images start at one end
  have hsrc : ∀ α ∈ F, ∀ β ∈ F, B.asrc α = B.asrc β := by
    intro α hα β hβ
    obtain ⟨ℓ, n, a, hg⟩ := hF α hα
    obtain ⟨ℓ', n', a', hg'⟩ := hF β hβ
    have ha := (hG hg).1.2.1
    have ha' := (hG hg').1.2.1
    have m1 := A.M.mem_comp ha
    have m2 := A.M.mem_comp ha'
    have hD : A.M.Dl l = A.M.it l ⁻¹' A.M.Dl 0 := by have := A.M.Dl_add l 0; rwa [zero_add] at this
    rw [hg.2.2.2.1] at m1
    rw [hg'.2.2.2.1] at m2
    have hpre : IsPreconnected (A.M.it l '' v₀) := by
      rw [← hg.2.2.2.1]
      exact isPreconnected_connectedComponentIn.image _ (A.M.it l).continuous.continuousOn
    have hsub : A.M.it l '' v₀ ⊆ A.M.Dl 0 := by
      rw [← hg.2.2.2.1, image_subset_iff, ← hD]; exact connectedComponentIn_subset _ _
    obtain ⟨j, hj⟩ := A.M.mem_D0.1 (hsub (mem_image_of_mem _ m1))
    have hj' := A.M.conn_D hpre hsub (mem_image_of_mem _ m1) hj (mem_image_of_mem _ m2)
    have e1 := A.M.D_index (A.M.hom_D hg.2.2.2.2.2.1 hj) (A.mark_src α)
    have e2 := A.M.D_index (A.M.hom_D hg'.2.2.2.2.2.1 hj') (A.mark_src β)
    exact e1.symm.trans e2
  have hsum : ∑ α ∈ F, B.X α ≤ κ * w := by
    rcases F.eq_empty_or_nonempty with h | ⟨β, hβ⟩
    · rw [h, Finset.sum_empty]; positivity
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter fun α => B.asrc α = B.asrc β)
        (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsrc α hα β hβ⟩) fun α _ _ => B.X_nonneg α).trans ?_
      have h1 := B.inc_le (B.asrc β)
      have h2 := B.lw_le (B.asrc β)
      have h3 := B.V_nonneg (B.asrc β)
      linarith
  have hcard : (#F : ℝ) * η ≤ 3.15 := by
    have h1 : (#F : ℝ) * (η * w / 3) ≤ ∑ α ∈ F, B.X α := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun α hα => ?_
      obtain ⟨ℓ, n, a, hg⟩ := hF α hα
      exact hg.2.2.2.2.2.2.2
    have h2 : ((#F : ℝ) * η) * w ≤ 3.15 * w := by nlinarith
    exact le_of_mul_le_mul_right h2 hw0
  have hcard' : (#F : ℝ) ≤ 0.0315 * w := by
    have h1 : ((#F : ℝ)) * 100 ≤ (#F : ℝ) * (η * w) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    have h2 : (#F : ℝ) * η * w ≤ 3.15 * w := mul_le_mul_of_nonneg_right hcard hw0.le
    nlinarith
  choose! ℓ₁ n₁ a₁ hg₁ using hF
  choose! ρ h1 h2 h3 using fun α (hα : α ∈ F) => C.test l hl (ℓ₁ α) (hg₁ α hα).1 (n₁ α) (hg₁ α hα).2.1
  obtain ⟨ρ', h4, h5, h6⟩ := exists_sup_metric F ρ h1 (fun α => 1.1 * (C.W l (ℓ₁ α) (n₁ α) + 2) + 1)
    (fun α _ => by have := C.W_nonneg l (ℓ₁ α) (n₁ α); positivity) h2
  refine ⟨ρ', h4, h5.trans (ENNReal.ofReal_le_ofReal ?_), fun ℓ hℓ n hn he => ?_⟩
  · calc ∑ α ∈ F, (1.1 * (C.W l (ℓ₁ α) (n₁ α) + 2) + 1) ≤ ∑ α ∈ F, (1.1 * (κ * (B.X α + 2)) + 1) :=
          Finset.sum_le_sum fun α hα => by linarith [(hg₁ α hα).2.2.2.2.2.2.1]
      _ = 1.1 * κ * ∑ α ∈ F, B.X α + (2.2 * κ + 1) * #F := by
          rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : ∀ α, 1.1 * (κ * (B.X α + 2)) = 1.1 * κ * B.X α + 2.2 * κ := fun α => by ring
          simp only [this]
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1.1 * κ * (κ * w) + (2.2 * κ + 1) * (0.0315 * w) := by gcongr
      _ ≤ 2 * w := by
          have : κ * κ ≤ 1.1025 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this hw0.le, mul_le_mul_of_nonneg_right hκ' hw0.le]
  · obtain ⟨α, a, hg⟩ := hgood ℓ hℓ n hn he
    have hα : α ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, ℓ, n, a, hg⟩
    have hg' := hg₁ α hα
    have hh : Hom (A.M.Fl l) a (a₁ α) := A.K.flag_inj l Q a (a₁ α) (hG hg).1 (hG hg).2 (hG hg').1 (hG hg').2
      (hg.2.2.2.1.trans hg'.2.2.2.1.symm) (hg.2.2.2.1 ▸ hv) hg.2.2.2.2.1 hg'.2.2.2.2.1
      (hg.2.2.2.2.2.1.trans hg'.2.2.2.2.2.1.symm)
    have hU : HomU (A.M.Fl l) (A.tseg l ℓ n) (A.tseg l (ℓ₁ α) (n₁ α)) := by
      rcases hg.2.2.1 with e | e <;> rcases hg'.2.2.1 with e' | e' <;> rw [e, e'] at hh
      · exact Or.inl hh
      · exact Or.inr hh
      · have := hh.revp; rw [revp_revp] at this; exact Or.inr this
      · have := hh.revp; rw [revp_revp, revp_revp] at this; exact Or.inl this
    exact (h3 α hα ℓ hℓ n hn hU).trans (flow.len_mono fun y => h6 α hα y)


include A flow C

/-- The mass for one actual base marked class, at arbitrary flag depth
e. The retained projection assumptions are precisely the analytic
outputs of the width-truncation step, not assumptions of alignment. -/
theorem mass_arc_le [IsFiniteMeasure μ] (hc : 0<η) (hw : 100≤η*w)
    (e : ℕ) (he : 1≤e) (hN : p*e+3*p≤N) (β : B.Arc) :
    μ.real {ℓ∈R | A.arc ℓ=β} ≤ 2*κ*w/(2:ℝ)^e := by
  have hκ := B.κ_ge
  have hw0 := B.w_pos
  rcases {ℓ∈R | A.arc ℓ=β}.eq_empty_or_nonempty with h|⟨ℓ₀,hℓ₀,hβ₀⟩
  · rw [h];simp only [measureReal_empty];positivity
  have hproj : ∀ ℓ∈R,∀ t≤N,∀ n<A.tlen t ℓ,∃ α,
      Hom (A.M.Fl 0) ((A.M.it t).comp (A.tseg t ℓ n)) (A.mark α) :=
    fun ℓ hℓ t ht n hn=>(C.proj ℓ hℓ t ht n hn).imp fun α h=>h.1
  let l := p*e
  have hl : l≤N := by dsimp [l];omega
  have hal : ∀ ℓ∈R,∀ n<A.tlen l ℓ,A.M.Aligned l (A.tseg l ℓ n) :=
    fun ℓ hℓ n hn=>A.retained_aligned_local ℓ (hproj ℓ hℓ) l hN n hn
  have hβ := A.retained_base_aligned (by omega) ℓ₀ (hproj ℓ₀ hℓ₀)
  rw [hβ₀] at hβ
  let v := A.M.comp l (A.mark β 0)
  let v' := A.M.comp l (A.mark β 1)
  let q := (A.M.H l).dist v v'
  have hdist : 2^e≤q := A.K.dist e he (A.mark β) (A.mark_arc β) hβ
  have hq : 0<q := (pow_pos (by decide : 0<(2:ℕ)) e).trans_le hdist
  have hdr := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.1 hq.ne'
  obtain ⟨x,Q,hQ,hdis,hFlag⟩ := exists_flags' (A.K.blocks l) hdr.2 hdr.1
  have hwalk : ∀ ℓ∈R,A.arc ℓ=β→∀ i<q,∃ n<A.tlen l ℓ,
      edge A l ℓ n∈(A.K.blocks l).flag (x i) (Q i) := by
    intro ℓ hℓ hEq i hi
    obtain ⟨u,hU⟩ := A.retained_whole_walk l hN ℓ (hproj ℓ hℓ)
    have hE0 : A.M.comp l (A.mark (A.arc ℓ) 0)=v := by rw [hEq]
    have hE1 : A.M.comp l (A.mark (A.arc ℓ) 1)=v' := by rw [hEq]
    obtain ⟨f,hf,hF⟩ := hFlag (u.copy hE0 hE1) i hi
    rw [SimpleGraph.Walk.edges_copy] at hf
    obtain ⟨n,hn,rfl⟩ := hU f hf
    exact ⟨n,hn,hF⟩
  choose! ρ h₁ h₂ h₃ using fun i (hi : i∈Finset.range q)=>
    flag_metric A flow C hc hw hl hal (x i) (Q i) (hQ i (Finset.mem_range.1 hi))
  obtain ⟨σ,hσ,hArea,hDom⟩ := exists_sup_metric (Finset.range q) ρ h₁
    (fun _=>2*w) (fun _ _=>by positivity) h₂
  have hL : ∀ ℓ∈{ℓ∈R | A.arc ℓ=β},(q:ℝ≥0∞)≤flow.len σ ℓ (Ioo 0 1) := by
    rintro ℓ ⟨hℓ,hEq⟩
    choose! n hn hFlag' using hwalk ℓ hℓ hEq
    calc (q:ℝ≥0∞)=∑ _i∈Finset.range q,1 := by simp
      _≤∑ i∈Finset.range q,flow.len σ ℓ (C.tpiece l ℓ (n i)) :=
        Finset.sum_le_sum fun i hi=>(h₃ i hi ℓ hℓ (n i) (hn i (Finset.mem_range.1 hi))
          (hFlag' i (Finset.mem_range.1 hi))).trans (flow.len_mono fun y=>hDom i hi y)
      _≤_ := flow.sum_len_le _ (fun i _=>C.tpiece_meas _ _ _) (fun i hi j hj hij=>by
        have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
        have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
        refine C.tpiece_disj l ℓ _ _ (hn i hi') (hn j hj') fun h=>?_
        have hh := hFlag' i hi'
        rw [h] at hh
        exact Set.disjoint_left.1 (hdis i hi' j hj' hij) hh (hFlag' j hj'))
        (fun i _=>C.tpiece_sub _ _ _)
  have hmain := (flow.length_area hσ hL).trans (mul_le_mul_right hArea _)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_mul (by linarith)] at hmain
  have h7 : (q:ℝ)^2*μ.real {ℓ∈R | A.arc ℓ=β}≤κ*(q*(2*w)) := by
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hmain
    simpa [ENNReal.toReal_mul,Measure.real] using this
  have h8 : (q:ℝ)*μ.real {ℓ∈R | A.arc ℓ=β}≤2*κ*w := by
    refine le_of_mul_le_mul_left ?_ hq0
    linarith [h7]
  have h9 : (2:ℝ)^e≤(q:ℝ) := by exact_mod_cast hdist
  have h10 : 0≤μ.real {ℓ∈R | A.arc ℓ=β} := measureReal_nonneg
  refine (le_div_iff₀ (by positivity)).2 ?_
  nlinarith [mul_le_mul_of_nonneg_right h9 h10]

theorem mass_retained_le [IsFiniteMeasure μ] (hc : 0<η) (hw : 100≤η*w)
    (e : ℕ) (he : 1≤e) (hN : p*e+3*p≤N) :
    μ.real R≤(p:ℝ)*w*(6*κ/(2:ℝ)^e) := by
  let U : Finset B.Arc := Finset.univ.filter fun β=>∃ ℓ∈R,A.arc ℓ=β
  have hU : U.card≤3*p := by
    have h1 : U.card≤Fintype.card (SegmentAlign.Un B) := by
      rw [←Finset.card_univ]
      refine Finset.card_le_card_of_injOn SegmentAlign.un (fun _ _=>Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro α hα β hβ h
      obtain ⟨ℓ,hℓ,rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hα)).2
      obtain ⟨ℓ',hℓ',rfl⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hβ)).2
      rcases SegmentAlign.un_eq.1 h with h|h
      · exact h.symm
      · exact (C.arc_or ℓ hℓ ℓ' hℓ' h).elim
    exact h1.trans A.card_un
  have hcov : R⊆⋃ β∈U,{ℓ∈R | A.arc ℓ=β} := fun ℓ hℓ=>
    mem_iUnion₂.2 ⟨A.arc ℓ,Finset.mem_filter.2 ⟨Finset.mem_univ _,ℓ,hℓ,rfl⟩,hℓ,rfl⟩
  calc μ.real R≤μ.real (⋃ β∈U,{ℓ∈R | A.arc ℓ=β}) := measureReal_mono hcov (measure_ne_top _ _)
    _≤∑ β∈U,μ.real {ℓ∈R | A.arc ℓ=β} := measureReal_biUnion_finset_le _ _
    _≤(p:ℝ)*w*(6*κ/(2:ℝ)^e) := retained_mass_upper U
      (fun β=>μ.real {ℓ∈R | A.arc ℓ=β}) (by have:=B.κ_ge;positivity) B.w_pos.le hU
      (fun β _=>mass_arc_le A flow C hc hw e he hN β)

/-- The marked primitive amplification lower bound with degree-specific
horizon. This closes the measured retained upper bound against the
four-loss lower bound, keeping the genuine analytic and geometric
loss estimates explicitly visible as the remaining inputs. -/
theorem primitive_width_from_marked_retention [IsFiniteMeasure μ] {d : ℕ} (hd : 2≤d)
    (hη : 0<η) (hw : 100≤η*w) (hN : p*horizon d≤N)
    (hlw : ∀ i,w/((d:ℝ)*κ)≤B.lw i) (hW : 0≤Wout)
    (K₀ : ℝ) (hK₀ : Cerr/2≤K₀) (hK₀' : 1/2≤K₀)
    (loss K : Fin 4→ℝ) (hK : ∀ i,0≤K i)
    (hloss : ∀ i,loss i≤eta d*((p:ℝ)*w)+K i*((p:ℝ)+Wout))
    (hMass : B.horiz-∑ i,loss i≤μ.real R) :
    widthConstant d (K₀+∑ i,K i)*((p:ℝ)*w)-(p:ℝ)≤Wout := by
  have hp0 : (0:ℝ)≤p := Nat.cast_nonneg _
  have hκ := B.κ_ge
  have hκ' : κ≤21/20 := by linarith [B.κ_le]
  have hw0 := B.w_pos
  have hKpos : 0<K₀+∑ i,K i := by
    have hsum : 0≤∑ i,K i := Finset.sum_nonneg fun i _=>hK i
    linarith
  have hηpos : 0<η := hη
  have hdep : 1≤flagDepth d := by
    by_contra h
    have he : flagDepth d=0 := by omega
    have h' := flagDepth_enough d
    rw [he,pow_zero] at h'
    omega
  have hNh : p*flagDepth d+3*p≤N := by
    unfold horizon at hN
    rw [Nat.mul_add,Nat.mul_comm p 3,Nat.add_comm] at hN
    exact hN
  have hh := B.horiz_ge (d:=d) (by omega) hlw
  have hh' : (p:ℝ)*w/(2*(d:ℝ)*κ)-K₀*((p:ℝ)+Wout)≤B.horiz := by
    nlinarith [mul_le_mul_of_nonneg_right hK₀ hp0,mul_le_mul_of_nonneg_right hK₀' hW]
  have hl := retained_mass_lower (d:=d) B.horiz (μ.real R) loss K hh' hloss hMass
  have hu := mass_retained_le A flow C hηpos hw (flagDepth d) hdep hNh
  exact width_lower_from_interfaces (d:=d) (κ:=κ) (P:=p) (w:=w) (m:=μ.real R)
    (E:=(K₀+∑ i,K i)*((p:ℝ)+Wout)) (W:=Wout) (K:=K₀+∑ i,K i)
    (by omega) hκ hκ' (by positivity) hKpos hl hu le_rfl


end
end GeneralMultibrot.PrimitiveMeasuredRetention
