/- Joint parameter/depth continuity for the genuine captured tails.
Port of Kurik Transport123 §5; actual degree-d moving fiber root
continuation replaces the quadratic section. -/
module
public import GeneralMultibrot.UnboundedActualCapturedTails
public import GeneralMultibrot.UnboundedActualTailRootHolo
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualCapturePersist
open GeneralMultibrot.UnboundedActualTailRootHolo
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCapturedTailContinuity
set_option maxHeartbeats 2600000

section Tail
variable {Dg n N M j:ℕ} {S:Set ℂ} {c α:ℂ→ℂ} {y:Bool→ℝ→ℂ→ℂ}
  {U:ℂ→Set ℂ} {g:ℂ→ℂ→ℂ}
variable (B:TailInput Dg n N M j S c α y U g)
variable (hSo:IsOpen S) (hSc:Convex ℝ S)
include B hSo hSc

/-- one turn more: if the tail is jointly continuous down to depth `D`, it is so down to `D + n`, "by simple inversion along the arcs" -/
lemma tail_cont_step (σ : Bool) {D : ℝ} (hD : ((j + 2) * n : ℕ) ≤ D) (h : ContinuousOn (fun q : ℂ × ℝ => tail n y g j σ q.2 q.1) (S ×ˢ Ioo 0 D)) :
    ContinuousOn (fun q : ℂ × ℝ => tail n y g j σ q.2 q.1) (S ×ˢ Ioo 0 (D + n)) := by
  have hjN:=B.hj
  rcases S.eq_empty_or_nonempty with hS0 | ⟨a, ha⟩
  · rw [hS0, empty_prod]; exact continuousOn_empty _
  have hn : (0 : ℝ) < n := by exact_mod_cast B.hn
  have hjn : (0 : ℝ) ≤ j * n := by positivity
  have hD' : ((j : ℝ) + 2) * n ≤ D := by push_cast at hD; exact hD
  have hV : IsOpen (S ×ˢ Ioo (0 : ℝ) D) := hSo.prod isOpen_Ioo
  have hψ : ContinuousOn c S := B.c_holo.continuousOn
  have hav:∀ q∈S ×ˢ Ioo (0:ℝ) D,tail n y g j σ q.2 q.1∉criticalValueSet Dg (c q.1) n:=by
    intro q hq
    apply not_mem_criticalValueSet_iff.2
    intro l hl hln
    exact tail_ne_z B σ hq.1 hq.2.1 (by omega) (hln.trans B.hnM)
  set d₁ : ℝ := j * n + n / 2 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  have hd₁D : d₁ < D := by nlinarith
  obtain ⟨G,g1,g2,g3⟩:=actual_continuous_iterate_root B.hd n hV (hSc.prod (convex_Ioo _ _))
    (c:=fun q=>c q.1) (hψ.comp continuousOn_fst fun q hq=>hq.1) h hav
    (a:=(a,d₁)) ⟨ha,hd₁0,hd₁D⟩ (x:=tail n y g j σ (d₁+n) a)
    (tail_back B σ ha hd₁0)
  have hNn : ((j : ℝ) + 2) * n ≤ ((N + 2) * n : ℕ) := by
    push_cast; have : (j : ℝ) ≤ N := by exact_mod_cast B.hj
    gcongr
  -- at depth `d₁`, along the parameters
  have k1 : ∀ μ ∈ S, G (μ, d₁) = tail n y g j σ (d₁ + n) μ := by
    have hkn : ∀ μ ∈ S, tail n y g j σ (d₁ + n) μ = y σ (d₁ + n) μ := fun μ hμ => tail_known B σ hμ (le_trans (by rw [hd₁]; nlinarith) hNn)
    have h1 : ContinuousOn (fun μ => tail n y g j σ (d₁ + n) μ) S :=
      ((B.y_holo σ (d₁ + n) ⟨by positivity, le_trans (by rw [hd₁]; nlinarith) hNn⟩)).continuousOn.congr hkn
    exact moving_iterate_roots_eqOn B.hd n hSc.isPreconnected hψ
      (g:=fun μ=>tail n y g j σ d₁ μ)
      (g1.comp (by fun_prop) fun μ hμ=>⟨hμ,hd₁0,hd₁D⟩) h1
      (fun μ hμ=>g3 (μ,d₁) ⟨hμ,hd₁0,hd₁D⟩)
      (fun μ hμ=>tail_back B σ hμ hd₁0)
      (fun μ hμ=>hav (μ,d₁) ⟨hμ,hd₁0,hd₁D⟩) ha g2
  -- along the depth
  have k2 : ∀ μ ∈ S, ∀ d ∈ Ioo 0 D, G (μ, d) = tail n y g j σ (d + n) μ := fun μ hμ d hd => by
    have hGc : ContinuousOn (fun d => G (μ, d)) (Ioo 0 D) := g1.comp (by fun_prop) fun d hd => ⟨hμ, hd⟩
    have hTc : ContinuousOn (fun d => tail n y g j σ d μ) (Ioo 0 D) := h.comp (f := fun d => (μ, d)) (by fun_prop) fun d hd => ⟨hμ, hd⟩
    have huse : ∀ A ⊆ Ioo 0 D, IsPreconnected A → d₁ ∈ A → d ∈ A → ContinuousOn (fun d => tail n y g j σ (d + n) μ) A → G (μ, d) = tail n y g j σ (d + n) μ := fun A hA hAc h1 h2 hc =>
      moving_iterate_roots_eqOn B.hd n hAc (c:=fun _=>c μ)
        (g:=fun t=>tail n y g j σ t μ)
        continuousOn_const (hGc.mono hA) hc
        (fun t ht=>g3 (μ,t) ⟨hμ,hA ht⟩)
        (fun t ht=>tail_back B σ hμ (hA ht).1)
        (fun t ht=>hav (μ,t) ⟨hμ,hA ht⟩) h1 (k1 μ hμ) h2
    rcases le_total d d₁ with h1 | h1
    · have hb : ∀ x ∈ Ioc 0 d₁, x + n ≤ ((N + 2) * n : ℕ) := fun x hx => le_trans (by have := hx.2; rw [hd₁] at this; nlinarith) hNn
      refine huse (Ioc 0 d₁) (fun x hx => ⟨hx.1, hx.2.trans_lt hd₁D⟩) isPreconnected_Ioc ⟨hd₁0, le_rfl⟩ ⟨hd.1, h1⟩ ?_
      exact (((B.rays μ hμ).cont σ).comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], hb x hx⟩).congr fun x hx => tail_known B σ hμ (hb x hx)
    · have hj1 : ∀ x ∈ Ico d₁ D, ((j * n : ℕ) : ℝ) ≤ x := fun x hx => by have := hx.1; rw [hd₁] at this; push_cast; linarith
      refine huse (Ico d₁ D) (fun x hx => ⟨hd₁0.trans_le hx.1, hx.2⟩) isPreconnected_Ico ⟨le_rfl, hd₁D⟩ ⟨h1, hd.2⟩ ?_
      exact ((B.capture μ hμ).cont.comp (hTc.mono fun x (hx : x ∈ Ico d₁ D) => ⟨hd₁0.trans_le hx.1, hx.2⟩) fun x hx => tail_mem B σ hμ (hj1 x hx)).congr
        fun x hx => tail_succ B σ hμ (hj1 x hx)
  -- glue
  have k3 : ContinuousOn (fun q : ℂ × ℝ => tail n y g j σ q.2 q.1) (S ×ˢ Ioo (n : ℝ) (D + n)) := by
    refine (g1.comp (f := fun q : ℂ × ℝ => (q.1, q.2 - n)) (by fun_prop) fun q (hq : q ∈ S ×ˢ Ioo (n : ℝ) (D + n)) => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩).congr fun q hq => ?_
    simp only [Function.comp]
    rw [k2 q.1 hq.1 _ ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, sub_add_cancel]
  have k4 := h.union_of_isOpen k3 hV (hSo.prod isOpen_Ioo)
  refine k4.mono ?_
  rintro ⟨μ, d⟩ ⟨h1, h2⟩
  rcases lt_or_ge d D with h3 | h3
  · exact Or.inl ⟨h1, h2.1, h3⟩
  · exact Or.inr ⟨h1, by nlinarith [h2.1], h2.2⟩

/-- the tails are jointly continuous in the parameter and the depth -/
theorem tail_cont (σ : Bool) : ContinuousOn (fun q : ℂ × ℝ => tail n y g j σ q.2 q.1) (S ×ˢ Ioi 0) := by
  have hjN:=B.hj
  have hn : (0 : ℝ) < n := by exact_mod_cast B.hn
  have key : ∀ i : ℕ, ContinuousOn (fun q : ℂ × ℝ => tail n y g j σ q.2 q.1) (S ×ˢ Ioo (0 : ℝ) (((j + 2) * n : ℕ) + i * n)) := fun i => by
    induction i with
    | zero =>
      have h1 : ∀ q ∈ S ×ˢ Ioo (0 : ℝ) (((j + 2) * n : ℕ) + (0 : ℕ) * n), q.2 ≤ ((N + 2) * n : ℕ) := fun q hq => by
        have h2 := hq.2.2
        have h3 : (((j + 2) * n : ℕ) : ℝ) ≤ ((N + 2) * n : ℕ) := by exact_mod_cast Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.cast_zero, zero_mul, add_zero] at h2; linarith
      exact ((B.y_joint σ).mono fun q (hq : q ∈ S ×ˢ Ioo (0 : ℝ) (((j + 2) * n : ℕ) + (0 : ℕ) * n)) => ⟨hq.1, hq.2.1.le, h1 q hq⟩).congr fun q hq => tail_known B σ hq.1 (h1 q hq)
    | succ i ih =>
      have := tail_cont_step B hSo hSc σ (le_add_of_nonneg_right (by positivity)) ih
      rwa [show (((j + 2) * n : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) * n = ((j + 2) * n : ℕ) + i * n + n by push_cast; ring]
  rintro ⟨μ, d⟩ ⟨h1, h2⟩
  obtain ⟨i, hi⟩ := exists_nat_gt (d / n)
  rw [div_lt_iff₀ hn] at hi
  have h3 : d < ((j + 2) * n : ℕ) + i * n := by have : (0 : ℝ) ≤ ((j + 2) * n : ℕ) := Nat.cast_nonneg _; linarith
  exact ((key i).continuousAt ((hSo.prod isOpen_Ioo).mem_nhds ⟨h1, h2, h3⟩)).continuousWithinAt

/-- Every arbitrary-depth ray profile is holomorphic in the true
parameter. Continuous choice and exact root uniqueness exclude
branch changes, even where the selected local inverse varies. -/
theorem tail_holo (σ:Bool){z:ℝ}(hz:0<z):
    DifferentiableOn ℂ (tail n y g j σ z) S:=by
  have hnR:0<(n:ℝ):=by exact_mod_cast B.hn
  obtain ⟨m,z₀,hz₀,hz₀n,he⟩:∃m:ℕ,∃z₀:ℝ,0<z₀∧z₀≤n∧z=z₀+m*n:=by
    let m:=⌈z/n⌉₊-1
    have hm:0<⌈z/n⌉₊:=Nat.ceil_pos.2 (div_pos hz hnR)
    have hceil:((⌈z/n⌉₊:ℕ):ℝ)<z/n+1:=Nat.ceil_lt_add_one (by positivity)
    refine ⟨m,z-m*n,?_,?_,by ring⟩
    · have hle:(m:ℝ)<z/n:=by dsimp[m];rw [Nat.cast_sub (by omega:1≤⌈z/n⌉₊)];linarith
      exact sub_pos.2 ((lt_div_iff₀ hnR).1 hle)
    · have hle:=Nat.le_ceil (z/n)
      rw [div_le_iff₀ hnR] at hle
      have hmE:(m:ℝ)+1=⌈z/n⌉₊:=by dsimp[m];rw [Nat.cast_sub (by omega:1≤⌈z/n⌉₊)];ring
      nlinarith [hmE,hle]
  subst z
  have hcT:∀z:ℝ,0<z→ContinuousOn (tail n y g j σ z) S:=fun z hz=>
    (tail_cont B hSo hSc σ).comp (f:=fun μ:ℂ=>(μ,z)) (by fun_prop) (fun μ hμ=>⟨hμ,hz⟩)
  induction m with
  |zero=>
    have hb:z₀≤((N+2)*n:ℕ):=hz₀n.trans (by push_cast;nlinarith)
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact (B.y_holo σ z₀ ⟨hz₀.le,hb⟩).congr (fun μ hμ=>tail_known B σ hμ hb)
  |succ m ih=>
    have hPos:0<z₀+(m:ℝ)*n:=by positivity
    rw [show z₀+((m+1:ℕ):ℝ)*n=z₀+(m:ℝ)*n+n by push_cast;ring]
    exact actual_root_holo_of_continuous B.hd hSo hSc B.c_holo (ih hPos) (hcT _ (by positivity))
      (fun μ hμ=>not_mem_criticalValueSet_iff.2 fun l hl hln=>
        tail_ne_z B σ hμ hPos (by omega) (hln.trans B.hnM))
      (fun μ hμ=>tail_back B σ hμ hPos)

end Tail
end GeneralMultibrot.UnboundedActualCapturedTailContinuity
