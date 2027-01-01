/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Genuine degree-independent adjacent-arm sector geometry in the disk,
from MLC/Sectors.lean pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
No multiplication degree enters the logarithmic sector proof. -/
module
public import GeneralMultibrot.ActualArcOrderCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder
namespace GeneralMultibrot.UnboundedLiftSectorTopology
set_option maxHeartbeats 2000000
lemma below_congr {g d g' d' : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (hg' : Arc g') (hd' : Arc d') (h : Dis g d) (e1 : ∀ᶠ s in atBot, g' s = g s)
    (e2 : ∀ᶠ s in atBot, d' s = d s) (hb : Below g d) : Below g' d' :=
  hb.map (G := id) (R := 0) hg hd hg' hd' h (fun z w _ _ => by simp) e1 e2

/-- an arc, continued by another path after the time `s₀` -/
lemma exists_extend {g : ℝ → ℂ} (hg : Arc g) (s₀ : ℝ) {L : ℝ → ℂ} (hL : Continuous L) (h0 : L 0 = g s₀) :
    ∃ g', Arc g' ∧ (∀ s ≤ s₀, g' s = g s) ∧ ∀ s, s₀ ≤ s → g' s = L (s - s₀) := by
  have e1 : ∀ s ≤ s₀, g (min s s₀) + (L (max (s - s₀) 0) - L 0) = g s := fun s hs => by
    rw [min_eq_left hs, max_eq_right (by linarith), sub_self, add_zero]
  refine ⟨fun s => g (min s s₀) + (L (max (s - s₀) 0) - L 0), ⟨?_, ?_⟩, e1, fun s hs => ?_⟩
  · have := hg.cont; fun_prop
  · refine hg.bot.congr' ?_
    filter_upwards [eventually_le_atBot s₀] with s hs
    simp only [e1 s hs]
  · simp only [min_eq_right hs, max_eq_left (sub_nonneg.2 hs), h0]; ring

/-- the order of two arcs in the disk is that of their ends -/
lemma below_of_end {a b : ℝ → ℂ} (ha : Arc a) (hb : Arc b) (ha1 : ∀ s, (a s).re < 0) (hb1 : ∀ s, (b s).re < 0) (d : Dis a b) {x y : ℝ}
    (la : Tendsto a atTop (𝓝 (x * I))) (lb : Tendsto b atTop (𝓝 (y * I))) (hxy : x < y) : Below a b := by
  have hre : ∀ {c : ℝ → ℂ} {z : ℝ} (r : ℝ), Tendsto c atTop (𝓝 (z * I)) → r < 0 → ∀ᶠ t in atTop, r < (c t).re := fun {c z} r hc hr =>
    ((continuous_re.tendsto _).comp hc).eventually_const_lt (by simpa using hr)
  have him : ∀ {c : ℝ → ℂ} {z : ℝ}, Tendsto c atTop (𝓝 (z * I)) → Tendsto (fun s => (c s).im) atTop (𝓝 z) := fun {c z} hc => by
    have h1 := (continuous_im.tendsto _).comp hc
    rwa [show ((z : ℂ) * I).im = z by simp] at h1
  rcases below_or ha hb d with h | h
  · exact h
  · have := h.le_end hb ha d.symm (fun s => by
      filter_upwards [hre _ lb (hb1 s), hre _ lb (ha1 s), hre _ la (hb1 s), hre _ la (ha1 s)] with t c1 c2 c3 c4 using ⟨c1, c2, c3, c4⟩) (him lb) (him la)
    linarith

/-- **The sector between two arcs of the disk.** `g` is an arc from the origin between the arcs `a` and `b`, which end at the points `e^{ix}` and `e^{iy}` of
the circle. The radius from a point of `g` outwards meets `a` or `b`, or ends on the arc of the circle between `e^{ix}` and `e^{iy}`. -/
lemma sector_end {a g b : ℝ → ℂ} {x y : ℝ} (ha : Arc a) (hg : Arc g) (hb : Arc b) (ha1 : ∀ s, (a s).re < 0) (hg1 : ∀ s, (g s).re < 0)
    (hb1 : ∀ s, (b s).re < 0) (la : Tendsto a atTop (𝓝 (x * I))) (lb : Tendsto b atTop (𝓝 (y * I))) (d1 : Dis a g) (d2 : Dis g b)
    (b1 : Below a g) (b2 : Below g b) (s₀ : ℝ) : ∃ r : ℝ, 1 ≤ r ∧ ((∃ t, (r : ℂ) * exp (g s₀) = exp (a t)) ∨ (∃ t, (r : ℂ) * exp (g s₀) = exp (b t)) ∨
      ∃ θ : ℝ, x ≤ θ ∧ θ ≤ y ∧ (r : ℂ) * exp (g s₀) = exp (θ * I)) := by
  set L : ℝ → ℂ := fun u => (((g s₀).re * Real.exp (-u) : ℝ) : ℂ) + (g s₀).im * I with hL
  have hLre : ∀ u, (L u).re = (g s₀).re * Real.exp (-u) := fun u => by
    simp only [hL, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; ring
  have eg := re_add_im (g s₀)
  obtain ⟨g', hg', e1, e2⟩ := exists_extend hg s₀ (L := L) (by fun_prop) (by simp [hL])
  have hrad : ∀ u, 0 ≤ u → ∃ r : ℝ, 1 ≤ r ∧ (r : ℂ) * exp (g s₀) = exp (L u) := fun u hu => by
    refine ⟨Real.exp ((g s₀).re * Real.exp (-u) - (g s₀).re), Real.one_le_exp ?_, ?_⟩
    · have := Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
      nlinarith [hg1 s₀]
    · rw [ofReal_exp, ← exp_add]; congr 1
      simp only [hL]; push_cast; linear_combination -eg
  have hneg : ∀ s, (g' s).re < 0 := fun s => by
    rcases le_total s s₀ with h | h
    · rw [e1 s h]; exact hg1 s
    · rw [e2 s h, hLre]; exact mul_neg_of_neg_of_pos (hg1 s₀) (Real.exp_pos _)
  by_cases h1 : Dis a g'
  swap
  · simp only [Dis, not_forall, not_not] at h1
    obtain ⟨t, s, h⟩ := h1
    rcases le_total s s₀ with h2 | h2
    · rw [e1 s h2] at h; exact absurd h (d1 _ _)
    · obtain ⟨r, hr, hr'⟩ := hrad (s - s₀) (by linarith)
      exact ⟨r, hr, Or.inl ⟨t, by rw [hr', h, e2 s h2]⟩⟩
  by_cases h2 : Dis g' b
  swap
  · simp only [Dis, not_forall, not_not] at h2
    obtain ⟨s, t, h⟩ := h2
    rcases le_total s s₀ with h2 | h2
    · rw [e1 s h2] at h; exact absurd h (d2 _ _)
    · obtain ⟨r, hr, hr'⟩ := hrad (s - s₀) (by linarith)
      exact ⟨r, hr, Or.inr (Or.inl ⟨t, by rw [hr', ← h, e2 s h2]⟩)⟩
  have hev : ∀ᶠ s in atBot, g' s = g s := by filter_upwards [eventually_le_atBot s₀] with s hs using e1 s hs
  have b1' := below_congr ha hg ha hg' d1 (Eventually.of_forall fun _ => rfl) hev b1
  have b2' := below_congr hg hb hg' hb d2 hev (Eventually.of_forall fun _ => rfl) b2
  have lg : Tendsto g' atTop (𝓝 (((g s₀).im : ℝ) * I)) := by
    have h3 : Tendsto (fun s : ℝ => L (s - s₀)) atTop (𝓝 ((((g s₀).re * 0 : ℝ) : ℂ) + (g s₀).im * I)) := by
      refine Tendsto.add_const _ ((continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_))
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-s₀) tendsto_id)
    rw [mul_zero, ofReal_zero, zero_add] at h3
    exact h3.congr' (by filter_upwards [eventually_ge_atTop s₀] with s hs using (e2 s hs).symm)
  have hle : ∀ {c d : ℝ → ℂ} {z w : ℝ}, Arc c → Arc d → (∀ s, (c s).re < 0) → (∀ s, (d s).re < 0) → Dis c d → Tendsto c atTop (𝓝 (z * I)) →
      Tendsto d atTop (𝓝 (w * I)) → Below c d → z ≤ w := fun {c d z w} hc hd hc1 hd1 hcd lc ld h => by
    by_contra hlt
    exact h.not hc hd hcd (below_of_end hd hc hd1 hc1 hcd.symm ld lc (not_le.1 hlt))
  refine ⟨Real.exp (-(g s₀).re), Real.one_le_exp (by linarith [hg1 s₀]), Or.inr (Or.inr ⟨(g s₀).im, hle ha hg' ha1 hneg h1 la lg b1',
    hle hg' hb hneg hb1 h2 lg lb b2', ?_⟩)⟩
  rw [ofReal_exp, ← exp_add]; congr 1
  push_cast; linear_combination -eg

lemma good_unique {g : ℝ → ℂ} {s t : ℝ} (hs : Good g s) (ht : Good g t) (h : (g s).re = (g t).re) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (ht s h1).ne
  · exact h1
  · exact absurd h (hs t h1).ne'

/-- translates of an arc -/
lemma below_self {g : ℝ → ℂ} {a b : ℤ} (h : Below (fun s => g s + (2 * π * a : ℝ) * I) fun s => g s + (2 * π * b : ℝ) * I) : a < b := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  rw [good_add] at h1 h2
  obtain rfl := good_unique h1 h2 (by simpa using h3)
  have h5 : 2 * π * (a : ℝ) < 2 * π * b := by simpa using h4
  exact_mod_cast lt_of_mul_lt_mul_left h5 Real.two_pi_pos.le

lemma below_irrefl {g : ℝ → ℂ} : ¬ Below g g := fun h => by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  obtain rfl := good_unique h1 h2 h3
  exact lt_irrefl _ h4

/-- an arc lies between two consecutive translates of another one -/
lemma exists_strip {κ α : ℝ → ℂ} (hκ : Arc κ) (hα : Arc α) (hd : ∀ m : ℤ, Dis (fun s => κ s + (2 * π * m : ℝ) * I) α) :
    ∃ N : ℤ, Below (fun s => κ s + (2 * π * N : ℝ) * I) α ∧ Below α fun s => κ s + (2 * π * (N + 1 : ℤ) : ℝ) * I := by
  obtain ⟨s, -, t, -, h1, h2, h3⟩ := exists_good2 hκ hα 0
  have hpi := Real.two_pi_pos
  refine ⟨⌊((α t).im - (κ s).im) / (2 * π)⌋, ⟨s, t, good_add.2 h1, h2, by simpa using h3, ?_⟩, ⟨t, s, h2, good_add.2 h1, by simpa using h3.symm, ?_⟩⟩
  · have h4 := Int.floor_le (((α t).im - (κ s).im) / (2 * π))
    rw [le_div_iff₀ hpi] at h4
    refine lt_of_le_of_ne ?_ fun h => hd _ s t (Complex.ext (by simpa using h3) h)
    simp; linarith
  · have h4 := Int.lt_floor_add_one (((α t).im - (κ s).im) / (2 * π))
    rw [div_lt_iff₀ hpi] at h4
    simp; linarith



/-- A physical arc in the punctured disk, with prescribed oriented
unit-circle end, has a logarithm converging to that exact angle. -/
theorem log_to_angle {p:ℝ→ℂ} (hp:Continuous p) (h0:∀s,p s≠0)
    (hN:∀s,‖p s‖<1) (hbot:Tendsto p atBot (𝓝 0)) (θ:ℝ)
    (htop:Tendsto p atTop (𝓝 (exp (θ*Complex.I)))):
    ∃ κ:ℝ→ℂ,IsLog 0 p κ∧(∀s,(κ s).re<0)∧Tendsto κ atTop (𝓝 (θ*Complex.I)):=by
  obtain ⟨κ,hκ⟩:=exists_isLog hp h0 hbot
  have he:∀s,exp (κ s)=p s:=fun s=>by rw [hκ.eq,sub_zero]
  obtain ⟨l,hl,hL⟩:=log_tendsto hκ.arc.cont (Complex.exp_ne_zero _) (htop.congr (fun s=>(he s).symm))
  obtain ⟨n,hn⟩:=exp_eq_exp_iff_exists_int.1 hl
  let κ':ℝ→ℂ:=fun s=>κ s+(2*π*(-n:ℤ):ℝ)*Complex.I
  have hκ':IsLog 0 p κ':=hκ.add (-n)
  have hNeg:∀s,(κ' s).re<0:=by
    intro s
    have hh:=hN s
    rwa [←sub_zero (p s),←hκ'.eq,norm_exp,Real.exp_lt_one_iff] at hh
  refine ⟨κ',hκ',hNeg,?_⟩
  have hT:=hL.add_const ((2*π*(-n:ℤ):ℝ)*Complex.I)
  convert hT using 1
  rw [hn]
  push_cast
  ring

/-- Actual planar path continuing the middle arm without meeting the
two neighboring arm lifts remains in their radial sector. This
retains the genuine pair endpoints, rather than replacing the arms
by straight segments. -/
theorem adjacent_arm_radial_exit {a p b:ℝ→ℂ} {α κ β:ℝ→ℂ} {x θ y s₀:ℝ}
    (ha:IsLog 0 a α) (hp:IsLog 0 p κ) (hb:IsLog 0 b β)
    (haN:∀s,‖a s‖<1) (hpN:∀s,‖p s‖<1) (hbN:∀s,‖b s‖<1)
    (ta:Tendsto α atTop (𝓝 (x*Complex.I))) (tp:Tendsto κ atTop (𝓝 (θ*Complex.I)))
    (tb:Tendsto β atTop (𝓝 (y*Complex.I))) (hx:x<θ) (hy:θ<y)
    (hd₁:∀s t,a s≠p t) (hd₂:∀s t,p s≠b t)
    {z:ℂ} (hJ:JoinedIn {w:ℂ|‖w‖<1∧w≠0∧(∀s,w≠a s)∧∀s,w≠b s} (p s₀) z):
    ∃ r:ℝ,1≤r∧((∃s,(r:ℂ)*z=a s)∨(∃s,(r:ℂ)*z=b s)∨
      ∃ v:ℝ,x≤v∧v≤y∧(r:ℂ)*z=exp (v*Complex.I)):=by
  obtain ⟨γ,hγ⟩:=hJ
  let P:ℝ→ℂ:=fun s=>if s≤s₀ then p s else γ.extend (s-s₀)
  have hPγ:∀s,s₀≤s→P s=γ.extend (s-s₀):=by
    intro s hs
    rcases hs.eq_or_lt with rfl|hs
    · simp [P]
    · simp [P,hs.not_ge]
  have hPl:∀s,s≤s₀→P s=p s:=fun s hs=>by simp [P,hs]
  have hpc:Continuous p:=by
    have he: p=fun s=>exp (κ s):=funext fun s=>by rw [hp.eq,sub_zero]
    rw [he];exact Complex.continuous_exp.comp hp.arc.cont
  have hPc:Continuous P:=by
    apply Continuous.if_le hpc (γ.continuous_extend.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    intro s hs;obtain rfl:=hs;simp
  let S:={w:ℂ|‖w‖<1∧w≠0∧(∀s,w≠a s)∧∀s,w≠b s}
  have hfree:∀s,P s∈S:=by
    intro s
    rcases le_total s s₀ with hs|hs
    · rw [hPl s hs]
      have hp0:p s≠0:=by rw [←sub_zero (p s),←hp.eq];exact Complex.exp_ne_zero _
      exact ⟨hpN s,hp0,fun t=>(hd₁ t s).symm,hd₂ s⟩
    · rw [hPγ s hs]
      exact hγ (projIcc 0 1 zero_le_one (s-s₀))
  have hbot:Tendsto P atBot (𝓝 0):=by
    have hpB:Tendsto p atBot (𝓝 0):=by
      have hh:=Real.tendsto_exp_atBot.comp hp.arc.bot
      have hN:Tendsto (fun s=>‖p s‖) atBot (𝓝 0):=hh.congr fun s=>by rw [←sub_zero (p s),←hp.eq,norm_exp];rfl
      exact tendsto_zero_iff_norm_tendsto_zero.2 hN
    exact hpB.congr' (by filter_upwards [eventually_le_atBot s₀] with s hs using (hPl s hs).symm)
  obtain ⟨g₀,hg₀⟩:=exists_isLog hPc (fun s=>(hfree s).2.1) hbot
  obtain ⟨n,hn⟩:=log_unique (S:=Iic s₀) isPreconnected_Iic ⟨s₀,self_mem_Iic⟩ hg₀.arc.cont.continuousOn hp.arc.cont.continuousOn
    (fun s hs=>by rw [hg₀.eq,hp.eq,hPl s hs])
  let g:=fun s=>g₀ s+(2*π*(-n:ℤ):ℝ)*Complex.I
  have hg:IsLog 0 P g:=hg₀.add (-n)
  have hge:∀ᶠ s in atBot,g s=κ s:=by
    filter_upwards [eventually_le_atBot s₀] with s hs
    dsimp [g];rw [hn s hs];push_cast;ring
  have hαN:∀s,(α s).re<0:=by
    intro s;have h:=haN s;rwa [←sub_zero (a s),←ha.eq,norm_exp,Real.exp_lt_one_iff] at h
  have hκN:∀s,(κ s).re<0:=by
    intro s;have h:=hpN s;rwa [←sub_zero (p s),←hp.eq,norm_exp,Real.exp_lt_one_iff] at h
  have hβN:∀s,(β s).re<0:=by
    intro s;have h:=hbN s;rwa [←sub_zero (b s),←hb.eq,norm_exp,Real.exp_lt_one_iff] at h
  have hgN:∀s,(g s).re<0:=by
    intro s;have h:‖P s‖<1:=(hfree s).1;rwa [←sub_zero (P s),←hg.eq,norm_exp,Real.exp_lt_one_iff] at h
  have hdLog {v w V W:ℝ→ℂ} (hv:IsLog 0 v V) (hw:IsLog 0 w W) (h:∀s t,v s≠w t):Dis V W:=by
    intro s t he
    apply h s t
    have he' := congrArg exp he
    rwa [hv.eq,hw.eq,sub_left_inj] at he'
  have hdL:=hdLog ha hp hd₁
  have hdR:=hdLog hp hb hd₂
  have hdLg:=hdLog ha hg (fun s t=>(hfree t).2.2.1 s |>.symm)
  have hdRg:=hdLog hg hb (fun s t=>(hfree s).2.2.2 t)
  have bL:=below_of_end ha.arc hp.arc hαN hκN hdL ta tp hx
  have bR:=below_of_end hp.arc hb.arc hκN hβN hdR tp tb hy
  obtain ⟨r,hr,hR⟩:=sector_end ha.arc hg.arc hb.arc hαN hgN hβN ta tb hdLg hdRg
    (below_congr ha.arc hp.arc ha.arc hg.arc hdL (Eventually.of_forall fun _=>rfl) hge bL)
    (below_congr hp.arc hb.arc hg.arc hb.arc hdR hge (Eventually.of_forall fun _=>rfl) bR) (s₀+1)
  have hPz:P (s₀+1)=z:=by rw [hPγ _ (by linarith),add_sub_cancel_left,Path.extend_one]
  rw [hg.eq,sub_zero,hPz] at hR
  refine ⟨r,hr,?_⟩
  rcases hR with ⟨t,ht⟩|⟨t,ht⟩|hR
  · exact Or.inl ⟨t,by rwa [ha.eq,sub_zero] at ht⟩
  · exact Or.inr (Or.inl ⟨t,by rwa [hb.eq,sub_zero] at ht⟩)
  · exact Or.inr (Or.inr hR)

end GeneralMultibrot.UnboundedLiftSectorTopology
