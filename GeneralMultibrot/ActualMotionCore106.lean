/- Actual Lemma 10.6 geometric core for the true degree-d
holomorphic motion. Degree-neutral path calculation adapted from
Kurik MLC/Centers.lean pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0. -/
module
public import GeneralMultibrot.ActualMotionCorrectionDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 3500000
variable {x y z x' y' : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}
/-- `Short` for a path given as a function: it is homotopic in `U`, with fixed endpoints, to a path of `ρ`-length at most `ℓ`. -/
def Cls (U : Set ℂ) (ρ : ℂ → ℝ) (g : I → ℂ) (ℓ : ℝ) : Prop := ∃ γ : Path (g 0) (g 1), (∀ t, γ t = g t) ∧ Short U ρ γ ℓ

lemma short_cast {x' y' : ℂ} (γ : Path x y) (hx : x' = x) (hy : y' = y) {ℓ : ℝ} :
    Short U ρ (γ.cast hx hy) ℓ ↔ Short U ρ γ ℓ := by subst hx hy; exact Iff.rfl

lemma cls_iff {g : I → ℂ} {ℓ : ℝ} (γ : Path x y) (h : ∀ t, γ t = g t) : Cls U ρ g ℓ ↔ Short U ρ γ ℓ := by
  have hx : g 0 = x := by rw [← h, γ.source]
  have hy : g 1 = y := by rw [← h, γ.target]
  have key : ∀ γ' : Path (g 0) (g 1), (∀ t, γ' t = g t) → γ' = γ.cast hx hy := fun γ' h' => by
    ext t; rw [h', Path.cast_coe, h]
  constructor
  · rintro ⟨γ', h1, h2⟩
    rwa [key γ' h1, short_cast] at h2
  · intro h2
    exact ⟨γ.cast hx hy, fun t => by rw [Path.cast_coe, h], (short_cast _ _ _).2 h2⟩

lemma Cls.mono {g : I → ℂ} {ℓ ℓ' : ℝ} (h : Cls U ρ g ℓ) (h' : ℓ ≤ ℓ') : Cls U ρ g ℓ' := by
  obtain ⟨γ, h1, h2⟩ := h
  exact ⟨γ, h1, h2.mono h'⟩

lemma short_of_eq {γ : Path x y} {γ' : Path x' y'} {ℓ : ℝ} (h : ∀ t, γ t = γ' t) (hs : Short U ρ γ ℓ) : Short U ρ γ' ℓ :=
  (cls_iff (g := fun t => γ' t) γ' fun _ => rfl).1 ((cls_iff (g := fun t => γ' t) γ h).2 hs)

lemma symm_ap (γ : Path x y) (s : I) : γ.symm s = γ (σ s) := rfl

lemma clip_sub (s s' : ℝ) : |max 0 (min 1 s) - max 0 (min 1 s')| ≤ |s - s'| := by
  rw [max_def, max_def, min_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (s - s') <;> linarith

/-- the partition `i/N` -/
noncomputable def unif (N : ℕ) (i : ℕ) : ℝ := min 1 (i / N)

lemma unif_mono (N : ℕ) : Monotone (unif N) := fun i j h => by
  unfold unif; gcongr

lemma unif_zero (N : ℕ) : unif N 0 = 0 := by simp [unif]

lemma unif_self {N : ℕ} (hN : 0 < N) : unif N N = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [unif, this]

lemma unif_diff {N : ℕ} (hN : 0 < N) (i : ℕ) {s : ℝ} (hs : s ∈ Icc (unif N i) (unif N (i + 1))) : |s - unif N i| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_of_nonneg (by linarith [hs.1])]
  have h1 := hs.2
  have h2 : unif N (i + 1) ≤ unif N i + 1 / N := by
    unfold unif
    rw [min_add]
    refine le_min ((min_le_left _ _).trans (by have : 0 ≤ 1 / (N : ℝ) := by positivity
                                               linarith)) ((min_le_right _ _).trans (le_of_eq ?_))
    push_cast; ring
  linarith

/-- modulus of continuity of a concatenation -/
lemma trans_mod (γ : Path x y) (γ' : Path y z) {δ ω : ℝ} (h : ∀ s s' : ℝ, |s - s'| ≤ 2 * δ → ‖γ.extend s - γ.extend s'‖ ≤ ω)
    (h' : ∀ s s' : ℝ, |s - s'| ≤ 2 * δ → ‖γ'.extend s - γ'.extend s'‖ ≤ ω) (s s' : ℝ) (hs : |s - s'| ≤ δ) :
    ‖(γ.trans γ').extend s - (γ.trans γ').extend s'‖ ≤ 2 * ω := by
  have h1 : (γ.trans γ').extend = fun t => γ.extend (2 * t) + γ'.extend (2 * t - 1) - y := by
    funext t
    rw [extend_trans]
    split_ifs with h
    · rw [Path.extend_of_le_zero γ' (by linarith)]; ring
    · rw [Path.extend_of_one_le γ (by linarith)]; ring
  have e : ∀ a : ℝ, |2 * s - a - (2 * s' - a)| ≤ 2 * δ := fun a => by
    rw [show 2 * s - a - (2 * s' - a) = 2 * (s - s') by ring, abs_mul, abs_two]; linarith
  have h2 := h (2 * s) (2 * s') (by simpa using e 0)
  have h3 := h' (2 * s - 1) (2 * s' - 1) (e 1)
  rw [h1]
  calc _ = ‖(γ.extend (2 * s) - γ.extend (2 * s')) + (γ'.extend (2 * s - 1) - γ'.extend (2 * s' - 1))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- `Ψ` is a conformal map of the disk onto a Jordan domain, extended to the closed disk -/
structure JordanChart (Ψ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Ψ (closedBall 0 1)
  inj : InjOn Ψ (closedBall 0 1)
  diff : DifferentiableOn ℂ Ψ (ball 0 1)

lemma JordanChart.inj' {Ψ : ℂ → ℂ} (h : JordanChart Ψ) : InjOn Ψ (ball 0 1) := h.inj.mono ball_subset_closedBall

/-- the radius of argument `u` from modulus `q` to modulus `1` -/
noncomputable def rd (q : ℝ) (u : ℂ) (t : ℝ) : ℂ := ((q + (1 - q) * t : ℝ) : ℂ) * u

lemma rd_zero (q : ℝ) (u : ℂ) : rd q u 0 = q * u := by simp [rd]
lemma rd_one (q : ℝ) (u : ℂ) : rd q u 1 = u := by simp [rd]

lemma rd_norm {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : q ≤ ‖rd q u t‖ ∧ ‖rd q u t‖ ≤ 1 := by
  have h1 : 0 ≤ (1 - q) * t := mul_nonneg (by linarith) ht.1
  rw [rd, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨by linarith, by nlinarith [ht.2]⟩

lemma rd_mem {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (t : I) : rd q u t ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (rd_norm hq hq1 hu t.2).2

lemma rd_sub {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (s s' : ℝ) : ‖rd q u s - rd q u s'‖ ≤ |s - s'| := by
  have : rd q u s - rd q u s' = (((1 - q) * (s - s') : ℝ) : ℂ) * u := by simp only [rd]; push_cast; ring
  rw [this, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- the image of a radius in the closed chart -/
noncomputable def JordanChart.rad {Ψ : ℂ → ℂ} (h : JordanChart Ψ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    Path (Ψ (q * u)) (Ψ u) :=
  ⟨⟨fun t => Ψ (rd q u t), h.cont.comp_continuous (by unfold rd; fun_prop) (rd_mem hq hq1 hu)⟩, by simp [rd_zero], by simp [rd_one]⟩


def ClosedBasinDisc.jordan {U:Set ℂ}{z:ℂ}(B:ClosedBasinDisc U z):JordanChart B.Ψ :=
  ⟨B.cont,B.bij.injOn,B.ψholo.congr fun b hb=>B.eqOpen hb⟩

theorem actual_core_10_6 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M:Motion) (s:ℂ),‖s‖≤1/2→
    ∀ {U V:Set ℂ} {z w:ℂ},IsOpen U→Uᶜ.Nonempty→IsOpen V→
    ∀ (B:ClosedBasinDisc U z) (D:ClosedBasinDisc V w),M.H s '' U=V→
    ∀ p p' : ℂ, ‖p‖ ≤ 1 / 3 → ‖p'‖ ≤ 1 / 3 → M.H s (B.Ψ p) = D.Ψ p' → ∀ E : Set ℂ, E.Finite → B.Ψ p ∈ E →
    (∀ b ∈ closedBall (0 : ℂ) 1, b ≠ p → B.Ψ b ∉ E) → ∀ (u u' : ℂ) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1), M.H s (B.Ψ u) = D.Ψ u' →
    ∀ (y : ℂ) (R : Path (B.Ψ u) y) (R' : Path (D.Ψ u') (M.H s y)), (∀ t, R' t = M.H s (R t)) → (∀ t, R t ∉ E) → ∀ ℓ : ℝ, 0 ≤ ℓ →
      Short Eᶜ (ed E) ((B.jordan.rad (q := 1 / 2) (by norm_num) (by norm_num) hu).trans R) ℓ →
        Short (M.H s '' E)ᶜ (ed (M.H s '' E)) ((D.jordan.rad (q := 1 / 2) (by norm_num) (by norm_num) hu').trans R') (C * (1 + ℓ)) := by
  obtain ⟨C, hC, h105⟩ := actual_motion_polygon_transfer
  have hD := actual_motion_closed_disk_uniform
  obtain ⟨δ₀, hδ₀, hm0⟩ := hD (1 / 7) (by norm_num)
  set η := min δ₀ (1 / 6) with hη
  have hη0 : 0 < η := by positivity
  have hη6 : η ≤ 1 / 6 := min_le_right _ _
  have hηδ : η ≤ δ₀ := min_le_left _ _
  obtain ⟨δ₁, hδ₁, hm1⟩ := hD (η / 128) (by positivity)
  set δ := min δ₁ (η / 128) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : 0 < N := by exact_mod_cast hN0
  have hNδ : 2 * (1 / (N : ℝ)) ≤ δ := by rw [div_lt_iff₀ hδ0] at hN; rw [mul_one_div, div_le_iff₀ hN0]; linarith
  refine ⟨16 * N + C, by linarith, ?_⟩
  intro M s hs U V z w hU hUn hV B D hMV p p' hp hp' hpp E hEf hpE hE u u' hu hu' huu y R R' hR hRE ℓ hℓ hS
  let h:=M.H s
  let Ψ:=B.Ψ
  let Ψ':=D.Ψ
  let hΨ:=B.jordan
  let hΨ':=D.jordan
  have hcb:h '' (Ψ '' closedBall 0 1)=Ψ' '' closedBall 0 1:=by
    change M.H s '' (B.Ψ '' closedBall 0 1)=D.Ψ '' closedBall 0 1
    rw [B.bij.image_eq,D.bij.image_eq,(M.H s).image_closure,hMV]
  have hb:h '' (Ψ '' ball 0 1)=Ψ' '' ball 0 1:=by
    change M.H s '' (B.Ψ '' ball 0 1)=D.Ψ '' ball 0 1
    rw [B.eqOpen.image_eq,D.eqOpen.image_eq,B.ψbij.image_eq,D.ψbij.image_eq,hMV]
  have hS1:‖s‖<1:=hs.trans_lt (by norm_num)
  let M':=diskRecentering M s hS1
  have hBack:M'.H (-s)=h.symm:=diskRecentering_back M s hS1
  have hMV':M'.H (-s) '' V=U:=by rw [hBack,←hMV,←image_comp];simp [h]
  have hVn:Vᶜ.Nonempty:=by rw [←hMV,←Set.image_compl_eq (M.H s).bijective];exact hUn.image _
  have hs':‖-s‖≤1/2:=by simpa using hs
  have hpp':M'.H (-s) (D.Ψ p')=B.Ψ p:=by rw [hBack,←hpp];simp [h]
  have huni (a a':ℂ)(ha:a∈closedBall 0 1)(ha':a'∈closedBall 0 1)(he:h (Ψ a)=Ψ' a'):
      closedConj B D h a=a':=D.bij.injOn (closedConj_maps B D h hMV ha) ha'
        ((closedConj_equation B D h hMV ha).trans he)
  have huni' (a a':ℂ)(ha:a∈closedBall 0 1)(ha':a'∈closedBall 0 1)(he:h (Ψ a)=Ψ' a'):
      closedConj D B (M'.H (-s)) a'=a:=by
    apply B.bij.injOn (closedConj_maps D B _ hMV' ha') ha
    rw [closedConj_equation D B _ hMV' ha',hBack]
    change h.symm (Ψ' a')=Ψ a
    rw [←he];simp
  have hE'n : (h '' E).Nonempty := ⟨_, mem_image_of_mem h hpE⟩
  have hp1 : p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
  have hp1' : p' ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
  -- the map `g` in the charts
  let g:=closedConj B D h
  have hgm (b:ℂ)(hb:b∈closedBall 0 1):g b∈closedBall 0 1:=closedConj_maps B D h hMV hb
  have hge (b:ℂ)(hb:b∈closedBall 0 1):h (Ψ b)=Ψ' (g b):=(closedConj_equation B D h hMV hb).symm
  have hu1 : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have hgu : g u = u' := huni u u' hu1 (mem_closedBall_zero_iff.2 hu'.le) huu
  have hmod : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ‖a - b‖ ≤ δ₁ → ‖g a - g b‖ ≤ η / 128 := fun a ha b hb' he=>
    hm1 M s hs hU hUn hV B D hMV p p' hp hp' hpp a b (mem_closedBall_zero_iff.1 ha) (mem_closedBall_zero_iff.1 hb') he
  have hinv : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1, ∀ a' ∈ closedBall (0 : ℂ) 1, ∀ b' ∈ closedBall (0 : ℂ) 1,
      h (Ψ a) = Ψ' a' → h (Ψ b) = Ψ' b' → ‖a' - b'‖ ≤ δ₀ → ‖a - b‖ ≤ 1 / 7 := by
    intro a ha b hb' a' ha' b'' hb'' he1 he2 h3
    have hh:=hm0 M' (-s) hs' hV hVn hU D B hMV' p' p hp' hp hpp' a' b''
      (mem_closedBall_zero_iff.1 ha') (mem_closedBall_zero_iff.1 hb'') h3
    rwa [huni' a a' ha ha' he1,huni' b b'' hb' hb'' he2] at hh
  have hgc : ContinuousOn g (closedBall 0 1):=closedConj_continuous B D h hMV
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  -- the correction in the second chart
  let κ₁ : Path (((1 / 2 : ℝ) : ℂ) * u') u' := ⟨⟨fun t => rd (1 / 2) u' t, by unfold rd; fun_prop⟩, by simp [rd_zero], by simp [rd_one]⟩
  let κ₂ : Path (g (((1 / 2 : ℝ) : ℂ) * u)) u' := ⟨⟨fun t => g (rd (1 / 2) u t),
    hgc.comp_continuous (by unfold rd; fun_prop) (rd_mem hq0 hq1 hu)⟩, by simp [rd_zero], by simp [rd_one, hgu]⟩
  have hκ₁ : ∀ t : I, κ₁ t = rd (1 / 2) u' t := fun t => rfl
  have hκ₂ : ∀ t : I, κ₂ t = g (rd (1 / 2) u t) := fun t => rfl
  have hfar : ∀ q ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖q‖ → η ≤ ‖g q - p'‖ := fun q hq hq2 => by
    by_contra! hcon
    have h1 := hinv q hq p hp1 _ (hgm q hq) _ hp1' (hge q hq) hpp (hcon.le.trans hηδ)
    have h2 := norm_sub_norm_le q p
    linarith
  have hκm : ∀ t, η ≤ ‖(κ₁.trans κ₂.symm) t - p'‖ ∧ (κ₁.trans κ₂.symm) t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [Path.trans_apply]
    split_ifs with h1
    · rw [hκ₁]
      refine ⟨?_, rd_mem hq0 hq1 hu' _⟩
      have h2 := (rd_norm hq0 hq1 hu' (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t.2.1, h1⟩⟩ : I).2).1
      have h3 := norm_sub_norm_le (rd (1 / 2) u' (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t.2.1, h1⟩⟩ : I)) p'
      linarith
    · rw [symm_ap, hκ₂]
      exact ⟨hfar _ (rd_mem hq0 hq1 hu _) (rd_norm hq0 hq1 hu (σ _).2).1, hgm _ (rd_mem hq0 hq1 hu _)⟩
  have hκm' : ∀ t, (κ₁.trans κ₂.symm) t ∈ closedBall (0 : ℂ) 1 \ {p'} := fun t => ⟨(hκm t).2, fun h1 => by
    have h2 := (hκm t).1
    rw [mem_singleton_iff.1 h1, sub_self, norm_zero] at h2; linarith⟩
  have hhalf : ((1 / 2 : ℝ) : ℂ) * u ∈ closedBall (0 : ℂ) 1 := by
    have := rd_mem hq0 hq1 hu 0; rwa [Icc.coe_zero, rd_zero] at this
  have hend : ‖g (((1 / 2 : ℝ) : ℂ) * u)‖ ≤ 1 - η / 2 := by
    by_contra! hcon
    set q := g (((1 / 2 : ℝ) : ℂ) * u) with hq
    have hq2 : 0 < ‖q‖ := by linarith
    have hqm : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 (hgm _ hhalf)
    -- the point of the circle on the radius of `q`
    have hv1 : ‖rad' 1 q‖ = 1 := norm_rad' zero_le_one (norm_pos_iff.1 hq2)
    have hv2 : ‖q - rad' 1 q‖ ≤ δ₀ := by
      have h1 : q - rad' 1 q = (((‖q‖ - 1) / ‖q‖ : ℝ) : ℂ) * q := by
        have : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hq2.ne'
        rw [rad']; push_cast; field_simp
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hq2, div_mul_cancel₀ _ hq2.ne', abs_of_nonpos (by linarith)]
      linarith
    have hv3 : rad' 1 q ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hv1.le
    have h2 : Ψ' (rad' 1 q) ∈ h '' (Ψ '' closedBall 0 1) := by rw [hcb]; exact mem_image_of_mem _ hv3
    obtain ⟨_, ⟨v, hv, rfl⟩, h3⟩ := h2
    have hvn : 1 ≤ ‖v‖ := by
      by_contra! h4
      have h5 : Ψ' (rad' 1 q) ∈ Ψ' '' ball 0 1 := by
        rw [← hb, ← h3]; exact mem_image_of_mem h (mem_image_of_mem Ψ (mem_ball_zero_iff.2 h4))
      obtain ⟨v', hv', h6⟩ := h5
      rw [hΨ'.inj (ball_subset_closedBall hv') hv3 h6, mem_ball_zero_iff, hv1] at hv'
      exact lt_irrefl _ hv'
    have h7 := hinv _ hhalf v hv _ (hgm _ hhalf) _ hv3 (hge _ hhalf) h3 hv2
    have h8 := norm_sub_norm_le v (((1 / 2 : ℝ) : ℂ) * u)
    rw [norm_mul, hu, norm_real, norm_sub_rev] at h8
    norm_num at h8
    norm_num at h7
    linarith
  have hproj : ∀ s : ℝ, ∃ t : I, (∀ (a b : ℂ) (γ : Path a b), γ.extend s = γ t) ∧ (t : ℝ) = max 0 (min 1 s) := fun s =>
    ⟨projIcc 0 1 zero_le_one s, fun a b γ => rfl, rfl⟩
  have hprojd := clip_sub
  have hmod' := trans_mod κ₁ κ₂.symm (δ := 1 / N) (ω := η / 128) (fun s s' hs => by
      obtain ⟨t, h1, h2⟩ := hproj s
      obtain ⟨t', h1', h2'⟩ := hproj s'
      rw [h1, h1', hκ₁, hκ₁]
      refine (rd_sub hq0 hq1 hu' _ _).trans ?_
      rw [h2, h2']
      exact (hprojd s s').trans (hs.trans (hNδ.trans (min_le_right _ _)))) (fun s s' hs => by
      rw [Path.extend_symm_apply, Path.extend_symm_apply]
      obtain ⟨t, h1, h2⟩ := hproj (1 - s)
      obtain ⟨t', h1', h2'⟩ := hproj (1 - s')
      rw [h1, h1', hκ₂, hκ₂]
      refine hmod _ (rd_mem hq0 hq1 hu _) _ (rd_mem hq0 hq1 hu _) ((rd_sub hq0 hq1 hu _ _).trans ?_)
      rw [h2, h2']
      refine (hprojd _ _).trans (le_trans (le_of_eq ?_) (hs.trans (hNδ.trans (min_le_left _ _))))
      rw [show 1 - s - (1 - s') = -(s - s') by ring, abs_neg])
  have hEE : ∀ b ∈ closedBall (0 : ℂ) 1, b ≠ p' → Ψ' b ∉ h '' E := by
    rintro b hb' hbp ⟨e, he, h1⟩
    have h2 : h e ∈ h '' (Ψ '' closedBall 0 1) := by rw [hcb, h1]; exact mem_image_of_mem _ hb'
    obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := h2
    have h4 := h.injective h3
    by_cases hqp : q = p
    · subst hqp
      exact hbp (hΨ'.inj hb' hp1' (by change Ψ' b=Ψ' p';rw [← h1, ← h3];exact hpp))
    · exact hE q hq hqp (by change Ψ q∈E; rwa [h4])
  have key := disk_short hΨ'.cont hΨ'.diff hΨ'.inj' hE'n (P := {p'}) hEE (κ₁.trans κ₂.symm) hκm' hη0 (by linarith)
    (by rintro t _ rfl; exact (hκm t).1)
    (by rw [norm_mul, hu', norm_real]; norm_num; linarith) hend (unif_mono N) (unif_zero N) (unif_self hN') fun i _ s hs => by
      have := hmod' s (unif N i) (unif_diff hN' i hs); linarith
  -- the image of the first path
  let α : Path (h (Ψ (((1 / 2 : ℝ) : ℂ) * u))) (Ψ' u') := ((hΨ.rad hq0 hq1 hu).map h.continuous).cast rfl huu.symm
  have hα : ∀ t, α t = h (Ψ (rd (1 / 2) u t)) := fun t => rfl
  have key2 : Short (h '' E)ᶜ (ed (h '' E)) ((hΨ'.rad hq0 hq1 hu').trans α.symm) (16 * N) := by
    refine short_of_eq (fun t => ?_) key
    change Ψ' ((κ₁.trans κ₂.symm) t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h1
    · rfl
    · rw [symm_ap, symm_ap, hκ₂, hα, hge _ (rd_mem hq0 hq1 hu _)]
  have hmap : ∀ t, ((hΨ.rad hq0 hq1 hu).trans R).map h.continuous t = α.trans R' t := fun t => by
    rw [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · rw [hR]
  have hmaps : MapsTo h Eᶜ (h '' E)ᶜ := fun w hw hw' => hw (h.injective.mem_set_image.1 hw')
  have key3 : Short (h '' E)ᶜ (ed (h '' E)) (α.trans R') (C * (1 + ℓ)) := by
    obtain ⟨ϖ, h1, h2, h3⟩ := hS
    refine short_of_eq hmap ((h105 M E hEf ⟨_, hpE⟩ s hs _ _ ϖ h1 h2.right ℓ hℓ h3).congr ?_)
    exact h2.image h.continuous.continuousOn hmaps (fun t => rfl) fun t => rfl
  have hav1 : ∀ t : I, Ψ (rd (1 / 2) u t) ∉ E := fun t => hE _ (rd_mem hq0 hq1 hu t) fun h1 => by
    have := (rd_norm hq0 hq1 hu t.2).1; rw [h1] at this; linarith
  refine (key2.change key3 (by positivity) (by positivity) (fun t => ?_) (fun t => hmaps (hav1 t)) fun t => ?_).mono ?_
  · refine hEE _ (rd_mem hq0 hq1 hu' t) fun h1 => ?_
    have := (rd_norm hq0 hq1 hu' t.2).1; rw [h1] at this; linarith
  · rw [hR]; exact hmaps (hRE t)
  · nlinarith


end GeneralMultibrot.ActualMotionQuasisymmetry
