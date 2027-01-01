/-
Private general-degree Multibrot. Full within-rectangle forward ideal
limits of the explicitly constructed canonical quadrilateral.
Adapted from checked CanonicalQuadIntegralD and CanonicalBoundaryQU,
pinned Kurik 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The stronger full complex-domain filter is essential to uniform
physical ideal-end approach of whole rectangle sheets; no extension
of a filled Julia boundary is used.
-/
module
public import GeneralMultibrot.CanonicalBoundaryQU

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalQuadIntegral
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow
set_option maxHeartbeats 1700000

/-- Generalize the exact normalized inverse ideal limits to arbitrary
complex-domain filters, using the same compactness/uniqueness lemma. -/
theorem inv_complex_filter_limits {c L T:ℝ}(hc:0<c)(B:Bd c L T){E:ℂ→ℂ}(V:Inv c L T E):
    (∀{l:Filter ℂ}[NeBot l]{p:ℂ→ℂ}{s:ℝ},(∀ᶠy in l,p y∈R L T)→s∈Ioo (-L) L→Tendsto p l (𝓝 (s:ℂ))→∃x:ℝ,Tendsto (fun y=>E (p y)) l (𝓝 (x:ℂ)))∧
    (∀{l:Filter ℂ}[NeBot l]{p:ℂ→ℂ}{s:ℝ},(∀ᶠy in l,p y∈R L T)→s∈Ioo (-L) L→Tendsto p l (𝓝 ((s:ℂ)+T*I))→
      ∃x∈Ioo (-c) c,Tendsto (fun y=>E (p y)) l (𝓝 ((x:ℂ)+π*I))) :=by
  have key : ∀ {l : Filter ℂ} {p : ℂ → ℂ} {w : ℂ}, (∀ᶠ y in l, p y ∈ R L T) → Tendsto p l (𝓝 w) →
      Cl ∈ map (fun y => E (p y)) l ∧ Tendsto (F c) (map (fun y => E (p y)) l) (𝓝 w) := fun {l p w} hp ht => by
    refine ⟨?_, ?_⟩
    · exact mem_map.2 (hp.mono fun y hy => S_sub_Cl (V.m hy))
    · rw [tendsto_map'_iff]
      refine ht.congr' ?_
      filter_upwards [hp] with y hy using (V.r _ hy).symm
  constructor
  · intro l _ p s hp hs ht
    obtain ⟨k1, k2⟩ := key hp ht
    obtain ⟨z, hz, hzw, hlz⟩ := lim_of hc B k1 (by rw [ofReal_re]; exact hs) k2 fun x hx y hy ex ey => by
      have e1 := over_bot hc B hx (by rw [ex, ofReal_im])
      have e2 := over_bot hc B hy (by rw [ey, ofReal_im])
      rw [e1, e2]
      rw [e1] at ex
      rw [e2] at ey
      exact congrArg ofReal ((re_mono0 c).injective (a₁ := x.re) (a₂ := y.re) (by rw [ex, ey]))
    exact ⟨z.re, by rw [← over_bot hc B hz (by rw [hzw, ofReal_im])]; exact hlz⟩
  · intro l _ p s hp hs ht
    obtain ⟨k1, k2⟩ := key hp ht
    have hst := pt s T
    have ov : ∀ x ∈ Cl, F c x = s + T * I → x = x.re + π * I ∧ x.re ∈ Ioo (-c) c := fun x hx ex =>
      over_top hc B hx (by rw [ex, hst.2]) (by rw [ex, hst.1]; exact hs)
    obtain ⟨z, hz, hzw, hlz⟩ := lim_of hc B k1 (by rw [hst.1]; exact hs) k2 fun x hx y hy ex ey => by
      obtain ⟨e1, i1⟩ := ov x hx ex
      obtain ⟨e2, i2⟩ := ov y hy ey
      rw [e1] at ex
      rw [e2] at ey
      rw [e1, e2, B.mono.injOn (Ioo_subset_Icc_self i1) (Ioo_subset_Icc_self i2) (by dsimp only [u]; rw [ex, ey])]
    obtain ⟨e1, i1⟩ := ov z hz hzw
    exact ⟨z.re, i1, by rw [← e1]; exact hlz⟩


/-- Canonical quadrilateral with BOTH full ideal boundary directions. -/
structure BoundaryQUFull (h a b W:ℝ)(Φ Ψ:ℂ→ℂ)(p q:ℝ→ℝ):Prop where
  base:BoundaryQU h a b W Φ Ψ p q
  lowForward:∀x∈Ioo 0 W,∃u:ℝ,Tendsto Φ (𝓝[Bx W] (x:ℂ)) (𝓝 (u:ℂ))
  highForward:∀x∈Ioo 0 W,∃u∈Ioo a b,Tendsto Φ (𝓝[Bx W] ((x:ℂ)+I)) (𝓝 ((u:ℂ)+h*I))

theorem boundary_quadMap_full (h a b : ℝ) (hh : 0<h) (hab : a<b) :
    ∃ W Φ Ψ p q, BoundaryQUFull h a b W Φ Ψ p q := by
  obtain ⟨k, hk⟩ : ∃ k, k = π / h := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = k * ((b - a) / 2) := ⟨_, rfl⟩
  have k0 : 0 < k := hk ▸ div_pos Real.pi_pos hh
  have kh : k * h = π := by rw [hk]; field_simp
  have kh' : k⁻¹ * π = h := by rw [← kh]; field_simp
  have hc : 0 < c := hcd ▸ mul_pos k0 (by linarith)
  obtain ⟨L, T, B⟩ := exists_bd hc
  obtain ⟨E, V⟩ := exists_inv hc B
  have T0 := B.T_pos
  have T0' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 T0.ne'
  have k0' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 k0.ne'
  have sS : ∀ z ∈ S h, (k : ℂ) * (z - m) ∈ S π := fun z hz =>
    ⟨by rw [(scale k m z).2]; exact mul_pos k0 hz.1, by rw [(scale k m z).2, ← kh]; exact mul_lt_mul_of_pos_left hz.2 k0⟩
  have sR : ∀ w ∈ Bx (2 * L / T), (T : ℂ) * w - L ∈ R L T := fun w hw => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    rw [lt_div_iff₀ T0] at a2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [(unnorml L T w).1]; nlinarith
    · rw [(unnorml L T w).1]; linarith
    · rw [(unnorml L T w).2]; positivity
    · rw [(unnorml L T w).2]; nlinarith
  have sB : ∀ w ∈ R L T, (w + L) / T ∈ Bx (2 * L / T) := fun w hw => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [(norml L T w).1]; exact div_pos (by linarith) T0
    · rw [(norml L T w).1]; exact div_lt_div_of_pos_right (by linarith) T0
    · rw [(norml L T w).2]; exact div_pos a3 T0
    · rw [(norml L T w).2]; exact (div_lt_one T0).2 a4
  have sI : ∀ w ∈ S π, ((k⁻¹ : ℝ) : ℂ) * w + m ∈ S h := fun w hw =>
    ⟨by rw [(unscale _ m w).2]; exact mul_pos (inv_pos.2 k0) hw.1, by rw [(unscale _ m w).2, ← kh']; exact mul_lt_mul_of_pos_left hw.2 (inv_pos.2 k0)⟩
  have e1 : ∀ w : ℂ, (k : ℂ) * (((k⁻¹ : ℝ) : ℂ) * w + m - m) = w := fun w => by push_cast; field_simp; ring
  have e2 : ∀ z : ℂ, ((k⁻¹ : ℝ) : ℂ) * ((k : ℂ) * (z - m)) + m = z := fun z => by push_cast; field_simp; ring
  have e3 : ∀ w : ℂ, ((T : ℂ) * w - L + L) / T = w := fun w => by field_simp; ring
  have e4 : ∀ w : ℂ, (T : ℂ) * ((w + L) / T) - L = w := fun w => by field_simp; ring
  -- boundary values of `Ψ`
  have bd : ∀ p : ℂ, (k : ℂ) * (p - m) ∈ Cl → Tendsto (fun z => F c (k * (z - m))) (𝓝[S h] p) (𝓝 (F c (k * (p - m)))) := fun p hp => by
    refine (F_cont hc _ hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (Continuous.tendsto (by fun_prop) p).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using S_sub_Cl (sS z hz)
  have tp : ∀ v : ℝ, (k : ℂ) * ((v : ℂ) + h * I - m) = ((k * (v - m) : ℝ) : ℂ) + π * I := fun v => by rw [← kh]; push_cast; ring
  have bt : ∀ v : ℝ, Tendsto (fun z => F c (k * (z - m))) (𝓝[S h] ((v : ℂ) + h * I)) (𝓝 (u c (k * (v - m)))) := fun v => by
    have := bd (v + h * I) (by rw [tp]; exact pt_Cl ⟨Real.pi_pos.le, le_rfl⟩)
    rwa [tp] at this
  have re' : ∀ {l : Filter ℂ} {f : ℂ → ℂ} {w : ℂ}, Tendsto f l (𝓝 w) → Tendsto (fun z => ((f z + L) / T).re) l (𝓝 ((w.re + L) / T)) := fun {l f w} ht => by
    simp only [(norml L T _).1]; exact (((continuous_re.tendsto w).comp ht).add_const L).div_const T
  have im' : ∀ {l : Filter ℂ} {f : ℂ → ℂ} {w : ℂ}, Tendsto f l (𝓝 w) → Tendsto (fun z => ((f z + L) / T).im) l (𝓝 (w.im / T)) := fun {l f w} ht => by
    simp only [(norml L T _).2]; exact ((continuous_im.tendsto w).comp ht).div_const T
  have un : ∀ {l : Filter ℝ} {f : ℝ → ℂ} {w : ℂ}, Tendsto f l (𝓝 w) → Tendsto (fun y => ((k⁻¹ : ℝ) : ℂ) * f y + m) l (𝓝 (((k⁻¹ : ℝ) : ℂ) * w + m)) := fun {l f w} ht =>
    (ht.const_mul _).add_const _
  have xs : ∀ x ∈ Ioo 0 (2 * L / T), T * x - L ∈ Ioo (-L) L := fun x hx => by
    have := (lt_div_iff₀ T0).1 hx.2
    exact ⟨by nlinarith [mul_pos T0 hx.1], by linarith⟩
  have pl : ∀ x y₀ : ℝ, ∀ s : Set ℝ, Tendsto (fun y : ℝ => (T : ℂ) * (x + y * I) - L) (𝓝[s] y₀) (𝓝 ((T : ℂ) * (x + y₀ * I) - L)) := fun x y₀ s =>
    (Continuous.tendsto (by fun_prop) y₀).mono_left nhdsWithin_le_nhds
  let Φ : ℂ→ℂ := fun w => ((k⁻¹ : ℝ) : ℂ) * E (T * w - L) + m
  let Ψ : ℂ→ℂ := fun z => (F c (k * (z - m)) + L) / T
  let p : ℝ→ℝ := fun x=>((F c (k*(x-m):ℝ)).re+L)/T
  let q : ℝ→ℝ := fun x=>((u c (k*(x-m))).re+L)/T
  have Q : QU h a b (2*L/T) Φ Ψ := by
    dsimp only [Φ,Ψ]
    constructor
    · exact div_pos (by linarith [B.L_pos]) T0
    · exact ((V.d.comp (by fun_prop) sR).const_mul _).add_const _
    · refine DifferentiableOn.div_const (DifferentiableOn.add_const _ ?_) _
      have hd : DifferentiableOn ℂ (F c) (S π) := fun z hz => (F_deriv (S_sub_Dd hz)).differentiableAt.differentiableWithinAt
      exact hd.comp (by fun_prop) sS
    · exact fun w hw => sI _ (V.m (sR w hw))
    · exact fun z hz => sB _ (B.inside hc (sS z hz))
    · intro w hw
      rw [e1, V.r _ (sR w hw), e3]
    · intro z hz
      rw [e4, V.l _ (sS z hz), e2]
    · intro x hx
      have h1 : (T : ℂ) * (x + (0 : ℝ) * I) - L = ((T * x - L : ℝ) : ℂ) := by push_cast; ring
      have h2 := pl x 0 (Ioi 0)
      rw [h1] at h2
      obtain ⟨v, hv⟩ := V.lo ((pt_ev hx).1.mono fun y hy => sR _ hy) (xs x hx) h2
      exact ⟨k⁻¹ * v + m, by have := un hv; push_cast at this ⊢; exact this⟩
    · intro x hx
      have h1 : (T : ℂ) * (x + (1 : ℝ) * I) - L = ((T * x - L : ℝ) : ℂ) + T * I := by push_cast; ring
      have h2 := pl x 1 (Iio 1)
      rw [h1] at h2
      obtain ⟨v, ⟨v1, v2⟩, hv⟩ := V.hi ((pt_ev hx).2.mono fun y hy => sR _ hy) (xs x hx) h2
      have q1 : k⁻¹ * c = (b - a) / 2 := by rw [hcd]; field_simp
      have q2 := mul_lt_mul_of_pos_left v1 (inv_pos.2 k0)
      have q3 := mul_lt_mul_of_pos_left v2 (inv_pos.2 k0)
      rw [mul_neg, q1] at q2
      rw [q1] at q3
      refine ⟨k⁻¹ * v + m, ⟨by linarith, by linarith⟩, ?_⟩
      have h3 : ((k⁻¹ * v + m : ℝ) : ℂ) + h * I = ((k⁻¹ : ℝ) : ℂ) * (v + π * I) + m := by rw [← kh']; push_cast; ring
      rw [h3]; exact un hv
    · intro v
      have h1 : (k : ℂ) * ((v : ℂ) - m) = ((k * (v - m) : ℝ) : ℂ) := by push_cast; ring
      have h2 := im' (bd v (by rw [h1]; exact ⟨by rw [ofReal_im], by rw [ofReal_im]; exact Real.pi_pos.le⟩))
      rwa [h1, F_real, zero_div] at h2
    · intro v hv
      have h2 := im' (bt v)
      rwa [B.mid _ ⟨by rw [hcd]; nlinarith [hv.1], by rw [hcd]; nlinarith [hv.2]⟩, div_self T0.ne'] at h2
    · intro v hv
      have h2 := re' (bt v)
      rwa [(B.left _ (by rw [hcd]; nlinarith)).1, neg_add_cancel, zero_div] at h2
    · intro v hv
      have h2 := re' (bt v)
      rwa [(B.right _ (by rw [hcd]; nlinarith)).1, ← two_mul] at h2
  have hscl : ∀ x∈Ioo a b,k*(x-m)∈Ioo (-c) c := by
    intro x hx
    rw [hcd]
    constructor <;> nlinarith [hx.1,hx.2]
  have hmP : StrictMono p := fun x y hxy=>by
    dsimp [p]
    apply div_lt_div_of_pos_right _ T0
    have he := re_mono0 c (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy m) k0)
    dsimp at he; linarith
  have hmQ : StrictMonoOn q (Ioo a b) := fun x hx y hy hxy=>by
    dsimp [q]
    apply div_lt_div_of_pos_right _ T0
    have he := B.mono (Ioo_subset_Icc_self (hscl _ hx))
      (Ioo_subset_Icc_self (hscl _ hy)) (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy m) k0)
    dsimp at he; linarith
  have pC : Continuous p := by
    have F0 : Continuous (fun x : ℝ=>F c (k*(x-m):ℝ)) :=
      (F_cont hc).comp_continuous (by fun_prop) (fun x=>by change 0≤((k*(x-m):ℝ):ℂ).im ∧ ((k*(x-m):ℝ):ℂ).im≤π; simp [Real.pi_pos.le])
    exact ((continuous_re.comp F0).add_const L).div_const T
  have qC : Continuous q := by
    dsimp [q]
    exact (((continuous_re.comp (u_cont hc)).comp (by fun_prop)).add_const L).div_const T
  have pM : MapsTo p univ (Ioo 0 (2*L/T)) := fun x hx=>by
    have e := B.re_lt (k*(x-m))
    change 0<((F c (k*(x-m):ℝ)).re+L)/T ∧ ((F c (k*(x-m):ℝ)).re+L)/T < 2*L/T
    constructor
    · exact div_pos (by linarith [e.1]) T0
    · exact div_lt_div_of_pos_right (by linarith [e.2]) T0
  have qM : MapsTo q (Ioo a b) (Ioo 0 (2*L/T)) := fun x hx=>by
    have hkx := hscl _ hx
    have lo := B.mono (show -c∈Icc (-c) c from ⟨le_rfl,by linarith⟩)
      (Ioo_subset_Icc_self hkx) hkx.1
    have hi := B.mono (Ioo_subset_Icc_self hkx) (show c∈Icc (-c) c from ⟨by linarith,le_rfl⟩) hkx.2
    dsimp at lo hi
    rw [B.uc'] at lo; rw [B.uc] at hi
    change 0<((u c (k*(x-m))).re+L)/T ∧ ((u c (k*(x-m))).re+L)/T < 2*L/T
    exact ⟨div_pos (by linarith) T0,div_lt_div_of_pos_right (by linarith) T0⟩
  have pL : ∀ x : ℝ,Tendsto Ψ (𝓝[S h] (x:ℂ)) (𝓝 (p x:ℂ)) := by
    intro x
    have h1 : (k:ℂ)*((x:ℂ)-m)=((k*(x-m):ℝ):ℂ) := by push_cast; ring
    have ht := bd x (by rw [h1]; exact ⟨by simp,by simp [Real.pi_pos.le]⟩)
    rw [h1] at ht
    have he := (ht.add_const (L:ℂ)).div_const (T:ℂ)
    have e : (F c (k*(x-m):ℝ)+L)/(T:ℂ)=(p x:ℂ) := by
      apply Complex.ext
      · exact (norml L T _).1
      · rw [(norml L T _).2,F_real,zero_div,ofReal_im]
    rwa [e] at he
  have qL : ∀ x∈Ioo a b,Tendsto Ψ (𝓝[S h] ((x:ℂ)+h*I)) (𝓝 ((q x:ℂ)+I)) := by
    intro x hx
    have ht := ((bt x).add_const (L:ℂ)).div_const (T:ℂ)
    have e : (u c (k*(x-m))+L)/(T:ℂ)=(q x:ℂ)+I := by
      apply Complex.ext
      · simp [norml,q]
      · rw [(norml L T _).2,B.mid _ (Ioo_subset_Icc_self (hscl _ hx)),div_self T0.ne']; simp
    rwa [e] at ht
  have full:=inv_complex_filter_limits hc B V
  have hCont:Continuous (fun w:ℂ=>(T:ℂ)*w-L):=by fun_prop
  have hFullLow:∀x∈Ioo 0 (2*L/T),∃v:ℝ,Tendsto Φ (𝓝[Bx (2*L/T)] (x:ℂ)) (𝓝 (v:ℂ)):=by
    intro x hx
    have hTend:Tendsto (fun y:ℝ=>(x:ℂ)+y*I) (𝓝[>] (0:ℝ)) (𝓝[Bx (2*L/T)] (x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,(pt_ev hx).1⟩
      simpa using (show Continuous (fun y:ℝ=>(x:ℂ)+y*I) from by fun_prop).continuousAt (x:=(0:ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    haveI:NeBot (𝓝[Bx (2*L/T)] (x:ℂ)):=hTend.neBot
    have hPt:(T:ℂ)*(x:ℂ)-L=((T*x-L:ℝ):ℂ):=by push_cast;ring
    have hMem:∀ᶠw in 𝓝[Bx (2*L/T)] (x:ℂ),(T:ℂ)*w-L∈R L T:=by filter_upwards [self_mem_nhdsWithin] with w hw using sR _ hw
    have hT:Tendsto (fun w:ℂ=>(T:ℂ)*w-L) (𝓝[Bx (2*L/T)] (x:ℂ)) (𝓝 ((T*x-L:ℝ):ℂ)):=by
      simpa only [hPt] using (hCont.tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds
    obtain ⟨v,hv⟩:=full.1 hMem (xs x hx) hT
    refine ⟨k⁻¹*v+m,?_⟩
    simpa [Φ] using (hv.const_mul ((k⁻¹:ℝ):ℂ)).add_const (m:ℂ)
  have hFullHigh:∀x∈Ioo 0 (2*L/T),∃v∈Ioo a b,Tendsto Φ (𝓝[Bx (2*L/T)] ((x:ℂ)+I)) (𝓝 ((v:ℂ)+h*I)):=by
    intro x hx
    have hTend:Tendsto (fun y:ℝ=>(x:ℂ)+y*I) (𝓝[<] (1:ℝ)) (𝓝[Bx (2*L/T)] ((x:ℂ)+I)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,(pt_ev hx).2⟩
      simpa using (show Continuous (fun y:ℝ=>(x:ℂ)+y*I) from by fun_prop).continuousAt (x:=(1:ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    haveI:NeBot (𝓝[Bx (2*L/T)] ((x:ℂ)+I)):=hTend.neBot
    have hPt:(T:ℂ)*((x:ℂ)+I)-L=((T*x-L:ℝ):ℂ)+T*I:=by push_cast;ring
    have hMem:∀ᶠw in 𝓝[Bx (2*L/T)] ((x:ℂ)+I),(T:ℂ)*w-L∈R L T:=by filter_upwards [self_mem_nhdsWithin] with w hw using sR _ hw
    have hT:Tendsto (fun w:ℂ=>(T:ℂ)*w-L) (𝓝[Bx (2*L/T)] ((x:ℂ)+I)) (𝓝 (((T*x-L:ℝ):ℂ)+T*I)):=by
      simpa only [hPt] using (hCont.tendsto ((x:ℂ)+I)).mono_left nhdsWithin_le_nhds
    obtain ⟨v,hv,hvL⟩:=full.2 hMem (xs x hx) hT
    have q1:k⁻¹*c=(b-a)/2:=by rw [hcd];field_simp
    have q2:=mul_lt_mul_of_pos_left hv.1 (inv_pos.2 k0)
    have q3:=mul_lt_mul_of_pos_left hv.2 (inv_pos.2 k0)
    rw [mul_neg,q1] at q2;rw [q1] at q3
    refine ⟨k⁻¹*v+m,⟨by linarith,by linarith⟩,?_⟩
    have e:((k⁻¹*v+m:ℝ):ℂ)+h*I=((k⁻¹:ℝ):ℂ)*((v:ℂ)+π*I)+m:=by rw [←kh'];push_cast;ring
    rw [e]
    exact (hvL.const_mul _).add_const _
  exact ⟨_,Φ,Ψ,p,q,⟨Q,hmP,hmQ,pC,qC,pM,qM,pL,qL⟩,hFullLow,hFullHigh⟩

end GeneralMultibrot.CanonicalQuadIntegral
