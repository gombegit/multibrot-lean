/-
SPDX-License-Identifier: Apache-2.0
Additive joint-end strengthening of Kurik CanonicalQuadIntegralD
(pinned public 1927e00ddc59). The original exact elliptic-integral
uniformization, scaling and proof are retained; the boundary cluster
proof is now applied to arbitrary complex within-rectangle filters,
not only vertical filters on ℝ. Source-only under disk guard.
-/
module
public import GeneralMultibrot.CanonicalQuadIntegralD
@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
open GeneralMultibrot.CanonicalQuadIntegral
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
variable {c L T:ℝ}

/-- Same true explicit inverse, for an arbitrary source type. -/
theorem invJointLow (hc:0<c)(B:Bd c L T){E:ℂ→ℂ}(V:Inv c L T E)
    {α:Type*}{l:Filter α}[NeBot l]{p:α→ℂ}{s:ℝ}
    (hp:∀ᶠ y in l,p y∈R L T)(hs:s∈Ioo (-L) L)(ht:Tendsto p l (𝓝 (s:ℂ))):
    ∃x:ℝ,Tendsto (fun y=>E (p y)) l (𝓝 (x:ℂ)):=by
  have k1:Cl ∈ map (fun y=>E (p y)) l:=mem_map.2 (hp.mono fun y hy=>S_sub_Cl (V.m hy))
  have k2:Tendsto (F c) (map (fun y=>E (p y)) l) (𝓝 (s:ℂ)):=by
    rw[tendsto_map'_iff]
    refine ht.congr' ?_
    filter_upwards[hp] with y hy using (V.r _ hy).symm
  obtain ⟨z,hz,hzw,hlz⟩:=lim_of hc B k1 (by rw[ofReal_re];exact hs) k2 fun x hx y hy ex ey=>by
    have ex':=over_bot hc B hx (by rw[ex,ofReal_im])
    have ey':=over_bot hc B hy (by rw[ey,ofReal_im])
    rw[ex',ey']
    rw[ex'] at ex
    rw[ey'] at ey
    exact congrArg ofReal ((re_mono0 c).injective (a₁:=x.re) (a₂:=y.re) (by rw[ex,ey]))
  exact ⟨z.re,by rw[←over_bot hc B hz (by rw[hzw,ofReal_im])];exact hlz⟩

theorem invJointHigh (hc:0<c)(B:Bd c L T){E:ℂ→ℂ}(V:Inv c L T E)
    {α:Type*}{l:Filter α}[NeBot l]{p:α→ℂ}{s:ℝ}
    (hp:∀ᶠ y in l,p y∈R L T)(hs:s∈Ioo (-L) L)(ht:Tendsto p l (𝓝 (s+T*I:ℂ))):
    ∃x∈Ioo (-c) c,Tendsto (fun y=>E (p y)) l (𝓝 (x+π*I:ℂ)):=by
  have k1:Cl∈map (fun y=>E (p y)) l:=mem_map.2 (hp.mono fun y hy=>S_sub_Cl (V.m hy))
  have k2:Tendsto (F c) (map (fun y=>E (p y)) l) (𝓝 (s+T*I:ℂ)):=by
    rw[tendsto_map'_iff]
    refine ht.congr' ?_
    filter_upwards[hp] with y hy using (V.r _ hy).symm
  have hst:=pt s T
  have ov : ∀ x∈Cl,F c x=s+T*I→x=x.re+π*I∧x.re∈Ioo (-c) c:=fun x hx ex=>
    over_top hc B hx (by rw[ex,hst.2]) (by rw[ex,hst.1];exact hs)
  obtain ⟨z,hz,hzw,hlz⟩:=lim_of hc B k1 (by rw[hst.1];exact hs) k2 fun x hx y hy ex ey=>by
    obtain ⟨ex',i1⟩:=ov x hx ex
    obtain ⟨ey',i2⟩:=ov y hy ey
    rw[ex'] at ex
    rw[ey'] at ey
    rw[ex',ey',B.mono.injOn (Ioo_subset_Icc_self i1) (Ioo_subset_Icc_self i2) (by dsimp only[u];rw[ex,ey])]
  obtain ⟨e1,i1⟩:=ov z hz hzw
  exact ⟨z.re,i1,by rw[←e1];exact hlz⟩

def JointEnds (h a b W:ℝ)(Φ:ℂ→ℂ):Prop:=
  (∀x∈Ioo (0:ℝ) W,∃v:ℝ,Tendsto Φ (𝓝[Bx W] (x:ℂ)) (𝓝 (v:ℂ)))∧
  (∀x∈Ioo (0:ℝ) W,∃v∈Ioo a b,Tendsto Φ (𝓝[Bx W] (x+I:ℂ)) (𝓝 (v+h*I:ℂ)))
def QuadMapJoint:Prop:=∀h a b:ℝ,0<h→a<b→∃W Φ Ψ,QU h a b W Φ Ψ∧JointEnds h a b W Φ

theorem quadMapJoint : QuadMapJoint := by
  intro h a b hh hab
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
  refine ⟨2 * L / T, fun w => ((k⁻¹ : ℝ) : ℂ) * E (T * w - L) + m, fun z => (F c (k * (z - m)) + L) / T, ?_, ?_⟩
  · constructor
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


  · constructor
    · intro x hx
      let l:=𝓝[Bx (2*L/T)] (x:ℂ)
      have hNe:NeBot l:=by
        rw[show l=𝓝[Bx (2*L/T)] (x:ℂ) from rfl,←mem_closure_iff_nhdsWithin_neBot]
        -- The horizontal bottom point is approached by the genuine
        -- vertical interior of this rectangle.
        apply mem_closure_of_tendsto (f:=fun y:ℝ=>(x:ℂ)+y*I) (b:=𝓝[>] (0:ℝ))
        · simpa using (Continuous.tendsto (by fun_prop : Continuous (fun y:ℝ=>(x:ℂ)+y*I)) (0:ℝ)).mono_left nhdsWithin_le_nhds
        · exact (pt_ev hx).1
      letI:NeBot l:=hNe
      have hP:∀ᶠ w in l,(T:ℂ)*w-L∈R L T:=Filter.mem_of_superset (self_mem_nhdsWithin (a:=(x:ℂ)) (s:=Bx (2*L/T))) (fun w hw=>sR w hw)
      have hLim:Tendsto (fun w:ℂ=>(T:ℂ)*w-L) l (𝓝 ((T*x-L:ℝ):ℂ)):=by
        have ht: (T:ℂ)*(x:ℂ)-L=((T*x-L:ℝ):ℂ):=by push_cast;ring
        rw[←ht];exact (Continuous.tendsto (by fun_prop) (x:ℂ)).mono_left nhdsWithin_le_nhds
      obtain ⟨v,hv⟩:=invJointLow hc B V hP (xs x hx) hLim
      refine ⟨k⁻¹*v+m,?_⟩
      have hh:= (hv.const_mul ((k⁻¹:ℝ):ℂ)).add_const (m:ℂ)
      push_cast at hh ⊢
      exact hh
    · intro x hx
      let l:=𝓝[Bx (2*L/T)] ((x:ℂ)+I)
      have hNe:NeBot l:=by
        rw[show l=𝓝[Bx (2*L/T)] ((x:ℂ)+I) from rfl,←mem_closure_iff_nhdsWithin_neBot]
        apply mem_closure_of_tendsto (f:=fun y:ℝ=>(x:ℂ)+y*I) (b:=𝓝[<] (1:ℝ))
        · simpa using (Continuous.tendsto (by fun_prop : Continuous (fun y:ℝ=>(x:ℂ)+y*I)) (1:ℝ)).mono_left nhdsWithin_le_nhds
        · exact (pt_ev hx).2
      letI:NeBot l:=hNe
      have hP:∀ᶠ w in l,(T:ℂ)*w-L∈R L T:=Filter.mem_of_superset (self_mem_nhdsWithin (a:=((x:ℂ)+I)) (s:=Bx (2*L/T))) (fun w hw=>sR w hw)
      have hLim:Tendsto (fun w:ℂ=>(T:ℂ)*w-L) l (𝓝 (((T*x-L:ℝ):ℂ)+T*I)):=by
        have ht:(T:ℂ)*((x:ℂ)+I)-L=((T*x-L:ℝ):ℂ)+T*I:=by push_cast;ring
        rw[←ht];exact (Continuous.tendsto (by fun_prop) ((x:ℂ)+I)).mono_left nhdsWithin_le_nhds
      obtain ⟨v,⟨v1,v2⟩,hv⟩:=invJointHigh hc B V hP (xs x hx) hLim
      have q1:k⁻¹*c=(b-a)/2:=by rw[hcd];field_simp
      have q2:=mul_lt_mul_of_pos_left v1 (inv_pos.2 k0)
      have q3:=mul_lt_mul_of_pos_left v2 (inv_pos.2 k0)
      rw[mul_neg,q1] at q2
      rw[q1] at q3
      refine ⟨k⁻¹*v+m,⟨by linarith,by linarith⟩,?_⟩
      have h3:((k⁻¹*v+m:ℝ):ℂ)+h*I=((k⁻¹:ℝ):ℂ)*(v+π*I)+m:=by rw[←kh'];push_cast;ring
      rw[h3];exact (hv.const_mul _).add_const _
end GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
