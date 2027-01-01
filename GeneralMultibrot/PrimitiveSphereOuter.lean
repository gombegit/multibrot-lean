/-
SPDX-License-Identifier: Apache-2.0
Actual outer sphere access avoiding finitely many disjoint embedded
horizontal arcs. Adapted degree-independent arc facts from Kurik
MLC/KahnTreeA4.lean pinned 1927e00ddc59. The proof uses Janiszewski
first; a last contact with the compact physical disk union gives the
proper start, so even no disk Jordan charts are needed for this lemma.
-/
module
public import GeneralMultibrot.CenterPrimitiveKahnSphereBase
public import GeneralMultibrot.PlanarTopologyFacts

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveSphereHorizontal
open GeneralMultibrot.PrimitiveSphereVertical GeneralMultibrot.CenterPrimitiveSphereIter
open GeneralMultibrot.PlanarTopologyFacts
open scoped Classical
namespace GeneralMultibrot.PrimitiveSphereOuter
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

/-- open connected sets of the plane are arcwise connected -/
lemma arc_open {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) : ∃ A ⊆ O, Arc x y A := by
  refine hc.induction₂' (fun x y => ∃ A ⊆ O, Arc x y A) (fun x hx => ?_) (fun a b c _ _ _ h h' => ?_) hx hy
  · obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hO x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)] with y hy
    have key : ∃ A ⊆ O, Arc x y A := by
      by_cases hxy : x = y
      · subst hxy; exact ⟨{x}, singleton_subset_iff.2 hx, Arc.refl x⟩
      refine ⟨segment ℝ x y, ((convex_ball x ε).segment_subset (mem_ball_self hε) hy).trans h1, AffineMap.lineMap x y, 0, 1, zero_le_one, AffineMap.lineMap_continuous.continuousOn,
        (AffineMap.lineMap_injective ℝ hxy).injOn, by simp, by simp, (segment_eq_image_lineMap ℝ x y).symm⟩
    obtain ⟨A, h2, h3⟩ := key
    exact ⟨⟨A, h2, h3⟩, A, h2, h3.symm⟩
  · obtain ⟨A, a1, a2⟩ := h
    obtain ⟨B, b1, b2⟩ := h'
    obtain ⟨C, c1, c2⟩ := a2.triangle b2
    exact ⟨C, c1.trans (union_subset a1 b1), c2⟩

/-- an arc of the plane followed by a radial ray to `∞` -/
lemma to_infty {u v : ℂ} {A : Set ℂ} (hA : Arc u v A) (huv : u ≠ v) (hv : v ≠ 0) (hr : ∀ t : ℝ, 1 < t → (t : ℂ) * v ∉ A) :
    ∃ γ : C(I, Sph), Function.Injective γ ∧ γ 0 = (u : Sph) ∧ γ 1 = OnePoint.infty ∧ ∀ t, t ≠ 0 → t ≠ 1 → ∃ w : ℂ, γ t = (w : Sph) ∧ w ≠ u ∧ (w ∈ A ∨ ∃ s : ℝ, 1 < s ∧ w = s * v) := by
  obtain ⟨α, a, b, hab, hc, hi, e1, e2, e3⟩ := hA
  -- the arc on `[0, 1/2]`, the ray on `[1/2, 1]`
  let l : ℝ → ℝ := fun t => a + 2 * t * (b - a)
  have hl : ∀ t, 0 ≤ t → t ≤ 1 / 2 → l t ∈ Icc a b := fun t h0 h1 => ⟨by simp only [l]; nlinarith, by simp only [l]; nlinarith⟩
  let G : ℝ → Sph := fun t => if t ≤ 1 / 2 then ((α (l t) : ℂ) : Sph) else if t < 1 then ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph) else OnePoint.infty
  have g1 : ∀ t, t ≤ 1 / 2 → G t = ((α (l t) : ℂ) : Sph) := fun t h => ite_eq_left h
  have g2 : ∀ t, 1 / 2 < t → t < 1 → G t = ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph) := fun t h h' => by simp only [G]; rw [ite_eq_right (not_le.2 h), ite_eq_left h']
  have lh : l (1 / 2) = b := by simp only [l]; ring
  have gh : G (1 / 2) = (v : Sph) := by rw [g1 _ le_rfl, lh, e2]
  have g3 : G 1 = OnePoint.infty := by simp only [G]; rw [ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
  have inv1 : ∀ t : ℝ, 1 / 2 < t → t < 1 → 1 < (2 - 2 * t)⁻¹ := fun t h h' => (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hcont : ContinuousOn G (Icc 0 1) := by
    have c1 : ContinuousOn G (Icc 0 (1 / 2)) := by
      refine ContinuousOn.congr (f := fun t => ((α (l t) : ℂ) : Sph)) ?_ fun t ht => g1 t ht.2
      exact OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) fun t ht => hl t ht.1 ht.2)
    have c2 : ContinuousOn G (Icc (1 / 2) 1) := by
      intro t ht
      rcases ht.2.lt_or_eq with h1 | h1
      · have : ContinuousWithinAt (fun t : ℝ => ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph)) (Icc (1 / 2) 1) t := by
          refine (OnePoint.continuous_coe.continuousAt.comp ?_).continuousWithinAt
          have h0 : ContinuousAt (fun t : ℝ => 2 - 2 * t) t := by fun_prop
          have h2 : ContinuousAt (fun t : ℝ => (2 - 2 * t)⁻¹) t := h0.inv₀ (show 2 - 2 * t ≠ 0 by intro h; linarith)
          exact (Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const
        refine this.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)] with s hs hs'
          rcases hs.1.lt_or_eq with h3 | h3
          · exact g2 s h3 hs'
          · rw [← h3, gh]; norm_num
        · rcases ht.1.lt_or_eq with h3 | h3
          · exact g2 t h3 h1
          · rw [← h3, gh]; norm_num
      · subst h1
        rw [ContinuousWithinAt, g3]
        have h2 : Tendsto (fun t : ℝ => (((2 - 2 * t)⁻¹ : ℝ) * v : ℂ)) (𝓝[<] 1) (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have h3 : Tendsto (fun t : ℝ => 2 - 2 * t) (𝓝[<] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 1) => show (0 : ℝ) < 2 - 2 * t by linarith⟩
            have : Tendsto (fun t : ℝ => 2 - 2 * t) (𝓝 1) (𝓝 (2 - 2 * 1)) := (by fun_prop : Continuous fun t : ℝ => 2 - 2 * t).tendsto 1
            simpa using this.mono_left nhdsWithin_le_nhds
          have h4 := (tendsto_inv_nhdsGT_zero.comp h3).atTop_mul_const (norm_pos_iff.2 hv)
          refine h4.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 1) => ?_)
          simp only [Function.comp_apply]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
        have h5 : Tendsto G (𝓝[<] 1) (𝓝 OnePoint.infty) := by
          have h6 := OnePoint.tendsto_coe_infty.comp (by rw [coclosedCompact_eq_cocompact]; exact h2 : Tendsto (fun t : ℝ => (((2 - 2 * t)⁻¹ : ℝ) * v : ℂ)) (𝓝[<] 1) (coclosedCompact ℂ))
          refine h6.congr' ?_
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with t h7 h8
          exact (g2 t h8 h7).symm
        have h9 : Icc (1 / 2 : ℝ) 1 ⊆ Iio 1 ∪ {1} := fun t ht => ht.2.lt_or_eq
        refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h9)
        rw [nhdsWithin_union, nhdsWithin_singleton]
        exact h5.sup (by rw [tendsto_pure_left]; intro s hs; rw [g3]; exact mem_of_mem_nhds hs)
    have : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [this]; exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  let γ : C(I, Sph) := ⟨fun t => G t, hcont.comp_continuous continuous_subtype_val fun t => t.2⟩
  have cs : ∀ t : I, ((t : ℝ) ≤ 1 / 2 ∧ γ t = ((α (l t) : ℂ) : Sph) ∧ l t ∈ Icc a b) ∨ (1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ γ t = ((((2 - 2 * t)⁻¹ : ℝ) * v : ℂ) : Sph)) ∨ (t = 1 ∧ γ t = OnePoint.infty) := fun t => by
    rcases le_or_gt (t : ℝ) (1 / 2) with h | h
    · exact Or.inl ⟨h, g1 _ h, hl _ t.2.1 h⟩
    · rcases t.2.2.lt_or_eq with h' | h'
      · exact Or.inr (Or.inl ⟨h, h', g2 _ h h'⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext h', by change G t = _; rw [h', g3]⟩)
  have hAα : ∀ s ∈ Icc a b, α s ∈ A := fun s hs => e3 ▸ ⟨s, hs, rfl⟩
  have hab' : a < b := lt_of_le_of_ne hab fun h => huv (by rw [← e1, ← e2, h])
  have hli : ∀ t t' : ℝ, l t = l t' → t = t' := fun t t' h => by
    have h1 : (t - t') * (b - a) = 0 := by simp only [l] at h; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith
  have huA : u ∈ A := e1 ▸ hAα a (left_mem_Icc.2 hab)
  have inv2 : ∀ t t' : ℝ, t < 1 → t' < 1 → (2 - 2 * t)⁻¹ = (2 - 2 * t')⁻¹ → t = t' := fun t t' _ _ h => by
    have := inv_injective h; linarith
  refine ⟨γ, fun t t' h => ?_, ?_, ?_, fun t t0 t1 => ?_⟩
  · rcases cs t with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ <;> rcases cs t' with ⟨k1, k2, k3⟩ | ⟨k1, k1', k2⟩ | ⟨k1, k2⟩ <;> rw [h2, k2] at h
    · exact Subtype.ext (hli _ _ (hi h3 k3 (OnePoint.coe_injective h)))
    · exact (hr _ (inv1 _ k1 k1') (OnePoint.coe_injective h ▸ hAα _ h3)).elim
    · exact (OnePoint.coe_ne_infty _ h).elim
    · exact (hr _ (inv1 _ h1 h1') ((OnePoint.coe_injective h).symm ▸ hAα _ k3)).elim
    · have h3 := mul_right_cancel₀ hv (OnePoint.coe_injective h)
      exact Subtype.ext (inv2 _ _ h1' k1' (by exact_mod_cast h3))
    · exact (OnePoint.coe_ne_infty _ h).elim
    · exact (OnePoint.infty_ne_coe _ h).elim
    · exact (OnePoint.infty_ne_coe _ h).elim
    · rw [h1, k1]
  · change G 0 = _
    rw [g1 0 (by norm_num)]
    have : l 0 = a := by simp [l]
    rw [this, e1]
  · exact g3
  · rcases cs t with ⟨h1, h2, h3⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩
    · refine ⟨_, h2, fun h => t0 ?_, Or.inl (hAα _ h3)⟩
      have h4 := hi h3 (left_mem_Icc.2 hab) (h.trans e1.symm)
      have h5 : l 0 = a := by simp [l]
      exact Subtype.ext (hli _ _ (h4.trans h5.symm))
    · exact ⟨_, h2, fun h => hr _ (inv1 _ h1 h1') (h ▸ huA), Or.inr ⟨_, inv1 _ h1 h1', rfl⟩⟩
    · exact (t1 h1).elim

theorem proper_int {D : Set ℂ} {a : C(I,Sph)} (h : Proper D a) (t : I) : a t∉interior (holes D) := by
  intro ht
  have h1 : t∈closure (Ioo (0:I) 1) := by rw [closure_Ioo zero_ne_one];exact ⟨t.2.1,t.2.2⟩
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff.1 h1 _ (isOpen_interior.preimage a.continuous) ht
  exact h.2.2 s hs'.1.ne' hs'.2.ne (interior_subset hs)

theorem arc_of {a : C(I,Sph)} (hi : Function.Injective a) (ha : ∀ t,a t≠OnePoint.infty) :
    ∃ u v,Arc u v {w:ℂ | (w:Sph)∈range a} := by
  let α : ℝ→ℂ := fun t=>dn (a (projIcc 0 1 zero_le_one t))
  have hα : ∀ t,((α t:ℂ):Sph)=a (projIcc 0 1 zero_le_one t) := fun t=>coe_dn (ha _)
  have hc : Continuous α := dn_cont.comp_continuous (a.continuous.comp continuous_projIcc) fun t=>ha _
  refine ⟨α 0,α 1,α,0,1,zero_le_one,hc.continuousOn,fun s hs t ht h=>?_,rfl,rfl,?_⟩
  · have h1 := hi ((hα s).symm.trans ((congrArg _ h).trans (hα t)))
    rw [projIcc_of_mem _ hs,projIcc_of_mem _ ht] at h1
    exact congrArg Subtype.val h1
  · ext w;constructor
    · rintro ⟨t,_,rfl⟩;exact ⟨_,(hα t).symm⟩
    · rintro ⟨t,ht⟩;exact ⟨t,t.2,OnePoint.coe_injective ((hα t).trans (by rw [projIcc_val];exact ht))⟩

theorem finite_disjoint_arcs_compl (A : Set (Set ℂ)) (hFin : A.Finite)
    (ha : ∀ X∈A,∃ u v,Arc u v X) (hd : A.PairwiseDisjoint id) :
    IsPreconnected (⋃₀ A)ᶜ := by
  classical
  have hC : ∀ X∈A,IsCompact X := fun X hX=>by obtain ⟨_,_,h⟩:=ha X hX;exact h.isCompact
  have hf : ∀ X∈A,IsPreconnected Xᶜ := by
    intro X hX
    obtain ⟨u,v,α,a,b,hab,hc,hi,_,_,rfl⟩ := ha X hX
    exact simple_arc_full α a b hab hc hi
  have step (S : Finset (Set ℂ)) (hS : ↑S⊆A) : IsPreconnected (⋃ X∈S,X)ᶜ := by
    induction S using Finset.induction_on with
    | empty=>simpa using (isPreconnected_univ : IsPreconnected (univ:Set ℂ))
    | @insert X S hX ih =>
      have hXS : X∈A := hS (Finset.mem_insert_self _ _)
      have hSub : ↑S⊆A := fun Y hY=>hS (Finset.mem_insert_of_mem hY)
      have he : (⋃ Y∈insert X S,Y)=X∪⋃ Y∈S,Y := by ext;simp [Finset.mem_insert]
      rw [he]
      have hK : IsCompact (⋃ Y∈S,Y) := S.finite_toSet.isCompact_biUnion fun Y hY=>hC Y (hSub hY)
      have hInt : X∩⋃ Y∈S,Y=∅ := by
        apply eq_empty_iff_forall_notMem.2
        rintro z ⟨hz,hz'⟩
        obtain ⟨Y,hY,hzY⟩ := mem_iUnion₂.1 hz'
        exact Set.disjoint_left.1 (hd hXS (hSub hY) fun e=>hX (e.symm ▸ hY)) hz hzY
      exact janiszewski_first _ _ (hC X hXS) hK (hf X hXS) (ih hSub) (hInt.symm ▸ isPreconnected_empty)
  rw [sUnion_eq_biUnion]
  simpa using step hFin.toFinset (by simp)

def EmbeddedHoriz (D : Set ℂ) (a : C(I,Sph)) : Prop :=
  Proper D a∧a 0∈diskImage D∧a 1∈diskImage D∧Function.Injective a

/-- The actual sphere's outer component contains an embedded arc
from the compact base disk union to infinity disjoint from every
embedded horizontal representative (unless two representatives have
equal range, in which case the union uses that arc only once). -/
theorem actual_outer_access (D : Set ℂ) (hDC : IsCompact D) (hInt : (interior D).Nonempty)
    (L : List C(I,Sph)) (hL : ∀ a∈L,EmbeddedHoriz D a)
    (hDis : ∀ a∈L,∀ b∈L,range a=range b∨Disjoint (range a) (range b)) :
    ∃ v : C(I,Sph),SphereVArc D D v∧Function.Injective v∧
      ∀ a∈L,Disjoint (range a) (range v) := by
  have hni : ∀ a∈L,∀ t,a t≠OnePoint.infty := by
    intro a ha t he
    by_cases h0 : t=0
    · exact diskImage_not_infty ((h0 ▸ he) ▸ (hL a ha).2.1)
    by_cases h1 : t=1
    · exact diskImage_not_infty ((h1 ▸ he) ▸ (hL a ha).2.2.1)
    exact (hL a ha).1.2.2 t h0 h1 (Or.inr he)
  let pl : C(I,Sph)→Set ℂ := fun a=>{w:ℂ | (w:Sph)∈range a}
  let A : Set (Set ℂ) := pl '' {a | a∈L}
  have hFA : A.Finite := (List.finite_toSet L).image _
  have hArc : ∀ X∈A,∃ u v,Arc u v X := by
    rintro _ ⟨a,ha,rfl⟩;exact arc_of (hL a ha).2.2.2 (hni a ha)
  have hDA : A.PairwiseDisjoint id := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hne
    have h := (hDis a ha b hb).resolve_left fun h=>hne (by simp only [pl];rw [h])
    exact Set.disjoint_left.2 fun w hw hw'=>Set.disjoint_left.1 h hw hw'
  let C := ⋃₀ A
  have hCC : IsCompact C := by
    rw [show C=⋃₀ A from rfl,sUnion_eq_biUnion]
    exact hFA.isCompact_biUnion fun X hX=>by obtain ⟨u,v,h⟩:=hArc X hX;exact h.isCompact
  let X := D∪C
  have hXC : IsCompact X := hDC.union hCC
  obtain ⟨r,hr0,hr⟩ : ∃ r : ℝ,0<r∧∀ z∈X,‖z‖≤r := by
    obtain ⟨R,hR⟩:=hXC.isBounded.exists_norm_le
    exact ⟨|R|+1,by positivity,fun z hz=>(hR _ hz).trans ((le_abs_self R).trans (by linarith))⟩
  let P : ℂ := ((r+1:ℝ):ℂ)
  have nP : ‖P‖=r+1 := by rw [show P=((r+1:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have P0 : P≠0 := norm_ne_zero_iff.1 (by rw [nP];linarith)
  have hPX : P∉X := fun h=>by have:=hr P h;linarith
  obtain ⟨z,hz⟩ := hInt
  have hzD := interior_subset hz
  have hzC : z∉C := by
    rintro ⟨_,⟨a,ha,rfl⟩,t,ht⟩
    apply proper_int (hL a ha).1 t
    rw [ht]
    apply mem_interior.2
    refine ⟨inc '' interior D,?_,OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior,mem_image_of_mem _ hz⟩
    rintro _ ⟨w,hw,rfl⟩
    exact coe_mem_holes.2 (interior_subset hw)
  obtain ⟨B,hB,hArcB⟩ := arc_open hCC.isClosed.isOpen_compl (finite_disjoint_arcs_compl A hFA hArc hDA)
    (show P∈Cᶜ from fun h=>hPX (Or.inr h)) hzC
  obtain ⟨u,hu,B',hB',hArcB',hB'D⟩ := hArcB.first hDC.isClosed hzD
  let ry : Set ℂ := (fun s:ℝ=>(s:ℂ)*P) '' Ici 1
  have hRy : IsClosed ry := by
    have he : ry=(fun w:ℂ=>w/P) ⁻¹' (Complex.ofReal '' Ici 1) := by
      ext w;constructor
      · rintro ⟨s,hs,rfl⟩;exact ⟨s,hs,by simp only;rw [mul_div_cancel_right₀ _ P0]⟩
      · rintro ⟨s,hs,h⟩;exact ⟨s,hs,by change (s:ℂ)=w/P at h;change (s:ℂ)*P=w;rw [h,div_mul_cancel₀ _ P0]⟩
    rw [he]
    exact (Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici).preimage (by fun_prop)
  obtain ⟨v,⟨s₀,hs₀,hv⟩,B'',hB'',hArcB'',hB''ry⟩ := hArcB'.symm.first hRy
    (show P∈ry from ⟨1,le_rfl,by simp⟩)
  change 1≤s₀ at hs₀
  change (s₀:ℂ)*P=v at hv
  have hNorm (t : ℝ) (ht : 1≤t) : r<‖(t:ℂ)*P‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith),nP]
    nlinarith
  have vX : v∉X := fun h=>by
    have hN := hNorm s₀ hs₀
    rw [hv] at hN
    exact hN.not_ge (hr v h)
  have huv : u≠v := fun h=>vX (Or.inl (h ▸ hu))
  have hv0 : v≠0 := by rw [←hv];exact mul_ne_zero (by exact_mod_cast (by linarith : s₀≠0)) P0
  have hFar (t : ℝ) (ht : 1<t) : (t:ℂ)*v∉X := by
    intro he
    rw [←hv,←mul_assoc,←Complex.ofReal_mul] at he
    exact (hNorm (t*s₀) (by nlinarith [mul_nonneg (sub_nonneg.2 ht.le) (sub_nonneg.2 hs₀)])).not_ge (hr _ he)
  have ht (t : ℝ) (ht : 1<t) : (t:ℂ)*v∈ry∧(t:ℂ)*v≠v := by
    refine ⟨⟨t*s₀,mem_Ici.2 (by nlinarith [mul_nonneg (sub_nonneg.2 ht.le) (sub_nonneg.2 hs₀)]),by rw [←hv];push_cast;ring⟩,fun h=>?_⟩
    have h1 : (t:ℂ)=1 := mul_right_cancel₀ hv0 (h.trans (one_mul v).symm)
    exact ht.ne' (by exact_mod_cast h1)
  obtain ⟨γ,hγ,hγ0,hγ1,hγ'⟩ := to_infty hArcB'' huv hv0 fun t h1 h2=>by
    have h3 : (t:ℂ)*v∈B''∩ry := ⟨h2,(ht t h1).1⟩
    rw [hB''ry] at h3
    exact (ht t h1).2 h3
  have hInterior (t : I) (h0 : t≠0) (h1 : t≠1) : ∃ w∉X,γ t=(w:Sph) := by
    obtain ⟨w,he,hw,hW|⟨s,hs,hs'⟩⟩ := hγ' t h0 h1
    · refine ⟨w,?_,he⟩
      rintro (hD|hC)
      · have h : w∈B'∩D := ⟨hB'' hW,hD⟩
        rw [hB'D] at h
        exact hw h
      · exact hB (hB' (hB'' hW)) hC
    · exact ⟨w,hs'.symm ▸ hFar s hs,he⟩
  have hP : Proper D γ := ⟨by rw [hγ0];exact coe_mem_holes.2 hu,by rw [hγ1];exact Or.inr rfl,fun t h0 h1 h=>by
    obtain ⟨w,hw,he⟩ := hInterior t h0 h1
    rw [he,coe_mem_holes] at h
    exact hw (Or.inl h)⟩
  refine ⟨γ,⟨hP,by rw [hγ0];exact coe_mem_diskImage.2 hu,hγ1,γ,sphere_proper_refl hP,hγ⟩,hγ,fun a ha=>Set.disjoint_left.2 ?_⟩
  rintro _ ⟨s,rfl⟩ ⟨t,he⟩
  have key (w : ℂ) (h : γ t=(w:Sph)) : w∈C := ⟨pl a,⟨a,ha,rfl⟩,s,he.symm.trans h⟩
  by_cases h0 : t=0
  · exact hB (hB' hArcB'.right_mem) (key u (h0 ▸ hγ0))
  by_cases h1 : t=1
  · exact hni a ha s (he.symm.trans (h1 ▸ hγ1))
  obtain ⟨w,hw,hw'⟩ := hInterior t h0 h1
  exact hw (Or.inr (key w hw'))

end
end GeneralMultibrot.PrimitiveSphereOuter
