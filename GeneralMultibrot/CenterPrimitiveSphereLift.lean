/-
SPDX-License-Identifier: Apache-2.0
Generic finite-fiber boundary extension and homotopy interior lift,
adapted from Kurik MLC/AlignModel.lean pinned 1927e00ddc59.
Actual polynomial sphere homotopies lift in all degrees.
-/
module
public import GeneralMultibrot.CenterPrimitiveSphereIter
public import GeneralMultibrot.PolynomialCovering

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveSphereIter GeneralMultibrot.PrimitiveSphereHorizontal
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelDynamics
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveAccessExhaustion
open scoped Classical
namespace GeneralMultibrot.CenterPrimitiveSphereLift
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

/-- Extension of a lift to boundary points, for a closed map with finite fibers: the cluster set at a boundary point is connected and lies in a fiber. -/
lemma ext_lift {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [T2Space E] [RegularSpace E] [TopologicalSpace X] [T2Space X] {G : E → X} (hG : Continuous G)
    (hcl : IsClosedMap G) (hfin : ∀ w, (G ⁻¹' {w}).Finite) {A B : Set P} (hAB : A ⊆ B) (hB : B ⊆ closure A)
    (hloc : ∀ x ∈ B, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ A)) {K : P → X} {L : P → E} (hK : ContinuousOn K B) (hL : ContinuousOn L A)
    (h : ∀ x ∈ A, G (L x) = K x) : ∃ L' : P → E, ContinuousOn L' B ∧ (∀ x ∈ A, L' x = L x) ∧ ∀ x ∈ B, G (L' x) = K x := by
  have lim : ∀ x ∈ B, ∃ y, Tendsto L (𝓝[A] x) (𝓝 y) := by
    intro x hx
    have ev : ∀ O, IsOpen O → G ⁻¹' {K x} ⊆ O → ∀ᶠ z in 𝓝[A] x, L z ∈ O := fun O hO hS => by
      have h1 : (G '' Oᶜ)ᶜ ∈ 𝓝 (K x) := (hcl _ hO.isClosed_compl).isOpen_compl.mem_nhds (by rintro ⟨y, hy, hy'⟩; exact hy (hS hy'))
      filter_upwards [((hK x hx).mono hAB) h1, self_mem_nhdsWithin] with z hz hzA
      by_contra hzO
      exact hz ⟨L z, hzO, h z hzA⟩
    obtain ⟨U, h1, h2⟩ := (hfin (K x)).t2_separation
    have h3 := ev (⋃ y ∈ G ⁻¹' {K x}, U y) (isOpen_biUnion fun y _ => (h1 y).2) fun y hy => mem_iUnion₂.2 ⟨y, hy, (h1 y).1⟩
    obtain ⟨V₀, hV₀, h4⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h3
    obtain ⟨V, hV, h5, h6⟩ := hloc x hx V₀ hV₀
    have hne : (V ∩ A).Nonempty := mem_closure_iff_nhds.1 (hB hx) V hV
    obtain ⟨z, hz⟩ := hne
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (h4 ⟨h5 hz.1, hz.2⟩ : L z ∈ ⋃ y ∈ G ⁻¹' {K x}, U y)
    have hrest : IsOpen (⋃ y' ∈ G ⁻¹' {K x} \ {y}, U y') := isOpen_biUnion fun y' _ => (h1 y').2
    have h7 : L '' (V ∩ A) ⊆ U y := by
      refine (h6.image L (hL.mono inter_subset_right)).subset_left_of_subset_union (h1 y).2 hrest ?_ ?_ ⟨L z, ⟨z, hz, rfl⟩, hzy⟩
      · exact disjoint_iUnion₂_right.2 fun y' hy' => h2 hy hy'.1 fun h => hy'.2 h.symm
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨y', hy', hu'⟩ := mem_iUnion₂.1 (h4 ⟨h5 hu.1, hu.2⟩ : L u ∈ ⋃ y ∈ G ⁻¹' {K x}, U y)
        by_cases h8 : y' = y
        · exact Or.inl (h8 ▸ hu')
        · exact Or.inr (mem_iUnion₂.2 ⟨y', ⟨hy', h8⟩, hu'⟩)
    refine ⟨y, fun O hO => mem_map.2 ?_⟩
    obtain ⟨O', k1, k2, k3⟩ := mem_nhds_iff.1 hO
    have h9 := ev (O' ∪ ⋃ y' ∈ G ⁻¹' {K x} \ {y}, U y') (k2.union hrest) fun y' hy' => by
      by_cases h8 : y' = y
      · exact Or.inl (h8 ▸ k3)
      · exact Or.inr (mem_iUnion₂.2 ⟨y', ⟨hy', h8⟩, (h1 y').1⟩)
    filter_upwards [h9, inter_mem_nhdsWithin A hV] with u hu huV'
    have huV : u ∈ V ∩ A := huV'.symm
    refine k1 (hu.resolve_right fun hu' => ?_)
    obtain ⟨y', hy', hu'⟩ := mem_iUnion₂.1 hu'
    exact Set.disjoint_left.1 (h2 hy hy'.1 fun h => hy'.2 h.symm) (h7 ⟨u, huV, rfl⟩) hu'
  have c := continuousOn_extendFrom hB lim
  have e : ∀ x ∈ A, extendFrom A L x = L x := fun x hx => by
    have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
    exact extendFrom_eq (subset_closure hx) (hL x hx)
  refine ⟨extendFrom A L, c, e, fun x hx => ?_⟩
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hB hx)
  have h1 : Tendsto (fun z => G (extendFrom A L z)) (𝓝[A] x) (𝓝 (G (extendFrom A L x))) := (hG.tendsto _).comp ((c x hx).mono hAB)
  exact tendsto_nhds_unique h1 (((hK x hx).mono hAB).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using by rw [e z hz, h z hz]))

lemma loc_sq : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := fun x _ U hU => by
  obtain ⟨δ, h1, h2⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ball x δ, ball_mem_nhds _ h1, h2, ((convex_ball x δ).inter ((convex_Icc 0 1).prod (convex_Ioo 0 1))).isPreconnected⟩

lemma loc_seg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Ioo (0 : ℝ) 1) := fun x _ U hU => by
  obtain ⟨δ, h1, h2⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ball x δ, ball_mem_nhds _ h1, h2, ((convex_ball x δ).inter (convex_Ioo 0 1)).isPreconnected⟩

lemma cl_sq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [closure_prod_eq, closure_Icc, closure_Ioo zero_ne_one]

lemma cl_seg : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]

/-- homotopy lifting for a covering over an open surface -/
lemma lift_cov {G : ℂ → ℂ} {F : Set ℂ} (hG : IsCoveringMapOn G Fᶜ) {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1)) (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ F) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, G (γ t) = H (0, t)) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L (Icc 0 1 ×ˢ Ioo 0 1) ∧ (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G (L q) = H q) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, L (0, t) = γ t := by
  set Y : Set ℂ := Fᶜ
  have cov : IsCoveringMap (Y.restrictPreimage G) := hG.isCoveringMap_restrictPreimage
  let h : C(I × Ioo (0 : ℝ) 1, Y) := ⟨fun q => ⟨H (q.1.1, q.2.1), ha _ q.1.2 _ q.2.2⟩,
    Continuous.subtype_mk (hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩) _⟩
  have hlY : ∀ x : Ioo (0 : ℝ) 1, γ x.1 ∈ G ⁻¹' Y := fun x => by rw [mem_preimage, h0 _ x.2]; exact ha _ (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩) _ x.2
  let l : C(Ioo (0 : ℝ) 1, G ⁻¹' Y) := ⟨fun x => ⟨γ x.1, hlY x⟩, Continuous.subtype_mk (hγ.comp_continuous continuous_subtype_val fun x => x.2) hlY⟩
  have H0 : ∀ a, h (0, a) = Y.restrictPreimage G (l a) := fun a => Subtype.ext (h0 _ a.2).symm
  set M := cov.liftHomotopy h l H0
  have M1 := cov.liftHomotopy_lifts h l H0
  have M2 := cov.liftHomotopy_zero h l H0
  let L : ℝ × ℝ → ℂ := fun q => if h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 then (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).1 else 0
  have e : ∀ q (h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1), L q = (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).1 := fun q h => dite_eq_left h
  refine ⟨L, ?_, fun q hq => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) => (M (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)).1 := by fun_prop
    convert this with q
    exact e _ q.2
  · rw [e q hq]; exact congrArg Subtype.val (congrFun M1 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))
  · rw [e (0, x) ⟨⟨le_rfl,zero_le_one⟩, hx⟩]; exact congrArg Subtype.val (M2 ⟨x, hx⟩)

/-- Actual one-step finite sphere fibers, including the unique critical
value and the unique infinity fiber. -/
theorem sphere_finite_fiber (d : ℕ) (hd : 2≤d) (c : ℂ) (w : Sph) :
    ((spherePolynomial d hd c) ⁻¹' {w}).Finite := by
  induction w using OnePoint.rec with
  | infty =>
    refine (finite_singleton (OnePoint.infty : Sph)).subset fun x hx=>?_
    induction x using OnePoint.rec with
    | infty=>rfl
    | coe z=>exact (OnePoint.coe_ne_infty _ hx).elim
  | coe w =>
    have h1 : ((criticalIter d c) ⁻¹' {w}).Finite := by
      simpa using actual_iterate_finite_fiber hd c 1 w
    refine (h1.image ((↑) : ℂ→ Sph)).subset fun x hx=>?_
    induction x using OnePoint.rec with
    | infty=>exact (OnePoint.infty_ne_coe _ hx).elim
    | coe z=>exact ⟨z,OnePoint.coe_injective hx,rfl⟩

/-- Genuine homotopy lifting across both ends of a sphere proper path,
including endpoints at infinity. The disk set contains the actual
critical value and the source set is the exact polynomial preimage. -/
theorem actual_sphere_hom_lift {d : ℕ} (hd : 2≤d) (c : ℂ) (D : Set ℂ) (hD : c∈D)
    (a b : C(I,Sph)) (ha : Proper ((criticalIter d c) ⁻¹' D) a)
    (h : Hom D ((spherePolynomial d hd c).comp a) b) :
    ∃ a',Hom ((criticalIter d c) ⁻¹' D) a a' ∧
      (spherePolynomial d hd c).comp a'=b := by
  let F := criticalIter d c
  let G := spherePolynomial d hd c
  obtain ⟨K,k0,k1,k2⟩ := h
  let pr : ℝ→ I := projIcc 0 1 zero_le_one
  have hpr : ∀ t (ht : t∈Icc (0:ℝ) 1),pr t=⟨t,ht⟩ := fun t ht=>projIcc_of_mem _ ht
  have prI : ∀ t : I,pr t=t := fun t=>projIcc_val _ t
  let k : ℝ×ℝ→ Sph := fun q=>K (pr q.1,pr q.2)
  have kc : Continuous k := K.continuous.comp (by fun_prop)
  have pne : ∀ t∈Ioo (0:ℝ) 1,pr t≠0∧pr t≠1 := fun t ht=>by
    rw [hpr t (Ioo_subset_Icc_self ht)]
    exact ⟨fun h=>ht.1.ne' (congrArg Subtype.val h),fun h=>ht.2.ne (congrArg Subtype.val h)⟩
  have kF : ∀ s,∀ t∈Ioo (0:ℝ) 1,k (s,t)∉holes D := fun s t ht=>(k2 (pr s)).2.2 _ (pne t ht).1 (pne t ht).2
  have xF : ∀ t∈Ioo (0:ℝ) 1,a (pr t)∉holes (F ⁻¹' D) := fun t ht=>ha.2.2 _ (pne t ht).1 (pne t ht).2
  have ni : ∀ {B : Set ℂ} {y : Sph},y∉holes B→ y≠OnePoint.infty := fun h he=>h (Or.inr he)
  have cov := (criticalIter_isCoveringMapOn d (by omega) c).mono (compl_subset_compl.2 (singleton_subset_iff.2 hD))
  obtain ⟨L,l1,l2,l3⟩ := lift_cov cov (H:=fun q=>dn (k q)) (γ:=fun t=>dn (a (pr t)))
    (dn_cont.comp kc.continuousOn fun q hq=>ni (kF q.1 q.2 hq.2))
    (fun s _ t ht hz=>kF s t ht (by have := coe_mem_holes.2 hz;rwa [coe_dn (ni (kF s t ht))] at this))
    (dn_cont.comp (a.continuous.comp continuous_projIcc).continuousOn fun t ht=>ni (xF t ht))
    (fun t ht=>by
      have h1 : k (0,t)=G (a (pr t)) := by
        simp only [k];rw [show pr 0=0 from projIcc_left _,k0];rfl
      rw [h1]
      conv_rhs => rw [←coe_dn (ni (xF t ht))]
      rfl)
  have sq : Icc (0:ℝ) 1×ˢ Ioo (0:ℝ) 1⊆Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1 := prod_mono_right Ioo_subset_Icc_self
  obtain ⟨L',m1,m2,m3⟩ := ext_lift (G:=G) (L:=fun q=>(L q:Sph)) G.continuous
    G.continuous.isClosedMap (sphere_finite_fiber d hd c) sq cl_sq loc_sq kc.continuousOn
    (OnePoint.continuous_coe.comp_continuousOn l1) fun q hq=>by
      rw [show G (L q:Sph)=((criticalIter d c (L q):ℂ):Sph) from rfl,l2 q hq,coe_dn (ni (kF q.1 q.2 hq.2))]
  have m0 : ∀ t∈Icc (0:ℝ) 1,L' (0,t)=a (pr t) := fun t ht=>
    EqOn.of_subset_closure (s:=Ioo (0:ℝ) 1) (f:=fun t=>L' (0,t)) (g:=fun t=>a (pr t))
      (fun t ht=>by change L' (0,t)=_;rw [m2 (0,t) ⟨⟨le_rfl,zero_le_one⟩,ht⟩,l3 t ht,coe_dn (ni (xF t ht))])
      (m1.comp (by fun_prop) fun t ht=>⟨⟨le_rfl,zero_le_one⟩,ht⟩)
      (a.continuous.comp continuous_projIcc).continuousOn Ioo_subset_Icc_self cl_seg ht
  let J : C(I×I,Sph) := ⟨fun q=>L' (q.1,q.2),m1.comp_continuous (by fun_prop) fun q=>⟨q.1.2,q.2.2⟩⟩
  have hJ : ∀ s t : I,G (J (s,t))=K (s,t) := fun s t=>by
    have := m3 ((s:ℝ),(t:ℝ)) ⟨s.2,t.2⟩
    simp only [k,prI] at this
    exact this
  have hH (z : Sph) : z∈holes (F ⁻¹' D)↔G z∈holes D := by
    induction z using OnePoint.rec with
    | infty=>exact iff_of_true (Or.inr rfl) (Or.inr rfl)
    | coe w=>
      change (w:Sph)∈holes (F ⁻¹' D)↔((F w:ℂ):Sph)∈holes D
      rw [coe_mem_holes,coe_mem_holes]
      rfl
  let b' : C(I,Sph) := ⟨fun t=>J (1,t),J.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨b',⟨J,fun t=>?_,fun t=>rfl,fun s=>?_⟩,ContinuousMap.ext fun t=>?_⟩
  · exact (m0 t t.2).trans (by rw [prI])
  · have hf : ∀ t,J (s,t)∈holes (F ⁻¹' D)↔K (s,t)∈holes D := fun t=>by rw [hH,hJ]
    exact ⟨(hf 0).2 (k2 s).1,(hf 1).2 (k2 s).2.1,fun t h0 h1 ht=>(k2 s).2.2 t h0 h1 ((hf t).1 ht)⟩
  · exact (hJ 1 t).trans (k1 t)

end
end GeneralMultibrot.CenterPrimitiveSphereLift
