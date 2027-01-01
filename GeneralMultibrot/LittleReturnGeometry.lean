/-
Actual compact polynomial-like filled sets for the degree-d return,
and actual noncritical inverse lifting. The only geometric data are
the explicitly marked genuine domains and their true return-map properties.
-/
module

public import GeneralMultibrot.LittleCycleDynamics
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.FatouComponentCover
open scoped ContinuousMap

namespace GeneralMultibrot.LittleReturnGeometry

/-- Explicit geometric data of an actual unicritical polynomial-like
    restriction of the nth iterate of z^d+c. Its domain closure and boundary
    behavior are kept explicit; no conjugacy, density or a priori bounds in
    the structure. -/
structure LittleReturn (d : ℕ) (c : ℂ) (n : ℕ) where
  U : Set ℂ
  V : Set ℂ
  Uopen : IsOpen U
  Vopen : IsOpen V
  compactClosure : IsCompact (closure U)
  closureIn : closure U ⊆ V
  maps : MapsTo (criticalIter d c)^[n] U V
  frontierAvoid : ∀ z ∈ frontier U, (criticalIter d c)^[n] z ∉ V
  noncritical : ∀ z ∈ U, z ≠ 0 → deriv ((criticalIter d c)^[n]) z ≠ 0

/-- True filled set of the restricted actual return, including all iterate
    conditions rather than an abstract compact model. -/
def littleFill {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) : Set ℂ :=
  {z | ∀ j : ℕ, ((criticalIter d c)^[n])^[j] z ∈ L.U}

def littleCycle {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) : Set ℂ :=
  ⋃ i ∈ Finset.range n, (criticalIter d c)^[i] '' littleFill L

theorem mem_littleFill {d n : ℕ} {c : ℂ} {L : LittleReturn d c n} {z : ℂ} :
    z ∈ littleFill L ↔ ∀ j : ℕ, ((criticalIter d c)^[n])^[j] z ∈ L.U := Iff.rfl

theorem littleFill_subset_U {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) :
    littleFill L ⊆ L.U := by
  intro z hz
  simpa using hz 0

theorem littleFill_return_invariant {d n : ℕ} {c : ℂ} (L : LittleReturn d c n)
    {z : ℂ} (hz : z ∈ littleFill L) : (criticalIter d c)^[n] z ∈ littleFill L := by
  intro j
  rw [← iterate_succ_apply]
  exact hz (j+1)

theorem return_continuous (d : ℕ) (c : ℂ) (n : ℕ) : Continuous ((criticalIter d c)^[n]) :=
  (iterate_holo d c n).continuous

/-- The open-domain filled-set conditions are equivalent to closed-domain
    orbit conditions, using actual boundary avoidance. -/
theorem littleFill_eq_closed {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) :
    littleFill L = ⋂ j : ℕ, ((criticalIter d c)^[n])^[j] ⁻¹' closure L.U := by
  ext z
  simp only [mem_iInter,mem_preimage,mem_littleFill]
  constructor
  · exact fun h j => subset_closure (h j)
  · intro h j
    by_contra hj
    have hfr : ((criticalIter d c)^[n])^[j] z ∈ frontier L.U := by
      rw [L.Uopen.frontier_eq]
      exact ⟨h j,hj⟩
    exact L.frontierAvoid _ hfr (L.closureIn (by simpa [iterate_succ_apply'] using h (j+1)))

/-- Actual little filled set is compact, not postulated. -/
theorem littleFill_isCompact {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) :
    IsCompact (littleFill L) := by
  rw [littleFill_eq_closed]
  refine L.compactClosure.of_isClosed_subset
    (isClosed_iInter (fun j => isClosed_closure.preimage ((return_continuous d c n).iterate j))) ?_
  intro z hz
  simpa using (mem_iInter.mp hz 0)

theorem mem_littleCycle {d n : ℕ} {c : ℂ} {L : LittleReturn d c n} {z : ℂ} :
    z ∈ littleCycle L ↔ ∃ i < n, ∃ u ∈ littleFill L, (criticalIter d c)^[i] u = z := by
  simp only [littleCycle,mem_iUnion₂,Finset.mem_range,mem_image,exists_prop]

/-- Every actual iterate of a point of the little fill belongs to the
    corresponding residue-class phase. -/
theorem littleCycle_residue {d n : ℕ} {c : ℂ} (hn : 0 < n) (L : LittleReturn d c n)
    {u : ℂ} (hu : u ∈ littleFill L) (i : ℕ) :
    (criticalIter d c)^[i] u ∈ (criticalIter d c)^[i%n] '' littleFill L := by
  refine ⟨((criticalIter d c)^[n])^[i/n] u,?_,?_⟩
  · intro j
    rw [← iterate_add_apply]
    exact hu _
  · rw [← iterate_mul,← iterate_add_apply,Nat.mod_add_div]

theorem littleCycle_forward {d n : ℕ} {c : ℂ} (hn : 0 < n) (L : LittleReturn d c n)
    {z : ℂ} (hz : z ∈ littleCycle L) (k : ℕ) : (criticalIter d c)^[k] z ∈ littleCycle L := by
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_littleCycle.1 hz
  rw [← iterate_add_apply]
  obtain ⟨v,hv,he⟩ := littleCycle_residue hn L hu (k+i)
  exact mem_littleCycle.2 ⟨(k+i)%n,Nat.mod_lt _ hn,v,hv,he⟩

theorem littleCycle_compact {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) :
    IsCompact (littleCycle L) :=
  Finset.isCompact_biUnion _ (fun i _ => (littleFill_isCompact L).image (return_continuous d c i))

/-- Actual little phases are contained in the true global filled Julia set. -/
theorem littleCycle_subset_filled {d n : ℕ} {c : ℂ} (hn : 0 < n) (L : LittleReturn d c n) :
    littleCycle L ⊆ filledJuliaSet d c := by
  intro z hz
  change Bornology.IsBounded (range fun k : ℕ => (criticalIter d c)^[k] z)
  refine (littleCycle_compact L).isBounded.subset ?_
  rintro y ⟨k,rfl⟩
  exact littleCycle_forward hn L hz k

/-- At any point of the true interior lying in a little filled set,
    the latter contains a full neighborhood. This is the Cauchy/Schwarz
    bounded-iterate capture argument, actual all-degree. -/
theorem littleFill_interior_at_actual_interior {d n : ℕ} {c z : ℂ} (hd : 2 ≤ d)
    (L : LittleReturn d c n) (hz : z ∈ littleFill L)
    (hi : z ∈ interior (filledJuliaSet d c)) : z ∈ interior (littleFill L) := by
  obtain ⟨r,hr,hrK'⟩ := Metric.isOpen_iff.1 isOpen_interior z hi
  have hrK : ball z r ⊆ filledJuliaSet d c := hrK'.trans interior_subset
  obtain ⟨ε,hε,hthick⟩ := (littleFill_isCompact L).exists_thickening_subset_open L.Uopen
    (littleFill_subset_U L)
  let R := 1+‖c‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hzr : z ∈ ball z r := mem_ball_self hr
  have hb : ∀ k, ∀ w ∈ ball z r, ‖((criticalIter d c)^[n])^[k] w‖ ≤ R := by
    intro k w hw
    rw [← iterate_mul]
    exact iterate_filled_norm_bound d hd (hrK hw) _
  let ρ := min r (ε*r/(2*R))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds z hρ) ?_
  intro w hw j
  have hwr : w ∈ ball z r := ball_subset_ball (min_le_left _ _) hw
  have hwd : dist w z < ε*r/(2*R) := (mem_ball.1 hw).trans_le (min_le_right _ _)
  apply hthick
  refine mem_thickening_iff.2 ⟨((criticalIter d c)^[n])^[j] z,?_,?_⟩
  · intro i
    rw [← iterate_add_apply]
    exact hz _
  · have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (f := ((criticalIter d c)^[n])^[j]) (c := z) (R₁ := r) (R₂ := 2*R)
      (by rw [← iterate_mul]; exact (iterate_holo d c _).differentiableOn)
      (fun v hv => by
        rw [mem_closedBall,dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hb j v hv,hb j z hzr])) hwr
    have he' : dist (((criticalIter d c)^[n])^[j] w) (((criticalIter d c)^[n])^[j] z) < ε :=
      he.trans_lt (calc
        2*R/r * dist w z < 2*R/r*(ε*r/(2*R)) := mul_lt_mul_of_pos_left hwd (by positivity)
        _ = ε := by field_simp)
    exact he'

/-- Actual Fatou component meeting a little filled set is contained in it. -/
theorem fatouComponent_subset_littleFill {d n : ℕ} {c z : ℂ} (hd : 2 ≤ d)
    (L : LittleReturn d c n) (hz : z ∈ littleFill L)
    (hi : z ∈ interior (filledJuliaSet d c)) :
    fatouComponent d c z ⊆ littleFill L := by
  have he : fatouComponent d c z ⊆ interior (littleFill L) := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · exact ⟨z,mem_connectedComponentIn hi,littleFill_interior_at_actual_interior hd L hz hi⟩
    · intro w hw
      have hwK : w ∈ littleFill L :=
        closure_minimal interior_subset (littleFill_isCompact L).isClosed hw.1
      exact littleFill_interior_at_actual_interior hd L hwK (connectedComponentIn_subset _ _ hw.2)
  exact he.trans interior_subset

/-- Properness on the actual marked return domains follows from compact
    closure and actual boundary exclusion; no global polynomial proper
    restriction premise is hidden in the chart. -/
theorem return_preimage_compact {d n : ℕ} {c : ℂ} (L : LittleReturn d c n)
    {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ L.V) :
    IsCompact (L.U ∩ ((criticalIter d c)^[n]) ⁻¹' K) := by
  have he : L.U ∩ ((criticalIter d c)^[n]) ⁻¹' K =
      closure L.U ∩ ((criticalIter d c)^[n]) ⁻¹' K := by
    ext z
    constructor
    · exact fun h => ⟨subset_closure h.1,h.2⟩
    · rintro ⟨hz,hKz⟩
      refine ⟨?_,hKz⟩
      by_contra hu
      have hfr : z ∈ frontier L.U := by rw [L.Uopen.frontier_eq]; exact ⟨hz,hu⟩
      exact L.frontierAvoid z hfr (hKV hKz)
  rw [he]
  exact L.compactClosure.inter_right (hK.isClosed.preimage (return_continuous d c n))

/-- Actual return with its sole critical point removed is a covering
    onto the punctured V. All compactness and local analytic inputs
    are checked on these actual marked domains. -/
theorem return_covering {d n : ℕ} {c : ℂ} (L : LittleReturn d c n) :
    IsCoveringMap (fun x : (L.U ∩ {z | (criticalIter d c)^[n] z ≠ (criticalIter d c)^[n] 0} : Set ℂ) =>
      (⟨(criticalIter d c)^[n] x.1,L.maps x.2.1,x.2.2⟩ :
        (L.V ∩ {w : ℂ | w ≠ (criticalIter d c)^[n] 0} : Set ℂ))) := by
  let F := (criticalIter d c)^[n]
  let U0 := L.U ∩ {z | F z ≠ F 0}
  let V0 := L.V ∩ {w | w ≠ F 0}
  let f : U0 → V0 := fun x => ⟨F x.1,L.maps x.2.1,x.2.2⟩
  have hF := iterate_holo d c n
  have hU0 : IsOpen U0 := L.Uopen.inter (isOpen_ne_fun hF.continuous continuous_const)
  have hV0 : IsOpen V0 := L.Vopen.inter isOpen_ne
  have hfc : Continuous f := Continuous.subtype_mk (hF.continuous.comp continuous_subtype_val) _
  have hproper : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hfc,?_⟩
    intro K hK
    let K' : Set ℂ := ((↑) : V0 → ℂ) '' K
    have hK' := hK.image continuous_subtype_val
    have hKV : K' ⊆ L.V := by rintro _ ⟨x,hx,rfl⟩; exact x.2.1
    have hp := return_preimage_compact L hK' hKV
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : ((↑) : U0 → ℂ) '' (f ⁻¹' K) = L.U ∩ F ⁻¹' K' := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.2.1,f x,hx,rfl⟩
      · rintro ⟨hz,y,hy,he⟩
        have hz' : z ∈ U0 := ⟨hz,by change F z ≠ F 0; rw [← he]; exact y.2.2⟩
        refine ⟨⟨z,hz'⟩,?_,rfl⟩
        change f ⟨z,hz'⟩ ∈ K
        rw [show f ⟨z,hz'⟩ = y from Subtype.ext he.symm]
        exact hy
    rwa [he]
  have hloc : IsLocalHomeomorph f := by
    refine IsLocalHomeomorph.of_comp (g := ((↑) : V0 → ℂ)) ?_
      hV0.isOpenEmbedding_subtypeVal.isLocalHomeomorph hfc
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine IsLocalHomeomorphOn.comp (g := F) (t := U0) (f := ((↑) : U0 → ℂ)) ?_
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hU0.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (fun z _ => z.2)
    refine IsLocalHomeomorphOn.mk _ _ (fun z hz => ?_)
    have hne : z ≠ 0 := fun he => hz.2 (by rw [he])
    have hs := (hF.analyticAt z).hasStrictDerivAt.hasStrictFDerivAt_equiv (L.noncritical z hz.1 hne)
    exact ⟨hs.toOpenPartialHomeomorph _,hs.mem_toOpenPartialHomeomorph_source,fun _ _ => rfl⟩
  have hfib : ∀ y ∈ (univ : Set V0),(f ⁻¹' {y}).Finite := by
    intro y hy
    have hcomp := hproper.isCompact_preimage (isCompact_singleton (x := y))
    refine hcomp.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun e he => ?_))
    obtain ⟨φ,hφ,h⟩ := hloc e
    exact ⟨φ,hφ,h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfib
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hloc).mono (subset_univ _))

/-- Actual analytic lift of a disk avoiding the little fill through the
    marked proper return. The base is contractible and the covering above
    is actual; a local derivative inverse upgrades the continuous lift. -/
theorem lift_return {d n : ℕ} {c : ℂ} (L : LittleReturn d c n)
    (h0 : (0 : ℂ) ∈ littleFill L) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k (ball 0 1)) (hkm : MapsTo k (ball 0 1) (L.V \ littleFill L))
    {w : ℂ} (hw : w ∈ L.U) (he : (criticalIter d c)^[n] w = k 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      MapsTo G (ball 0 1) (L.U \ littleFill L) ∧
      (∀ t ∈ ball 0 1, (criticalIter d c)^[n] (G t) = k t) ∧ G 0 = w := by
  let A : Set ℂ := ball 0 1
  let F := (criticalIter d c)^[n]
  let U0 := L.U ∩ {z | F z ≠ F 0}
  let V0 := L.V ∩ {w | w ≠ F 0}
  let f : U0 → V0 := fun x => ⟨F x.1,L.maps x.2.1,x.2.2⟩
  have cov : IsCoveringMap f := return_covering L
  have hA0 : (0 : ℂ) ∈ A := mem_ball_self one_pos
  have hF0 : F 0 ∈ littleFill L := littleFill_return_invariant L h0
  have hkv : MapsTo k A V0 := by
    intro t ht
    exact ⟨(hkm ht).1,fun h => (hkm ht).2 (h ▸ hF0)⟩
  have hw0 : w ∈ U0 := ⟨hw,fun h => (hkv hA0).2 (he.symm.trans h)⟩
  let k' : C(A,V0) := ⟨fun t => ⟨k t,hkv t.2⟩,
    Continuous.subtype_mk (hk.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2)) _⟩
  letI : ContractibleSpace A := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,hA0⟩
  letI : LocallyPathConnectedSpace A := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨G',⟨hG'0,hG'⟩,-⟩ := cov.existsUnique_continuousMap_lifts k' ⟨0,hA0⟩ ⟨w,hw0⟩ (Subtype.ext he)
  classical
  let G : ℂ → ℂ := fun t => if ht : t ∈ A then (G' ⟨t,ht⟩).1 else 0
  have hGc : ContinuousOn G A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun t : A => (G' t).1) := continuous_subtype_val.comp G'.continuous
    convert h with t
    simp [G,Set.domRestrict_apply]
  have hGU : MapsTo G A U0 := by
    intro t ht
    simp only [G,dif_pos ht]
    exact (G' ⟨t,ht⟩).2
  have hGF : ∀ t ∈ A, F (G t) = k t := by
    intro t ht
    have h := congrArg Subtype.val (congrFun hG' (⟨t,ht⟩ : A))
    simpa [G,f,k',ContinuousMap.comp_apply,dif_pos ht] using h
  have hG0 : G 0 = w := by
    have h := congrArg Subtype.val hG'0
    simpa [G,hA0] using h
  refine ⟨G,?_,?_,hGF,hG0⟩
  · intro t ht
    have hGt : G t ≠ 0 := fun h => (hGU ht).2 (by rw [h])
    have hne := L.noncritical _ (hGU ht).1 hGt
    have hstrict := ((iterate_holo d c n).analyticAt (G t)).hasStrictDerivAt
    let inv := hstrict.localInverse F (deriv F (G t)) (G t) hne
    have hh : HasStrictDerivAt inv (deriv F (G t))⁻¹ (k t) := by
      rw [← hGF t ht]
      exact hstrict.to_localInverse _
    have hK := hk.differentiableAt (isOpen_ball.mem_nhds ht)
    have hcomp := hh.hasDerivAt.differentiableAt.comp t hK
    have hleft : ∀ᶠ u in nhds (G t), inv (F u) = u := hstrict.eventually_left_inverse _
    have hEq : G =ᶠ[nhds t] inv ∘ k := by
      filter_upwards [(hGc.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.eventually hleft,
        isOpen_ball.mem_nhds ht] with u hu huA
      change G u = inv (k u)
      rw [← hGF u huA]
      exact hu.symm
    exact (hcomp.congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro t ht
    refine ⟨(hGU ht).1,fun h => (hkm ht).2 ?_⟩
    rw [← hGF t ht]
    exact littleFill_return_invariant L h

/-- Lift a disk outside the little fill through any finite itinerary of
    actual return steps that stays in the marked U up to its endpoint. -/
theorem lift_return_iterate {d n : ℕ} {c : ℂ} (L : LittleReturn d c n)
    (h0 : (0 : ℂ) ∈ littleFill L) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k (ball 0 1)) (hkm : MapsTo k (ball 0 1) (L.V \ littleFill L)) :
    ∀ (J : ℕ) (w : ℂ), (∀ j < J, ((criticalIter d c)^[n])^[j] w ∈ L.U) →
      ((criticalIter d c)^[n])^[J] w = k 0 →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) (L.V \ littleFill L) ∧
        (∀ t ∈ ball 0 1, ((criticalIter d c)^[n])^[J] (G t) = k t) ∧ G 0 = w
  | 0,w,_,he => ⟨k,hk,hkm,fun _ _ => rfl,he.symm⟩
  | J+1,w,hw,he => by
    let F := (criticalIter d c)^[n]
    obtain ⟨G,g1,g2,g3,g0⟩ := lift_return_iterate L h0 hk hkm J (F w)
      (fun j hj => by rw [← iterate_succ_apply]; exact hw (j+1) (by omega))
      (by rw [← iterate_succ_apply]; exact he)
    obtain ⟨H,h1,h2,h3,h4⟩ := lift_return L h0 g1 g2 (hw 0 (by omega)) g0.symm
    refine ⟨H,h1,fun t ht => ⟨L.closureIn (subset_closure (h2 ht).1),(h2 ht).2⟩,?_,h4⟩
    intro t ht
    rw [iterate_succ_apply,h3 t ht,g3 t ht]

end GeneralMultibrot.LittleReturnGeometry
