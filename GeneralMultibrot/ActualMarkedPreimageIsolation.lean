/-
Actual separation of the closed preimage of a raw puzzle piece.
For a Jordan target disk, regular fibers over the boundary imply that
the closure of any one open source component is relatively isolated in
the closed preimage. This discharges the separation hypothesis in
the finite repelling-contact thickening construction.
-/
module
public import GeneralMultibrot.ActualMarkedLittleReturn
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot
open Classical
namespace GeneralMultibrot.ActualMarkedPreimageIsolation

set_option maxHeartbeats 1500000

/-- Actual polynomial iterate is an open map. -/
theorem iterate_isOpenMap {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) :
    IsOpenMap ((criticalIter d c)^[n]) := by
  induction n with
  | zero => simpa using (Homeomorph.refl ℂ).isOpenMap
  | succ n ih =>
    rw [iterate_succ']
    exact (criticalIter_isOpenMap hd c).comp ih

/-- Preimages of bounded sets under the actual degree-d iterate are bounded.
    The proof is the previously verified polynomial escape inequality. -/
theorem iterate_preimage_bounded {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) {V : Set ℂ}
    (hV : Bornology.IsBounded V) : Bornology.IsBounded (((criticalIter d c)^[n]) ⁻¹' V) := by
  obtain ⟨R,hR⟩ := hV.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨max (max 2 ‖c‖) R,?_⟩
  intro z hz
  by_contra h
  have hz0 : max (max 2 ‖c‖) R < ‖z‖ := lt_of_not_ge h
  have hc : ‖c‖ ≤ ‖z‖ := (le_max_right 2 ‖c‖).trans ((le_max_left _ _).trans hz0.le)
  have h2 : (1:ℝ)+1 ≤ ‖z‖ := by
    have := (le_max_left (2:ℝ) ‖c‖).trans ((le_max_left _ _).trans hz0.le)
    linarith
  have he := escape hd (r:=1) le_rfl hc h2 n
  simp only [one_pow,one_mul] at he
  exact (not_lt_of_ge (hR _ hz)) ((le_max_right _ _).trans_lt (hz0.trans_le he))

/-- Neighborhood basis property of a genuine physical Jordan disk.  At any
    point, an arbitrarily small target neighborhood has preconnected trace in
    the actual disk. -/
def TraceConnected (V : Set ℂ) : Prop :=
  ∀ y ∈ closure V, ∀ G : Set ℂ, IsOpen G → y ∈ G →
    ∃ N : Set ℂ, IsOpen N ∧ y ∈ N ∧ N ⊆ G ∧ IsPreconnected (N ∩ V)

theorem traceConnected_homeomorphic_disk (e : ℂ ≃ₜ ℂ) :
    TraceConnected (e '' ball (0:ℂ) 1) := by
  intro y _ G hG hy
  let z := e.symm y
  have hz : z ∈ e ⁻¹' G := by simpa [z] using hy
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((hG.preimage e.continuous).mem_nhds hz)
  let N := e '' ball z r
  refine ⟨N,e.isOpenMap _ isOpen_ball,⟨z,mem_ball_self hr,e.apply_symm_apply _⟩,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hb hw
  · have heq : N ∩ e '' ball (0:ℂ) 1 = e '' (ball z r ∩ ball (0:ℂ) 1) := by
      rw [Set.image_inter e.injective]
    rw [heq]
    exact ((convex_ball z r).inter (convex_ball (0:ℂ) 1)).isPreconnected.image _ e.continuous.continuousOn

/-- Relative isolation in the actual closed preimage. Every source-boundary
    vertex is regular, and the physical target has connected trace in
    arbitrarily small neighborhoods. Then closure of the chosen actual
    preimage component has an open isolating neighborhood. -/
theorem preimage_component_isolated {d n : ℕ} (hd : 2 ≤ d) (c : ℂ) {V : Set ℂ}
    (hV : IsOpen V) (hVt : TraceConnected V)
    (hReg : ∀ z, (criticalIter d c)^[n] z ∈ frontier V →
      deriv ((criticalIter d c)^[n]) z ≠ 0) :
    ∃ W : Set ℂ, IsOpen W ∧
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0) ⊆ W ∧
      ∀ z ∈ W, (criticalIter d c)^[n] z ∈ closure V →
        z ∈ closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0) := by
  let F := (criticalIter d c)^[n]
  let R := F ⁻¹' V
  let U := connectedComponentIn R 0
  let C := closure U
  have hF : Continuous F := return_continuous d c n
  have hFo : IsOpenMap F := iterate_isOpenMap hd c n
  have hRo : IsOpen R := hV.preimage hF
  have hUo : IsOpen U := hRo.connectedComponentIn
  have hUR : U ⊆ R := connectedComponentIn_subset _ _
  have hmap : MapsTo F U V := hUR
  have hFC : MapsTo F C (closure V) := hmap.closure hF
  have hCrel : ∀ x ∈ C, ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧
      ∀ z ∈ O, F z ∈ closure V → z ∈ C := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact ⟨U,hUo,hxU,fun z hz _ => subset_closure hz⟩
    have hclU : C ⊆ U ∪ Rᶜ := by
      simpa [C,U] using CutTopology.closure_comp hRo.isClosed_compl (0:ℂ)
    have hxR : x ∉ R := (hclU hx).resolve_left hxU
    have hxFr : F x ∈ frontier V := by
      rw [hV.frontier_eq]; exact ⟨hFC hx,hxR⟩
    have hstrict := ((iterate_holo d c n).analyticAt x).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (hReg x hxFr)
    let e := hstrict.toOpenPartialHomeomorph F
    have hxsrc : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hFxt : F x ∈ e.target := e.map_source hxsrc
    obtain ⟨N,hNo,hFxN,hNt,hNcon⟩ := hVt (F x) hxFr.1 e.target e.open_target hFxt
    let O := e.symm '' N
    have hOo : IsOpen O := e.isOpen_image_symm_of_subset_target hNo hNt
    have hxO : x ∈ O := ⟨F x,hFxN,e.left_inv hxsrc⟩
    let T := e.symm '' (N ∩ V)
    have hTcon : IsPreconnected T :=
      hNcon.image _ (e.symm.continuousOn.mono (inter_subset_left.trans hNt))
    have hT : T = O ∩ R := by
      ext z; constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨⟨w,hw.1,rfl⟩,?_⟩
        change F (e.symm w) ∈ V
        rw [show F (e.symm w) = w from e.right_inv (hNt hw.1)]
        exact hw.2
      · rintro ⟨⟨w,hw,rfl⟩,hwR⟩
        have hwV : w ∈ V := by
          have hwF : F (e.symm w) = w := e.right_inv (hNt hw)
          rw [← hwF]; exact hwR
        exact ⟨w,⟨hw,hwV⟩,rfl⟩
    obtain ⟨u,huO,huU⟩ := mem_closure_iff.mp hx O hOo hxO
    have huT : u ∈ T := hT.symm ▸ ⟨huO,hUR huU⟩
    have hTU : T ⊆ U := by
      have hh : T ⊆ R := hT ▸ inter_subset_right
      have hsub := hTcon.subset_connectedComponentIn huT hh
      rwa [← connectedComponentIn_eq huU] at hsub
    refine ⟨O,hOo,hxO,?_⟩
    intro z hz hzf
    have hzR : z ∈ closure R := by
      rw [← hFo.preimage_closure_eq_closure_preimage hF]
      exact hzf
    have hzT : z ∈ closure T := by
      rw [hT]; exact hOo.inter_closure ⟨hz,hzR⟩
    exact closure_mono hTU hzT
  have h := fun x : C => hCrel x x.2
  choose O hOo hxO hO using h
  let W := ⋃ x : C, O x
  refine ⟨W,isOpen_iUnion hOo,fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxO ⟨x,hx⟩⟩,?_⟩
  intro z hz hFz
  obtain ⟨x,hzx⟩ := mem_iUnion.mp hz
  exact hO x z hzx hFz

/-- A bounded closed isolating neighborhood avoiding all earlier critical
    phases can be obtained automatically, starting from a compact raw
    preimage component, without requiring separation distances as data. -/
theorem exists_bounded_isolating_neighborhood {d n : ℕ} (hd : 2 ≤ d) (c : ℂ) {V : Set ℂ}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVt : TraceConnected V)
    (hReg : ∀ z, (criticalIter d c)^[n] z ∈ frontier V →
      deriv ((criticalIter d c)^[n]) z ≠ 0)
    (hSkip : ∀ z ∈ closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0),
      ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0) :
    ∃ W : Set ℂ, IsOpen W ∧ Bornology.IsBounded W ∧
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0) ⊆ W ∧
      (∀ z ∈ closure W, (criticalIter d c)^[n] z ∈ closure V →
        z ∈ closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0)) ∧
      ∀ z ∈ W, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0 := by
  let F := (criticalIter d c)^[n]
  let U := connectedComponentIn (F ⁻¹' V) 0
  let C := closure U
  have hCb : Bornology.IsBounded C := ((iterate_preimage_bounded hd c n hVb).subset
    (connectedComponentIn_subset _ _ : U ⊆ F ⁻¹' V)).closure
  have hC : IsCompact C := isCompact_of_isClosed_isBounded isClosed_closure hCb
  obtain ⟨O,hOo,hCO,hO⟩ := preimage_component_isolated hd c hV hVt hReg
  let A : Set ℂ := ⋂ i ∈ Finset.Ioo 0 n, {z : ℂ | (criticalIter d c)^[i] z ≠ 0}
  have hAo : IsOpen A := (Finset.Ioo 0 n).finite_toSet.isOpen_biInter
    (fun i _ => isOpen_ne_fun (return_continuous d c i) continuous_const)
  have hCA : C ⊆ A := by
    intro z hz
    simp only [A,mem_iInter,Finset.mem_Ioo]
    exact fun i hi => hSkip z hz i hi.1 hi.2
  obtain ⟨ε,hε,hεsub⟩ := hC.exists_cthickening_subset_open (hOo.inter hAo) (subset_inter hCO hCA)
  let W := thickening ε C
  have hWcl : closure W ⊆ O ∩ A := (closure_thickening_subset_cthickening _ _).trans hεsub
  refine ⟨W,isOpen_thickening,hCb.thickening,self_subset_thickening hε _,fun z hz hf => hO z (hWcl hz).1 hf,?_⟩
  intro z hz i hi hin
  exact mem_iInter₂.mp (hWcl (subset_closure hz)).2 i (Finset.mem_Ioo.mpr ⟨hi,hin⟩)


/-- Boundary regularity is a genuine consequence of avoiding critical-orbit
    values at the marked target boundary. -/
theorem boundary_regular_of_postcritical_avoidance {d n : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {V : Set ℂ}
    (hAvoid : ∀ i, 0 < i → i ≤ n → (criticalIter d c)^[i] 0 ∉ frontier V) :
    ∀ z, (criticalIter d c)^[n] z ∈ frontier V → deriv ((criticalIter d c)^[n]) z ≠ 0 := by
  intro z hz hder
  obtain ⟨i,hi,he⟩ := (iterate_deriv_zero_iff hd c z n).1 hder
  have hn : (criticalIter d c)^[n-i] 0 = (criticalIter d c)^[n] z := by
    nth_rewrite 1 [← he]
    rw [← iterate_add_apply,Nat.sub_add_cancel hi.le]
  exact hAvoid (n-i) (Nat.sub_pos_of_lt hi) (Nat.sub_le _ _) (hn.symm ▸ hz)

/-- Full finite-contact construction starting from a genuine raw Jordan
    mark; its bounded closed-preimage isolation and boundary regularity
    are derived, not separate premises. This form applies when the raw
    source boundary contacts consist of finitely many repelling vertices
    (as opposed to common positive-length ray arcs). -/
theorem exists_return_from_raw_jordan_marking {d n : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (e : ℂ ≃ₜ ℂ) {E : Finset ℂ}
    (hContact : closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' (e '' ball 0 1)) 0) ⊆
        (e '' ball 0 1) ∪ (E : Set ℂ))
    (hEV : (E : Set ℂ) ⊆ closure (e '' ball 0 1))
    (hFix : ∀ q ∈ E, orbitPoint d c q n = q)
    (hRep : ∀ q ∈ E, 1 < ‖cycleMultiplier d c q n‖)
    (hAvoid : ∀ i, 0 < i → i ≤ n → (criticalIter d c)^[i] 0 ∉ frontier (e '' ball 0 1))
    (hSkip : ∀ z ∈ closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' (e '' ball 0 1)) 0),
       ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0)
    (hOrbit : ∀ j, (((criticalIter d c)^[n])^[j]) 0 ∈
       connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' (e '' ball 0 1)) 0) :
    ∃ L : LittleReturn d c n,
      0 ∈ littleFill L ∧
      ∀ z ∈ L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0 := by
  let V := e '' ball (0:ℂ) 1
  let F := (criticalIter d c)^[n]
  let A := connectedComponentIn (F ⁻¹' V) 0
  let C := closure A
  have hV : IsOpen V := e.isOpenMap _ isOpen_ball
  have hVb : Bornology.IsBounded V := ((isCompact_closedBall (0:ℂ) 1).image e.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hCb : Bornology.IsBounded C := ((iterate_preimage_bounded hd c n hVb).subset
      (connectedComponentIn_subset _ _ : A ⊆ F ⁻¹' V)).closure
  have hC : IsCompact C := isCompact_of_isClosed_isBounded isClosed_closure hCb
  obtain ⟨W,hW,hWb,hCW,hIso,hWSkip⟩ := exists_bounded_isolating_neighborhood hd c hV hVb
    (traceConnected_homeomorphic_disk e) (boundary_regular_of_postcritical_avoidance hd c hAvoid) hSkip
  have hAM : MapsTo F A (V ∪ (E:Set ℂ)) := fun z hz =>
    Or.inl ((connectedComponentIn_subset _ _ : A ⊆ F ⁻¹' V) hz)
  obtain ⟨L,hL0,_,hLskip⟩ := exists_regularized_marked_return hd c hV hVb hC hW hWb
    hCW hContact hEV hIso hFix hRep hWSkip isPreconnected_connectedComponentIn subset_closure hAM hOrbit
  exact ⟨L,hL0,hLskip⟩

end GeneralMultibrot.ActualMarkedPreimageIsolation
