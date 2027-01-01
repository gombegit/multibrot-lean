/-
Actual connectedness and full phase-cycle of a unicritical return from
a full bounded target and trapped critical orbit. No hybrid chart or
degree-two argument is used.
-/
module
public import GeneralMultibrot.ActualPreimageFullness
public import GeneralMultibrot.ActualFilledTargetPullback
public import GeneralMultibrot.TauCeti.Topology.Continuum

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.LittleCycleFullness
open Classical
namespace GeneralMultibrot.ActualLittleConnected

set_option maxHeartbeats 1500000

/-- An actual forward intermediate image of a bounded polynomial preimage
    component is the corresponding actual shorter preimage component.
    Surjectivity is proved by relative closedness and openness. -/
theorem phase_image_component {d n i : ℕ} (hd : 2 ≤ d) (c : ℂ) (hi : i ≤ n)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    {a : ℂ} (ha : (criticalIter d c)^[n] a ∈ V) :
    (criticalIter d c)^[i] '' connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a =
      connectedComponentIn (((criticalIter d c)^[n-i]) ⁻¹' V) ((criticalIter d c)^[i] a) := by
  let F := (criticalIter d c)^[n]
  let G := (criticalIter d c)^[i]
  let H := (criticalIter d c)^[n-i]
  let U := connectedComponentIn (F ⁻¹' V) a
  let D := connectedComponentIn (H ⁻¹' V) (G a)
  have hcomp (z : ℂ) : H (G z) = F z := by
    change ((criticalIter d c)^[n-i]) (((criticalIter d c)^[i]) z) = (criticalIter d c)^[n] z
    rw [← iterate_add_apply,Nat.sub_add_cancel hi]
  have hF := return_continuous d c n
  have hG := return_continuous d c i
  have hFo : IsOpen (F ⁻¹' V) := hVo.preimage hF
  have hUo : IsOpen U := hFo.connectedComponentIn
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hUm : MapsTo F U V := connectedComponentIn_subset _ _
  have hDsub : D ⊆ H ⁻¹' V := connectedComponentIn_subset _ _
  have hGD : G '' U ⊆ D := by
    apply (isPreconnected_connectedComponentIn : IsPreconnected U).image _ hG.continuousOn |>.subset_connectedComponentIn
      (mem_image_of_mem _ haU)
    rintro _ ⟨z,hz,rfl⟩
    change H (G z) ∈ V
    rw [hcomp]
    exact hUm hz
  have hUcl : IsCompact (closure U) :=
    ((iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _ : U ⊆ F ⁻¹' V)).isCompact_closure
  have hGUcl : closure (G '' U) ⊆ G '' closure U :=
    closure_minimal (image_mono subset_closure) (hUcl.image hG).isClosed
  have hclU : closure U ⊆ U ∪ (F ⁻¹' V)ᶜ := by
    simpa [U] using CutTopology.closure_comp hFo.isClosed_compl a
  have hRel : closure (G '' U) ∩ D ⊆ G '' U := by
    rintro z ⟨hz,hzD⟩
    obtain ⟨w,hw,rfl⟩ := hGUcl hz
    have hwF : F w∈V := by rw [← hcomp]; exact hDsub hzD
    exact ⟨w,(hclU hw).resolve_right (fun hh => hh hwF),rfl⟩
  have hOpen : IsOpen (G '' U) := iterate_isOpenMap hd c i _ hUo
  have hDC : IsPreconnected D := isPreconnected_connectedComponentIn
  exact subset_antisymm hGD (hDC.subset_of_closure_inter_subset hOpen
    ⟨G a,hGD (mem_image_of_mem _ haU),mem_image_of_mem _ haU⟩ hRel)

/-- A noncritical actual sheet over a full bounded open domain is injective
    on any connected open source mapping into it, if that target omits the
    critical value. This is the verified degree-d power-lift homotopy. -/
theorem noncritical_full_sheet_inj {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {U V : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (hCV : c ∉ V) (hmap : MapsTo (criticalIter d c) U V) :
    InjOn (criticalIter d c) U := by
  intro a ha b hb he
  have hpath := hUo.isConnected_iff_isPathConnected.mp ⟨⟨a,ha⟩,hUc⟩
  let J := hpath.joinedIn a ha b hb
  have hp : ∀ t, J.somePath t^d+c∈V := fun t => hmap (J.somePath_mem t)
  have hab : a^d=b^d := by
    change a^d+c=b^d+c at he
    exact add_right_cancel he
  exact power_lift_closed_of_full (by omega : 0<d) hVb hVf hCV J.somePath hab hp

/-- For the actual critical return component with full target and no
    earlier critical phase, the fiber over F(0) in its source consists
    only of 0. No multiplicity or conjugacy assumption is needed. -/
theorem critical_return_fiber_unique {d n : ℕ} (hd : 2 ≤ d) (c : ℂ) (hn : 0 < n)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (h0 : (criticalIter d c)^[n] 0 ∈ V)
    (hSkip : ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
      ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0) :
    ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
      (criticalIter d c)^[n] z = (criticalIter d c)^[n] 0 → z=0 := by
  let f := criticalIter d c
  let U := connectedComponentIn (f^[n] ⁻¹' V) 0
  let W : ℕ→Set ℂ := fun i => (f^[i]) '' U
  have h0U : (0:ℂ)∈U := mem_connectedComponentIn h0
  have hWopen (i : ℕ) : IsOpen (W i) := iterate_isOpenMap hd c i _
    (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hWcon (i : ℕ) : IsPreconnected (W i) :=
    (isPreconnected_connectedComponentIn : IsPreconnected U).image _ (return_continuous d c i).continuousOn
  have hWphase (i : ℕ) (hi : i ≤ n) :
      W i = connectedComponentIn (f^[n-i] ⁻¹' V) (f^[i] 0) :=
    phase_image_component hd c hi hVo hVb h0
  have hWb (i : ℕ) (hi : i ≤ n) : Bornology.IsBounded (W i) := by
    rw [hWphase i hi]
    exact (iterate_preimage_bounded hd c (n-i) hVb).subset (connectedComponentIn_subset _ _)
  have hWfull (i : ℕ) (hi : i ≤ n) : IsPreconnected (W i)ᶜ := by
    rw [hWphase i hi]
    exact actual_return_source_full hd hVo hVb hVf
  have hstep (i : ℕ) : f '' W i = W (i+1) := by
    change f '' (f^[i] '' U) = f^[i+1] '' U
    rw [image_image]
    congr 1
    funext z
    exact (iterate_succ_apply' f i z).symm
  have hInj (i : ℕ) (hi : 0 < i) (hin : i < n) : InjOn f (W i) := by
    have hcrit : (0:ℂ) ∉ W i := by
      rintro ⟨z,hz,he⟩
      exact hSkip z hz i hi hin he
    have hcNext : c ∉ W (i+1) := by
      rw [← hstep i]
      rintro ⟨z,hz,hzF⟩
      change z^d+c=c at hzF
      have hzD : z^d=0 := by linear_combination hzF
      have hz0 : z=0 := by by_contra hh; exact pow_ne_zero d hh hzD
      exact hcrit (hz0 ▸ hz)
    have hmap : MapsTo f (W i) (W (i+1)) := fun z hz => by rw [← hstep i]; exact mem_image_of_mem f hz
    exact noncritical_full_sheet_inj hd c (hWopen i) (hWcon i) (hWb (i+1) (by omega))
      (hWfull (i+1) (by omega)) hcNext hmap
  intro z hz he
  have down : ∀ k ≤ n-1, f^[n-k] z = f^[n-k] 0 := by
    intro k
    induction k with
    | zero => exact fun _ => by simpa using he
    | succ k ih =>
      intro hk
      have hkn : k≤n-1 := by omega
      have hj : 0 < n-(k+1) := by omega
      have hj' : n-(k+1)<n := by omega
      have hEq := ih hkn
      have he' : f (f^[n-(k+1)] z) = f (f^[n-(k+1)] 0) := by
        rw [← iterate_succ_apply' f (n-(k+1)) z,← iterate_succ_apply' f (n-(k+1)) 0,
          show (n-(k+1)).succ=n-k by omega]
        exact hEq
      exact hInj _ hj hj' ⟨z,hz,rfl⟩ ⟨0,h0U,rfl⟩ he'
  have h1 := down (n-1) le_rfl
  rw [show n-(n-1)=1 by omega,iterate_one] at h1
  change z^d+c=0^d+c at h1
  rw [zero_pow (by omega : d≠0)] at h1
  have hzD : z^d=0 := add_right_cancel h1
  by_contra hz0
  exact pow_ne_zero d hz0 hzD

/-- A compact relative preimage in a genuine open source is connected
    whenever the compact target is connected, contains the marked value,
    and that value has exactly one source preimage. This is an elementary
    compact quasi-component argument for continuous open maps. -/
theorem compact_preimage_connected_of_one_fiber {F : ℂ→ℂ} (hF : Continuous F)
    (hFo : IsOpenMap F) {U C : Set ℂ} (hUo : IsOpen U)
    (hC : IsPreconnected C) (hP : IsCompact (U ∩ F ⁻¹' C))
    {a : ℂ} (haU : a∈U) (haC : F a∈C)
    (hUnique : ∀ z∈U, F z=F a → z=a) :
    IsPreconnected (U ∩ F ⁻¹' C) := by
  let P := U ∩ F ⁻¹' C
  let a' : P := ⟨a,haU,haC⟩
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have hAll : ∀ x : P, x ∈ connectedComponent a' := by
    intro x
    by_contra hx
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hx
    push Not at hx
    obtain ⟨S,hS⟩ := hx
    obtain ⟨O,hOo,hOS⟩ := isOpen_induced_iff.1 S.2.1.isOpen
    -- Use the complementary clopen piece containing x, not a'.
    let B : Set ℂ := Subtype.val '' ((S : Set P)ᶜ)
    have hBc : IsCompact B := (S.2.1.compl.isClosed.isCompact).image continuous_subtype_val
    have hBmap : F '' B ⊆ C := by
      rintro _ ⟨_,⟨w,_,rfl⟩,rfl⟩
      exact w.2.2
    obtain ⟨Q,hQo,hQS⟩ := isOpen_induced_iff.1 S.2.1.compl.isOpen
    have hB : B = P ∩ Q := by
      ext z; constructor
      · rintro ⟨w,hw,rfl⟩
        have hwQ : w ∈ Subtype.val ⁻¹' Q := by rwa [hQS]
        exact ⟨w.2,hwQ⟩
      · rintro ⟨hzP,hzQ⟩
        refine ⟨⟨z,hzP⟩,?_,rfl⟩
        rw [← hQS]
        exact hzQ
    have hImage : F '' B = C ∩ F '' (U ∩ Q) := by
      rw [hB]
      ext z; constructor
      · rintro ⟨w,⟨hwP,hwQ⟩,rfl⟩
        exact ⟨hwP.2,⟨w,⟨hwP.1,hwQ⟩,rfl⟩⟩
      · rintro ⟨hz,⟨w,⟨hwU,hwQ⟩,rfl⟩⟩
        exact ⟨w,⟨⟨hwU,hz⟩,hwQ⟩,rfl⟩
    have hEo : IsOpen (F '' (U ∩ Q)) := hFo _ (hUo.inter hQo)
    have hEc : IsClosed (F '' B) := (hBc.image hF).isClosed
    have hxB : (x:ℂ)∈B := ⟨x,hS,rfl⟩
    have hxE : F (x:ℂ)∈F '' (U ∩ Q) :=
      (show F (x:ℂ)∈C ∩ F '' (U ∩ Q) by rw [← hImage]; exact mem_image_of_mem _ hxB).2
    have hCsub : C ⊆ F '' (U ∩ Q) := by
      intro z hzC
      by_contra hnot
      have hne : z∉F '' B := fun hm => hnot ((hImage ▸ hm).2)
      have hX : C ⊆ F '' (U ∩ Q) ∪ (F '' B)ᶜ := by
        intro v hv
        by_cases h : v ∈ F '' B
        · exact Or.inl (hImage ▸ h).2
        · exact Or.inr h
      obtain ⟨v,hvC,hv⟩ := hC (F '' (U ∩ Q)) (F '' B)ᶜ hEo hEc.isOpen_compl hX
        ⟨F x,x.2.2,hxE⟩ ⟨z,hzC,hne⟩
      exact hv.2 (hImage.symm ▸ ⟨hvC,hv.1⟩)
    have haIm : F a ∈ F '' B := hImage.symm ▸ ⟨haC,hCsub haC⟩
    obtain ⟨z,hz,he⟩ := haIm
    obtain ⟨w,hw,rfl⟩ := hz
    have hw0 := hUnique _ w.2.1 he
    have hwA : w=a' := Subtype.ext hw0
    exact hw (hwA.symm ▸ S.2.2)
  have hEq : (connectedComponent a' : Set P) = univ := eq_univ_iff_forall.mpr hAll
  have hPc : IsPreconnected (univ : Set P) := hEq ▸ isPreconnected_connectedComponent
  have him : Subtype.val '' (univ : Set P) = P := by simp
  change IsPreconnected P
  rw [← him]
  exact hPc.image _ continuous_subtype_val.continuousOn


/-- The nested compact inverse images of a genuine actual full-target
    unicritical return are connected: the critical-value fiber is unique,
    and every compact inverse level contains the trapped critical orbit. -/
theorem actual_littleFill_connected {d n : ℕ} (hd : 2 ≤ d) {c : ℂ} (hn : 0 < n)
    (L : LittleReturn d c n)
    (hUeq : L.U = connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVb : Bornology.IsBounded L.V) (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0)
    (h0 : (0:ℂ)∈littleFill L) : IsConnected (littleFill L) := by
  let F := (criticalIter d c)^[n]
  let K := littleFill L
  have hF : Continuous F := return_continuous d c n
  have hFo : IsOpenMap F := iterate_isOpenMap hd c n
  have h0U : (0:ℂ)∈L.U := littleFill_subset_U L h0
  have h0V : F 0∈L.V := L.maps h0U
  have hUnpre : IsPreconnected L.U := by rw [hUeq]; exact isPreconnected_connectedComponentIn
  have hUnique : ∀ z∈L.U, F z=F 0 → z=0 := by
    rw [hUeq]
    exact critical_return_fiber_unique hd c hn L.Vopen hVb hVf h0V (hUeq ▸ hSkip)
  let C : ℕ → Set ℂ := Nat.rec (closure L.U) (fun _ T => L.U ∩ F ⁻¹' T)
  have hCstep (j : ℕ) : C (j+1) = L.U ∩ F ⁻¹' C j := rfl
  have hCK (j : ℕ) : K ⊆ C j := by
    induction j with
    | zero => exact (littleFill_subset_U L).trans subset_closure
    | succ j ih =>
      rw [hCstep]
      intro z hz
      exact ⟨littleFill_subset_U L hz,ih (littleFill_return_invariant L hz)⟩
  have hCcl (j : ℕ) : C j ⊆ closure L.U := by
    cases j with
    | zero => exact subset_rfl
    | succ j => rw [hCstep]; exact inter_subset_left.trans subset_closure
  have hCcomp (j : ℕ) : IsCompact (C j) ∧ IsPreconnected (C j) := by
    induction j with
    | zero => exact ⟨L.compactClosure,hUnpre.closure⟩
    | succ j ih =>
      have hcmp : IsCompact (L.U ∩ F ⁻¹' C j) :=
        return_preimage_compact L ih.1 ((hCcl j).trans L.closureIn)
      rw [hCstep]
      exact ⟨hcmp,compact_preimage_connected_of_one_fiber hF hFo L.Uopen ih.2 hcmp h0U
        (hCK j (littleFill_return_invariant L h0)) hUnique⟩
  have hCne (j : ℕ) : (C j).Nonempty := ⟨0,hCK j h0⟩
  have hCdesc (j : ℕ) : C (j+1) ⊆ C j := by
    induction j with
    | zero => rw [hCstep]; exact inter_subset_left.trans subset_closure
    | succ j ih =>
      rw [hCstep (j+1),hCstep j]
      exact inter_subset_inter_right _ (preimage_mono ih)
  have hCanti : Antitone C := antitone_nat_of_succ_le hCdesc
  have hDir : Directed (· ⊇ ·) C :=
    fun i j => ⟨max i j,hCanti (le_max_left _ _),hCanti (le_max_right _ _)⟩
  have hInter : K = ⋂ j : ℕ, C j := by
    ext z
    constructor
    · exact fun hz => mem_iInter.mpr fun j => hCK j hz
    · intro hz
      have hiter (k : ℕ) : ∀ j, F^[k] z ∈ C j := by
        induction k with
        | zero => intro j; simpa using mem_iInter.mp hz j
        | succ k ih =>
          intro j
          rw [iterate_succ_apply']
          have h := ih (j+1)
          rw [hCstep] at h
          exact h.2
      intro j
      have hh := hiter j 1
      rw [show (1:ℕ)=0+1 from rfl,hCstep] at hh
      exact hh.1
  change IsConnected K
  rw [hInter]
  exact TauCeti.isConnected_iInter_of_directed hDir hCne (fun j => (hCcomp j).1) (fun j => (hCcomp j).2)

/-- An actual full-target return component with trapped critical orbit and
    one-point phase attachments has a full actual little cycle. Neither
    connectedness of its little filled set nor fullness of its source or
    phase images is assumed. -/
theorem actual_littleCycle_full_from_marking {d n : ℕ} (hd : 2 ≤ d) {c : ℂ} (hn : 0 < n)
    (L : LittleReturn d c n)
    (hUeq : L.U = connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVb : Bornology.IsBounded L.V) (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0)
    (h0 : (0:ℂ)∈littleFill L) (b : ℕ→ℂ)
    (hTouch : ∀ i k, i < k → k < n →
      ∀ z ∈ ((criticalIter d c)^[i] '' littleFill L) ∩ ((criticalIter d c)^[k] '' littleFill L), z=b k) :
    IsPreconnected (littleCycle L)ᶜ := by
  have hUf : IsPreconnected L.Uᶜ := by
    rw [hUeq]; exact actual_return_source_full hd L.Vopen hVb hVf
  have hK := actual_littleFill_connected hd hn L hUeq hVb hVf hSkip h0
  exact littleCycle_full_of_source_and_touch hd L hUf hK.isPreconnected b hTouch

end GeneralMultibrot.ActualLittleConnected
