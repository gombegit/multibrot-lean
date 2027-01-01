/-
Actual interior filled-Julia components and the critical sheet of a
unicritical polynomial of arbitrary degree.  No local connectivity
of the Julia set is assumed. The noncritical inverse sheet is
established by a power-root homotopy of a loop with its puncture
moved through the connected complement of the target component.
-/
module

public import GeneralMultibrot.DynamicalFullness
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.FilledJulia
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.BranchLogRoot

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.FatouComponentCover
set_option maxHeartbeats 750000

/-- The component of the actual filled-Julia interior at z. -/
def fatouComponent (d : ℕ) (c z : ℂ) : Set ℂ :=
  connectedComponentIn (interior (filledJuliaSet d c)) z

theorem fatouComponent_isOpen (d : ℕ) (c z : ℂ) : IsOpen (fatouComponent d c z) :=
  isOpen_interior.connectedComponentIn

theorem fatouComponent_compl_preconnected {d : ℕ} (hd : 2≤d) (c z : ℂ) :
    IsPreconnected (fatouComponent d c z)ᶜ := by
  have hG : IsConnected (closure (filledJuliaSet d c)ᶜ) :=
    (filledJuliaSet_compl_connected hd c).closure
  have h := CutTopology.compl_comp_preconn isClosed_closure hG z
  simpa [fatouComponent,closure_compl] using h

theorem criticalIter_isOpenMap {d : ℕ} (hd : 2≤d) (c : ℂ) :
    IsOpenMap (criticalIter d c) := by
  let : NeZero d := ⟨by omega⟩
  have hpow : IsOpenMap (fun z : ℂ => z^d) :=
    (Complex.isOpenQuotientMap_pow d).isOpenMap
  have hadd : IsOpenMap (fun z : ℂ => z+c) := (Homeomorph.addRight c).isOpenMap
  exact hadd.comp hpow

/-- Interior is completely invariant: a point is interior precisely
when its image is interior. This uses the actual open map and filled
set preimage equality. -/
theorem preimage_interior_filled {d : ℕ} (hd : 2≤d) (c : ℂ) :
    criticalIter d c ⁻¹' interior (filledJuliaSet d c) = interior (filledJuliaSet d c) := by
  have hf : Continuous (criticalIter d c) := by unfold criticalIter; fun_prop
  have he := preimage_filledJuliaSet hd c
  ext z
  change criticalIter d c z ∈ interior (filledJuliaSet d c) ↔ z ∈ interior (filledJuliaSet d c)
  constructor
  · intro hz
    refine mem_interior.mpr ⟨criticalIter d c ⁻¹' interior (filledJuliaSet d c),?_,
      isOpen_interior.preimage hf,hz⟩
    intro w hw
    change criticalIter d c w ∈ interior (filledJuliaSet d c) at hw
    have hh : w∈criticalIter d c ⁻¹' filledJuliaSet d c := mem_preimage.mpr (interior_subset hw)
    rwa [he] at hh
  · intro hz
    have hO := criticalIter_isOpenMap hd c (interior (filledJuliaSet d c)) isOpen_interior
    refine mem_interior.mpr ⟨criticalIter d c '' interior (filledJuliaSet d c),?_,hO,⟨z,hz,rfl⟩⟩
    rintro _ ⟨w,hw,rfl⟩
    have hmem := interior_subset hw
    rw [← he] at hmem
    exact hmem

/-- The actual degree-d map carries every nonempty Fatou component
onto the actual component containing its image. No surjectivity
assumption on components is postulated. -/
theorem image_fatouComponent {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : z∈interior (filledJuliaSet d c)) :
    criticalIter d c '' fatouComponent d c z =
      fatouComponent d c (criticalIter d c z) := by
  let K := filledJuliaSet d c
  let U := fatouComponent d c z
  let V := fatouComponent d c (criticalIter d c z)
  let f := criticalIter d c
  have hU : U⊆interior K := connectedComponentIn_subset _ _
  have hV : V⊆interior K := connectedComponentIn_subset _ _
  have hf : Continuous f := by dsimp [f]; unfold criticalIter; fun_prop
  have he := preimage_interior_filled hd c
  have hzU : z∈U := mem_connectedComponentIn hz
  have hImage : f '' U ⊆ V := by
    apply isPreconnected_connectedComponentIn.image _ hf.continuousOn |>.subset_connectedComponentIn
      (mem_image_of_mem _ hzU)
    rintro _ ⟨w,hw,rfl⟩
    have h := hU hw
    rw [← he] at h
    exact h
  have hclU : closure U ⊆ U ∪ (interior K)ᶜ := by
    simpa [U,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl z
  have hUcl : IsCompact (closure U) := by
    have hsub : closure U ⊆ K := closure_minimal (hU.trans interior_subset)
      (isClosed_filledJuliaSet hd c)
    exact (isCompact_filledJuliaSet hd c).of_isClosed_subset isClosed_closure hsub
  have hcl : closure (f '' U) ⊆ f '' closure U :=
    closure_minimal (image_mono subset_closure) (hUcl.image hf).isClosed
  have hclosed : ∀ w∈V, w∈closure (f '' U) → w∈f '' U := by
    intro w hw hw'
    obtain ⟨a,ha,rfl⟩ := hcl hw'
    have h : f a ∈ interior K := hV hw
    have haI : a∈interior K := by
      have h' : a∈f⁻¹' interior K := h
      rwa [he] at h'
    exact ⟨a,(hclU ha).resolve_right (fun e => e haI),rfl⟩
  have hO : IsOpen (f '' U) := criticalIter_isOpenMap hd c _ (fatouComponent_isOpen d c z)
  have hV' : V⊆f '' U ∪ (closure (f '' U))ᶜ := fun w hw => by
    by_cases h : w∈closure (f '' U)
    · exact Or.inl (hclosed w hw h)
    · exact Or.inr h
  have hdis : Disjoint (f '' U) (closure (f '' U))ᶜ :=
    Set.disjoint_left.mpr fun w hw h => h (subset_closure hw)
  have hcontact : (V ∩ (f '' U)).Nonempty :=
    ⟨f z,hImage ⟨z,hzU,rfl⟩,⟨z,hzU,rfl⟩⟩
  have hrev := isPreconnected_connectedComponentIn.subset_left_of_subset_union hO
    isClosed_closure.isOpen_compl hdis hV' hcontact
  exact subset_antisymm hImage hrev


/-- If a power-image loop lies in a bounded set with connected
complement avoiding the critical value c, its continuous power lift
must be closed. The proof moves the puncture c to infinity along the
complementary component of the loop and lifts the resulting homotopy.
No winding-number or simple-connectivity assumption is used. -/
theorem power_lift_closed_of_full {d : ℕ} (hd : 0<d) {V : Set ℂ}
    (hV : Bornology.IsBounded V) (hfull : IsPreconnected Vᶜ)
    {a b c : ℂ} (hc : c∉V) (γ : Path a b) (hab : a^d=b^d)
    (hγ : ∀ t, γ t ^ d+c∈V) : a=b := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hV
  let R' := max 0 R
  have hR' : 0≤R' := le_max_left _ _
  let B : ℂ := ((R'+2:ℝ):ℂ)
  have hBnorm : ‖B‖=R'+2 := by dsimp [B]; rw [Complex.norm_real,Real.norm_of_nonneg]; positivity
  have hB : B∉V := by
    intro hb
    have h := hR B hb
    rw [hBnorm] at h
    linarith [show R≤R' from le_max_right _ _]
  let β := fun t : unitInterval => γ t^d+c
  have hβ : Continuous β := (γ.continuous.pow d).add continuous_const
  let W := connectedComponentIn (range β)ᶜ c
  have hβK : IsCompact (range β) := isCompact_range hβ
  have hWop : IsOpen W := hβK.isClosed.isOpen_compl.connectedComponentIn
  have hsub : Vᶜ ⊆ W := hfull.subset_connectedComponentIn hc (fun w hw h =>
    hw (by obtain ⟨t,rfl⟩ := h; exact hγ t))
  have hcW := hsub hc
  have hBW := hsub hB
  have hWpath := hWop.isConnected_iff_isPathConnected.mp
    (show IsConnected W from ⟨⟨c,hcW⟩,isPreconnected_connectedComponentIn⟩)
  let P := hWpath.joinedIn c hcW B hBW
  let p : Path c B := P.somePath
  let H := fun x : ℝ × unitInterval => β x.2 - p.extend x.1
  have hH : Continuous H := (hβ.comp continuous_snd).sub (p.continuous_extend.comp continuous_fst)
  let A : Set unitInterval := univ
  have hH0 : ∀ x∈Icc (0:ℝ) 1 ×ˢ A,H x≠0 := by
    intro x hx hz
    have hp : p ⟨x.1,hx.1⟩∈W := P.somePath_mem _
    change β x.2 - p.extend x.1=0 at hz
    rw [p.extend_apply hx.1] at hz
    have hEq := sub_eq_zero.mp hz
    exact (connectedComponentIn_subset _ _ hp) ⟨x.2,hEq⟩
  have hinit : ∀ t∈A, γ t^d=H (0,t) := by
    intro t _
    simp [H,β,p.extend_zero]
  obtain ⟨r,hr,hpow,hzero⟩ := lift_npow (Y:=unitInterval) hd hH.continuousOn hH0
    γ.continuous.continuousOn hinit
  have h0 : (0:ℝ)∈Icc 0 1 := by simp
  have h1 : (1:ℝ)∈Icc 0 1 := by simp
  have h0A : (0:unitInterval)∈A := mem_univ _
  have h1A : (1:unitInterval)∈A := mem_univ _
  have hβEnds : β 0=β 1 := by simp [β,hab]
  let D := ball (-B) (R'+1)
  have hDpos : 0<R'+1 := by linarith
  have hD0 : (0:ℂ)∉(id '' D) := by
    rintro ⟨w,hw,rfl⟩
    have h := mem_ball_iff_norm.mp hw
    rw [zero_sub,neg_neg,hBnorm] at h
    linarith
  let : ContractibleSpace D := (convex_ball (-B) (R'+1)).contractibleSpace
    ⟨-B,mem_ball_self hDpos⟩
  have hDc : IsSimplyConnected D := inferInstanceAs (SimplyConnectedSpace D)
  obtain ⟨Q,hQ,hQpow⟩ := Complex.exists_continuousOn_pow_eq hDc isOpen_ball
    (g:=id) continuous_id.continuousOn hD0 hd.ne'
  have hEndD (t : unitInterval) : H (1,t)∈D := by
    change β t-p.extend 1∈ball (-B) (R'+1)
    rw [p.extend_one,mem_ball_iff_norm,sub_neg_eq_add,sub_add_cancel]
    have := hR (β t) (hγ t)
    linarith [show R≤R' from le_max_right _ _]
  have hEndC : ContinuousOn (fun t : unitInterval => Q (H (1,t))) A :=
    hQ.comp (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ => hEndD t)
  have hEndR : ContinuousOn (fun t : unitInterval => r (1,t)) A :=
    hr.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨h1,ht⟩)
  have hEndPow : ∀ t∈A, r (1,t)^d = Q (H (1,t))^d := by
    intro t ht
    rw [hpow _ ⟨h1,ht⟩,hQpow]
    rfl
  have hQne : ∀ t∈A, Q (H (1,t))≠0 := by
    intro t ht hn
    have hh := hQpow (H (1,t))
    rw [hn,zero_pow hd.ne'] at hh
    exact hH0 _ ⟨h1,ht⟩ hh.symm
  have hEnd := root_ratio_eqOn hd isPreconnected_univ hEndR hEndC hEndPow hQne h1A 0 h0A
  have hEndEq : H (1,0)=H (1,1) := by simp only [H,hβEnds]
  rw [hEndEq] at hEnd
  have hRclose : r (1,0)=r (1,1) := (div_left_inj₀ (hQne 1 h1A)).mp hEnd
  have hcont0 : ContinuousOn (fun s : ℝ => r (s,0)) (Icc 0 1) :=
    hr.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs=>⟨hs,h0A⟩)
  have hcont1 : ContinuousOn (fun s : ℝ => r (s,1)) (Icc 0 1) :=
    hr.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs=>⟨hs,h1A⟩)
  have hloop : ∀ s∈Icc (0:ℝ) 1,r (s,1)^d=r (s,0)^d := by
    intro s hs
    rw [hpow _ ⟨hs,h1A⟩,hpow _ ⟨hs,h0A⟩]
    simp only [H,hβEnds]
  have hrne : ∀ s∈Icc (0:ℝ) 1,r (s,0)≠0 := by
    intro s hs hn
    have hh := hpow (s,0) ⟨hs,h0A⟩
    rw [hn,zero_pow hd.ne'] at hh
    exact hH0 _ ⟨hs,h0A⟩ hh.symm
  have hfin := root_ratio_eqOn hd isPreconnected_Icc hcont1 hcont0 hloop hrne h1 0 h0
  rw [← hRclose,div_self (hrne 1 h1)] at hfin
  have heq := (div_eq_one_iff_eq (hrne 0 h0)).mp hfin
  rw [hzero _ h1A,hzero _ h0A] at heq
  simpa using heq.symm

/-- A component of the actual filled interior which does not contain
the unique critical point maps bijectively onto its image component.
This is the genuine noncritical-sheet property. -/
theorem noncritical_fatouComponent_bijOn {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : z∈interior (filledJuliaSet d c))
    (hcrit : 0∉fatouComponent d c z) :
    BijOn (criticalIter d c) (fatouComponent d c z)
      (fatouComponent d c (criticalIter d c z)) := by
  let U := fatouComponent d c z
  let V := fatouComponent d c (criticalIter d c z)
  let f := criticalIter d c
  have hImage : f '' U = V := image_fatouComponent hd hz
  have hmaps : MapsTo f U V := by intro a ha; rw [← hImage]; exact ⟨a,ha,rfl⟩
  have hsurj : SurjOn f U V := by rw [← hImage]; exact surjOn_image f U
  refine ⟨hmaps,?_,hsurj⟩
  intro a ha b hb he
  have hcV : c∉V := by
    intro h
    obtain ⟨w,hw,he⟩ := hsurj h
    change w^d+c=c at he
    have hp : w^d=0 := by linear_combination he
    have hw0 : w=0 := by by_contra hn; exact pow_ne_zero d hn hp
    exact hcrit (hw0 ▸ hw)
  have hVbd : Bornology.IsBounded V := (isCompact_filledJuliaSet hd c).isBounded.subset
    ((connectedComponentIn_subset _ _).trans interior_subset)
  have hfull : IsPreconnected Vᶜ := fatouComponent_compl_preconnected hd c _
  have hUpath := (fatouComponent_isOpen d c z).isConnected_iff_isPathConnected.mp
    (show IsConnected U from ⟨⟨a,ha⟩,isPreconnected_connectedComponentIn⟩)
  let J := hUpath.joinedIn a ha b hb
  have hγ : ∀ t, J.somePath t^d+c∈V := fun t => hmaps (J.somePath_mem t)
  have hab : a^d=b^d := by change a^d+c=b^d+c at he; exact add_right_cancel he
  exact power_lift_closed_of_full (by omega : 0<d) hVbd hfull hcV J.somePath hab hγ


/-- Every finite image of a Fatou component is exactly its actual
forward Fatou component. -/
theorem iterate_image_fatouComponent {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : z∈interior (filledJuliaSet d c)) (n : ℕ) :
    (criticalIter d c)^[n] '' fatouComponent d c z =
      fatouComponent d c ((criticalIter d c)^[n] z) := by
  have hz' : ∀ n : ℕ, (criticalIter d c)^[n] z∈interior (filledJuliaSet d c) := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have he := preimage_interior_filled hd c
      rw [← he] at ih
      exact ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ',image_comp,ih,Function.comp_apply,image_fatouComponent hd (hz' n)]

/-- Every positive iterate on an actual noncritical itinerary of
Fatou components is injective, with exact image component. -/
theorem noncritical_iterates_bijOn {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : z∈interior (filledJuliaSet d c)) (n : ℕ)
    (havoid : ∀ i<n,0∉fatouComponent d c ((criticalIter d c)^[i] z)) :
    BijOn ((criticalIter d c)^[n]) (fatouComponent d c z)
      (fatouComponent d c ((criticalIter d c)^[n] z)) := by
  have hz' : ∀ n : ℕ, (criticalIter d c)^[n] z∈interior (filledJuliaSet d c) := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have he := preimage_interior_filled hd c
      rw [← he] at ih
      exact ih
  induction n with
  | zero => exact bijOn_id _
  | succ n ih =>
    rw [Function.iterate_succ',Function.comp_apply]
    exact (noncritical_fatouComponent_bijOn hd (hz' n) (havoid n (by omega))).comp
      (ih (fun i hi=>havoid i (by omega)))

end GeneralMultibrot.FatouComponentCover
