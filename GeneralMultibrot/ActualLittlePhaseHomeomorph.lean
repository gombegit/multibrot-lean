/-
True phase homeomorphism of the critical-value little set to the
original critical-zero little set. Marked noncut is transferred through
a specified actual homeomorphism of old little fill to its straightened
filled Julia, not inferred from a symbolic landing label.
-/
module
public import GeneralMultibrot.ActualValuePhaseRawCore
public import GeneralMultibrot.ActualCharacteristicExactFill
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualLittlePhaseHomeomorph
set_option maxHeartbeats 1200000

theorem actual_full_noncritical_iterate_inj {d n : ℕ} (hd : 2≤d) (c : ℂ)
    {V : Set ℂ} (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    {a : ℂ} (ha : (criticalIter d c)^[n] a∈V)
    (hAvoid : ∀ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a,
      ∀ i<n, (criticalIter d c)^[i] z≠0) :
    InjOn ((criticalIter d c)^[n])
      (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a) := by
  let f := criticalIter d c
  let U := connectedComponentIn (f^[n] ⁻¹' V) a
  let W : ℕ→Set ℂ := fun i=>f^[i] '' U
  have hWopen (i : ℕ) : IsOpen (W i) := iterate_isOpenMap hd c i _
    (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hWcon (i : ℕ) : IsPreconnected (W i) :=
    (isPreconnected_connectedComponentIn : IsPreconnected U).image _ (return_continuous d c i).continuousOn
  have hWphase (i : ℕ) (hi : i≤n) :
      W i=connectedComponentIn (f^[n-i] ⁻¹' V) (f^[i] a) :=
    phase_image_component hd c hi hVo hVb ha
  have hWb (i : ℕ) (hi : i≤n) : Bornology.IsBounded (W i) := by
    rw [hWphase i hi]
    exact (iterate_preimage_bounded hd c (n-i) hVb).subset (connectedComponentIn_subset _ _)
  have hWfull (i : ℕ) (hi : i≤n) : IsPreconnected (W i)ᶜ := by
    rw [hWphase i hi]; exact actual_return_source_full hd hVo hVb hVf
  have hStep (i : ℕ) : f '' W i=W (i+1) := by
    change f '' (f^[i] '' U)=f^[i+1] '' U
    rw [image_image]; congr 1
    funext z; exact (iterate_succ_apply' f i z).symm
  have hInj (i : ℕ) (hi : i<n) : InjOn f (W i) := by
    have hcrit : (0:ℂ)∉W i := by
      rintro ⟨z,hz,he⟩
      exact hAvoid z hz i hi he
    have hcNext : c∉W (i+1) := by
      rw [← hStep i]
      rintro ⟨z,hz,hzF⟩
      change z^d+c=c at hzF
      have hzD : z^d=0 := by linear_combination hzF
      have hz0 : z=0 := by by_contra hh; exact pow_ne_zero d hh hzD
      exact hcrit (hz0 ▸ hz)
    exact noncritical_full_sheet_inj hd c (hWopen i) (hWcon i)
      (hWb (i+1) (by omega)) (hWfull (i+1) (by omega)) hcNext
      (fun z hz => by rw [← hStep i]; exact mem_image_of_mem _ hz)
  have hAll : ∀ i≤n, InjOn (f^[i]) U := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi x hx y hy he
      have hEq : f (f^[i] x)=f (f^[i] y) := by simpa only [iterate_succ_apply'] using he
      exact ih (by omega) hx hy (hInj i (by omega) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hEq)
  exact hAll n le_rfl


/-- Actual full return maps its filled critical component onto itself.
Surjectivity comes from the exact image component theorem. -/
theorem actual_return_image_little_fill {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc : IsPreconnected L.V) (hVb : Bornology.IsBounded L.V)
    (h0 : (0:ℂ)∈littleFill L) :
    (criticalIter d c)^[n] '' littleFill L=littleFill L := by
  let F := (criticalIter d c)^[n]
  have h0V : F 0∈L.V := L.maps (littleFill_subset_U L h0)
  have hIm : F '' L.U=L.V := by
    rw [hU]
    have he := phase_image_component (n:=n) (i:=n) hd c le_rfl L.Vopen hVb h0V
    rw [Nat.sub_self,iterate_zero,preimage_id] at he
    have hC : connectedComponentIn L.V (F 0)=L.V :=
      subset_antisymm (connectedComponentIn_subset _ _) (hVc.subset_connectedComponentIn h0V subset_rfl)
    rw [hC] at he
    exact he
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact littleFill_return_invariant L hz
  · intro y hy
    have hyV : y∈L.V := L.closureIn (subset_closure (littleFill_subset_U L hy))
    obtain ⟨z,hz,he⟩ : y∈F '' L.U := hIm.symm ▸ hyV
    have hzK : z∈littleFill L := by
      intro j
      cases j with
      | zero => simpa using hz
      | succ j =>
        change F^[j+1] z∈L.U
        rw [iterate_succ_apply,he]
        exact hy j
    exact ⟨z,hzK,he⟩

/-- The actual (n−1)-tail is a homeomorphism from the true critical-value
little filled set onto the critical-zero little filled set. All actual
earlier phases are noncritical components, not symbolic sheets. -/
theorem actual_little_phase_homeomorph {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc : IsPreconnected L.V) (hVb : Bornology.IsBounded L.V)
    (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L) :
    ∃ e : ↥(criticalIter d c '' littleFill L) ≃ₜ ↥(littleFill L),
      ∀ z : ↥(criticalIter d c '' littleFill L),
        (e z : ℂ)=(criticalIter d c)^[n-1] (z:ℂ) := by
  let f := criticalIter d c
  let F := f^[n]
  let G := f^[n-1]
  let K₀ := littleFill L
  let K₁ := f '' K₀
  let W₁ := f '' L.U
  have h0V : F 0∈L.V := L.maps (littleFill_subset_U L h0)
  have hWphase : W₁=connectedComponentIn (f^[n-1] ⁻¹' L.V) (f 0) := by
    change f '' L.U=_
    rw [hU]
    simpa only [iterate_one] using phase_image_component (n:=n) (i:=1) hd c (by omega) L.Vopen hVb h0V
  have hcV : G (f 0)∈L.V := by
    change f^[n-1] (f 0)∈L.V
    rw [← iterate_succ_apply,show (n-1).succ=n by omega]
    exact h0V
  have hAvoid : ∀ z∈connectedComponentIn (f^[n-1] ⁻¹' L.V) (f 0),
      ∀ i<n-1,f^[i] z≠0 := by
    intro z hz i hi
    rw [← hWphase] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [← iterate_succ_apply]
    exact hSkip w hw (i+1) (by omega) (by omega)
  have hGinj : InjOn G W₁ := by
    rw [hWphase]
    exact actual_full_noncritical_iterate_inj hd c L.Vopen hVb hVf hcV hAvoid
  have hK₁W : K₁⊆W₁ := image_mono (littleFill_subset_U L)
  have hGim : G '' K₁=K₀ := by
    rw [show G '' K₁=(f^[n]) '' K₀ by
      dsimp [G,K₁]; rw [image_image]; congr 1; funext z
      rw [← iterate_succ_apply,show (n-1).succ=n by omega]]
    exact actual_return_image_little_fill hd L hU hVc hVb h0
  have hGmaps : MapsTo G K₁ K₀ := fun z hz=>hGim ▸ mem_image_of_mem G hz
  let g : K₁→K₀ := fun z=>⟨G z,hGmaps z.2⟩
  have hgcont : Continuous g := ((return_continuous d c (n-1)).comp continuous_subtype_val).subtype_mk _
  have hginj : Injective g := by
    intro a b he
    apply Subtype.ext
    exact hGinj (hK₁W a.2) (hK₁W b.2) (congrArg Subtype.val he)
  have hgsurj : Surjective g := by
    intro y
    obtain ⟨z,hz,he⟩ : (y:ℂ)∈G '' K₁ := hGim.symm ▸ y.2
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hK₁c : IsCompact K₁ :=
    (littleFill_isCompact L).image (by unfold f criticalIter; fun_prop)
  letI : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁c
  let e := (Equiv.ofBijective g ⟨hginj,hgsurj⟩).toHomeomorphOfContinuousClosed hgcont hgcont.isClosedMap
  exact ⟨e,fun z=>rfl⟩

/-- A genuine homeomorphism carries noncut of the marked point exactly
to the original subcontinuum; this is about actual sets in the plane. -/
theorem marked_noncut_transfer_homeomorph {K J : Set ℂ} (e : K≃ₜJ) (a : K)
    (hNoncut : IsPreconnected (J \ {(e a:ℂ)})) :
    IsPreconnected (K \ {(a:ℂ)}) := by
  let S : Set K := ({a}:Set K)ᶜ
  let T : Set J := ({e a}:Set J)ᶜ
  have hS : Subtype.val '' S=K \ {(a:ℂ)} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.2,fun he=>hw (Subtype.ext he)⟩
    · rintro ⟨hz,hzne⟩
      exact ⟨⟨z,hz⟩,fun h=>hzne (congrArg Subtype.val h),rfl⟩
  have hT : Subtype.val '' T=J \ {(e a:ℂ)} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.2,fun he=>hw (Subtype.ext he)⟩
    · rintro ⟨hz,hzne⟩
      exact ⟨⟨z,hz⟩,fun h=>hzne (congrArg Subtype.val h),rfl⟩
  have hE : e '' S=T := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact fun he=>hw (e.injective he)
    · intro hz
      refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
      intro he
      exact hz (by have hEq : e.symm z=a := he; rw [← hEq,e.apply_symm_apply]; exact mem_singleton z)
  have ht : IsPreconnected T :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp (hT.symm ▸ hNoncut)
  have hs : IsPreconnected S :=
    e.isEmbedding.isInducing.isPreconnected_image.mp (hE.symm ▸ ht)
  exact hS ▸ Topology.IsInducing.subtypeVal.isPreconnected_image.mpr hs

/-- Transfer the noncut property from the specified straightened marked
point to the actual critical-value phase q. The supplied homeomorphism
is a genuine map of the true filled sets, not a symbolic identification. -/
theorem actual_marked_phase_noncut_of_hybrid {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c a q β : ℂ} (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc : IsPreconnected L.V) (hVb : Bornology.IsBounded L.V)
    (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L)
    (hq : q∈criticalIter d c '' littleFill L)
    (χ : ↥(littleFill L)≃ₜ ↥(filledJuliaSet d a))
    (hMark : ∀ z : ↥(littleFill L), (z:ℂ)=(criticalIter d c)^[n-1] q→(χ z:ℂ)=β)
    (hβ : IsPreconnected (filledJuliaSet d a \ {β})) :
    IsPreconnected ((criticalIter d c '' littleFill L) \ {q}) := by
  obtain ⟨e,he⟩ := actual_little_phase_homeomorph hd hn L hU hVc hVb hVf hSkip h0
  let b : ↥(criticalIter d c '' littleFill L) := ⟨q,hq⟩
  let t := e.trans χ
  have hb : (t b:ℂ)=β := hMark (e b) (he b)
  exact marked_noncut_transfer_homeomorph t b (by rwa [hb])

end GeneralMultibrot.ActualLittlePhaseHomeomorph
